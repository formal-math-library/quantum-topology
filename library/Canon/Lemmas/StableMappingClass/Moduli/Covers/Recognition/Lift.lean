/-
The map of a curve near a cover determined by the values of the cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.InverseLimit

/-!
# Lifting a cover to nearby curves

Let surfaces `Y a` follow coordinates of `X` by maps `h a`, and functions `F a` follow `f`.  On a
compact set where `f`, or its inverse, has non-zero derivative there is, eventually, exactly one
holomorphic injective map `Φ` near `h a` with `F a ∘ Φ = f`.  This is the part of the
recognition of a curve by its branch values away from the critical points and special points.

## Main definitions

* `StableMappingClass.Moduli.IsLiftablePoint`

## Main results

* `StableMappingClass.Moduli.eventually_exists_lift`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {h : ∀ a, X → Y a}
  {f : X → ℂ} {F : ∀ a, Y a → ℂ}

/-- The cover `f` can be inverted at `x` along the coordinates of the surfaces `Y a`: after an
injective change `T` of the values it is holomorphic near `x` with non-zero derivative, and the
functions `F a` read in following coordinates tend to it uniformly after the same change. -/
def IsLiftablePoint (l : Filter α) (h : ∀ a, X → Y a) (f : X → ℂ) (F : ∀ a, Y a → ℂ) (x : X) :
    Prop :=
  ∃ (z : OpenPartialHomeomorph X ℂ) (r : ℝ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ) (T : ℂ → ℂ),
    x ∈ z.source ∧ IsCoordinateLimit l h z (z x) r φ ∧ Function.Injective T ∧
      DifferentiableOn ℂ (T ∘ f ∘ z.symm) (ball (z x) r) ∧ deriv (T ∘ f ∘ z.symm) (z x) ≠ 0 ∧
      (∀ᶠ a in l, DifferentiableOn ℂ (T ∘ F a ∘ (φ a).symm) (ball (z x) (r / 2))) ∧
      TendstoUniformlyOn (fun a => T ∘ F a ∘ (φ a).symm) (T ∘ f ∘ z.symm) l (ball (z x) (r / 2))

omit [ChartedSpace ℂ X] in
/-- Two points of a disc that are near enough lie together in a given neighbourhood of the
diagonal. -/
lemma exists_forall_norm_sub_lt_mem {g : ℂ → X} {c : ℂ} {ρ : ℝ}
    (hg : ContinuousOn g (closedBall c ρ)) {O : Set (X × X)} (hO : IsOpen O)
    (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ η > 0, ∀ u ∈ closedBall c ρ, ∀ v ∈ closedBall c ρ, ‖v - u‖ < η → (g u, g v) ∈ O := by
  obtain ⟨W, hW, hWeq⟩ := (continuousOn_iff'.1 (hg.prodMap hg)) O hO
  set bad := (closedBall c ρ ×ˢ closedBall c ρ) \ W
  have hbad : IsCompact bad := ((isCompact_closedBall c ρ).prod (isCompact_closedBall c ρ)).diff hW
  have hin : ∀ p : ℂ × ℂ, p ∈ closedBall c ρ ×ˢ closedBall c ρ → p ∈ W → (g p.1, g p.2) ∈ O :=
    fun p hp hpW => (hWeq.symm.subset ⟨hpW, hp⟩).1
  rcases bad.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun u hu v hv _ => hin (u, v) ⟨hu, hv⟩
      (by_contra fun hW' => h0.subset ⟨⟨hu, hv⟩, hW'⟩)⟩
  obtain ⟨q, hq, hmin⟩ := hbad.exists_isMinOn hne
    (f := fun p => ‖p.2 - p.1‖) (by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.2 - p.1‖).continuousOn
  refine ⟨‖q.2 - q.1‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => hq.2 ?_), fun u hu v hv huv =>
    hin (u, v) ⟨hu, hv⟩ (by_contra fun hW' => ?_)⟩
  · have hmem : q ∈ Prod.map g g ⁻¹' O ∩ closedBall c ρ ×ˢ closedBall c ρ :=
      ⟨by simpa [Prod.map, e] using hdiag (g q.1), hq.1⟩
    exact (hWeq.subset hmem).1
  · exact (hmin ⟨⟨hu, hv⟩, hW'⟩).not_gt huv

/-- **The lift of a cover to nearby curves.**  On a compact set of liftable points there are a
neighbourhood `U` and a neighbourhood `O₀` of the diagonal such that, whatever the neighbourhood
`O` of the diagonal, eventually a holomorphic injective map `Φ` on `U` has values `F a ∘ Φ = f`,
is within `O` of `h a`, takes every point of `h a '' K`, and is the only map within `O₀` of `h a`
with these values. -/
theorem eventually_exists_lift [T2Space X] [IsManifold 𝓘(ℂ) ω X] [∀ a, IsManifold 𝓘(ℂ) ω (Y a)]
    {K Ω : Set X} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hinj : ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ a in l, InjOn (h a) C)
    (hlift : ∀ x ∈ K, IsLiftablePoint l h f F x) :
    ∃ (U : Set X) (O₀ : Set (X × X)), IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ IsOpen O₀ ∧
      (∀ x, (x, x) ∈ O₀) ∧ ∀ O : Set (X × X), IsOpen O → (∀ x, (x, x) ∈ O) → ∀ᶠ a in l,
        ∃ Φ : X → Y a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ U ∧ InjOn Φ U ∧
          (∀ x ∈ U, F a (Φ x) = f x ∧ ∃ x', (x, x') ∈ O ∧ h a x' = Φ x) ∧
          (∀ x ∈ U, ∀ x', (x, x') ∈ O₀ → F a (h a x') = f x → h a x' = Φ x) ∧
          h a '' K ⊆ Φ '' U := by
  classical
  have key : ∀ x : K, ∃ (z : OpenPartialHomeomorph X ℂ) (r : ℝ)
      (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ) (T : ℂ → ℂ) (ρ : ℝ),
      (x : X) ∈ z.source ∧ IsCoordinateLimit l h z (z x) r φ ∧ 0 < ρ ∧ 4 * ρ ≤ r ∧
      Function.Injective T ∧ z.symm '' closedBall (z x) ρ ⊆ Ω ∧
      InjOn (T ∘ f ∘ z.symm) (closedBall (z x) ρ) ∧
      (∃ δ > 0, δ ≤ ρ / 32 ∧ ∀ᶠ a in l, ∀ w ∈ ball (z x) (2 * δ),
        ∃ u ∈ ball (z x) (ρ / 32), T (F a ((φ a).symm w)) = T (f (z.symm u))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ a in l, InjOn (T ∘ F a ∘ (φ a).symm) (closedBall (z x) ρ) ∧
        ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (z x) (ρ / 16)) ∧
          ∀ u ∈ ball (z x) (ρ / 16), k u ∈ ball (z x) ρ ∧
            T (F a ((φ a).symm (k u))) = T (f (z.symm u)) ∧ ‖k u - u‖ ≤ ε := by
    rintro ⟨x, hx⟩
    obtain ⟨z, r, φ, T, hxz, hlim, hT, hd, h0, hev, htend⟩ := hlift x hx
    have h1 : z.symm ⁻¹' Ω ∈ 𝓝 (z x) :=
      (z.continuousAt_symm (z.map_source hxz)).preimage_mem_nhds
        (by rw [z.left_inv hxz]; exact hΩ.mem_nhds (hKΩ hx))
    obtain ⟨e, he, heΩ⟩ := nhds_basis_closedBall.mem_iff.1 h1
    have hr : 0 < min (r / 2) e := lt_min (half_pos hlim.pos) he
    have hsub : ball (z x) (min (r / 2) e) ⊆ ball (z x) (r / 2) :=
      ball_subset_ball (min_le_left _ _)
    obtain ⟨ρ, hρ, hρr, hGinj, hρev⟩ := exists_lift_of_tendstoUniformlyOn hr
      (hd.mono (hsub.trans (ball_subset_ball (by linarith [hlim.pos])))) h0
      (hev.mono fun a ha => ha.mono hsub) (htend.mono hsub)
    have hρr' : ρ ≤ r / 2 := by linarith [min_le_left (r / 2) e]
    -- every value of the followers near the centre is a value of the limit
    have hsurj : ∃ δ > 0, δ ≤ ρ / 32 ∧ ∀ᶠ a in l, ∀ w ∈ ball (z x) (2 * δ),
        ∃ u ∈ ball (z x) (ρ / 32), T (F a ((φ a).symm w)) = T (f (z.symm u)) := by
      set g := T ∘ f ∘ z.symm
      have han : DifferentiableOn ℂ g (ball (z x) r) := hd
      have hg : AnalyticAt ℂ g (z x) := han.analyticAt (ball_mem_nhds _ hlim.pos)
      have himg : g '' ball (z x) (ρ / 32) ∈ 𝓝 (g (z x)) := by
        refine (hg.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hev => h0 ?_)
          (image_mem_map (ball_mem_nhds _ (by positivity)))
        have hev' : g =ᶠ[𝓝 (z x)] fun _ => g (z x) := hev
        rw [hev'.deriv_eq, deriv_const]
      obtain ⟨ε, hε, hεimg⟩ := Metric.mem_nhds_iff.1 himg
      obtain ⟨δ₁, hδ₁, hδ₁g⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (half_pos hε)
      refine ⟨min (δ₁ / 2) (ρ / 32), lt_min (half_pos hδ₁) (by positivity), min_le_right _ _, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 htend (ε / 2) (half_pos hε)] with a ha w hw
      have h1 : dist w (z x) < δ₁ := (mem_ball.1 hw).trans_le (by
        linarith [min_le_left (δ₁ / 2) (ρ / 32)])
      have h2 := ha w (mem_ball.2 ((mem_ball.1 hw).trans_le (by
        linarith [min_le_right (δ₁ / 2) (ρ / 32), hlim.pos])))
      obtain ⟨u, hu, hgu⟩ := hεimg (show T (F a ((φ a).symm w)) ∈ ball (g (z x)) ε from
        mem_ball.2 (calc dist (T (F a ((φ a).symm w))) (g (z x))
          _ ≤ dist (T (F a ((φ a).symm w))) (g w) + dist (g w) (g (z x)) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h2) (hδ₁g h1)
          _ = ε := add_halves ε))
      exact ⟨u, hu, hgu.symm⟩
    refine ⟨z, r, φ, T, ρ, hxz, hlim, hρ, by linarith [min_le_left (r / 2) e], hT,
      image_subset_iff.2 ((closedBall_subset_closedBall (by
        linarith [min_le_right (r / 2) e])).trans heΩ), hGinj, hsurj, fun ε hε => ?_⟩
    filter_upwards [hρev ε hε] with a ha
    obtain ⟨g1, -, k, g3, g4⟩ := ha
    exact ⟨g1, k, g3, g4⟩
  choose z r φ T ρ hxz hlim hρ hρr hT hΩ' hGinj hsurj₀ hev using key
  choose δ hδ hδρ hsurj using hsurj₀
  -- discs of two radii and the small neighbourhood of the diagonal
  set D : K → ℝ → Set X := fun x s => (z x).symm '' closedBall (z x x) s
  set B : K → ℝ → Set X := fun x s => (z x).symm '' ball (z x x) s
  have htgt : ∀ (x : K) {s : ℝ}, s ≤ ρ x → closedBall (z x x) s ⊆ (z x).target := fun x s hs =>
    (closedBall_subset_closedBall (by linarith [hρr x, hρ x])).trans (hlim x).subset_target
  have hDc : ∀ (x : K) {s : ℝ}, s ≤ ρ x → IsCompact (D x s) := fun x s hs =>
    (isCompact_closedBall _ _).image_of_continuousOn ((z x).continuousOn_symm.mono (htgt x hs))
  have hBo : ∀ (x : K) {s : ℝ}, s ≤ ρ x → IsOpen (B x s) := fun x s hs =>
    (z x).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (htgt x hs))
  have hxB : ∀ (x : K) {s : ℝ}, 0 < s → (x : X) ∈ B x s := fun x s hs =>
    ⟨z x x, mem_ball_self hs, (z x).left_inv (hxz x)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => B x (δ x))
    (fun x => hBo x (by linarith [hρ x, hδρ x]))
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxB _ (hδ ⟨y, hy⟩)⟩)
  set U := ⋃ i ∈ t, B i (ρ i / 32)
  set bad : Set (X × X) := (⋃ i ∈ t, D i (ρ i / 32) ×ˢ (B i (ρ i / 4))ᶜ) ∪
    ⋃ i ∈ t, (B i (ρ i))ᶜ ×ˢ D i (ρ i / 2)
  have hbad : IsClosed bad := by
    refine (isClosed_biUnion_finset fun i _ => ?_).union (isClosed_biUnion_finset fun i _ => ?_)
    · exact ((hDc i (by linarith [hρ i])).isClosed).prod
        (hBo i (by linarith [hρ i])).isClosed_compl
    · exact (hBo i le_rfl).isClosed_compl.prod (hDc i (by linarith [hρ i])).isClosed
  have hdiag : ∀ x, (x, x) ∉ bad := by
    rintro x (hx | hx) <;> obtain ⟨i, -, hx1, hx2⟩ := mem_iUnion₂.1 hx
    · exact hx2 (image_mono (closedBall_subset_ball (by linarith [hρ i])) hx1)
    · exact hx1 (image_mono (closedBall_subset_ball (by linarith [hρ i])) hx2)
  have hsmall : ∀ x x', (x, x') ∉ bad → ∀ i ∈ t, (x ∈ D i (ρ i / 32) → x' ∈ B i (ρ i / 4)) ∧
      (x' ∈ D i (ρ i / 2) → x ∈ B i (ρ i)) := fun x x' hn i hi =>
    ⟨fun h1 => by_contra fun h2 => hn (Or.inl (mem_iUnion₂.2 ⟨i, hi, h1, h2⟩)),
      fun h1 => by_contra fun h2 => hn (Or.inr (mem_iUnion₂.2 ⟨i, hi, h2, h1⟩))⟩
  refine ⟨U, badᶜ, isOpen_biUnion fun i _ => hBo i (by linarith [hρ i]), ht.trans
    (iUnion₂_mono fun i _ => image_mono (ball_subset_ball (hδρ i))),
    iUnion₂_subset fun i _ => (image_mono ((ball_subset_closedBall).trans
      (closedBall_subset_closedBall (by linarith [hρ i])))).trans (hΩ' i), hbad.isOpen_compl,
    hdiag, fun O hO hOd => ?_⟩
  choose η hη hηmem using fun i : K => exists_forall_norm_sub_lt_mem
    ((z i).continuousOn_symm.mono (htgt i (le_refl _))) (hO.inter hbad.isOpen_compl)
    fun x => ⟨hOd x, hdiag x⟩
  have hC : IsCompact (⋃ i ∈ t, D i (ρ i)) :=
    t.finite_toSet.isCompact_biUnion fun i _ => hDc i le_rfl
  have hevi : ∀ᶠ a in l, ∀ i ∈ t,
      (InjOn (T i ∘ F a ∘ (φ i a).symm) (closedBall (z i i) (ρ i)) ∧
        ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (z i i) (ρ i / 16)) ∧
          ∀ u ∈ ball (z i i) (ρ i / 16), k u ∈ ball (z i i) (ρ i) ∧
            T i (F a ((φ i a).symm (k u))) = T i (f ((z i).symm u)) ∧
            ‖k u - u‖ ≤ min (η i) (ρ i) / 4) ∧
      (φ i a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧
        MapsTo (fun w => h a ((z i).symm w)) (ball (z i i) (r i)) (φ i a).source ∧
        ball (z i i) (r i / 2) ⊆ (φ i a).target ∧
        (φ i a).symm '' ball (z i i) (r i / 2) ⊆ h a '' ((z i).symm '' ball (z i i) (r i))) ∧
      ∀ w ∈ ball (z i i) (r i),
        dist (id w) (φ i a (h a ((z i).symm w))) < min (min (η i) (ρ i) / 4) (δ i) :=
    t.finite_toSet.eventually_all.2 fun i _ => (hev i _ (by
      have := hη i; have := hρ i; positivity)).and
      ((hlim i).eventually_chart.and (Metric.tendstoUniformlyOn_iff.1 (hlim i).tendsto _ (by
        have := hη i; have := hρ i; have := hδ i; positivity)))
  filter_upwards [hevi, hinj _ hC (iUnion₂_subset fun i _ => hΩ' i),
    t.finite_toSet.eventually_all.2 fun i _ => hsurj i] with a ha hia hsa
  choose k hkd hk using fun i (hi : i ∈ t) => (ha i hi).1.2
  -- the local lifts
  have hloc : ∀ i (hi : i ∈ t), ∀ x ∈ B i (ρ i / 32), ∃ u ∈ ball (z i i) (ρ i / 32),
      (z i).symm u = x ∧ z i x = u ∧ (φ i a).symm (k i hi u) = (φ i a).symm (k i hi (z i x)) ∧
      F a ((φ i a).symm (k i hi u)) = f x ∧
      (∃ v ∈ ball (z i i) (ρ i / 4), (x, (z i).symm v) ∈ O ∩ badᶜ ∧
        h a ((z i).symm v) = (φ i a).symm (k i hi u)) ∧
      ∀ x', (x, x') ∉ bad → F a (h a x') = f x → h a x' = (φ i a).symm (k i hi u) := by
    intro i hi x hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hρi := hρ i
    have hri := hρr i
    have huT : u ∈ (z i).target :=
      htgt i (by linarith : ρ i / 32 ≤ ρ i) (ball_subset_closedBall hu)
    have hzu : z i ((z i).symm u) = u := (z i).right_inv huT
    obtain ⟨hkball, hkval, hkclose⟩ := hk i hi u (ball_subset_ball (by linarith) hu)
    obtain ⟨-, ⟨-, hmap, htgt', himg⟩, hclose'⟩ := ha i hi
    have hclose := fun w hw => (hclose' w hw).trans_le (min_le_left _ _)
    refine ⟨u, hu, rfl, hzu, by rw [hzu], hT i hkval, ?_, fun x' hn hFx => ?_⟩
    · obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := himg (mem_image_of_mem _
        (ball_subset_ball (by linarith) hkball))
      have hkT : k i hi u ∈ (φ i a).target := htgt' (ball_subset_ball (by linarith) hkball)
      have h1 : ‖v - k i hi u‖ < min (η i) (ρ i) / 4 := by
        have := hclose v hv
        rwa [id, hvy, (φ i a).right_inv hkT, dist_eq_norm] at this
      have h2 := norm_sub_le_norm_sub_add_norm_sub v (k i hi u) u
      have h3 : ‖v - u‖ < η i := by linarith [min_le_left (η i) (ρ i), hη i]
      have hu' : ‖u - z i i‖ < ρ i / 32 := mem_ball_iff_norm.1 hu
      have h4 : ‖v - z i i‖ < ρ i := by
        linarith [norm_sub_le_norm_sub_add_norm_sub v u (z i i), min_le_right (η i) (ρ i)]
      have hmem := hηmem i u (mem_closedBall_iff_norm.2 (by linarith)) v
        (mem_closedBall_iff_norm.2 h4.le) h3
      obtain ⟨v', hv', hvv'⟩ := (hsmall _ _ hmem.2 i hi).1
        (mem_image_of_mem _ (ball_subset_closedBall hu))
      obtain rfl : v' = v := (z i).symm.injOn
        (htgt i (by linarith : ρ i / 4 ≤ ρ i) (ball_subset_closedBall hv'))
        ((hlim i).subset_target (ball_subset_closedBall hv)) hvv'
      exact ⟨v', hv', hmem, hvy⟩
    · obtain ⟨v, hv, rfl⟩ := (hsmall _ _ hn i hi).1 (mem_image_of_mem _ (ball_subset_closedBall hu))
      have hvr : v ∈ ball (z i i) (r i) := ball_subset_ball (by linarith) hv
      have h1 := hclose v hvr
      have hsrc : h a ((z i).symm v) ∈ (φ i a).source := hmap hvr
      have hin : φ i a (h a ((z i).symm v)) ∈ closedBall (z i i) (ρ i) := by
        rw [id, dist_comm] at h1
        exact mem_closedBall.2 (by linarith [dist_triangle (φ i a (h a ((z i).symm v))) v (z i i),
          (mem_ball.mp hv : dist v (z i i) < ρ i / 4), min_le_right (η i) (ρ i)])
      have heq := (ha i hi).1.1 hin (ball_subset_closedBall hkball) (by
        simp only [Function.comp_apply, (φ i a).left_inv hsrc, hFx]
        exact hkval.symm)
      rw [← heq, (φ i a).left_inv hsrc]
  -- choose a disc at each point
  let Φ : X → Y a := fun x => if hx : ∃ i, ∃ _ : i ∈ t, x ∈ B i (ρ i / 32) then
    (φ hx.choose a).symm (k hx.choose hx.choose_spec.choose (z hx.choose x)) else h a x
  have hΦ : ∀ i (hi : i ∈ t), ∀ x ∈ B i (ρ i / 32), Φ x = (φ i a).symm (k i hi (z i x)) := by
    intro i hi x hx
    have hex : ∃ i, ∃ _ : i ∈ t, x ∈ B i (ρ i / 32) := ⟨i, hi, hx⟩
    simp only [Φ, dif_pos hex]
    obtain ⟨u, -, -, -, e1, hu1, ⟨v, -, hv, hvh⟩, -⟩ :=
      hloc hex.choose hex.choose_spec.choose x hex.choose_spec.choose_spec
    obtain ⟨u', -, -, -, e2, -, -, huniq⟩ := hloc i hi x hx
    rw [← e1, ← hvh, ← e2]
    exact huniq _ hv.2 (by rw [hvh, hu1])
  have hU : ∀ x ∈ U, ∃ i, i ∈ t ∧ x ∈ B i (ρ i / 32) := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    exact ⟨i, hi, hxi⟩
  refine ⟨Φ, fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_, fun x hx x' hn hF => ?_,
    ?_⟩
  · obtain ⟨i, hi, hxi⟩ := hU x hx
    obtain ⟨u, hu, -, hzx, -, -, -, -⟩ := hloc i hi x hxi
    have hxs : x ∈ (z i).source := by
      obtain ⟨u', hu', rfl⟩ := hxi
      exact (z i).map_target (htgt i (by linarith [hρ i]) (ball_subset_closedBall hu'))
    have hρ32 : ρ i / 32 ≤ ρ i / 16 := by linarith [hρ i]
    have hkx : k i hi (z i x) ∈ (φ i a).target := (ha i hi).2.1.2.2.1
      (ball_subset_ball (by linarith [hρ i, hρr i])
        (hk i hi (z i x) (by rw [hzx]; exact ball_subset_ball hρ32 hu)).1)
    have hd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) x :=
      (contMDiffAt_of_mem_maximalAtlas (n := ω) (hlim i).mem_atlas hxs).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (k i hi) (z i x) :=
      mdifferentiableAt_iff_differentiableAt.2 ((hkd i hi).differentiableAt
        (isOpen_ball.mem_nhds (by rw [hzx]; exact ball_subset_ball hρ32 hu)))
    have hd3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ i a).symm (k i hi (z i x)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (ha i hi).2.1.1).contMDiffAt
        ((φ i a).open_target.mem_nhds hkx)).mdifferentiableAt (n := ω) (by simp)
    refine ((hd3.comp x (hd2.comp x hd1)).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [(hBo i (by linarith [hρ i] : ρ i / 32 ≤ ρ i)).mem_nhds hxi] with y hy
    exact hΦ i hi y hy
  · obtain ⟨i, hi, hxi⟩ := hU x hx
    obtain ⟨j, hj, hxj⟩ := hU x' hx'
    rw [hΦ i hi x hxi, hΦ j hj x' hxj] at e
    obtain ⟨u, hu, hux, -, e1, hF1, ⟨v, hv, hvO, hvh⟩, -⟩ := hloc i hi x hxi
    obtain ⟨u', -, -, -, e2, hF2, ⟨v', hv', hvO', hvh'⟩, -⟩ := hloc j hj x' hxj
    have hsame : (z i).symm v = (z j).symm v' := hia
      (mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ (closedBall_subset_closedBall
        (by linarith [hρ i]) (ball_subset_closedBall hv))⟩)
      (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ (closedBall_subset_closedBall
        (by linarith [hρ j]) (ball_subset_closedBall hv'))⟩)
      (by rw [hvh, hvh', e1, e2, e])
    have hval : f x = f x' := by rw [← hF1, ← hF2, e1, e2, e]
    obtain ⟨w, hw, rfl⟩ := (hsmall _ _ hvO'.2 i hi).2 (hsame ▸ mem_image_of_mem _
      (closedBall_subset_closedBall (by linarith [hρ i]) (ball_subset_closedBall hv)))
    rw [← hux]
    refine congrArg _ (hGinj i (closedBall_subset_closedBall (by linarith [hρ i])
      (ball_subset_closedBall hu)) (ball_subset_closedBall hw) ?_)
    simp only [Function.comp_apply]
    rw [hux, hval]
  · obtain ⟨i, hi, hxi⟩ := hU x hx
    obtain ⟨u, -, -, -, e1, hF1, ⟨v, -, hvO, hvh⟩, -⟩ := hloc i hi x hxi
    rw [hΦ i hi x hxi, ← e1]
    exact ⟨hF1, _, hvO.1, hvh⟩
  · obtain ⟨i, hi, hxi⟩ := hU x hx
    obtain ⟨u, -, -, -, e1, -, -, huniq⟩ := hloc i hi x hxi
    rw [hΦ i hi x hxi, ← e1]
    exact huniq x' hn hF
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨-, ⟨-, hmap, -, -⟩, hclose⟩ := ha i hi
    have hρi := hρ i
    have hvr : v ∈ ball (z i i) (r i) :=
      ball_subset_ball (by linarith [hδρ i, hρr i]) hv
    set w := φ i a (h a ((z i).symm v))
    have hw : w ∈ ball (z i i) (2 * δ i) := mem_ball.2 (calc
      dist w (z i i) ≤ dist w v + dist v (z i i) := dist_triangle _ _ _
      _ < δ i + δ i := add_lt_add (by
        rw [dist_comm]; exact (hclose v hvr).trans_le (min_le_right _ _)) hv
      _ = 2 * δ i := (two_mul _).symm)
    obtain ⟨u, hu, huw⟩ := hsa i hi w hw
    have huT : u ∈ (z i).target :=
      htgt i (by linarith : ρ i / 32 ≤ ρ i) (ball_subset_closedBall hu)
    obtain ⟨hkball, hkval, -⟩ := hk i hi u (ball_subset_ball (by linarith) hu)
    have heq := (ha i hi).1.1 (ball_subset_closedBall
        (ball_subset_ball (by linarith [hδρ i]) hw)) (ball_subset_closedBall hkball) (by
      simp only [Function.comp_apply]
      exact huw.trans hkval.symm)
    refine ⟨(z i).symm u, mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ hu⟩, ?_⟩
    rw [hΦ i hi _ (mem_image_of_mem _ hu), (z i).right_inv huT, ← heq]
    exact (φ i a).left_inv (hmap hvr)

end StableMappingClass.Moduli
