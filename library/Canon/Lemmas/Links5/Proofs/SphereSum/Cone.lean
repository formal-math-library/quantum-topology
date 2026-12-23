/-
The pictures of a triple glued along balls with straight ribbons are a sum.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Lemmas.Links5.Proofs.SphereSum.ConeSum
import Canon.Lemmas.Links5.Proofs.SphereSum.Straight
import Canon.Lemmas.Published5.SphereSum.Classes

/-!
# The sum of the pictures

The pictures of a triple glued along two balls with straight ribbons meet the conditions of
`Links5.SphereSum.IsConeSum` and `Links5.SphereSum.IsConeSelfSum`: in the balls they are cones, the
picture of the whole consists of the pictures of the pieces outside the balls, and the classes agree
there.

## Main definitions

* `Links5.SphereSum.IsTripleOf X T w`: the graph `T` and the class `w` of its complement are those
  of the triple `X` of the proofs.

## Main results

* `Links5.SphereSum.IsStraightGluing.exists_sum`: **pictures and classes with these conditions**.
-/

open AlgebraicTopology
open Set Metric RibbonSkein.OtherBridge
open Canon (ColouredTriple UnrolledWeightModule)
open Canon.Skein (RibbonPoint RibbonPicture)
open RibbonGraphB (InManifold unitSquare)
open Published5.IsSphereSum
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} {X : ColouredTriple r} {Y : ι → ColouredTriple r}
  {e : ∀ i, (Y i).manifold.carrier → X.manifold.carrier} {k : Bool → ι}
  {ψ : ∀ b, E3 → (Y (k b)).manifold.carrier} {n : ℕ} {t : Fin n → UnrolledWeightModule r × Bool}
  {p : Fin n ↪ sphere (0 : E3) 1}

/-- The ribbon graph `T` and the class `w` of its complement are those of the triple `X`. -/
structure IsTripleOf (X : ColouredTriple r)
    (T : InManifold (UnrolledWeightModule r) (orientationOf X))
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop where
  isPictureOf : IsPictureOf (graphOfTriple X) T
  omega_eq : ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
    (∀ z, (γ' z : X.manifold.carrier) = γ z) → X.omega (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ') w

/-- The points of a picture. -/
theorem support_eq_image {T : InManifold (UnrolledWeightModule r) (orientationOf X)}
    (hT : IsPictureOf (graphOfTriple X) T) : T.support = X.graph.image :=
  T.support_eq_carrier.trans hT.carrier_eq

/-- A picture of the graph has a class with the values of the class of the triple. -/
theorem exists_isTripleOf {T : InManifold (UnrolledWeightModule r) (orientationOf X)}
    (hT : IsPictureOf (graphOfTriple X) T) : ∃ w, IsTripleOf X T w := by
  have hS := support_eq_image hT
  let f : C(↥(T.support)ᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun x => ⟨x, hS ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_evalLoop_eq_hom
    (X.omega.comp (Canon.singularHomologyMap 1 f))
  refine ⟨w, hT, fun γ γ' hγ => ?_⟩
  rw [hw, AddMonoidHom.comp_apply, Canon.singularHomologyMap_loopHomologyClass]
  exact congrArg (fun γ => X.omega (Canon.loopHomologyClass γ))
    (ContinuousMap.ext fun z => Subtype.ext (hγ z).symm)

omit [r.AtLeastTwo] in
/-- Maps that agree near some ribbons move them alike. -/
theorem move_congr {C M M' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace M']
    [ChartedSpace E3 M'] {f g : M → M'}
    {S : Set (Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)}
    (h : ∀ z ∈ S, f =ᶠ[𝓝 z.1] g) : move (𝓡 3) (𝓡 3) f S = move (𝓡 3) (𝓡 3) g S := by
  refine image_congr fun z hz => ?_
  have h1 : dmap f z.1 = dmap g z.1 := dmap_congr (h z hz)
  refine RibbonGraphB.sigma_tangent_ext (h z hz).eq_of_nhds ?_
  exact Prod.ext (congrArg (fun L : E3 →L[ℝ] E3 => L z.2.1) h1)
    (Prod.ext (congrArg (fun L : E3 →L[ℝ] E3 => L z.2.2.1) h1) rfl)

omit [r.AtLeastTwo] in
/-- The ribbons of a picture have their directions up to positive multiples. -/
theorem smul_mem_ribbons {V : Type*}
    {Coupon : List (Canon.TangleEnd V) → List (Canon.TangleEnd V) → Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {T : Canon.EmbeddedRibbonGraph V Coupon (𝓡 3) M} {d : RibbonPoint V (𝓡 3) M}
    (hd : d ∈ (RibbonPicture.ofGraph T).ribbons) {c : ℝ} (hc : 0 < c) :
    ((d.framed, ⟨d.direction.proj, c • d.direction.2⟩, d.colour) : RibbonPoint V (𝓡 3) M) ∈
      (RibbonPicture.ofGraph T).ribbons := by
  obtain ⟨a, s, hs, c', hc', rfl⟩ := hd
  refine ⟨a, s, hs, c * c', mul_pos hc hc', Prod.ext rfl (Prod.ext ?_ rfl)⟩
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (smul_smul c c' _))

namespace IsStraightGluing

variable (h : IsStraightGluing X Y e k ψ t p)
include h

/-- Off the balls a coupon of a piece goes to a coupon of the glued triple. -/
theorem exists_coupon_of_piece {i : ι} (c : Fin (Y i).graph.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1)
    (hB : (Y i).graph.coupon c q ∉ inBalls k ψ (Iic (1 / 2)) i) :
    ∃ c', X.graph.label c' = (Y i).graph.label c ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, X.graph.coupon c' q = e i ((Y i).graph.coupon c q) := by
  obtain ⟨⟨c', hc'⟩, -⟩ := (congrArg RibbonPicture.coupons (h.isExteriorMap i).picture).subset
    (mem_image_of_mem _ ⟨⟨c, rfl⟩, ⟨q, hq⟩, hB⟩)
  exact ⟨c', congrArg Prod.snd hc', fun q hq => congrFun (congrArg Prod.fst hc') ⟨q, hq⟩⟩

/-- The coupons of the glued triple come from the pieces. -/
theorem exists_coupon_of_glued (c : Fin X.graph.numCoupons) :
    ∃ i, ∃ c', X.graph.label c = (Y i).graph.label c' ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, X.graph.coupon c q = e i ((Y i).graph.coupon c' q)) ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (Y i).graph.coupon c' q ∉ inBalls k ψ (Iio 2) i := by
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.cover.symm ▸ mem_univ (X.graph.coupon c 0))
  obtain ⟨_, ⟨⟨c', rfl⟩, q, hq⟩, hc'⟩ :=
    (congrArg RibbonPicture.coupons (h.isExteriorMap i).picture).superset ⟨⟨c, rfl⟩, ⟨0, h0⟩, hi⟩
  refine ⟨i, c', (congrArg Prod.snd hc').symm,
    fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm, ?_⟩
  exact (h.coupon i c').resolve_left fun hm => hq (hm q q.2)

/-- **The coupons of the glued graph** are those of the pieces outside the two balls. -/
theorem coupons_eq {T : ∀ i, InManifold (UnrolledWeightModule r) (orientationOf (Y i))}
    {T' : InManifold (UnrolledWeightModule r) (orientationOf X)}
    (hT : ∀ i, IsPictureOf (graphOfTriple (Y i)) (T i)) (hT' : IsPictureOf (graphOfTriple X) T') :
    T'.coupons = ⋃ i, (fun w => (e i ∘ w.1, w.2)) ''
      {w ∈ (T i).coupons | Disjoint (range w.1) (inBalls k ψ (Iio 1) i)} := by
  have hsq : ∀ q : unitSquare, (q : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun q =>
    ⟨⟨q.2.1.1, q.2.2.1⟩, ⟨q.2.1.2, q.2.2.2⟩⟩
  have hmono : ∀ {S S' : Set ℝ} {i}, S ⊆ S' → inBalls k ψ S i ⊆ inBalls k ψ S' i :=
    fun hS q ⟨b, v, hv, hq⟩ => ⟨b, v, hS hv, hq⟩
  rw [hT'.coupons_eq]
  refine subset_antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro ⟨w, f⟩ ⟨c, hf, ρ, hw, hρ⟩
    obtain ⟨i, c', hl, hc, hoff⟩ := h.exists_coupon_of_glued c
    refine mem_iUnion.2 ⟨i, ⟨fun q => (Y i).graph.coupon c' (ρ q), f⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [(hT i).coupons_eq]
      exact ⟨c', hf.trans (congrArg labelArrow hl), ρ, fun q => rfl, hρ⟩
    · rw [disjoint_left]
      rintro _ ⟨q, rfl⟩ hm
      exact hoff _ (hsq (ρ q)) (hmono (Iio_subset_Iio one_le_two) hm)
    · exact Prod.ext (funext fun q => ((hw q).trans (hc _ (hsq (ρ q)))).symm) rfl
  · rintro _ ⟨⟨w, f⟩, ⟨hw, hd⟩, rfl⟩
    rw [(hT i).coupons_eq] at hw
    obtain ⟨c, hf, ρ, hw, hρ⟩ := hw
    let q₀ : unitSquare := ρ ⟨0, ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩
    have hB : (Y i).graph.coupon c q₀ ∉ inBalls k ψ (Iic (1 / 2)) i := fun hm =>
      disjoint_left.1 hd ⟨_, hw _⟩ (hmono (Iic_subset_Iio.2 (by norm_num)) hm)
    obtain ⟨c', hl, hc⟩ := h.exists_coupon_of_piece c (hsq q₀) hB
    exact ⟨c', hf.trans (congrArg labelArrow hl.symm), ρ, fun q =>
      (congrArg (e i) (hw q)).trans (hc _ (hsq (ρ q))).symm, hρ⟩

/-- **In the balls the graph is a cone** over the ends `t`, with the signs of the ball. -/
theorem isCone {b : Bool} {N : (Y (k b)).manifold.carrier → E3}
    {T : InManifold (UnrolledWeightModule r) (orientationOf (Y (k b)))}
    (hT : IsPictureOf (graphOfTriple (Y (k b))) T)
    (hTs : T.strands = normalStrands (graphOfTriple (Y (k b))) N)
    (hN : ∀ v, ‖v‖ ≤ 3 / 2 → ∃ c > (0 : ℝ), N (ψ b v) = dmap (ψ b) v (c • viewVec)) (hn : n ≠ 0)
    {β : E3 → (Y (k b)).manifold.carrier} (hβ : ∀ v, ‖v‖ ≤ 6 / 5 → β v = ψ b v) :
    IsCone β T.figure (fun j => ((t j).1, xor b (t j).2)) p fun _ => viewVec := by
  have hev : ∀ v, ‖v‖ < 6 / 5 → dmap β v = dmap (ψ b) v := fun v hv => dmap_congr <| by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
    exact hβ w hw.le
  have hnorm : ∀ (l : ℝ) (j : Fin n), 0 < l → ‖l • (p j : E3)‖ = l := fun l j hl => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hl.le]
  -- the ribbon point over a ray
  have key : ∀ d ∈ (RibbonPicture.ofGraph (Y (k b)).graph).ribbons, ∀ (j : Fin n) (l : ℝ), 0 < l →
      l < 6 / 5 → d.framed.proj = ψ b (l • (p j : E3)) → d.colour = (t j).1 ∧ ∃ a > (0 : ℝ),
        directionVec d = dmap β (l • (p j : E3)) ((if xor b (t j).2 then a else -a) • (p j : E3)) :=
    fun d hd j l hl hl' hdl => by
      have hv : ‖l • (p j : E3)‖ < 6 / 5 := (hnorm l j hl).trans_lt hl'
      obtain ⟨j', l', hl0, hv', hcol, a, ha, hdir⟩ := (h.straight b d hd _ (by linarith) hdl).2
        (norm_pos_iff.1 ((hnorm l j hl).symm ▸ hl))
      have hll : l = l' := by rw [← hnorm l j hl, hv', hnorm l' j' hl0]
      subst hll
      obtain rfl : j = j' := p.injective (Subtype.ext (smul_right_injective _ hl.ne' hv'))
      exact ⟨hcol, a, ha, by rw [hdir, hev _ hv]⟩
  refine ⟨6 / 5, by norm_num, ?_, fun h0 => absurd h0 hn, ?_, ?_, ?_⟩
  · rw [starConvex_zero_iff]
    rintro v ⟨hv, hm⟩ s hs0 hs1
    rw [mem_ball_zero_iff] at hv
    have hsv : ‖s • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg v) hs1
    rw [points_figure, support_eq_image hT] at hm ⊢
    refine ⟨mem_ball_zero_iff.2 (hsv.trans_lt hv), ?_⟩
    rw [hβ _ (hsv.trans hv.le)]
    rw [hβ _ hv.le] at hm
    exact h.star b v (by linarith) hm s ⟨hs0, hs1⟩
  · rintro z ⟨hz, v, ⟨hv, hv0⟩, hvz⟩
    rw [InManifold.figure, hTs] at hz
    rw [mem_ball_zero_iff] at hv
    obtain ⟨d, hd, b', hb', c', rfl⟩ := hz
    replace hvz : β v = d.framed.proj := hvz
    have hdv : d.framed.proj = ψ b v := hvz.symm.trans (hβ v hv.le)
    obtain ⟨j, l, hl, rfl, -⟩ := (h.straight b d hd v (by linarith) hdv).2 hv0
    have hl' : l < 6 / 5 := (hnorm l j hl).symm.trans_lt hv
    obtain ⟨hcol, a, ha, hdir⟩ := key d hd j l hl hl' hdv
    obtain ⟨c'', hc'', hNv⟩ := hN (l • (p j : E3)) (by linarith)
    rw [← hev _ hv, ← hdv] at hNv
    refine ⟨⟨l • (p j : E3), _, _, _⟩, ⟨j, l, ⟨hl, hl'⟩, a, ha, b' * c'', mul_pos hb' hc'',
      c' * (if xor b (t j).2 then a else -a), rfl⟩, ?_⟩
    refine RibbonGraphB.sigma_tangent_ext hvz (Prod.ext hdir.symm (Prod.ext ?_ hcol.symm))
    show dmap β (l • (p j : E3)) ((b' * c'') • viewVec +
      (c' * (if xor b (t j).2 then a else -a)) • (p j : E3)) =
        b' • N d.framed.proj + c' • directionVec d
    rw [hNv, hdir, mul_smul, mul_smul, map_add, map_smul _ b', map_smul _ c']
  · rintro _ ⟨_, ⟨j, l, ⟨h1, hl'⟩, a', ha', b', hb', c', rfl⟩, rfl⟩
    have hl : 0 < l := by linarith
    obtain ⟨d, hd, hdv⟩ := mem_strandSet_iff.1 (h.covered b j l (by linarith) (by linarith))
    obtain ⟨hcol, a, ha, hdir⟩ := key d hd j l hl hl' hdv
    have hv : ‖l • (p j : E3)‖ < 6 / 5 := (hnorm l j hl).trans_lt hl'
    obtain ⟨c'', hc'', hNv⟩ := hN (l • (p j : E3)) (by linarith)
    rw [← hev _ hv, ← hdv] at hNv
    rw [InManifold.figure, hTs]
    have hε : ∀ x : ℝ, (if xor b (t j).2 then x else -x) = (if xor b (t j).2 then 1 else -1) * x :=
      fun x => by split_ifs <;> ring
    rw [hε] at hdir
    set ε : ℝ := if xor b (t j).2 then 1 else -1 with hεd
    have hεε : ε * ε = 1 := by rw [hεd]; split_ifs <;> norm_num
    have hdir' : (a' / a) • directionVec d = dmap β (l • (p j : E3)) ((ε * a') • (p j : E3)) := by
      rw [hdir, ← map_smul, smul_smul]
      congr 2
      field_simp
    refine ⟨_, smul_mem_ribbons hd (div_pos ha' ha), b' / c'', div_pos hb' hc'', c' * ε / a', ?_⟩
    refine RibbonGraphB.sigma_tangent_ext ((hβ _ hv.le).trans hdv.symm)
      (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
    · show dmap β (l • (p j : E3)) ((if xor b (t j).2 then a' else -a') • (p j : E3)) =
        (a' / a) • directionVec d
      rw [hε, hdir']
    · show dmap β (l • (p j : E3)) (b' • viewVec + c' • (p j : E3)) =
        (b' / c'') • N d.framed.proj + (c' * ε / a') • (a' / a) • directionVec d
      rw [hNv, hdir', ← map_smul, ← map_smul, ← map_add, smul_smul, smul_smul,
        div_mul_cancel₀ _ hc''.ne']
      congr 3
      rw [div_mul_eq_mul_div, mul_assoc c', ← mul_assoc ε ε, hεε, one_mul,
        mul_div_cancel_right₀ _ ha'.ne']
  · rintro w hw
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨v, ⟨hv, hv1⟩, hvq⟩
    rw [mem_ball_zero_iff] at hv hv1
    rw [hβ v hv.le] at hvq
    have hw' : w ∈ T.coupons := hw
    rw [hT.coupons_eq] at hw'
    obtain ⟨c, -, ρ, hwρ, -⟩ := hw'
    have hsq : ((ρ q : unitSquare) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨(ρ q).2.1.1, (ρ q).2.2.1⟩, ⟨(ρ q).2.1.2, (ρ q).2.2.2⟩⟩
    have hc : (Y (k b)).graph.coupon c (ρ q) = ψ b v := (hwρ q).symm.trans hvq.symm
    rcases h.coupon (k b) c with hm | hm
    · have h2 := hm _ hsq
      rw [hc, h.apply_mem_inBalls_iff (Iic_subset_Iic.2 (by norm_num)) (by linarith)] at h2
      have := mem_Iic.1 h2
      linarith
    · refine hm _ hsq ?_
      rw [hc, h.apply_mem_inBalls_iff Iio_subset_Iic_self (by linarith)]
      exact mem_Iio.2 (by linarith)

/-- **The classes agree outside the balls.** -/
theorem agreeOutside {i : ι} {T : InManifold (UnrolledWeightModule r) (orientationOf (Y i))}
    {T' : InManifold (UnrolledWeightModule r) (orientationOf X)}
    {w₁ : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hT : IsTripleOf (Y i) T w₁) (hT' : IsTripleOf X T' w)
    {j : (Y i).manifold.carrier → X.manifold.carrier}
    (hj : ∀ q ∉ inBalls k ψ (Iio 1) i, j q = e i q) :
    AgreeOutside (inBalls k ψ (Iio 1) i) j w₁ w := by
  have hsub : (T.support ∪ inBalls k ψ (Iio 1) i)ᶜ ⊆
      ((Y i).graph.image ∪ inBalls k ψ (Iic (1 / 2)) i)ᶜ := by
    rw [support_eq_image hT.isPictureOf, compl_subset_compl]
    refine union_subset_union_right _ ?_
    rintro q ⟨b, v, hv, hq⟩
    exact ⟨b, v, Iic_subset_Iio.2 (by norm_num) hv, hq⟩
  obtain ⟨f, g, hf, hg, hfg⟩ := (h.isExteriorMap i).omega
  have hjf : ∀ q (hq : q ∈ (T.support ∪ inBalls k ψ (Iio 1) i)ᶜ), j q = f ⟨q, hsub hq⟩ :=
    fun q hq => (hj q fun hm => hq (Or.inr hm)).trans (hf ⟨q, hsub hq⟩).symm
  refine agreeOutside_of_continuousOn ?_ (fun q hq => ?_) fun ι' κ hι hκ => ?_
  · refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (f := fun q :
      ↥(T.support ∪ inBalls k ψ (Iio 1) i)ᶜ => (f ⟨q, hsub q.2⟩ : X.manifold.carrier)) ?_
      fun q => (hjf q q.2).symm)
    fun_prop
  · rw [hjf q hq, support_eq_image hT'.isPictureOf]
    exact (f _).2
  · refine singularCohomologyB.eq_of_evalLoop_circleLoop_eq fun γ => ?_
    rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map]
    let γ₀ : C(Circle, ↥((Y i).graph.image ∪ inBalls k ψ (Iic (1 / 2)) i)ᶜ) :=
      ⟨fun z => ⟨γ z, hsub (γ z).2⟩, by fun_prop⟩
    have h1 := hT.omega_eq (g.comp γ₀) (ι'.comp γ) fun z => (hι _).trans (hg (γ₀ z)).symm
    have h2 := hT'.omega_eq (f.comp γ₀) (κ.comp γ) fun z => (hκ _).trans (hjf _ (γ z).2)
    have h3 := hfg (Canon.loopHomologyClass γ₀)
    rw [Canon.singularHomologyMap_loopHomologyClass, Canon.singularHomologyMap_loopHomologyClass,
      h1, h2] at h3
    exact h3.symm

/-- **Ribbon graphs and classes of the triples, glued along the two balls.** -/
theorem exists_sum (hn : n ≠ 0) {σ : E3 → E3} (hσ : ∀ v, ‖v‖ ≤ 6 / 5 → σ v = v)
    {j : ∀ i, (Y i).manifold.carrier → X.manifold.carrier}
    (hj : ∀ i, ∀ q ∉ inBalls k ψ (Iic (5 / 6)) i, j i q = e i q) :
    ∃ (T : ∀ i, InManifold (UnrolledWeightModule r) (orientationOf (Y i)))
      (w : ∀ i, singularCohomologyB ℤ ↥((T i).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (T' : InManifold (UnrolledWeightModule r) (orientationOf X))
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∀ i, IsTripleOf (Y i) (T i) (w i)) ∧ IsTripleOf X T' w' ∧
      (∀ b, IsCone (ψ b ∘ σ) (T (k b)).figure (fun j => ((t j).1, xor b (t j).2)) p
        fun _ => viewVec) ∧
      T'.figure = ⨆ i, outside (𝓡 3) (T i).figure (inBalls k ψ (Iio 1) i) (j i) ∧
      ∀ i, AgreeOutside (inBalls k ψ (Iio 1) i) (j i) (w i) w' := by
  obtain ⟨N, T, T', hT, hT', hN, hs⟩ := h.exists_graphs
  choose w hw using fun i => exists_isTripleOf (hT i).1
  obtain ⟨w', hw'⟩ := exists_isTripleOf hT'
  have hje : ∀ i, ∀ q ∉ inBalls k ψ (Iio 1) i, j i =ᶠ[𝓝 q] e i := fun i q hq => by
    have hq' : q ∉ inBalls k ψ (Iic (5 / 6)) i := fun ⟨b, v, hv, hqv⟩ =>
      hq ⟨b, v, Iic_subset_Iio.2 (by norm_num) hv, hqv⟩
    filter_upwards [(h.isClosed_inBalls i).isOpen_compl.mem_nhds hq'] using hj i
  refine ⟨T, w, T', w', hw, hw', fun b => h.isCone (hT _).1 (hT _).2 (hN b) hn fun v hv =>
    congrArg (ψ b) (hσ v hv), ?_, fun i => h.agreeOutside (hw i) hw' fun q hq =>
      (hje i q hq).eq_of_nhds⟩
  rw [InManifold.figure, hs, h.coupons_eq (fun i => (hT i).1) hT']
  refine Prod.ext (Eq.trans ?_ (Prod.fst_iSup _).symm) (Eq.trans ?_ (Prod.snd_iSup _).symm)
  · exact iUnion_congr fun i => (move_congr fun z hz => hje i _ hz.2).symm
  · refine iUnion_congr fun i => image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    exact (hje i _ fun hm => disjoint_left.1 hw.2 (mem_range_self q) hm).eq_of_nhds.symm

end IsStraightGluing

end Links5.SphereSum
