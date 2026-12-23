/-
Shadings of closed pictures on the sphere, and their tangles.
-/
import Canon.Lemmas.PlanarAlgebra.Sphere.SphereMap

/-!
# Closed pictures carried by homeomorphisms of the sphere

The regions of a closed picture on the sphere are shaded so that the shading changes across the
strings. So a homeomorphism of the sphere that carries the drawing of one closed picture onto that
of another one respects their shadings, if it does so at one point. Then it carries the tangle that
is cut out of the first drawing onto the tangle that is cut out of the second one.

## Main results

* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.isSphereShadedAt_apply_iff`: shadings are kept.
* `FurtherNotions.PlanarIsotopy.IsCutOut.isCarried`: tangles are carried onto each other.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour
open scoped OnePoint

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {Y Y' : Colour} {T : Picture X Y} {T' : Picture X Y'}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {b : Bool}

/-- The closed picture with drawing `S` and outer shading `b` is shaded at the point `q` of the
sphere. -/
def IsSphereShadedAt (b : Bool) (S : Set ℂ) (q : OnePoint ℂ) : Prop :=
  q.elim (b = true) (IsShadedAt b S)

/-- The shading of a closed picture on the sphere is locally constant off the drawing. -/
theorem IsRoundDrawing.eventually_isSphereShadedAt (h : IsRoundDrawing T v ρ S) (hY : Y.2 = 0)
    {q : OnePoint ℂ} (hq : q ∉ OnePoint.some '' S) :
    ∀ᶠ q' in 𝓝 q, (IsSphereShadedAt Y.1 S q' ↔ IsSphereShadedAt Y.1 S q) := by
  cases q with
  | infty =>
    rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, coclosedCompact_eq_cocompact]
    exact ⟨(tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)).mono fun z hz =>
      h.isShadedAt_iff_of_one_le hY hz, eventually_pure.2 Iff.rfl⟩
  | coe z =>
    rw [OnePoint.nhds_coe_eq, eventually_map]
    exact h.isDrawing.eventually_isShadedAt (valid_iff.1 T.valid).2
      fun hz => hq (mem_image_of_mem _ hz)

/-- The shading is constant on connected parts of the complement of the drawing. -/
theorem IsRoundDrawing.isSphereShadedAt_iff (h : IsRoundDrawing T v ρ S) (hY : Y.2 = 0)
    {C : Set (OnePoint ℂ)} (hC : IsPreconnected C) (hCS : C ⊆ (OnePoint.some '' S)ᶜ)
    {p q : OnePoint ℂ} (hp : p ∈ C) (hq : q ∈ C) :
    IsSphereShadedAt Y.1 S p ↔ IsSphereShadedAt Y.1 S q :=
  hC.induction₂ (fun x y => IsSphereShadedAt Y.1 S x ↔ IsSphereShadedAt Y.1 S y)
    (fun _ hx => nhdsWithin_le_nhds ((h.eventually_isSphereShadedAt hY (hCS hx)).mono
      fun _ h => h.symm)) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hp hq

/-- Near a point of the drawing which is not a vertex there is at most one region of each
shading. -/
theorem IsRoundDrawing.exists_isPreconnected (h : IsRoundDrawing T v ρ S) {z : ℂ} (hz : z ∈ S)
    (hv : ∀ i, v i ≠ z) : ∃ W ∈ 𝓝 (z : OnePoint ℂ), ∀ p ∈ W \ OnePoint.some '' S,
      ∀ q ∈ W \ OnePoint.some '' S, (IsSphereShadedAt Y.1 S p ↔ IsSphereShadedAt Y.1 S q) →
        ∃ C : Set (OnePoint ℂ), IsPreconnected C ∧ C ⊆ (OnePoint.some '' S)ᶜ ∧ p ∈ C ∧ q ∈ C := by
  obtain ⟨W, hW, h1⟩ := h.isDrawing.exists_connectedComponentIn (valid_iff.1 T.valid).2
    (fun i _ => hv i) hz univ_mem
  refine ⟨OnePoint.some '' W, OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 hW, ?_⟩
  rintro _ ⟨⟨p, hp, rfl⟩, hpS⟩ _ ⟨⟨q, hq, rfl⟩, hqS⟩ hpq
  have h2 : ∀ {p : ℂ}, (p : OnePoint ℂ) ∉ OnePoint.some '' S → p ∉ S := fun hp h =>
    hp (mem_image_of_mem _ h)
  refine ⟨OnePoint.some '' connectedComponentIn (univ \ S) p,
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn, ?_,
    mem_image_of_mem _ (mem_connectedComponentIn ⟨mem_univ p, h2 hpS⟩),
    mem_image_of_mem _ (h1 p ⟨hp, h2 hpS⟩ q ⟨hq, h2 hqS⟩ hpq)⟩
  rintro _ ⟨x, hx, rfl⟩ hxS
  exact (connectedComponentIn_subset _ _ hx).2 (OnePoint.coe_injective.mem_set_image.1 hxS)

/-- **Shadings are kept by homeomorphisms of the sphere.** A homeomorphism that carries the drawing
of one closed picture with its vertices onto that of another one respects the shadings at all
points, if it does so at one point. -/
theorem IsRoundDrawing.isSphereShadedAt_apply_iff (h : IsRoundDrawing T v ρ S)
    (h' : IsRoundDrawing T' v' ρ' S') (hY : Y.2 = 0) (hY' : Y'.2 = 0)
    (hΦ : ∀ q, Φ q ∈ OnePoint.some '' S' ↔ q ∈ OnePoint.some '' S) (hv : ∀ i, Φ (v i) = v' i)
    {p q : OnePoint ℂ} (hp : p ∉ OnePoint.some '' S)
    (hpΦ : IsSphereShadedAt Y.1 S p ↔ IsSphereShadedAt Y'.1 S' (Φ p))
    (hq : q ∉ OnePoint.some '' S) :
    IsSphereShadedAt Y.1 S q ↔ IsSphereShadedAt Y'.1 S' (Φ q) := by
  have : Finite ι :=
    finite_univ_iff.1 ((List.finite_toSet (discs T.word)).subset fun i _ => T.mem i)
  set F : Set (OnePoint ℂ) := OnePoint.some '' range v with hF
  have hFS : F ⊆ OnePoint.some '' S := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_image_of_mem _ ((h.mem_iff i _ (mem_closedBall_self (by linarith [h.pos i]))).2
      (Or.inl (sub_self _)))
  have hdense : ∀ {A : Set ℂ}, Dense A → Dense (OnePoint.some '' A) := fun hA =>
    OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe hA
  have hSc : ∀ A : Set ℂ, OnePoint.some '' Aᶜ ⊆ (OnePoint.some '' A)ᶜ := fun A =>
    image_compl_subset OnePoint.coe_injective
  have hFc : IsPreconnected Fᶜ := by
    have h1 : (range v).Countable := countable_range v
    refine ((h1.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).2
      |>.image _ OnePoint.continuous_coe.continuousOn).subset_closure (hSc _) ?_
    rw [(hdense (h1.dense_compl ℝ)).closure_eq]
    exact subset_univ _
  have hD : Dense (OnePoint.some '' S)ᶜ := (hdense h.isDrawing.dense_compl).mono (hSc S)
  set D : OnePoint ℂ → Prop := fun q =>
    IsSphereShadedAt Y.1 S q ↔ IsSphereShadedAt Y'.1 S' (Φ q) with hD'
  have hloc : ∀ x ∈ Fᶜ, ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W, a ∉ OnePoint.some '' S →
      b ∉ OnePoint.some '' S → D a → D b := by
    intro x hx
    by_cases hxS : x ∈ OnePoint.some '' S
    · obtain ⟨y, hy, hyx⟩ := (hΦ x).2 hxS
      obtain ⟨z, hz, rfl⟩ := hxS
      obtain ⟨W, hW, h1⟩ := h.exists_isPreconnected hz fun i hi =>
        hx (mem_image_of_mem _ ⟨i, hi⟩)
      obtain ⟨W', hW', h2⟩ := h'.exists_isPreconnected hy fun i hi => hx (by
        rw [← hi, ← hv, Φ.injective.eq_iff] at hyx
        exact hyx ▸ mem_image_of_mem _ ⟨i, rfl⟩)
      refine ⟨W ∩ Φ ⁻¹' W', inter_mem hW (Φ.continuous.continuousAt (hyx ▸ hW')), ?_⟩
      rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ haS hbS hDa
      have h3 : (IsSphereShadedAt Y.1 S a ↔ IsSphereShadedAt Y.1 S b) →
          (IsSphereShadedAt Y'.1 S' (Φ a) ↔ IsSphereShadedAt Y'.1 S' (Φ b)) := fun h3 => by
        obtain ⟨C, hC, hCS, haC, hbC⟩ := h1 a ⟨ha, haS⟩ b ⟨hb, hbS⟩ h3
        refine h'.isSphereShadedAt_iff hY' (hC.image Φ Φ.continuous.continuousOn) ?_
          (mem_image_of_mem _ haC) (mem_image_of_mem _ hbC)
        rintro _ ⟨c, hc, rfl⟩ hcS
        exact hCS hc ((hΦ c).1 hcS)
      have h4 : (IsSphereShadedAt Y'.1 S' (Φ a) ↔ IsSphereShadedAt Y'.1 S' (Φ b)) →
          (IsSphereShadedAt Y.1 S a ↔ IsSphereShadedAt Y.1 S b) := fun h4 => by
        obtain ⟨C, hC, hCS, haC, hbC⟩ := h2 _ ⟨ha', mt (hΦ a).1 haS⟩ _ ⟨hb', mt (hΦ b).1 hbS⟩ h4
        exact h.isSphereShadedAt_iff hY ((Φ.isPreconnected_preimage).2 hC)
          (fun c hc hcS => hCS hc ((hΦ c).2 hcS)) haC hbC
      simp only [hD'] at hDa ⊢
      tauto
    · refine ⟨_, (h.eventually_isSphereShadedAt hY hxS).and (Φ.continuous.continuousAt.eventually
        (h'.eventually_isSphereShadedAt hY' (mt (hΦ x).1 hxS))), ?_⟩
      rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ - - hDa
      exact (hb.trans ha.symm).trans (hDa.trans (ha'.trans hb'.symm))
  have hE : ∀ p ∈ Fᶜ, ∃ W ∈ 𝓝 p, ∀ q, W ∈ 𝓝 q →
      ((∀ᶠ u in 𝓝 q, u ∉ OnePoint.some '' S → D u) ↔ ∀ u ∈ W, u ∉ OnePoint.some '' S → D u) :=
    fun p hp => by
      obtain ⟨W, hW, h1⟩ := hloc p hp
      refine ⟨W, hW, fun q hq => ⟨fun h2 u hu huS => ?_, fun h2 => ?_⟩⟩
      · obtain ⟨a, haS, ha, ha'⟩ := hD.inter_nhds_nonempty (inter_mem hq h2)
        exact h1 a ha u hu haS huS (ha' haS)
      · filter_upwards [hq] with u hu using h2 u hu
  have hconst := hFc.induction₂ (fun p q => (∀ᶠ u in 𝓝 p, u ∉ OnePoint.some '' S → D u) ↔
    ∀ᶠ u in 𝓝 q, u ∉ OnePoint.some '' S → D u)
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (fun h => hp (hFS h)) fun h => hq (hFS h)
  · refine (hconst.1 ?_).self_of_nhds hq
    obtain ⟨W, hW, h1⟩ := hloc p fun h => hp (hFS h)
    filter_upwards [hW] with u hu huS using h1 p (mem_of_mem_nhds hW) u hu hp huS hpΦ
  · obtain ⟨W, hW, h1⟩ := hE p hp
    refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_mem_nhds_iff.2 hW] with q hq using (h1 p hW).trans (h1 q hq).symm

section CutOut

universe u

variable {L : ℕ → Type u} {P P' : LabelledPlanarTangle L} {e : ι ≃ Fin P.diagram.n}
  {e' : ι ≃ Fin P'.diagram.n} {R : PlanarTangle} {n : ℕ} {e₀ : ι ≃ Fin n}

/-- The black part of the sphere for the tangle that is cut out of a closed picture. -/
theorem IsCutOut.mem_sphereBlack_iff (h : IsCutOut T e₀ v ρ S R) (hY : Y.2 = 0)
    (hX : ∀ i, (X i).1 = false) {q : OnePoint ℂ} :
    sphereEquiv q ∈ R.sphereBlack ↔ q ∉ OnePoint.some '' S ∧
      (∀ i, q ∉ OnePoint.some '' closedBall (v i) (ρ i)) ∧ IsSphereShadedAt Y.1 S q := by
  have h1 : R.IsOuterBlack ↔ Y.1 = true := by
    have h2 := (h.ofPlanarTangle hY hX).colour_zero
    rw [Checks.LabelledTangle.isOuterBlack_iff ((congrArg Prod.snd h2).trans hY), h2]
  rw [PlanarTangle.sphereBlack, mem_union, mem_ofPred_eq, h1]
  cases q with
  | infty =>
    have h2 : ∀ A : Set ℂ, sphereEquiv ∞ ∉ toSphere '' A := fun A h2 =>
      range_toSphere.le (image_subset_range _ _ h2) rfl
    simp only [h2, false_or, not_false_eq_true, and_true, OnePoint.infty_notMem_image_coe,
      implies_true, true_and]
    rfl
  | coe z =>
    have h2 : ∀ A : Set ℂ, sphereEquiv z ∈ toSphere '' A ↔ z ∈ A := fun A =>
      toSphere_injective.mem_set_image
    have h3 : z ∈ R.diagram.complement ↔
        ‖z‖ < 1 ∧ z ∉ S ∧ ∀ i, z ∉ closedBall (v i) (ρ i) := by
      rw [h.toIsDiagramCutOut.complement_eq]
      simp
    simp only [h2, OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff]
    have h4 : IsSphereShadedAt Y.1 S z ↔ IsShadedAt Y.1 S z := Iff.rfl
    rw [h4]
    by_cases hz : ‖z‖ < 1
    · rw [or_iff_left fun h => h.2 hz]
      constructor
      · intro h5
        obtain ⟨-, h6, h7⟩ := h3.1 (R.black_sub h5)
        exact ⟨h6, h7, (h.mem_black z (R.black_sub h5)).1 h5⟩
      · rintro ⟨h6, h7, h8⟩
        exact (h.mem_black z (h3.2 ⟨hz, h6, h7⟩)).2 h8
    · rw [h.isShadedAt_iff_of_one_le hY (not_lt.1 hz), or_iff_right fun h5 =>
        hz (h3.1 (R.black_sub h5)).1]
      refine ⟨fun h5 => ⟨fun h6 => hz (by linarith [h.norm_lt hY h6]), fun i hi => hz
        (mem_ball_zero_iff.1 (h.subset_ball i (closedBall_subset_closedBall (by
          linarith [h.pos i]) hi))), h5.1⟩, fun h5 => ⟨h5.2.2, hz⟩⟩

/-- The strings of a tangle that is cut out of a drawing do not meet the open discs about the
vertices. -/
theorem IsCutOut.notMem_image_support (h : IsCutOut T e₀ v ρ S R) {i : ι} {q : OnePoint ℂ}
    (hq : q ∈ OnePoint.some '' ball (v i) (ρ i)) :
    q ∉ OnePoint.some '' R.diagram.curves.support := by
  obtain ⟨z, hz, rfl⟩ := hq
  rw [OnePoint.coe_injective.mem_set_image, h.support_eq]
  exact fun h1 => h1.2.2 (mem_iUnion_of_mem i hz)

/-- **The tangles that are cut out of two closed pictures** are carried onto each other by a
homeomorphism of the sphere which carries one drawing onto the other one and is a similarity on each
disc. -/
theorem IsCutOut.isCarried (h : IsCutOut T e v ρ S P.toPlanarTangle)
    (h' : IsCutOut T' e' v' ρ' S' P'.toPlanarTangle) (hY : Y.2 = 0) (hY' : Y'.2 = 0)
    (hX : ∀ i, (X i).1 = false) {g : TwoSphere ≃ₜ TwoSphere}
    (hg : g '' (toSphere '' S) = toSphere '' S')
    (hd : ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → g (toSphere (v i + ρ i * z)) = toSphere (v' i + ρ' i * z))
    {p : ℂ} (hp : g (toSphere p) = infinity) (hpY : IsShadedAt Y.1 S p ↔ Y'.1 = true)
    (hl : ∀ i, Checks.LabelledTangle.labels P (e i) = Checks.LabelledTangle.labels P' (e' i)) :
    P.IsCarried P' g (e.symm.trans e') := by
  -- subsets of the discs
  have hdisc : ∀ i, ∀ A A' : Set ℂ, A ⊆ closedBall (v i) (ρ i) → A' ⊆ closedBall (v' i) (ρ' i) →
      (∀ z : ℂ, v i + ρ i * z ∈ A ↔ v' i + ρ' i * z ∈ A') →
        g '' (toSphere '' A) = toSphere '' A' := by
    intro i A A' hA hA' hAA'
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨z, rfl, hz⟩ := IsSameDisc.exists_eq (h.pos i) (v i) a
      have h1 := mem_closedBall.1 (hA ha)
      rw [hz, mul_le_iff_le_one_right (h.pos i)] at h1
      exact ⟨_, (hAA' z).1 ha, (hd i z h1).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨z, rfl, hz⟩ := IsSameDisc.exists_eq (h'.pos i) (v' i) a
      have h1 := mem_closedBall.1 (hA' ha)
      rw [hz, mul_le_iff_le_one_right (h'.pos i)] at h1
      exact ⟨_, mem_image_of_mem _ ((hAA' z).2 ha), hd i z h1⟩
  have hball : ∀ i, g '' (toSphere '' ball (v i) (ρ i)) = toSphere '' ball (v' i) (ρ' i) :=
    fun i => hdisc i _ _ ball_subset_closedBall ball_subset_closedBall fun z => by
      rw [mem_ball, mem_ball, IsSameDisc.dist_eq (h.pos i), IsSameDisc.dist_eq (h'.pos i),
        mul_lt_iff_lt_one_right (h.pos i), mul_lt_iff_lt_one_right (h'.pos i)]
  have hclosed : ∀ i, g '' (toSphere '' closedBall (v i) (ρ i)) =
      toSphere '' closedBall (v' i) (ρ' i) :=
    fun i => hdisc i _ _ subset_rfl subset_rfl fun z => by
      rw [mem_closedBall, mem_closedBall, IsSameDisc.dist_eq (h.pos i),
        IsSameDisc.dist_eq (h'.pos i), mul_le_iff_le_one_right (h.pos i),
        mul_le_iff_le_one_right (h'.pos i)]
  -- the map of the plane with a point at infinity
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ q,
      sphereEquiv (Φ q) = g (sphereEquiv q) :=
    ⟨sphereEquiv.trans (g.trans sphereEquiv.symm), fun q => by simp⟩
  have himg : ∀ (B : Set ℂ) (q : OnePoint ℂ),
      q ∈ OnePoint.some '' B ↔ sphereEquiv q ∈ toSphere '' B := fun B q => by
    rw [← sphereEquiv.injective.mem_set_image, image_image]
    rfl
  have key : ∀ {A A' : Set ℂ}, g '' (toSphere '' A) = toSphere '' A' → ∀ q,
      Φ q ∈ OnePoint.some '' A' ↔ q ∈ OnePoint.some '' A := fun hA q => by
    rw [himg, himg, hΦ, ← hA, g.injective.mem_set_image]
  refine ⟨?_, ?_, fun j => ?_⟩
  · have h1 : ∀ q, Φ q ∈ OnePoint.some '' P'.diagram.curves.support ↔
        q ∈ OnePoint.some '' P.diagram.curves.support := fun q => by
      by_cases hq : ∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)
      · rw [h.mem_image_support_iff hY hq, h'.mem_image_support_iff hY' fun i => by
          rw [key (hball i)]; exact hq i, key hg]
      · push Not at hq
        obtain ⟨i, hi⟩ := hq
        exact iff_of_false (h'.notMem_image_support ((key (hball i) q).2 hi))
          (h.notMem_image_support hi)
    ext x
    obtain ⟨y, rfl⟩ := g.surjective x
    obtain ⟨q, rfl⟩ := sphereEquiv.surjective y
    rw [g.injective.mem_set_image, ← hΦ, ← himg, ← himg, h1]
  · ext x
    obtain ⟨y, rfl⟩ := g.surjective x
    obtain ⟨q, rfl⟩ := sphereEquiv.surjective y
    rw [g.injective.mem_set_image, ← hΦ, h.mem_sphereBlack_iff hY hX,
      h'.mem_sphereBlack_iff hY' hX, key hg]
    simp only [key (hclosed _)]
    refine and_congr_right fun hq => and_congr_right fun _ => ?_
    have hv : ∀ i, Φ (v i) = v' i := fun i => sphereEquiv.injective ((hΦ _).trans (by
      have h1 := hd i 0 (by simp)
      rwa [mul_zero, mul_zero, add_zero, add_zero] at h1))
    have hpΦ : Φ p = ∞ := sphereEquiv.injective ((hΦ _).trans hp)
    refine h.isSphereShadedAt_apply_iff h'.toIsRoundDrawing hY hY' (key hg) hv (p := p) ?_ ?_ hq
    · rw [← key hg, hpΦ]
      exact OnePoint.infty_notMem_image_coe
    · rw [hpΦ]
      exact hpY
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.trans_apply, e.symm_apply_apply]
    have h1 := h.disc_eq i (e i).succ rfl
    have h2 := h'.disc_eq i (e' i).succ rfl
    obtain ⟨τ, -, hτ, -, -, h3⟩ := (h.isSameDisc h' (i := i) (j := (e i).succ) (j' := (e' i).succ)
      rfl rfl).exists_similarity_image (congrArg Sigma.fst (hl i))
    have h4 : ∀ (R : PlanarTangle) (j : Fin (R.diagram.n + 1)), R.star j ⊆ R.diagram.disc j :=
      fun R j z hz => image_mono sphere_subset_closedBall (star_eq R hz).1.1
    refine ⟨by rw [h1, h2, hclosed], hdisc i _ _ (h1 ▸ h4 _ _) (h2 ▸ h4 _ _) fun z => ?_, hl i⟩
    rw [← h3, ← hτ, τ.injective.mem_set_image]

end CutOut

end FurtherNotions.PlanarIsotopy
