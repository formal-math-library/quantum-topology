/-
A surface of genus zero with one boundary circle is a closed disc.
-/
import Canon.Lemmas.Schoenflies.Unbounded
import Canon.Lemmas.Schoenflies.Inversion
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Surface.DiscType

/-!
# The complement of an open disc in a sphere is a closed disc

Let `F` be an open embedding of a real normed space `E` with compact closed balls into itself.
The image of the unit sphere is a bicollared sphere, and by the generalized Schoenflies theorem of
`Canon.Lemmas.Schoenflies` its unbounded side, the complement of the image of the open unit ball,
is an embedded copy of the exterior `{z | 1 ≤ ‖z‖}`.  Adding the point at infinity turns the
exterior into a closed ball.  So in a sphere the complement of an embedded open disc is a closed
disc, and a surface of type `(0, 1, 0)` is homeomorphic to the closed unit disc of the plane.

## Main results

* `Schoenflies.exists_isClosedEmbedding_compl_image_ball`: the complement of an embedded open ball
  in `E` is an embedded exterior.
* `Schoenflies.exists_isEmbedding_exterior_closedBall`: the inversion embeds the exterior in the
  closed unit ball, missing the centre only.
* `Schoenflies.nonempty_homeomorph_closedBall_compl_image_ball`: in a compact Hausdorff space
  which is `E` with one more point, the complement of an embedded open ball is a closed ball.
* `Surface.IsOfType.nonempty_homeomorph_closedBall`: a space of type `(0, 1, 0)` is homeomorphic
  to the closed unit disc of the plane, the converse of `Surface.isOfType_closedBall_euclidean`.
-/

open Set Metric Topology Filter

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential polar coordinates: `(s, t) ↦ exp t • s` is an open embedding of the cylinder over
the unit sphere into the space. -/
theorem isOpenEmbedding_exp_smul :
    IsOpenEmbedding fun q : sphere (0 : E) 1 × ℝ => Real.exp q.2 • (q.1 : E) := by
  have h1 : IsOpenEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have h2 := h1.comp ((homeomorphUnitSphereProd E).symm.isOpenEmbedding.comp
    ((Homeomorph.refl (sphere (0 : E) 1)).prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)
  have h3 : (fun q : sphere (0 : E) 1 × ℝ => Real.exp q.2 • (q.1 : E)) =
      Subtype.val ∘ (homeomorphUnitSphereProd E).symm ∘
        ((Homeomorph.refl (sphere (0 : E) 1)).prodCongr Real.expOrderIso.toHomeomorph) := by
    funext q
    simp
  rw [h3]
  exact h2

/-- A nonzero vector in exponential polar coordinates. -/
theorem exists_eq_exp_log_norm_smul {w : E} (hw : w ≠ 0) :
    ∃ s : sphere (0 : E) 1, w = Real.exp (Real.log ‖w‖) • (s : E) := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [Real.exp_log hpos, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **The complement of an embedded open ball is an embedded exterior.**  Let `F` be an open
embedding of a nontrivial real normed space with compact closed balls into itself.  Then the
complement of the image of the open unit ball is the image of a closed embedding of the exterior
`{z | 1 ≤ ‖z‖}` of the open unit ball, which agrees with `F` on the unit sphere. -/
theorem exists_isClosedEmbedding_compl_image_ball [ProperSpace E] [Nontrivial E] {F : E → E}
    (hF : IsOpenEmbedding F) :
    ∃ e : {z : E // 1 ≤ ‖z‖} → E, IsClosedEmbedding e ∧ range e = (F '' ball 0 1)ᶜ ∧
      ∀ (z : E) (hz : ‖z‖ = 1), e ⟨z, hz.ge⟩ = F z := by
  set c : sphere (0 : E) 1 × ℝ → E := fun q => F (Real.exp q.2 • (q.1 : E)) with hc
  have hcemb : IsOpenEmbedding c := hF.comp isOpenEmbedding_exp_smul
  have hnorm : ∀ (s : sphere (0 : E) 1) (t : ℝ), ‖Real.exp t • (s : E)‖ = Real.exp t := by
    intro s t
    rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)]
  -- the two sides of the collar
  have hA : IsClosed (F '' closedBall 0 (Real.exp (-1))) :=
    ((isCompact_closedBall (0 : E) _).image hF.continuous).isClosed
  have hB : IsClosed (F '' ball 0 (Real.exp 1))ᶜ :=
    (hF.isOpenMap _ isOpen_ball).isClosed_compl
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have hAB : Disjoint (F '' closedBall 0 (Real.exp (-1))) (F '' ball 0 (Real.exp 1))ᶜ := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hnot
    exact hnot ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hlt), rfl⟩
  have hcover : F '' closedBall 0 (Real.exp (-1)) ∪ (F '' ball 0 (Real.exp 1))ᶜ =
      (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
    ext x
    constructor
    · rintro (⟨w, hw, rfl⟩ | hx) ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩
      · have h1 : Real.exp t • (s : E) = w := hF.injective hst
        have h2 : ‖w‖ ≤ Real.exp (-1) := mem_closedBall_zero_iff.1 hw
        rw [← h1, hnorm] at h2
        exact absurd (Real.exp_le_exp.1 h2) (not_le.2 ht.1)
      · refine hx ⟨Real.exp t • (s : E), ?_, hst⟩
        rw [mem_ball_zero_iff, hnorm]
        exact Real.exp_lt_exp.2 ht.2
    · intro hx
      by_contra hcon
      rw [mem_union, not_or, mem_compl_iff, not_not] at hcon
      obtain ⟨hxA, w, hw, rfl⟩ := hcon
      have hw1 : Real.exp (-1) < ‖w‖ := by
        by_contra hle
        exact hxA ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hw1)
      obtain ⟨s, hs⟩ := exists_eq_exp_log_norm_smul hw0
      refine hx ⟨(s, Real.log ‖w‖), ⟨mem_univ _, ?_, ?_⟩, by rw [hc]; simp only; rw [← hs]⟩
      · rw [Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw0)]
        exact hw1
      · rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)]
        exact mem_ball_zero_iff.1 hw
  have hcA : c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ F '' closedBall 0 (Real.exp (-1)) := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨Real.exp t • (s : E), ?_, rfl⟩
    rw [mem_closedBall_zero_iff, hnorm]
    exact Real.exp_le_exp.2 ht
  have hcB : c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ (F '' ball 0 (Real.exp 1))ᶜ := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨w, hw, hwst⟩
    have h1 : w = Real.exp t • (s : E) := hF.injective hwst
    rw [h1, mem_ball_zero_iff, hnorm] at hw
    exact absurd (Real.exp_lt_exp.1 hw) (not_lt.2 ht)
  have hbdd : Bornology.IsBounded (F '' closedBall 0 (Real.exp (-1))) :=
    ((isCompact_closedBall (0 : E) _).image hF.continuous).isBounded
  obtain ⟨e, he, hrange, hsph⟩ :=
    exists_isClosedEmbedding_of_unbounded_side hcemb hA hB hAB hcover hcA hcB hbdd
  refine ⟨e, he, ?_, fun z hz => ?_⟩
  swap
  · rw [hsph z hz, hc]
    simp
  rw [hrange]
  ext x
  constructor
  · rintro (hx | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩) ⟨w, hw, hwx⟩
    · exact hx ⟨w, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw).trans
        (by simp)), hwx⟩
    · have h1 : w = Real.exp t • (s : E) := hF.injective hwx
      rw [h1, mem_ball_zero_iff, hnorm] at hw
      have : Real.exp t < Real.exp 0 := by simpa using hw
      exact absurd (Real.exp_lt_exp.1 this) (not_lt.2 ht.1)
  · intro hx
    by_cases hxB : x ∈ (F '' ball 0 (Real.exp 1))ᶜ
    · exact Or.inl hxB
    · rw [mem_compl_iff, not_not] at hxB
      obtain ⟨w, hw, rfl⟩ := hxB
      have hw1 : 1 ≤ ‖w‖ := by
        by_contra hlt1
        exact hx ⟨w, mem_ball_zero_iff.2 (not_le.1 hlt1), rfl⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hw1)
      obtain ⟨s, hs⟩ := exists_eq_exp_log_norm_smul hw0
      refine Or.inr ⟨(s, Real.log ‖w‖), ⟨mem_univ _, ?_, ?_⟩, by rw [hc]; simp only; rw [← hs]⟩
      · exact Real.log_nonneg hw1
      · rw [Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)]
        exact (mem_ball_zero_iff.1 hw).le

/-- The inversion in the unit sphere embeds the exterior `{z | 1 ≤ ‖z‖}` of the open unit ball
into the closed unit ball, and misses exactly the centre. -/
theorem exists_isEmbedding_exterior_closedBall :
    ∃ f : {z : E // 1 ≤ ‖z‖} → closedBall (0 : E) 1, IsEmbedding f ∧
      range f = {⟨0, mem_closedBall_self zero_le_one⟩}ᶜ := by
  have hn : ∀ y : E, ‖unitInversion 0 y‖ = ‖y‖⁻¹ := fun y => by
    simpa using norm_unitInversion_sub 0 y
  have hinv : ∀ y : E, unitInversion 0 (unitInversion 0 y) = y := unitInversion_involutive 0
  have hne : ∀ y : E, y ≠ 0 → unitInversion 0 y ≠ 0 := fun y hy h =>
    hy (unitInversion_eq_center_iff.1 h)
  have h1 : ∀ z : {z : E // 1 ≤ ‖z‖},
      unitInversion 0 (z : E) ≠ 0 ∧ ‖unitInversion 0 (z : E)‖ ≤ 1 := fun z =>
    ⟨hne _ (norm_pos_iff.1 (zero_lt_one.trans_le z.2)), by
      rw [hn]
      exact inv_le_one_of_one_le₀ z.2⟩
  have h2 : ∀ w : {w : E // w ≠ 0 ∧ ‖w‖ ≤ 1}, 1 ≤ ‖unitInversion 0 (w : E)‖ := fun w => by
    rw [hn]
    exact (one_le_inv₀ (norm_pos_iff.2 w.2.1)).2 w.2.2
  let e₁ : {z : E // 1 ≤ ‖z‖} ≃ₜ {w : E // w ≠ 0 ∧ ‖w‖ ≤ 1} :=
    { toFun := fun z => ⟨unitInversion 0 z, h1 z⟩
      invFun := fun w => ⟨unitInversion 0 w, h2 w⟩
      left_inv := fun z => Subtype.ext (hinv z)
      right_inv := fun w => Subtype.ext (hinv w)
      continuous_toFun := ((continuousOn_unitInversion 0).comp_continuous continuous_subtype_val
        fun z => norm_pos_iff.1 (zero_lt_one.trans_le z.2)).subtype_mk h1
      continuous_invFun := ((continuousOn_unitInversion 0).comp_continuous continuous_subtype_val
        fun w => w.2.1).subtype_mk h2 }
  refine ⟨fun z => ⟨(e₁ z).1, mem_closedBall_zero_iff.2 (e₁ z).2.2⟩, ?_, ?_⟩
  · exact (IsEmbedding.subtypeVal.comp e₁.isEmbedding).codRestrict _ _
  · ext w
    constructor
    · rintro ⟨z, rfl⟩ h
      exact (e₁ z).2.1 (congrArg Subtype.val h)
    · intro hw
      have hw0 : (w : E) ≠ 0 := fun h => hw (Subtype.ext h)
      refine ⟨e₁.symm ⟨w, hw0, mem_closedBall_zero_iff.1 w.2⟩, Subtype.ext ?_⟩
      change ((e₁ (e₁.symm ⟨w, hw0, mem_closedBall_zero_iff.1 w.2⟩) :
        {w : E // w ≠ 0 ∧ ‖w‖ ≤ 1}) : E) = w
      rw [e₁.apply_symm_apply]

/-- **The complement of an open disc in a sphere is a closed disc.**  Let `X` be a compact
Hausdorff space and `M` a point of `X` whose complement is homeomorphic to a nontrivial real
normed space `E` with compact closed balls (so `X` is a sphere), and let `d` be an open embedding
of `E` into `X` that misses `M`.  Then the complement in `X` of the image of the open unit ball
is homeomorphic to the closed unit ball of `E`. -/
theorem nonempty_homeomorph_closedBall_compl_image_ball [ProperSpace E] [Nontrivial E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {d : E → X}
    (hd : IsOpenEmbedding d) {M : X} (hM : M ∉ range d) (σ : ({M}ᶜ : Set X) ≃ₜ E) :
    Nonempty (↥(d '' ball (0 : E) 1)ᶜ ≃ₜ closedBall (0 : E) 1) := by
  have hdM : ∀ w, d w ∈ ({M}ᶜ : Set X) := fun w h => hM ⟨w, h⟩
  set F : E → E := fun w => σ ⟨d w, hdM w⟩ with hF
  have hFemb : IsOpenEmbedding F := by
    have h1 : IsOpenEmbedding (fun w => (⟨d w, hdM w⟩ : ({M}ᶜ : Set X))) := by
      refine ⟨hd.isEmbedding.codRestrict _ hdM, ?_⟩
      have : range (fun w => (⟨d w, hdM w⟩ : ({M}ᶜ : Set X))) = Subtype.val ⁻¹' range d := by
        ext q
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨w, rfl⟩
        · rintro ⟨w, hw⟩
          exact ⟨w, Subtype.ext hw⟩
      rw [this]
      exact hd.isOpen_range.preimage continuous_subtype_val
    exact σ.isOpenEmbedding.comp h1
  obtain ⟨e, he, hrange, -⟩ := exists_isClosedEmbedding_compl_image_ball hFemb
  -- the complement of the open disc
  have hQclosed : IsClosed (d '' ball (0 : E) 1)ᶜ := (hd.isOpenMap _ isOpen_ball).isClosed_compl
  have hQc : CompactSpace ↥(d '' ball (0 : E) 1)ᶜ :=
    isCompact_iff_compactSpace.1 hQclosed.isCompact
  have hMQ : M ∈ (d '' ball (0 : E) 1)ᶜ := fun ⟨w, _, hw⟩ => hM ⟨w, hw⟩
  have hk : ∀ z, ((σ.symm (e z) : ({M}ᶜ : Set X)) : X) ∈ (d '' ball (0 : E) 1)ᶜ := by
    rintro z ⟨w, hw, hwz⟩
    have hez : e z ∈ (F '' ball 0 1)ᶜ := hrange ▸ mem_range_self z
    refine hez ⟨w, hw, ?_⟩
    have h1 : (⟨d w, hdM w⟩ : ({M}ᶜ : Set X)) = σ.symm (e z) := Subtype.ext hwz
    rw [hF]
    simp only
    rw [h1, σ.apply_symm_apply]
  let k : {z : E // 1 ≤ ‖z‖} → ↥(d '' ball (0 : E) 1)ᶜ := fun z => ⟨(σ.symm (e z)).1, hk z⟩
  have hkemb : IsEmbedding k :=
    ((IsEmbedding.subtypeVal.comp σ.symm.isEmbedding).comp he.isEmbedding).codRestrict _ hk
  have hkrange : range k = {⟨M, hMQ⟩}ᶜ := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩ h
      exact (σ.symm (e z)).2 (congrArg Subtype.val h)
    · intro hq
      have hqM : (q : X) ∈ ({M}ᶜ : Set X) := fun h => hq (Subtype.ext h)
      have hmem : σ ⟨q, hqM⟩ ∈ range e := by
        rw [hrange]
        rintro ⟨w, hw, hwq⟩
        have h1 : (⟨d w, hdM w⟩ : ({M}ᶜ : Set X)) = ⟨q, hqM⟩ := σ.injective hwq
        exact q.2 ⟨w, hw, congrArg Subtype.val h1⟩
      obtain ⟨z, hz⟩ := hmem
      refine ⟨z, Subtype.ext ?_⟩
      change ((σ.symm (e z) : ({M}ᶜ : Set X)) : X) = q
      rw [hz, σ.symm_apply_apply]
  obtain ⟨f, hf, hfrange⟩ := exists_isEmbedding_exterior_closedBall (E := E)
  have hBc : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq _ k hkemb hkrange).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq _ f hf hfrange)⟩

end Schoenflies

namespace Surface

/-- The unit sphere of `ℝ³` minus a point is homeomorphic to the plane, by the stereographic
projection from that point. -/
theorem nonempty_homeomorph_compl_singleton_sphere
    (M : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (({M}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin 2)) := by
  have hv : ‖(M : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 M.2
  have hsrc : (stereographic hv).source = {M}ᶜ := by rw [stereographic_source]
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hne : (M : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by simp [h] at hv
  have hfin : Module.finrank ℝ (ℝ ∙ (M : EuclideanSpace ℝ (Fin 3)))ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hne
  let L : (ℝ ∙ (M : EuclideanSpace ℝ (Fin 3)))ᗮ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hfin]; simp)
  exact ⟨(Homeomorph.setCongr hsrc.symm).trans ((stereographic hv).toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic_target hv)).trans
      ((Homeomorph.Set.univ _).trans L.toHomeomorph)))⟩

/-- **A surface of genus zero with one boundary circle is a closed disc.**  A space of type
`(0, 1, 0)`, that is, homeomorphic to the sphere with one open disc removed, is homeomorphic to
the closed unit disc of the plane.  This is the two-dimensional Schoenflies theorem for the
bicollared circle bounding the removed disc. -/
theorem IsOfType.nonempty_homeomorph_closedBall {S : Type*} [TopologicalSpace S]
    (h : IsOfType S 0 1 0) :
    Nonempty (S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  let Φ : ↥(standard 0) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr standard_zero_eq_sphere
  set d : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Φ ∘ D 0 with hd'
  have hd : IsOpenEmbedding d := Φ.isOpenEmbedding.comp (hD 0)
  obtain ⟨M, hM⟩ : ∃ M, M ∉ range d := by
    by_contra hcon
    push Not at hcon
    have hsurj : range d = univ := eq_univ_of_forall hcon
    have hcomp : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hd.isEmbedding.isCompact_iff, image_univ, hsurj]
      exact isCompact_univ
    exact noncompact_univ (EuclideanSpace ℝ (Fin 2)) hcomp
  obtain ⟨σ⟩ := nonempty_homeomorph_compl_singleton_sphere M
  obtain ⟨g⟩ := Schoenflies.nonempty_homeomorph_closedBall_compl_image_ball hd hM σ
  have hset : Φ '' ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard 0)))ᶜ = (d '' ball 0 1)ᶜ := by
    have hU : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 :=
      iSup_unique _
    rw [image_compl_eq Φ.bijective, hP', Finset.coe_empty, union_empty, hU, image_image]
    rfl
  exact ⟨e.trans ((Φ.image _).trans ((Homeomorph.setCongr hset).trans g))⟩

end Surface
