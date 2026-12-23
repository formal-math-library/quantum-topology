import Canon.Lemmas.MainEquivalence.DeepBundles.FirstCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedLogarithm
import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix

/-!
# Global points of a twisted unipotent radical

Let `M` be the subgroup of an affine group that is fixed by a cocharacter, over a field of
characteristic zero. A torsor under `M` twists the unipotent radical of the attractor. The logarithm
of a point of the twisted radical is a section of the bundle of the positive part of the Lie
algebra, so there are no global points if this bundle has no global sections.

## Main results

* `MainEquivalence.exists_subgroupTangent_log_eq`: the logarithm as a section.
* `MainEquivalence.eq_one_of_mapTwisted_eq`: there are no global points.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra RightComodule SatakeTheory.Parabolic
open scoped TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {c : Fin n → Fin n → H}

/-- The adjoint action on tangent vectors, in a basis of the Lie algebra. -/
theorem tangentAdjoint_formOfRow (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    {R : Type u} [CommRing R] [Algebra k R] (g : Points k H R) {D : tangentSpace k H R}
    {w : Fin n → R} (hD : (D : H →ₗ[k] R) = formOfRow b w) :
    (tangentAdjoint g D : H →ₗ[k] R) = formOfRow b fun i ↦ ∑ j, w j * pointHom g (c i j) := by
  refine LinearMap.ext fun f ↦ ?_
  have key (z : H ⊗[k] H) : (Algebra.TensorProduct.lift (tangentAlgHom D)
      ((inlAlgHom k R).comp (pointHom g)) (fun _ _ => Commute.all _ _) z).snd =
        ∑ j, w j * pointHom g (TensorProduct.lid k H
          ((PointDerivation.toForm k H (b j)).rTensor H z)) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy, mul_add,
        Finset.sum_add_distrib]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, TrivSqZeroExt.snd_mul, snd_tangentAlgHom, hD,
        formOfRow_apply]
      simp [Finset.mul_sum, Algebra.smul_def, mul_comm, mul_left_comm]
  rw [tangentAdjoint_apply, key, ← conjugationAlgHom_eq_conjugationCoaction, formOfRow_apply]
  simp only [← conjugatedForm_apply, conjugatedForm_basis b hc, map_sum, map_smul, Finset.mul_sum,
    Finset.smul_sum, mul_smul_comm]
  exact Finset.sum_comm

omit [Algebra.FiniteType k H] in
/-- The row of a tangent vector of a subgroup is natural. -/
theorem subgroupTangent_tangentBaseChange {J : Ideal H} [J.IsHopfIdeal k] {R S : Type u}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    {D : tangentSpace k (H ⧸ J) R} {w : Fin n → R}
    (hD : formOfRow b w = (subgroupTangent J D : H →ₗ[k] R)) :
    (subgroupTangent J (tangentBaseChange φ D) : H →ₗ[k] S) = formOfRow b (φ ∘ w) := by
  rw [← comp_formOfRow, hD]
  rfl

variable [CharZero k] [AddCommGroup X] [DecidableEq X] {T : CharacterAction k H X} {l : X →+ ℤ}
  {B : Type u} [CommRing B] [Algebra k B] {V : AffineTorsor k (H ⧸ fixedIdeal T l) B}

/-- **The logarithm of a point of the twisted radical is a section of the adjoint bundle.** -/
theorem exists_subgroupTangent_log_eq (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    (g : radicalPoints V) :
    ∃ w : Fin n → V, (subgroupTangent (unipotentIdeal T l)
      ((isPositiveGrading_unipotent T l).log (unipotentPart g)) : H →ₗ[k] V) = formOfRow b w ∧
        ∀ i, V.coaction.coact (w i) =
          ∑ j, w j ⊗ₜ[k] Ideal.Quotient.mk (fixedIdeal T l) (antipode k (c i j)) := by
  have hA := isPositiveGrading_unipotent T l
  obtain ⟨w, hw, -⟩ := exists_formOfRow_eq b (δ := (subgroupTangent (unipotentIdeal T l)
    (hA.log (unipotentPart g)) : H →ₗ[k] V)) fun x y ↦ by
      rw [(subgroupTangent (unipotentIdeal T l) (hA.log (unipotentPart g))).2 x y, Algebra.smul_def,
        Algebra.smul_def, mul_comm _ (algebraMap k V _)]
  refine ⟨w, hw.symm, fun i ↦ ?_⟩
  let ι : V →ₐ[k] V ⊗[k] (H ⧸ fixedIdeal T l) := Algebra.TensorProduct.includeLeft
  let t := subgroupPoints (fixedIdeal T l) (structurePoint V)
  have h : subgroupPoints (unipotentIdeal T l) (pointsMap k _ V.isAlgebraCoaction.algHom
      (unipotentPart g)) = t⁻¹ * subgroupPoints (unipotentIdeal T l) (pointsMap k _ ι
        (unipotentPart g)) * t⁻¹⁻¹ := by
    have h := congrArg (subgroupPoints (attractorIdeal T l)) (mem_twistedPoints_iff.1 g.2).2
    rw [map_mul, map_mul, map_inv, subgroupPoints_comap_inclusionHom, ← comap_unipotentPart,
      Points.pointsMap_comap, Points.pointsMap_comap, subgroupPoints_comap_inclusionHom,
      subgroupPoints_comap_inclusionHom] at h
    rwa [inv_inv]
  have h₁ := subgroupTangent_log _ hA h
  rw [hA.log_pointsMap, hA.log_pointsMap] at h₁
  have h₃ := (subgroupTangent_tangentBaseChange V.isAlgebraCoaction.algHom hw).symm.trans
    ((congrArg Subtype.val h₁).trans
      (tangentAdjoint_formOfRow hc t⁻¹ (subgroupTangent_tangentBaseChange ι hw)))
  refine (congrFun (formOfRow_injective b h₃) i).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [pointHom_inv]
  change (w j ⊗ₜ[k] 1) * (1 ⊗ₜ[k] Ideal.Quotient.mk (fixedIdeal T l) (antipode k (c i j))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit [CharZero k] in
/-- A tangent vector of the unipotent radical has no coordinates of degree at most zero. -/
theorem eq_zero_of_subgroupTangent_eq {R : Type u} [CommRing R] [Algebra k R] {y : Fin n → X}
    (hb : ∀ j, IsHomogeneous T (b j) (y j)) {D : tangentSpace k (H ⧸ unipotentIdeal T l) R}
    {w : Fin n → R} (hD : (subgroupTangent (unipotentIdeal T l) D : H →ₗ[k] R) = formOfRow b w)
    {j : Fin n} (hj : l (y j) ≤ 0) : w j = 0 := by
  classical
  have hA := isPositiveGrading_unipotent T l
  let w' (j : Fin n) : R := if l (y j) ≤ 0 then 0 else w j
  suffices h : formOfRow b w' = formOfRow b w by
    have := congrFun (formOfRow_injective b h) j
    rw [← this]
    exact if_pos hj
  refine linearMap_ext_grading T fun x a ha ↦ ?_
  by_cases hx : l x ≤ 0
  · have h₀ : formOfRow b w a = 0 := by
      have ha' := mk_mem_grading (isStable_unipotentIdeal T l) ha
      rw [← hD, subgroupTangent_apply]
      by_cases h0 : x = 0
      · subst h0
        obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hA.zero_le ha')
        rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, tangentSpace_apply_one, smul_zero]
      · rw [hA.eq_bot x h0 hx, Submodule.mem_bot] at ha'
        rw [ha', map_zero]
    rw [h₀, formOfRow_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : x = y i
    · rw [show w' i = 0 from if_pos (hi ▸ hx), smul_zero]
    · rw [hb i x hi a ha, zero_smul]
  · rw [formOfRow_apply, formOfRow_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x = y i
    · rw [show w' i = w i from if_neg (hi ▸ hx)]
    · rw [hb i x hi a ha, zero_smul, zero_smul]

omit [Algebra.FiniteType k H] in
/-- A point of the twisted radical is trivial if its logarithm has no coordinates. -/
theorem eq_one_of_subgroupTangent_eq {g : radicalPoints V} {w : Fin n → V}
    (h : (subgroupTangent (unipotentIdeal T l)
      ((isPositiveGrading_unipotent T l).log (unipotentPart g)) : H →ₗ[k] V) = formOfRow b w)
    (hw : w = 0) : g = 1 := by
  have hA := isPositiveGrading_unipotent T l
  have h₀ : subgroupTangent (unipotentIdeal T l) (hA.log (unipotentPart g)) = 0 :=
    Subtype.ext (h.trans (by rw [hw, map_zero]; rfl))
  have h₁ : unipotentPart g = 1 := hA.log_injective (by
    rw [hA.log_one]
    exact subgroupTangent_injective _ (h₀.trans (map_zero _).symm))
  refine Subtype.ext ?_
  rw [← comap_unipotentPart, h₁, map_one]
  rfl

variable {m : ℕ} {s : Fin m → Fin n} {y : Fin n → X}

omit [Algebra.FiniteType k H] [CharZero k] [DecidableEq X] in
/-- The coordinates of positive degree of a logarithm are a section of a bundle. -/
theorem comp_mem_rows (hs : Function.Injective s) {w : Fin n → V}
    (hw : ∀ i, V.coaction.coact (w i) =
      ∑ j, w j ⊗ₜ[k] Ideal.Quotient.mk (fixedIdeal T l) (antipode k (c i j)))
    (h : ∀ i, i ∉ Set.range s → w i = 0) : w ∘ s ∈ V.rows fun i j ↦ inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal T l) (normalComatrix T l c s i j) := by
  refine (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ (hw (s j)).trans ?_
  refine (Fintype.sum_of_injective s hs _ _ (fun i hi ↦ ?_) fun i ↦ ?_).symm
  · rw [h i hi, TensorProduct.zero_tmul]
  · rw [normalComatrix, inclusionHom_mk]
    rfl

variable {R : Type u} [CommRing R] [Algebra k R] {C : ClassicalLanglands.Picard.TwoChartCurve k}
  {E : TwoChartTorsor (H ⧸ fixedIdeal T l) C R}

/-- **A twisted unipotent radical has no global points** if the bundle of the positive part of the
Lie algebra has no global sections. -/
theorem eq_one_of_mapTwisted_eq (hb : ∀ j, IsHomogeneous T (b j) (y j))
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (hs : Function.Injective s)
    (hr : ∀ i, i ∈ Set.range s ↔ 0 < l (y i))
    (hE : E.sections (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)
      (normalComatrix T l c s i j)) 0 = ⊥)
    {g₀ : radicalPoints E.P₀} {g₁ : radicalPoints E.P₁}
    (h : mapTwisted E.ι₀ g₀ = mapTwisted E.ι₁ g₁) : g₀ = 1 ∧ g₁ = 1 := by
  obtain ⟨w₀, h₀, h₀'⟩ := exists_subgroupTangent_log_eq hc g₀
  obtain ⟨w₁, h₁, h₁'⟩ := exists_subgroupTangent_log_eq hc g₁
  have hz₀ (i) (hi : i ∉ Set.range s) : w₀ i = 0 :=
    eq_zero_of_subgroupTangent_eq hb h₀ (not_lt.1 fun h ↦ hi ((hr i).2 h))
  have hz₁ (i) (hi : i ∉ Set.range s) : w₁ i = 0 :=
    eq_zero_of_subgroupTangent_eq hb h₁ (not_lt.1 fun h ↦ hi ((hr i).2 h))
  have hw : E.ι₀.toAlgHom ∘ w₀ = E.ι₁.toAlgHom ∘ w₁ := formOfRow_injective b (by
    rw [← subgroupTangent_tangentBaseChange E.ι₀.toAlgHom h₀.symm,
      ← subgroupTangent_tangentBaseChange E.ι₁.toAlgHom h₁.symm,
      ← (isPositiveGrading_unipotent T l).log_pointsMap,
      ← (isPositiveGrading_unipotent T l).log_pointsMap, ← unipotentPart_mapTwisted,
      ← unipotentPart_mapTwisted, h])
  have hv := hE.le (x := (⟨_, comp_mem_rows hs h₀' hz₀⟩, ⟨_, comp_mem_rows hs h₁' hz₁⟩)) (by
    refine LinearMap.mem_ker.2 ?_
    rw [← TwoChartTorsor.cechBase_apply, cechBase_zero_apply, sub_eq_zero]
    exact Subtype.ext (congrArg (· ∘ s) hw))
  refine ⟨eq_one_of_subgroupTangent_eq h₀ (funext fun i ↦ ?_),
    eq_one_of_subgroupTangent_eq h₁ (funext fun i ↦ ?_)⟩
  · by_cases hi : i ∈ Set.range s
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun (congrArg (fun v ↦ v.1.1) hv) j
    · exact hz₀ i hi
  · by_cases hi : i ∈ Set.range s
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun (congrArg (fun v ↦ v.2.1) hv) j
    · exact hz₁ i hi

end MainEquivalence
