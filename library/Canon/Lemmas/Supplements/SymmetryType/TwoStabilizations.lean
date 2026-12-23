import Canon.Lemmas.SymmetryType.SpinTower
import Canon.Lemmas.SymmetryType.StabilizationIsomorphism
import Canon.Lemmas.SymmetryType.Tower

/-!
# A symmetry type with two stabilizations

From dimension three on a symmetry type determines its stabilization. In dimension one it does not:
the groups `Spin(1 + k)` and the groups `SO(1 + k) × {±1}` both stabilize the symmetry type in which
`{±1}` acts trivially on the line.

## Main definitions

* `Supplements.prodStabilization`: the product of a stabilization with an internal symmetry group.
* `Supplements.unitsProductStabilization`: the groups `SO(1 + k) × {±1}`.

## Main results

* `Supplements.isEmpty_isomorphism_spin_product`: the two stabilizations are not isomorphic.
-/

noncomputable section

open Matrix SymmetryType

universe u

namespace Supplements

/-- A product of two groups with faithful representations has one: the direct sum. -/
theorem exists_faithful_prod {G G' : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Group G'] [TopologicalSpace G'] [ContinuousInv G']
    (h : ∃ (N : ℕ) (f : G →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f)
    (h' : ∃ (N : ℕ) (f : G' →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f) :
    ∃ (N : ℕ) (f : G × G' →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f := by
  obtain ⟨N, f, hf, hfi⟩ := h
  obtain ⟨M, f', hf', hfi'⟩ := h'
  let d : G × G' →* Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ :=
    { toFun := fun p => fromBlocks (f p.1) 0 0 (f' p.2)
      map_one' := by simp
      map_mul' := fun p q => by simp [fromBlocks_multiply] }
  have hd : Continuous d := (Units.continuous_val.comp (hf.comp continuous_fst)).matrix_fromBlocks
    continuous_const continuous_const (Units.continuous_val.comp (hf'.comp continuous_snd))
  let e := (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := N) (n := M))).toRingEquiv.toMonoidHom.comp d
  have he : Continuous e := hd.matrix_reindex _ _
  refine ⟨N + M, e.toHomUnits, Units.continuous_iff.2 ⟨he, he.comp continuous_inv⟩,
    fun p q hpq => ?_⟩
  have h := (reindexAlgEquiv ℂ ℂ finSumFinEquiv).injective (congrArg Units.val hpq)
  obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
  exact Prod.ext (hfi (Units.ext h₁)) (hfi' (Units.ext h₂))

section Product

variable {n : ℕ} {H₀ H K : Type u} [Group H₀] [TopologicalSpace H₀] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {S₀ : SymmetryType n H₀}

/-- The product of a stabilization with a compact Lie group of internal symmetries, as a
stabilization of a symmetry type on the product of the groups in the lowest dimension. -/
def prodStabilization (T : S₀.Stabilization) (S : SymmetryType n H) (e : H ≃* T.group 0 × K)
    (he : Continuous e) (hρ : ∀ h, T.ρ 0 (e h).1 = S.ρ h)
    (hK : ∃ (N : ℕ) (f : K →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f) :
    S.Stabilization where
  group k := T.group k × K
  ρ k := (T.ρ k).comp (MonoidHom.fst _ _)
  equiv := e
  incl k := (T.incl k).prodMap (.id K)
  ρ_equiv := hρ
  ρ_incl k h := T.ρ_incl k h.1
  existsUnique_incl_eq k g A h := by
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := T.existsUnique_incl_eq k g.1 A h
    exact ⟨(x, g.2), ⟨Prod.ext hx rfl, hx'⟩, fun y hy =>
      Prod.ext (hu y.1 ⟨congrArg Prod.fst hy.1, hy.2⟩)
        (congrArg (fun p : T.group (k + 1) × K => p.2) hy.1)⟩
  isTopologicalGroup k := inferInstance
  compactSpace k := inferInstance
  exists_faithful k := exists_faithful_prod (T.exists_faithful k) hK
  continuous_ρ k := (T.continuous_ρ k).comp continuous_fst
  specialOrthogonal_le k A hA := (T.specialOrthogonal_le k A hA).imp' (·, 1) fun _ h => h
  continuous_equiv := he
  continuous_incl k := (T.continuous_incl k).prodMap continuous_id

end Product

section Units

/-- The rotations of a line are trivial. -/
theorem subsingleton_specialOrthogonalGroup_one :
    Subsingleton (specialOrthogonalGroup (Fin (1 + 0)) ℝ) := by
  have : Subsingleton (Fin (1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
  have h : ∀ (A : specialOrthogonalGroup (Fin (1 + 0)) ℝ) i,
      (A : Matrix (Fin (1 + 0)) (Fin (1 + 0)) ℝ) i i = 1 := fun A i =>
    (det_eq_elem_of_subsingleton A.1 i).symm.trans (mem_specialOrthogonalGroup_iff.1 A.2).2
  exact ⟨fun A B => Subtype.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim j i, h, h])⟩

/-- The group `{±1}` as the product of the rotations of a line with `{±1}`. -/
def unitsEquivProd : ℤˣ ≃* (Stabilization.special 1).group 0 × ℤˣ where
  toFun u := (1, u)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (subsingleton_specialOrthogonalGroup_one.elim _ _) rfl
  map_mul' _ _ := Prod.ext (mul_one _).symm rfl

variable (S : SymmetryType 1 ℤˣ) (hS : S.ρ = 1)

/-- The groups `SO(1 + k) × {±1}` stabilize every symmetry type `({±1}, 1)` in dimension one. -/
def unitsProductStabilization : S.Stabilization :=
  prodStabilization (Stabilization.special 1) S unitsEquivProd
    (continuous_const.prodMk continuous_id) (fun h => by
      rw [hS]
      exact map_one ((Stabilization.special 1).ρ 0)) S.exists_faithful

/-- A homomorphism under which two elements commute takes their commutator to the identity. -/
theorem map_commutator_of_commute {G G' : Type*} [Group G] [Group G'] (f : G →* G') {x y : G}
    (h : f x * f y = f y * f x) : f (x * y * x⁻¹ * y⁻¹) = 1 := by
  simp [h]

open SpinTower in
/-- In the group `Spin(4)` the element `-1` is a commutator. -/
theorem exists_commutator_eq_negOne : ∃ x y : stage 3, x * y * x⁻¹ * y⁻¹ = negOne 3 := by
  let y := vectorPair 3 (axis 2) (axis 3) (axis_dotProduct_self 2) (axis_dotProduct_self 3)
  have hy : (stageRep 3 y : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) = diagonal ![1, 1, -1, -1] := by
    rw [stageRep_vectorPair]
    show reflectionIn (n := 4) (axis 2) * reflectionIn (axis 3) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflectionIn, axis_apply, mul_apply, Fin.sum_univ_four, vecMulVec_apply, one_apply] <;>
      norm_num
  refine ⟨spinFlip, y, (eq_one_or_eq_negOne 3 _ ?_).resolve_left fun h => ?_⟩
  · refine map_commutator_of_commute (stageRep 3) (Subtype.ext ?_)
    show (stageRep 3 spinFlip).1 * (stageRep 3 y).1 = (stageRep 3 y).1 * (stageRep 3 spinFlip).1
    rw [hy, stageRep_spinFlip, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  · have e := congrArg (fun g : stage 3 => gammaPart g.1) (mul_inv_eq_one.1 h)
    change gammaPart spinFlip.1 * (axisMatrix 2 * axisMatrix 3) * (gammaPart spinFlip.1)ᵀ =
      axisMatrix 2 * axisMatrix 3 at e
    have h₂ : (stageRep 3 spinFlip : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) *ᵥ axis 2 = -axis 2 := by
      rw [stageRep_spinFlip]
      funext (i : Fin 4)
      fin_cases i <;> simp [axis_apply, mulVec, dotProduct]
    have h₃ : (stageRep 3 spinFlip : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) *ᵥ axis 3 = axis 3 := by
      rw [stageRep_spinFlip]
      funext (i : Fin 4)
      fin_cases i <;> simp [axis_apply, mulVec, dotProduct]
    have hs : ∀ i, axisMatrix i * axisMatrix i = 1 := fun i => by
      rw [axisMatrix, gammaMatrix_mul_self, padVec_dotProduct, axis_dotProduct_self, one_smul]
    have hn : axisMatrix 2 * axisMatrix 3 = -(axisMatrix 2 * axisMatrix 3) := by
      refine e.symm.trans ((gammaPart_conj_vectors 3 spinFlip _ _).trans ?_)
      rw [h₂, h₃, padVec_neg, gammaMatrix_neg, neg_mul]
      rfl
    have e₀ : axisMatrix 2 * axisMatrix 3 = 0 :=
      Matrix.ext fun i j => self_eq_neg.1 (congrFun (congrFun hn i) j)
    have e₁ : axisMatrix 2 * axisMatrix 3 * axisMatrix 3 * axisMatrix 2 = 1 := by
      rw [mul_assoc (axisMatrix 2), hs, mul_one, hs]
    rw [e₀, zero_mul, zero_mul] at e₁
    exact zero_ne_one e₁

/-- **A symmetry type in dimension one does not determine its stabilization**: the groups
`Spin(1 + k)` and `SO(1 + k) × {±1}` stabilize the symmetry type `({±1}, 1)`, and they are not
isomorphic over the orthogonal groups, as `-1` is a commutator in `Spin(4)`. -/
theorem isEmpty_isomorphism_spin_product :
    IsEmpty ((SpinTower.stabilization S hS).Isomorphism (unitsProductStabilization S hS)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, y, h⟩ := exists_commutator_eq_negOne
  let f : SpinTower.stage 3 →* (Stabilization.special 1).group 3 × ℤˣ := (e.equiv 3).toMonoidHom
  have h₁ : (f (SpinTower.negOne 3)).1 = 1 := by
    refine specialOrthogonalGroup.toOrthogonalGroup_injective _ ?_
    exact ((e.ρ_equiv 3 _).trans (SpinTower.stageRep_negOne 3)).trans (map_one _).symm
  have h₂ : (f (SpinTower.negOne 3)).2 = 1 := by
    rw [← h]
    exact map_commutator_of_commute ((MonoidHom.snd _ _).comp f) (mul_comm _ _)
  exact SpinTower.negOne_ne_one 3 ((e.equiv 3).injective
    ((Prod.ext h₁ h₂ : f _ = 1).trans (map_one f).symm))

end Units

end Supplements

end
