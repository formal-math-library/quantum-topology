import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open TensorProduct Coalgebra

namespace ZModTwoLoopGauge

/-- The one-vertex graph with one loop on the sphere. -/
def loopGraph : CiliatedGraph Unit Bool where
  reverse := not
  reverse_reverse := Bool.not_not
  reverse_ne := fun i => by cases i <;> decide
  target := fun _ => ()
  next := Equiv.swap false true
  target_next := fun _ => rfl
  sameCycle := fun i j _ => by
    cases i <;> cases j
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp only [zpow_ofNat, pow_one, Equiv.swap_apply_left]⟩
    · exact ⟨1, by simp only [zpow_ofNat, pow_one, Equiv.swap_apply_right]⟩
    · exact Equiv.Perm.SameCycle.refl _ _
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := {true}
  exists_cilium := fun _ => ⟨true, rfl, rfl⟩
  cilium_unique := fun c hc c' hc' _ => hc.trans hc'.symm

@[simp] theorem loopGraph_reverse (j : Bool) : loopGraph.reverse j = !j := rfl

/-- Both plaquettes are bounded by the loop alone: the face permutation is the identity. -/
theorem loopGraph_facePerm (i : Bool) : loopGraph.toFatGraph.facePerm i = i := by
  cases i <;> rfl

/-- The gauge algebra `ℂ[ℤ/2]`. -/
abbrev Gz := AddMonoidAlgebra ℂ (ZMod 2)
/-- Every character of `ℤ/2` is one-dimensional. -/
abbrev nz : ZMod 2 → Type := fun _ => Unit
/-- `V^I ⊗ V^{I*}` is one-dimensional: its index type has one element. -/
@[reducible] def nzPairUnique (I : ZMod 2) : Unique (nz I × nz I) where
  default := ((), ())
  uniq := fun _ => rfl
attribute [local instance] nzPairUnique
/-- The R-matrix `1 ⊗ 1` of the cocommutative `ℂ[ℤ/2]`. -/
def Rz : Gz ⊗[ℂ] Gz := 1 ⊗ₜ 1
/-- The link representation of the loop, the counit `ε` (not proved here: `χ_I ⊗ χ̄_I = ε`). -/
def τz : Bool → ∀ I, Gz →ₐ[ℂ] Matrix (nz I × nz I) (nz I × nz I) ℂ :=
  fun _ _ => (Algebra.ofId ℂ _).comp (Bialgebra.counitAlgHom ℂ Gz)
/-- The fusion rules `χ_I ⊗ χ_J = χ_{I+J}`. -/
def Nz : ZMod 2 → ZMod 2 → ZMod 2 →₀ ℕ := fun I J => Finsupp.single (I + J) 1
/-- The Clebsch–Gordan maps `χ_I ⊗ χ_J → χ_{I+J}`, all `1`. -/
def Cz : Unit → ∀ I J K, Fin (Nz I J K) → Matrix (nz K) (nz I × nz J) ℂ :=
  fun _ _ _ _ _ => Matrix.of fun _ _ => 1

/-- The lattice algebra `B` of the datum. -/
abbrev Bz := loopGraph.LatticeAlgebra ℂ nz Rz τz Nz Cz

/-- The link generator `U^I(j)` of `B`. -/
abbrev Ub (I : ZMod 2) (j : Bool) : Bz := loopGraph.latticeLink ℂ nz Rz τz Nz Cz I j () ()

theorem entry_τz (j : Bool) (I : ZMod 2) (β α : nz I × nz I) :
    Matrix.entryLinearMap ℂ ℂ β α ∘ₗ (τz j I).toLinearMap = counit := by
  ext ξ
  simp only [Subsingleton.elim β α, τz, AlgHom.comp_toLinearMap,
    Bialgebra.toLinearMap_counitAlgHom, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
    Function.comp_apply, AddMonoidAlgebra.lsingle_apply,
    AddMonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.counit_eq_one, map_one,
    Matrix.entryLinearMap_apply, Matrix.one_apply_eq]

theorem repCoeffComul_τz (j : Bool) (I : ZMod 2) (β α : nz I × nz I) (ξ : Gz) :
    Bialgebra.repCoeffComul (τz j I) β α ξ = ξ := by
  rw [Bialgebra.repCoeffComul, LinearMap.comp_apply, LinearMap.comp_apply, entry_τz,
    Coalgebra.rTensor_counit_comul]
  simp only [LinearEquiv.coe_coe, lid_tmul, one_smul]

theorem zmod2_cases : ∀ I : ZMod 2, I = 0 ∨ I = 1 := by decide

theorem Ub_mul (I J : ZMod 2) (j : Bool) : Ub I j * Ub J j = Ub (I + J) j := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := loopGraph.latticeRel ℂ nz Rz τz Nz Cz)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, I, J, ((), ()), ((), ()), rfl, rfl⟩))))))
  simp only [Cz, Finset.sum_const, Finset.card_fin] at h
  simp only [Nz, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_smul] at h
  simpa only [Ub, CiliatedGraph.latticeLink, Matrix.of_apply, Matrix.kroneckerMap_apply, map_mul,
    RCLike.star_def, Matrix.map_map, Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Matrix.map_apply, Matrix.transpose_apply, map_one, one_mul, Finset.sum_singleton,
    Function.comp_apply, mul_one] using h

theorem Ub_rev (I : ZMod 2) (j : Bool) : Ub I j * Ub I (!j) = 1 := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := loopGraph.latticeRel ℂ nz Rz τz Nz Cz)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, I, (), (), Or.inl rfl, rfl⟩)))))))
  simpa only [Ub, CiliatedGraph.latticeLink, Matrix.of_apply, Finset.univ_unique,
    PUnit.default_eq_unit, loopGraph_reverse, Finset.sum_singleton, map_mul, Matrix.one_apply_eq,
    map_one] using h

theorem gauge_mul_Ub (ξ : Gz) (I : ZMod 2) (j : Bool) :
    loopGraph.latticeGauge ℂ nz Rz τz Nz Cz ξ * Ub I j =
      Ub I j * loopGraph.latticeGauge ℂ nz Rz τz Nz Cz ξ := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := loopGraph.latticeRel ℂ nz Rz τz Nz Cz)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, I, ξ, ((), ()), rfl, rfl⟩)))))
  simp only [map_mul, map_sum, repCoeffComul_τz] at h
  rw [Fintype.sum_unique] at h
  exact h

theorem Ub_zero (j : Bool) : Ub 0 j = 1 := by
  calc Ub 0 j = Ub 0 j * (Ub 0 j * Ub 0 (!j)) := by rw [Ub_rev, mul_one]
    _ = Ub 0 j * Ub 0 (!j) := by rw [← mul_assoc, Ub_mul, add_zero]
    _ = 1 := Ub_rev 0 j

theorem Ub_one_mul_self (j : Bool) : Ub 1 j * Ub 1 j = 1 := by
  rw [Ub_mul, show (1 : ZMod 2) + 1 = 0 from rfl, Ub_zero]

theorem Ub_one_not (j : Bool) : Ub 1 (!j) = Ub 1 j := by
  calc Ub 1 (!j) = Ub 1 j * Ub 1 j * Ub 1 (!j) := by rw [Ub_one_mul_self, one_mul]
    _ = Ub 1 j := by rw [mul_assoc, Ub_rev, mul_one]

/-- Every link generator is `1` or `U^1(true)`. -/
theorem Ub_eq (I : ZMod 2) (j : Bool) : Ub I j = 1 ∨ Ub I j = Ub 1 true := by
  rcases zmod2_cases I with rfl | rfl
  · exact Or.inl (Ub_zero j)
  · cases j
    · exact Or.inr (Ub_one_not true)
    · exact Or.inr rfl

theorem Ub_commute (I J : ZMod 2) (i j : Bool) : Commute (Ub I i) (Ub J j) := by
  rcases Ub_eq I i with h | h <;> rcases Ub_eq J j with h' | h' <;> rw [h, h'] <;>
    simp only [Commute.one_left, Commute.one_right]

/-- The character of `B` at the connection with holonomy character values `c`:
`U^I(j) ↦ c I`, `ξ ↦ ε(ξ)`. -/
def character (c : ZMod 2 → ℂ) (hc : ∀ I J, c I * c J = c (I + J))
    (hc2 : ∀ I, c I * c I = 1) : Bz →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Sum.elim (fun x => c x.2.1) counit), by
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨r, a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
      ⟨i, I, ξ, α, rfl, rfl⟩ | ⟨i, I, J, p, q, rfl, rfl⟩ | ⟨i, I, a, b, hx | hx, rfl⟩ |
      ⟨i, j, I, J, α, β, -, rfl, rfl⟩
    · simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inr, Bialgebra.counit_one, map_one]
    · simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inr, map_add]
    · simp only [Algebra.smul_def, AddMonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self,
        RingHom.coe_id, Function.comp_apply, id_eq, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
        Bialgebra.counit_mul, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_mul,
        AlgHom.commutes, RingHom.id_apply]
    · simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inr, Bialgebra.counit_mul, map_mul]
    · simp only [Matrix.of_apply, Prod.mk.eta, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
        Sum.elim_inl, mul_comm, Finset.univ_unique, repCoeffComul_τz, Finset.sum_singleton]
    · simp only [Cz, Finset.sum_const, Finset.card_fin]
      simp only [Nz, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
        Finsupp.single_eq_same, one_smul]
      simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, map_mul, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, hc, RCLike.star_def, Matrix.mul_apply, Finset.univ_unique,
        PUnit.default_eq_unit, Matrix.map_apply, Matrix.transpose_apply, map_one, one_mul,
        Finset.sum_singleton, mul_one]
    · subst hx
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Matrix.of_apply, loopGraph_reverse,
        Finset.sum_singleton, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hc2,
        Matrix.one_apply_eq, map_one]
    · subst hx
      simp only [Finset.univ_unique, PUnit.default_eq_unit, loopGraph_reverse, Matrix.of_apply,
        Finset.sum_singleton, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hc2,
        Matrix.one_apply_eq, map_one]
    · simp only [Matrix.of_apply, Prod.mk.eta, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Finset.univ_unique, entry_τz, Rz, map_tmul, Bialgebra.counit_one, LinearMap.mul'_apply,
        mul_one, map_one, Finset.sum_singleton, mul_comm]⟩

theorem character_Ub (c : ZMod 2 → ℂ) (hc : ∀ I J, c I * c J = c (I + J))
    (hc2 : ∀ I, c I * c I = 1) (I : ZMod 2) (j : Bool) : character c hc hc2 (Ub I j) = c I := by
  simp only [character, Ub, CiliatedGraph.latticeLink, Matrix.of_apply,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

/-- The character table of `ℤ/2` at the nontrivial element. -/
def sgn (I : ZMod 2) : ℂ := if I = 0 then 1 else -1

theorem sgn_mul (I J : ZMod 2) : sgn I * sgn J = sgn (I + J) := by
  rcases zmod2_cases I with rfl | rfl <;> rcases zmod2_cases J with rfl | rfl <;>
    simp only [sgn, ↓reduceIte, one_ne_zero, mul_neg, mul_one, neg_neg, add_zero, zero_add,
      show (1 : ZMod 2) + 1 = 0 from rfl]

theorem sgn_sq (I : ZMod 2) : sgn I * sgn I = 1 := by
  rw [sgn_mul, show I + I = 0 by rcases zmod2_cases I with rfl | rfl <;> rfl]
  simp only [sgn, ↓reduceIte]

/-- Evaluation of `B` at the trivial connection. -/
def ev₀ : Bz →ₐ[ℂ] ℂ := character (fun _ => 1) (fun _ _ => one_mul 1) (fun _ => one_mul 1)

/-- Evaluation of `B` at the connection with holonomy the generator of `ℤ/2`. -/
def ev₁ : Bz →ₐ[ℂ] ℂ := character sgn sgn_mul sgn_sq

theorem ev₀_Ub (I : ZMod 2) (j : Bool) : ev₀ (Ub I j) = 1 := character_Ub _ _ _ I j

theorem ev₁_Ub_one (j : Bool) : ev₁ (Ub 1 j) = -1 := by
  rw [ev₁, character_Ub]; simp only [sgn, one_ne_zero, ↓reduceIte]

end ZModTwoLoopGauge
