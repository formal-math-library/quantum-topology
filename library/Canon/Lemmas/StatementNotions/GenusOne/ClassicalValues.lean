/-
The map of the functions of a reductive group to its quantum group at a root of unity.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.LoopImage
import Canon.Lemmas.StatementNotions.GenusOne.LoopInjective

/-!
# The map of the functions of `G` to the quantum group

* `StatementNotions.GenusOne.HalfRMatrix.exists_isClassicalMap`: the functions of a tautological point
  of the framed variety have values in the quantum group `U` at a root of unity of order `l`.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.mem`: these values lie in the even part of the
  `l`-centre of `U`.
-/

open ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open ChainFactorization.IsFrobeniusMap (pullFree)
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety AffineGroup

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {hq : G.IsFrobeniusOrder q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

/-- The functions of a tautological point are a subalgebra of those on the framed variety. -/
theorem injective_universalPoint {g : ℕ} (i : Loops g) :
    Function.Injective (universalPoint (ClassicalFunctions G) g i).hom := by
  let r : Loops g → Points ℂ (ClassicalFunctions G) (ClassicalFunctions G) :=
    fun _ => Points.of (AlgHom.id ℂ _)
  exact Function.LeftInverse.injective (g := framedLift r) fun f =>
    DFunLike.congr_fun (congrArg Points.hom (map_framedLift_universalPoint r i)) f

namespace HalfRMatrix

/-- **The functions of the point `x_n` have values in `U`.** -/
theorem exists_isClassicalMap {D : RibbonDatum G ℂ q} {g : ℕ}
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g} (hq : G.IsFrobeniusOrder q)
    (hFr : IsFrobeniusMap D g Fr) (n : Fin g)
    {φ : loopSubalgebra D g (.b n) →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hφ : IsLoopMap P.matrix φ) :
    ∃ j, P.IsClassicalMap hq j ∧ Function.Injective j ∧ ∀ f,
      ∃ h, φ ⟨Fr ((universalPoint (ClassicalFunctions G) g (.inl n)).hom f), h⟩ = j f := by
  obtain ⟨_, hv⟩ := id hFr
  let F := Fr.comp (universalPoint (ClassicalFunctions G) g (.inl n)).hom
  have hF (f) : F f ∈ loopSubalgebra D g (.b n) := by
    obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
    have h1 : (⊤ : Submodule ℂ (ClassicalFunctions G)) ≤
        (Subalgebra.toSubmodule (loopSubalgebra D g (.b n))).comap F.toLinearMap := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨V, hV, v, ψ, hi⟩ := hb i
      exact Algebra.subset_adjoin ⟨_, _, ((congrArg F hi).trans (hv V hV n v ψ).1).symm⟩
    exact h1 Submodule.mem_top
  refine ⟨φ.comp (F.codRestrict _ hF), fun V _ v ψ => ?_, ?_, fun f => ⟨hF f, rfl⟩⟩
  · refine Eq.trans (congrArg φ ?_) (hφ _ _)
    exact Subtype.ext (hv V ‹_› n v ψ).1
  · exact (injective ⟨n, .inr rfl⟩ hφ).comp
      ((AlgHom.injective_codRestrict F _ hF).2
        ((injective_of_isFrobeniusMap hFr).comp (injective_universalPoint _)))

/-- The divided powers of the `E_i` that act on a pull-back have central partners. -/
theorem mem_powers_of_raise (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] {m : P.ι}
    (h : (pullFree hq V).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) ≠ 0) :
    m ∈ P.powers := by
  by_contra hm
  refine h (P.map_raise_eq_zero ((pullFree hq V).obj.ρ.comp (RestrictedUq.ofRootLattice _ ℂ q))
    (fun i a ha => ?_) m hm)
  refine Eq.trans (congrArg V.ρ ?_) (map_zero V.ρ)
  refine (congrArg (G.quantumFrobenius q) (RestrictedUq.ofRootLattice_E ..)).trans ?_
  exact ((ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).1 i a).trans
    (if_neg ha)

/-- The divided powers of the `F_i` that act on a pull-back have central partners. -/
theorem mem_powers_of_lower (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] {m : P.ι}
    (h : (pullFree hq V).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower m)) ≠ 0) :
    m ∈ P.powers := by
  by_contra hm
  refine h (P.map_lower_eq_zero ((pullFree hq V).obj.ρ.comp (RestrictedUq.ofRootLattice _ ℂ q))
    (fun i a ha => ?_) m hm)
  refine Eq.trans (congrArg V.ρ ?_) (map_zero V.ρ)
  refine (congrArg (G.quantumFrobenius q) (RestrictedUq.ofRootLattice_F ..)).trans ?_
  exact ((ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).2 i a).trans
    (if_neg ha)

/-- The degrees of a pull-back are multiples of the order. -/
theorem exists_eq_of_proj_ne_zero (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] {x : Λ}
    (h : (pullFree hq V).obj.proj x ≠ 0) : ∃ y, orderOf q • y = x := by
  by_contra! hx
  refine h (LinearMap.ext fun v => ?_)
  have h1 : (pullFree hq V).obj.weight x = ⊥ :=
    ReductiveDatum.IsQuantumFrobenius.pullbackWeight_eq_bot V.ρ hx
  exact (Submodule.mem_bot ℂ).1 (h1.le ((pullFree hq V).obj.proj_mem x v))

/-- The entries on a pull-back lie in the `l`-centre. -/
theorem entriesOf_matrix_pullFree_mem (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]
    (ξ : Module.Dual ℂ (Module.End ℂ (pullFree hq V).obj.V)) :
    entriesOf (P.matrix (pullFree hq V)) ξ ∈ powerPart G q := by
  refine entriesOf_matrix_mem (S := Subalgebra.toSubmodule (powerPart G q)) fun m x n y h => ?_
  have hm := P.mem_powers_of_raise (hq := hq) V (m := m) fun h0 => h (by
    rw [entryOperator, h0, zero_mul, zero_mul])
  have hn := P.mem_powers_of_lower (hq := hq) V (m := n) fun h0 => h (by
    rw [entryOperator, h0, zero_mul, mul_zero])
  obtain ⟨x, rfl⟩ := exists_eq_of_proj_ne_zero (hq := hq) V (x := x) fun h0 => h (by
    rw [entryOperator, h0, mul_zero, zero_mul])
  obtain ⟨y, rfl⟩ := exists_eq_of_proj_ne_zero (hq := hq) V (x := y) fun h0 => h (by
    rw [entryOperator, h0, mul_zero, mul_zero])
  have hK (z : Λ) : Uq.latticeSpecialization.K ℂ G.weightDatum q (-(orderOf q • z)) ∈
      powerPart G q :=
    (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨-z, congrArg _ (smul_neg _ z)⟩)
  have hF : P.f m ∈ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range (Uq.latticeSpecialization.F ℂ G.weightDatum q))) := by
    refine Submodule.mem_span.1 ((P.span_f _).le (Submodule.subset_span ⟨m, rfl, rfl⟩)) _ ?_
    rintro _ ⟨w, -, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
    refine list_prod_mem fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hE : P.e n ∈ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range (Uq.latticeSpecialization.E ℂ G.weightDatum q))) := by
    refine Submodule.mem_span.1 ((P.span_e _).le (Submodule.subset_span ⟨n, rfl, rfl⟩)) _ ?_
    rintro _ ⟨w, -, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
    refine list_prod_mem fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hf : P.f m ∈ powerPart G q := (le_sup_left.trans' le_sup_right : _ ≤ powerPart G q)
    ⟨hF, P.f_mem_center m hm⟩
  have he : P.e n ∈ powerPart G q := (le_sup_left.trans' le_sup_left : _ ≤ powerPart G q)
    ⟨hE, P.e_mem_center n hn⟩
  exact (powerPart G q).mul_mem (mul_mem hf (hK x)) (mul_mem he (hK y))

/-- **The values of the classical functions** lie in the even part of the `l`-centre. -/
theorem IsClassicalMap.mem (hj : P.IsClassicalMap hq j) (f) :
    j f ∈ powerPart G q ⊓ evenPart G q := by
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  have h1 : (⊤ : Submodule ℂ (ClassicalFunctions G)) ≤
      (Subalgebra.toSubmodule (powerPart G q ⊓ evenPart G q)).comap j.toLinearMap := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨V, hV, v, ψ, hi⟩ := hb i
    change j (b i) ∈ powerPart G q ⊓ evenPart G q
    rw [hi, hj V v ψ]
    exact ⟨entriesOf_matrix_pullFree_mem V _, entriesOf_matrix_mem_evenPart _ _⟩
  exact h1 Submodule.mem_top

end HalfRMatrix

end StatementNotions.GenusOne

end
