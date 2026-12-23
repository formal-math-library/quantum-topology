/-
The quantum group of a reductive group and its action on the objects.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.QuantumGroup.DCK.LatticeHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.QuantumGroup.SpecialisationToRestricted
import Canon.Lemmas.StatementNotions.AzumayaFibre.SmallQuotient

/-!
# The quantum group with the torus of the weights

The De Concini–Kac form `U` of a reductive group `G` at a root of unity `q`, with torus elements
`K_x` for the weights `x`, is a Hopf algebra.  A bilinear form `q^B` on the weights gives an action
of `U` on the objects of `Rep_q(G)`, with `K_x v = q^B(x, y) v` for `v` of weight `y`.

## Main definitions

* `StatementNotions.GenusOne.weightHopfAlgebra`: the Hopf algebra `U`.
* `StatementNotions.GenusOne.weightAction`: the action on an object.

## Main results

* `StatementNotions.GenusOne.bijective_antipode`: the antipode of `U` is bijective.
-/

open QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (G : ReductiveDatum I Λ) {q : ℂˣ}

/-- A sum of simple roots. -/
theorem rootSum_weightDatum (ν : I →₀ ℤ) :
    Uq.rootSum G.weightDatum ν = Finsupp.linearCombination ℤ G.root ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single i n => simp [Uq.rootSum, ReductiveDatum.weightDatum]

/-- The root lattice lies in the lattice of the weights. -/
theorem injective_rootSum_weightDatum : Function.Injective (Uq.rootSum G.weightDatum) :=
  fun a b h => G.linearCombination_root_injective (by
    rwa [rootSum_weightDatum, rootSum_weightDatum] at h)

open Classical in
/-- **The quantum group of `G`** as a Hopf algebra. -/
instance weightHopfAlgebra [Fact (G.IsFrobeniusOrder q)] :
    HopfAlgebra ℂ (Uq.latticeSpecialization ℂ G.weightDatum q) :=
  Uq.latticeSpecialization.hopfAlgebra (injective_rootSum_weightDatum G) G.isFiniteType
    SmallHopf.isGoodValue

open Classical in
/-- **The square of the antipode** is the conjugation by `K_(2ρ)`. -/
theorem antipode_antipode [Fact (G.IsFrobeniusOrder q)]
    (u : Uq.latticeSpecialization ℂ G.weightDatum q) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ u) = Uq.latticeSpecialization.K ℂ _ q G.twoRho *
      u * Uq.latticeSpecialization.K ℂ _ q (-G.twoRho) := by
  refine Uq.latticeSpecialization.antipode_antipode (injective_rootSum_weightDatum G)
    G.isFiniteType (SmallHopf.isGoodValue (q := q)) (fun i => ?_) u
  change (G.cartan.d i : ℤ) * G.coroot i (∑ j, G.cartan.twoRho j • G.root j) =
    (G.cartan.d i : ℤ) * G.coroot i (G.root i)
  rw [G.coroot_sum_twoRho_smul_root, G.coroot_root, G.cartan.cartan_diag]

open Classical in
/-- **The antipode of the quantum group is bijective.** -/
theorem bijective_antipode [Fact (G.IsFrobeniusOrder q)] : Function.Bijective
    (HopfAlgebra.antipode ℂ (A := Uq.latticeSpecialization ℂ G.weightDatum q)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_,
    Uq.latticeSpecialization.surjective_antipode _ _ _⟩
  have h1 : Uq.latticeSpecialization.K ℂ _ q (-G.twoRho) * (Uq.latticeSpecialization.K ℂ _ q
      G.twoRho * u * Uq.latticeSpecialization.K ℂ _ q (-G.twoRho)) *
        Uq.latticeSpecialization.K ℂ _ q G.twoRho = u := by
    rw [mul_assoc (Uq.latticeSpecialization.K ℂ _ q G.twoRho), ← mul_assoc,
      Uq.latticeSpecialization.K_mul_K, mul_assoc, mul_assoc, Uq.latticeSpecialization.K_mul_K,
      neg_add_cancel, Uq.latticeSpecialization.K_zero, one_mul, mul_one]
  rw [← h1, ← antipode_antipode, hu, map_zero, mul_zero, zero_mul]

variable {G} (D : RibbonDatum G ℂ q)

/-- The quantum group acts on the objects. -/
theorem exists_weightAction (V : LusztigRep G ℂ q) :
    ∃ π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End ℂ V.V,
      (∀ i, π (Uq.latticeSpecialization.E ℂ _ q i) = V.ρ (RestrictedUq.E _ ℂ q i 1)) ∧
      (∀ i, π (Uq.latticeSpecialization.F ℂ _ q i) = V.ρ (RestrictedUq.F _ ℂ q i 1)) ∧
      ∀ x, π (Uq.latticeSpecialization.K ℂ _ q x) = V.scale fun y => (D.bicharacter x y : ℂ) := by
  obtain ⟨Φ, hE, hF, hK⟩ := Uq.exists_specialization_to_restrictedUq (k := ℂ) G.isFiniteType q
  have hp (i) (x : Λ) : G.weightDatum.pairing i x = G.rootPairing i x := rfl
  have hb (i) (x y : Λ) (n : ℤ) :
      D.bicharacter x (y + n • G.root i) = q ^ (n * G.rootPairing i x) * D.bicharacter x y := by
    rw [RibbonDatum.bicharacter, map_add, map_zsmul, D.form_root, smul_eq_mul, mul_left_comm,
      zpow_add, zpow_mul, D.qRoot_zpow, mul_comm, RibbonDatum.bicharacter]
  obtain ⟨π, ⟨h, hK'⟩, -⟩ := Uq.latticeSpecialization.existsUnique_algHom
    (injective_rootSum_weightDatum G)
    (V.ρ.comp ((RestrictedUq.ofRootLattice G.latticeDatum ℂ q).comp Φ))
    { toFun := fun x => V.scale fun y => (D.bicharacter x.toAdd y : ℂ)
      map_one' := V.linearMap_ext fun y v hv => by
        simp [V.scale_apply_of_mem _ hv, RibbonDatum.bicharacter]
      map_mul' := fun x y => V.linearMap_ext fun z v hv => by
        simp [V.scale_apply_of_mem _ hv, (bicharacter_add D _ _ _).1, smul_smul, mul_comm] }
    (fun μ => V.linearMap_ext fun y v hv => by
      simp [hK, RestrictedUq.ofRootLattice_K, V.K_apply _ _ _ hv, V.scale_apply_of_mem _ hv,
        rootSum_weightDatum, bicharacter_linearCombination])
    (fun x i => V.linearMap_ext fun y v hv => by
      have h1 := V.scale_apply_of_mem (fun y => (D.bicharacter x y : ℂ)) (V.E_mem i 1 y v hv)
      rw [one_smul, ← one_zsmul (G.root i), hb, one_mul, Units.val_mul, mul_smul] at h1
      simpa [hE, RestrictedUq.ofRootLattice_E, V.scale_apply_of_mem _ hv, hp] using h1)
    fun x i => V.linearMap_ext fun y v hv => by
      have h1 := V.scale_apply_of_mem (fun y => (D.bicharacter x y : ℂ)) (V.F_mem i 1 y v hv)
      rw [one_smul, sub_eq_add_neg, ← neg_one_zsmul (G.root i), hb, neg_one_mul, Units.val_mul,
        mul_smul] at h1
      simpa [hF, RestrictedUq.ofRootLattice_F, V.scale_apply_of_mem _ hv, hp] using h1
  refine ⟨π, fun i => ?_, fun i => ?_, hK'⟩
  · simpa [hE, RestrictedUq.ofRootLattice_E] using
      DFunLike.congr_fun h (Uq.deConciniKacSpecialization.E ℂ G.cartan q i)
  · simpa [hF, RestrictedUq.ofRootLattice_F] using
      DFunLike.congr_fun h (Uq.deConciniKacSpecialization.F ℂ G.cartan q i)

/-- **The action of the quantum group on an object**, with `K_x` acting by `q^B(x, ·)`. -/
def weightAction (V : LusztigRep G ℂ q) :
    Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End ℂ V.V :=
  (exists_weightAction D V).choose

variable (V : LusztigRep G ℂ q)

/-- The action of `E_i`. -/
theorem weightAction_E (i : I) :
    weightAction D V (Uq.latticeSpecialization.E ℂ _ q i) = V.ρ (RestrictedUq.E _ ℂ q i 1) :=
  (exists_weightAction D V).choose_spec.1 i

/-- The action of `F_i`. -/
theorem weightAction_F (i : I) :
    weightAction D V (Uq.latticeSpecialization.F ℂ _ q i) = V.ρ (RestrictedUq.F _ ℂ q i 1) :=
  (exists_weightAction D V).choose_spec.2.1 i

/-- The action of `K_x`. -/
theorem weightAction_K (x : Λ) :
    weightAction D V (Uq.latticeSpecialization.K ℂ _ q x) =
      V.scale fun y => (D.bicharacter x y : ℂ) :=
  (exists_weightAction D V).choose_spec.2.2 x

end StatementNotions.GenusOne

end
