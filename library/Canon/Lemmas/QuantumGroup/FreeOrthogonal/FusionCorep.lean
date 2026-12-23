import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepFrames
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepIso
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.SpinCorep

/-!
# Fusion rules of a quantum group that models a cup datum

Let the tensor powers of the fundamental matrix of a compact matrix quantum group have exactly
the Temperley–Lieb intertwiners, and let them generate every corepresentation. Then the
irreducible corepresentations are labelled by `ℕ`, starting with the trivial and the fundamental
one, and fuse like those of `SU(2)`.

## Main results

* `FreeOrth.exists_fusion_rules`: the labelling with all its properties.
-/

noncomputable section

namespace FreeOrth

open Matrix CategoryTheory
open scoped Kronecker

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {D : CupData n}

/-- The compressed tensor power as a corepresentation. -/
def spinCorep (hM : IsTLModel D G.fund) (k : ℕ) : UnitaryCorep G :=
  (((IsCorepMat.wordPow (G := G) k).compress (spinIso_isometry D k)
    (hM.le_intertwiners k k (spinProj_mem_TL D k))).1).toUnitaryCorep

/-- Its matrix is the compression. -/
theorem spinCorep_mat (hM : IsTLModel D G.fund) (k : ℕ) :
    (spinCorep hM k).mat = spinRep D G.fund k := rfl

/-- The labelling: the trivial corepresentation, the fundamental one, and then the compressed
tensor powers. -/
def fusionCorep (hM : IsTLModel D G.fund) : ℕ → UnitaryCorep G
  | 0 => UnitaryCorep.trivial G
  | 1 => UnitaryCorep.fundamental G
  | k + 2 => spinCorep hM (k + 2)

/-- The labelled corepresentations are isomorphic to the compressed tensor powers. -/
theorem nonempty_fusionCorep_iso (hM : IsTLModel D G.fund) :
    ∀ k, Nonempty (fusionCorep hM k ≅ spinCorep hM k)
  | 0 => by
    have h0 : spinDim D 0 = 1 := (spinDim_of_lt_two D (by omega)).trans (pow_zero n)
    refine ⟨UnitaryCorep.castIso h0.symm ?_⟩
    rw [spinCorep_mat, spinRep_zero]
    exact (submatrix_one_equiv (α := G.carrier) (finCongr h0.symm)).symm
  | 1 => ⟨(isoOfUnitary (V := spinCorep hM 1) (W := UnitaryCorep.fundamental G) (spinOneIso D)
      (spinOneIso_mem_intertwiners D hM.unitary hM.le_intertwiners)
      (spinOneIso_isometry D) (spinOneIso_coisometry D)).symm⟩
  | k + 2 => ⟨Iso.refl _⟩

/-- The irreducible corepresentations are labelled by `ℕ` and fuse by the Clebsch–Gordan rule. -/
theorem exists_fusion_rules (hn : 2 ≤ n) (hM : IsTLModel D G.fund)
    (hgen : ∀ v : UnitaryCorep G, IsGenerated (fun k => wordPow G.fund k) v.mat) :
    ∃ u : ℕ → UnitaryCorep G,
      (∀ k, (u k).IsIrreducible) ∧
      (∀ k l, k ≠ l → IsEmpty (u k ≅ u l)) ∧
      (∀ v : UnitaryCorep G, v.IsIrreducible → ∃ k, Nonempty (v ≅ u k)) ∧
      u 0 = UnitaryCorep.trivial G ∧
      u 1 = UnitaryCorep.fundamental G ∧
      ∀ k l, Nonempty ((u k).tensor (u l) ≅
        UnitaryCorep.directSum fun j : Fin (min k l + 1) => u (k + l - 2 * (j : ℕ))) := by
  have hu := isIrreducibleFamily_spinRep D hM.unitary hM.le_intertwiners hn hM.intertwiners_le
  have hstep := hasStep_spinRep D hM.unitary hM.le_intertwiners hn
  have hword := isGenerated_spinRep_wordPow D hM.unitary hM.le_intertwiners hn hM.intertwiners_le
  have hsp : ∀ k, (spinCorep hM k).IsIrreducible := fun k =>
    ⟨(spinDim_pos D hn k).ne', fun f => by
      obtain ⟨a, ha⟩ := hu.eq_smul_one k f.1 f.2
      exact ⟨a, UnitaryCorep.hom_ext ha⟩⟩
  have he : ∀ k, Nonempty (fusionCorep hM k ≅ spinCorep hM k) := nonempty_fusionCorep_iso hM
  refine ⟨fusionCorep hM, fun k => isIrreducible_of_iso (he k).some (hsp k),
    fun k l hkl => ⟨fun i => ?_⟩, fun v hv => ?_, rfl, rfl, fun k l => ?_⟩
  · let j : spinCorep hM k ≅ spinCorep hM l := (he k).some.symm ≪≫ i ≪≫ (he l).some
    have h0 : j.hom.1 = 0 := hu.eq_zero k l hkl j.hom.1 j.hom.2
    have h := congrArg Subtype.val j.hom_inv_id
    change j.inv.1 * j.hom.1 = 1 at h
    rw [h0, Matrix.mul_zero] at h
    have := congrFun (congrFun h ⟨0, spinDim_pos D hn k⟩) ⟨0, spinDim_pos D hn k⟩
    simp at this
  · obtain ⟨m, f, T, hT, hT1⟩ := hgen v
    have hg : IsGenerated (spinRep D G.fund) v.mat :=
      .of_cover (o := Fin m) (fun a => hword (f a)) T hT hT1
    have : Nonempty (Fin v.dim) := ⟨⟨0, Nat.pos_of_ne_zero hv.1⟩⟩
    have hend : ∀ S ∈ intertwiners v.mat v.mat, ∃ a : ℂ, S = a • 1 := fun S hS => by
      obtain ⟨a, ha⟩ := hv.2 ⟨S, hS⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    obtain ⟨j, U, hU, h₁, h₂⟩ := hu.exists_unitary_member v.mat_mem_unitary hg hend
    exact ⟨j, ⟨(isoOfUnitary (V := spinCorep hM j) (W := v) U hU h₁ h₂).symm ≪≫
      (he j).some.symm⟩⟩
  · have hz : spinDim D 0 = 1 := (spinDim_of_lt_two D (by omega)).trans (pow_zero n)
    have : Unique (Fin (spinDim D 0)) := hz ▸ inferInstance
    obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_fusion hu (spinRep_zero D G.fund) hstep k l
    let f : Fin (min k l + 1) → ℕ := fun j => k + l - 2 * (j : ℕ)
    let eT := (finProdFinEquiv (m := spinDim D k) (n := spinDim D l)).symm
    let eS := (finSigmaFinEquiv (n := fun j => spinDim D (f j))).symm
    have hU' := submatrix_mem_intertwiners eT eS hU
    have hinv₁ : (U.submatrix eS eT)ᴴ * U.submatrix eS eT = 1 := by
      rw [conjTranspose_submatrix]
      exact submatrix_mul_submatrix_eq_one eT eS h₁
    have hinv₂ : U.submatrix eS eT * (U.submatrix eS eT)ᴴ = 1 := by
      rw [conjTranspose_submatrix]
      exact submatrix_mul_submatrix_eq_one eS eT h₂
    let i₂ := isoOfUnitary (V := (spinCorep hM k).tensor (spinCorep hM l))
      (W := UnitaryCorep.directSum fun j => spinCorep hM (f j)) _ hU' hinv₁ hinv₂
    obtain ⟨i₃⟩ := nonempty_directSum_iso_of_inverse (V := fun j => spinCorep hM (f j))
      (W := fun j => fusionCorep hM (f j))
      (T := fun j => (he (f j)).some.inv.1) (S := fun j => (he (f j)).some.hom.1)
      (fun j => (he (f j)).some.inv.2) (fun j => (he (f j)).some.hom.2)
      (fun j => congrArg Subtype.val (he (f j)).some.inv_hom_id)
      (fun j => congrArg Subtype.val (he (f j)).some.hom_inv_id)
    exact ⟨MonoidalCategory.tensorIso (he k).some (he l).some ≪≫ i₂ ≪≫ i₃⟩

end FreeOrth
