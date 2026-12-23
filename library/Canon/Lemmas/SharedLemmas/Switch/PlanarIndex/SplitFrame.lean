/-
Unitaries implementing automorphisms supported on the two sides of a split representation.
-/
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.SplitEquivalence
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Implementers in a split representation

Unitaries implement a family of automorphisms in a representation `π` of a quasi-local algebra when
they do so, in the sense of `Quantum.Lattice.IsQuasiLocalAlgebra.Implements`, on the algebra of all
sites; one automorphism is a family with one member.

Let `σ` be an irreducible representation that generates on the algebra of a set `S` of sites a
factor of type I.  If a product of two automorphisms supported on either side of `S` is implemented,
then so is each, and the implementers of the two sides commute.  The same holds for the composite
of `σ` with an automorphism commuting with both.

## Main results

* `SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra.exists_implements_of_mul`: the factors are
  implemented.
* `SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra.commute_of_implements`: their implementers
  commute.
-/

open Quantum.Lattice

universe u v

/-- The scalar unitaries. -/
noncomputable def SharedLemmas.Unitary.scalarHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Circle →* unitary (H →L[ℂ] H) where
  toFun z := ⟨(z : ℂ) • 1, Unitary.mem_iff.2 ⟨by
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def,
        ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul], by
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def,
        ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp [smul_smul, mul_comm])

namespace SharedLemmas.Unitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarHom_mem_center (z : Circle) :
    scalarHom H z ∈ Subgroup.center (unitary (H →L[ℂ] H)) :=
  Subgroup.mem_center_iff.2 fun u => Subtype.ext (by
    show (u : H →L[ℂ] H) * ((z : ℂ) • 1) = ((z : ℂ) • 1) * u
    simp)

theorem coe_scalarHom_mul (z : Circle) (u : unitary (H →L[ℂ] H)) :
    ((scalarHom H z * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = (z : ℂ) • (u : H →L[ℂ] H) := by
  show ((z : ℂ) • 1) * (u : H →L[ℂ] H) = _
  simp

theorem scalarHom_injective [Nontrivial H] : Function.Injective (scalarHom H) := fun _ _ h =>
  Circle.ext (smul_left_injective ℂ (one_ne_zero (α := H →L[ℂ] H)) (congrArg Subtype.val h))

end SharedLemmas.Unitary

namespace SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

open SharedLemmas

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Families

variable {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {I : Type*} {β γ : I → A ≃⋆ₐ[ℂ] A}
  {u w : I → unitary (H →L[ℂ] H)}

/-- On the algebra of all sites the unitaries conjugate the whole representation. -/
theorem implements_univ_iff :
    hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u ↔
      ∀ i a, π (β i a) = (u i : H →L[ℂ] H) * π a * star (u i : H →L[ℂ] H) :=
  ⟨fun h i a => h i ⟨a, hι.mem_regionAlgebra_univ a⟩ ⟨β i a, hι.mem_regionAlgebra_univ _⟩ rfl,
    fun h i a _ hab => (congrArg π hab).trans (h i a)⟩

/-- Each member of a family is implemented by its unitary. -/
theorem Implements.single
    (hβ : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u) (i : I) :
    hι.Implements Set.univ (fun _ : Unit => β i) (π.comp (hι.regionAlgebra Set.univ).subtype)
      fun _ => u i :=
  fun _ => hβ i

theorem implements_one :
    hι.Implements Set.univ (1 : I → A ≃⋆ₐ[ℂ] A) (π.comp (hι.regionAlgebra Set.univ).subtype) 1 :=
  implements_univ_iff.2 fun i a => by simp

theorem Implements.mul
    (hβ : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u)
    (hγ : hι.Implements Set.univ γ (π.comp (hι.regionAlgebra Set.univ).subtype) w) :
    hι.Implements Set.univ (β * γ) (π.comp (hι.regionAlgebra Set.univ).subtype) (u * w) :=
  implements_univ_iff.2 fun i a => by
    rw [Pi.mul_apply, StarAlgEquiv.mul_apply, implements_univ_iff.1 hβ, implements_univ_iff.1 hγ,
      Pi.mul_apply, Submonoid.coe_mul, star_mul]
    simp only [mul_assoc]

theorem Implements.inv
    (hβ : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u) :
    hι.Implements Set.univ β⁻¹ (π.comp (hι.regionAlgebra Set.univ).subtype) u⁻¹ :=
  implements_univ_iff.2 fun i a => by
    have h := implements_univ_iff.1 hβ i ((β i).symm a)
    rw [StarAlgEquiv.apply_symm_apply] at h
    show π ((β i).symm a) = _
    rw [h, Pi.inv_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem (u i).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u i).2, mul_one]

/-- In the representation composed with `Θ` the conjugates by `Θ` have the implementers of the
family. -/
theorem implements_comp_iff (Θ : A ≃⋆ₐ[ℂ] A) :
    hι.Implements Set.univ (fun i => Θ⁻¹ * β i * Θ)
        ((π.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) u ↔
      hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u := by
  refine implements_univ_iff.trans (Iff.trans (forall_congr' fun i => ?_) implements_univ_iff.symm)
  refine Iff.trans (forall_congr' fun a => ?_) Θ.surjective.forall.symm
  rw [show (Θ⁻¹ * β i * Θ) a = Θ.symm (β i (Θ a)) from rfl]
  show π (Θ (Θ.symm _)) = _ ↔ _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

/-- A representation composed with an automorphism commuting with the family has the implementers
of the family. -/
theorem implements_comp_iff_of_commute {Θ : A ≃⋆ₐ[ℂ] A} (h : ∀ i, Commute Θ (β i)) :
    hι.Implements Set.univ β
        ((π.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) u ↔
      hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u := by
  rw [← implements_comp_iff (π := π) Θ]
  simp only [mul_assoc, ← (h _).eq, inv_mul_cancel_left]

/-- An implementer of an automorphism that fixes `a` commutes with `π a`. -/
theorem Implements.commute_apply
    (hβ : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u) {i : I} {a : A}
    (ha : β i a = a) : Commute (π a) (u i : H →L[ℂ] H) := by
  have h := implements_univ_iff.1 hβ i a
  rw [ha] at h
  calc π a * u i = (u i : H →L[ℂ] H) * π a * star (u i : H →L[ℂ] H) * u i := by rw [← h]
    _ = u i * π a := by rw [mul_assoc, Unitary.star_mul_self_of_mem (u i).2, mul_one]

theorem implements_scalarHom (z : I → Circle) :
    hι.Implements Set.univ (1 : I → A ≃⋆ₐ[ℂ] A) (π.comp (hι.regionAlgebra Set.univ).subtype)
      fun i => Unitary.scalarHom H (z i) :=
  implements_univ_iff.2 fun i a => by
    have h : ((Unitary.scalarHom H (z i) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * π a =
        π a * (Unitary.scalarHom H (z i) : unitary (H →L[ℂ] H)) := by
      show ((z i : ℂ) • 1) * π a = π a * ((z i : ℂ) • 1)
      simp
    rw [h, mul_assoc, Unitary.mul_star_self_of_mem (Unitary.scalarHom H (z i)).2, mul_one]
    rfl

/-- In an irreducible representation two implementers of one automorphism differ by a scalar. -/
theorem Implements.exists_eq_scalarHom_mul (hπ : π.IsIrreducibleRep)
    (hu : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u)
    (hw : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) w) (i : I) :
    ∃ z, w i = Unitary.scalarHom H z * u i := by
  obtain ⟨z, hz⟩ := hπ.exists_circle_smul (u := u i) (u' := w i) fun a => by
    rw [← implements_univ_iff.1 hu, ← implements_univ_iff.1 hw]
  exact ⟨z, Subtype.ext (hz.trans (Unitary.coe_scalarHom_mul z (u i)).symm)⟩

end Families

variable (hι)
variable {σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {L R S : Set V} {f g Θ : A ≃⋆ₐ[ℂ] A}
  {u w : unitary (H →L[ℂ] H)}
include hι

/-- In a representation of type I on `S`, the factor in `S` of an implemented product is
implemented by a unitary of the factor of `S`. -/
theorem exists_implements_mem_of_mul
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hf : f ∈ hι.supportedAut Sᶜ) (hg : g ∈ hι.supportedAut S)
    (hw : hι.Implements Set.univ (fun _ : Unit => f * g)
      (σ.comp (hι.regionAlgebra Set.univ).subtype) fun _ => w) :
    ∃ u : unitary (H →L[ℂ] H), hι.Implements Set.univ (fun _ : Unit => g)
        (σ.comp (hι.regionAlgebra Set.univ).subtype) (fun _ => u) ∧
      (u : H →L[ℂ] H) ∈ (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra := by
  have : IsClosed (hι.regionAlgebra S : Set A) := hι.isClosed_regionAlgebra S
  let _ : CStarAlgebra (hι.regionAlgebra S) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra S)
  set σS := σ.comp (hι.regionAlgebra S).subtype
  obtain ⟨g', hg'⟩ := IsQuasiLocalAlgebra.exists_restrictAut (hι.regionAlgebra S) g
    (Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => (hg.2 a ha).1)
      fun a ha => ⟨g.symm a, (hg.2 a ha).2, g.apply_symm_apply a⟩)
  have hwS : ∀ a : hι.regionAlgebra S,
      (w : H →L[ℂ] H) * σS a * star (w : H →L[ℂ] H) = σS (g' a) := fun a => by
    show _ = σ (g' a : A)
    rw [hg', ← hf.1 (g a) (by rw [compl_compl]; exact (hg.2 a a.2).1), ← StarAlgEquiv.mul_apply,
      implements_univ_iff.1 hw ()]
    rfl
  obtain ⟨_, K, _, _, _, ⟨e⟩⟩ := hσ
  obtain ⟨v, hv⟩ := StarAlgHom.exists_unitary_of_starAlgEquiv hwS e
  let M := σS.generatedVonNeumannAlgebra.toStarSubalgebra
  set uM : M := e.symm (v : K →L[ℂ] K)
  have h1 : star uM * uM = 1 := by
    rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem v.2, map_one]
  have h2 : uM * star uM = 1 := by
    rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem v.2, map_one]
  set u : unitary (H →L[ℂ] H) :=
    ⟨uM, Unitary.mem_iff.2 ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
  refine ⟨u, implements_univ_iff.2 fun _ a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra
    (f := σ.comp (g : A →⋆ₐ[ℂ] A))
    (g := (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)).comp σ)
    (Γ := S) (fun a ha => ?_) fun b hb => ?_) a, uM.2⟩
  · show σ (g a) = Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u (σ a)
    rw [Unitary.conjStarAlgAut_apply]
    set x : M := ⟨σS ⟨a, ha⟩, σS.apply_mem_generatedVonNeumannAlgebra _⟩
    set y : M := ⟨σS (g' ⟨a, ha⟩), σS.apply_mem_generatedVonNeumannAlgebra _⟩
    have h : y = uM * x * star uM := EquivLike.injective e (by
      rw [map_mul, map_mul, map_star, StarAlgEquiv.apply_symm_apply]
      exact hv x y (hwS ⟨a, ha⟩).symm)
    rw [← hg' ⟨a, ha⟩]
    exact congrArg Subtype.val h
  · show σ (g b) = Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u (σ b)
    rw [Unitary.conjStarAlgAut_apply, hg.1 b hb]
    have hc : Commute (u : H →L[ℂ] H) (σ b) :=
      StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra uM.2 fun a =>
        (hι.commute_of_mem_regionAlgebra disjoint_compl_right a.2 hb).map σ
    rw [hc.eq, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one]

/-- **The factors of an implemented product are implemented.** -/
theorem exists_implements_of_mul
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hR : R ⊆ S) (hL : L ⊆ Sᶜ) (hΘR : ∀ g ∈ hι.supportedAut R, Commute Θ g)
    (hΘL : ∀ f ∈ hι.supportedAut L, Commute Θ f)
    (hf : f ∈ hι.supportedAut L) (hg : g ∈ hι.supportedAut R)
    (hw : hι.Implements Set.univ (fun _ : Unit => f * g)
      ((σ.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) fun _ => w) :
    ∃ u : unitary (H →L[ℂ] H), hι.Implements Set.univ (fun _ : Unit => g)
      ((σ.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) fun _ => u := by
  obtain ⟨u, hu, -⟩ := exists_implements_mem_of_mul hι hσ (hι.supportedAut_mono hL hf)
    (hι.supportedAut_mono hR hg)
    ((implements_comp_iff_of_commute fun _ => (hΘL f hf).mul_right (hΘR g hg)).1 hw)
  exact ⟨u, (implements_comp_iff_of_commute fun _ => hΘR g hg).2 hu⟩

/-- **Implementers of automorphisms supported on the two sides commute.** -/
theorem commute_of_implements (hirr : σ.IsIrreducibleRep)
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hR : R ⊆ S) (hL : L ⊆ Sᶜ) (hΘR : ∀ g ∈ hι.supportedAut R, Commute Θ g)
    (hΘL : ∀ f ∈ hι.supportedAut L, Commute Θ f)
    (hf : f ∈ hι.supportedAut L) (hg : g ∈ hι.supportedAut R)
    (hu : hι.Implements Set.univ (fun _ : Unit => g)
      ((σ.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) fun _ => u)
    (hw : hι.Implements Set.univ (fun _ : Unit => f)
      ((σ.comp (Θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) fun _ => w) :
    Commute u w := by
  have hu' := (implements_comp_iff_of_commute fun _ => hΘR g hg).1 hu
  obtain ⟨v, hv, hvM⟩ := exists_implements_mem_of_mul hι hσ (f := 1)
    (hι.supportedAut Sᶜ).one_mem (hι.supportedAut_mono hR hg) (by simpa only [one_mul] using hu')
  obtain ⟨z, rfl⟩ := hv.exists_eq_scalarHom_mul hirr hu' ()
  have hvw : Commute (v : H →L[ℂ] H) (w : H →L[ℂ] H) :=
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hvM fun a =>
      ((implements_comp_iff_of_commute fun _ => hΘL f hf).1 hw).commute_apply (i := ())
        (hι.apply_eq_self_of_disjoint hf
          (Set.disjoint_of_subset_left hL disjoint_compl_left) a.2)
  exact (show Commute (Unitary.scalarHom H z) w from
    (Subgroup.mem_center_iff.1 (Unitary.scalarHom_mem_center z) w).symm).mul_left
      (Subtype.ext hvw.eq)

end SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra
