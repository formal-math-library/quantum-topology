/-
Unitaries implementing automorphisms supported on the two sides of a split representation.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Implementers in a split representation

Let `σ` be an irreducible representation of a quasi-local algebra that generates on the algebra of
a set `S` of sites a factor of type I.  If a product of two automorphisms supported on either side
of `S` is implemented, then so is each, and the implementers of the two sides commute.  The same
holds for the composite of `σ` with an automorphism commuting with both.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isImplementer_of_mul`: the factors are implemented.
* `Quantum.Lattice.IsQuasiLocalAlgebra.commute_of_isImplementer`: their implementers commute.
-/

universe u v

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {f g : B ≃⋆ₐ[ℂ] B}
  {u w : unitary (H →L[ℂ] H)}

/-- The unitary `u` implements the automorphism `f` in the representation `π`. -/
def IsImplementer (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : B ≃⋆ₐ[ℂ] B) (u : unitary (H →L[ℂ] H)) : Prop :=
  ∀ a, π (f a) = (u : H →L[ℂ] H) * π a * star (u : H →L[ℂ] H)

theorem IsImplementer.one : π.IsImplementer 1 1 := fun a => by
  simp

theorem IsImplementer.mul (hf : π.IsImplementer f u) (hg : π.IsImplementer g w) :
    π.IsImplementer (f * g) (u * w) := fun a => by
  rw [StarAlgEquiv.mul_apply, hf, hg, Submonoid.coe_mul, star_mul]
  simp only [mul_assoc]

theorem IsImplementer.inv (hf : π.IsImplementer f u) : π.IsImplementer f⁻¹ u⁻¹ := fun a => by
  have h := hf (f.symm a)
  rw [StarAlgEquiv.apply_symm_apply] at h
  show π (f.symm a) = _
  rw [h, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  rw [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

/-- A representation composed with an automorphism commuting with `f` has the implementers of
`f`. -/
theorem IsImplementer.comp_of_commute (hf : π.IsImplementer f u) {Θ : B ≃⋆ₐ[ℂ] B}
    (h : Commute Θ f) : (π.comp (Θ : B →⋆ₐ[ℂ] B)).IsImplementer f u := fun a => by
  show π (Θ (f a)) = _
  rw [← StarAlgEquiv.mul_apply, h.eq, StarAlgEquiv.mul_apply, hf]
  rfl

/-- An implementer that conjugates the element `π a` to itself commutes with it. -/
theorem IsImplementer.commute_apply (hf : π.IsImplementer f u) {a : B} (ha : f a = a) :
    Commute (π a) (u : H →L[ℂ] H) := by
  have h := hf a
  rw [ha] at h
  calc π a * u = (u : H →L[ℂ] H) * π a * star (u : H →L[ℂ] H) * u := by rw [← h]
    _ = u * π a := by rw [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

end StarAlgHom

/-- The scalar unitaries. -/
noncomputable def Unitary.scalarHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Circle →* unitary (H →L[ℂ] H) where
  toFun z := ⟨(z : ℂ) • 1, Unitary.mem_iff.2 ⟨by
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def, ← Circle.coe_inv_eq_conj,
        ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul], by
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, RCLike.star_def, ← Circle.coe_inv_eq_conj,
        ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp [smul_smul, mul_comm])

namespace Unitary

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

end Unitary

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B} {u w : unitary (H →L[ℂ] H)}

theorem IsImplementer.scalarHom (z : Circle) :
    π.IsImplementer 1 (Unitary.scalarHom H z) := fun a => by
  have h : ((Unitary.scalarHom H z : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * π a =
      π a * (Unitary.scalarHom H z : unitary (H →L[ℂ] H)) := by
    show ((z : ℂ) • 1) * π a = π a * ((z : ℂ) • 1)
    simp
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem (Unitary.scalarHom H z).2, mul_one]
  rfl

/-- In an irreducible representation two implementers of one automorphism differ by a scalar. -/
theorem IsImplementer.exists_eq_scalarHom_mul (hπ : π.IsIrreducibleRep)
    (hu : π.IsImplementer f u) (hw : π.IsImplementer f w) :
    ∃ z, w = Unitary.scalarHom H z * u := by
  obtain ⟨z, hz⟩ := hπ.exists_circle_smul (u := u) (u' := w) fun a => by rw [← hu a, ← hw a]
  exact ⟨z, Subtype.ext (hz.trans (Unitary.coe_scalarHom_mul z u).symm)⟩

end StarAlgHom

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {L R S : Set V} {f g Θ : A ≃⋆ₐ[ℂ] A} {u w : unitary (H →L[ℂ] H)}
include hι

/-- In a representation of type I on `S`, the factor in `S` of an implemented product is
implemented by a unitary of the factor of `S`. -/
theorem exists_isImplementer_mem_of_mul
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hf : f ∈ hι.supportedAut Sᶜ) (hg : g ∈ hι.supportedAut S)
    (hw : σ.IsImplementer (f * g) w) :
    ∃ u, σ.IsImplementer g u ∧
      (u : H →L[ℂ] H) ∈ (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra := by
  have : IsClosed (hι.regionAlgebra S : Set A) := hι.isClosed_regionAlgebra S
  let _ : CStarAlgebra (hι.regionAlgebra S) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra S)
  set σS := σ.comp (hι.regionAlgebra S).subtype
  obtain ⟨g', hg'⟩ := exists_restrictAut (hι.regionAlgebra S) g
    (Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => (hg.2 a ha).1)
      fun a ha => ⟨g.symm a, (hg.2 a ha).2, g.apply_symm_apply a⟩)
  have hwS : ∀ a : hι.regionAlgebra S,
      (w : H →L[ℂ] H) * σS a * star (w : H →L[ℂ] H) = σS (g' a) := fun a => by
    show _ = σ (g' a : A)
    rw [hg', ← hf.1 (g a) (by rw [compl_compl]; exact (hg.2 a a.2).1), ← StarAlgEquiv.mul_apply,
      hw]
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
  refine ⟨u, fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra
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
theorem exists_isImplementer_of_mul
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hR : R ⊆ S) (hL : L ⊆ Sᶜ) (hΘR : ∀ g ∈ hι.supportedAut R, Commute Θ g)
    (hΘL : ∀ f ∈ hι.supportedAut L, Commute Θ f)
    (hf : f ∈ hι.supportedAut L) (hg : g ∈ hι.supportedAut R)
    (hw : (σ.comp (Θ : A →⋆ₐ[ℂ] A)).IsImplementer (f * g) w) :
    ∃ u, (σ.comp (Θ : A →⋆ₐ[ℂ] A)).IsImplementer g u := by
  have hw' : σ.IsImplementer (f * g) w := fun a => by
    have h := hw (Θ.symm a)
    change σ (Θ ((f * g) (Θ.symm a))) = _ * σ (Θ (Θ.symm a)) * _ at h
    rwa [← StarAlgEquiv.mul_apply, ((hΘL f hf).mul_right (hΘR g hg)).eq, StarAlgEquiv.mul_apply,
      StarAlgEquiv.apply_symm_apply] at h
  obtain ⟨u, hu, -⟩ := hι.exists_isImplementer_mem_of_mul hσ (hι.supportedAut_mono hL hf)
    (hι.supportedAut_mono hR hg) hw'
  exact ⟨u, hu.comp_of_commute (hΘR g hg)⟩

/-- **Implementers of automorphisms supported on the two sides commute.** -/
theorem commute_of_isImplementer
    (hirr : σ.IsIrreducibleRep)
    (hσ : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hR : R ⊆ S) (hL : L ⊆ Sᶜ) (hΘR : ∀ g ∈ hι.supportedAut R, Commute Θ g)
    (hΘL : ∀ f ∈ hι.supportedAut L, Commute Θ f)
    (hf : f ∈ hι.supportedAut L) (hg : g ∈ hι.supportedAut R)
    (hu : (σ.comp (Θ : A →⋆ₐ[ℂ] A)).IsImplementer g u)
    (hw : (σ.comp (Θ : A →⋆ₐ[ℂ] A)).IsImplementer f w) : Commute u w := by
  have back : ∀ {k : A ≃⋆ₐ[ℂ] A} {x : unitary (H →L[ℂ] H)},
      (σ.comp (Θ : A →⋆ₐ[ℂ] A)).IsImplementer k x → Commute Θ k → σ.IsImplementer k x :=
    fun {k x} hx hk a => by
      have h := hx (Θ.symm a)
      change σ (Θ (k (Θ.symm a))) = _ * σ (Θ (Θ.symm a)) * _ at h
      rwa [← StarAlgEquiv.mul_apply, hk.eq, StarAlgEquiv.mul_apply,
        StarAlgEquiv.apply_symm_apply] at h
  have hu' := back hu (hΘR g hg)
  have hw' := back hw (hΘL f hf)
  obtain ⟨v, hv, hvM⟩ := hι.exists_isImplementer_mem_of_mul hσ (f := 1)
    (hι.supportedAut Sᶜ).one_mem (hι.supportedAut_mono hR hg) (by rw [one_mul]; exact hu')
  obtain ⟨z, rfl⟩ := hv.exists_eq_scalarHom_mul hirr hu'
  have hvw : Commute (v : H →L[ℂ] H) (w : H →L[ℂ] H) :=
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hvM fun a =>
      hw'.commute_apply (hι.apply_eq_self_of_disjoint hf
        (Set.disjoint_of_subset_left hL disjoint_compl_left) a.2)
  exact (show Commute (Unitary.scalarHom H z) w from
    (Subgroup.mem_center_iff.1 (Unitary.scalarHom_mem_center z) w).symm).mul_left
      (Subtype.ext hvw.eq)

end Quantum.Lattice.IsQuasiLocalAlgebra
