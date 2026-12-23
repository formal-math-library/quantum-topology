import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Smoothness descends along smooth surjections

If `C → A` is smooth and faithfully flat and `A` is smooth over `k`, then so is `C`, provided
that `C` is finitely presented over `k`: the quotient of a smooth variety by a free action of a
smooth group is smooth.

For a presentation `C = S ⧸ J` and a piece of `A` that is standard smooth over `C`, lifted
equations give a flat lift `T` over `S ⧸ J²`.  A section of `T → A` over `k` writes the image of
`J` in `T` by the partial derivatives, so the cotangent complex of `C` becomes injective over `A`.
-/

open TensorProduct MvPolynomial

universe u

namespace SatakeTheory.RankOne.Algebra

open _root_.Algebra

variable {C A : Type u} [CommRing C] [CommRing A] [Algebra C A]

/-- A standard smooth algebra lifts along a surjection of rings with nil kernel to a standard
smooth algebra. -/
theorem IsStandardSmooth.exists_lift_of_le_nilradical {B : Type*} [CommRing B] (π : B →+* C)
    (hπ : Function.Surjective π) (hnil : RingHom.ker π ≤ nilradical B) [IsStandardSmooth C A] :
    ∃ (σ₀ : Type) (I : Ideal (MvPolynomial σ₀ B)) (g : MvPolynomial σ₀ B ⧸ I →+* A),
      IsStandardSmooth B (MvPolynomial σ₀ B ⧸ I) ∧ Function.Surjective g ∧
      (∀ b, g (Algebra.algebraMap B _ b) = Algebra.algebraMap C A (π b)) ∧
      RingHom.ker g ≤ (RingHom.ker π).map (Algebra.algebraMap B (MvPolynomial σ₀ B ⧸ I)) := by
  classical
  obtain ⟨σ₀, τ, _, _, ⟨Q⟩⟩ := IsStandardSmooth.out (R := C) (S := A)
  have := Fintype.ofFinite τ
  have hmap : Function.Surjective (MvPolynomial.map (σ := σ₀) π) :=
    MvPolynomial.map_surjective _ hπ
  choose v hv using fun i ↦ hmap (Q.relation i)
  let e : MvPolynomial σ₀ B →+* A :=
    (MvPolynomial.aeval Q.val).toRingHom.comp (MvPolynomial.map π)
  have hv0 : ∀ i, e (v i) = 0 := fun i ↦ by
    show aeval Q.val (MvPolynomial.map π (v i)) = 0
    rw [hv]; exact Q.aeval_val_relation i
  let g : MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v) →+* A :=
    Ideal.Quotient.lift _ e fun x hx ↦
      (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hv0 i :
        Ideal.span (Set.range v) ≤ RingHom.ker e) hx
  have hg : Function.Surjective g := fun a ↦ by
    obtain ⟨x, hx⟩ := hmap (Q.σ a)
    exact ⟨Ideal.Quotient.mk _ x, by
      show aeval Q.val (MvPolynomial.map π x) = a
      rw [hx, Q.aeval_val_σ]⟩
  have hgker : RingHom.ker g ≤
      (RingHom.ker π).map (Algebra.algebraMap B (MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v))) :=
      by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : MvPolynomial.map π x ∈
        Ideal.map (MvPolynomial.map π) (Ideal.span (Set.range v)) := by
      have h' : Ideal.span (Set.range Q.relation) =
          Ideal.map (MvPolynomial.map π) (Ideal.span (Set.range v)) := by
        rw [Ideal.map_span, ← Set.range_comp]
        exact congrArg Ideal.span (congrArg Set.range (funext fun i ↦ (hv i).symm))
      rw [← h', Q.span_range_relation_eq_ker, Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact hx
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hmap, ← RingHom.ker_eq_comap_bot,
      MvPolynomial.ker_map] at h1
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp h1
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_add]
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span (Set.range v))) hq
    rwa [Ideal.map_map] at this
  let PT : PreSubmersivePresentation B (MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v)) σ₀ τ :=
    PreSubmersivePresentation.naive (v := v) Q.map Q.map_inj
  have hunit : IsUnit PT.jacobian := by
    have h2 : g PT.jacobian = Q.jacobian := by
      rw [PT.jacobian_eq_jacobiMatrix_det, Q.jacobian_eq_jacobiMatrix_det]
      simp only [Generators.algebraMap_eq]
      rw [show PT.val = fun i ↦ Ideal.Quotient.mk _ (X i) from funext fun i ↦ rfl]
      have h7 : ∀ p : MvPolynomial σ₀ B, g (aeval (fun i ↦ Ideal.Quotient.mk _ (X i)) p) =
          aeval Q.val (MvPolynomial.map π p) := fun p ↦ by
        rw [← show Ideal.Quotient.mk _ p = aeval (fun i ↦ Ideal.Quotient.mk _ (X i)) p from
          AlgHom.congr_fun (MvPolynomial.aeval_unique
            (Ideal.Quotient.mkₐ B (Ideal.span (Set.range v)))) p]
        rfl
      refine (h7 _).trans ?_
      show aeval Q.val (MvPolynomial.map π PT.jacobiMatrix.det) = aeval Q.val Q.jacobiMatrix.det
      rw [RingHom.map_det]
      congr 2
      ext i j
      simp only [PT, PreSubmersivePresentation.jacobiMatrix_apply, ← hv j, MvPolynomial.pderiv_map,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      rfl
    obtain ⟨y, hy⟩ := hg (↑Q.jacobian_isUnit.unit⁻¹)
    have h3 : PT.jacobian * y - 1 ∈ RingHom.ker g := by
      rw [RingHom.mem_ker, map_sub, map_mul, h2, hy, IsUnit.mul_val_inv, map_one, sub_self]
    have h4 : IsUnit (PT.jacobian * y) := by
      have hle : (RingHom.ker π).map (Algebra.algebraMap B
        (MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v))) ≤
          nilradical _ :=
        Ideal.map_le_iff_le_comap.2 fun x hx ↦ (mem_nilradical.1 (hnil hx)).map _
      have h5 : IsNilpotent (PT.jacobian * y - 1) := hle (hgker h3)
      simpa using h5.isUnit_one_add
    exact isUnit_of_mul_isUnit_left h4
  refine ⟨σ₀, _, g, SubmersivePresentation.isStandardSmooth ⟨PT, hunit⟩, hg, fun b ↦ ?_, hgker⟩
  show aeval Q.val (MvPolynomial.map π (MvPolynomial.C b)) = _
  simp

/-- A standard smooth map lifts along a surjection of rings with nil kernel to a standard smooth
map, by a surjection with nil kernel. -/
theorem _root_.SatakeTheory.RankOne.RingHom.IsStandardSmooth.exists_lift_of_le_nilradical
    {B C A : Type u} [CommRing B]
    [CommRing C] [CommRing A] {φ : C →+* A} (hφ : φ.IsStandardSmooth) (π : B →+* C)
    (hπ : Function.Surjective π) (hnil : RingHom.ker π ≤ nilradical B) :
    ∃ (A' : Type u) (_ : CommRing A') (φ' : B →+* A') (g : A' →+* A), φ'.IsStandardSmooth ∧
      Function.Surjective g ∧ RingHom.ker g ≤ nilradical A' ∧ g.comp φ' = φ.comp π := by
  algebraize [φ]
  obtain ⟨σ₀, I, g, hs, hg, hc, hker⟩ :=
    IsStandardSmooth.exists_lift_of_le_nilradical (A := A) π hπ hnil
  exact ⟨_, _, algebraMap B _, g, RingHom.isStandardSmooth_algebraMap.2 hs, hg,
    hker.trans (Ideal.map_le_iff_le_comap.2 fun x hx ↦ (mem_nilradical.1 (hnil hx)).map _),
    RingHom.ext hc⟩

end SatakeTheory.RankOne.Algebra
