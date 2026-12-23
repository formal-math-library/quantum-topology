import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Elements that stay along a line

In characteristic zero the elements of a localisation of the line over a field that stay when the
parameter is moved by an infinitesimal are constants.  Modules over the line that come from the
field have the same property.

## Main results

* `SatakeTheory.exists_infinitesimalShift`: the elements of the localisation;
* `SatakeTheory.exists_eq_of_semilinear_eq`: elements of modules.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory

/-- A semilinear map that takes a basis to a basis takes coordinates to their images. -/
theorem repr_apply_semilinear {S T N O ι : Type*} [CommRing S] [CommRing T] [AddCommGroup N]
    [Module S N] [AddCommGroup O] [Module T O] {ψ : S →+* T} (a : N →ₛₗ[ψ] O)
    (e : Module.Basis ι S N) (e' : Module.Basis ι T O) (h : ∀ i, a (e i) = e' i) (z : N) (i : ι) :
    e'.repr (a z) i = ψ (e.repr z i) := by
  have key : (e'.coord i).comp a = ψ.toSemilinearMap.comp (e.coord i) := e.ext fun j => by
    classical
    simp [h, Finsupp.single_apply, apply_ite ψ]
  exact LinearMap.congr_fun key z

/-- An element of a base change of a free module that has the same image under two maps of rings
comes from the module, if the scalars with the same images do. -/
theorem exists_eq_of_semilinear_eq {R S T M N O : Type*} [CommRing R] [CommRing S]
    [CommRing T] [AddCommGroup M] [Module R M] [Module.Free R M] [AddCommGroup N] [Module S N]
    [AddCommGroup O] [Module T O] {φ : R →+* S} {ψ₀ ψ₁ : S →+* T} {χ : R →+* T}
    {b : M →ₛₗ[φ] N} {a₀ : N →ₛₗ[ψ₀] O} {a₁ : N →ₛₗ[ψ₁] O} {c : M →ₛₗ[χ] O}
    (hb : b.IsSemilinearBaseChange) (hc : c.IsSemilinearBaseChange)
    (h₀ : ∀ m, a₀ (b m) = c m) (h₁ : ∀ m, a₁ (b m) = c m)
    (hφ : ∀ s, ψ₀ s = ψ₁ s → ∃ r, φ r = s) {y : N} (hy : a₀ y = a₁ y) : ∃ m, b m = y := by
  unfold LinearMap.IsSemilinearBaseChange at hb hc
  let v := Module.Free.chooseBasis R M
  obtain ⟨e, he⟩ : ∃ e : Module.Basis _ S N, ∀ i, e i = b (v i) := by
    algebraize [φ]
    let : Module R N := Module.compHom N φ
    have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact ⟨IsBaseChange.basis v hb, fun i => IsBaseChange.basis_apply v hb i⟩
  obtain ⟨e', he'⟩ : ∃ e : Module.Basis _ T O, ∀ i, e i = c (v i) := by
    algebraize [χ]
    let : Module R O := Module.compHom O χ
    have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact ⟨IsBaseChange.basis v hc, fun i => IsBaseChange.basis_apply v hc i⟩
  choose r hr using fun i => hφ (e.repr y i) <| by
    rw [← repr_apply_semilinear a₀ e e' (fun i => by rw [he, he', h₀]),
      ← repr_apply_semilinear a₁ e e' (fun i => by rw [he, he', h₁]), hy]
  refine ⟨∑ i ∈ (e.repr y).support, r i • v i, ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e.linearCombination_repr y)
  rw [b.map_smulₛₗ, hr, ← he]
  rfl

section Polynomials

open Polynomial

/-- Polynomials with Wronskian zero are proportional. -/
theorem exists_eq_C_mul_of_wronskian {K : Type*} [Field K] [CharZero K] {p q : K[X]} (hq : q ≠ 0)
    (h : wronskian p q = 0) : ∃ c : K, p = C c * q := by
  classical
  let := EuclideanDomain.gcdMonoid K[X]
  obtain ⟨p₁, q₁, hp, hq', hu⟩ := extract_gcd p q
  have hd : gcd p q ≠ 0 := fun h0 => hq (by rw [hq', h0, zero_mul])
  generalize gcd p q = d at *
  subst hp hq'
  have hw : d ^ 2 * wronskian p₁ q₁ = 0 := by
    rw [← h, wronskian, wronskian, derivative_mul, derivative_mul]
    ring
  obtain ⟨h₁, h₂⟩ := ((gcd_isUnit_iff p₁ q₁).1 hu).wronskian_eq_zero_iff.1
    ((mul_eq_zero.1 hw).resolve_left (pow_ne_zero 2 hd))
  obtain ⟨a, rfl⟩ : ∃ a, C a = p₁ := ⟨_, (eq_C_of_derivative_eq_zero h₁).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, C c = q₁ := ⟨_, (eq_C_of_derivative_eq_zero h₂).symm⟩
  have hc : c ≠ 0 := fun h0 => hq (by rw [h0, C_0, mul_zero])
  exact ⟨a / c, by rw [mul_left_comm, ← C_mul, div_mul_cancel₀ _ hc]⟩

open TrivSqZeroExt in
private theorem exists_infinitesimalShift_of_isLocalization {K B : Type*} [Field K] [CharZero K]
    [CommRing B] [Algebra K B] [Algebra K[X] B] [IsScalarTower K K[X] B] {f : K[X]} (hf : f ≠ 0)
    [IsLocalization (Submonoid.powers f) B] :
    ∃ τ : B →ₐ[K] DualNumber B, (∀ b, (τ b).fst = b) ∧
      ∀ b, τ b = inl b → ∃ c : K, algebraMap K _ c = b := by
  let g : K[X] →ₐ[K] DualNumber B := aeval (inl (algebraMap K[X] B X) + DualNumber.eps)
  have hx : ∀ p : K[X], aeval (inl (algebraMap K[X] B X) : DualNumber B) p =
      inl (algebraMap K[X] B p) := fun p => by
    rw [← inlAlgHom_apply K B B, ← inlAlgHom_apply K B B, aeval_algHom_apply,
      aeval_algebraMap_apply, aeval_X_left_apply]
  have hg : ∀ p, g p = inl (algebraMap K[X] B p) + inr (algebraMap K[X] B p.derivative) := fun p =>
    (aeval_add_of_sq_eq_zero p _ _ (by rw [pow_two, DualNumber.eps_mul_eps])).trans (by
      rw [hx, hx, DualNumber.eps, inl_mul_inr, smul_eq_mul, mul_one])
  have hfst : ∀ p, (g p).fst = algebraMap K[X] B p := fun p => by
    rw [hg, fst_add, fst_inl, fst_inr, add_zero]
  have hsnd : ∀ p, (g p).snd = algebraMap K[X] B p.derivative := fun p => by
    rw [hg, snd_add, snd_inl, snd_inr, zero_add]
  have hu : ∀ y : Submonoid.powers f, IsUnit (g y) := fun y => by
    rw [isUnit_iff_isUnit_fst, hfst]
    exact IsLocalization.map_units B y
  let τ : B →ₐ[K] DualNumber B := IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := g) hu
  have hτ : ∀ p, τ (algebraMap K[X] B p) = g p := fun p => IsLocalization.lift_eq _ p
  refine ⟨τ, fun b => ?_, fun b hb => ?_⟩ <;>
    obtain ⟨⟨p, y⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) b <;>
      have h' := congrArg τ h <;> rw [map_mul, hτ, hτ] at h'
  · have h₁ := congrArg fst h'
    rw [fst_mul, hfst, hfst, ← h] at h₁
    exact (IsLocalization.map_units B y).mul_right_cancel h₁
  · have h₂ := congrArg snd h'
    rw [hb, snd_mul, hsnd, hsnd, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul] at h₂
    have hinj : Function.Injective (algebraMap K[X] B) :=
      IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
    have hy : (y : K[X]) ≠ 0 := by
      obtain ⟨n, hn⟩ := y.2
      exact hn ▸ pow_ne_zero n hf
    obtain ⟨c, hc⟩ := exists_eq_C_mul_of_wronskian (p := p) hy (hinj (by
      rw [wronskian, map_sub, map_mul, map_mul, map_zero, ← h, ← h₂]
      ring))
    refine ⟨c, (IsLocalization.map_units B y).mul_right_cancel ?_⟩
    rw [h, hc, map_mul, IsScalarTower.algebraMap_apply K K[X] B, algebraMap_eq]

open TrivSqZeroExt in
/-- In characteristic zero the elements of `K[s]_f` that stay when the parameter is moved by an
infinitesimal are constants. -/
theorem exists_infinitesimalShift {K : Type*} [Field K] [CharZero K] {f : K[X]} (hf : f ≠ 0) :
    ∃ τ : Localization.Away f →ₐ[K] DualNumber (Localization.Away f), (∀ b, (τ b).fst = b) ∧
      ∀ b, τ b = inl b → ∃ c : K, algebraMap K _ c = b :=
  exists_infinitesimalShift_of_isLocalization hf

end Polynomials

/-- Modules over a field are free. -/
theorem free_of_isField {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h : IsField R) :
    Module.Free R M := by
  obtain ⟨F, hF⟩ : ∃ F : Field R, F.toCommRing = ‹CommRing R› := ⟨h.toField, rfl⟩
  subst hF
  infer_instance

variable {k : Type u} [Field k]

/-- Maps of algebras that agree up to nilpotents agree on reductions. -/
theorem resolvedReduction_map_eq [CharZero k] {A B : CommAlgCat.{u} k} {f g : A ⟶ B}
    (h : ∀ a, IsNilpotent (f.hom a - g.hom a)) :
    (resolvedReduction k).map f = (resolvedReduction k).map g := by
  refine (cancel_mono ((resolvedReductionIso k).hom.app B)).1 ?_
  rw [NatTrans.naturality, NatTrans.naturality]
  refine congrArg ((resolvedReductionIso k).hom.app A ≫ ·) (CommAlgCat.hom_ext ?_)
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq.2 (mem_nilradical.2 (h a))

end SatakeTheory

end
