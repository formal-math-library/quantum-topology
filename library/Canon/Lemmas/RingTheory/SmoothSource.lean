/-
Smoothness descends along smooth faithfully flat maps of the source.
-/
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Smoothness descends along smooth surjections

If `C → A` is smooth and faithfully flat and `A` is smooth over `k`, then so is `C`, provided
that `C` is finitely presented over `k`: the quotient of a smooth variety by a free action of a
smooth group is smooth.

For a presentation `C = S ⧸ J` and a piece of `A` that is standard smooth over `C`, lifted
equations give a flat lift `T` over `S ⧸ J²`.  A section of `T → A` over `k` writes the image of
`J` in `T` by the partial derivatives, so the cotangent complex of `C` becomes injective over `A`.

## Main results

* `Algebra.Generators.injective_lTensor_cotangentComplex`: the local statement.
* `Algebra.Smooth.of_faithfullyFlat_source`: `C` is smooth over `k`.
-/

open TensorProduct MvPolynomial

universe u

namespace MvPolynomial

/-- Two evaluations at tuples whose differences multiply to zero differ by the first derivative
applied to the differences. -/
theorem aeval_sub_aeval_eq_sum_pderiv {k T ι : Type*} [CommRing k] [CommRing T] [Algebra k T]
    [Fintype ι] {v w : ι → T} (h : ∀ i j, (v i - w i) * (v j - w j) = 0)
    (s : MvPolynomial ι k) :
    aeval v s - aeval w s = ∑ i, aeval w (pderiv i s) * (v i - w i) := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hq]
    ring
  | mul_X p n hp =>
    have h₁ : (aeval v p - aeval w p) * (v n - w n) = 0 := by
      rw [hp, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, h, mul_zero]
    have h₂ : ∀ i, aeval w (pderiv i (p * X n)) * (v i - w i) =
        w n * (aeval w (pderiv i p) * (v i - w i)) +
          if i = n then aeval w p * (v i - w i) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X]
      by_cases hin : i = n
      · subst hin
        simp
        ring
      · simp [Ne.symm hin, hin]
        ring
    rw [Finset.sum_congr rfl fun i _ ↦ h₂ i, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq' Finset.univ n]
    simp only [Finset.mem_univ, if_true, map_mul, aeval_X]
    linear_combination h₁

end MvPolynomial

namespace Algebra

variable {k C A : Type u} [CommRing k] [CommRing C] [CommRing A] [Algebra k C] [Algebra k A]
  [Algebra C A] [IsScalarTower k C A]

/-- A standard smooth algebra lifts along a surjection of rings with nil kernel to a standard
smooth algebra. -/
theorem IsStandardSmooth.exists_lift_of_le_nilradical {B : Type*} [CommRing B] (π : B →+* C)
    (hπ : Function.Surjective π) (hnil : RingHom.ker π ≤ nilradical B) [IsStandardSmooth C A] :
    ∃ (σ₀ : Type) (I : Ideal (MvPolynomial σ₀ B)) (g : MvPolynomial σ₀ B ⧸ I →+* A),
      IsStandardSmooth B (MvPolynomial σ₀ B ⧸ I) ∧ Function.Surjective g ∧
      (∀ b, g (algebraMap B _ b) = algebraMap C A (π b)) ∧
      RingHom.ker g ≤ (RingHom.ker π).map (algebraMap B (MvPolynomial σ₀ B ⧸ I)) := by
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
      (RingHom.ker π).map (algebraMap B (MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v))) := by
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
      have hle : (RingHom.ker π).map (algebraMap B (MvPolynomial σ₀ B ⧸ Ideal.span (Set.range v))) ≤
          nilradical _ :=
        Ideal.map_le_iff_le_comap.2 fun x hx ↦ (mem_nilradical.1 (hnil hx)).map _
      have h5 : IsNilpotent (PT.jacobian * y - 1) := hle (hgker h3)
      simpa using h5.isUnit_one_add
    exact isUnit_of_mul_isUnit_left h4
  refine ⟨σ₀, _, g, SubmersivePresentation.isStandardSmooth ⟨PT, hunit⟩, hg, fun b ↦ ?_, hgker⟩
  show aeval Q.val (MvPolynomial.map π (MvPolynomial.C b)) = _
  simp

/-- A standard smooth algebra lifts along a surjection of rings with square-zero kernel. -/
theorem IsStandardSmooth.exists_lift {B : Type*} [CommRing B] (π : B →+* C)
    (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥) [IsStandardSmooth C A] :
    ∃ (σ₀ : Type) (I : Ideal (MvPolynomial σ₀ B)) (g : MvPolynomial σ₀ B ⧸ I →+* A),
      Smooth B (MvPolynomial σ₀ B ⧸ I) ∧ Function.Surjective g ∧
      (∀ b, g (algebraMap B _ b) = algebraMap C A (π b)) ∧ RingHom.ker g ^ 2 = ⊥ := by
  obtain ⟨σ₀, I, g, hs, hg, hc, hker⟩ := IsStandardSmooth.exists_lift_of_le_nilradical (A := A) π hπ
    fun x hx ↦ ⟨2, by simpa [hsq] using Ideal.pow_mem_pow hx 2⟩
  refine ⟨σ₀, I, g, RingHom.smooth_algebraMap.mp
    (RingHom.isStandardSmooth_algebraMap.mpr hs).smooth, hg, hc, ?_⟩
  refine le_bot_iff.mp ((Ideal.pow_right_mono hker 2).trans ?_)
  rw [← Ideal.map_pow, hsq, Ideal.map_bot]

/-- A standard smooth map lifts along a surjection of rings with nil kernel to a standard smooth
map, by a surjection with nil kernel. -/
theorem _root_.RingHom.IsStandardSmooth.exists_lift_of_le_nilradical {B C A : Type u} [CommRing B]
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

/-- A flat lift over `S ⧸ J²` of an algebra that is formally smooth over `k` makes the cotangent
complex of the presentation `S ⧸ J` injective over it. -/
theorem Generators.injective_lTensor_cotangentComplex_of_lift {ι : Type*} [Fintype ι]
    (P : Generators k C ι) [FormallySmooth k A] {T : Type*} [CommRing T]
    [Algebra (MvPolynomial ι k ⧸ P.ker ^ 2) T] [Algebra k T]
    [Module.Flat (MvPolynomial ι k ⧸ P.ker ^ 2) T]
    (hkT : ∀ c : k, algebraMap k T c = algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (algebraMap k _ c))
    (g : T →ₐ[k] A) (hg : Function.Surjective g) (hsq : RingHom.ker g.toRingHom ^ 2 = ⊥)
    (hgP : ∀ p : MvPolynomial ι k, g (algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T
      (Ideal.Quotient.mk _ p)) = algebraMap C A (aeval P.val p)) :
    Function.Injective (P.toExtension.cotangentComplex.lTensor A) := by
  classical
  have htower : IsScalarTower k (MvPolynomial ι k ⧸ P.ker ^ 2) T := .of_algebraMap_eq hkT
  have hJmem : ∀ p, p ∈ P.ker ↔ aeval P.val p = 0 := fun p ↦ by
    rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker]
  have hmul : ∀ {x y}, g x = 0 → g y = 0 → x * y = 0 := fun {x y} hx hy ↦ by
    have : x * y ∈ RingHom.ker g.toRingHom ^ 2 := pow_two (RingHom.ker g.toRingHom) ▸
      Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)
    rwa [hsq, Ideal.mem_bot] at this
  -- A section of `g` writes the image of `J` in the lift by the partial derivatives.
  let s : A →ₐ[k] T := FormallySmooth.liftOfSurjective (AlgHom.id k A) g hg ⟨2, hsq⟩
  have hs : ∀ a, g (s a) = a := fun a ↦
    AlgHom.congr_fun (FormallySmooth.comp_liftOfSurjective _ _ _ _) a
  let x : ι → T := fun i ↦
    algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (Ideal.Quotient.mk _ (X i))
  let w : ι → T := fun i ↦ s (algebraMap C A (P.val i))
  have hx : ∀ p : MvPolynomial ι k,
      algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (Ideal.Quotient.mk _ p) = aeval x p := fun p ↦
    AlgHom.congr_fun (MvPolynomial.aeval_unique
      ((IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ P.ker ^ 2) T).comp
        (Ideal.Quotient.mkₐ k _))) p
  have hw : ∀ p : MvPolynomial ι k, aeval w p = s (algebraMap C A (aeval P.val p)) := fun p ↦
    (AlgHom.congr_fun (MvPolynomial.comp_aeval P.val
      (s.comp (IsScalarTower.toAlgHom k C A))) p).symm
  have hgx : ∀ p : MvPolynomial ι k,
      g (algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (Ideal.Quotient.mk _ p)) =
        algebraMap C A (aeval P.val p) := hgP
  have hxw : ∀ i, g (x i - w i) = 0 := fun i ↦ by
    rw [map_sub, hgx, hs, aeval_X, sub_self]
  have hJ : ∀ j ∈ P.ker, algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (Ideal.Quotient.mk _ j) =
      ∑ i, s (algebraMap C A (aeval P.val (pderiv i j))) * (x i - w i) := by
    intro j hj
    have h0 : aeval P.val j = 0 := (hJmem j).mp hj
    have := aeval_sub_aeval_eq_sum_pderiv (fun i i' ↦ hmul (hxw i) (hxw i')) j (v := x) (w := w)
    simpa only [hw, h0, map_zero, sub_zero, ← hx] using this
  -- Descend the vanishing to `A ⊗ J ⧸ J²` by flatness.
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨F, rfl⟩ := TensorProduct.exists_finset z
  choose r hr using fun p : A × P.toExtension.Cotangent ↦ Extension.Cotangent.mk_surjective p.2
  have hcoord : ∀ i, ∑ p ∈ F, p.1 * algebraMap C A (aeval P.val (pderiv i (r p).1)) = 0 := by
    intro i
    have := congrArg (fun y ↦ _root_.TensorProduct.rid C A ((P.cotangentSpaceBasis.coord i).lTensor A y)) hz
    simp only [map_sum, LinearMap.lTensor_tmul, map_zero, _root_.TensorProduct.rid_tmul] at this
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) this
    rw [← hr p, Extension.cotangentComplex_mk, Module.Basis.coord_apply,
      Generators.cotangentSpaceBasis_repr_one_tmul, Algebra.smul_def, mul_comm]
  let j' : A × P.toExtension.Cotangent → (P.ker).cotangentIdeal := fun p ↦
    ⟨Ideal.Quotient.mk _ (r p).1, Submodule.mem_map_of_mem
      (f := (Ideal.Quotient.mk _).toSemilinearMap) (r p).2⟩
  have hzero : ∑ p ∈ F, s p.1 ⊗ₜ[MvPolynomial ι k ⧸ P.ker ^ 2] j' p = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := T) (P.ker).cotangentIdeal.subtype
      Subtype.val_injective
    apply (_root_.TensorProduct.rid (MvPolynomial ι k ⧸ P.ker ^ 2) T).injective
    simp only [map_sum, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, map_zero,
      Submodule.subtype_apply, Algebra.smul_def]
    calc ∑ p ∈ F, algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) T (Ideal.Quotient.mk _ (r p).1) * s p.1
        = ∑ i, s (∑ p ∈ F, p.1 * algebraMap C A (aeval P.val (pderiv i (r p).1))) * (x i - w i) := by
          rw [Finset.sum_congr rfl fun p _ ↦ show _ =
            ∑ i, s (p.1 * algebraMap C A (aeval P.val (pderiv i (r p).1))) * (x i - w i) by
              rw [hJ _ (r p).2, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hcoord, map_zero, zero_mul]
  let q : P.ker.cotangentIdeal →+ P.toExtension.Cotangent :=
    AddMonoidHom.mk' (fun j ↦ Extension.Cotangent.of (P.ker.cotangentEquivIdeal.symm j))
      fun a b ↦ by
        show Extension.Cotangent.of _ = Extension.Cotangent.of _ + Extension.Cotangent.of _
        rw [map_add]; rfl
  have hq : ∀ (c : MvPolynomial ι k) (j : P.ker.cotangentIdeal),
      q (Ideal.Quotient.mk (P.ker ^ 2) c • j) = aeval P.val c • q j := by
    intro c j
    have h1 : P.ker.cotangentEquivIdeal.symm (c • j) = c • P.ker.cotangentEquivIdeal.symm j :=
      map_smul _ c j
    show Extension.Cotangent.of (P.ker.cotangentEquivIdeal.symm (c • j)) = _
    rw [h1, ← P.algebraMap_apply, IsScalarTower.algebraMap_smul (R := P.Ring) C c (q j)]
    exact (Extension.Cotangent.val_smul' (P := P.toExtension) c (q j)).symm
  have hbal : ∀ (c : MvPolynomial ι k) (t : T) (j : P.ker.cotangentIdeal),
      g (Ideal.Quotient.mk (P.ker ^ 2) c • t) ⊗ₜ[C] q j =
        g t ⊗ₜ[C] q (Ideal.Quotient.mk (P.ker ^ 2) c • j) := by
    intro c t j
    rw [hq, Algebra.smul_def, map_mul, hgx, ← Algebra.smul_def, TensorProduct.smul_tmul]
  let F : T →+ P.ker.cotangentIdeal →+ A ⊗[C] P.toExtension.Cotangent :=
    AddMonoidHom.mk' (fun t ↦ (TensorProduct.mk C A P.toExtension.Cotangent (g t)).toAddMonoidHom.comp q)
      fun a b ↦ by
        refine AddMonoidHom.ext fun j ↦ ?_
        show g (a + b) ⊗ₜ[C] q j = g a ⊗ₜ[C] q j + g b ⊗ₜ[C] q j
        rw [map_add, add_tmul]
  have hF : ∀ (c : MvPolynomial ι k ⧸ P.ker ^ 2) (t : T) (j : P.ker.cotangentIdeal),
      F (c • t) j = F t (c • j) := fun c t j ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    show g (Ideal.Quotient.mk (P.ker ^ 2) c • t) ⊗ₜ[C] q j =
      g t ⊗ₜ[C] q (Ideal.Quotient.mk (P.ker ^ 2) c • j)
    exact hbal c t j
  have hFapp : ∀ t j, F t j = g t ⊗ₜ[C] q j := fun _ _ ↦ rfl
  clear_value F
  let Φ := TensorProduct.liftAddHom (R := MvPolynomial ι k ⧸ P.ker ^ 2) F hF
  have := congrArg Φ hzero
  simp only [map_sum, map_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) this
  show p.1 ⊗ₜ[C] p.2 = F (s p.1) (j' p)
  rw [hFapp, hs]
  congr 1
  exact (hr p).symm.trans (congrArg Extension.Cotangent.of
    ((P.ker).cotangentEquivIdeal_symm_apply _ (r p).2).symm)

/-- Over a standard smooth `C`-algebra which is formally smooth over `k`, the cotangent complex
of a presentation of `C` over `k` is injective. -/
theorem Generators.injective_lTensor_cotangentComplex {ι : Type*} [Fintype ι]
    (P : Generators k C ι) [IsStandardSmooth C A] [FormallySmooth k A] :
    Function.Injective (P.toExtension.cotangentComplex.lTensor A) := by
  classical
  have hJmem : ∀ p, p ∈ P.ker ↔ aeval P.val p = 0 := fun p ↦ by
    rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker]
  let π : MvPolynomial ι k ⧸ P.ker ^ 2 →ₐ[k] C :=
    Ideal.Quotient.liftₐ (P.ker ^ 2) (aeval P.val)
      fun x hx ↦ (hJmem x).mp (Ideal.pow_le_self two_ne_zero hx)
  have hπ : Function.Surjective π := fun c ↦ ⟨Ideal.Quotient.mk _ (P.σ c), P.aeval_val_σ c⟩
  have hker : RingHom.ker π.toRingHom = P.ker.cotangentIdeal := by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun hs ↦ Submodule.mem_map_of_mem (f := (Ideal.Quotient.mk _).toSemilinearMap)
      ((hJmem s).mpr hs), ?_⟩
    rintro ⟨j, hj, hjs⟩
    rw [RingHom.mem_ker, ← hjs]
    exact (hJmem j).mp hj
  obtain ⟨σ₀, I, g', hsmooth, hg', hgπ, hgsq⟩ := IsStandardSmooth.exists_lift (A := A) π.toRingHom hπ
    (by rw [hker, Ideal.cotangentIdeal_square])
  let _ : Algebra k (MvPolynomial σ₀ (MvPolynomial ι k ⧸ P.ker ^ 2) ⧸ I) :=
    ((algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) _).comp (algebraMap k _)).toAlgebra
  let g : MvPolynomial σ₀ (MvPolynomial ι k ⧸ P.ker ^ 2) ⧸ I →ₐ[k] A :=
    { g' with
      commutes' := fun c ↦ by
        show g' (algebraMap (MvPolynomial ι k ⧸ P.ker ^ 2) _ (algebraMap k _ c)) = _
        rw [hgπ]
        show algebraMap C A (π (algebraMap k _ c)) = _
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  exact P.injective_lTensor_cotangentComplex_of_lift (fun _ ↦ rfl) g hg' hgsq fun p ↦ hgπ _

omit [Algebra k A] [IsScalarTower k C A] in
/-- The cotangent complex over `A` is injective when it is so over a Zariski cover of `A`. -/
theorem Generators.injective_lTensor_cotangentComplex_of_span {ι : Type*} (P : Generators k C ι)
    {s : Set A} (hs : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, Function.Injective
      (P.toExtension.cotangentComplex.lTensor (Localization.Away f))) :
    Function.Injective (P.toExtension.cotangentComplex.lTensor A) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hann : ∀ f ∈ s, ∃ n : ℕ, f ^ n • z = 0 := by
    intro f hf
    let ρ : A →ₗ[C] Localization.Away f := (IsScalarTower.toAlgHom C A _).toLinearMap
    have h0 : ρ.rTensor P.toExtension.Cotangent z = 0 := h f hf (by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply, hz, map_zero, map_zero])
    let L : A ⊗[C] P.toExtension.Cotangent →ₗ[A] Localization.Away f ⊗[A]
        (A ⊗[C] P.toExtension.Cotangent) := TensorProduct.mk A (Localization.Away f) _ 1
    have hcomp : ∀ y, L y = (AlgebraTensorModule.cancelBaseChange C A A (Localization.Away f)
        P.toExtension.Cotangent).symm (ρ.rTensor P.toExtension.Cotangent y) := by
      intro y
      induction y with
      | zero => simp
      | tmul a c =>
        rw [LinearMap.rTensor_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul]
        show (1 : Localization.Away f) ⊗ₜ[A] (a ⊗ₜ[C] c) =
          algebraMap A (Localization.Away f) a ⊗ₜ[A] ((1 : A) ⊗ₜ[C] c)
        rw [← mul_one (algebraMap A (Localization.Away f) a), ← Algebra.smul_def, smul_tmul,
          smul_tmul', smul_eq_mul, mul_one]
      | add y y' hy hy' => simp only [map_add, hy, hy']
    have hL : L z = 0 := by rw [hcomp, h0, map_zero]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) L).mp hL
    exact ⟨n, hn⟩
  choose! n hn using hann
  have : (1 : A) • z = 0 := by
    have hle : Ideal.span (Set.range fun f : s ↦ f.1 ^ n f) ≤
        LinearMap.ker (LinearMap.toSpanSingleton A (A ⊗[C] P.toExtension.Cotangent) z) :=
      Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hn f f.2)
    refine hle (?_ : (1 : A) ∈ _)
    rw [← Ideal.eq_top_iff_one]
    exact Ideal.span_range_pow_eq_top _ hs _
  rwa [one_smul] at this

variable (k C A) in
/-- If `C → A` is smooth and faithfully flat and `A` is smooth over `k`, then the finitely
presented `k`-algebra `C` is smooth over `k`. -/
theorem Smooth.of_faithfullyFlat_source [FinitePresentation k C] [Smooth C A]
    [Module.FaithfullyFlat C A] [Smooth k A] : Smooth k C := by
  refine ⟨?_, inferInstance⟩
  let Pr := Presentation.ofFinitePresentation k C
  have := Fintype.ofFinite (Fin (Presentation.ofFinitePresentationVars k C))
  rw [formallySmooth_iff]
  constructor
  · have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k C A) :=
      (injective_iff_map_eq_zero _).2 fun x hx ↦ by
        obtain ⟨y, rfl⟩ := (H1Cotangent.exact_δ_mapBaseChange k C A x).mp hx
        rw [Subsingleton.elim y 0, map_zero]
    obtain ⟨t, ht⟩ := Module.projective_lifting_property (KaehlerDifferential.map k C A A)
      LinearMap.id (KaehlerDifferential.map_surjective k C A)
    obtain ⟨-, l, hl⟩ := ((Function.Exact.split_tfae'
      (KaehlerDifferential.exact_mapBaseChange_map k C A)).out 0 1).mp
      (⟨hinj, t, ht⟩ : Function.Injective (KaehlerDifferential.mapBaseChange k C A) ∧
        ∃ l, KaehlerDifferential.map k C A A ∘ₗ l = LinearMap.id)
    have : Module.Projective A (A ⊗[C] Ω[C⁄k]) := .of_split _ l hl
    have : Module.Flat C Ω[C⁄k] := Module.Flat.of_flat_tensorProduct _ _ A
    exact Module.Flat.projective_of_finitePresentation
  · obtain ⟨s, hs, hss⟩ := Smooth.exists_span_eq_top_isStandardSmooth C A
    have hA : Function.Injective (Pr.toExtension.cotangentComplex.lTensor A) :=
      Pr.toGenerators.injective_lTensor_cotangentComplex_of_span hs fun f hf ↦ by
        have := hss f hf
        exact Pr.toGenerators.injective_lTensor_cotangentComplex
    rw [Module.FaithfullyFlat.lTensor_injective_iff_injective C A] at hA
    have : FormallySmooth k Pr.toExtension.Ring := inferInstanceAs (FormallySmooth k (MvPolynomial _ k))
    exact (Extension.cotangentComplex_injective_iff Pr.toExtension).mp hA

end Algebra
