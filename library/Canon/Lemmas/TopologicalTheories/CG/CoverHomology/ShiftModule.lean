/-
Polynomials that move a shift finitely generated group into a subgroup.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModAlgebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomials in an automorphism that move a group into a subgroup

If an automorphism `t` makes an abelian group finitely generated over the Laurent polynomials and
a polynomial `G` moves it into a stable subgroup `N` up to multiples of `p`, then some polynomial
which is not zero modulo `p` moves it into `N`: this is the determinant trick.  If the group is
`N + (t - 1)` up to a factor prime to `p`, that polynomial has a value at `1` prime to `p`.  A
polynomial in `t` that is not zero modulo `p` divides, modulo `p`, one in `t ^ q`.

## Main results

* `FarTopology.CG.exists_aeval_mem_of_sub_one`: the subgroup and `t - 1`.
* `FarTopology.CG.exists_aeval_mem_of_nsmul`: the subgroup and `p`.
* `FarTopology.CG.exists_expand_eq_mul_add`: a factor that is a polynomial in the power.
-/

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial Polynomial

noncomputable section

namespace FarTopology.CG

/-- Polynomials in endomorphisms commute with an equivariant map. -/
theorem map_aeval_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {s : AddMonoid.End A} {t : AddMonoid.End B} (h : ∀ x, f (s x) = t (f x)) (P : ℤ[X]) (x : A) :
    f (aeval s P x) = aeval t P (f x) := by
  induction P using Polynomial.induction_on' generalizing x with
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact (map_add f _ _).trans (congrArg₂ (· + ·) (hP x) (hQ x))
  | monomial n c =>
    have hn : ∀ (n : ℕ) (x : A), f ((s ^ n) x) = (t ^ n) (f x) := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro x
        rw [pow_succ', pow_succ']
        exact (h _).trans (congrArg t (ih x))
    rw [aeval_monomial, aeval_monomial, eq_intCast, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact (map_zsmul f c _).trans (congrArg (c • ·) (hn n x))

variable {H : Type*} [AddCommGroup H] {t : AddMonoid.End H}

/-- In the module of an automorphism a polynomial acts as that polynomial in the automorphism. -/
theorem toLaurent_smul [Module ℤ[T;T⁻¹] H] (ht : ∀ x : H, (T 1 : ℤ[T;T⁻¹]) • x = t x) (P : ℤ[X])
    (x : H) : toLaurent P • x = aeval t P x := by
  induction P using Polynomial.induction_on' generalizing x with
  | add P Q hP hQ =>
    rw [map_add, map_add, add_smul, hP, hQ]
    rfl
  | monomial n c =>
    have hn : ∀ (n : ℕ) (x : H), (T (n : ℤ) : ℤ[T;T⁻¹]) • x = (t ^ n) x := by
      intro n
      induction n with
      | zero => intro x; rw [Nat.cast_zero, T_zero, one_smul]; rfl
      | succ n ih =>
        intro x
        rw [Nat.cast_succ, add_comm, T_add, mul_smul, ht, ih, pow_succ']
        rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, toLaurent_C, toLaurent_X_pow,
      aeval_C, map_pow, aeval_X, mul_smul, hn,
      show (LaurentPolynomial.C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) from map_intCast _ c,
      Int.cast_smul_eq_zsmul, eq_intCast, ← zsmul_eq_mul]
    rfl

/-- **The determinant trick.**  If an element that the homomorphism `ε` to a domain does not kill
moves a shift finitely generated group into a stable subgroup up to an ideal that `ε` kills, a
polynomial that `ε` does not kill moves it into the subgroup. -/
theorem exists_aeval_mem (ht : Function.Bijective t) (hfg : (⊤ : AddSubgroup H).IsShiftFG t)
    {N : AddSubgroup H} (hN : N.IsShiftStable t) {S : Type*} [CommRing S] [IsDomain S]
    (ε : ℤ[T;T⁻¹] →+* S) {b : ℤ[T;T⁻¹]} (hb : ε b = 0) (G : ℤ[X]) (hG : ε (toLaurent G) ≠ 0)
    (h : letI := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
      ∀ x : H, ∃ z ∈ N, ∃ v, aeval t G x = z + b • v) :
    ∃ P : ℤ[X], ε (toLaurent P) ≠ 0 ∧ ∀ x, aeval t P x ∈ N := by
  let _ : Module ℤ[T;T⁻¹] H := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
  have hT : ∀ x : H, (T 1 : ℤ[T;T⁻¹]) • x = t x := fun x =>
    moduleOfLinearEquiv_T_smul (AddEquiv.ofBijective t ht).toIntLinearEquiv x
  have : Module.Finite ℤ[T;T⁻¹] H := Module.Finite.of_isShiftFG_top hT hfg
  let N' : Submodule ℤ[T;T⁻¹] H :=
    { N with smul_mem' := fun a _ hx => hN.smul_mem hT a hx }
  obtain ⟨r, hr, hr0⟩ := LaurentPolynomial.exists_smul_eq_zero_of_forall_mem_smul_top
    (M := H ⧸ N') ε (Ideal.span {b})
    (fun c hc => by
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hc
      rw [map_mul, hb, zero_mul]) hG fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N' q
      obtain ⟨z, hz, v, hv⟩ := h x
      rw [← Submodule.Quotient.mk_smul, toLaurent_smul hT, hv, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero N').2 hz, zero_add, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow r
  refine ⟨P, fun h0 => hr ?_, fun x => ?_⟩
  · rw [hP, map_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_right ((isUnit_T _).map ε).ne_zero
  · have h1 := hr0 (Submodule.Quotient.mk ((T (n : ℤ) : ℤ[T;T⁻¹]) • x))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_smul, ← hP,
      toLaurent_smul hT] at h1
    exact h1

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The subgroup and `t - 1`.**  If, up to a factor prime to `p`, every element lies in a stable
subgroup plus the image of `t - 1`, a polynomial with value at `1` prime to `p` moves every
element into the subgroup. -/
theorem exists_aeval_mem_of_sub_one (ht : Function.Bijective t)
    (hfg : (⊤ : AddSubgroup H).IsShiftFG t) {N : AddSubgroup H} (hN : N.IsShiftStable t) {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) (h : ∀ x : H, ∃ z ∈ N, ∃ v, m • x = z + (t v - v)) :
    ∃ P : ℤ[X], ¬ (p : ℤ) ∣ P.eval 1 ∧ ∀ x, aeval t P x ∈ N := by
  let ε : ℤ[T;T⁻¹] →+* ZMod p := LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) 1
  have hε : ∀ P : ℤ[X], ε (toLaurent P) = ((P.eval 1 : ℤ) : ZMod p) := fun P => by
    rw [eval₂_toLaurent, Units.val_one, ← map_one (Int.castRingHom (ZMod p)),
      Polynomial.eval₂_at_apply]
    rfl
  obtain ⟨P, hP, hP'⟩ := exists_aeval_mem ht hfg hN ε (b := T 1 - 1)
    (by simp [ε, eval₂_T]) (Polynomial.C m)
    (by rw [hε, Polynomial.eval_C, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hm) fun x => by
      obtain ⟨z, hz, v, hv⟩ := h x
      refine ⟨z, hz, v, ?_⟩
      let _ : Module ℤ[T;T⁻¹] H :=
        moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
      rw [sub_smul, one_smul, moduleOfLinearEquiv_T_smul, aeval_C, eq_intCast]
      exact hv
  refine ⟨P, fun hd => hP ?_, hP'⟩
  rw [hε, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd]

/-- **The subgroup and `p`.**  If a polynomial that is not zero modulo `p` moves every element
into a stable subgroup up to multiples of `p`, some such polynomial moves every element into it. -/
theorem exists_aeval_mem_of_nsmul (ht : Function.Bijective t)
    (hfg : (⊤ : AddSubgroup H).IsShiftFG t) {N : AddSubgroup H} (hN : N.IsShiftStable t)
    {G : ℤ[X]} (hG : G.map (Int.castRingHom (ZMod p)) ≠ 0)
    (h : ∀ x : H, ∃ z ∈ N, ∃ v, aeval t G x = z + p • v) :
    ∃ P : ℤ[X], P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      ∀ x, aeval t P x ∈ N := by
  let X₀ : (RatFunc (ZMod p))ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let ε : ℤ[T;T⁻¹] →+* RatFunc (ZMod p) :=
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc (ZMod p))) X₀
  have hε : ∀ P : ℤ[X], ε (toLaurent P) =
      algebraMap _ (RatFunc (ZMod p)) (P.map (Int.castRingHom (ZMod p))) := fun P => by
    rw [eval₂_toLaurent, ← Polynomial.coe_eval₂RingHom]
    refine congrFun (congrArg DFunLike.coe (Polynomial.ringHom_ext'
        (f := Polynomial.eval₂RingHom _ _)
      (g := (algebraMap (ZMod p)[X] (RatFunc (ZMod p))).comp
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
      (RingHom.ext_int _ _) ?_)) P
    simp [X₀, RatFunc.algebraMap_X]
  obtain ⟨P, hP, hP'⟩ := exists_aeval_mem ht hfg hN ε (b := (p : ℤ[T;T⁻¹]))
    (by rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (RatFunc (ZMod p))),
      ZMod.natCast_self, map_zero]) G
    (by rw [hε]; exact RatFunc.algebraMap_ne_zero hG) fun x => by
      obtain ⟨z, hz, v, hv⟩ := h x
      exact ⟨z, hz, v, by rw [hv, Nat.cast_smul_eq_nsmul]⟩
  exact ⟨P, fun h0 => hP (by rw [hε, h0, map_zero]), hP'⟩

/-- **A factor in the power.**  A polynomial that is not zero modulo `p` divides modulo `p` a
polynomial in `X ^ q` with the same property. -/
theorem exists_expand_eq_mul_add {g : ℤ[X]} (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) (q : ℕ) :
    ∃ f h r : ℤ[X], f.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      Polynomial.expand ℤ q f = g * h + p • r := by
  set gb := g.map (Int.castRingHom (ZMod p)) with hgb
  have : Module.Finite (ZMod p) (AdjoinRoot gb) := (AdjoinRoot.powerBasis hg).finite
  obtain ⟨F, hF, hroot⟩ := IsIntegral.of_finite (ZMod p) (AdjoinRoot.root gb ^ q)
  have hdvd : gb ∣ Polynomial.expand (ZMod p) q F := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, Polynomial.expand_aeval]
    exact hroot
  obtain ⟨hb, hhb⟩ := hdvd
  have hsurj : Function.Surjective (Polynomial.map (Int.castRingHom (ZMod p))) :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  obtain ⟨f, rfl⟩ := hsurj F
  obtain ⟨h, rfl⟩ := hsurj hb
  have hdiv : Polynomial.C (p : ℤ) ∣ Polynomial.expand ℤ q f - g * h := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_expand,
      hhb, sub_self, Polynomial.coeff_zero]
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨f, h, r, hF.ne_zero, ?_⟩
  rw [nsmul_eq_mul, ← map_natCast (Polynomial.C : ℤ →+* ℤ[X]), ← hr, add_sub_cancel]

end FarTopology.CG

end
