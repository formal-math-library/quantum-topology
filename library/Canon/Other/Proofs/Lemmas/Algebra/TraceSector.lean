import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Compressions of representations with equal traces

Let two finite-dimensional representations of an algebra over a field of characteristic zero have
equal traces, and let `e` act by an idempotent in both. If the compressions `e a e` give every
endomorphism of the range of `e` in the second representation, then the two ranges are isomorphic,
compatibly with all these compressions. No semisimplicity of the first representation is needed.

## Main results

* `Canon.TraceSector.exists_linearEquiv`: the isomorphism of the two ranges.
-/

noncomputable section

open LinearMap

namespace Canon.TraceSector

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

section Compress

variable {M : Type*} [AddCommGroup M] [Module K M] (ρ : A →ₐ[K] Module.End K M) (e : A)

/-- The compression `e a e` as an endomorphism of the range of `e`. -/
def compress : A →ₗ[K] Module.End K (range (ρ e)) where
  toFun a := (ρ e ∘ₗ ρ a ∘ₗ (range (ρ e)).subtype).codRestrict _ fun _ => mem_range_self _ _
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

theorem coe_compress (a : A) (x : range (ρ e)) :
    (compress ρ e a x : M) = ρ e (ρ a x) := rfl

theorem trace_compress [FiniteDimensional K M] (a : A) :
    LinearMap.trace K _ (compress ρ e a) = LinearMap.trace K M (ρ (e * a)) := by
  rw [show compress ρ e a =
      ((ρ e ∘ₗ ρ a).codRestrict (range (ρ e)) fun _ => mem_range_self _ _) ∘ₗ
        (range (ρ e)).subtype from LinearMap.ext fun x => rfl]
  refine (LinearMap.trace_comp_comm' _ _).trans ?_
  rw [map_mul, Module.End.mul_eq_comp]
  rfl

theorem compress_mul (a b : A) :
    compress ρ e (a * e * b) = compress ρ e a * compress ρ e b :=
  LinearMap.ext fun x => Subtype.ext (by
    rw [Module.End.mul_apply, coe_compress, coe_compress, coe_compress, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply])

variable {ρ e} (he : IsIdempotentElem (ρ e))
include he

theorem apply_of_mem (x : range (ρ e)) : ρ e (x : M) = x := by
  obtain ⟨y, hy⟩ := x.2
  rw [← hy, ← Module.End.mul_apply, he.eq]

theorem compress_one : compress ρ e 1 = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_compress, map_one, Module.End.one_apply, apply_of_mem he, Module.End.one_apply]

end Compress

section Simple

variable [CharZero K] {N S : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup S]
  [Module K S] [FiniteDimensional K S]

/-- An endomorphism all of whose powers have trace zero is nilpotent, in characteristic zero. -/
theorem isNilpotent_of_trace_pow_eq_zero (f : Module.End K N)
    (h : ∀ k, 0 < k → LinearMap.trace K N (f ^ k) = 0) : IsNilpotent f := by
  have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly K f) (minpoly.ne_zero hint) 0
  rw [map_zero, sub_zero] at hq hdvd
  generalize (minpoly K f).rootMultiplicity 0 = a at hq
  have hcop : IsCoprime (Polynomial.X ^ (a + 1)) q :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hdvd).pow_left
  obtain ⟨r, s, hrs⟩ := hcop
  set E := Polynomial.aeval f (r * Polynomial.X ^ (a + 1)) with hE
  have h0 : Polynomial.aeval f (Polynomial.X ^ (a + 1) * q) = 0 := by
    rw [pow_succ', mul_assoc, map_mul, ← hq, minpoly.aeval, mul_zero]
  have hidem : IsIdempotentElem E := by
    rw [IsIdempotentElem, hE, ← map_mul]
    have : r * Polynomial.X ^ (a + 1) * (r * Polynomial.X ^ (a + 1)) =
        r * Polynomial.X ^ (a + 1) - r * s * (Polynomial.X ^ (a + 1) * q) := by
      linear_combination (r * Polynomial.X ^ (a + 1)) * hrs
    rw [this, map_sub, map_mul _ (r * s), h0, mul_zero, sub_zero]
  have htrE : LinearMap.trace K N E = 0 := by
    rw [hE, Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [h k hk, smul_zero]
  have hE0 : E = 0 := by
    have hproj := LinearMap.IsIdempotentElem.isProj_range E hidem
    rw [hproj.trace, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at htrE
    exact LinearMap.range_eq_bot.1 htrE
  refine ⟨a + 1, ?_⟩
  have : Polynomial.X ^ (a + 1) = Polynomial.X ^ (a + 1) * (r * Polynomial.X ^ (a + 1)) +
      s * (Polynomial.X ^ (a + 1) * q) := by
    linear_combination -(Polynomial.X ^ (a + 1) : Polynomial K) * hrs
  have := congrArg (Polynomial.aeval f) this
  rw [map_add, map_mul _ _ (r * _), map_mul _ s, h0, ← hE, hE0, mul_zero, mul_zero, add_zero,
    map_pow, Polynomial.aeval_X] at this
  exact this

/-- An algebra of operators with a trace-preserving surjection on a full endomorphism algebra is
conjugate to it. -/
theorem exists_linearEquiv_of_surjective (B : Subalgebra K (Module.End K N))
    (φ : B →ₐ[K] Module.End K S) (hsurj : Function.Surjective φ)
    (htr : ∀ x : B, LinearMap.trace K N (x : Module.End K N) = LinearMap.trace K S (φ x)) :
    ∃ T : S ≃ₗ[K] N, ∀ (x : B) (u : S), (x : Module.End K N) (T u) = T (φ x u) := by
  have hdim : Module.finrank K N = Module.finrank K S := by
    have := htr 1
    simp only [OneMemClass.coe_one, map_one, LinearMap.trace_one] at this
    exact_mod_cast this
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton N := by
      rw [← Module.finrank_zero_iff (R := K), hdim]
      exact Module.finrank_zero_of_subsingleton
    exact ⟨LinearEquiv.ofSubsingleton S N, fun _ _ => Subsingleton.elim _ _⟩
  have hnil : ∀ x : B, φ x = 0 → IsNilpotent (x : Module.End K N) := by
    intro x hx
    refine isNilpotent_of_trace_pow_eq_zero _ fun k hk => ?_
    rw [← SubmonoidClass.coe_pow, htr, map_pow, hx, zero_pow hk.ne', map_zero]
  obtain ⟨n, hn⟩ : ∃ n, ∃ W : Submodule K N, W ≠ ⊥ ∧
      (∀ x : B, ∀ w ∈ W, (x : Module.End K N) w ∈ W) ∧ Module.finrank K W = n := by
    refine ⟨_, ⊤, ?_, fun _ _ _ => Submodule.mem_top, rfl⟩
    intro h
    have : Module.finrank K N = 0 := by
      rw [← finrank_top K N, h, finrank_bot]
    exact Module.finrank_pos.ne' (hdim ▸ this)
  classical
  let P : ℕ → Prop := fun n => ∃ W : Submodule K N, W ≠ ⊥ ∧
      (∀ x : B, ∀ w ∈ W, (x : Module.End K N) w ∈ W) ∧ Module.finrank K W = n
  obtain ⟨W, hW, hstab, hWn⟩ := Nat.find_spec (p := P) ⟨n, hn⟩
  have hmin : ∀ W' : Submodule K N, W' ≤ W → W' ≠ ⊥ →
      (∀ x : B, ∀ w ∈ W', (x : Module.End K N) w ∈ W') → W' = W := fun W' hle hne hst =>
    Submodule.eq_of_le_of_finrank_le hle
      (hWn ▸ Nat.find_min' (p := P) _ ⟨W', hne, hst, rfl⟩)
  have hker : ∀ x : B, φ x = 0 → ∀ w ∈ W, (x : Module.End K N) w = 0 := by
    intro x hx w hw
    by_contra hne
    let W' : Submodule K N := LinearMap.range
      ((LinearMap.applyₗ ((x : Module.End K N) w)) ∘ₗ B.val.toLinearMap)
    have hmem : ∀ y : B, (y : Module.End K N) ((x : Module.End K N) w) ∈ W' := fun y => ⟨y, rfl⟩
    have hW' : W' = W := by
      refine hmin W' ?_ ?_ ?_
      · rintro _ ⟨y, rfl⟩
        exact hstab y _ (hstab x w hw)
      · exact fun h => hne (by simpa [h] using hmem 1)
      · rintro y _ ⟨z, rfl⟩
        exact ⟨y * z, rfl⟩
    obtain ⟨y, hy⟩ : w ∈ W' := hW' ▸ hw
    obtain ⟨m, hm⟩ := hnil (y * x) (by simp [hx])
    have hfix : ∀ j, (((y * x : B) : Module.End K N) ^ j) w = w := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ, Module.End.mul_apply]
        exact (congrArg _ hy).trans ih
    exact hne (by
      have h0 : w = 0 := by rw [← hfix m, hm, LinearMap.zero_apply]
      rw [h0, map_zero])
  have hext : ∀ x y : B, φ x = φ y → ∀ w ∈ W,
      (x : Module.End K N) w = (y : Module.End K N) w := by
    intro x y h w hw
    have := hker (x - y) (by simp [h]) w hw
    simpa [sub_eq_zero] using this
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : S)
  let bS := Module.finBasis K S
  obtain ⟨lift, hlift⟩ : ∃ lift : Module.End K S → B, ∀ g, φ (lift g) = g :=
    ⟨_, Function.surjInv_eq hsurj⟩
  obtain ⟨i, w, hw, hiw⟩ : ∃ i, ∃ w ∈ W,
      (lift ((bS.coord i).smulRight (bS i)) : Module.End K N) w ≠ 0 := by
    by_contra h
    push Not at h
    refine hW ((Submodule.eq_bot_iff W).2 fun w hw => ?_)
    have := hext 1 (∑ i, lift ((bS.coord i).smulRight (bS i))) (by
      simp only [map_one, map_sum, hlift]
      refine LinearMap.ext fun u => ?_
      simp [bS.sum_repr]) w hw
    simpa [h _ w hw] using this
  let T : S →ₗ[K] N :=
    { toFun := fun u => (lift ((bS.coord i).smulRight u) : Module.End K N) w
      map_add' := fun u v => by
        rw [← LinearMap.add_apply, ← Subalgebra.coe_add]
        exact hext _ _ (by simp only [map_add, hlift]; ext; simp) w hw
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← LinearMap.smul_apply, ← Subalgebra.coe_smul]
        exact hext _ _ (by rw [map_smul, hlift, hlift]; ext v; simp [smul_smul, mul_comm]) w hw }
  have hequiv : ∀ (x : B) (u : S), (x : Module.End K N) (T u) = T (φ x u) := fun x u => by
    show (x * lift _ : B).1 w = (lift _ : Module.End K N) w
    exact hext _ _ (by simp only [map_mul, hlift]; ext; simp) w hw
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu => by_contra fun hne => hiw ?_
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual K S, l u = 1 := by
      obtain ⟨l, hl⟩ : ∃ l : Module.Dual K S, l u ≠ 0 := by
        by_contra h
        push Not at h
        exact hne ((Module.forall_dual_apply_eq_zero_iff K u).1 h)
      exact ⟨(l u)⁻¹ • l, by simp [hl]⟩
    have := hequiv (lift (l.smulRight (bS i))) u
    rw [hu, map_zero, hlift] at this
    simpa [T, hl] using this.symm
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq T hinj hdim.symm, hequiv⟩

end Simple

variable [CharZero K] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
  [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
  {ρ₁ : A →ₐ[K] Module.End K M₁} {ρ₂ : A →ₐ[K] Module.End K M₂} {e : A}

/-- If two representations have equal traces and the compressions by an idempotent are all
endomorphisms in the second, the two ranges are isomorphic compatibly with the compressions. -/
theorem exists_linearEquiv
    (htr : ∀ a, LinearMap.trace K M₁ (ρ₁ a) = LinearMap.trace K M₂ (ρ₂ a))
    (he₁ : IsIdempotentElem (ρ₁ e)) (he₂ : IsIdempotentElem (ρ₂ e))
    (hfull : Function.Surjective (compress ρ₂ e)) :
    ∃ T : range (ρ₂ e) ≃ₗ[K] range (ρ₁ e),
      ∀ a u, compress ρ₁ e a (T u) = T (compress ρ₂ e a u) := by
  have hc : ∀ a, LinearMap.trace K _ (compress ρ₁ e a) =
      LinearMap.trace K _ (compress ρ₂ e a) := fun a => by
    rw [trace_compress, trace_compress, htr]
  have hker : LinearMap.ker (compress ρ₁ e) ≤ LinearMap.ker (compress ρ₂ e) := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    refine LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => ?_
    obtain ⟨b, hb⟩ := hfull (l.smulRight x)
    have := hc (a * e * b)
    rw [compress_mul ρ₁ e, compress_mul ρ₂ e, ha, zero_mul, map_zero, hb,
      show compress ρ₂ e a * l.smulRight x = l.smulRight (compress ρ₂ e a x) from
        LinearMap.ext fun y => by simp, LinearMap.trace_smulRight] at this
    exact this.symm
  let B : Subalgebra K (Module.End K (range (ρ₁ e))) :=
    (LinearMap.range (compress ρ₁ e)).toSubalgebra ⟨1, compress_one he₁⟩ (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * e * b, compress_mul ρ₁ e a b⟩)
  obtain ⟨lift, hlift⟩ : ∃ lift : B → A, ∀ x : B, compress ρ₁ e (lift x) = x :=
    ⟨fun x => Classical.choose (LinearMap.mem_range.1 x.2),
      fun x => Classical.choose_spec (LinearMap.mem_range.1 x.2)⟩
  have hφ : ∀ (x : B) (a : A), compress ρ₁ e a = x →
      compress ρ₂ e (lift x) = compress ρ₂ e a := fun x a ha => by
    have := hker (show lift x - a ∈ LinearMap.ker (compress ρ₁ e) by simp [hlift, ha])
    simpa [sub_eq_zero] using this
  let φ : B →ₐ[K] Module.End K (range (ρ₂ e)) :=
    AlgHom.ofLinearMap
      { toFun := fun x => compress ρ₂ e (lift x)
        map_add' := fun x y => by
          rw [hφ (x + y) (lift x + lift y) (by simp [hlift]), map_add]
        map_smul' := fun c x => by
          rw [hφ (c • x) (c • lift x) (by simp [hlift]), map_smul, RingHom.id_apply] }
      ((hφ 1 1 (compress_one he₁)).trans (compress_one he₂))
      fun x y => (hφ (x * y) (lift x * e * lift y)
        (by rw [compress_mul ρ₁ e, hlift, hlift]; rfl)).trans (compress_mul ρ₂ e _ _)
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_surjective B φ
    (fun f => by
      obtain ⟨a, rfl⟩ := hfull f
      exact ⟨⟨compress ρ₁ e a, a, rfl⟩, hφ _ a rfl⟩)
    fun x => by rw [← hlift x]; exact hc _
  refine ⟨T, fun a u => ?_⟩
  have := hT ⟨compress ρ₁ e a, a, rfl⟩ u
  rw [show φ ⟨compress ρ₁ e a, a, rfl⟩ = compress ρ₂ e a from hφ _ a rfl] at this
  exact this

end Canon.TraceSector
