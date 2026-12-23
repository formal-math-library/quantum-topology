/-
Extensions along two components meeting in a divisor.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extensions along two components meeting in a divisor

Let `I` and `J` be ideals of a commutative ring with `s ∈ J`, `J ≤ I ⊔ (s)` and `s` regular on
modules killed by `I`: two components whose intersection is cut out on the first by `s`.  An
extension of a cyclic module `N` with annihilator `J` by such a module `M` is killed by `I ⊓ J`, and
it is determined by one class in `M / sM`; its morphisms to other extensions are unique, so they
glue.  The union of the components is the extension of class one.  This is the local computation
behind the extensions of `O_V` by `O_Δ` for the crossings of Cautis and Kamnitzer.

## Main results

* `Ideal.UnionExtension.smul_eq_zero`: an extension is killed by what kills both ends.
* `Ideal.UnionExtension.hom_ext`: a morphism of extensions is determined by its value on `M`.
* `Ideal.UnionExtension.exists_hom`: morphisms between extensions with proportional classes.
* `Ideal.UnionExtension.exists_linearEquiv`: extensions of equal class are isomorphic.
* `Ideal.UnionExtension.exists_smul_eq_of_hom`: the factor of proportionality is unique modulo `s`.
* `Ideal.unionMap_injective`, `Ideal.exact_unionMap`: the extension `R ⧸ (I ⊓ J)`.
* `Ideal.mul_mem_inf_iff`: the annihilator of `s` on the union.
-/

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R} {s : R}
  {M N E E' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']

namespace UnionExtension

/-- A linear map from a module killed by `s` to one on which `s` is regular vanishes. -/
theorem hom_eq_zero (hsN : ∀ x : N, s • x = 0) (hs : IsSMulRegular M s) (f : N →ₗ[R] M) :
    f = 0 := by
  ext x
  apply hs
  simp only [LinearMap.zero_apply, smul_zero, ← map_smul, hsN, map_zero]

variable {i : M →ₗ[R] E} {p : E →ₗ[R] N} {i' : M →ₗ[R] E'} {p' : E' →ₗ[R] N}

/-- An extension is killed by every element killing both ends. -/
theorem smul_eq_zero (hip : Function.Exact i p) (hi : Function.Injective i)
    (hsN : ∀ x : N, s • x = 0) (hs : IsSMulRegular M s) {r : R}
    (hrM : ∀ m : M, r • m = 0) (hrN : ∀ x : N, r • x = 0) (x : E) : r • x = 0 := by
  obtain ⟨m, hm⟩ := (hip _).1 (show p (r • x) = 0 by rw [map_smul, hrN])
  obtain ⟨m', hm'⟩ := (hip _).1 (show p (s • x) = 0 by rw [map_smul, hsN])
  have : s • m = r • m' := hi (by rw [map_smul, map_smul, hm, hm', smul_comm])
  have hm0 : m = 0 := hs (show s • m = s • (0 : M) by rw [this, hrM, smul_zero])
  rw [← hm, hm0, map_zero]

/-- Two morphisms of extensions with the same value on the submodule are equal. -/
theorem hom_ext (hip : Function.Exact i p) (hip' : Function.Exact i' p')
    (hi' : Function.Injective i')
    (hsN : ∀ x : N, s • x = 0) (hs : IsSMulRegular M s) {h h' : E →ₗ[R] E'}
    (e₁ : h ∘ₗ i = h' ∘ₗ i) (e₂ : p' ∘ₗ h = p' ∘ₗ h') : h = h' := by
  have hk : ∀ x, p' ((h - h') x) = 0 := fun x => by
    rw [LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply, e₂, LinearMap.comp_apply, sub_self]
  have hker : ∀ x, p x = 0 → (h - h') x = 0 := by
    intro x hx
    obtain ⟨m, rfl⟩ := (hip x).1 hx
    rw [LinearMap.sub_apply, ← LinearMap.comp_apply, e₁, LinearMap.comp_apply, sub_self]
  refine sub_eq_zero.1 (LinearMap.ext fun x => ?_)
  obtain ⟨m, hm⟩ := (hip' _).1 (hk x)
  have h0 : s • (h - h') x = 0 := by
    rw [← map_smul]
    exact hker _ (by rw [map_smul, hsN])
  have hm0 : m = 0 := hs (hi' (show i' (s • m) = i' (s • (0 : M)) by
    rw [map_smul, hm, h0, smul_zero, map_zero]))
  rw [← hm, hm0, map_zero, LinearMap.zero_apply]

/-- **Morphisms between extensions with proportional classes.**  If `e`, `e'` lift the generator
`n` of `N`, `i c = s • e`, `i' c' = s • e'` and `c' = d • c + s • a`, some morphism of extensions
is multiplication by `d` on `M` and the identity on `N`. -/
theorem exists_hom (hip : Function.Exact i p) (hi : Function.Injective i)
    (hip' : Function.Exact i' p') (hi' : Function.Injective i')
    (hJ : J ≤ I ⊔ Ideal.span {s}) (hsJ : s ∈ J) (hs : IsSMulRegular M s)
    (hIM : ∀ r ∈ I, ∀ m : M, r • m = 0) {n : N} (hn : ∀ x : N, ∃ r : R, r • n = x)
    (hann : ∀ r : R, r • n = 0 ↔ r ∈ J)
    {e : E} (he : p e = n) {e' : E'} (he' : p' e' = n)
    {c c' : M} (hc : i c = s • e) (hc' : i' c' = s • e') (d : R) {a : M}
    (hd : c' = d • c + s • a) :
    ∃ h : E →ₗ[R] E', h ∘ₗ i = i' ∘ₗ (d • LinearMap.id) ∧ p' ∘ₗ h = p := by
  have hJN : ∀ r ∈ J, ∀ x : N, r • x = 0 := fun r hr x => by
    obtain ⟨q, rfl⟩ := hn x
    rw [smul_comm, (hann r).2 hr, smul_zero]
  let e'' : E' := e' - i' a
  have he'' : p' e'' = n := by
    simp only [e'', map_sub, he', hip'.apply_apply_eq_zero, sub_zero]
  have hc'' : i' (d • c) = s • e'' := by
    simp [e'', smul_sub, ← hc', hd]
  let Φ : M × R →ₗ[R] E := i.coprod (LinearMap.toSpanSingleton R E e)
  let Ψ : M × R →ₗ[R] E' := (i' ∘ₗ (d • LinearMap.id)).coprod (LinearMap.toSpanSingleton R E' e'')
  have hΦ : Function.Surjective Φ := by
    intro x
    obtain ⟨r, hr⟩ := hn (p x)
    obtain ⟨m, hm⟩ := (hip _).1 (show p (x - r • e) = 0 by rw [map_sub, map_smul, he, hr, sub_self])
    exact ⟨(m, r), by simp [Φ, hm]⟩
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    rintro ⟨m, r⟩ hx
    simp only [LinearMap.mem_ker, Φ, LinearMap.coprod_apply,
      LinearMap.toSpanSingleton_apply] at hx
    simp only [LinearMap.mem_ker, Ψ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hrJ : r ∈ J := (hann r).1 (by
      simpa [he, hip.apply_apply_eq_zero] using congrArg p hx)
    obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.1 (hJ hrJ)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    have hx₀J : x₀ ∈ J := by simpa using sub_mem hrJ (J.mul_mem_left q hsJ)
    have hx₀E : ∀ x : E, x₀ • x = 0 :=
      smul_eq_zero hip hi (hJN s hsJ) hs (hIM x₀ hx₀) (hJN x₀ hx₀J)
    have hx₀E' : ∀ x : E', x₀ • x = 0 :=
      smul_eq_zero hip' hi' (hJN s hsJ) hs (hIM x₀ hx₀) (hJN x₀ hx₀J)
    rw [add_smul, hx₀E, zero_add, mul_smul, ← hc, ← map_smul, ← map_add] at hx
    have hm : m + q • c = 0 := hi (by rw [hx, map_zero])
    rw [add_smul, hx₀E', zero_add, mul_smul, ← hc'', ← map_smul, ← map_add, smul_comm q d c,
      ← smul_add, hm, smul_zero, map_zero]
  let h : E →ₗ[R] E' :=
    (LinearMap.ker Φ).liftQ Ψ hker ∘ₗ (Φ.quotKerEquivOfSurjective hΦ).symm.toLinearMap
  have hh : ∀ x, h (Φ x) = Ψ x := by
    intro x
    simp only [h, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show Φ x = Φ.quotKerEquivOfSurjective hΦ (Submodule.Quotient.mk x) from rfl,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨h, LinearMap.ext fun m => ?_, LinearMap.ext fun x => ?_⟩
  · simpa [Φ, Ψ] using hh (m, 0)
  · obtain ⟨⟨m, r⟩, rfl⟩ := hΦ x
    rw [LinearMap.comp_apply, hh]
    simp [Φ, Ψ, hip.apply_apply_eq_zero, hip'.apply_apply_eq_zero, he, he'']

/-- **Extensions of equal class are isomorphic.** -/
theorem exists_linearEquiv (hip : Function.Exact i p) (hi : Function.Injective i)
    (hip' : Function.Exact i' p') (hi' : Function.Injective i')
    (hJ : J ≤ I ⊔ Ideal.span {s}) (hsJ : s ∈ J)
    (hs : IsSMulRegular M s) (hIM : ∀ r ∈ I, ∀ m : M, r • m = 0) {n : N}
    (hn : ∀ x : N, ∃ r : R, r • n = x) (hann : ∀ r : R, r • n = 0 ↔ r ∈ J)
    {e : E} (he : p e = n) {e' : E'} (he' : p' e' = n)
    {c c' : M} (hc : i c = s • e) (hc' : i' c' = s • e') {a : M} (hd : c' = c + s • a) :
    ∃ h : E ≃ₗ[R] E', h.toLinearMap ∘ₗ i = i' ∧ p' ∘ₗ h.toLinearMap = p := by
  have hsN : ∀ x : N, s • x = 0 := fun x => by
    obtain ⟨q, rfl⟩ := hn x
    rw [smul_comm, (hann s).2 hsJ, smul_zero]
  obtain ⟨h, h₁, h₂⟩ := exists_hom hip hi hip' hi' hJ hsJ hs hIM hn hann he he' hc hc' 1
    (a := a) (by rwa [one_smul])
  obtain ⟨g, g₁, g₂⟩ := exists_hom hip' hi' hip hi hJ hsJ hs hIM hn hann he' he hc' hc 1
    (a := -a) (by rw [one_smul, hd, smul_neg, add_neg_cancel_right])
  simp only [one_smul, LinearMap.comp_id] at h₁ g₁
  refine ⟨LinearEquiv.ofLinearMap h g
    (hom_ext hip' hip' hi' hsN hs ?_ ?_) (hom_ext hip hip hi hsN hs ?_ ?_), h₁, h₂⟩
  · rw [LinearMap.comp_assoc, g₁, h₁, LinearMap.id_comp]
  · rw [← LinearMap.comp_assoc, h₂, g₂, LinearMap.comp_id]
  · rw [LinearMap.comp_assoc, h₁, g₁, LinearMap.id_comp]
  · rw [← LinearMap.comp_assoc, g₂, h₂, LinearMap.comp_id]

/-- **The factor of proportionality is unique modulo `s`.** -/
theorem exists_smul_eq_of_hom (hip' : Function.Exact i' p') (hi' : Function.Injective i')
    {e : E} {c : M} (hc : i c = s • e) {d d' : R} {h h' : E →ₗ[R] E'}
    (h₁ : h ∘ₗ i = i' ∘ₗ (d • LinearMap.id)) (h₂ : p' ∘ₗ h = p)
    (h₁' : h' ∘ₗ i = i' ∘ₗ (d' • LinearMap.id)) (h₂' : p' ∘ₗ h' = p) :
    ∃ a : M, (d - d') • c = s • a := by
  obtain ⟨a, ha⟩ := (hip' _).1 (show p' (h e - h' e) = 0 by
    rw [map_sub, ← LinearMap.comp_apply p' h, ← LinearMap.comp_apply p' h', h₂, h₂', sub_self])
  refine ⟨a, hi' ?_⟩
  have e₁ : h (i c) = i' (d • c) := by simpa using LinearMap.congr_fun h₁ c
  have e₂ : h' (i c) = i' (d' • c) := by simpa using LinearMap.congr_fun h₁' c
  rw [sub_smul, map_sub, ← e₁, ← e₂, hc, map_smul, map_smul, map_smul, ha, smul_sub]

end UnionExtension

/-- Multiplication by `s ∈ J` from the first component to the union of two components. -/
def unionMap (I : Ideal R) (hsJ : s ∈ J) : R ⧸ I →ₗ[R] R ⧸ (I ⊓ J) :=
  Submodule.mapQ I (I ⊓ J) (LinearMap.mulLeft R s) fun _ hx =>
    ⟨I.mul_mem_left s hx, J.mul_mem_right _ hsJ⟩

@[simp]
theorem unionMap_mk (hsJ : s ∈ J) (x : R) :
    unionMap I hsJ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (I ⊓ J) (s * x) :=
  rfl

/-- On the union, `s` annihilates exactly the part vanishing on the first component. -/
theorem mul_mem_inf_iff (hsJ : s ∈ J) (hs : IsSMulRegular (R ⧸ I) s) {x : R} :
    s * x ∈ I ⊓ J ↔ x ∈ I := by
  refine ⟨fun h => ?_, fun h => ⟨I.mul_mem_left s h, J.mul_mem_right _ hsJ⟩⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hs ?_
  change s • Submodule.Quotient.mk x = s • (0 : R ⧸ I)
  rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact h.1

/-- The first component, twisted by `s`, embeds in the union. -/
theorem unionMap_injective (hsJ : s ∈ J) (hs : IsSMulRegular (R ⧸ I) s) :
    Function.Injective (unionMap I hsJ) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, unionMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact (Submodule.mem_bot R).2 (Ideal.Quotient.eq_zero_iff_mem.2 ((mul_mem_inf_iff hsJ hs).1 hx))

/-- The union of two components meeting in the divisor of `s` is an extension of the second
component by the first twisted by `s`. -/
theorem exact_unionMap (hsJ : s ∈ J) (hJ : J ≤ I ⊔ Ideal.span {s}) :
    Function.Exact (unionMap I hsJ) (Submodule.factor (inf_le_right : I ⊓ J ≤ J)) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  constructor
  · intro hy
    have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hy
    obtain ⟨x₀, hx₀, z, hz, rfl⟩ := Submodule.mem_sup.1 (hJ hyJ)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    refine ⟨Ideal.Quotient.mk I q, ?_⟩
    rw [unionMap_mk, Ideal.Quotient.eq]
    have h1 : x₀ ∈ J := by simpa using sub_mem hyJ (J.mul_mem_left q hsJ)
    rw [show s * q - (x₀ + q * s) = -x₀ by ring]
    exact neg_mem ⟨hx₀, h1⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hx, unionMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right _ hsJ)

end Ideal
