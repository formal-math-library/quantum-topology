/-
Left ideals of an algebra that becomes the endomorphism algebra of a free module.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Left ideals of locally split algebras

Let `S` be a flat algebra over `R`, and let the `R`-algebra `A` become over `S` the algebra of the
endomorphisms of a free module `P`.  A left ideal `I` of `A` becomes over `S` the space of the maps
that a submodule of the dual of `P` describes, so zero divisors on `A / I` are seen on the quotient
of the dual by it.

## Main definitions

* `StatementNotions.GenusOne.dualSpan`: the submodule of the dual.

## Main results

* `StatementNotions.GenusOne.comp_mem_dualSpan_iff`: the submodule for a generator of the dual.
* `StatementNotions.GenusOne.exists_notMem_smul_mem`: no torsion modulo a left ideal near a prime.
-/

open Module TensorProduct

namespace StatementNotions.GenusOne

variable {R S A P : Type*} [CommRing R] [CommRing S] [Algebra R S] {𝔭 : Ideal R}

/-- An element of a module that vanishes over a flat algebra vanishes near the primes that do not
become everything there. -/
theorem exists_notMem_smul_eq_zero [Module.Flat R S] (h𝔭 : 𝔭.map (algebraMap R S) ≠ ⊤) {N : Type*}
    [AddCommGroup N] [Module R N] {n : N} (hn : (1 : S) ⊗ₜ[R] n = 0) : ∃ g ∉ 𝔭, g • n = 0 := by
  by_contra! h
  let K : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R N n)
  have h1 : K ≤ 𝔭 := fun g hg => by_contra fun hg' => h g hg' hg
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (K.liftQ (LinearMap.toSpanSingleton R N n) le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl))
  have h3 : (1 : S) ⊗ₜ[R] (Ideal.Quotient.mk K 1) = 0 := by
    refine h2 (Eq.trans ?_ (hn.trans (map_zero _).symm))
    exact congrArg ((1 : S) ⊗ₜ[R] ·) (one_smul R n)
  refine h𝔭 (top_le_iff.1 ((Ideal.map_mono h1).trans' (top_le_iff.2 ?_)))
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S K
  have : Subsingleton (S ⧸ K.map (algebraMap R S)) :=
    subsingleton_of_zero_eq_one (e.injective ((map_zero e).trans (h3.symm.trans (map_one e).symm)))
  exact Ideal.Quotient.subsingleton_iff.1 this

variable [Ring A] [Algebra R A] [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]

/-- The functionals that the values of a left ideal span. -/
def dualSpan (e : A →ₐ[R] Module.End S P) (I : Ideal A) : Submodule S (Dual S P) :=
  Submodule.span S {ψ | ∃ i ∈ I, ∃ φ : Dual S P, φ ∘ₗ e i = ψ}

/-- **Left ideals of a split algebra** are described by functionals. -/
theorem mem_span_of_forall_mem_dualSpan [Module.Free S P] [Module.Finite S P]
    {e : A →ₐ[R] Module.End S P} (he : IsBaseChange S e.toLinearMap) {I : Ideal A}
    {T : Module.End S P} (hT : ∀ φ : Dual S P, φ ∘ₗ T ∈ dualSpan e I) :
    T ∈ Submodule.span S (e '' I) := by
  let N := Submodule.span S (e '' I)
  have hN (U : Module.End S P) (i) (hi : i ∈ I) : U * e i ∈ N := by
    induction U using he.inductionOn with
    | zero => rw [zero_mul]; exact zero_mem _
    | tmul a => exact Submodule.subset_span ⟨a * i, I.mul_mem_left a hi, map_mul e a i⟩
    | smul s U hU => rw [smul_mul_assoc]; exact N.smul_mem s hU
    | add U V hU hV => rw [add_mul]; exact add_mem hU hV
  let b := Module.Free.chooseBasis S P
  have hb (p : P) (ψ : Dual S P) (hψ : ψ ∈ dualSpan e I) :
      LinearMap.toSpanSingleton S P p ∘ₗ ψ ∈ N := by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨i, hi, φ, rfl⟩ := hψ
      exact hN (LinearMap.toSpanSingleton S P p ∘ₗ φ) i hi
    | zero => rw [LinearMap.comp_zero]; exact zero_mem _
    | add ψ ψ' _ _ h h' => rw [LinearMap.comp_add]; exact add_mem h h'
    | smul s ψ _ h => rw [LinearMap.comp_smul]; exact N.smul_mem s h
  have h1 : T = ∑ i, LinearMap.toSpanSingleton S P (b i) ∘ₗ b.coord i ∘ₗ T :=
    LinearMap.ext fun p => by simp [b.sum_repr]
  rw [h1]
  exact sum_mem fun i _ => hb _ _ (hT _)

/-- **The dual in coordinates**: if `p₀` generates the dual freely over an algebra `F` of
endomorphisms, then the submodule of a left ideal is the image of the ideal in `F`. -/
theorem comp_mem_dualSpan_iff {e : A →ₐ[R] Module.End S P} {I : Ideal A} {F : Type*}
    {l : F → Module.End S P} {p₀ : Dual S P} (hp : Function.Bijective fun f => p₀ ∘ₗ l f)
    {π : Module.End S P → F} (hπ : ∀ b, p₀ ∘ₗ l (π b) = p₀ ∘ₗ b) {f : F} :
    p₀ ∘ₗ l f ∈ dualSpan e I ↔ f ∈ π '' (Ideal.span (e '' I) : Ideal (Module.End S P)) := by
  have h1 {ψ} (hψ : ψ ∈ dualSpan e I) : ∃ b ∈ Ideal.span (e '' I), p₀ ∘ₗ b = ψ := by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨i, hi, φ, rfl⟩ := hψ
      obtain ⟨f, rfl⟩ := hp.2 φ
      exact ⟨l f * e i, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩), rfl⟩
    | zero => exact ⟨0, zero_mem _, LinearMap.comp_zero _⟩
    | add ψ ψ' _ _ h h' =>
      obtain ⟨b, hb, rfl⟩ := h
      obtain ⟨b', hb', rfl⟩ := h'
      exact ⟨b + b', add_mem hb hb', LinearMap.comp_add ..⟩
    | smul s ψ _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      exact ⟨algebraMap S _ s * b, Ideal.mul_mem_left _ _ hb, by
        rw [← Algebra.smul_def, LinearMap.comp_smul]⟩
  have h2 {b} (hb : b ∈ Ideal.span (e '' I)) (φ : Dual S P) : φ ∘ₗ b ∈ dualSpan e I := by
    induction hb using Submodule.span_induction generalizing φ with
    | mem b hb =>
      obtain ⟨i, hi, rfl⟩ := hb
      exact Submodule.subset_span ⟨i, hi, φ, rfl⟩
    | zero => rw [LinearMap.comp_zero]; exact zero_mem _
    | add b b' _ _ h h' => rw [LinearMap.comp_add]; exact add_mem (h φ) (h' φ)
    | smul c b _ h => exact h (φ ∘ₗ c)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, hb, h⟩ := h1 h
    exact ⟨b, hb, hp.1 ((hπ b).trans h)⟩
  · rintro ⟨b, hb, rfl⟩
    exact hπ b ▸ h2 hb p₀

/-- **No torsion modulo a left ideal near a prime**: an algebra that becomes split over a flat
algebra has none if the quotient of the dual has none. -/
theorem exists_notMem_smul_mem [Module.Flat R S] [Module.Free S P] [Module.Finite S P]
    (h𝔭 : 𝔭.map (algebraMap R S) ≠ ⊤) {e : A →ₐ[R] Module.End S P}
    (he : IsBaseChange S e.toLinearMap) {I : Ideal A} {f : R}
    (hf : ∀ φ : Dual S P, algebraMap R S f • φ ∈ dualSpan e I → φ ∈ dualSpan e I) {x : A}
    (hx : f • x ∈ I) : ∃ g ∉ 𝔭, g • x ∈ I := by
  have h1 : e x ∈ Submodule.span S (e '' I) := by
    refine mem_span_of_forall_mem_dualSpan he fun φ => hf _ (Submodule.subset_span ⟨_, hx, φ, ?_⟩)
    rw [map_smul, algebraMap_smul, LinearMap.comp_smul]
  let π : Module.End S P →ₗ[S] S ⊗[R] (A ⧸ I) :=
    he.lift (TensorProduct.mk R S (A ⧸ I) 1 ∘ₗ I.mkQ.restrictScalars R)
  have hπ (a : A) : π (e a) = 1 ⊗ₜ I.mkQ a := he.lift_eq _ a
  have h2 : π (e x) = 0 := by
    have h : Submodule.span S (e '' I) ≤ LinearMap.ker π := Submodule.span_le.2 <| by
      rintro _ ⟨i, hi, rfl⟩
      exact (hπ i).trans (by rw [(I.mkQ_apply i).trans ((Submodule.Quotient.mk_eq_zero I).2 hi),
        tmul_zero])
    exact h h1
  obtain ⟨g, hg, h⟩ := exists_notMem_smul_eq_zero h𝔭 ((hπ x).symm.trans h2)
  exact ⟨g, hg, (Submodule.Quotient.mk_eq_zero I).1 h⟩

end StatementNotions.GenusOne
