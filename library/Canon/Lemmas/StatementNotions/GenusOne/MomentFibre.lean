/-
The fibre of the quotient of a locally split algebra by a left ideal.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LocalTorsion
import Canon.Lemmas.StatementNotions.GenusOne.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The fibre of the quotient by a left ideal

Let an algebra `A` over `R` become over `S` the endomorphism algebra of a free module `P`, whose
dual an algebra `F` of endomorphisms generates from one functional `p`.  If the functionals of a
left ideal `I` of `A` contain those of the twisted commutators of `F`, then the fibre of `A / I` at
a point of `S` is a quotient of copies of the twisted cocentre of the fibre of `F`.

* `StatementNotions.GenusOne.finrank_fibre_quotient_le`: the bound for the dimension of the fibre.
-/

open Module

namespace StatementNotions.GenusOne

variable {k R S A P F F₀ : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [AddCommGroup P] [Module S P] [Module.Free S P] [Module.Finite S P] [Module R P]
  [IsScalarTower R S P] [Ring F] [Algebra S F] [Ring F₀] [Algebra k F₀]

/-- **The fibre of the quotient by a left ideal** of an algebra that becomes split over `S`: if the
functionals of the ideal are the twisted commutators of `F`, its dimension is that of the twisted
cocentre of the fibre of `F`, up to the rank. -/
theorem finrank_fibre_quotient_le {e : A →ₐ[R] Module.End S P} (he : IsBaseChange S e.toLinearMap)
    (I : Ideal A) {p : Dual S P} {l : F →ₐ[S] Module.End S P}
    (hp : Function.Surjective fun f : F => p ∘ₗ l f) {θ : F →+* F}
    (hθ : ∀ f ∈ twistedCommutators S θ, p ∘ₗ l f ∈ dualSpan e I) (χ : S →ₐ[k] k) {π : F →+* F₀}
    (hπ : Function.Surjective π) (hπS : ∀ s, π (algebraMap S F s) = algebraMap k F₀ (χ s))
    (hπ₀ : ∀ f, π f = 0 → f ∈ RingHom.ker χ • (⊤ : Submodule S F)) [Module.Finite k F₀]
    {θ₀ : F₀ →ₐ[k] F₀} (hθ₀ : ∀ f, θ₀ (π f) = π (θ f)) :
    finrank k ((A ⧸ I) ⧸ ((RingHom.ker χ).comap (algebraMap R S) • ⊤ : Submodule R (A ⧸ I))) ≤
      finrank S P * finrank k (F₀ ⧸ twistedCommutators k (θ₀ : F₀ →+* F₀)) := by
  set M := (A ⧸ I) ⧸ ((RingHom.ker χ).comap (algebraMap R S) • ⊤ : Submodule R (A ⧸ I))
  let : Module S M := Module.compHom M (χ : S →+* k)
  have hS (s : S) (m : M) : s • m = χ s • m := rfl
  have hR (r : R) (m : M) : r • m = χ (algebraMap R S r) • m := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← algebraMap_smul R (χ _), ← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    refine Submodule.smul_mem_smul ?_ trivial
    rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub, ← IsScalarTower.algebraMap_apply,
      χ.commutes]
    exact sub_self _
  have : IsScalarTower R S M := ⟨fun r s m => by
    rw [hR, hS, hS, ← mul_smul, ← map_mul, Algebra.smul_def]⟩
  let mk : A →ₗ[R] M := Submodule.mkQ _ ∘ₗ I.mkQ.restrictScalars R
  let L : Module.End S P →ₗ[S] M := he.lift mk
  have hL (a : A) : L (e a) = mk a := he.lift_eq _ a
  -- the map vanishes on the functionals of the ideal
  have h1 (U : Module.End S P) (i) (hi : i ∈ I) : L (U * e i) = 0 := by
    induction U using he.inductionOn with
    | zero => rw [zero_mul, map_zero]
    | tmul a =>
      refine (congrArg L (map_mul e a i).symm).trans ((hL _).trans ?_)
      have h : I.mkQ (a * i) = 0 := (Submodule.Quotient.mk_eq_zero I).2 (I.mul_mem_left a hi)
      exact (congrArg (Submodule.mkQ _) h).trans (map_zero _)
    | smul s U hU => rw [smul_mul_assoc, map_smul, hU, smul_zero]
    | add U V hU hV => rw [add_mul, map_add, hU, hV, add_zero]
  have h2 (x : P) (ψ : Dual S P) (hψ : ψ ∈ dualSpan e I) :
      L (LinearMap.toSpanSingleton S P x ∘ₗ ψ) = 0 := by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨i, hi, φ, rfl⟩ := hψ
      exact h1 (LinearMap.toSpanSingleton S P x ∘ₗ φ) i hi
    | zero => rw [LinearMap.comp_zero, map_zero]
    | add ψ ψ' _ _ h h' => rw [LinearMap.comp_add, map_add, h, h', add_zero]
    | smul s ψ _ h => rw [LinearMap.comp_smul, map_smul, h, smul_zero]
  -- the maps from `F`
  let g (x : P) : F →ₗ[S] M :=
    { toFun f := L (LinearMap.toSpanSingleton S P x ∘ₗ p ∘ₗ l f)
      map_add' f f' := by simp only [map_add, LinearMap.comp_add]
      map_smul' s f := by simp only [map_smul, LinearMap.comp_smul, RingHom.id_apply] }
  have hker (m : M) {s} (hs : s ∈ RingHom.ker χ) : s • m = 0 := by
    rw [hS, RingHom.mem_ker.1 hs, zero_smul]
  have hg (x : P) {f f' : F} (h : π f = π f') : g x f = g x f' := by
    rw [← sub_eq_zero, ← map_sub]
    have h3 := hπ₀ (f - f') (by rw [map_sub, h, sub_self])
    refine Submodule.smul_induction_on (p := fun f => g x f = 0) h3 (fun s hs f _ => ?_)
      fun f f' h h' => by rw [map_add, h, h', add_zero]
    rw [map_smul, hker _ hs]
  let σ := Function.surjInv hπ
  have hσ (f) : π (σ f) = f := Function.surjInv_eq hπ f
  let g' (x : P) : F₀ →ₗ[k] M :=
    { toFun f := g x (σ f)
      map_add' f f' := by
        rw [← map_add]
        exact hg x (by simp only [map_add, hσ])
      map_smul' c f := by
        have h3 : c • g x (σ f) = g x (algebraMap k S c • σ f) := by
          rw [map_smul, hS, χ.commutes]
          rfl
        rw [RingHom.id_apply, h3]
        refine hg x ?_
        rw [hσ, Algebra.smul_def (algebraMap k S c), map_mul, hπS, χ.commutes, hσ, Algebra.smul_def]
        rfl }
  have hg' (x : P) (f : F) : g' x (π f) = g x f := hg x (hσ _)
  have htw (x : P) : twistedCommutators k (θ₀ : F₀ →+* F₀) ≤ LinearMap.ker (g' x) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    have h3 : θ₀ (π a) * π b - π b * π a = π (θ a * b - b * a) := by
      rw [hθ₀, map_sub, map_mul, map_mul]
    change g' x (θ₀ (π a) * π b - π b * π a) = 0
    rw [h3, hg']
    exact h2 x _ (hθ _ (Submodule.subset_span ⟨(a, b), rfl⟩))
  let b := Module.Free.chooseBasis S P
  let G : (Module.Free.ChooseBasisIndex S P → F₀ ⧸ twistedCommutators k (θ₀ : F₀ →+* F₀)) →ₗ[k] M :=
    LinearMap.lsum k _ k fun i => (twistedCommutators k (θ₀ : F₀ →+* F₀)).liftQ (g' (b i)) (htw _)
  have hG : Function.Surjective G := fun m => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    choose f hf using fun i => hp (b.coord i ∘ₗ e a)
    refine ⟨fun i => Submodule.Quotient.mk (π (f i)), ?_⟩
    have h3 : e a = ∑ i, LinearMap.toSpanSingleton S P (b i) ∘ₗ p ∘ₗ l (f i) :=
      LinearMap.ext fun x => by simp [hf, b.sum_repr]
    refine Eq.trans ?_ ((congrArg L h3).symm.trans (hL a))
    rw [map_sum]
    exact (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => hg' (b i) (f i))
  have : Nontrivial S := (χ : S →+* k).domain_nontrivial
  refine (LinearMap.finrank_le_finrank_of_surjective hG).trans ?_
  rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul, finrank_eq_card_chooseBasisIndex S P]
  rfl

end StatementNotions.GenusOne
