/-
Algebras presented on elements that are multiplied by stacking.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Algebras of stacks

A skein algebra is the module spanned by certain elements, links or webs, modulo an equivalence and
some linear relations, and its product is stacking.  It may also be presented as an algebra on these
elements, with stacking among the relations.  The two are the same as soon as stacking is well
defined and associative up to the equivalence and respects the linear relations.

## Main definitions

* `Skein.IsStackProduct`: stacking is a product on the elements.

## Main results

* `Skein.IsStackProduct.exists_linearEquiv`: the module and the algebra are the same.
-/

open Set

noncomputable section

namespace Skein

variable {R P : Type*} [CommRing R]

/-- Any two elements of `P` have a stack `st`, unique up to the equivalence `E`, with the unit `e`,
and stacking an element above or below the combinations `C` gives such combinations. -/
structure IsStackProduct (E : P → P → Prop) (C : Set (P →₀ R)) (e : P) (st : P → P → P → Prop) :
    Prop where
  equivalence : Equivalence E
  exists_stack : ∀ U V, ∃ W, st U V W
  congr : ∀ {U V W U' V' W'}, E U U' → E V V' → st U V W → st U' V' W' → E W W'
  assoc : ∀ {U V W UV VW X Y}, st U V UV → st V W VW → st UV W X → st U VW Y → E X Y
  one_stack : ∀ {V W}, st e V W → E W V
  stack_one : ∀ {V W}, st V e W → E W V
  exists_above : ∀ c ∈ C, ∀ V, ∃ Φ : P → P, (∀ W, st W V (Φ W)) ∧ c.mapDomain Φ ∈ C
  exists_below : ∀ c ∈ C, ∀ V, ∃ Φ : P → P, (∀ W, st V W (Φ W)) ∧ c.mapDomain Φ ∈ C

variable {E : P → P → Prop} {C : Set (P →₀ R)} {e : P} {st : P → P → P → Prop}

/-- **An algebra presented on the elements of `P`, with stacking among its relations**, is as a
module spanned by these elements modulo the equivalence `E` and the relations `C`. -/
theorem IsStackProduct.exists_linearEquiv (h : IsStackProduct E C e st)
    {rel : FreeAlgebra R P → FreeAlgebra R P → Prop}
    (hrel : ∀ x y, rel x y ↔ (∃ W W', E W W' ∧ x = FreeAlgebra.ι R W ∧ y = FreeAlgebra.ι R W') ∨
      (∃ c ∈ C, x = Finsupp.linearCombination R (FreeAlgebra.ι R) c ∧ y = 0) ∨
      (x = FreeAlgebra.ι R e ∧ y = 1) ∨
      ∃ W₁ W₂ W, st W₁ W₂ W ∧ x = FreeAlgebra.ι R W₁ * FreeAlgebra.ι R W₂ ∧
        y = FreeAlgebra.ι R W) :
    ∃ Θ : ((P →₀ R) ⧸ Submodule.span R
        ({x | ∃ W W', E W W' ∧ x = Finsupp.single W 1 - Finsupp.single W' 1} ∪ C)) ≃ₗ[R]
          RingQuot rel,
      ∀ W, Θ (Submodule.Quotient.mk (Finsupp.single W 1)) =
        RingQuot.mkAlgHom R rel (FreeAlgebra.ι R W) := by
  choose s hs using h.exists_stack
  set N : Submodule R (P →₀ R) := Submodule.span R
    ({x | ∃ W W', E W W' ∧ x = Finsupp.single W 1 - Finsupp.single W' 1} ∪ C)
  let cls : P → (P →₀ R) ⧸ N := fun W => N.mkQ (Finsupp.single W 1)
  have hcls {W W'} (h : E W W') : cls W = cls W' :=
    (Submodule.Quotient.eq N).2 (Submodule.subset_span (.inl ⟨W, W', h, rfl⟩))
  have hmk : Finsupp.linearCombination R cls = N.mkQ := Finsupp.lhom_ext fun W r => by
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hst {U V W} (hW : st U V W) : cls (s U V) = cls W :=
    hcls (h.congr (h.equivalence.refl U) (h.equivalence.refl V) (hs U V) hW)
  -- a relation stacked with an element vanishes
  have hpush {c} (Φ : P → P) (hc : c.mapDomain Φ ∈ C) :
      Finsupp.linearCombination R (fun W => cls (Φ W)) c = 0 := by
    rw [← Function.comp_def cls Φ, ← Finsupp.linearCombination_mapDomain, hmk]
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span (.inr hc))
  -- an element acts by stacking above
  have hact (U : P) : N ≤ (Finsupp.linearCombination R fun V => cls (s U V)).ker := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨W, W', hW, rfl⟩ | hx)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        one_smul]
      exact sub_eq_zero.2 (hcls (h.congr (h.equivalence.refl U) hW (hs U W) (hs U W')))
    · obtain ⟨Φ, hΦ, hC⟩ := h.exists_below x hx U
      rw [SetLike.mem_coe, LinearMap.mem_ker, funext fun V => hst (hΦ V)]
      exact hpush Φ hC
  let L : P → Module.End R ((P →₀ R) ⧸ N) := fun U => N.liftQ _ (hact U)
  have hL (U V : P) : L U (cls V) = cls (s U V) :=
    (N.liftQ_apply _ _).trans (by rw [Finsupp.linearCombination_single, one_smul])
  have hext {M : Type _} [AddCommGroup M] [Module R M] {F G : (P →₀ R) ⧸ N →ₗ[R] M}
      (h : ∀ V, F (cls V) = G (cls V)) : F = G :=
    Submodule.linearMap_qext _ (Finsupp.lhom_ext fun V r => by
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
      exact congrArg (r • ·) (h V))
  let θ₀ := FreeAlgebra.lift R L
  have hθ₀ : ∀ U, θ₀ (FreeAlgebra.ι R U) = L U := FreeAlgebra.lift_ι_apply L
  have hθ₀' : ∀ ⦃x y⦄, rel x y → θ₀ x = θ₀ y := by
    intro x y hxy
    obtain ⟨W, W', hW, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨W₁, W₂, W, hW, rfl, rfl⟩ :=
      (hrel x y).1 hxy
    · rw [hθ₀, hθ₀]
      exact hext fun V => by
        rw [hL, hL, hcls (h.congr hW (h.equivalence.refl V) (hs W V) (hs W' V))]
    · rw [map_zero]
      refine hext fun V => ?_
      obtain ⟨Φ, hΦ, hC⟩ := h.exists_above c hc V
      rw [LinearMap.zero_apply, ← AlgHom.toLinearMap_apply,
        Finsupp.apply_linearCombination, ← LinearMap.applyₗ_apply_apply (R := R) (cls V),
        Finsupp.apply_linearCombination]
      simp only [Function.comp_def, AlgHom.toLinearMap_apply, hθ₀,
        LinearMap.applyₗ_apply_apply, hL, hst (hΦ _)]
      exact hpush Φ hC
    · rw [hθ₀, map_one]
      exact hext fun V => by rw [hL, hcls (h.one_stack (hs e V)), Module.End.one_apply]
    · rw [map_mul, hθ₀, hθ₀, hθ₀]
      exact hext fun V => by
        rw [Module.End.mul_apply, hL, hL, hL,
          hcls (h.assoc hW (hs W₂ V) (hs W V) (hs W₁ (s W₂ V)))]
  let θ : RingQuot rel →ₐ[R] Module.End R ((P →₀ R) ⧸ N) := RingQuot.liftAlgHom R ⟨θ₀, hθ₀'⟩
  let m : P → RingQuot rel := fun W => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R W)
  have hθ (U : P) : θ (m U) = L U := (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (hθ₀ U)
  have hm {x y} (h : rel x y) : RingQuot.mkAlgHom R rel x = RingQuot.mkAlgHom R rel y :=
    RingQuot.mkAlgHom_rel R h
  -- the classes of the elements respect the relations
  have hN : N ≤ (Finsupp.linearCombination R m).ker := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨W, W', hW, rfl⟩ | hx)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        one_smul]
      exact sub_eq_zero.2 (hm ((hrel _ _).2 (.inl ⟨W, W', hW, rfl, rfl⟩)))
    · have h0 := hm ((hrel _ _).2 (.inr (.inl ⟨x, hx, rfl, rfl⟩)))
      rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination] at h0
      exact h0
  let Θ : (P →₀ R) ⧸ N →ₗ[R] RingQuot rel := N.liftQ _ hN
  have hΘ (W : P) : Θ (cls W) = m W :=
    (N.liftQ_apply _ _).trans (by rw [Finsupp.linearCombination_single, one_smul])
  -- the action is left multiplication
  have hmul (a : RingQuot rel) : Θ ∘ₗ θ a = LinearMap.mulLeft R a ∘ₗ Θ := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R rel a
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      refine hext fun V => ?_
      simp [Algebra.algebraMap_eq_smul_one]
    | grade1 U =>
      refine hext fun V => ?_
      have h0 := hm ((hrel _ _).2 (.inr (.inr (.inr ⟨U, V, s U V, hs U V, rfl, rfl⟩))))
      rw [LinearMap.comp_apply, hθ, hL, hΘ, LinearMap.comp_apply, hΘ, LinearMap.mulLeft_apply]
      exact h0.symm.trans (map_mul _ _ _)
    | mul a b ha hb =>
      rw [map_mul, map_mul, LinearMap.mulLeft_mul, LinearMap.comp_assoc, ← hb,
        ← LinearMap.comp_assoc, ← ha]
      rfl
    | add a b ha hb =>
      refine LinearMap.ext fun v => ?_
      have h1 := LinearMap.congr_fun ha v
      have h2 := LinearMap.congr_fun hb v
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h1 h2 ⊢
      rw [map_add, map_add, LinearMap.add_apply, map_add, h1, h2, add_mul]
  have he : m e = 1 := (hm ((hrel _ _).2 (.inr (.inr (.inl ⟨rfl, rfl⟩))))).trans (map_one _)
  refine ⟨LinearEquiv.ofLinearMap Θ (LinearMap.applyₗ (cls e) ∘ₗ θ.toLinearMap) ?_ ?_, hΘ⟩
  · refine LinearMap.ext fun a => (LinearMap.congr_fun (hmul a) (cls e)).trans ?_
    rw [LinearMap.comp_apply, hΘ, he, LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply]
  · refine hext fun V => ?_
    rw [LinearMap.comp_apply, hΘ]
    exact (LinearMap.congr_fun (hθ V) (cls e)).trans ((hL V e).trans (hcls (h.stack_one (hs V e))))

end Skein

end
