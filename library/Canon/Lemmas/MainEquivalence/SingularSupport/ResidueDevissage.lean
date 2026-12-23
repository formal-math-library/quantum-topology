import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Modules over a noetherian ring and one residue field

A property of finite modules over a noetherian ring that passes to extensions holds for all of them
if it holds for the residue field of a maximal ideal, and if it may be checked modulo the elements
of this ideal.
-/

universe u

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {q : ObjectProperty (ModuleCat.{u} A)}
  [q.IsClosedUnderIsomorphisms] [q.ContainsZero]
  (hq : ∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact → q S.X₁ → q S.X₃ → q S.X₂)
include hq

/-- **Dévissage**: a property that passes to extensions holds for the finite modules that an ideal
kills if it holds for the quotients by the prime ideals that contain it. -/
theorem prop_of_le_annihilator {I : Ideal A}
    (hI : ∀ P : Ideal A, P.IsPrime → I ≤ P → q (.of A (A ⧸ P))) (V : Type u) [AddCommGroup V]
    [Module A V] [hV : Module.Finite A V] (h : I ≤ Module.annihilator A V) : q (.of A V) := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A hV
    (motive := fun N _ _ _ => I ≤ Module.annihilator A N → q (.of A N)) ?_ ?_ ?_ h
  · intro N _ _ _ _ _
    exact q.prop_of_isZero (ModuleCat.isZero_of_subsingleton _)
  · intro N _ _ _ P e h
    rw [e.annihilator_eq, Ideal.annihilator_quotient] at h
    exact q.prop_of_iso e.toModuleIso.symm (hI P.1 P.2 h)
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ h
    let S : ShortComplex (ModuleCat.{u} A) := .mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext hfg.linearMap_comp_eq_zero)
    exact hq S
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hfg
        mono_f := (ModuleCat.mono_iff_injective _).2 hf
        epi_g := (ModuleCat.epi_iff_surjective _).2 hg }
      (h₁ (h.trans (LinearMap.annihilator_le_of_injective f hf)))
      (h₃ (h.trans (LinearMap.annihilator_le_of_surjective g hg)))

/-- **Dévissage to a residue field.** -/
theorem prop_of_finite {p : Ideal A} [hpm : p.IsMaximal]
    (hx : ∀ (V : ModuleCat.{u} A) [Module.Finite A V], ∀ x ∈ p, (∀ v : V, x • v = 0 → v = 0) →
      q (.of A (V ⧸ (Ideal.span {x} • ⊤ : Submodule A V))) → q V)
    (hp : q (.of A (A ⧸ p))) (V : ModuleCat.{u} A) [Module.Finite A V] : q V := by
  refine prop_of_le_annihilator hq (I := ⊥) (fun P hP _ => ?_) V bot_le
  induction P using IsNoetherian.induction with
  | hgt P ih =>
  by_cases hpP : p ≤ P
  · exact hpm.eq_of_le hP.ne_top hpP ▸ hp
  obtain ⟨x, hxp, hxP⟩ := SetLike.not_le_iff_exists.1 hpP
  refine hx (.of A (A ⧸ P)) x hxp (fun v hv => ?_)
    (prop_of_le_annihilator hq (I := P ⊔ Ideal.span {x}) (fun P' hP' h => ih P' ?_ hP' bot_le) _ ?_)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hP.mem_or_mem
      (Ideal.Quotient.eq_zero_iff_mem.1 hv : x * a ∈ P)).resolve_left hxP)
  · exact (le_sup_left.trans h).lt_of_not_ge fun h' =>
      hxP (h' (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))))
  · refine sup_le (Ideal.annihilator_quotient.ge.trans
      (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)))
      ((Ideal.span_singleton_le_iff_mem _).2 (Module.mem_annihilator.2 fun v => ?_))
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)

end SatakeTheory.MainEquivalence
