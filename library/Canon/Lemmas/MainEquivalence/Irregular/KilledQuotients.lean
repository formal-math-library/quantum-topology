/-
Modules that an exact functor kills, and elements of the ring that are not injective.
-/
import Canon.Lemmas.MainEquivalence.Irregular.KilledModules
import Canon.Lemmas.MainEquivalence.Irregular.NilpotentPart

/-!
# Killed modules and elements that are not injective

Let an exact functor between derived categories of modules kill all modules on which one of some
given elements of the ring is locally nilpotent. Then it kills the modules that have no quotient,
apart from zero, on which all these elements are injective.

## Main results

* `DerivedCategory.isZero_obj_of_forall_injective`
-/

universe u

open CategoryTheory Limits

namespace DerivedCategory

variable {D E : Type u} [Ring D] [Ring E] [HasDerivedCategory.{u} (ModuleCat.{u} D)]
  [HasDerivedCategory.{u} (ModuleCat.{u} E)]
  (F : DerivedCategory (ModuleCat.{u} D) ⥤ DerivedCategory (ModuleCat.{u} E)) [F.CommShift ℤ]
  [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]

/-- **Modules with elements that are not injective.** Let an exact functor kill the modules on which
one of the elements `d i` of the ring is locally nilpotent. It kills a module if on each of its
quotients that is not zero some `d i` is not injective. It is enough to consider the quotients on
which given endomorphisms act. -/
theorem isZero_obj_of_forall_injective {N : ℤ}
    (hN : ∀ (P : ModuleCat.{u} D) (n : ℤ), N < n →
      IsZero ((homologyFunctor _ n).obj (F.obj ((singleFunctor _ 0).obj P))))
    {I : Type*} {d : I → D} (hd : ∀ i P, ∃ p, (fun P => d i * P - P * d i)^[p] P = 0)
    (hF : ∀ i (L : ModuleCat.{u} D), (∀ x : L, ∃ n : ℕ, d i ^ n • x = 0) →
      IsZero (F.obj ((singleFunctor _ 0).obj L)))
    {Q : ModuleCat.{u} D} {S : Set (End Q)}
    (h : ∀ (L : ModuleCat.{u} D) (f : Q ⟶ L), Function.Surjective f →
      (∀ s ∈ S, ∃ t : End L, s ≫ f = f ≫ t) → (∀ i, ∀ x : L, d i • x = 0 → x = 0) →
      Subsingleton L) :
    IsZero (F.obj ((singleFunctor _ 0).obj Q)) := by
  refine isZero_obj_of_forall_quotient F hN
    (C := {U : Submodule D Q | ∀ s ∈ S, U ≤ U.comap s.hom})
    (fun c hc _ s hs => sSup_le fun U hU =>
      (hc hU s hs).trans (Submodule.comap_mono (le_sSup hU))) fun U hU hU' => ?_
  let f : Q ⟶ ModuleCat.of D (Q ⧸ U) := ModuleCat.ofHom U.mkQ
  have h2 : ∃ i, ∃ x : Q ⧸ U, d i • x = 0 ∧ x ≠ 0 := by
    by_contra! h0
    have := h _ f U.mkQ_surjective
      (fun s hs => ⟨ModuleCat.ofHom (U.mapQ U s.hom (hU s hs)), rfl⟩) h0
    exact hU' (Submodule.Quotient.subsingleton_iff.1 this)
  obtain ⟨i, x, hx, hx'⟩ := h2
  refine ⟨Submodule.nilpotentPart (hd i) _, fun hb => hx' ?_, fun s hs y hy => ?_,
    hF i _ fun x => ?_⟩
  · exact (Submodule.mem_bot D).1
      (hb ▸ (Submodule.mem_nilpotentPart (hd i)).2 ⟨1, by rwa [pow_one]⟩)
  · obtain ⟨m, hm⟩ := (Submodule.mem_nilpotentPart (hd i)).1 hy
    refine (Submodule.mem_nilpotentPart (hd i)).2 ⟨m, ?_⟩
    exact (map_smul (U.mapQ U s.hom (hU s hs)) _ _).symm.trans ((congrArg _ hm).trans (map_zero _))
  · obtain ⟨m, hm⟩ := (Submodule.mem_nilpotentPart (hd i)).1 x.2
    exact ⟨m, Subtype.ext hm⟩

end DerivedCategory
