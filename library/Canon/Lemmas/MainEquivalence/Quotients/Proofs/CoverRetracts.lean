import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteCovers

/-!
# Invariants over families of points with one stabiliser

A finite group acts on a finite cover of an affine scheme. On a family of pairs of a point of the
cover and a point of a prestack over the scheme, all with the same stabiliser, the invariants of a
sheaf with an action are a retract of the sheaf.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_retract_of_stabiliser`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd)

namespace SatakeTheory.MainEquivalence

/-- The target of an arrow with a section is a retract. -/
theorem nonempty_retract_of_eq {C : Type*} [Category* C] {a b c : C} (e : a = c) {s : a ⟶ b}
    {r : b ⟶ a} (h : s ≫ r = 𝟙 a) : Nonempty (Retract c b) := by
  subst e
  exact ⟨⟨s, r, h⟩⟩

variable {k : Type u} [Field k] [CharZero k] {S R : CommAlgCat.{u} k} {U V : ClassicalPrestack k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {H : Type*} [Group H] {a : H → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)} {haφ : ∀ σ, (a σ).comp φ = φ}
  (M : ActedSheaf (deRhamMap_moveFirst_comp ha haφ π)) {M' : sheafColours V.deRham}
  {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ π))).obj M'}

/-- **Invariants are a retract** over families of points with one stabiliser. -/
theorem nonempty_retract_of_stabiliser [Finite H] (hφ : (affineMap φ).hom.toRingHom.Finite)
    (ha₁ : a 1 = BasedFunctor.id _) (hS : Algebra.FiniteType k S) (hS' : IsReduced S)
    (ht : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (x x' : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (a σ) = x')
    (hκ : IsUniversalInvariant
      (fun _ : Unit => M.toBase fun σ => deRhamMap_moveFirst_snd π (haφ σ)) fun _ => κ)
    (hU : ∀ u : U.obj, IsReduced (U.p.obj u) →
      ∃ z : U.obj, Algebra.FiniteType k (U.p.obj z) ∧ Nonempty (z ⟶ u))
    {g : U.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    {y : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : g.comp φ = y.comp π) (N : Subgroup H)
    (hN : ∀ σ ∈ N, g.comp (a σ) = g)
    (hN' : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (affineBase (.of k K)).toBasedCategory ⥤ᵇ U.toBasedCategory) (σ : H),
        (z.comp g).comp (a σ) = z.comp g → σ ∈ N) :
    Nonempty (Retract ((colourPullback (deRhamMap y)).obj M')
      ((colourPullback (deRhamMap (pairOfEq h))).obj M.obj)) := by
  obtain ⟨s, hs⟩ := exists_section_map_of_stabiliser (ha := ha) hφ ha₁ hS hS' ht M hκ hU
    (pairOfEq h) N (fun σ hσ => fiberProduct_ext (hN σ hσ) rfl)
    fun z σ h' => hN' z σ (congrArg (fun w => w.comp (fiberProductFst φ π)) h')
  exact nonempty_retract_of_eq (Functor.congr_obj (colourPullback_of_comp
    (LanglandsTheory.deRhamMap_comp_eq (pairOfEq h) (fiberProductSnd φ π))) M') hs

end SatakeTheory.MainEquivalence

end
