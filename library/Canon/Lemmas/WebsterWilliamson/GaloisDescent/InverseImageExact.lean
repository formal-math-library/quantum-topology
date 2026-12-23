import Canon.Lemmas.WebsterWilliamson.GaloisDescent.InverseImageUnit
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The inverse image is exact

The inverse image of systems of sheaves over a finite field `k` is an exact functor to Weil sheaves.
Locally, a section of the inverse image is the restriction of a section over `k`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_pull_unit_eq`
* `WebsterWilliamson.QuotientStack.preservesFiniteLimits_toWeilSheaf`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale chartImage invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  {K K' : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}

variable (F K) in
/-- The inverse image of a section, a section that the Frobenius automorphism fixes. -/
def unitSection (m : ℕ) (q : LisseEtale S k) :
    (K.obj (op m)).obj.obj (op q) →ₗ[R] invariants ((toWeilSheaf S F R).obj K).obj m q :=
  ((((toWeilSheafAdjunction S F R).unit.app K).app (op m)).hom.app (op q)).hom

theorem bijective_unitSection (m : ℕ) (q : LisseEtale S k) :
    Function.Bijective (unitSection F K m q) := by
  have : IsIso ((((toWeilSheafAdjunction S F R).unit.app K).app (op m)).hom.app (op q)) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).map
      (((toWeilSheafAdjunction S F R).unit.app K).app (op m))))
  exact ConcreteCategory.bijective_of_isIso _

theorem map_unitSection {m n : ℕ} {q r : LisseEtale S k} (e : q ⟶ r) (h : m ≤ n)
    (s : (K.obj (op n)).obj.obj (op r)) :
    invariants.map _ e h (unitSection F K n r s) = unitSection F K m q
      ((K.obj (op m)).obj.map e.op ((K.map (homOfLE h).op).hom.app (op r) s)) := by
  let η := (toWeilSheafAdjunction S F R).unit.app K
  have h₁ : invariants.map _ (𝟙 r) h (unitSection F K n r s) =
      unitSection F K m r ((K.map (homOfLE h).op).hom.app (op r) s) :=
    congr((($(η.naturality (homOfLE h).op)).hom.app (op r)) s).symm
  have h₂ (t : (K.obj (op m)).obj.obj (op r)) :
      invariants.map _ e (le_refl m) (unitSection F K m r t) =
        unitSection F K m q ((K.obj (op m)).obj.map e.op t) :=
    congr($((η.app (op m)).hom.naturality e.op) t).symm
  rw [← h₂, ← h₁, map_map, Category.comp_id]

theorem mapHom_unitSection (φ : K ⟶ K') (m : ℕ) (q : LisseEtale S k)
    (s : (K.obj (op m)).obj.obj (op q)) :
    invariants.mapHom ((toWeilSheaf S F R).map φ).hom m q (unitSection F K m q s) =
      unitSection F K' m q ((φ.app (op m)).hom.app (op q) s) :=
  congr(((($((toWeilSheafAdjunction S F R).unit.naturality φ)).app (op m)).hom.app (op q)) s).symm

/-- Locally, a section of the inverse image is the restriction of a section over the base field. -/
theorem exists_pull_unit_eq {P : Chart S F} (x : ((toWeilSheaf S F R).obj K).obj.obj (op P)) :
    ∃ T ∈ etaleTopology S F P, ∀ (Q : Chart S F) (f : Q ⟶ P), T f → ∃ (M : Q.Model)
      (s : (K.obj (op Q.level)).obj.obj (op M.scheme)),
        pull M.hom le_rfl (unitSection F K _ _ s) = ((toWeilSheaf S F R).obj K).obj.map f.op x := by
  let C := chartImage F (K ⋙ sheafToPresheaf _ _)
  let V : WeilSheaf S F R := (presheafToSheaf (etaleTopology S F) _).obj C
  let η : C ⟶ V.obj := toSheafify (etaleTopology S F) C
  let x : V.obj.obj (op P) := x
  refine ⟨_, Presheaf.imageSieve_mem (etaleTopology S F) η x, fun Q f ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨M, s, rfl⟩ := chartImage.exists_mk_eq (K := K ⋙ sheafToPresheaf _ _) rfl c
  refine ⟨M, s, Eq.trans ?_ hc⟩
  refine Eq.trans ?_ (pull_fix η M.hom le_rfl s)
  exact congr(pull M.hom le_rfl ((($(toWeilSheafAdjunction_unit_app K)).app _).hom.app _ s))

instance : (toWeilSheaf S F R).PreservesMonomorphisms where
  preserves {K K'} φ _ := by
    have hφ (m : ℕ) (q : LisseEtale S k) :
        Function.Injective ((φ.app (op m)).hom.app (op q)) := by
      have : Mono ((φ.app (op m)).hom.app (op q)) := inferInstanceAs
        (Mono (((evaluation _ _).obj (op m) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).map φ))
      exact (ModuleCat.mono_iff_injective _).1 this
    let g := (toWeilSheaf S F R).map φ
    have key (P : (Chart S F)ᵒᵖ) : Mono (g.hom.app P) := by
      refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
      obtain ⟨T, hT, h⟩ := exists_pull_unit_eq x
      refine section_ext _ hT fun Q f hf ↦ ?_
      obtain ⟨M, s, hs⟩ := h Q f hf
      have h₁ : pull M.hom le_rfl (unitSection F K' _ _ ((φ.app _).hom.app _ s)) = 0 := by
        rw [← mapHom_unitSection, pull_mapHom, hs]
        exact (congr($(g.hom.naturality f.op) x)).trans
          ((congrArg (((toWeilSheaf S F R).obj K').obj.map f.op) hx).trans (map_zero _))
      have h₂ := M.ext_of_pull rfl (h₁.trans (map_zero _).symm)
      have h₃ : s = 0 := hφ _ _ ((bijective_unitSection _ _).1 (h₂.trans (map_zero _).symm) |>.trans
        (map_zero _).symm)
      rw [← hs, h₃, map_zero, map_zero, map_zero]
    exact (sheafToPresheaf _ _).mono_of_mono_map (@NatTrans.mono_of_mono_app _ _ _ _ _ _ g.hom key)

instance : (fixedSections S F R).Additive where

instance : (toWeilSheaf S F R).Additive := (toWeilSheafAdjunction S F R).left_adjoint_additive

instance : (toWeilSheaf S F R).PreservesHomology :=
  have := (toWeilSheafAdjunction S F R).leftAdjoint_preservesColimits
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The inverse image is an exact functor. -/
instance preservesFiniteLimits_toWeilSheaf : PreservesFiniteLimits (toWeilSheaf S F R) :=
  (toWeilSheaf S F R).preservesFiniteLimits_of_preservesHomology

end WebsterWilliamson.QuotientStack
