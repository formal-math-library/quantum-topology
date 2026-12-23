import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.SquareBraiding
import Canon.Lemmas.MainEquivalence.LinearFunctions.CoordinateChange
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Data.Multiset.Sum

/-!
# Coordinates of composites

If `x` are coordinates for `F` and `y` for `G`, then the two families together are coordinates for
the composite, as monomials in both are products of monomials in `x` and in `y`.

## Main results

* `MainEquivalence.HasCoordinates.comp`
-/

open CategoryTheory MonoidalCategory Limits SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

universe w v v' v'' u u' u''

/-- Multisets with members of two kinds. -/
def multisetSumEquiv (J J' : Type*) : Multiset (J ⊕ J') ≃ (Σ _ : Multiset J', Multiset J) where
  toFun m := ⟨m.filterMap Sum.getRight?, m.filterMap Sum.getLeft?⟩
  invFun p := p.2.disjSum p.1
  left_inv m := by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m h =>
      cases a <;> simpa [Multiset.disjSum, Multiset.filterMap_cons] using h
  right_inv p := by
    have h₁ (q : Multiset J) : q.filterMap (fun _ => (none : Option J')) = 0 := by
      induction q using Multiset.induction <;> simp_all
    have h₂ (q : Multiset J') : q.filterMap (fun _ => (none : Option J)) = 0 := by
      induction q using Multiset.induction <;> simp_all
    simp [Multiset.disjSum, Multiset.filterMap_map, Function.comp_def, h₁, h₂]

/-- Products of elements of two kinds that commute. -/
theorem prod_map_sumElim {J J' M M' : Type*} [Monoid M] [Monoid M'] (hc : ∀ a b : M', a * b = b * a)
    (f : M →* M') (x : J → M) (y : J' → M') (l : List (J ⊕ J')) :
    (l.map (Sum.elim (fun j => f (x j)) y)).prod = ((l.filterMap Sum.getRight?).map y).prod *
      f ((l.filterMap Sum.getLeft?).map x).prod := by
  induction l with
  | nil => simp
  | cons a l h =>
    cases a with
    | inl j => simp [h, List.filterMap_cons, ← mul_assoc, hc (f (x j))]
    | inr j => simp [h, List.filterMap_cons, mul_assoc]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} [Preadditive D] [F.Monoidal]
  {J : Type w} {x : J → End (𝟙_ D)} {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  [Preadditive E] {G : D ⥤ E} [G.Monoidal] [G.Additive] {J' : Type w} {y : J' → End (𝟙_ E)}

/-- **Coordinates of a composite.** -/
theorem HasCoordinates.comp (hF : HasCoordinates F x) (hG : HasCoordinates G y) {R : D ⥤ C}
    (adj : F ⊣ R) [PreservesColimitsOfShape (Discrete (Multiset J')) R] :
    HasCoordinates (F ⋙ G) (Sum.elim (fun j => mapUnit G (x j)) y) := by
  obtain ⟨b, β, t, hβ, ⟨ht⟩, hl⟩ := hF
  obtain ⟨b', β', t', hβ', ⟨ht'⟩, hl'⟩ := hG
  let i : b ⟶ R.obj (𝟙_ D) := adj.homEquiv _ _ β
  have hi : IsIso i := (isIso_iff_yoneda_map_bijective i).2 fun N => by
    simpa [Function.comp_def, i, adj.homEquiv_naturality_left] using
      (adj.homEquiv N (𝟙_ D)).bijective.comp (hβ N)
  refine ⟨R.obj b', G.map (adj.counit.app b') ≫ β', fun m =>
    (t (m.filterMap Sum.getLeft?) ≫ i) ≫ R.map (t' (m.filterMap Sum.getRight?)), fun N => ?_,
      ⟨Cofan.isColimitEquivOfEquiv (multisetSumEquiv J J') _ (Cofan.isColimitTrans _
        (isColimitCofanMkObjOfIsColimit R _ _ ht') (fun _ m => t m ≫ i) fun _ =>
          IsColimit.ofIsoColimit ht (Cofan.ext (asIso i) fun _ => rfl))⟩, fun l => ?_⟩
  · simpa [Function.comp_def, adj.homEquiv_counit] using
      (hβ' (F.obj N)).comp (adj.homEquiv N b').symm.bijective
  · have h₁ : F.map i ≫ adj.counit.app (𝟙_ D) = β :=
      (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv b _).symm_apply_apply β)
    let p := t (l.filterMap Sum.getLeft?)
    let q := t' (l.filterMap Sum.getRight?)
    have h₂ : ε F ≫ F.map p ≫ β = ((l.filterMap Sum.getLeft?).map x).prod := by simp [p, hl]
    have h₃ : ε G ≫ G.map q ≫ β' = ((l.filterMap Sum.getRight?).map y).prod := by simp [q, hl']
    have h₄ : F.map ((p ≫ i) ≫ R.map q) ≫ adj.counit.app b' = (F.map p ≫ β) ≫ q := by
      simp [← h₁]
    have h₅ := prod_map_sumElim (M' := End (𝟙_ E)) (fun a b => LanglandsSpectral.comp_comm_unit b a)
      (mapUnit G).toMonoidHom x y l
    refine Eq.trans ?_ (congrArg ((Functor.Monoidal.εIso (F ⋙ G)).inv ≫ ·) h₅.symm)
    change G.map (F.map ((p ≫ i) ≫ R.map q)) ≫ G.map (adj.counit.app b') ≫ β' =
      η (F ⋙ G) ≫ mapUnit G _ ≫ _
    rw [← G.map_comp_assoc, h₄, ← h₂, ← h₃, mapUnit_apply]
    simp

end MainEquivalence
