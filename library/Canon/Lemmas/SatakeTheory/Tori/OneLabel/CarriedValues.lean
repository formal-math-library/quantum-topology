import Canon.Lemmas.LanglandsTheory.Family.NegationHomotopy
import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap
import Canon.Lemmas.SatakeTheory.GivenTransport.TupleObjects
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# The arrow between objects that are carried to each other

In a family on correspondences objects that are carried to each other along an operator are the ends
of a coCartesian arrow over it.  Its values at the inputs are those of its start and its values at
the outputs are those of its end.

## Main results

* `SatakeTheory.Tori.toPoints_inputPart`, `SatakeTheory.Tori.toPoints_endPart`: the values.
* `SatakeTheory.Tori.exists_edge_of_carries`: the arrow.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (toParts)

noncomputable section

namespace SatakeTheory.Tori

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The values at a vertex of an object over a chain that is a tuple of sections there. -/
theorem toPoints_restrict_heq {n : ℕ} {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) (τ : Fin 1 →o Fin (n + 1)) {σ₀ : ComposableArrows O 0}
    (hσ : σ₀ = σ.whiskerLeft τ.monotone.functor) {v : (vertexSections ω β p σ₀) _⦋0⦌}
    (h : (toFamily ω β p σ₀).app _ v = ⟨_, _, hs.restrict ω β p τ⟩)
    {r₀ : Fin (π.obj (σ₀.obj 0)).card}
    {r : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj 0)).card} (hr : r₀ ≍ r) :
    toPoints ω σ ((SubOperation.restrict σ τ).obj (tuplePart r)) ≫ s ≍
      toParts ω σ₀ r₀ ≫ sectionValue v := by
  subst hσ
  obtain rfl := eq_of_heq hr
  obtain ⟨s₀, hs₀, h', hv⟩ := exists_toFamily_app_eq v
  have e := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (h'.symm.trans h)).2)
  change s₀ = _ at e
  refine heq_of_eq (Eq.trans ?_ (hv r₀))
  rw [e, ← Category.assoc, toPoints_restrict]
  rfl

variable {Y Z : O} {f : Y ⟶ Z}

section Ends

variable {s : partPoints ω (ComposableArrows.mk₁ f) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (ComposableArrows.mk₁ f) s)

/-- **The values at the inputs** are those of the start. -/
theorem toPoints_inputPart {v : (vertexSections ω β p (ComposableArrows.mk₀ Y)) _⦋0⦌}
    (h : (toFamily ω β p _).app _ v =
      (correspondenceFamily ω β p).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩)
    (r : Fin (π.obj Y).card) :
    toPoints ω (ComposableArrows.mk₁ f) (inputPart r) ≫ s =
      toParts ω (ComposableArrows.mk₀ Y) r ≫ sectionValue v :=
  eq_of_heq (toPoints_restrict_heq hs (SimplexCategory.δ (1 : Fin 2)).toOrderHom
    (ComposableArrows.ext₀ rfl) h (r₀ := r) (r := r) HEq.rfl)

/-- **The values at the outputs** are those of the end. -/
theorem toPoints_endPart {v : (vertexSections ω β p (ComposableArrows.mk₀ Z)) _⦋0⦌}
    (h : (toFamily ω β p _).app _ v =
      (correspondenceFamily ω β p).δ 0 ⟨ComposableArrows.mk₁ f, s, hs⟩)
    (r : Fin (π.obj Z).card) :
    toPoints ω (ComposableArrows.mk₁ f) (endPart r) ≫ s =
      toParts ω (ComposableArrows.mk₀ Z) r ≫ sectionValue v :=
  eq_of_heq (toPoints_restrict_heq hs (SimplexCategory.δ (0 : Fin 2)).toOrderHom
    (ComposableArrows.ext₀ rfl) h (r₀ := r) (r := r) HEq.rfl)

end Ends

variable {A : (correspondenceFamily ω β p).Subcomplex}
  {a : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β p) (nerveEquiv.symm Y) : SSet.{w})}
  {b : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β p) (nerveEquiv.symm Z) : SSet.{w})}

/-- **Objects carried to each other are the ends of a coCartesian arrow** with their values. -/
theorem exists_edge_of_carries (h : Carries (A.ι ≫ correspondenceFamily.proj ω β p) f a b)
    {a' : K ⟶ (vertexSections ω β p (ComposableArrows.mk₀ Y) : SSet.{w})}
    (ha : a ≫ (fibre _ _).ι ≫ A.ι = a' ≫ toFamily _ _ _ _)
    {b' : K ⟶ (vertexSections ω β p (ComposableArrows.mk₀ Z) : SSet.{w})}
    (hb : b ≫ (fibre _ _).ι ≫ A.ι = b' ≫ toFamily _ _ _ _) (l : K _⦋0⦌) :
    ∃ (s : partPoints ω (ComposableArrows.mk₁ f) ⟶ E)
      (hs : IsCorrespondenceSection ω β p (ComposableArrows.mk₁ f) s)
      (hA : (⟨_, s, hs⟩ : (correspondenceFamily ω β p) _⦋1⦌) ∈ A.obj (op ⦋1⦌)),
      IsCoCartesianEdge (A.ι ≫ correspondenceFamily.proj ω β p) ⟨_, hA⟩ ∧
        (∀ r, toPoints ω (ComposableArrows.mk₁ f) (inputPart r) ≫ s =
          toParts ω (ComposableArrows.mk₀ Y) r ≫ sectionValue (a'.app _ l)) ∧
        ∀ r, toPoints ω (ComposableArrows.mk₁ f) (endPart r) ≫ s =
          toParts ω (ComposableArrows.mk₀ Z) r ≫ sectionValue (b'.app _ l) := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := h
  have key : ∀ e : (A : SSet.{w}) _⦋1⦌, e.1.1 = ComposableArrows.mk₁ f →
      IsCoCartesianEdge (A.ι ≫ correspondenceFamily.proj ω β p) e → ∃ s hs hA,
        e = (⟨⟨ComposableArrows.mk₁ f, s, hs⟩, hA⟩ : (A : SSet.{w}) _⦋1⦌) := by
    rintro ⟨⟨_, s, hs⟩, hA⟩ rfl h
    exact ⟨s, hs, hA, rfl⟩
  have hl : lift (SSet.const l) (𝟙 Δ[1]) ≫ h ≫ A.ι ≫ correspondenceFamily.proj ω β p =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) :=
    (_ ≫= hp).trans ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
  obtain ⟨s, hs, hA, he⟩ := key _ ((SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans hl)).trans
      (Equiv.apply_symm_apply _ _))) (hc l)
  refine ⟨s, hs, hA, he ▸ hc l, toPoints_inputPart hs ?_, toPoints_endPart hs ?_⟩
  · have h := InfinityCat.δ_one_component h l
    rw [h₀, he] at h
    have h' : (a.app _ l).1.1 =
        (correspondenceFamily ω β p).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩ :=
      congrArg Subtype.val h.symm
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) l
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
    exact e.symm.trans h'
  · have h := InfinityCat.δ_zero_component h l
    rw [h₁, he] at h
    have h' : (b.app _ l).1.1 =
        (correspondenceFamily ω β p).δ 0 ⟨ComposableArrows.mk₁ f, s, hs⟩ :=
      congrArg Subtype.val h.symm
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌)) l
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
    exact e.symm.trans h'

end SatakeTheory.Tori

end
