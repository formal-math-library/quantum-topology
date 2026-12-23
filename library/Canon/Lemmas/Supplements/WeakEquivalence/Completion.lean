/-
Weak equivalences of linear Gray categories are the equivalences of the completions.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SumCompletion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Sums

/-!
# Weak equivalences and completions

A linear Gray category is completed under direct sums and condensations: first finite direct sums of
objects and 1-morphisms are added, then summands of 1-morphisms and objects through which separable
monads split.  A strict functor is a weak equivalence exactly when the functor between the
completions is an equivalence in the usual sense, if the 2-categories of morphisms are finite
semisimple up to completion.

## Main definitions

* `Supplements.IsPresemisimple`: linear Gray categories that are finite semisimple up to
  completion.
* `Supplements.karoubi`: the completion of linear Gray categories, as a functor.
* `Supplements.karoubiInclusion`: the inclusion in the completion.

## Main results

* `Supplements.IsPresemisimple.isFiniteSemisimpleTwoCategory_karoubi`: the completion is finite
  semisimple.
* `Supplements.IsPresemisimple.isWeakEquivalence_karoubiInclusion`: the inclusion is a weak
  equivalence.
* `Supplements.isWeakEquivalence_iff_karoubi`: weak equivalences are the equivalences of the
  completions.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory HigherFusion Limits
open FurtherProofs.GrayCategories FurtherProofs.MultifusionClassification
open ShortProofs.WeakEquivalence

namespace Supplements

section

variable {k : Type w} [Field k] {ι : Type}

/-- A linear Gray category is *finite semisimple up to completion* if its categories of 2-morphisms
are finite semisimple, its 1-morphisms have adjoints and finitely many objects generate each
2-category of morphisms. -/
structure IsPresemisimple (D : LinearGrayCat.{w, u} k ι) : Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (i j : ι) (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- Every 1-morphism has adjoints. -/
  hasAdjoints {i j : ι} {x y : D.hom i j} (f : x ⟶ y) : HasAdjoints f
  /-- Finitely many objects generate. -/
  exists_generates (i j : ι) : ∃ (n : ℕ) (a : Fin n → D.hom i j), (D.hom i j).Generates a

/-- The completion of linear Gray categories under direct sums and condensations. -/
def karoubi : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι :=
  sums ⋙ completion

/-- The inclusion of a linear Gray category in its completion. -/
def karoubiInclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ karoubi :=
  sumsInclusion ≫ Functor.whiskerLeft sums completionInclusion

/-- The inclusion in the completion is a weak equivalence. -/
theorem IsPresemisimple.isWeakEquivalence_karoubiInclusion {D : LinearGrayCat.{w, u} k ι}
    (hD : IsPresemisimple D) :
    LinearGrayCat.Functor.IsWeakEquivalence (karoubiInclusion.app D) :=
  (isAdditivelyDense_sumsInclusion D).isWeakEquivalence_comp
    (fun x y => (sumsInclusion_bijective D x y).1) (fun x y => (sumsInclusion_bijective D x y).2)
    (fun x y => (hD.isFiniteSemisimple _ _ x y).1.toHasFiniteBiproducts)
    (fun x y => (hD.isFiniteSemisimple _ _ x y).1.toIsIdempotentComplete)
    (isDenseEmbedding_completionInclusion _)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type}
  {D E : LinearGrayCat.{u, u} k ι}

/-- The target of a weak equivalence is finite semisimple if its source is so up to completion and
it has direct sums of 1-morphisms and of values, and idempotents and the separable monads on sums of
values split. -/
theorem IsPresemisimple.isFiniteSemisimpleTwoCategory (hD : IsPresemisimple D)
    {Φ : LinearGrayCat.Functor D E} (hΦ : Φ.IsWeakEquivalence) (i j : ι)
    (h₁ : ∀ y y' : E.hom i j, HasFiniteBiproducts (y ⟶ y'))
    (h₂ : ∀ y y' : E.hom i j, IsIdempotentComplete (y ⟶ y'))
    (h₃ : ∀ {n : ℕ} (x : Fin n → D.hom i j),
      ∃ S : FamilyDirectSum fun s => (Φ.obj i j (x s) : E.hom i j),
        ∀ (p : S.pt ⟶ S.pt) [MonObj p], IsSeparableMonad p →
          ∃ (b : E.hom i j) (l : S.pt ⟶ b) (r : b ⟶ S.pt) (T : MonadSplitting p l r),
            IsSplitEpi T.adj.counit) : IsFiniteSemisimpleTwoCategory (E.hom i j).Obj k := by
  have : IsLocallyAdditive (E.hom i j).Obj :=
    ⟨h₁, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)⟩
  obtain ⟨n, a, ha⟩ := hD.exists_generates i j
  obtain ⟨S, hS⟩ := h₃ a
  refine isFiniteSemisimpleTwoCategory_of_retracts (B := (E.hom i j).Obj) S.pt
    (isFiniteSemisimple_of_cover_left S.total fun s =>
      isFiniteSemisimple_of_cover_right S.total fun t => ?_)
    (fun f => S.hasAdjoints S f fun s t => ?_) h₂ hS (fun y => ?_)
  · have := hΦ.isEquivalence i j (a s) (a t)
    have := ((Φ.fn i j).linear (a s) (a t)).1
    have := ((Φ.fn i j).linear (a s) (a t)).2
    exact isFiniteSemisimple_of_isEquivalence ((Φ.fn i j).map (a s) (a t))
      (hD.isFiniteSemisimple i j (a s) (a t))
  · have := hΦ.isEquivalence i j (a s) (a t)
    obtain ⟨g, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Φ.fn i j).map (a s) (a t))
      (S.incl s ≫ f ≫ S.π t)
    obtain ⟨⟨g₁, ⟨a₁⟩⟩, g₂, ⟨a₂⟩⟩ := hD.hasAdjoints g
    exact Bicategory.HasAdjoints.of_retract ⟨⟨_, ⟨mapAdjunction (Φ.fn i j) a₁⟩⟩, _,
      ⟨mapAdjunction (Φ.fn i j) a₂⟩⟩ (Retract.ofIso e.symm)
  · obtain ⟨m, b, f, g, s, r, h⟩ := (hΦ.generates i j).trans (fun x => (ha x).map (Φ.fn i j)) y
    exact S.exists_retract_id h

/-- **The completion is finite semisimple.** -/
theorem IsPresemisimple.isFiniteSemisimpleTwoCategory_karoubi (hD : IsPresemisimple D) (i j : ι) :
    IsFiniteSemisimpleTwoCategory ((karoubi.obj D).hom i j).Obj k := by
  refine hD.isFiniteSemisimpleTwoCategory hD.isWeakEquivalence_karoubiInclusion i j (fun y y' => ?_)
    (isIdempotentComplete_completion (sums.obj D)) fun x => ?_
  · have := isIdempotentComplete_completion (sums.obj D) y y'
    exact (isDenseEmbedding_completionInclusion (sums.obj D)).hasFiniteBiproducts
      (hasFiniteBiproducts_sums D) y y'
  · let F := (completionInclusion.app (sums.obj D)).fn i j
    exact ⟨(directSum D x).map (toPseudofunctor F) fun a b => (F.linear a b).1,
      fun p M hp => exists_monadSplitting_completion (sums.obj D) (directSum D x).pt p (M := M) hp⟩

/-- **Weak equivalences are the equivalences of the completions.**  A strict functor is a weak
equivalence exactly when the functor between the completions under direct sums and condensations is
an equivalence on all categories of 1-morphisms and every object of its target is equivalent to a
value. -/
theorem isWeakEquivalence_iff_karoubi (hD : IsPresemisimple D) (hE : IsPresemisimple E)
    (Φ : D ⟶ E) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ ↔
      (∀ (i j : ι) (x y : (karoubi.obj D).hom i j),
        (((karoubi.map Φ).fn i j).map x y).IsEquivalence) ∧
      ∀ (i j : ι) (y : (karoubi.obj E).hom i j), ∃ x,
        Nonempty (Bicategory.Equivalence ((karoubi.map Φ).obj i j x) y) := by
  refine Iff.trans ?_ (isWeakEquivalence_iff_exists_equivalence
    hD.isFiniteSemisimpleTwoCategory_karoubi hE.isFiniteSemisimpleTwoCategory_karoubi
    (karoubi.map Φ))
  have h := karoubiInclusion.naturality Φ
  constructor
  · intro hΦ
    refine isWeakEquivalence_of_comp (fun i j x y => ?_) hD.isWeakEquivalence_karoubiInclusion
      (h ▸ hΦ.comp hE.isWeakEquivalence_karoubiInclusion)
    have h' := (hD.isFiniteSemisimpleTwoCategory_karoubi i j).isFiniteSemisimple x y
    exact ⟨h'.1.toHasFiniteBiproducts, h'.1.toIsIdempotentComplete⟩
  · intro hΦ
    exact isWeakEquivalence_of_comp_right hE.isWeakEquivalence_karoubiInclusion
      (h ▸ hD.isWeakEquivalence_karoubiInclusion.comp hΦ)

end Supplements
