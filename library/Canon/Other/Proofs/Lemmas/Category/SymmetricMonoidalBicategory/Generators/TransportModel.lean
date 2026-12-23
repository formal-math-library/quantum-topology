import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Inclusion
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Transformation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationInverse

/-!
# Transport of the values at generating 2-morphisms along squares

Let `H` be a homomorphism out of `P.Free`, and give values at the generating objects and
1-morphisms of `P`, components at all words with weak inverses, and invertible squares at the
generating 1-morphisms. Then the values extend uniquely to the generating 2-morphisms so that the
squares commute with them; this is a model of `P`, and `H` is equivalent to evaluation in it.

## Main results

* `SymmetricMonoidalPresentation.Free.transportModel`: the transported model.
* `SymmetricMonoidalPresentation.Free.areEquivalentObjects_transportModel`: the homomorphism is
  equivalent to evaluation in it.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalHomomorphism
  SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H : SymmetricMonoidalHomomorphism P.Free C}
  {base : (coherencePresentation P).Model C}
  (D : Components (includeHomomorphism H).toSymmetricMonoidalHomomorphismData
    (evalHomomorphism base).toSymmetricMonoidalHomomorphismData)
  (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y),
    D.SquareAt (ofHom (P := coherencePresentation P) f))
  (winv : ∀ w : Word P.Obj,
    Σ g : w.eval base.obj ⟶ H.obj (Free.mk w), WeakInverse (D.app (Free.mk w)) g)

/-- The square of the components at a sentence. -/
abbrev transportSquare {x y : Word P.Obj} (g : Sentence P.Hom x y) :
    D.SquareAt
      (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from g) :=
  D.sentenceSquare σ g

include winv in
/-- The image of a generating 2-morphism is the whiskering of a unique 2-cell between the values
of its source and target. -/
theorem exists_transportHom₂ {x y : Word P.Obj} {f g : Sentence P.Hom x y} (η : P.Hom₂ f g) :
    ∃ k : f.eval (base.obj) (base.hom) ⟶ g.eval (base.obj) (base.hom),
      D.app (Free.mk x) ◁ k ≫ (transportSquare D σ g).hom = (transportSquare D σ f).hom ≫
        H.map₂ (ofHom₂ (a := Free.mk x) (b := Free.mk y) η) ▷ D.app (Free.mk y) := by
  obtain ⟨k, hk⟩ := (winv x).2.exists_whiskerLeft_eq
    ((transportSquare D σ f).hom ≫
    H.map₂ (ofHom₂ (a := Free.mk x) (b := Free.mk y) η) ▷ D.app (Free.mk y) ≫
      (transportSquare D σ g).inv)
  exact ⟨k, by rw [hk]; simp⟩

/-- The values of the transported model at all generators. -/
noncomputable abbrev transportInterpretation : P.toSymmetricMonoidalComputad.Interpretation C where
  obj := base.obj
  hom := base.hom
  hom₂ η := (exists_transportHom₂ D σ winv η).choose

/-- The homomorphism and evaluation, as one homomorphism into pairs. -/
noncomputable abbrev transportPair :
    SymmetricMonoidalHomomorphismData (coherencePresentation P).Free (ArrowPair C) :=
  D.pairData σ

/-- The image of a paragraph with its value in the transported interpretation. -/
noncomputable abbrev transportCell {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (θ : P.toSymmetricMonoidalComputad.Paragraph f g) :
    (transportPair D σ).map
        (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from f)
      ⟶ (transportPair D σ).map
        (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from g) :=
  ArrowPair.Hom₂.mk (H.map₂ (cellMk (a := Free.mk x) (b := Free.mk y) θ))
    ((transportInterpretation D σ winv).eval₂ θ)

/-- Every coherence cell is read from one of the coherence presentation. -/
theorem exists_includeCoherence {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    ∃ c₀ : (coherencePresentation P).toSymmetricMonoidalComputad.Coherence f g,
      includeCoherence c₀ = c := by
  cases c <;> exact ⟨by constructor, rfl⟩

/-- The transported interpretation gives a coherence cell its value without the 2-morphisms. -/
theorem evalCoherence_includeCoherence {x y : Word (coherencePresentation P).Obj}
    {f g : Sentence (coherencePresentation P).Hom x y}
    (c₀ : (coherencePresentation P).toSymmetricMonoidalComputad.Coherence f g) :
    (transportInterpretation D σ winv).evalCoherence (includeCoherence c₀) =
      base.toInterpretation.evalCoherence c₀ := by
  cases c₀ <;> rfl

/-- A coherence cell gives a compatible pair with its value. -/
theorem transportCell_coh {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    ArrowPair.IsCompatiblePair (transportCell D σ winv (.coh c)) ∧
      ArrowPair.IsCompatiblePair (transportCell D σ winv (.cohInv c)) := by
  obtain ⟨c₀, rfl⟩ := exists_includeCoherence c
  have hc := evalCoherence_includeCoherence D σ winv c₀
  have h := Components.IsSquareCompatible.coherence (D := D)
    (σ := σ) c₀
  have h' := Components.IsSquareCompatible.inv
    (cohIso (P := coherencePresentation P) (a := ⟨x⟩) (b := ⟨y⟩) c₀)
    (he := h)
  constructor
  · refine (congrArg ArrowPair.IsCompatiblePair ?_).mp h.isCompatiblePair
    exact ArrowPair.Hom₂.ext rfl (congrArg Iso.hom hc).symm
  · refine (congrArg ArrowPair.IsCompatiblePair ?_).mp h'.isCompatiblePair
    exact ArrowPair.Hom₂.ext rfl (congrArg Iso.inv hc).symm

/-- Every paragraph gives a compatible pair with its value. -/
theorem isCompatiblePair_transportCell {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (θ : P.toSymmetricMonoidalComputad.Paragraph f g) :
    ArrowPair.IsCompatiblePair (transportCell D σ winv θ) := by
  induction θ with
  | @of a b f g η => exact ⟨(exists_transportHom₂ D σ winv η).choose_spec⟩
  | @id a b f =>
    rw [show transportCell D σ winv (Paragraph.id f) = 𝟙 _ from
      ArrowPair.Hom₂.ext (H.map₂_id _) rfl]
    infer_instance
  | coh c => exact (transportCell_coh D σ winv c).1
  | cohInv c => exact (transportCell_coh D σ winv c).2
  | @comp a b f g h η θ ihη ihθ =>
    rw [show transportCell D σ winv (η.comp θ) =
        transportCell D σ winv η ≫ transportCell D σ winv θ from
      ArrowPair.Hom₂.ext (H.map₂_comp (cellMk η) (cellMk θ)) rfl]
    infer_instance
  | @whiskerLeft a b c k g h η ih =>
    let k' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := k
    let g' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := g
    let h' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := h
    have e : transportCell D σ winv (Paragraph.whiskerLeft k η) =
        ((transportPair D σ).mapComp k' g').hom ≫ (transportPair D σ).map k' ◁
          transportCell D σ winv η ≫ ((transportPair D σ).mapComp k' h').inv :=
      ArrowPair.Hom₂.ext (H.map₂_whisker_left _ (cellMk η))
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [e]
    infer_instance
  | @whiskerRight a b c f g η k ih =>
    let f' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := f
    let g' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := g
    let k' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := k
    have e : transportCell D σ winv (Paragraph.whiskerRight η k) =
        ((transportPair D σ).mapComp f' k').hom ≫ transportCell D σ winv η ▷
          (transportPair D σ).map k' ≫ ((transportPair D σ).mapComp g' k').inv :=
      ArrowPair.Hom₂.ext (H.map₂_whisker_right (cellMk η) _)
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [e]
    infer_instance
  | @tensor a a' b b' f f₁ g g₁ η θ ihη ihθ =>
    let F := transportPair D σ
    let a₀ : (coherencePresentation P).Free := Free.mk a
    let b₀ : (coherencePresentation P).Free := Free.mk b
    let f' : a₀ ⟶ Free.mk a' := f
    let f₁' : a₀ ⟶ Free.mk a' := f₁
    let g' : b₀ ⟶ Free.mk b' := g
    let g₁' : b₀ ⟶ Free.mk b' := g₁
    have e : tensorHom₂ (transportCell D σ winv η) (transportCell D σ winv θ) ▷
          (F.tensorComparison (Free.mk a') (Free.mk b')).hom ≫
          (F.tensorComparisonNat f₁' g₁').hom =
        (F.tensorComparisonNat f' g').hom ≫
          (F.tensorComparison a₀ b₀).hom ◁ transportCell D σ winv (Paragraph.tensor η θ) :=
      ArrowPair.Hom₂.ext (H.tensorComparisonNat_natural (cellMk η) (cellMk θ))
        ((idData C).tensorComparisonNat_natural ((transportInterpretation D σ winv).eval₂ η)
          ((transportInterpretation D σ winv).eval₂ θ))
    have h := (congrArg ArrowPair.IsCompatiblePair e).mp inferInstance
    replace h := (ArrowPair.IsCompatiblePair.comp_left_iff _ _).1 h
    exact h.of_whiskerLeft (F.tensorComparison a₀ b₀).counit

/-- The transported interpretation satisfies the relations. -/
theorem transportInterpretation_rel {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g} (h : P.Rel η θ) :
    (transportInterpretation D σ winv).eval₂ η =
      (transportInterpretation D σ winv).eval₂ θ := by
  have hη := (isCompatiblePair_transportCell D σ winv η).commutes
  have hθ := (isCompatiblePair_transportCell D σ winv θ).commutes
  have e : cellMk (P := P) (a := Free.mk x) (b := Free.mk y) η = cellMk θ :=
    cellMk_eq_of_rel (a := Free.mk x) (b := Free.mk y) h
  dsimp only [transportCell] at hη hθ
  rw [e] at hη
  exact whiskerLeft_injective_of_iso (winv x).2.counit
    ((cancel_mono (transportSquare D σ g).hom).1 (hη.trans hθ.symm))

/-- The model of `P` with the given values at objects and 1-morphisms, transported from `H`. -/
noncomputable def transportModel : P.Model C where
  toInterpretation := transportInterpretation D σ winv
  rel h := transportInterpretation_rel D σ winv h

set_option maxHeartbeats 1000000 in
-- The transformation on the coherence cells is read at every 1-morphism and object.
/-- The components form a transformation from `H` to evaluation in the transported model. -/
noncomputable def transportTransformation :
    SymmetricMonoidalTransformation H (evalHomomorphism (transportModel D σ winv)) :=
  let θ := D.transformation σ (fun η ↦ η.2.elim)
  { app := fun a ↦ D.app (Free.mk a.word)
    naturality := fun f ↦ (transportSquare D σ f).symm
    naturality_naturality := fun {a b f g} η ↦ by
      induction η using Quotient.inductionOn with | _ η => ?_
      have e : D.app (Free.mk a.word) ◁ (transportInterpretation D σ winv).eval₂ η ≫
          (transportSquare D σ g).hom =
          (transportSquare D σ f).hom ≫ H.map₂ (cellMk η) ▷ D.app (Free.mk b.word) :=
        (isCompatiblePair_transportCell D σ winv η).commutes
      change H.map₂ (cellMk η) ▷ D.app (Free.mk b.word) ≫ (transportSquare D σ g).inv =
        (transportSquare D σ f).inv ≫
          D.app (Free.mk a.word) ◁ (transportInterpretation D σ winv).eval₂ η
      rw [Iso.eq_inv_comp, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
    naturality_id := fun a ↦ θ.naturality_id (Free.mk a.word)
    naturality_comp := fun {a b c} f g ↦ θ.naturality_comp
      (a := Free.mk a.word) (b := Free.mk b.word) (c := Free.mk c.word) f g
    tensorCell := fun a b ↦ θ.tensorCell (Free.mk a.word) (Free.mk b.word)
    unitCell := θ.unitCell
    tensorCell_natural := fun {a a' b b'} f g ↦ θ.tensorCell_natural
      (a := Free.mk a.word) (a' := Free.mk a'.word) (b := Free.mk b.word)
      (b' := Free.mk b'.word) f g
    mbta1 := fun a b c ↦ θ.mbta1 (Free.mk a.word) (Free.mk b.word) (Free.mk c.word)
    mbta2 := fun a ↦ θ.mbta2 (Free.mk a.word)
    mbta3 := fun a ↦ θ.mbta3 (Free.mk a.word)
    bta1 := fun a b ↦ θ.bta1 (Free.mk a.word) (Free.mk b.word) }

/-- The homomorphism is equivalent to evaluation in the transported model. -/
theorem areEquivalentObjects_transportModel :
    AreEquivalentObjects H (evalHomomorphism (transportModel D σ winv)) :=
  ⟨transportTransformation D σ winv,
    SymmetricMonoidalTransformation.isInternalEquivalence_of_components _ fun a ↦
      ⟨(winv a.word).1, ⟨(winv a.word).2.unit⟩, ⟨(winv a.word).2.counit⟩⟩⟩

end Canon.SymmetricMonoidalPresentation.Free
