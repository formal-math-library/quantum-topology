import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Restriction over a prescribed edge

For a simplicial space the maps out of the subcomplexes of a simplex containing its first edge
whose value on that edge is prescribed. The inclusions along which restriction of these is a
trivial fibration compose, cancel from the left and are stable under unions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {n : ℕ} {A B C K : (Δ[n] : SSet.{u}).Subcomplex}
  {G : SSet.{u}} (g : G ⟶ mapSpace (discreteSpace (K : SSet.{u})) X)

/-- Restriction along an inclusion of subcomplexes. -/
noncomputable abbrev restrictLE (X : SimplicialSpace.{u}) (h : A ≤ B) :
    mapSpace (discreteSpace (B : SSet.{u})) X ⟶ mapSpace (discreteSpace (A : SSet.{u})) X :=
  mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.homOfLE h)) X

theorem restrictLE_comp (h : A ≤ B) (h' : B ≤ C) :
    restrictLE X h' ≫ restrictLE X h = restrictLE X (h.trans h') := by
  rw [restrictLE, restrictLE, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
    SSet.Subcomplex.homOfLE_comp]

/-- The maps out of a subcomplex containing `K` with value on `K` prescribed by `g`. -/
noncomputable abbrev spaceOver (hA : K ≤ A) : SSet.{u} := pullback (restrictLE X hA) g

/-- Restriction of maps with prescribed value. -/
noncomputable def restrictOver (hA : K ≤ A) (h : A ≤ B) :
    spaceOver g (hA.trans h) ⟶ spaceOver g hA :=
  pullback.lift (pullback.fst _ _ ≫ restrictLE X h) (pullback.snd _ _)
    (by rw [Category.assoc, restrictLE_comp, pullback.condition])

/-- Restriction with prescribed value is a base change of restriction. -/
theorem isPullback_restrictOver (hA : K ≤ A) (h : A ≤ B) :
    IsPullback (pullback.fst _ _) (restrictOver g hA h) (restrictLE X h)
      (pullback.fst (restrictLE X hA) g) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (restrictLE X hA) g)
  rw [restrictLE_comp, restrictOver, pullback.lift_snd]
  exact IsPullback.of_hasPullback _ _

/-- An inclusion along which restriction of maps with prescribed value is a trivial fibration. -/
def RestrictsEquivalentlyOver (A B : (Δ[n] : SSet.{u}).Subcomplex) : Prop :=
  ∃ (hA : K ≤ A) (h : A ≤ B), (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver g hA h)

variable {g}

/-- Equivalent restriction gives such. -/
theorem RestrictsEquivalently.restrictsEquivalentlyOver (hA : K ≤ A)
    (h : X.RestrictsEquivalently A B) : RestrictsEquivalentlyOver g A B := by
  obtain ⟨h, hh⟩ := h
  exact ⟨hA, h, MorphismProperty.of_isPullback (isPullback_restrictOver g hA h) hh⟩

/-- Such inclusions compose. -/
theorem RestrictsEquivalentlyOver.trans (h : RestrictsEquivalentlyOver g A B)
    (h' : RestrictsEquivalentlyOver g B C) : RestrictsEquivalentlyOver g A C := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨hB, h', hh'⟩ := h'
  refine ⟨hA, h.trans h', ?_⟩
  have e : restrictOver g hA (h.trans h') = restrictOver g hB h' ≫ restrictOver g hA h := by
    refine pullback.hom_ext ?_ (by simp [restrictOver])
    simp [restrictOver, restrictLE_comp]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ hh' hh

/-- Such inclusions cancel from the left. -/
theorem RestrictsEquivalentlyOver.of_trans_right [SSet.KanComplex G] (hF : X.IsDiscretelyFibrant)
    (hBC : B ≤ C) (h : RestrictsEquivalentlyOver g A B) (h' : RestrictsEquivalentlyOver g A C) :
    RestrictsEquivalentlyOver g B C := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨_, h₁, hh'⟩ := h'
  refine ⟨hA.trans h, hBC, ?_⟩
  have : Fibration (restrictLE X hBC) := hF _ inferInstance
  have : Fibration (restrictLE X (hA.trans h)) := hF _ inferInstance
  have : Fibration (restrictOver g (hA.trans h) hBC) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback (isPullback_restrictOver g (hA.trans h) hBC)
      ((fibration_iff _).1 inferInstance)
  have : SSet.KanComplex (spaceOver g (hA.trans h)) := by
    have := fibration_pullback_snd (restrictLE X (hA.trans h)) g
    exact isFibrant_of_fibration (pullback.snd (restrictLE X (hA.trans h)) g)
  have e : restrictOver g hA h₁ = restrictOver g (hA.trans h) hBC ≫ restrictOver g hA h := by
    refine pullback.hom_ext ?_ (by simp [restrictOver])
    simp [restrictOver, restrictLE_comp]
  exact ((IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hh)).1
    (e ▸ IsWeakEquivalence.of_rlp hh')).rlp_of_fibration

/-- Such inclusions are stable under unions. -/
theorem RestrictsEquivalentlyOver.sup (h : RestrictsEquivalentlyOver g (A ⊓ C) C) :
    RestrictsEquivalentlyOver g A (A ⊔ C) := by
  obtain ⟨hA, _, hh⟩ := h
  have sq : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C) := ⟨rfl, rfl⟩
  refine ⟨hA.trans inf_le_left, le_sup_left, ?_⟩
  have pb := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq.isPushout) X
  have pb' : IsPullback (restrictLE X sq.le₃₄) (restrictLE X sq.le₂₄)
      (restrictLE X sq.le₁₃) (restrictLE X sq.le₁₂) := pb.flip
  have p₁ := isPullback_restrictOver g (hA.trans inf_le_left) sq.le₂₄
  have p₂ := isPullback_restrictOver g hA sq.le₁₃
  let top : spaceOver g ((hA.trans inf_le_left).trans sq.le₂₄) ⟶
      spaceOver g (hA.trans sq.le₁₃) :=
    pullback.lift (pullback.fst _ _ ≫ restrictLE X sq.le₃₄) (pullback.snd _ _)
      (by rw [Category.assoc, restrictLE_comp, pullback.condition])
  let bot : spaceOver g (hA.trans inf_le_left) ⟶ spaceOver g hA := restrictOver g hA sq.le₁₂
  have outer : IsPullback (top ≫ pullback.fst _ _)
      (restrictOver g (hA.trans inf_le_left) sq.le₂₄)
      (restrictLE X sq.le₁₃) (bot ≫ pullback.fst _ _) := by
    have := p₁.paste_horiz pb'
    simpa [top, bot, restrictOver] using this
  have key : IsPullback top (restrictOver g (hA.trans inf_le_left) sq.le₂₄)
      (restrictOver g hA sq.le₁₃) bot := by
    refine IsPullback.of_right outer ?_ p₂
    refine pullback.hom_ext ?_ ?_
    · simp [top, bot, restrictOver, restrictLE_comp]
    · simp [top, bot, restrictOver]
  exact MorphismProperty.of_isPullback key hh

end Canon.SimplicialSpace
