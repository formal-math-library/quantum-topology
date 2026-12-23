import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.Supplements.CobordismAction.LiftSpace

/-!
# Restriction of spaces of lifts

Spaces of lifts restrict along maps `S' ⟶ A' ⟶ B'` to `S ⟶ A ⟶ B` and along functors of the
shapes of diagrams.  Both are natural in everything the spaces of lifts depend on.  Restriction
along levelwise weak equivalences is a weak equivalence when the targets are Kan complexes.

## Main definitions

* `Supplements.liftSpace.reindex`: restriction along a functor of shapes.
* `Supplements.lifts.restrict`, `Supplements.lifts.reindex`: the two restrictions, as natural
  transformations.

## Main results

* `Supplements.isWeakEquivalence_liftSpace_restrict`: invariance under weak equivalences.
* `Supplements.kanComplex_liftSpace`: spaces of lifts are Kan complexes.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

section Invariance

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)
  {S A B S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'}
  (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B)

/-- Spaces of lifts to diagrams of Kan complexes are Kan complexes. -/
theorem kanComplex_liftSpace (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (z : (coherentNat B E) _⦋0⦌) :
    SSet.KanComplex (liftSpace p i r z) := by
  have h₁ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F E) :=
    coherentNat.kanComplex_of_kanComplex hE
  have h₂ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F D) :=
    coherentNat.kanComplex_of_kanComplex hD
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  exact kanComplex_hoPullback _ _

/-- Restriction of lifts along levelwise weak equivalences is a weak equivalence. -/
theorem isWeakEquivalence_liftSpace_restrict (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hs : ∀ k, IsWeakEquivalence (s.app k))
    (ha : ∀ k, IsWeakEquivalence (a.app k)) (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') :
    IsWeakEquivalence (liftSpace.restrict p s a b h h' hz) := by
  have h₁ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F E) :=
    coherentNat.kanComplex_of_kanComplex hE
  have h₂ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F D) :=
    coherentNat.kanComplex_of_kanComplex hD
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := kanComplex_hoPullback (coherentNat.postcomp S' p) (coherentNat.precomp i' D)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (HigherFusion.coherentNat.isWeakEquivalence_precomp a ha hE) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherFusion.coherentNat.isWeakEquivalence_precomp s hs hE)
      (HigherFusion.coherentNat.isWeakEquivalence_precomp a ha hD)
      (HigherFusion.coherentNat.isWeakEquivalence_precomp s hs hD) _ _) _ _

end Invariance

section Reindex

variable {K K' : Type} [SmallCategory K] [SmallCategory K'] (Φ : K' ⥤ K) {E D : K ⥤ SSet.{u}}
  (p : E ⟶ D) {S A B S' A' B' : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B)

/-- The data of a transformation restrict along a functor of shapes. -/
def liftData.reindex : hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) ⟶
    hoPullback (coherentNat.postcomp (Φ ⋙ S) (Functor.whiskerLeft Φ p))
      (coherentNat.precomp (Functor.whiskerLeft Φ i) (Φ ⋙ D)) :=
  hoPullback.map (coherentNat.reindex Φ S E) (coherentNat.reindex Φ A D)
    (coherentNat.reindex Φ S D) (coherentNat.postcomp_reindex Φ S p)
    (coherentNat.precomp_reindex Φ i D)

/-- Taking the data commutes with restriction along a functor of shapes. -/
theorem liftData_reindex : liftData p i ≫ liftData.reindex Φ p i =
    coherentNat.reindex Φ A E ≫ liftData (Functor.whiskerLeft Φ p) (Functor.whiskerLeft Φ i) := by
  unfold liftData liftData.reindex
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  rfl

/-- Lifts restrict along a functor of shapes. -/
def liftSpace.reindex (z : (coherentNat B E) _⦋0⦌) : liftSpace p i r z ⟶
    liftSpace (Functor.whiskerLeft Φ p) (Functor.whiskerLeft Φ i) (Functor.whiskerLeft Φ r)
      ((coherentNat.reindex Φ B E).app _ z) :=
  hoPullback.map (coherentNat.reindex Φ A E) (𝟙 _) (liftData.reindex Φ p i)
    (liftData_reindex Φ p i) (by
      rw [SSet.const_comp, Category.id_comp, ← NatTrans.comp_app_apply,
        ← NatTrans.comp_app_apply, Category.assoc, liftData_reindex]
      rfl)

variable {i r} {i' : S' ⟶ A'} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B)

/-- The data of transformations restrict along maps of diagrams and functors of shapes in either
order. -/
theorem liftData.restrict_reindex (h : i' ≫ a = s ≫ i)
    (k : Functor.whiskerLeft Φ i' ≫ Functor.whiskerLeft Φ a =
      Functor.whiskerLeft Φ s ≫ Functor.whiskerLeft Φ i) :
    liftData.restrict p s a h ≫ liftData.reindex Φ p i' = liftData.reindex Φ p i ≫
      liftData.restrict (Functor.whiskerLeft Φ p) (Functor.whiskerLeft Φ s)
        (Functor.whiskerLeft Φ a) k := by
  unfold liftData.restrict liftData.reindex
  rw [hoPullback.map_comp, hoPullback.map_comp]
  rfl

/-- Lifts restrict along maps of diagrams and functors of shapes in either order. -/
theorem liftSpace.restrict_reindex (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    (k : Functor.whiskerLeft Φ i' ≫ Functor.whiskerLeft Φ a =
      Functor.whiskerLeft Φ s ≫ Functor.whiskerLeft Φ i)
    (k' : Functor.whiskerLeft Φ r' ≫ Functor.whiskerLeft Φ b =
      Functor.whiskerLeft Φ a ≫ Functor.whiskerLeft Φ r)
    {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z')
    (kz : (coherentNat.precomp (Functor.whiskerLeft Φ b) (Φ ⋙ E)).app _
      ((coherentNat.reindex Φ B E).app _ z) = (coherentNat.reindex Φ B' E).app _ z') :
    liftSpace.restrict p s a b h h' hz ≫ liftSpace.reindex Φ p i' r' z' =
      liftSpace.reindex Φ p i r z ≫ liftSpace.restrict (Functor.whiskerLeft Φ p)
        (Functor.whiskerLeft Φ s) (Functor.whiskerLeft Φ a) (Functor.whiskerLeft Φ b) k k' kz := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1
  exact liftData.restrict_reindex Φ p s a h k

end Reindex

section Functors

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)

section Square

variable {S A B S₁ A₁ B₁ S₂ A₂ B₂ S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A} {r : A ⟶ B}
  {i₁ : S₁ ⟶ A₁} {r₁ : A₁ ⟶ B₁} {i₂ : S₂ ⟶ A₂} {r₂ : A₂ ⟶ B₂} {i' : S' ⟶ A'} {r' : A' ⟶ B'}

/-- Restriction of lifts depends on the maps alone. -/
theorem liftSpace.restrict_congr {s t : S' ⟶ S} {a c : A' ⟶ A} {b d : B' ⟶ B} (hs : s = t)
    (ha : a = c) (hb : b = d) (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r) (k : i' ≫ c = t ≫ i)
    (k' : r' ≫ d = c ≫ r) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') (kz : (coherentNat.precomp d E).app _ z = z') :
    liftSpace.restrict p s a b h h' hz = liftSpace.restrict p t c d k k' kz := by
  subst hs ha hb
  rfl

/-- Lifts restrict in the same way along the two paths of a commutative square. -/
theorem liftSpace.restrict_square {s₁ : S₁ ⟶ S} {a₁ : A₁ ⟶ A} {b₁ : B₁ ⟶ B} {s₂ : S₂ ⟶ S}
    {a₂ : A₂ ⟶ A} {b₂ : B₂ ⟶ B} {t₁ : S' ⟶ S₁} {c₁ : A' ⟶ A₁} {d₁ : B' ⟶ B₁} {t₂ : S' ⟶ S₂}
    {c₂ : A' ⟶ A₂} {d₂ : B' ⟶ B₂} (hs : t₁ ≫ s₁ = t₂ ≫ s₂) (ha : c₁ ≫ a₁ = c₂ ≫ a₂)
    (hb : d₁ ≫ b₁ = d₂ ≫ b₂) (h₁ : i₁ ≫ a₁ = s₁ ≫ i) (k₁ : r₁ ≫ b₁ = a₁ ≫ r)
    (h₂ : i₂ ≫ a₂ = s₂ ≫ i) (k₂ : r₂ ≫ b₂ = a₂ ≫ r) (l₁ : i' ≫ c₁ = t₁ ≫ i₁)
    (m₁ : r' ≫ d₁ = c₁ ≫ r₁) (l₂ : i' ≫ c₂ = t₂ ≫ i₂) (m₂ : r' ≫ d₂ = c₂ ≫ r₂)
    {z : (coherentNat B E) _⦋0⦌} {z₁ : (coherentNat B₁ E) _⦋0⦌} {z₂ : (coherentNat B₂ E) _⦋0⦌}
    {z' : (coherentNat B' E) _⦋0⦌} (e₁ : (coherentNat.precomp b₁ E).app _ z = z₁)
    (e₂ : (coherentNat.precomp b₂ E).app _ z = z₂) (f₁ : (coherentNat.precomp d₁ E).app _ z₁ = z')
    (f₂ : (coherentNat.precomp d₂ E).app _ z₂ = z') :
    liftSpace.restrict p s₁ a₁ b₁ h₁ k₁ e₁ ≫ liftSpace.restrict p t₁ c₁ d₁ l₁ m₁ f₁ =
      liftSpace.restrict p s₂ a₂ b₂ h₂ k₂ e₂ ≫ liftSpace.restrict p t₂ c₂ d₂ l₂ m₂ f₂ := by
  have g₁ : (coherentNat.precomp (d₁ ≫ b₁) E).app _ z = z' := by
    rw [coherentNat.precomp_comp, NatTrans.comp_app_apply, e₁, f₁]
  have g₂ : (coherentNat.precomp (d₂ ≫ b₂) E).app _ z = z' := by
    rw [coherentNat.precomp_comp, NatTrans.comp_app_apply, e₂, f₂]
  have u₁ : i' ≫ c₁ ≫ a₁ = (t₁ ≫ s₁) ≫ i := by
    rw [← Category.assoc, l₁, Category.assoc, h₁, Category.assoc]
  have u₂ : i' ≫ c₂ ≫ a₂ = (t₂ ≫ s₂) ≫ i := by
    rw [← Category.assoc, l₂, Category.assoc, h₂, Category.assoc]
  have v₁ : r' ≫ d₁ ≫ b₁ = (c₁ ≫ a₁) ≫ r := by
    rw [← Category.assoc, m₁, Category.assoc, k₁, Category.assoc]
  have v₂ : r' ≫ d₂ ≫ b₂ = (c₂ ≫ a₂) ≫ r := by
    rw [← Category.assoc, m₂, Category.assoc, k₂, Category.assoc]
  exact (liftSpace.restrict_comp p _ _ _ _ _ _ h₁ l₁ k₁ m₁ u₁ v₁ e₁ f₁ g₁).symm.trans
    ((liftSpace.restrict_congr p hs ha hb u₁ v₁ u₂ v₂ g₁ g₂).trans
      (liftSpace.restrict_comp p _ _ _ _ _ _ h₂ l₂ k₂ m₂ u₂ v₂ e₂ f₂ g₂))

end Square

variable {J : Type v} [Category.{w} J] {S A B S' A' B' : J ⥤ K ⥤ SSet.{u}} {i : S ⟶ A}
  {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'}

variable (E) in
/-- Restriction of coherent transformations along a natural family of maps of diagrams. -/
def transformationVertices.precomp (b : B' ⟶ B) :
    transformationVertices E B ⟶ transformationVertices E B' where
  app j := (coherentNat.precomp (b.app j.unop) E).app _
  naturality j j' f := by
    change (coherentNat.precomp (B.map f.unop) E).app _ ≫ (coherentNat.precomp _ E).app _ =
      (coherentNat.precomp _ E).app _ ≫ (coherentNat.precomp (B'.map f.unop) E).app _
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← coherentNat.precomp_comp,
      ← coherentNat.precomp_comp, b.naturality]

/-- Restriction along identities is the identity. -/
theorem transformationVertices.precomp_id :
    transformationVertices.precomp E (𝟙 B) = 𝟙 (transformationVertices E B) :=
  NatTrans.ext <| funext fun j =>
    NatTrans.congr_app (coherentNat.precomp_id (B.obj j.unop) E) (op ⦋0⦌)

/-- Restriction along a composite in two steps. -/
theorem transformationVertices.precomp_comp {B'' : J ⥤ K ⥤ SSet.{u}} (b : B' ⟶ B)
    (b' : B'' ⟶ B') :
    transformationVertices.precomp E (b' ≫ b) =
      transformationVertices.precomp E b ≫ transformationVertices.precomp E b' :=
  NatTrans.ext <| funext fun j =>
    NatTrans.congr_app (coherentNat.precomp_comp (b'.app j.unop) (b.app j.unop) E) (op ⦋0⦌)

/-- Restriction of lifts along maps of diagrams, as a natural transformation. -/
def lifts.restrict (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B) (h : i' ≫ a = s ≫ i)
    (h' : r' ≫ b = a ≫ r) : lifts p i r ⟶
      CategoryOfElements.map (transformationVertices.precomp E b) ⋙ lifts p i' r' where
  app x := liftSpace.restrict p (s.app x.1.unop) (a.app x.1.unop) (b.app x.1.unop)
    (congrArg (fun t => t.app x.1.unop) h) (congrArg (fun t => t.app x.1.unop) h') rfl
  naturality x y f := liftSpace.restrict_square p (s.naturality f.1.unop).symm
    (a.naturality f.1.unop).symm (b.naturality f.1.unop).symm (i.naturality f.1.unop).symm
    (r.naturality f.1.unop).symm (congrArg (fun t => t.app x.1.unop) h)
    (congrArg (fun t => t.app x.1.unop) h')
    (congrArg (fun t => t.app y.1.unop) h) (congrArg (fun t => t.app y.1.unop) h')
    (i'.naturality f.1.unop).symm (r'.naturality f.1.unop).symm f.2 rfl rfl
    ((CategoryOfElements.map (transformationVertices.precomp E b)).map f).2

section Reindex

variable {K' : Type} [SmallCategory K'] (Φ : K' ⥤ K)

variable (B E) in
/-- Restriction of coherent transformations along a functor of shapes. -/
def transformationVertices.reindex : transformationVertices E B ⟶
    transformationVertices (Φ ⋙ E) (B ⋙ (Functor.whiskeringLeft _ _ _).obj Φ) where
  app j := (coherentNat.reindex Φ (B.obj j.unop) E).app _
  naturality _ _ _ := rfl

variable (i r) in
/-- Restriction of lifts along a functor of shapes, as a natural transformation. -/
def lifts.reindex : lifts p i r ⟶ CategoryOfElements.map (transformationVertices.reindex E B Φ) ⋙
    lifts (Functor.whiskerLeft Φ p) (Functor.whiskerRight i ((Functor.whiskeringLeft _ _ _).obj Φ))
      (Functor.whiskerRight r ((Functor.whiskeringLeft _ _ _).obj Φ)) where
  app x := liftSpace.reindex Φ p (i.app x.1.unop) (r.app x.1.unop) x.2
  naturality _ _ f := liftSpace.restrict_reindex Φ p _ _ _ (i.naturality f.1.unop).symm
    (r.naturality f.1.unop).symm (congrArg (Functor.whiskerLeft Φ) (i.naturality f.1.unop).symm)
    (congrArg (Functor.whiskerLeft Φ) (r.naturality f.1.unop).symm) f.2
    ((CategoryOfElements.map (transformationVertices.reindex E B Φ)).map f).2

end Reindex

end Functors

end Supplements

end
