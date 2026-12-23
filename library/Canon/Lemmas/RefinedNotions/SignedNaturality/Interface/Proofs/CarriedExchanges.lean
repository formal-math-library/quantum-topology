/-
The morphisms of exchanges of a theory of surfaces are natural.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ChosenCircles

/-!
# Diffeomorphisms and exchanges

Let a diffeomorphism between two surfaces carry the lower circles and the upper circles of two
handlebodies, with their exchanges, to such circles on the other surface.  Then the morphisms of
exchanges commute with the morphisms of the diffeomorphism.

## Main result

* `RefinedNotions.SignedNaturality.SurfaceTheory.exchangeHom_comp_carryHom`: exchanges are natural.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso IsExchangeClass exchangeHom
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.SurfaceTheory

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {m : Fin P.k}
  {m' : Fin Q.k} {f : Flavour} {S S₁ : TupleSystem P}
  {R R₁ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ c₀ : CircleFamily P} {S' S₁' : TupleSystem Q}
  {R' R₁' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀' b₀' c₀' : CircleFamily Q} {κ : H1 P.Surface} {κ' : H1 Q.Surface} {C : Type u}
  [Category.{v} C] {X : ∀ {N : ℕ}, (Fin N → CircleFamily P) → (Fin N → Fin 3) → Prop}
  {X' : ∀ {N : ℕ}, (Fin N → CircleFamily Q) → (Fin N → Fin 3) → Prop} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (T : SurfaceTheory f C)

/-- **The morphisms of exchanges are natural**: they commute with diffeomorphisms of surfaces. -/
theorem exchangeHom_comp_carryHom (M : IsSystemMap Φ m κ S R a₀ b₀ m' κ' S' R' a₀' b₀')
    (M₁ : IsSystemMap Φ m κ S₁ R₁ a₀ c₀ m' κ' S₁' R₁' a₀' c₀')
    (M₂ : IsCarriedSystem Φ.symm m' S₁' R₁' a₀' c₀' m S₁ R₁ a₀ c₀)
    (hX : (T.on P m κ).IsExchangeClass S S₁ R R₁ a₀ b₀ c₀ X)
    (hX' : (T.on Q m' κ').IsExchangeClass S' S₁' R' R₁' a₀' b₀' c₀' X')
    (hm : ∀ {a b c}, X ![a, b, c] ![0, 1, 2] → X' ![imageCircles Φ M.d_eq a,
      imageCircles Φ M.d_eq b, imageCircles Φ M.d_eq c] ![0, 1, 2])
    (hκ : AgreeOn Φ (circleSpan a₀ ⊓ (circleSpan b₀ ⊔ circleSpan c₀)) κ κ')
    (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m f S₁ R₁ a₀ c₀)
    (v' : CircleVertex m' f S' R' a₀' b₀') (w' : CircleVertex m' f S₁' R₁' a₀' c₀') :
    hX.exchangeHom v w ≫ T.carryHom M₁ hX.isSided_snd hX.references_snd hX'.isSided_snd
        hX'.references_snd w w' =
      T.carryHom M hX.isSided_fst hX.references_fst hX'.isSided_fst hX'.references_fst v v' ≫
        hX'.exchangeHom v' w' := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, h, -, -, -⟩ := hX.nonempty_turnVertex.some
  have h' := hm h
  have hf := (hX'.isExchanged h').choose
  have ea := range_imageCircles (Φ := Φ) M.d_eq a
  have eb := range_imageCircles (Φ := Φ) M.d_eq b
  have ec := range_imageCircles (Φ := Φ) M.d_eq c
  have ha' : IsDiagramFamily Q (imageCircles Φ M.d_eq a) := hf.isDiagramFamily 0
  have hb' : IsDiagramFamily Q (imageCircles Φ M.d_eq b) := hf.isDiagramFamily 1
  have hc' : IsDiagramFamily Q (imageCircles Φ M.d_eq c) := hf.isDiagramFamily 2
  have hab' : CurveFamily.Crosses (imageCircles Φ M.d_eq a) (imageCircles Φ M.d_eq b) :=
    hf.crosses 0 1 (by decide)
  have hac' : CurveFamily.Crosses (imageCircles Φ M.d_eq a) (imageCircles Φ M.d_eq c) :=
    hf.crosses 0 2 (by decide)
  have hw : ∀ k k', Φ (P.w k) = Q.w k' := fun k k' => by
    have : Subsingleton (Fin P.k) := by rw [M.one]; infer_instance
    have : Subsingleton (Fin Q.k) := by rw [M.one']; infer_instance
    rw [Subsingleton.elim k m, Subsingleton.elim k' m']
    exact M.basepoint
  have D : IsCarriedDiagram (withCircles ha hb hab) (withCircles ha' hb' hab') Φ :=
    ⟨M.one, M.one', M.orientation, hw, ea, eb⟩
  have D₁ : IsCarriedDiagram (withCircles ha hc hac) (withCircles ha' hc' hac') Φ :=
    ⟨M.one, M.one', M.orientation, hw, ea, ec⟩
  have ra : AreEquivalentFamilies (P.w m) a₀ a := hX.related h 0
  have rb : AreEquivalentFamilies (P.w m) b₀ b := hX.related h 1
  have rc : AreEquivalentFamilies (P.w m) c₀ c := hX.related h 2
  have hD : ∀ y ∈ {y | y.1 ∈ S a b}, D.generatorEquiv y ∈
      {y | y.1 ∈ S' (imageCircles Φ M.d_eq a) (imageCircles Φ M.d_eq b)} :=
    fun y hy => M.mem ha hb hab ra rb ha' hb' ea eb y.2 hy (D.carries_iff.2 rfl)
  have hD₁ : ∀ y ∈ {y | y.1 ∈ S₁ a c}, D₁.generatorEquiv y ∈
      {y | y.1 ∈ S₁' (imageCircles Φ M.d_eq a) (imageCircles Φ M.d_eq c)} :=
    fun y hy => M₁.mem ha hc hac ra rc ha' hc' ea ec y.2 hy (D₁.carries_iff.2 rfl)
  let Y : MarkedSurface Q.Surface := .refl Q.Surface
  obtain ⟨r'⟩ : Nonempty (CirclePath S' ha' hb' hab' Y) := nonempty_pathDatum _ _
  obtain ⟨q'⟩ : Nonempty (CirclePath S₁' ha' hc' hac' Y) := nonempty_pathDatum _ _
  let s : TurnVertex S S₁ X := ⟨a, b, c, ha, hb, hc, hab, hac, h, markedThrough D.surface Y,
    D.datum hD r', D₁.datum hD₁ q'⟩
  let s' : TurnVertex S' S₁' X' := ⟨_, _, _, ha', hb', hc', hab', hac', h', Y, r', q'⟩
  have hr : IsCarried Φ (hX.source s).path (hX'.source s').path :=
    isCarried_datum D hD (hX.isSided_fst.isClassClosed (hX.source s)) r'
  have hq : IsCarried Φ (hX.target s).path (hX'.target s').path :=
    isCarried_datum D₁ hD₁ (hX.isSided_snd.isClassClosed (hX.target s)) q'
  have key : hX.hom s ≫ T.carryVertex M₁.agreeOn hq = T.carryVertex M.agreeOn hr ≫ hX'.hom s' := by
    refine T.turnHom_comp_carry hr hq (fun y hy => M₂.mem ha' hc' hac' (M₁.lower ra ha' ea)
      (M₁.upper rc hc' ec) ha hc (range_range_symm_comp Φ.toEquiv ea)
        (range_range_symm_comp Φ.toEquiv ec) (D₁.generatorEquiv y).2 hy
          (Carries.symm (h := Φ.toHomeomorph) (D₁.carries_iff.2 rfl))) ?_ _ _ (hX.exchanged h)
            (hX'.exchanged h')
    show AgreeOn Φ (circleSpan a ⊓ (circleSpan b ⊔ circleSpan c)) κ κ'
    rwa [circleSpan, circleSpan, circleSpan,
      ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies ra,
      ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies rb,
      ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies rc]
  rw [T.carryHom_eq M _ _ _ _ v v' hr, T.carryHom_eq M₁ _ _ _ _ w w' hq, Category.assoc,
    Category.assoc, hX'.vertexIso_comp_exchangeHom, ← Category.assoc (hX.exchangeHom v w),
    hX.exchangeHom_comp_vertexIso, ← hX.vertexIso_comp_exchangeHom v (hX.source s), Category.assoc,
    hX.exchangeHom_eq_hom, ← Category.assoc (hX.hom s), key, Category.assoc,
    ← hX'.exchangeHom_comp_vertexIso _ (hX'.target s') w', hX'.exchangeHom_eq_hom]

end RefinedNotions.SignedNaturality.SurfaceTheory
