/-
Coherent bend morphisms of theories of necks.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscReferences

/-!
# Bend morphisms are coherent

The identification of the objects of any two vertices that are standard on a disc carries the bend
morphism of one to that of the other: both correspond to the bend morphisms of reference circles off
the disc, by a change of the upper circles and one of the lower circles.  So any two vertices have
one bend, and it is an isomorphism.

## Main definition

* `RefinedNotions.SignedNaturality.NeckTheory.IsBend`: bends of vertices.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.hasCommonBend`: bend morphisms are coherent.
* `RefinedNotions.SignedNaturality.NeckTheory.existsUnique_isBend`: the bend of two vertices.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {L M N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K') {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀) (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')

variable (L) in
/-- **Bends of vertices**: the morphism `g` from the object of `v` to that of `v'` is the bend
morphism of every vertex that is good for the disc `L`, after the identification with the object of
`v`. -/
def IsBend (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')
    (g : K.complex v ⟶ K'.complex v') : Prop :=
  ∀ (u : CircleVertex m f S Q a₀ b₀) (_ : u.IsGood L) (hu : u.IsGood N),
    B.IsBendHom hB hQ' hR' hu v' ((K.vertexIso hQ hR u v).hom ≫ g)

variable (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  (hS' : DependsOnCircles S')
  (H' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
    X.Carries (E := N.model hc) m S' Q' a₀' b₀' S' Q' a₀' b₀')
include H hS' H'

section Coherence

variable {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}

/-- **Reference circles**: the bend morphism of a good vertex corresponds to that of reference
circles off a closed disc. -/
theorem exists_hasCommonBend_notMem (hM : IsShrunkCoordinate M.coord L.coord (1 / 2))
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 32)) {u : CircleVertex m f S Q a₀ b₀}
    (hu : u.IsGood L) {p p' : CircleFamily E} (hp : IsDiagramFamily E p)
    (hp' : IsDiagramFamily E p') (hx : CurveFamily.Crosses p p')
    (hr : AreEquivalentFamilies (E.w m) a₀ p) (hr' : AreEquivalentFamilies (E.w m) b₀ p')
    (hs : Q f ![p, p'] {0} {1}) (hl : ∀ i t, p i t ∉ L.closedDisc)
    (hl' : ∀ i t, p' i t ∉ L.closedDisc) (h : Q .minus ![u.lower, u.upper, p'] {0} {1, 2})
    (h' : Q .minus ![p, u.lower, p'] {0, 1} {2}) :
    ∃ t : CirclePath S hp hp' hx u.surface,
      let w : CircleVertex m f S Q a₀ b₀ := ⟨p, p', hp, hp', hx, hr, hr', hs, u.surface, t⟩
      w.IsGood M ∧ B.HasCommonBend hQ hR hB hQ' hR' v u w := by
  obtain ⟨M₁, hM₁, hN₁⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂, hN₂⟩ := NeckPlace.exists_between (r := 1 / 16) (l := 1 / 2)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  have hquiet : ∀ {V : Set (SymmetricProductSpace E.Surface E.d)},
      (∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ L.closedDisc) → x ∈ V) →
        M₂.IsQuietSet V := fun hV x ⟨a, ha, h⟩ =>
    hV x ⟨a, ha, NeckPlace.source_subset_closedDisc hM ((hM₂.mem_source a).1 h).1⟩
  have hbend : ∀ {w : CircleVertex m f S Q a₀ b₀} (hw : w.IsGood M),
      ∃ g, B.IsBendHom hB hQ' hR' (hw.shrunk hN) v g := fun hw =>
    B.exists_isBendHom hQ hR H hB hQ' hR' v hN₁ (hw.shrunk hM₁) _
  have hsurf : ∀ {w : CircleVertex m f S Q a₀ b₀}
      {q : CirclePath S w.isLower w.isUpper w.crosses w.surface}, w.IsGood M →
        CircleVertex.IsGood M { w with path := q } →
          B.HasCommonBend hQ hR hB hQ' hR' v w { w with path := q } :=
    fun hw hw' => hasCommonBend_path hQ hR H hS' H' hN hw hw'
  have hmiss : ∀ {a : CircleFamily E}, L.Misses a → ∀ i t, a i t ∉ L.closedDisc :=
    fun ha i t h => ha i t (L.closedDisc_subset h)
  have hstrong := hQ.pair h' (i := 1) (j := 2) (by decide) (by simp) (by simp)
  -- the upper circles
  have H₁ := (hQ.isSided h).choose
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L H₁ fun i => by
    fin_cases i
    exacts [hmiss hu.lower, hmiss hu.upper, hl']
  obtain ⟨r, hr₁⟩ := exists_lowPath_isRegularPath Δ (i := 0) (j := 1) (by decide)
    {x | x.1 ∈ S u.lower u.upper} u.surface
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (i := 0) (j := 2) (by decide)
    {x | x.1 ∈ S u.lower p'} u.surface
  let u₁ : CircleVertex m f S Q a₀ b₀ := { u with path := ⟨Δ.pairData 0 1 (by decide), r⟩ }
  let u₂ : CircleVertex m f S Q a₀ b₀ := ⟨u.lower, p', u.isLower, hp',
    (hQ.isSided h').choose.crosses 1 2 (by decide), u.related_lower, hr', hQ.of_minus hstrong,
    u.surface, ⟨Δ.pairData 0 2 (by decide), q⟩⟩
  have hu₁ : u₁.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower)
    (hmiss hu.upper) hu.strong hu.isKeptBy hΔ
  have hu₂ : u₂.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower) hl' hstrong
    hu.isKeptBy hΔ
  have e₂ : B.HasCommonBend hQ hR hB hQ' hR' v u₁ u₂ := fun _ _ _ g' hg hg' =>
    (congrArg (· ≫ g') ((K.isEdgeRelation_vertexIso hQ hR).upper u₁ _ (hQ.isSided (hQ.of_minus h))
      (hQ.of_minus h))).trans (upperHom_comp_of_isBendHom hN₂ B hB hQ' hR' hQ hS' H' h H₁
        (hquiet hΔ) r q hr₁ hq (hu₁.shrunk hM₂) _ (hu₂.shrunk hM₂) _ hg hg')
  -- the lower circles
  have H₂ := (hQ.isSided h').choose
  obtain ⟨Δ₂, hΔ₂⟩ := exists_data_closedDisc L H₂ fun i => by
    fin_cases i
    exacts [hl, hmiss hu.lower, hl']
  obtain ⟨r', hr₂⟩ := exists_lowPath_isRegularPath Δ₂ (i := 1) (j := 2) (by decide)
    {x | x.1 ∈ S u.lower p'} u.surface
  obtain ⟨t, ht⟩ := exists_lowPath_isRegularPath Δ₂ (i := 0) (j := 2) (by decide)
    {x | x.1 ∈ S p p'} u.surface
  let u₃ : CircleVertex m f S Q a₀ b₀ := { u₂ with path := ⟨Δ₂.pairData 1 2 (by decide), r'⟩ }
  let u₄ : CircleVertex m f S Q a₀ b₀ :=
    ⟨p, p', hp, hp', hx, hr, hr', hs, u.surface, ⟨Δ₂.pairData 0 2 (by decide), t⟩⟩
  have hu₃ : u₃.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower) hl' hstrong
    hu.isKeptBy hΔ₂
  have hu₄ : u₄.IsGood M := CircleVertex.isGood_of_closedDisc hM hl hl'
    (hQ.pair h' (i := 0) (j := 2) (by decide) (by simp) (by simp)) hu.isKeptBy hΔ₂
  have e₄ : B.HasCommonBend hQ hR hB hQ' hR' v u₃ u₄ := fun _ _ _ g' hg hg' =>
    (congrArg (· ≫ g') ((K.isEdgeRelation_vertexIso hQ hR).lower u₃ _ (hQ.isSided (hQ.of_minus h'))
      (hQ.of_minus h'))).trans (lowerHom_comp_of_isBendHom hN₂ B hQ hB hQ' hR' hS' H' h' H₂
        (hquiet hΔ₂) r' t hr₂ ht (hu₃.shrunk hM₂) _ (hu₄.shrunk hM₂) _ hg hg')
  exact ⟨_, hu₄, (((hsurf (hu.shrunk hM) hu₁).trans e₂ (hbend hu₁)).trans (hsurf hu₂ hu₃)
    (hbend hu₂)).trans e₄ (hbend hu₃)⟩

/-- **Bend morphisms are coherent**: the identification of the objects of two good vertices carries
the bend morphism of one to that of the other. -/
theorem hasCommonBend (hL : IsShrunkCoordinate N.coord L.coord (1 / 64))
    {u w : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood L) (hw : w.IsGood L) :
    B.HasCommonBend hQ hR hB hQ' hR' v u w := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 2) (l := 1 / 32)
    (by norm_num at hL ⊢; exact hL) (by norm_num) (by norm_num)
  obtain ⟨M₁, hM₁, hN₁⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  obtain ⟨p, hp, hp', hl, hl', h, h'⟩ := hR.exists_notMem hQ H u.related_lower u.related_upper
    w.related_lower w.related_upper hu.strong hw.strong hu.lower hu.upper hw.lower hw.upper
  have Hp := (hQ.isSided h.2).choose
  have hs := hQ.of_minus (f := f) (hQ.pair h.2 (i := 0) (j := 2) (by decide) (by simp) (by simp))
  obtain ⟨t, ht, e⟩ := B.exists_hasCommonBend_notMem hQ hR hB hQ' hR' H hS' H' (v := v) hM hN hu
    (Hp.isDiagramFamily 0) (Hp.isDiagramFamily 2) (Hp.crosses 0 2 (by decide)) hp hp' hs hl hl' h.1
    h.2
  obtain ⟨t', ht', e'⟩ := B.exists_hasCommonBend_notMem hQ hR hB hQ' hR' H hS' H' (v := v) hM hN hw
    (Hp.isDiagramFamily 0) (Hp.isDiagramFamily 2) (Hp.crosses 0 2 (by decide)) hp hp' hs hl hl' h'.1
    h'.2
  have e₁ : B.HasCommonBend hQ hR hB hQ' hR' v _ _ :=
    hasCommonBend_surface hQ hR H hS' H' hN ht ht'
  exact (e.trans e₁ (B.exists_isBendHom hQ hR H hB hQ' hR' v hN₁ (ht.shrunk hM₁)
    (ht.shrunk hN))).trans e'.symm
      (B.exists_isBendHom hQ hR H hB hQ' hR' v hN₁ (ht'.shrunk hM₁) (ht'.shrunk hN))

end Coherence

/-- **There is one bend** of any two vertices, and it is an isomorphism. -/
theorem existsUnique_isBend {L₀ : NeckPlace E}
    (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64))
    (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    ∃ g : K.complex v ≅ K'.complex v', B.IsBend L hQ hR hB hQ' hR' v v' g.hom ∧
      ∀ g', B.IsBend L hQ hR hB hQ' hR' v v' g' → g' = g.hom := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 8) (l := 1 / 8)
    (by norm_num at hL ⊢; exact hL) (by norm_num) (by norm_num)
  have hbend : ∀ {w : CircleVertex m f S Q a₀ b₀} (hw : w.IsGood L) (hw' : w.IsGood N),
      ∃ g, B.IsBendHom hB hQ' hR' hw' v' g := fun hw _ =>
    B.exists_isBendHom hQ hR H hB hQ' hR' v' hN (hw.shrunk hM) _
  obtain ⟨u, hu⟩ := v.exists_isGood hQ hR H hL₀
  obtain ⟨g, hg⟩ := hbend hu (hu.shrunk hL)
  have := hg.isIso
  refine ⟨K.vertexIso hQ hR v u ≪≫ asIso g, fun w hw hw' => ?_, fun g' hg' => ?_⟩
  · obtain ⟨g₁, hg₁⟩ := hbend hw hw'
    have e := B.hasCommonBend hQ hR hB hQ' hR' H hS' H' hL hw hu _ _ g₁ g hg₁ hg
    rw [Iso.trans_hom, asIso_hom, ← Category.assoc, K.vertexIso_comp, e]
    exact hg₁
  · have e := B.hasCommonBend hQ hR hB hQ' hR' H hS' H' hL hu hu _ _ _ g
      (hg' u hu (hu.shrunk hL)) hg
    rw [K.vertexIso_self] at e
    rw [Iso.trans_hom, asIso_hom, show g = _ from (Category.id_comp g).symm.trans e,
      ← Category.assoc, K.vertexIso_comp, K.vertexIso_self]
    exact (Category.id_comp g').symm

end RefinedNotions.SignedNaturality.NeckTheory
