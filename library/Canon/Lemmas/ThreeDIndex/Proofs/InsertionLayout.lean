/-
Insertions into the canonical decomposition as layouts of the cells.
-/
import Canon.Lemmas.ThreeDIndex.CellInsertion
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Filled

/-!
# Insertions and layouts

The cells of the canonical decomposition are given by points at infinity or by the sites over
them.  An insertion into the cells corresponds to a layout of the sites when its choices are those
of the layout; then the tetrahedra of the two and their gluings correspond.

## Main definitions

* `SpineCalculus.CellInsertion.Matches`: an insertion with the choices of a layout.

## Main results

* `SpineCalculus.CellInsertion.Matches.glued_iff`: the gluings correspond.
* `SpineCalculus.CellInsertion.Matches.exists_isReading`, `Matches.isMadeOf`: triangulations made of
  the inserted tetrahedra are those read along the layout.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling SpineCalculus.Realisation
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus.CellInsertion

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- The points of a set of sites. -/
def points (A : Finset (CuspSite hS g)) : Finset (OnePoint ℂ) := A.image (cuspPoint hS g)

/-- A tetrahedron of a layout, by its points. -/
def toPiece : Node (CuspSite hS g) → Piece
  | Sum.inl (A, s) => .solid (points A) (points s)
  | Sum.inr (F, j) => .flat (points F) j

/-- The choices of the insertion are those of the layout. -/
structure Matches (I : CellInsertion) (L : Layout (CuspSite hS g)) : Prop where
  simplices : ∀ A, IsCellSet (cuspSites (hΓ := hS) hk h) A →
    I.simplices (points A) = (L.tri A).image points
  below : ∀ F, IsTwoCell (cuspSites (hΓ := hS) hk h) F → I.below (points F) = points (L.below F)
  above : ∀ F, IsTwoCell (cuspSites (hΓ := hS) hk h) F → I.above (points F) = points (L.above F)
  height : ∀ F, IsTwoCell (cuspSites (hΓ := hS) hk h) F → I.height (points F) = L.len F
  stage : ∀ F, IsTwoCell (cuspSites (hΓ := hS) hk h) F → ∀ j ≤ L.len F,
    I.stage (points F) j = (L.stage F j).image points

include h in
/-- Sets of sites with the same points are equal. -/
theorem points_injective : Injective (points (hS := hS) (g := g)) :=
  Finset.image_injective (cuspPoint_injective (hΓ := hS) h)

include h in
/-- Tetrahedra with the same points are equal. -/
theorem toPiece_injective : Injective (toPiece (hS := hS) (g := g)) := by
  have hp := points_injective (hS := hS) h
  rintro (⟨A, s⟩ | ⟨F, j⟩) (⟨A', s'⟩ | ⟨F', j'⟩) e
  · obtain ⟨h1, h2⟩ := Piece.solid.inj e
    rw [hp h1, hp h2]
  · exact Piece.noConfusion e
  · exact Piece.noConfusion e
  · obtain ⟨h1, h2⟩ := Piece.flat.inj e
    rw [hp h1, h2]

/-- The canonical cells consist of the points of the cells of sites. -/
theorem isCanonicalCell_iff (hg : S.IsEqualVolumeSystem g) (P : Finset (OnePoint ℂ)) :
    S.IsCanonicalCell g P ↔
      ∃ A, IsCellSet (cuspSites (hΓ := hS) hk h) A ∧ points A = P := by
  rw [isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg]
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨hx.1.finite_contact.toFinset, ⟨x, hx, by simp⟩, Finset.coe_injective ?_⟩
    rw [points, Finset.coe_image, hx.1.finite_contact.coe_toFinset]
    exact e.symm
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, hA.centre_spec.1,
      Finset.coe_image.trans (congrArg (image (cuspPoint hS g)) hA.centre_spec.2.symm)⟩

/-- The faces consist of the points of the two-dimensional cells of sites. -/
theorem isFace_iff (hg : S.IsEqualVolumeSystem g) (F : Finset (OnePoint ℂ)) :
    IsFace S g F ↔ ∃ F₀, IsTwoCell (cuspSites (hΓ := hS) hk h) F₀ ∧ points F₀ = F := by
  have hinj := cuspPoint_injective (hΓ := hS) h
  simp only [IsFace, isCanonicalCell_iff (hS := hS) h hk hg]
  constructor
  · rintro ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, hne, rfl, h3⟩
    have e : points A ∩ points B = points (A ∩ B) := (Finset.image_inter _ _ hinj).symm
    rw [e, points, Finset.card_image_of_injective _ hinj] at h3
    exact ⟨_, ⟨A, B, hA, hB, fun e' => hne (by rw [e']), rfl, h3⟩, e.symm⟩
  · rintro ⟨_, ⟨A, B, hA, hB, hne, rfl, h3⟩, rfl⟩
    exact ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, fun e => hne (points_injective h e),
      (Finset.image_inter _ _ hinj).symm, by rwa [points, Finset.card_image_of_injective _ hinj]⟩

namespace Matches

variable {h hk} {I : CellInsertion} {L : Layout (CuspSite hS g)} (Q : Matches h hk I L)
  (hL : IsLayout (cuspSites (hΓ := hS) hk h) L) (hg : S.IsEqualVolumeSystem g)

include Q hg

/-- The inserted tetrahedra are those of the layout. -/
theorem isPiece_iff (w : Piece) :
    I.IsPiece S g w ↔ ∃ u, L.IsTet (cuspSites (hΓ := hS) hk h) u ∧ toPiece u = w := by
  constructor
  · intro hw
    cases w with
    | solid P s =>
      obtain ⟨hP, hs⟩ := hw
      obtain ⟨A, hA, rfl⟩ := (isCanonicalCell_iff (hS := hS) h hk hg _).1 hP
      rw [Q.simplices A hA] at hs
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Sum.inl (A, s), ⟨hA, hs'⟩, rfl⟩
    | flat F j =>
      obtain ⟨hF, hj⟩ := hw
      obtain ⟨F, hF', rfl⟩ := (isFace_iff (hS := hS) h hk hg _).1 hF
      exact ⟨Sum.inr (F, j), ⟨hF', Q.height F hF' ▸ hj⟩, rfl⟩
  · rintro ⟨⟨A, s⟩ | ⟨F, j⟩, ⟨h1, h2⟩, rfl⟩
    · exact ⟨(isCanonicalCell_iff (hS := hS) h hk hg _).2 ⟨A, h1, rfl⟩,
        Q.simplices A h1 ▸ Finset.mem_image_of_mem _ h2⟩
    · exact ⟨(isFace_iff (hS := hS) h hk hg _).2 ⟨F, h1, rfl⟩, (Q.height F h1).symm ▸ h2⟩

omit hg

variable {F : Finset (CuspSite hS g)} (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F)

include hL hF

/-- The tetrahedra under the triangulations of a face are the carriers. -/
theorem isUnder_iff {j : ℕ} (hj : j ≤ L.len F) {t' : Finset (OnePoint ℂ)} {w : Piece} :
    I.IsUnder (points F) j t' w ↔
      ∃ t u, points t = t' ∧ toPiece u = w ∧ t ∈ L.stage F j ∧ L.IsCarrier F j t u := by
  have hp := points_injective (hS := hS) h
  have hseq := hL.isFlipSequence hF
  have hmem : ∀ {i t}, i ≤ L.len F → (points t ∈ I.stage (points F) i ↔ t ∈ L.stage F i) :=
    fun {i t} hi => by rw [Q.stage F hF i hi, hp.mem_finset_image]
  constructor
  · intro hu
    induction hu with
    | @base t' s' ht hs hts =>
      rw [Q.stage F hF 0 hj] at ht
      rw [Q.below F hF, Q.simplices _ (hL.cells F hF).1] at hs
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
      have hsub := (Finset.image_subset_image_iff (cuspPoint_injective (hΓ := hS) h)).1 hts
      obtain ⟨h1, h2⟩ := (hL.mem_stage_zero hF (t := t) (u := Sum.inl (L.below F, s))).2
        ⟨s, hs', hsub, (hL.isTriangulation F hF 0 hj).subset t ht', hL.card_of_mem_stage hF hj ht',
          rfl⟩
      exact ⟨t, _, rfl, by rw [Q.below F hF]; rfl, h1, h2⟩
    | @keep j t' w hu ht ih =>
      obtain ⟨t, u, rfl, rfl, h1, h2⟩ := ih (by omega)
      have h3 := (hmem hj).1 ht
      refine ⟨t, u, rfl, rfl, h3, ((hL.carrier_succ hF hj).2 (.inl ⟨h1, fun hold => ?_, h2⟩)).2⟩
      rcases (hL.mem_stage_succ hF hj).1 h3 with h4 | h4
      · exact h4.2 hold
      · exact (hseq.mem_newPair hj h4).2 h1
    | @add j t' ht hnt =>
      rw [Q.stage F hF _ hj] at ht
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
      have hn : t ∉ L.stage F j := fun h' => hnt ((hmem (by omega)).2 h')
      refine ⟨t, Sum.inr (F, j), rfl, rfl, (hL.carrier_succ hF hj).2 (.inr ⟨?_, rfl⟩)⟩
      exact ((hL.mem_stage_succ hF hj).1 ht').resolve_left fun h' => hn h'.1
  · rintro ⟨t, u, rfl, rfl, ht, hu⟩
    induction j generalizing u with
    | zero =>
      obtain ⟨s, hs, hts, -, -, rfl⟩ := (hL.mem_stage_zero hF).1 ⟨ht, hu⟩
      have := IsUnder.base (I := I) (F := points F) ((hmem hj).2 ht) (s := points s) (by
        rw [Q.below F hF, Q.simplices _ (hL.cells F hF).1]
        exact Finset.mem_image_of_mem _ hs) (Finset.image_subset_image hts)
      rwa [Q.below F hF] at this
    | succ j ih =>
      rcases (hL.carrier_succ hF hj).1 ⟨ht, hu⟩ with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
      · exact .keep (ih (by omega) u h1 h3) ((hmem hj).2 ht)
      · exact .add ((hmem hj).2 ht) fun h' => (hseq.mem_newPair hj h1).2 ((hmem (by omega)).1 h')

omit hF

/-- The tetrahedra have the points of their sites as vertices. -/
theorem vertices_toPiece {u : Node (CuspSite hS g)}
    (hu : L.IsTet (cuspSites (hΓ := hS) hk h) u) :
    I.vertices (toPiece u) = points (L.verts u) := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · rfl
  · obtain ⟨hF, hj⟩ := hu
    have hb := (hL.isFlip F hF j hj).biUnion_sdiff
    show (I.stage (points F) j \ I.stage (points F) (j + 1)).biUnion id = points (quadSet _)
    rw [Q.stage F hF j hj.le, Q.stage F hF (j + 1) hj,
      ← Finset.image_sdiff _ _ (points_injective (hS := hS) h), ← hb]
    ext q
    simp only [points, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hq⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨i, ⟨t, ht, hi⟩, rfl⟩
    · rintro ⟨i, ⟨t, ht, hi⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, Finset.mem_image_of_mem _ hi⟩

include hg

/-- **The gluings of the inserted tetrahedra are those of the layout.** -/
theorem glued_iff {w w' : Piece} {t' : Finset (OnePoint ℂ)} :
    I.Glued S g w w' t' ↔ ∃ u u' t, toPiece u = w ∧ toPiece u' = w' ∧ points t = t' ∧
      L.Glued (cuspSites (hΓ := hS) hk h) u u' t := by
  have hinj := cuspPoint_injective (hΓ := hS) h
  have hp := points_injective (hS := hS) h
  have hcell := isCanonicalCell_iff (hS := hS) h hk hg
  have hface := isFace_iff (hS := hS) h hk hg
  constructor
  · intro hG
    cases hG with
    | inside hP hs hs' hne h3 =>
      obtain ⟨A, hA, rfl⟩ := (hcell _).1 hP
      rw [Q.simplices A hA] at hs hs'
      obtain ⟨s, h1, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨s', h2, rfl⟩ := Finset.mem_image.1 hs'
      have e : points s ∩ points s' = points (s ∩ s') := (Finset.image_inter _ _ hinj).symm
      rw [e, points, Finset.card_image_of_injective _ hinj] at h3
      exact ⟨_, _, _, rfl, rfl, e.symm, .inner hA h1 h2 (fun e' => hne (by rw [e'])) rfl h3⟩
    | @flip F _ j _ hF hj hu ht =>
      obtain ⟨F, hF', rfl⟩ := (hface _).1 hF
      rw [Q.height F hF'] at hj
      obtain ⟨t, u, rfl, rfl, h1, h2⟩ := (Q.isUnder_iff hL hF' hj.le).1 hu
      refine ⟨u, Sum.inr (F, j), t, rfl, rfl, rfl, .lay hF' hj (by_contra fun ho => ht ?_) h2⟩
      rw [Q.stage F hF' _ hj, hp.mem_finset_image]
      exact (hL.mem_stage_succ hF' hj).2 (.inl ⟨h1, ho⟩)
    | @top F _ s _ hF hu hs hts =>
      obtain ⟨F, hF', rfl⟩ := (hface _).1 hF
      rw [Q.height F hF'] at hu
      obtain ⟨t, u, rfl, rfl, h1, h2⟩ := (Q.isUnder_iff hL hF' le_rfl).1 hu
      rw [Q.above F hF', Q.simplices _ (hL.cells F hF').2.1] at hs
      obtain ⟨s, h3, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨u, Sum.inl (L.above F, s), t, rfl, by rw [Q.above F hF']; rfl, rfl,
        .cap hF' h1 h2 h3 ((Finset.image_subset_image_iff hinj).1 hts)⟩
  · rintro ⟨u, u', t, rfl, rfl, rfl, hG⟩
    cases hG with
    | @inner A s s' _ hA hs hs' hne hi h3 =>
      have e : points s ∩ points s' = points t := hi ▸ (Finset.image_inter _ _ hinj).symm
      have := Glued.inside (S := S) (g := g) (I := I) (s := points s) (s' := points s')
        ((hcell _).2 ⟨A, hA, rfl⟩) (Q.simplices A hA ▸ Finset.mem_image_of_mem _ hs)
        (Q.simplices A hA ▸ Finset.mem_image_of_mem _ hs') (fun e' => hne (hp e'))
        (by rwa [e, points, Finset.card_image_of_injective _ hinj])
      rwa [e] at this
    | @lay F _ j _ hF hj ht hu =>
      have h1 := (hL.isFlip F hF j hj).old_subset ht
      refine .flip ((hface _).2 ⟨F, hF, rfl⟩) ((Q.height F hF).symm ▸ hj)
        ((Q.isUnder_iff hL hF hj.le).2 ⟨t, u, rfl, rfl, h1, hu⟩) fun h2 => ?_
      rw [Q.stage F hF _ hj, hp.mem_finset_image] at h2
      rcases (hL.mem_stage_succ hF hj).1 h2 with h3 | h3
      · exact h3.2 ht
      · exact ((hL.isFlipSequence hF).mem_newPair hj h3).2 h1
    | @cap F _ s _ hF ht hu hs hts =>
      have := Glued.top (S := S) (g := g) (I := I) (t := points t) (s := points s)
        (u := toPiece u) ((hface _).2 ⟨F, hF, rfl⟩) ((Q.height F hF).symm ▸
          (Q.isUnder_iff hL hF le_rfl).2 ⟨t, u, rfl, rfl, ht, hu⟩) (by
          rw [Q.above F hF, Q.simplices _ (hL.cells F hF).2.1]
          exact Finset.mem_image_of_mem _ hs) (Finset.image_subset_image hts)
      rwa [Q.above F hF] at this

end Matches

/-- A moved tetrahedron has the moved points. -/
theorem toPiece_moveNode {γ : S.Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1)
    (u : Node (CuspSite hS g)) :
    toPiece (moveNode γ u) = (toPiece u).map (moebiusAtInfinity A) := by
  have hp : ∀ B : Finset (CuspSite hS g),
      points (B.image (γ • ·)) = (points B).image (moebiusAtInfinity A) := fun B => by
    rw [points, points, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ => cuspPoint_smul hA i
  rcases u with ⟨B, s⟩ | ⟨F, j⟩
  · exact congrArg₂ Piece.solid (hp B) (hp s)
  · exact congrArg (Piece.flat · j) (hp F)

namespace Matches

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M}
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {I : CellInsertion} {L : Layout (CuspSite hS g)} (Q : Matches h hk I L)
  (hL : IsLayout (cuspSites (hΓ := hS) hk h) L) (hg : S.IsEqualVolumeSystem g)
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

include Q hL hg

/-- A triangulation made of the inserted tetrahedra is read along the layout. -/
theorem exists_isReading {piece : T.Lift S → Piece} (P : I.IsMadeOf g v piece) :
    ∃ node, IsReading h hk L v node := by
  have hinj := toPiece_injective (hS := hS) h
  choose node hnode hpiece using fun x =>
    (Q.isPiece_iff hg (piece x)).1 (P.bijOn.mapsTo (mem_univ x))
  refine ⟨node, P.hasIdealVertices, ⟨fun x _ => hnode x, fun x _ y _ e => ?_, fun u hu => ?_⟩,
    fun x => ?_, fun x A s e => P.isPositive x (points A) (points s) (by rw [← hpiece x, e]; rfl),
    fun p t ht => ?_⟩
  · exact P.bijOn.injOn (mem_univ x) (mem_univ y) (by rw [← hpiece x, ← hpiece y, e])
  · obtain ⟨x, -, hx⟩ := P.bijOn.surjOn ((Q.isPiece_iff hg (toPiece u)).2 ⟨u, hu, rfl⟩)
    exact ⟨x, mem_univ x, hinj ((hpiece x).trans hx)⟩
  · rw [P.range_eq, ← hpiece, Q.vertices_toPiece hL (hnode x), points, Finset.coe_image]
  · have hG : IsGluedSide v p (nextSide p) := ⟨isGlued_neighbourLift p.1 p.2, rfl,
      (sideVertices_nextSide P.hasIdealVertices p).symm⟩
    have key : ∀ {x y}, I.Glued S g (piece x) (piece y) (points t) →
        L.Glued (cuspSites (hΓ := hS) hk h) (node x) (node y) t := fun {x y} h' => by
      obtain ⟨u, u', t', h1, h2, h3, h4⟩ := (Q.glued_iff hL hg).1 h'
      rwa [hinj (h1.trans (hpiece x).symm), hinj (h2.trans (hpiece y).symm),
        points_injective h h3] at h4
    exact (P.glued p _ hG (points t) (by rw [← ht, points, Finset.coe_image])).imp key key

/-- A triangulation read along the layout, compatibly with the deck transformations, is made of the
inserted tetrahedra. -/
theorem isMadeOf {node : T.Lift S → Node (CuspSite hS g)} (N : IsReading h hk L v node)
    (hmove : ∀ (γ : S.Γ) x, node (SpineCalculus.Lift.smul γ x) = moveNode γ (node x)) :
    I.IsMadeOf g v (toPiece ∘ node) := by
  have hinj := toPiece_injective (hS := hS) h
  refine ⟨N.hasIdealVertices, ⟨fun x _ => ?_, (hinj.comp N.node_injective).injOn, fun w hw => ?_⟩,
    fun x => ?_, fun x P s e => ?_, fun s s' hG t ht => ?_, fun A hA x y hxy hmap => ?_⟩
  · exact (Q.isPiece_iff hg _).2 ⟨_, N.isTet_node x, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (Q.isPiece_iff hg w).1 hw
    obtain ⟨x, rfl⟩ := N.exists_node_eq hu
    exact ⟨x, mem_univ x, rfl⟩
  · rw [N.range_v, comp_apply, Q.vertices_toPiece hL (N.isTet_node x), points, Finset.coe_image]
  · rcases hx : node x with ⟨B, t⟩ | ⟨F, j⟩
    · exact N.isPositive x B t hx
    · rw [comp_apply, hx] at e
      exact Piece.noConfusion e
  · obtain rfl : nextSide s = s' := nextSide_eq hG.1 hG.2.1
    have e : points (N.triangle s) = t := Finset.coe_injective (by
      rw [points, Finset.coe_image, N.image_triangle hL, ht])
    exact (N.mate_nextSide hL s).imp (fun h' => (Q.glued_iff hL hg).2 ⟨_, _, _, rfl, rfl, e, h'⟩)
      fun h' => (Q.glued_iff hL hg).2 ⟨_, _, _, rfl, rfl, e, h'⟩
  · have e : y = SpineCalculus.Lift.smul ⟨moebius A, hA⟩ x := lift_ext hxy centre (hmap centre)
    rw [comp_apply, e, hmove, toPiece_moveNode rfl]
    rfl

end Matches

end SpineCalculus.CellInsertion

end
