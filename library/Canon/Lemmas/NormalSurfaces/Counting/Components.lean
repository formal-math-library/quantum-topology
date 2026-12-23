/-
The components of a normal surface in partially glued tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Counting.MirrorDouble
import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.GluedLayouts
import Canon.Lemmas.NormalSurface.Gluing.PiecePolygon
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Lemmas.NormalSurface.Skeleton.Numbering
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Components of a normal surface

A surface made of pieces is covered by the closed connected images of its pieces.  Two images
meet only between pieces joined through shared arcs, and pieces that share an arc meet.  So the
connected components are the classes of the pieces.

## Main results

* `NormalSurfaces.exists_pieces_of_matching`: solutions of the matching equations are realised.
* `NormalSurfaces.exists_numberedPieces`: the discs numbered by the pieces.
* `NormalSurfaces.pieceSets_spec`: the cover by pieces.
* `NormalSurfaces.connectedComponents_eq_iff`: the components are the classes.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}

/-- Admissible solutions on a partial gluing are realised. -/
theorem exists_pieces_of_matching (hc : IsCompatible x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ t a f σ, G.pairing (t, a) = some (f, σ) →
      ∀ b, arcSum x (t, a) b = arcSum x f (σ b)) :
    ∃ S : Set G.space, ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p := by
  obtain ⟨S, hS⟩ := (mirrorDouble G).exists_hasPieceCoordinates_of_solves
    (x := mirrorCoordinates x) (fun f b => by
      obtain ⟨⟨t, s⟩, a⟩ := f
      rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
      · simp [mirrorDouble, mirrorPair_of_none G h, arcSum_mirrorCoordinates]
      · simp [mirrorDouble, mirrorPair_of_some G h, arcSum_mirrorCoordinates, hx t a g σ h b])
    (fun p k l hk hl hne => hc p.1 k l hk hl hne) (fun p => hoct p.1)
  exact ⟨mirrorInclusion G false ⁻¹' S, exists_pieces_of_hasPieceCoordinates G hS⟩

variable {S : Set G.space}
  (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)

include h

/-- **The numbered pieces.**  The discs of the surface can be numbered by the pieces so that in
each face the arcs of a piece are those that `IsPieceArc` gives it, glued arcs having equal
numbers. -/
theorem exists_numberedPieces (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ∃ (D : Piece n → Set (stdSimplex ℝ (Fin 4)))
      (L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))),
      (∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p)) ∧
      (∀ p ∉ allPieces x, D p = ∅) ∧
      (∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q)) ∧
      (∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p) ∧
      (∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a)) ∧
      (∀ (p : Piece n) a, D p ∩ faceSet a =
        ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i) ∧
      ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
        i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i := by
  classical
  have hd2 := hasPieceCoordinates_foldMap_preimage G h
  have hc : IsCompatible x := fun t =>
    hd2.isCompatible (mirrorDouble G) (fun p => hoct p.1) (t, false)
  have hnum : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        (⋃ p, D p) = {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} ∧
        ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
          layoutUnion (fun b => arcSum x (t, a) b) L =
            {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} ∩ faceSet a ∧
          ∀ p : Σ k : Fin 10, Fin (x (t, k)), D p ∩ faceSet a =
            ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := fun t => by
    obtain ⟨D, hD, hd, hpart⟩ := h t
    rw [hpart]
    exact exists_layered_numbering hc t (hoct t) D hD hd
  choose D hD hd hU L hL hLU hLp using hnum
  let P : Piece n → Set (stdSimplex ℝ (Fin 4)) := fun p =>
    if hp : p.2.2 < x (p.1, p.2.1) then D p.1 ⟨p.2.1, ⟨p.2.2, hp⟩⟩ else ∅
  have hglue : ∀ (t : Fin n) (a : Fin 4) f σ, G.pairing (t, a) = some (f, σ) →
      ∀ b i (y : stdSimplex ℝ (Fin 4)), i < arcSum x (t, a) b → y ∈ L t a b i →
      relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i := by
    intro t a f σ hf b i y hi hy
    have e1 : (mirrorDouble G).partner ((t, false), a) = ((f.1, false), f.2) := by
      simp [mirrorDouble, mirrorPair_of_some G hf]
    have e2 : (mirrorDouble G).vertexMap ((t, false), a) = σ := by
      simp [mirrorDouble, mirrorPair_of_some G hf]
    have := hd2.mem_glued_layout (t := (t, false)) (a := a) (L := L t a) (L' := L f.1 f.2)
      (hL t a) (hLU t a) (by rw [e1]; exact hL f.1 f.2) (by rw [e1]; exact hLU f.1 f.2)
      (b := b) (i := i) hi (w := y) hy
    rwa [e2] at this
  refine ⟨P, L, ?_, ?_, ?_, ?_, hL, ?_, hglue⟩
  · rintro ⟨t, k, j⟩ hp
    rw [show P (t, k, j) = _ from dif_pos (mem_allPieces.1 hp)]
    exact hD t ⟨k, ⟨j, mem_allPieces.1 hp⟩⟩
  · exact fun p hp => dif_neg fun h' => hp (mem_allPieces.2 h')
  · rintro ⟨t, k, j⟩ ⟨t', k', j'⟩ (rfl : t = t') hne
    by_cases hj : j < x (t, k)
    · by_cases hj' : j' < x (t, k')
      · rw [show P (t, k, j) = _ from dif_pos hj, show P (t, k', j') = _ from dif_pos hj']
        exact hd t fun e => hne (congrArg (fun p : Σ k : Fin 10, Fin (x (t, k)) =>
          (t, p.1, (p.2 : ℕ))) e)
      · rw [show P (t, k', j') = ∅ from dif_neg hj']
        exact disjoint_empty _
    · rw [show P (t, k, j) = ∅ from dif_neg hj]
      exact empty_disjoint _
  · intro t y
    constructor
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.1 ((hU t).superset hy)
      exact ⟨(t, p.1, (p.2 : ℕ)), rfl, by rwa [show P (t, p.1, (p.2 : ℕ)) = _ from dif_pos p.2.2]⟩
    · rintro ⟨⟨t', k, j⟩, rfl, hy⟩
      by_cases hj : j < x (t', k)
      · rw [show P (t', k, j) = _ from dif_pos hj] at hy
        exact (hU t').subset (mem_iUnion.2 ⟨_, hy⟩)
      · rw [show P (t', k, j) = ∅ from dif_neg hj] at hy
        exact hy.elim
  · rintro ⟨t, k, j⟩ a
    by_cases hj : j < x (t, k)
    · rw [show P (t, k, j) = _ from dif_pos hj]
      exact hLp t a ⟨k, ⟨j, hj⟩⟩
    · rw [show P (t, k, j) = ∅ from dif_neg hj, empty_inter]
      exact (iUnion_eq_empty.2 fun b => iUnion_eq_empty.2 fun i => iUnion_eq_empty.2
        fun hp => absurd hp.1 hj).symm

section Numbered

variable {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)

include hLp in
omit h in
/-- A point of a piece in a face lies on one of the numbered arcs of the piece. -/
theorem exists_arc_of_mem {p : Piece n} {a : Fin 4} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p)
    (ha : y ∈ faceSet a) :
    ∃ b i, b ≠ a ∧ IsPieceArc x p a b i ∧ y ∈ L p.1 a b i := by
  obtain ⟨b, hb⟩ := mem_iUnion.1 ((hLp p a).subset ⟨hy, ha⟩)
  obtain ⟨i, hb⟩ := mem_iUnion.1 hb
  obtain ⟨hp, hyL⟩ := mem_iUnion.1 hb
  exact ⟨b, i, (ne_of_arcNumber hp.2.1).symm, hp, hyL⟩

include hd hU hL hLp hglue in
/-- Pieces with points of one image lie in one component. -/
theorem sameComponent_of_mk_eq {p q : Piece n} {y y' : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p)
    (hy' : y' ∈ D q) (he : Quot.mk G.Glued ⟨p.1, y⟩ = Quot.mk G.Glued ⟨q.1, y'⟩) :
    SameComponent G x p q := by
  have hd2 := hasPieceCoordinates_foldMap_preimage G h
  have key : ∀ u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued u v →
      Quot.mk G.Glued u ∈ S → ∀ p : Piece n, p.1 = u.1 → u.2 ∈ D p →
      ∀ q : Piece n, q.1 = v.1 → v.2 ∈ D q → SameComponent G x p q := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      intro _ p hpt hp q hqt hq
      obtain ⟨t, y⟩ := u
      obtain ⟨t', y'⟩ := v
      obtain rfl : p.1 = t := hpt
      obtain rfl : q.1 = t' := hqt
      obtain ⟨a, f, σ, hf, hy, ht, hyy'⟩ := huv
      replace ht : f.1 = q.1 := ht
      obtain ⟨b, i, hba, hp', hyL⟩ := exists_arc_of_mem hLp hp hy
      have hy' := hglue p.1 a f σ hf b i y hp'.lt_arcSum hyL
      have e : relabelPoint σ⁻¹ y = y' := by
        ext c
        obtain ⟨c, rfl⟩ := σ.surjective c
        simpa using (hyy' c).symm
      rw [e, ht] at hy'
      have hyf : y' ∈ faceSet f.2 := by
        show (y' : Fin 4 → ℝ) f.2 = 0
        rw [← G.pairing_opposite _ _ _ hf, hyy']
        exact hy
      obtain ⟨b', i', -, hq', hyL'⟩ := exists_arc_of_mem hLp hq hyf
      have hlt : i < arcSum x (q.1, f.2) (σ b) := by
        have := (arcSum_eq_of_hasPieceCoordinates (mirrorDouble G) hd2 ((p.1, false), a) b)
        simp only [mirrorDouble, mirrorPair_of_some G hf, arcSum_mirrorCoordinates, ht] at this
        exact hp'.lt_arcSum.trans_eq this
      obtain ⟨rfl, rfl⟩ : b' = σ b ∧ i' = i := by
        by_contra hne
        exact Set.disjoint_left.1 ((hL _ _).disjoint b' i' hq'.lt_arcSum _ i hlt
          fun e' => hne (Prod.mk.inj e')) hyL' hy'
      exact .rel _ _ ⟨a, b, i', f, σ, hf, hba, hp', ht.symm, hq'⟩
    | refl u =>
      intro _ p hpt hp q hqt hq
      obtain rfl : p = q := by
        by_contra hne
        exact Set.disjoint_left.1 (hd p q (hpt.trans hqt.symm) hne) hp hq
      exact .refl _
    | symm u v huv ih =>
      intro hu p hpt hp q hqt hq
      exact .symm _ _ (ih ((Quot.eqvGen_sound huv).symm ▸ hu) q hqt hq p hpt hp)
    | trans u v w huv _ ih₁ ih₂ =>
      intro hu p hpt hp q hqt hq
      have hv : Quot.mk G.Glued v ∈ S := Quot.eqvGen_sound huv ▸ hu
      obtain ⟨r, hrt, hr⟩ := (hU v.1 v.2).1 hv
      exact .trans _ _ _ (ih₁ hu p hpt hp r hrt hr) (ih₂ hv r hrt hr q hqt hq)
  exact key ⟨p.1, y⟩ ⟨q.1, y'⟩ (Quot.eqvGen_exact he) ((hU _ _).2 ⟨p, rfl, hy⟩) p rfl hy q rfl hy'

include hLp hglue hL in
omit h in
/-- Pieces that share an arc have points of one image inside the face. -/
theorem exists_mk_eq_of_sharesArc {p q : Piece n} {a b : Fin 4} {i : ℕ}
    (hs : SharesArc G x p q a b i) : ∃ y y', y ∈ D p ∧ y' ∈ D q ∧
      (∀ c, (y : Fin 4 → ℝ) c = 0 ↔ c = a) ∧
      Quot.mk G.Glued ⟨p.1, y⟩ = Quot.mk G.Glued ⟨q.1, y'⟩ := by
  obtain ⟨f, σ, hf, -, hp, hqt, hq⟩ := hs
  obtain ⟨w, hwL, hw0⟩ := ((hL p.1 a).isCornerArc b i hp.lt_arcSum).exists_open_point
  have hwa : (w : Fin 4 → ℝ) a = 0 := (hw0 a).2 rfl
  refine ⟨w, relabelPoint σ⁻¹ w, ((hLp p a).superset
    (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hp, hwL⟩⟩⟩)).1, ?_, hw0, ?_⟩
  · refine ((hLp q f.2).superset
      (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hq, ?_⟩⟩⟩)).1
    rw [hqt]
    exact hglue p.1 a f σ hf b i w hp.lt_arcSum hwL
  · rw [hqt]
    exact Quot.sound ⟨a, f, σ, hf, hwa, rfl, fun c => by simp⟩

include hd hU hL hLp hglue in
/-- **The images of numbered pieces.**  They are closed and connected and cover the surface,
pieces that share an arc have images that meet, and images that meet belong to pieces of one
class. -/
theorem pieceSets_spec (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
    (hemp : ∀ p ∉ allPieces x, D p = ∅) :
    let A : Piece n → Set S := fun p =>
      Subtype.val ⁻¹' ((fun y => Quot.mk G.Glued ⟨p.1, y⟩) '' D p)
    (∀ p ∈ allPieces x, IsClosed (A p) ∧ IsConnected (A p)) ∧
      (∀ z, ∃ p ∈ allPieces x, z ∈ A p) ∧
      (∀ p q, Adjacent G x p q → (A p ∩ A q).Nonempty) ∧
      ∀ p q, (A p ∩ A q).Nonempty → SameComponent G x p q := by
  intro A
  have hsub : ∀ p, (fun y => Quot.mk G.Glued ⟨p.1, y⟩) '' D p ⊆ S := by
    rintro p - ⟨y, hy, rfl⟩
    exact (hU p.1 y).2 ⟨p, rfl, hy⟩
  refine ⟨fun p hp => ?_, fun z => ?_, ?_, ?_⟩
  · obtain ⟨φ, face, hpoly⟩ := exists_piece_polygon (hD p hp)
    have := t2Space_space G
    set B := (fun y => Quot.mk G.Glued ⟨p.1, y⟩) '' D p
    have hB : IsCompact B ∧ IsConnected B := by
      have hball : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).isConnected ⟨0, by simp⟩
      have hcont : ContinuousOn (fun z => Quot.mk G.Glued ⟨p.1, φ z⟩)
          (Metric.closedBall (0 : ℂ) 1) :=
        continuous_quot_mk.comp_continuousOn
          ((continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4))
            (i := p.1)).comp_continuousOn hpoly.continuousOn)
      have hBe : B = (fun z => Quot.mk G.Glued ⟨p.1, φ z⟩) '' Metric.closedBall (0 : ℂ) 1 := by
        simp only [B, ← hpoly.image_eq, image_image]
      rw [hBe]
      exact ⟨(isCompact_closedBall _ _).image_of_continuousOn hcont,
        hball.image _ hcont⟩
    refine ⟨(@IsCompact.isClosed G.space _ this B hB.1).preimage continuous_subtype_val, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hB.2.nonempty
      exact ⟨⟨z, hsub _ hz⟩, hz⟩
    · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      exact ((Subtype.image_preimage_coe S B).trans (inter_eq_right.2 (hsub _))).symm ▸
        hB.2.isPreconnected
  · obtain ⟨⟨t, y⟩, hy⟩ := Quot.exists_rep z.1
    obtain ⟨p, rfl, hp⟩ := (hU t y).1 (hy ▸ z.2)
    refine ⟨p, ?_, y, hp, hy⟩
    by_contra hp'
    rw [hemp p hp'] at hp
    exact hp
  · rintro p q ⟨a, b, i, hs⟩
    obtain ⟨y, y', hy, hy', -, he⟩ := exists_mk_eq_of_sharesArc hL hLp hglue hs
    exact ⟨⟨_, (hU _ y).2 ⟨p, rfl, hy⟩⟩, ⟨y, hy, rfl⟩, ⟨y', hy', he.symm⟩⟩
  · rintro p q ⟨z, ⟨y, hy, hyz⟩, ⟨y', hy', hyz'⟩⟩
    exact sameComponent_of_mk_eq h hd hU hL hLp hglue hy hy' (hyz.trans hyz'.symm)

end Numbered

omit h in
/-- A point of the image of `p` has the union of the images of the class of `p` as its
component, for any family with the properties in `pieceSets_spec`. -/
theorem connectedComponent_eq_iUnion {A : Piece n → Set S}
    (hA : ∀ p ∈ allPieces x, IsClosed (A p) ∧ IsConnected (A p))
    (hcov : ∀ z, ∃ p ∈ allPieces x, z ∈ A p)
    (hadj : ∀ p q, Adjacent G x p q → (A p ∩ A q).Nonempty)
    (hmeet : ∀ p q, (A p ∩ A q).Nonempty → SameComponent G x p q)
    {p : Piece n} (hp : p ∈ allPieces x) {z : S} (hz : z ∈ A p) :
    connectedComponent z = ⋃ q ∈ allPieces x, ⋃ (_ : SameComponent G x p q), A q := by
  classical
  set U := ⋃ q ∈ allPieces x, ⋃ (_ : SameComponent G x p q), A q
  have hzU : z ∈ U := mem_iUnion₂.2 ⟨p, hp, mem_iUnion.2 ⟨.refl _, hz⟩⟩
  refine subset_antisymm ?_ ?_
  · have hclopen : IsClopen U := by
      refine ⟨(allPieces x).finite_toSet.isClosed_biUnion fun q hq =>
        isClosed_iUnion_of_finite fun _ => (hA q hq).1, ?_⟩
      have : Uᶜ = ⋃ q ∈ allPieces x, ⋃ (_ : ¬ SameComponent G x p q), A q := by
        ext w
        simp only [U, mem_compl_iff, mem_iUnion, not_exists]
        constructor
        · intro hw
          obtain ⟨q, hq, hwq⟩ := hcov w
          exact ⟨q, hq, fun hs => hw q hq hs hwq, hwq⟩
        · rintro ⟨q, hq, hs, hwq⟩ r hr hs' hwr
          exact hs (.trans _ _ _ hs' (hmeet r q ⟨w, hwr, hwq⟩))
      rw [← isClosed_compl_iff, this]
      exact (allPieces x).finite_toSet.isClosed_biUnion fun q hq =>
        isClosed_iUnion_of_finite fun _ => (hA q hq).1
    exact hclopen.connectedComponent_subset hzU
  · have key : ∀ a b, SameComponent G x a b → a ∈ allPieces x → b ∈ allPieces x →
        ∀ u ∈ A a, ∀ v ∈ A b, connectedComponent u = connectedComponent v := by
      have sub : ∀ a ∈ allPieces x, ∀ u ∈ A a, ∀ v ∈ A a,
          connectedComponent u = connectedComponent v := fun a ha u hu v hv =>
        connectedComponent_eq ((hA a ha).2.isPreconnected.subset_connectedComponent hu hv)
      intro a b hab
      have h' : (a = b ∨ (a ∈ allPieces x ∧ b ∈ allPieces x)) ∧
          (a ∈ allPieces x → b ∈ allPieces x →
            ∀ u ∈ A a, ∀ v ∈ A b, connectedComponent u = connectedComponent v) := by
        induction hab with
        | rel a b hab =>
          refine ⟨Or.inr (by obtain ⟨a, b, i, hs⟩ := hab; exact hs.mem), fun ha hb u hu v hv => ?_⟩
          obtain ⟨w, hwa, hwb⟩ := hadj a b hab
          exact (sub a ha u hu w hwa).trans (sub b hb w hwb v hv)
        | refl a => exact ⟨Or.inl rfl, fun ha _ => sub a ha⟩
        | symm a b _ ih =>
          exact ⟨ih.1.imp Eq.symm And.symm, fun ha hb u hu v hv => (ih.2 hb ha v hv u hu).symm⟩
        | trans a b c _ _ ih₁ ih₂ =>
          refine ⟨?_, fun ha hc u hu v hv => ?_⟩
          · rcases ih₁.1 with rfl | h₁
            · exact ih₂.1
            · rcases ih₂.1 with rfl | h₂
              · exact Or.inr h₁
              · exact Or.inr ⟨h₁.1, h₂.2⟩
          · have hb : b ∈ allPieces x := by
              rcases ih₁.1 with rfl | h₁
              exacts [ha, h₁.2]
            obtain ⟨w, hw⟩ := (hA b hb).2.nonempty
            exact (ih₁.2 ha hb u hu w hw).trans (ih₂.2 hb hc w hw v hv)
      exact h'.2
    intro w hw
    obtain ⟨q, hq, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨hs, hwq⟩ := mem_iUnion.1 hw
    exact (key p q hs hp hq z hz w hwq) ▸ mem_connectedComponent

omit h in
/-- Two points lie in one component exactly when their pieces lie in one class. -/
theorem connectedComponents_eq_iff {A : Piece n → Set S}
    (hA : ∀ p ∈ allPieces x, IsClosed (A p) ∧ IsConnected (A p))
    (hcov : ∀ z, ∃ p ∈ allPieces x, z ∈ A p)
    (hadj : ∀ p q, Adjacent G x p q → (A p ∩ A q).Nonempty)
    (hmeet : ∀ p q, (A p ∩ A q).Nonempty → SameComponent G x p q)
    {p q : Piece n} (hp : p ∈ allPieces x) (hq : q ∈ allPieces x) {z w : S} (hz : z ∈ A p)
    (hw : w ∈ A q) : ConnectedComponents.mk w = ConnectedComponents.mk z ↔
      SameComponent G x p q := by
  rw [ConnectedComponents.coe_eq_coe', connectedComponent_eq_iUnion hA hcov hadj hmeet hp hz]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨r, -, hs, hr⟩
    exact .trans _ _ _ hs (hmeet r q ⟨w, hr, hw⟩)
  · exact fun hs => ⟨q, hq, hs, hw⟩

end NormalSurfaces
