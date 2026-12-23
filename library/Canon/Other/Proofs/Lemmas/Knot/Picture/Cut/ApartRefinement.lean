import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedCoarsePicture
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CoarseOuterPicture
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RefinedColumnCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KeptCutMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarColumn

/-!
# The cuts of a column apart from the disc of an outer picture refine the picture

A column has its disc among the holes of an outer picture, the other holes being crossings, and a
motion of it keeps the first disc. Then the pair of cuts of the column refines the picture and its
carried copy hole by hole, and away from the hole of the column the pieces are cut alike at the two
times, the code over the first disc staying.

## Main results

* `Link.RefinesHole.isDirected`;
* `OuterPicture.exists_refines_apart`, `OuterPicture.bijective_index_apart`;
* `OuterPicture.exists_parts_apart`.
-/

noncomputable section

open Set Function

namespace Canon

open BarNatan

/-- The arc diagram of a refined hole runs as the pictures at its points. -/
theorem Link.RefinesHole.isDirected {L : Link} {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}
    {q : ℕ} {k : Fin q → ℕ} {E : ArcCode k m} {H' : Fin q → PictureHole}
    {e' : ∀ j, Fin (k j) → PictureEnd}
    {circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.RefinesHole H e H' e' circ E.arc) :
    E.IsDirected (fun j o => !(e' j o).2) fun o => !(e o).2 := by
  rcases h with ⟨c, r, -, hp⟩ | ⟨hk, -⟩
  · exact hp.isDirected
  have hout : ∀ j o, E.arc (.inl ⟨j, o⟩) = .inr (Fin.cast (hk.card_eq j) o) := hk.arc_eq
  intro z
  rcases z with ⟨j, o⟩ | o
  · rw [hout]
    simp [hk.end_eq j o]
  · obtain ⟨o', rfl⟩ : ∃ o', Fin.cast (hk.card_eq (Fin.cast hk.eq_one.symm 0)) o' = o :=
      ⟨Fin.cast (hk.card_eq _).symm o, by simp⟩
    rw [← hout, E.arc_arc, hout]
    simp [hk.end_eq _ o']

/-- A cut with unchanged pieces cuts the carried code, its circles renumbered. -/
private theorem exists_carried_cut {q m : ℕ} {k' : Fin q → ℕ} {E : ArcCode k' m}
    {T : VirtualTangleDiagram m} {S S' : ∀ j, VirtualTangleDiagram (k' j)} (h : S = S')
    (c : Cut E S T) (c₀ : Cut E S' T) (φ : ℝ × ℝ → ℝ × ℝ)
    (point : Fin T.numCrossings → ℝ × ℝ)
    (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (p : ∀ j, Fin (S j).numCrossings → ℝ × ℝ) (p' : ∀ j, Fin (S' j).numCrossings → ℝ × ℝ)
    (hp : ∀ j x, point (c.crossing ⟨j, x⟩) = p j x) (hp' : ∀ j x x', p' j x' = φ (p j x)) :
    ∃ (τ : Fin T.numFreeCircles ≃ Fin T.numFreeCircles) (c' : Cut E S' T), HEq c c' ∧
      (∀ j x, φ (point (c'.crossing ⟨j, x⟩)) = p' j x) ∧
        ∀ z, circle (τ (c'.circle z)) = circle (c₀.circle z) := by
  subst h
  exact ⟨c.circle.symm.trans c₀.circle, c, HEq.rfl,
    fun j x => (congrArg φ (hp j x)).trans (hp' j x x).symm, fun z => by simp⟩

namespace OuterPicture

variable {n : ℕ} {C : OuterPicture n} {c x : ℝ × ℝ} {r r' ρ s t : ℝ} {X Y : DrawnDiagram}
  {φ : ℝ × ℝ → ℝ × ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

section Apart

variable (hfit₁ : C.Fits X.link c r ρ)
  (hdiscX : ∀ i u, X.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
  (hcol : T.IsColumn x r' s t) (hX : T.IsSliceAt s X.link)
  (hY : T.IsSliceAt t Y.link) (M : T.ColumnMotion x r' (0, 0) ρ s t)
  (hkeep : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
    (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
    ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
      ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u))
  (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc s t →
    ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
    ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
      (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
  {i₀ : Fin C.numHoles} (hi₀ : C.place i₀ = .disc x r')
  (hcr : ∀ i, i ≠ i₀ → ∃ Q, C.place i = .crossing Q)
  (hφ : ∀ i, (C.place i).map M.planeMap = (C.place i).map φ)
  (hψrim : ∀ j, M.spaceMap (C.rim j).1 = ψ (C.rim j).1)
  (hψends : ∀ i j, M.spaceMap (C.ends i j).1 = ψ (C.ends i j).1)
  (F : ∀ i, Y.link.HoleFilling ((C.moved φ ψ).place i) ((C.moved φ ψ).ends i))
  (K : T.ColumnCut x r' s t X.drawing Y.drawing) (hm : K.numEnds K.discHole = C.size i₀)
  (he : ∀ j, C.ends i₀ (Fin.cast hm j) = K.hole K.discHole j)

include hψrim hψends in
/-- The carried lists are those of the carried picture. -/
theorem lists_carried (i : Fin (C.numHoles + 1)) :
    (fun j => Prod.map M.spaceMap id (C.lists i j)) = ((C.moved φ ψ).withFillings F).lists i := by
  cases i using Fin.cases with
  | zero => exact funext fun j => Prod.ext (hψrim j) rfl
  | succ i => exact funext fun j => Prod.ext (hψends i j) rfl

include hφ in
private theorem holes_carried (i : Fin (C.numHoles + 1)) :
    (C.holes c r i).map M.planeMap = ((C.moved φ ψ).withFillings F).holes c r i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact hφ i

include hcol hX in
/-- A motion does to the pair of cuts what their own does. -/
theorem column_data :
    (∀ z, (K.region.hole z).map M.planeMap = (K.region.hole z).map K.motion.planeMap) ∧
      (∀ z o, M.spaceMap (K.hole z o).1 = K.motion.spaceMap (K.hole z o).1) ∧
      ∀ q, M.spaceMap '' K.circle q = K.motion.spaceMap '' K.circle q := by
  obtain ⟨hP, hE, hCK⟩ :=
    K.moved M hcol hX le_rfl hcol.lt.le le_rfl hcol.generic_start hX X.drawing
  simp only [LinkCobordism.ColumnMotion.planeAt_start, LinkCobordism.ColumnMotion.planeAt_end,
    LinkCobordism.ColumnMotion.spaceAt_start, LinkCobordism.ColumnMotion.spaceAt_end,
    LinkCobordism.ColumnCut.circleAt, id_eq, image_id'] at hP hE hCK
  refine ⟨fun z => ?_, hE, hCK⟩
  induction z using Fin.addCases with
  | left z =>
    obtain rfl := Subsingleton.elim z 0
    rw [K.region_hole_disc]
    rfl
  | right y =>
    rw [K.region_hole_outside]
    exact congrArg PictureHole.crossing (hP y)

/-- The first hole of a pair of cuts is the disc, the others are crossings off it. -/
theorem region_hole_kind (z : Fin (1 + K.numOutside)) :
    z = K.discHole ∧ K.region.hole z = .disc x r' ∨
      z ≠ K.discHole ∧ ∃ P, K.region.hole z = .crossing P ∧ P ∉ roundDisc x r' := by
  induction z using Fin.addCases with
  | left z =>
    obtain rfl := Subsingleton.elim z 0
    exact .inl ⟨rfl, K.region_hole_disc⟩
  | right y =>
    exact .inr ⟨fun e => by have := congrArg Fin.val e; simp at this, _,
      K.region_hole_outside y, K.outside_notMem y⟩

include hfit₁ hi₀ in
private theorem disjoint_discs :
    Disjoint (roundDisc x r') (roundDisc c r) := by
  have := hfit₁.place_disjoint i₀
  rwa [hi₀] at this

include hi₀ hfit₁ in
private theorem isMovingPart_of_mem {P : ℝ × ℝ} (hP : P ∈ roundDisc c r) :
    T.IsMovingPart x r' s t P :=
  .inl fun hB => disjoint_left.1 (disjoint_discs hfit₁ hi₀) (le_of_lt (α := ℝ) hB) hP

include hfit₁ hdiscX hcol hX hi₀ in
private theorem isPiece_column : X.link.IsPiece ⟨(0, 0), ρ, K.region.hole⟩ K.hole
    (fun o => o.elim0) K.circle K.code.arc := by
  have hp := hfit₁.isPiece
  have hst := hcol.lt.le
  refine K.isPiece.with_disc (fun i u => K.shadow_mem hX hst
    (p := (X.link.curve i u, s)) (hX.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
    (left_mem_Icc.2 hst)) hfit₁.radius_pos hdiscX fun z c₁ r₁ hz => ?_
  rcases region_hole_kind K z with ⟨-, hz'⟩ | ⟨-, P, hz', -⟩
  · obtain ⟨rfl, rfl⟩ : x = c₁ ∧ r' = r₁ := by simpa using hz'.symm.trans hz
    have := hp.proper.subset i₀.succ
    change (C.place i₀).carrier ⊆ _ at this
    rwa [hi₀] at this
  · cases hz'.symm.trans hz

include hfit₁ hdiscX hcol hX hY hkeep hrimT hi₀ hcr hφ hψrim hψends hm he in
/-- The pair of cuts refines each hole at both times. -/
theorem exists_refines_apart : ∀ i : Fin (C.numHoles + 1), ∃ (q : ℕ)
    (ξ : Fin q → Fin (1 + K.numOutside))
    (E : ArcCode (fun j => K.numEnds (ξ j)) (Fin.cons (α := fun _ => ℕ) n C.size i))
    (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
    X.link.RefinesHole (C.holes c r i) (C.lists i) (fun j => K.region.hole (ξ j))
        (fun j => K.hole (ξ j)) circ E.arc ∧
    Y.link.RefinesHole (((C.moved φ ψ).withFillings F).holes c r i)
        (((C.moved φ ψ).withFillings F).lists i)
        (fun j => (K.region.hole (ξ j)).map K.motion.planeMap)
        (fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ j) o))
        (fun q => M.spaceMap '' circ q) E.arc ∧
    Function.Injective ξ ∧
    (∀ z, z ∈ range ξ ↔ ¬ Disjoint (K.region.hole z).carrier (C.holes c r i).carrier) ∧
    (i = i₀.succ → E.numFreeCircles = 0 ∧ (∀ j, ξ j = K.discHole) ∧
      Link.IsKept (C.holes c r i) (C.lists i) (fun j => K.region.hole (ξ j))
        (fun j => K.hole (ξ j)) E.arc) := by
  have hp := hfit₁.isPiece
  have hgen := hX.isGeneric hcol.generic_start
  have hKρ := isPiece_column hfit₁ hdiscX hcol hX hi₀ K
  have hkind := region_hole_kind K
  have hdisj := disjoint_discs hfit₁ hi₀
  have hD : ∀ {P : ℝ × ℝ}, P ∈ roundDisc c r → T.IsMovingPart x r' s t P :=
    isMovingPart_of_mem hfit₁ hi₀
  obtain ⟨hhole, hend, -⟩ := column_data hcol hX M K
  have hlists := lists_carried M hψrim hψends F
  have hholes := holes_carried (c := c) (r := r) M hφ F
  have hkept : ∀ i {q : ℕ} {ξ : Fin q → Fin (1 + K.numOutside)}
      {E : ArcCode (fun j => K.numEnds (ξ j)) (Fin.cons (α := fun _ => ℕ) n C.size i)},
      Link.IsKept (C.holes c r i) (C.lists i) (fun j => K.region.hole (ξ j))
        (fun j => K.hole (ξ j)) E.arc →
      Link.IsKept (((C.moved φ ψ).withFillings F).holes c r i)
        (((C.moved φ ψ).withFillings F).lists i)
        (fun j => (K.region.hole (ξ j)).map K.motion.planeMap)
        (fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ j) o)) E.arc := fun i q ξ E hk => by
    refine ⟨hk.eq_one, fun j => ?_, hk.card_eq, fun j o => ?_, hk.arc_eq⟩
    · rw [← hhole, ← hholes]
      exact congrArg _ (hk.hole_eq j)
    · exact ((Prod.ext (hend (ξ j) o).symm rfl : Prod.map K.motion.spaceMap id (K.hole (ξ j) o) =
          Prod.map M.spaceMap id (K.hole (ξ j) o)).trans
        (congrArg (Prod.map M.spaceMap id) (hk.end_eq j o))).trans (congrFun (hlists i) _)
  have hsucc : ∀ i, i ≠ i₀ → ∃ Q, C.place i = .crossing Q ∧ Q ∉ roundDisc x r' := fun i hi => by
    obtain ⟨Q, hQ⟩ := hcr i hi
    exact ⟨Q, hQ, fun hB => disjoint_left.1 (hp.proper.disjoint ((Fin.succ_injective _).ne hi))
      (show Q ∈ (C.place i).carrier by rw [hQ]; rfl)
      (show Q ∈ (C.place i₀).carrier by rw [hi₀]; exact hB)⟩
  refine Fin.cases ?_ fun i => ?_
  · -- over the first disc
    obtain ⟨q, ξ, E, circ, href, hinj, hrange⟩ := hKρ.exists_refinesHole_crossings hgen
      (H := C.holes c r 0) (hp.isHoleList 0) (hp.proper.hole_radius_pos 0) (hp.proper.subset 0)
      fun j c₁ r₁ hj => by
        obtain ⟨-, hj'⟩ | ⟨-, P, hj', -⟩ := hkind j
        · simpa [hj', PictureHole.carrier] using hdisj
        · cases hj'.symm.trans hj
    have hin : ∀ j, ∃ P, K.region.hole (ξ j) = .crossing P ∧ P ∈ roundDisc c r := fun j => by
      have hne := (hrange _).1 ⟨j, rfl⟩
      obtain ⟨-, hj⟩ | ⟨-, P, hj, -⟩ := hkind (ξ j)
      · exact absurd hdisj (by simpa [hj, PictureHole.carrier] using hne)
      · exact ⟨P, hj, by simpa [hj, PictureHole.carrier] using hne⟩
    refine ⟨q, ξ, E, circ, href, ?_, hinj, hrange, fun e => absurd e.symm (Fin.succ_ne_zero _)⟩
    obtain ⟨c₁, r₁, hH, hq⟩ | ⟨hk, -⟩ := href
    swap
    · obtain ⟨P, hP', -⟩ := hin (Fin.cast hk.eq_one.symm 0)
      exact absurd (hP'.symm.trans (hk.hole_eq _)) (by simp)
    obtain ⟨rfl, rfl⟩ : c = c₁ ∧ r = r₁ := by simpa using hH
    have hrim := M.isRimList_map_of_keeps hcol.lt hX hY hq.proper.radius_pos
      (fun P hP => hD (le_of_eq (α := ℝ) hP)) hrimT hkeep hq.isRimList
    have hq' := M.isPiece_map hcol hX hY hq (fun y => hkeep.1 (t - s) (y, s)) hrim
      (fun P hP => hD (le_of_lt (α := ℝ) hP.1))
      (fun y => by
        rcases y with ⟨j, o⟩ | o
        · exact .inl (K.hole_notMem (ξ j) o)
        · exact hD (hq.isRimList.mem_roundDisc o))
      (fun j c₂ r₂ hj => by
        obtain ⟨P, hP', -⟩ := hin j
        exact absurd (hP'.symm.trans hj) (by simp))
      fun j P hj => by
        obtain ⟨P', hP', hmem⟩ := hin j
        obtain rfl : P = P' := by simpa using hj.symm.trans hP'
        exact hD hmem
    rw [hlists 0, show (fun j o => Prod.map M.spaceMap id (K.hole (ξ j) o)) =
      fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ j) o) from
        funext₂ fun j o => Prod.ext (hend (ξ j) o) rfl] at hq'
    refine .inl ⟨c, r, rfl, ?_⟩
    simpa only [PictureRegion.map, hhole] using hq'
  rcases eq_or_ne i i₀ with rfl | hi
  · -- at the hole of the column
    obtain ⟨E, hfree, hk⟩ := Link.exists_isKept (H := C.place i) (e := C.ends i)
      (e' := K.hole K.discHole) hm he
    have hk' : Link.IsKept (C.holes c r i.succ) (C.lists i.succ)
        (fun _ : Fin 1 => K.region.hole K.discHole) (fun _ => K.hole K.discHole) E.arc :=
      ⟨rfl, fun _ => K.region_hole_disc.trans hi₀.symm, hk.card_eq, hk.end_eq, hk.arc_eq⟩
    refine ⟨1, fun _ => K.discHole, E, fun a => (Fin.cast hfree a).elim0, .inr ⟨hk', hfree⟩,
      .inr ⟨hkept i.succ hk', hfree⟩, fun a b _ => Subsingleton.elim a b, fun z => ?_,
      fun _ => ⟨hfree, fun _ => rfl, hk'⟩⟩
    simp only [Fin.cons_succ, hi₀, PictureHole.carrier, range_const, mem_singleton_iff]
    obtain ⟨rfl, hz⟩ | ⟨hne, P, hz, hP⟩ := hkind z
    · simp only [hz, true_iff, not_disjoint_iff]
      refine ⟨x, ?_, ?_⟩ <;>
        · show _ ≤ r' ^ 2
          simp [sq_nonneg]
    · simpa [hne, hz] using hP
  · -- at a crossing outside
    obtain ⟨Q, hQ, hQB⟩ := hsucc i hi
    obtain ⟨q, ξ, E, circ, href, hinj, hrange⟩ := hKρ.exists_refinesHole_crossings hgen
      (H := C.holes c r i.succ) (hp.isHoleList i.succ) (hp.proper.hole_radius_pos i.succ)
      (hp.proper.subset i.succ) fun j c₁ r₁ hj => by
        obtain ⟨-, hj'⟩ | ⟨-, P, hj', -⟩ := hkind j
        · simpa [hj', hQ, PictureHole.carrier] using hQB
        · cases hj'.symm.trans hj
    refine ⟨q, ξ, E, circ, href, ?_, hinj, hrange,
      fun e => absurd (Fin.succ_injective _ e) hi⟩
    rcases href with ⟨c₁, r₁, hH, -⟩ | ⟨hk, h0⟩
    · simp [hQ] at hH
    · exact .inr ⟨hkept i.succ hk, h0⟩

include hfit₁ hdiscX hcol hX hi₀ in
/-- Each hole of the pair of cuts is in one hole of the outer picture. -/
theorem bijective_index_apart {q : Fin (C.numHoles + 1) → ℕ}
    {ξ : ∀ i, Fin (q i) → Fin (1 + K.numOutside)} (hinj : ∀ i, Function.Injective (ξ i))
    (hrange : ∀ i z, z ∈ range (ξ i) ↔
      ¬ Disjoint (K.region.hole z).carrier (C.holes c r i).carrier) :
    Bijective fun p : Fin (∑ i, q i) =>
      ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 := by
  have hp := hfit₁.isPiece
  have hKρ := isPiece_column hfit₁ hdiscX hcol hX hi₀ K
  have hkind := region_hole_kind K
  have hin : ∀ z, ∃ i, (K.region.hole z).carrier ⊆ (C.holes c r i).carrier ∧
      (K.region.hole z).carrier.Nonempty := fun z => by
    obtain ⟨-, hz⟩ | ⟨-, P, hz, -⟩ := hkind z
    · refine ⟨i₀.succ, by simp [hz, hi₀], x, ?_⟩
      rw [hz]
      show _ ≤ r' ^ 2
      simp [sq_nonneg]
    · have hl := hKρ.isHoleList z
      have hsub := hKρ.proper.subset z
      simp only [PictureRegion.hole_mk, hz] at hl hsub ⊢
      obtain ⟨-, u, w, -, hu, hw, hlt, -⟩ := hl
      obtain ⟨i, hi⟩ := hp.exists_hole (mem_iUnion.2 ⟨u.1, u.2, rfl⟩)
        (mem_iUnion.2 ⟨w.1, w.2, rfl⟩) (fun h => hlt.ne' (congrArg (fun v => v 2) h))
        (hu.trans hw.symm)
        (show X.link.shadow u.1 u.2 ∈ _ by rw [hu]; exact hsub (mem_singleton P))
      refine ⟨i, ?_, P, rfl⟩
      rintro _ rfl
      exact hu ▸ hi
  refine (show Bijective fun p : Σ i, Fin (q i) => ξ p.1 p.2 from
      ⟨fun a b hab => ?_, fun z => ?_⟩).comp finSigmaFinEquiv.symm.bijective
  · have hmeet : ∀ i j i', (K.region.hole (ξ i j)).carrier ⊆ (C.holes c r i').carrier →
        i = i' := fun i j i' hsub => by_contra fun hne =>
      (hrange i _).1 ⟨j, rfl⟩ ((hp.proper.disjoint (Ne.symm hne)).mono_left hsub)
    obtain ⟨i', hsub, -⟩ := hin (ξ a.1 a.2)
    obtain ⟨i, j⟩ := a
    obtain ⟨i₂, j₂⟩ := b
    dsimp only at hab hsub
    obtain rfl := hmeet i j i' hsub
    obtain rfl := hmeet i₂ j₂ i (hab ▸ hsub)
    rw [hinj _ hab]
  · obtain ⟨i, hsub, P, hP⟩ := hin z
    obtain ⟨j, hj⟩ := (hrange i z).2 (not_disjoint_iff.2 ⟨P, hP, hsub hP⟩)
    exact ⟨⟨i, j⟩, hj⟩


include hfit₁ hcol hX hY hkeep hrimT hi₀ hcr hψrim hψends in
/-- **The parts of the picture are cut by the column.** At the two times each part is cut along
the holes of the column in it, alike away from the hole of the column, with the code over the
first disc kept. -/
theorem exists_parts_apart {q : Fin (C.numHoles + 1) → ℕ}
    {ξ : ∀ i, Fin (q i) → Fin (1 + K.numOutside)}
    {E : ∀ i, ArcCode (fun j => K.numEnds (ξ i j)) (Fin.cons (α := fun _ => ℕ) n C.size i)}
    {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (href : ∀ i, X.link.RefinesHole (C.holes c r i) (C.lists i) (fun j => K.region.hole (ξ i j))
      (fun j => K.hole (ξ i j)) (circ i) (E i).arc)
    (href' : ∀ i, Y.link.RefinesHole (((C.moved φ ψ).withFillings F).holes c r i)
      (((C.moved φ ψ).withFillings F).lists i)
      (fun j => (K.region.hole (ξ i j)).map K.motion.planeMap)
      (fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ i j) o))
      (fun q => M.spaceMap '' circ i q) (E i).arc)
    (hrange : ∀ i z, z ∈ range (ξ i) ↔
      ¬ Disjoint (K.region.hole z).carrier (C.holes c r i).carrier)
    (hsame : ∀ i, i ≠ i₀ → (F i).code = C.tangle i)
    (hfit : ((C.moved φ ψ).withFillings F).Fits Y.link c r ρ)
    (F₀ : X.link.HoleFilling (.disc c r) C.rim) :
    (∀ i, i ≠ i₀.succ → ∀ j, ξ i j ≠ K.discHole) ∧
    ∃ (point : _) (ends : _) (circle : _)
      (h : Y.link.IsFilling (.disc c r) ((C.moved φ ψ).withFillings F).rim F₀.code point ends
        circle)
      (cE : ∀ i, Cut (E i) (fun j => K.tangle (ξ i j)) (hfit₁.parts F₀ i).code)
      (cF : ∀ i, Cut (E i) (fun j => K.tangle' (ξ i j))
        (hfit.parts ⟨F₀.code, point, ends, circle, F₀.isPlanar, h⟩ i).code),
      (∀ i j a, (hfit₁.parts F₀ i).point ((cE i).crossing ⟨j, a⟩) = K.point (ξ i j) a) ∧
      (∀ i z, (hfit₁.parts F₀ i).circle ((cE i).circle z) = X.link.filledCircle
        (fun j => K.ends (ξ i j)) (fun j => K.hole (ξ i j)) (C.lists i) (circ i)
        (fun j => K.innerCircle (ξ i j)) (Equiv.sumAssoc _ _ _ z)) ∧
      (∀ i j a, (hfit.parts ⟨F₀.code, point, ends, circle, F₀.isPlanar, h⟩ i).point
        ((cF i).crossing ⟨j, a⟩) = K.point' (ξ i j) a) ∧
      (∀ i z, (hfit.parts ⟨F₀.code, point, ends, circle, F₀.isPlanar, h⟩ i).circle
        ((cF i).circle z) = Y.link.filledCircle (fun j => K.ends' (ξ i j))
        (fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ i j) o))
        (((C.moved φ ψ).withFillings F).lists i) (fun q => M.spaceMap '' circ i q)
        (fun j => K.innerCircle' (ξ i j)) (Equiv.sumAssoc _ _ _ z)) ∧
      (∀ i, i ≠ i₀.succ →
        (fun j => K.tangle (ξ i j)) = (fun j => K.tangle' (ξ i j)) ∧ HEq (cE i) (cF i)) := by
  have hp := hfit₁.isPiece
  set C₂ := (C.moved φ ψ).withFillings F
  have hlists : ∀ i, (fun j => Prod.map M.spaceMap id (C.lists i j)) = C₂.lists i :=
    lists_carried M hψrim hψends F
  obtain ⟨hhole, -, -⟩ := column_data hcol hX M K
  have hkind := region_hole_kind (x := x) (r' := r') K
  have hD : ∀ {P : ℝ × ℝ}, P ∈ roundDisc c r → T.IsMovingPart x r' s t P :=
    isMovingPart_of_mem hfit₁ hi₀
  choose cE hcE hcE' using fun i =>
    Link.RefinesHole.exists_cut (href i) (hfit₁.parts F₀ i).isFilling
      (fun j => K.isPlanar (ξ i j)) (fun j => K.isFilling (ξ i j))
  have hne : ∀ i, i ≠ i₀.succ → ∀ j, ξ i j ≠ K.discHole := fun i hi j hj =>
    (hrange i _).1 ⟨j, rfl⟩ (by
      rw [hj, K.region_hole_disc]
      have h := hp.proper.disjoint (Ne.symm hi)
      change Disjoint (C.place i₀).carrier _ at h
      rwa [hi₀] at h)
  refine ⟨hne, ?_⟩
  have hsameK : ∀ i, i ≠ i₀.succ →
      (fun j => K.tangle (ξ i j)) = fun j => K.tangle' (ξ i j) := fun i hi =>
    funext fun j => (K.unchanged_crossing (hne i hi j)).1
  have hpoint : ∀ z, z ≠ K.discHole → ∀ a a', K.point' z a' = M.planeMap (K.point z a) :=
    fun z hz a a' => by
      obtain ⟨h, -⟩ | ⟨-, P, hz', -⟩ := hkind z
      · exact absurd h hz
      have hf := K.isFilling z
      have hf' := K.isFilling' z
      rw [hz'] at hf hf'
      rcases hf.refines with ⟨_, _, hH, -⟩ | ⟨hk, -⟩
      · cases hH
      rcases hf'.refines with ⟨_, _, hH, -⟩ | ⟨hk', -⟩
      · cases hH
      have h1 : K.point z a = P := by simpa using hk.hole_eq a
      have h2 : K.point' z a' = K.motion.planeMap P := by
        simpa [PictureHole.map] using hk'.hole_eq a'
      have h3 := hhole z
      rw [hz'] at h3
      rw [h1, h2]
      simpa [PictureHole.map] using h3.symm
  have hF₀ := M.isFilling_map_of_keeps hcol hX hY (fun P hP => hD hP) hrimT hkeep
    F₀.isFilling
  rw [show (fun j => Prod.map M.spaceMap id (C.rim j)) = C₂.rim from hlists 0] at hF₀
  obtain ⟨c₀, -, hc₀⟩ := Link.RefinesHole.exists_cut (href' 0) hF₀
    (fun j => K.isPlanar' (ξ 0 j)) (fun j => K.isFilling' (ξ 0 j))
  obtain ⟨τ, cF₀, hheq₀, hcF₀, hτ⟩ := exists_carried_cut
    (hsameK 0 (Fin.succ_ne_zero i₀).symm) (cE 0) c₀ M.planeMap F₀.point
    (fun a => M.spaceMap '' F₀.circle a) (fun j => K.point (ξ 0 j))
    (fun j => K.point' (ξ 0 j)) (hcE 0)
    fun j a a' => hpoint _ (hne 0 (Fin.succ_ne_zero i₀).symm j) a a'
  have hfill : Y.link.IsFilling (.disc c r) C₂.rim F₀.code
      (fun a => M.planeMap (F₀.point a))
      (fun a j => Prod.map M.spaceMap id (F₀.ends a j))
      fun a => M.spaceMap '' F₀.circle (τ a) := by
    refine ⟨?_, hF₀.isPositive_eq, hF₀.isInward_eq⟩
    rcases hF₀.refines with ⟨c₁, r₁, hH, h⟩ | ⟨hk, h0⟩
    · exact .inl ⟨c₁, r₁, hH, ⟨h.proper, h.isHoleList, h.isRimList, h.simple, h.arc_arc,
        h.arc_flag, h.runsThrough, h.circle_injective.comp τ.injective,
        (τ.surjective.range_comp _).trans h.range_circle⟩⟩
    · exact .inr ⟨hk, h0⟩
  let F₂ : Y.link.HoleFilling (.disc c r) C₂.rim :=
    ⟨F₀.code, _, _, _, F₀.isPlanar, hfill⟩
  have hparts : ∀ i, ∃ cF : Cut (E i) (fun j => K.tangle' (ξ i j)) (hfit.parts F₂ i).code,
      (∀ j a, (hfit.parts F₂ i).point (cF.crossing ⟨j, a⟩) = K.point' (ξ i j) a) ∧
      (∀ z, (hfit.parts F₂ i).circle (cF.circle z) = Y.link.filledCircle
        (fun j => K.ends' (ξ i j)) (fun j o => Prod.map K.motion.spaceMap id (K.hole (ξ i j) o))
        (C₂.lists i) (fun q => M.spaceMap '' circ i q) (fun j => K.innerCircle' (ξ i j))
          (Equiv.sumAssoc _ _ _ z)) ∧
      (i ≠ i₀.succ → HEq (cE i) cF) := by
    refine Fin.cases ?_ fun i => ?_
    · exact ⟨cF₀, hcF₀, fun z => (hτ z).trans (hc₀ z), fun _ => hheq₀⟩
    obtain ⟨cF, h₁, h₂⟩ := Link.RefinesHole.exists_cut (href' i.succ)
      (hfit.parts F₂ i.succ).isFilling
      (fun j => K.isPlanar' (ξ i.succ j)) (fun j => K.isFilling' (ξ i.succ j))
    refine ⟨cF, h₁, h₂, fun hi => ?_⟩
    have hi' : i ≠ i₀ := fun e => hi (congrArg Fin.succ e)
    obtain ⟨Q, hQ⟩ := hcr i hi'
    rcases (hfit₁.isFilling i).refines with ⟨_, _, hH, -⟩ | ⟨hk, h0⟩
    · simp [hQ] at hH
    have gen : ∀ {U U' : ∀ j, VirtualTangleDiagram (K.numEnds (ξ i.succ j))}
        {D D' : VirtualTangleDiagram (C.size i)}, U = U' → D = D' → D.numCrossings = 1 →
        D.numFreeCircles = 0 → ∀ (u : Cut (E i.succ) U D) (v : Cut (E i.succ) U' D'),
        HEq u v := by
      rintro U _ D _ rfl rfl h1 h0 u v
      have : Subsingleton (Fin D.numCrossings) := by rw [h1]; infer_instance
      have : IsEmpty (Fin D.numFreeCircles) := by rw [h0]; infer_instance
      exact heq_of_eq (u.eq_of_subsingleton v)
    exact gen (hsameK i.succ hi) (hsame i hi').symm hk.eq_one h0 _ _
  choose cF hcF hcF' hheq using hparts
  exact ⟨_, _, _, hfill, cE, cF, hcE, hcE', hcF, hcF', fun i hi => ⟨hsameK i hi, hheq i hi⟩⟩

end Apart

end OuterPicture

end Canon

end
