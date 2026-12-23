import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CompositePiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Renumber

/-!
# Cutting a drawn diagram or a tangle over a disc

If holes are cut out of a disc, the code of the tangle over it, and so that of a diagram drawn
inside it, is the piece outside filled with the tangles in the holes. The crossings correspond by their places and
the free circles by their components.

## Main results

* `Link.IsTangleIn.exists_fill_iso`, `LinkDiagram.Drawing.exists_fill_iso`, `LinkDiagram.Drawing.isIso_fill`
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A A' : Fin d → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [∀ i, Fintype (A' i)] [∀ i, DecidableEq (A' i)] (D : ArcCode k l)
  (f : ∀ i, A i ≃ A' i) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  {e' : ∀ i, Equiv.Perm (A' i ⊕ Fin (k i))} (he : ∀ i x, e i (e i x) = x)
  (he' : ∀ i x, e' i (e' i x) = x)
  (hf : ∀ i x, e' i ((f i).sumCongr (Equiv.refl _) x) = (f i).sumCongr (Equiv.refl _) (e i x))

include he he' hf in
/-- Loops go to loops when the points inside the holes are renamed. -/
theorem map_mem_loops_iff {S : Finset (GluePlace k l A')} :
    (placeMap f).symm.finsetCongr S ∈ D.loops e ↔ S ∈ D.loops e' := by
  classical
  have hclass : ∀ z, (placeMap f).symm.finsetCongr (D.glueClass e' (placeMap f z)) =
      D.glueClass e z := fun z => by
    ext y
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_symm,
      D.mem_glueClass_iff he', D.mem_glueClass_iff he, D.glueSetoid_placeMap f hf]
  have hrem : ∀ a, remainingIncl k (remainingMap f l a) ∈ S ↔
      remainingIncl k a ∈ (placeMap f).symm.finsetCongr S := fun a => by
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_symm,
      remainingIncl_remainingMap]
  simp only [loops, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr ⟨fun ⟨z, hz⟩ => ⟨placeMap f z, ?_⟩, fun ⟨x, hx⟩ => ⟨(placeMap f).symm x, ?_⟩⟩
    ⟨fun h a => ?_, fun h a => fun ha => h (remainingMap f l a) ((hrem a).2 ha)⟩
  · exact (placeMap f).symm.finsetCongr.injective ((hclass z).trans hz)
  · rw [← hclass, Equiv.apply_symm_apply, hx]
  · obtain ⟨b, rfl⟩ := (remainingMap f l).surjective a
    exact fun hb => h b ((hrem b).1 hb)

/-- The loops of a diagram filled with tangle codes as loops of the glued arc diagrams. -/
def loopsEquiv : {S // S ∈ D.loops e'} → Finset (GluePlace k l A) :=
  fun S => (placeMap f).symm.finsetCongr S.1

end ArcCode

namespace Link

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The circles of a filled piece: those of the piece and of the fillings and the loops closed
up on gluing. -/
def filledCircle (L : Link) {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)}
    (ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd)
    (hole : ∀ i, Fin (k i) → PictureEnd) (rim : Fin l → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) :
    Fin A.numFreeCircles ⊕ (Σ i, Fin (T i).numFreeCircles) ⊕
        {S // S ∈ A.loops fun i => (T i).edge} → Set (EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim circle (Sum.elim (fun p => circle' p.1 p.2) fun S =>
    L.loopCircle (k' := fun i (_ : Fin (T i).numCrossings) => 4) ends hole rim
      (A.loopsEquiv (fun i => Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4)) S))

/-- The points of the components through the ends of a loop. -/
theorem mem_loopCircle_iff (L : Link) {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    {hole' : ∀ i j, Fin (k' i j) → PictureEnd} {hole : ∀ i, Fin (k i) → PictureEnd}
    {rim : Fin l → PictureEnd}
    {S : Finset (ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j))}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ L.loopCircle hole' hole rim S ↔
      ∃ i, x ∈ range (L.curve i) ∧ ∃ z ∈ S, (glueEnd hole' hole rim z).1 ∈ range (L.curve i) := by
  simp only [loopCircle, Set.mem_iUnion, exists_prop]
  exact exists_congr fun i => and_comm

end Link

namespace Link

variable {L : Link}

/-- Two pieces in one disc with crossing holes only have the same crossings, each once and with
the same slots. -/
theorem exists_crossingEquiv {c₀ : ℝ × ℝ} {r₀ : ℝ} {N N' : ℕ} {pt : Fin N → ℝ × ℝ}
    {pt' : Fin N' → ℝ × ℝ} {e : Fin N → Fin 4 → PictureEnd} {e' : Fin N' → Fin 4 → PictureEnd}
    {m m' : ℕ} {rim₀ : Fin m → PictureEnd} {rim₁ : Fin m' → PictureEnd} {n n' : ℕ}
    {circle₀ : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {circle₁ : Fin n' → Set (EuclideanSpace ℝ (Fin 3))}
    {arc : ArcCode.Point (fun _ : Fin N => 4) m → ArcCode.Point (fun _ : Fin N => 4) m}
    {arc' : ArcCode.Point (fun _ : Fin N' => 4) m' → ArcCode.Point (fun _ : Fin N' => 4) m'}
    (h : L.IsPiece ⟨c₀, r₀, fun p => .crossing (pt p)⟩ (fun p => e p) rim₀ circle₀ arc)
    (h' : L.IsPiece ⟨c₀, r₀, fun p => .crossing (pt' p)⟩ (fun p => e' p) rim₁ circle₁ arc') :
    ∃ σ : Fin N ≃ Fin N', (∀ p, pt' (σ p) = pt p) ∧ ∀ p, e p = e' (σ p) := by
  have key : ∀ {N N' : ℕ} {pt : Fin N → ℝ × ℝ} {pt' : Fin N' → ℝ × ℝ}
      {e : Fin N → Fin 4 → PictureEnd},
      (∀ p, L.IsSlotList (pt p) (e p)) → (∀ p, pt p ∈ openRoundDisc c₀ r₀) →
      (∀ i j s t, L.shadow i s ∈
        (show PictureRegion N' from ⟨c₀, r₀, fun q => .crossing (pt' q)⟩).interior →
        L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) →
      ∀ p, ∃ q, pt' q = pt p := by
    intro N N' pt pt' e hlist hin hsimple p
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := hlist p
    by_contra hq
    push Not at hq
    refine hz.ne (congrArg (· 2) (hsimple _ _ _ _ ?_ (hw.trans hu.symm)))
    rw [hw]
    exact ⟨hin p, fun hmem => (mem_iUnion.1 hmem).elim fun q hpq => hq q
      (show pt p = pt' q from hpq).symm⟩
  choose σ hσ using key (pt' := pt') h.isHoleList (fun p => h.proper.subset p rfl) h'.simple
  choose τ hτ using key (pt' := pt) h'.isHoleList (fun p => h'.proper.subset p rfl) h.simple
  have hinj : ∀ {K : ℕ} {q : Fin K → ℝ × ℝ},
      (show PictureRegion K from ⟨c₀, r₀, fun p => .crossing (q p)⟩).IsProper → Injective q :=
    fun {K q} hq a b hab => by_contra fun hne =>
      Set.disjoint_left.1 (hq.disjoint hne) (show q a ∈ ({q a} : Set (ℝ × ℝ)) from rfl) hab
  let σ' : Fin N ≃ Fin N' := ⟨σ, τ, fun p => hinj h.proper ((hτ _).trans (hσ p)),
    fun q => hinj h'.proper ((hσ _).trans (hτ q))⟩
  refine ⟨σ', hσ, fun p => IsSlotList.unique (h.isHoleList p) ?_⟩
  show L.IsSlotList (pt p) (e' (σ p))
  rw [← hσ p]
  exact h'.isHoleList (σ p)

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : VirtualTangleDiagram l} {point₀ : Fin D.numCrossings → ℝ × ℝ}
  {ends₀ : Fin D.numCrossings → Fin 4 → PictureEnd}
  {circle₀ : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (hA : L.IsPiece R hole rim circle A.arc) (hT : ∀ i, (T i).IsPlanar)
  (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))

include hA hT hfill in
/-- The fillings of the holes are pieces that refine the region. -/
theorem exists_refinedPiece :
    ∃ E : ∀ i, ArcCode (fun _ : Fin (T i).numCrossings => 4) (k i),
      (∀ i, (E i).toTangleCode = (T i).toUnorientedVirtualTangleDiagram) ∧
      ∃ hfree : ∀ i, (E i).numFreeCircles = (T i).numFreeCircles,
        L.IsRefinedPiece R A hole rim circle (fun i x => .crossing (point i x)) E
          (fun i x => ends i x) fun i a => circle' i (Fin.cast (hfree i) a) := by
  choose E hE using fun i => ArcCode.exists_toTangleCode_eq (hT i)
  have hfree : ∀ i, (E i).numFreeCircles = (T i).numFreeCircles := fun i =>
    congrArg (·.numFreeCircles) (hE i)
  refine ⟨E, hE, hfree, hA, fun i => ?_⟩
  have harc := tangleArc_eq_arc (hE i)
  have h := (hfill i).refines
  rw [harc] at h
  rcases h with ⟨c, r, hH, hp⟩ | ⟨hk, h0⟩
  · refine .inl ⟨c, r, hH, { hp with
      circle_injective := hp.circle_injective.comp (Fin.cast_injective _)
      range_circle := ?_ }⟩
    exact ((finCongr (hfree i)).surjective.range_comp (circle' i)).trans hp.range_circle
  · exact .inr ⟨hk, (hfree i).trans h0⟩

include hA hT in
/-- The tangle over a disc is the piece outside some holes filled with the tangles in them;
crossings correspond by places and free circles by components. -/
theorem IsTangleIn.exists_fill_iso
    (hD : L.IsTangleIn R.centre R.radius D point₀ ends₀ rim circle₀) :
    ∃ σ : Fin (∑ i, (T i).numCrossings) ≃ Fin D.numCrossings,
      (∀ i x, point₀ (σ (finSigmaFinEquiv ⟨i, x⟩)) = point i x) ∧
      (∀ p, D.isPositive (σ p) = (A.orientedFill hA.isDirected T
        fun i => funext (hfill i).isInward_eq).isPositive p) ∧
      (∀ x, Sum.map (Prod.map σ id) id
          ((A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).edge x) =
        D.edge (Sum.map (Prod.map σ id) id x)) ∧
      ∃ τ : Fin A.numFreeCircles ⊕ (Σ i, Fin (T i).numFreeCircles) ⊕
          {S // S ∈ A.loops fun i => (T i).edge} ≃ Fin D.numFreeCircles,
        ∀ x, circle₀ (τ x) = L.filledCircle ends hole rim circle circle' x := by
  obtain ⟨E, hE, hfree, hR⟩ := exists_refinedPiece hA hT hfill
  obtain ⟨ν⟩ := Link.IsRefinedPiece.nonempty_circleNumbering (A := A) (E := E)
  have hP := hR.isPiece_comp ν
  obtain ⟨σ, hσ, hends⟩ := exists_crossingEquiv
    (pt := fun p : Fin (∑ i, (T i).numCrossings) => point (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
    (e := fun p : Fin (∑ i, (T i).numCrossings) => ends (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) hP hD.isPiece
  have hint : (show PictureRegion D.numCrossings from ⟨R.centre, R.radius, fun x => .crossing
      (point₀ x)⟩).interior =
      (R.refine fun i x => .crossing (point i x)).interior := by
    refine congrArg (openRoundDisc R.centre R.radius \ ·) ?_
    refine (σ.surjective.iUnion_comp _).symm.trans (iUnion_congr fun p => ?_)
    simp only [PictureHole.carrier, hσ, PictureRegion.refine]
  refine ⟨σ, fun i x => ?_, fun p => ?_, fun x => ?_, ?_⟩
  · have key : ∀ q : Σ i, Fin (T i).numCrossings, q = ⟨i, x⟩ →
        point q.1 q.2 = point i x := by rintro _ rfl; rfl
    exact (hσ _).trans (key _ (finSigmaFinEquiv.symm_apply_apply _))
  · show D.isPositive (σ p) =
      (T (finSigmaFinEquiv.symm p).1).isPositive (finSigmaFinEquiv.symm p).2
    rw [(hfill _).isPositive_eq, hD.isPositive_eq, show ends (finSigmaFinEquiv.symm p).1
      (finSigmaFinEquiv.symm p).2 = ends₀ (σ p) from hends p]
  · obtain ⟨z, rfl⟩ := (ArcCode.crossingPointEquiv (∑ i, (T i).numCrossings) l).surjective x
    have hφ : ∀ z : ArcCode.Point (fun _ : Fin (∑ i, (T i).numCrossings) => 4) l,
        setsOff (fun x => ends₀ x) rim
          (Sum.map (fun y => ⟨σ y.1, y.2⟩) id z : ArcCode.Point (fun _ : Fin D.numCrossings => 4) l) =
        setsOff (refinedEnds fun i x => ends i x) rim z := by
      rintro (⟨p, s⟩ | o)
      · exact (congrFun (hends p) s).symm
      · rfl
    have h := hP.arc_congr hD.isPiece hint (Sum.map (fun y => ⟨σ y.1, y.2⟩) id) hφ z
    have hedge : (A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).edge
        (ArcCode.crossingPointEquiv (∑ i, (T i).numCrossings) l z) =
        ArcCode.crossingPointEquiv (∑ i, (T i).numCrossings) l ((A.comp E).arc z) := by
      have hU : (fun i => (E i).toTangleCode) =
          fun i => (T i).toUnorientedVirtualTangleDiagram := funext hE
      have hF : ArcCode.toTangleCode (c := ∑ i, (T i).numCrossings) (A.comp E) =
          (A.orientedFill hA.isDirected T
            fun i => funext (hfill i).isInward_eq).toUnorientedVirtualTangleDiagram :=
        (A.toTangleCode_comp E).trans (congrArg A.fill hU)
      have := congrFun (tangleArc_eq_arc (T := A.orientedFill hA.isDirected T
        fun i => funext (hfill i).isInward_eq) hF) z
      exact (ArcCode.crossingPointEquiv _ l).symm_apply_eq.1 this
    have hmap : ∀ y, Sum.map (Prod.map σ id) id
        (ArcCode.crossingPointEquiv (∑ i, (T i).numCrossings) l y) =
        ArcCode.crossingPointEquiv D.numCrossings l (Sum.map (fun y => ⟨σ y.1, y.2⟩) id y) := by
      rintro (⟨p, s⟩ | o) <;> rfl
    refine ((congrArg _ hedge).trans (hmap _)).trans ?_
    refine Eq.trans ?_ (congrArg _ (hmap z)).symm
    exact ((ArcCode.crossingPointEquiv D.numCrossings l).symm_apply_eq.1 h).symm
  · obtain ⟨τ₀, hτ₀⟩ := hP.exists_circleEquiv hD.isPiece hint
    let g : {S // S ∈ A.loops fun i => (T i).edge} ≃ {S // S ∈ A.loops fun i => (E i).arc} :=
      ((ArcCode.placeMap fun i => Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4)).symm.finsetCongr).subtypeEquiv
        fun S => (A.map_mem_loops_iff (fun i => Equiv.sigmaEquivProd _ _) (fun i => (E i).arc_arc)
          (fun i => (T i).edge_edge) fun i x => edge_eq_arc (hE i) x).symm
    refine ⟨((Equiv.refl _).sumCongr ((Equiv.sigmaCongrRight fun i => finCongr (hfree i).symm).sumCongr
      g)).trans (ν.symm.trans τ₀), fun x => ?_⟩
    refine (hτ₀ _).trans ?_
    rw [comp_apply, Equiv.apply_symm_apply]
    rcases x with a | ⟨i, a⟩ | S <;> rfl

end Link

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) {d : ℕ} {k : Fin d → ℕ}
  {R : PictureRegion d} {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {rim : Fin 0 → PictureEnd} {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
  (hA : L.IsPiece R hole rim circle A.arc) (hT : ∀ i, (T i).IsPlanar)
  (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))

include hdisc hA hT in
/-- A drawn diagram is the piece outside some holes filled with the tangles in them; crossings
correspond by places and free circles by components. -/
theorem exists_fill_iso :
    ∃ σ : Fin (∑ i, (T i).numCrossings) ≃ Fin D.numCrossings,
      (∀ i x, V.crossingPoint (σ (finSigmaFinEquiv ⟨i, x⟩)) = point i x) ∧
      (∀ p, D.isPositive (σ p) = (A.orientedFill hA.isDirected T
        fun i => funext (hfill i).isInward_eq).isPositive p) ∧
      (∀ x, Sum.map (Prod.map σ id) id ((A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).edge x) =
        (VirtualTangleDiagram.ofLinkDiagram D).edge (Sum.map (Prod.map σ id) id x)) ∧
      ∃ τ : Fin A.numFreeCircles ⊕ (Σ i, Fin (T i).numFreeCircles) ⊕
          {S // S ∈ A.loops fun i => (T i).edge} ≃ Fin D.numFreeCircles,
        ∀ x, V.circleSet (τ x) = L.filledCircle ends hole rim circle circle' x := by
  have hQ := V.isTangleIn_ofLinkDiagram hA.proper.radius_pos hdisc
  obtain rfl : rim = fun o => o.elim0 := funext fun o => o.elim0
  exact Link.IsTangleIn.exists_fill_iso hA hT hfill hQ

include V hdisc hA hT hfill in
/-- A drawn diagram is the piece outside some holes filled with the tangles in them. -/
theorem isIso_fill :
    (A.fill fun i => (T i).toUnorientedVirtualTangleDiagram).IsIso
      (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram := by
  obtain ⟨σ, -, -, hedge, τ, -⟩ := V.exists_fill_iso hdisc hA hT hfill
  refine ⟨?_, σ, fun _ => false, ?_⟩
  · have := Fintype.card_congr τ
    simpa [ArcCode.fill, add_assoc, VirtualTangleDiagram.ofLinkDiagram] using this
  · have hf : (Sum.map (fun x : Fin (∑ i, (T i).numCrossings) × Fin 4 =>
        (σ x.1, x.2 + if false then 2 else 0)) id : _ → (Fin D.numCrossings × Fin 4) ⊕ Fin 0) =
        Sum.map (Prod.map σ id) id := by
      funext x; rcases x with ⟨a, b⟩ | o <;> simp
    intro φ x
    rw [show φ = Sum.map (Prod.map σ id) id from hf]
    exact hedge x

end LinkDiagram.Drawing

end Canon
