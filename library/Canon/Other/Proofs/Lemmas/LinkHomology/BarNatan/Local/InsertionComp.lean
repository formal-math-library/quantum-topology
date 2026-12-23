import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionExists
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# Insertions one after the other

An insertion into a disc followed by one of that disc into a diagram places a chain map as the
insertion of the small disc into the diagram does, up to homotopy and sign: the pieces of the two
steps glue to a piece round the small disc, whose holes are those of the one step in some order.

## Main results

* `Link.IsPiece.exists_holeEquiv`, `Link.HoleCut.toKobUpToSign_map_eq`;
* `DrawnTangle.Insertion.congr_map`, `DrawnTangle.Insertion.toKobUpToSign_map_map`.
-/

noncomputable section

open Set Function Sum

namespace Canon

open CategoryTheory BarNatan LinkHomology

/-- A hole of a proper region is not the disc of the region. -/
theorem PictureRegion.IsProper.hole_ne_disc {d : ℕ} {R : PictureRegion d} (h : R.IsProper)
    (i : Fin d) : R.hole i ≠ .disc R.centre R.radius := fun he => by
  have hmem := h.subset i
  rw [he] at hmem
  have hP := hmem (show (R.centre.1 + R.radius, R.centre.2) ∈ roundDisc R.centre R.radius by
    show (R.centre.1 + R.radius - R.centre.1) ^ 2 + (R.centre.2 - R.centre.2) ^ 2 ≤ R.radius ^ 2
    simp)
  simp [openRoundDisc] at hP

/-- The holes of a proper region are different. -/
theorem PictureRegion.IsProper.hole_injective {d : ℕ} {R : PictureRegion d} (h : R.IsProper) :
    Injective R.hole := fun i j hij => by
  by_contra hne
  have hdisj := h.disjoint hne
  dsimp only at hdisj
  rw [hij, disjoint_self] at hdisj
  cases hH : R.hole j with
  | crossing P => rw [hH] at hdisj; exact singleton_ne_empty P hdisj
  | disc c r =>
    rw [hH] at hdisj
    exact eq_empty_iff_forall_notMem.1 hdisj c
      (show (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg r])

namespace Link

/-- Two pieces in one disc with the same disc holes have the same holes. -/
theorem IsPiece.exists_holeEquiv {L : Link} {c₀ : ℝ × ℝ} {r₀ : ℝ} {d d₁ : ℕ}
    {k : Fin d → ℕ} {k₁ : Fin d₁ → ℕ} {l l₁ n n₁ : ℕ} {H : Fin d → PictureHole}
    {H₁ : Fin d₁ → PictureHole} {hole : ∀ i, Fin (k i) → PictureEnd}
    {hole₁ : ∀ i, Fin (k₁ i) → PictureEnd} {rim : Fin l → PictureEnd}
    {rim₁ : Fin l₁ → PictureEnd} {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {circle₁ : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3))}
    {arc : ArcCode.Point k l → ArcCode.Point k l}
    {arc₁ : ArcCode.Point k₁ l₁ → ArcCode.Point k₁ l₁}
    (h : L.IsPiece ⟨c₀, r₀, H⟩ hole rim circle arc)
    (h₁ : L.IsPiece ⟨c₀, r₀, H₁⟩ hole₁ rim₁ circle₁ arc₁)
    (hdisc : ∀ i c r, H i = .disc c r → ∃ j, H₁ j = .disc c r)
    (hdisc₁ : ∀ j c r, H₁ j = .disc c r → ∃ i, H i = .disc c r) :
    ∃ π : Fin d₁ ≃ Fin d, ∀ j, H (π j) = H₁ j := by
  have key : ∀ {d d₁ : ℕ} {k₁ : Fin d₁ → ℕ} {H : Fin d → PictureHole}
      {H₁ : Fin d₁ → PictureHole} {hole₁ : ∀ i, Fin (k₁ i) → PictureEnd},
      (∀ i c r, H i = .disc c r → ∃ j, H₁ j = .disc c r) →
      (∀ j c r, H₁ j = .disc c r → ∃ i, H i = .disc c r) →
      (show PictureRegion d₁ from ⟨c₀, r₀, H₁⟩).IsProper → (∀ j, L.IsHoleList (H₁ j) (hole₁ j)) →
      (∀ i j s t, L.shadow i s ∈ (show PictureRegion d from ⟨c₀, r₀, H⟩).interior →
        L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) →
      ∀ j, ∃ i, H i = H₁ j := by
    intro d d₁ k₁ H H₁ hole₁ hdisc hdisc₁ hR hlist hsimple j
    cases hj : H₁ j with
    | disc c r => exact hdisc₁ j c r hj
    | crossing P =>
      have hl := hlist j
      rw [hj] at hl
      obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := hl
      by_contra hno
      refine hz.ne (congrArg (· 2) (hsimple _ _ _ _ ?_ (hw.trans hu.symm)))
      rw [hw]
      refine ⟨hR.subset j (show P ∈ (H₁ j).carrier by rw [hj]; exact mem_singleton P),
        fun hmem => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      cases hiH : H i with
      | crossing Q =>
        simp only [PictureRegion.hole_mk, hiH] at hi
        exact hno ⟨i, hiH.trans (congrArg _ (mem_singleton_iff.1 hi).symm)⟩
      | disc c r =>
        obtain ⟨j', hj'⟩ := hdisc i c r hiH
        refine disjoint_left.1 (hR.disjoint (i := j) (j := j') fun e => ?_)
          (show P ∈ (H₁ j).carrier by rw [hj]; exact mem_singleton P)
          (show P ∈ (H₁ j').carrier by rw [hj', ← hiH]; exact hi)
        subst e
        simp [hj] at hj'
  choose σ hσ using key hdisc hdisc₁ h₁.proper h₁.isHoleList h.simple
  choose τ hτ using key hdisc₁ hdisc h.proper h.isHoleList h₁.simple
  exact ⟨⟨σ, τ, fun j => h₁.proper.hole_injective ((hτ _).trans (hσ j)),
    fun i => h.proper.hole_injective ((hσ _).trans (hτ i))⟩, hσ⟩

/-- A crossing as a filling. -/
@[reducible] def IsSlotList.holeFilling {L : Link} {P : ℝ × ℝ} {e : Fin 4 → PictureEnd}
    (h : L.IsSlotList P e) : L.HoleFilling (.crossing P) e :=
  ⟨crossingTangle (e 1).2, fun _ => P, fun _ => e, fun a => Fin.elim0 a,
    isPlanar_crossingTangle _, h.exists_isFilling⟩

/-- Two pairs of cuts by places along the same holes in two orders, with the same fillings, the
same maps there and the same circles, give one map of the filled diagrams up to homotopy and
sign. -/
theorem HoleCut.toKobUpToSign_map_eq {X Y : Link} {c : ℝ × ℝ} {r : ℝ}
    {rim : Fin 0 → PictureEnd} {F : X.HoleFilling (.disc c r) rim}
    {F' : Y.HoleFilling (.disc c r) rim} {d d₁ : ℕ} {k : Fin d → ℕ} {k₁ : Fin d₁ → ℕ}
    {A : ArcCode k 0} {A₁ : ArcCode k₁ 0} {H : Fin d → PictureHole} {H₁ : Fin d₁ → PictureHole}
    {e : ∀ i, Fin (k i) → PictureEnd} {e₁ : ∀ i, Fin (k₁ i) → PictureEnd}
    {p : ∀ i, X.HoleFilling (H i) (e i)} {p₁ : ∀ i, X.HoleFilling (H₁ i) (e₁ i)}
    {p' : ∀ i, Y.HoleFilling (H i) (e i)} {p₁' : ∀ i, Y.HoleFilling (H₁ i) (e₁ i)}
    (C : X.HoleCut F A H e p) (C' : Y.HoleCut F' A H e p')
    (C₁ : X.HoleCut F A₁ H₁ e₁ p₁) (C₁' : Y.HoleCut F' A₁ H₁ e₁ p₁')
    (hne : ∀ i, H i ≠ .disc c r) (hC₁ : C₁'.circle = C₁.circle)
    (hC : ∀ q m, C.circle q = range (Y.curve m) → C'.circle q = C.circle q)
    (f : ∀ i, (p i).code.bracket ℤ (p i).isPlanar ⟶ (p' i).code.bracket ℤ (p' i).isPlanar)
    (f₁ : ∀ i, (p₁ i).code.bracket ℤ (p₁ i).isPlanar ⟶ (p₁' i).code.bracket ℤ (p₁' i).isPlanar)
    (π : Fin d₁ ≃ Fin d)
    (h : ∀ j, k₁ j = k (π j) ∧ H₁ j = H (π j) ∧ HEq (e₁ j) (e (π j)) ∧
      HEq (p₁ j) (p (π j)) ∧ HEq (p₁' j) (p' (π j)) ∧ HEq (f₁ j) (f (π j))) :
    (toKobUpToSign ℤ).map (C₁.cut.map C₁'.cut F.isPlanar F'.isPlanar f₁) =
      (toKobUpToSign ℤ).map (C.cut.map C'.cut F.isPlanar F'.isPlanar f) := by
  obtain rfl : k₁ = fun j => k (π j) := funext fun j => (h j).1
  obtain rfl : H₁ = fun j => H (π j) := funext fun j => (h j).2.1
  obtain rfl : e₁ = fun j => e (π j) := funext fun j => eq_of_heq (h j).2.2.1
  obtain rfl : p₁ = fun j => p (π j) := funext fun j => eq_of_heq (h j).2.2.2.1
  obtain rfl : p₁' = fun j => p' (π j) := funext fun j => eq_of_heq (h j).2.2.2.2.1
  obtain rfl : f₁ = fun j => f (π j) := funext fun j => eq_of_heq (h j).2.2.2.2.2
  have hP := C.isPiece hne
  have hP' := C'.isPiece hne
  have hP₁ := C₁.isPiece fun j => hne (π j)
  have hP₁' := C₁'.isPiece fun j => hne (π j)
  obtain ⟨R, hfree⟩ := hP.exists_reindexing (π := π) hP₁
  have hfree' : ∀ a, C'.circle (R.free a) = C₁'.circle a := fun a => by
    obtain ⟨m, hm, -⟩ := (Set.ext_iff.1 hP₁'.range_circle _).1 ⟨a, rfl⟩
    have he : C.circle (R.free a) = C₁'.circle a := (hfree a).trans (congrFun hC₁ a).symm
    exact (hC _ m (he.trans hm)).trans he
  have hI := hP.isReindexing (fun i => (p i).isFilling) F.isTangleIn hfree
    C₁.crossingPoint_cut C₁.circle_cut C.crossingPoint_cut C.circle_cut
  have hI' := hP'.isReindexing (fun i => (p' i).isFilling) F'.isTangleIn hfree'
    C₁'.crossingPoint_cut C₁'.circle_cut C'.crossingPoint_cut C'.circle_cut
  exact BarNatan.toKobUpToSign_map_eq
    (((hI.map_eq_or_eq_neg hI' (hT := fun i => (p i).isPlanar) (hT' := fun i => (p' i).isPlanar)
      F.isPlanar F'.isPlanar f).imp (fun e => ⟨Homotopy.ofEq e.symm⟩)
      fun e => ⟨Homotopy.ofEq (by rw [e, neg_neg])⟩))

end Link

namespace DrawnTangle.Insertion

variable {b l : ℕ} {X Y X₀ Y₀ : DrawnDiagram} {c c₁ c₂ : ℝ × ℝ} {r r₁ r₂ : ℝ}
  {W W' : DrawnTangle b} {Z Z' : DrawnTangle l} {U U' : DrawnTangle 0}

/-- An insertion for agreeing links places chain maps in the same way. -/
@[simp] theorem congr_map (I : Insertion X₀ Y₀ c c₁ r r₁ W W' Z Z')
    (hX : X₀.link.AgreesOn X.link (roundDisc c₁ r₁))
    (hY : Y₀.link.AgreesOn Y.link (roundDisc c₁ r₁)) (f : W.MapTo W') :
    (I.congr hX hY).map f = I.map f :=
  rfl

/-- **Insertions compose**: an insertion into a disc followed by one into a diagram is, on chain
maps up to homotopy and sign, any insertion of the small disc into the diagram. -/
theorem toKobUpToSign_map_map (I : Insertion X Y c c₁ r r₁ W W' Z Z')
    (J : Insertion X Y c₁ c₂ r₁ r₂ Z Z' U U') (K : Insertion X Y c c₂ r r₂ W W' U U')
    (f : W.MapTo W') :
    (toKobUpToSign ℤ).map (J.map (I.map f)) = (toKobUpToSign ℤ).map (K.map f) := by
  let count : Fin (J.numOutside + 1) → ℕ := Fin.cons (I.numOutside + 1) fun _ => 1
  let k' : ∀ i, Fin (count i) → ℕ :=
    Fin.cases (motive := fun i => Fin (count i) → ℕ) (Fin.cons b fun _ => 4) fun _ _ => 4
  let H' : ∀ i, Fin (count i) → PictureHole :=
    Fin.cases (motive := fun i => Fin (count i) → PictureHole)
      (Fin.cons (.disc c r) fun x => .crossing (I.outside x)) fun y _ => .crossing (J.outside y)
  let e' : ∀ i j, Fin (k' i j) → PictureEnd :=
    Fin.cases (motive := fun i => ∀ j, Fin (k' i j) → PictureEnd)
      (Fin.cases W.rim I.outsideEnds) fun y _ => J.outsideEnds y
  let E : ∀ i, ArcCode (k' i) ((Fin.cons l fun _ => 4 : Fin (J.numOutside + 1) → ℕ) i) :=
    Fin.cases (motive := fun i =>
      ArcCode (k' i) ((Fin.cons l fun _ => 4 : Fin (J.numOutside + 1) → ℕ) i))
      I.arcs fun _ => ArcCode.radial 4
  let S : ∀ i j, X.link.HoleFilling (H' i j) (e' i j) :=
    Fin.cases (motive := fun i => ∀ j, X.link.HoleFilling (H' i j) (e' i j))
      (W.fillings I.isOver rfl I.isSlotList) fun y _ => (J.isSlotList y).holeFilling
  let S' : ∀ i j, Y.link.HoleFilling (H' i j) (e' i j) :=
    Fin.cases (motive := fun i => ∀ j, Y.link.HoleFilling (H' i j) (e' i j))
      (W'.fillings I.isOver' I.rim_eq I.isSlotList') fun y _ => (J.isSlotList' y).holeFilling
  let g : ∀ i j, (S i j).code.bracket ℤ (S i j).isPlanar ⟶
      (S' i j).code.bracket ℤ (S' i j).isPlanar :=
    Fin.cases (motive := fun i => ∀ j, (S i j).code.bracket ℤ (S i j).isPlanar ⟶
        (S' i j).code.bracket ℤ (S' i j).isPlanar)
      (f.family fun x => (I.outsideEnds x 1).2)
      fun y _ => 𝟙 ((crossingTangle (J.outsideEnds y 1).2).bracket ℤ (isPlanar_crossingTangle _))
  let P := Z.fillings J.isOver rfl J.isSlotList
  let P' := Z'.fillings J.isOver' J.rim_eq J.isSlotList'
  have hkept : ∀ (L : Link) (y : Fin J.numOutside), L.RefinesHole (.crossing (J.outside y))
      (J.outsideEnds y) (fun _ : Fin 1 => .crossing (J.outside y)) (fun _ => J.outsideEnds y)
      (fun a => (Fin.cast rfl a : Fin 0).elim0) (ArcCode.radial 4).arc := fun _ y =>
    .inr ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun j x => rfl⟩, rfl⟩
  let D : ∀ i, X.link.HoleCut (P i) (E i) (H' i) (e' i) (S i) :=
    Fin.cases (motive := fun i => X.link.HoleCut (P i) (E i) (H' i) (e' i) (S i)) I.holeCut
      fun y => ((hkept X.link y).nonempty_holeCut (J.isSlotList y).holeFilling
        fun _ => (J.isSlotList y).holeFilling).some
  let D' : ∀ i, Y.link.HoleCut (P' i) (E i) (H' i) (e' i) (S' i) :=
    Fin.cases (motive := fun i => Y.link.HoleCut (P' i) (E i) (H' i) (e' i) (S' i)) I.holeCut'
      fun y => ((hkept Y.link y).nonempty_holeCut (J.isSlotList' y).holeFilling
        fun _ => (J.isSlotList' y).holeFilling).some
  obtain ⟨C, hcirc, hR⟩ := J.holeCut.exists_refined_circle
    (fun i => J.isPiece.proper.hole_ne_disc i) D
  obtain ⟨C', hcirc', hR'⟩ := J.holeCut'.exists_refined_circle
    (fun i => J.isPiece'.proper.hole_ne_disc i) D'
  have hrefined : X.link.IsRefinedPiece
      ⟨c₂, r₂, Fin.cons (.disc c₁ r₁) fun x => .crossing (J.outside x)⟩ J.arcs
      (Fin.cases Z.rim J.outsideEnds) U.rim J.arcCircle H' E e' fun i => (D i).circle :=
    ⟨J.isPiece, fun i => (D i).refines⟩
  have hne : ∀ p, H' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 ≠ .disc c₂ r₂ :=
    fun p => (Link.isProper_refine J.isPiece.proper hrefined.refines).hole_ne_disc p
  -- the holes of the one step are those of the two steps
  have hdisc : ∀ p c' r', H' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 =
      .disc c' r' → ∃ j, (Fin.cons (.disc c r) fun x => .crossing (K.outside x) :
        Fin (K.numOutside + 1) → PictureHole) j = .disc c' r' := fun p c' r' => by
    generalize finSigmaFinEquiv.symm p = q
    obtain ⟨i, j⟩ := q
    revert j
    refine Fin.cases (fun j => ?_) (fun y j h => PictureHole.noConfusion h) i
    refine Fin.cases (fun h => ⟨0, h⟩) (fun x h => PictureHole.noConfusion h) j
  obtain ⟨π, hπ⟩ := (C.isPiece hne).exists_holeEquiv K.isPiece hdisc fun j c' r' => by
    refine Fin.cases (fun h => ?_) (fun x h => PictureHole.noConfusion h) j
    refine ⟨finSigmaFinEquiv ⟨0, (0 : Fin (I.numOutside + 1))⟩, ?_⟩
    have key : ∀ q : Σ i, Fin (count i), q = ⟨0, (0 : Fin (I.numOutside + 1))⟩ →
        H' q.1 q.2 = .disc c' r' := by rintro _ rfl; exact h
    exact key _ (Equiv.symm_apply_apply _ _)
  have hsum : (toKobUpToSign ℤ).map (J.map (I.map f)) = (toKobUpToSign ℤ).map
      (C.cut.map C'.cut U.isPlanar U'.isPlanar
        fun p => g (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) := by
    have hF : (fun i => (D i).cut.map (D' i).cut (P i).isPlanar (P' i).isPlanar (g i)) =
        (I.map f).family fun x => (J.outsideEnds x 1).2 := funext fun i => by
      refine Fin.cases ?_ (fun y => ?_) i
      · rfl
      · have : Subsingleton (Fin (P' y.succ).code.numCrossings) :=
          inferInstanceAs (Subsingleton (Fin 1))
        have : IsEmpty (Fin (P' y.succ).code.numFreeCircles) :=
          inferInstanceAs (IsEmpty (Fin 0))
        show (D y.succ).cut.map (D' y.succ).cut _ _ (fun _ =>
            𝟙 ((crossingTangle (J.outsideEnds y 1).2).bracket ℤ (isPlanar_crossingTangle _))) =
          𝟙 ((crossingTangle (J.outsideEnds y 1).2).bracket ℤ (isPlanar_crossingTangle _))
        rw [show (D' y.succ).cut = (D y.succ).cut from BarNatan.Cut.eq_of_subsingleton _ _]
        exact BarNatan.Cut.map_id _ _
    have h := hR.map_eq_or_eq_neg hR' (hS := fun i j => (S i j).isPlanar)
      (hS' := fun i j => (S' i j).isPlanar) (fun i => (P i).isPlanar) (fun i => (P' i).isPlanar)
      U.isPlanar U'.isPlanar g
    rw [hF] at h
    exact (toKobUpToSign_map_eq (h.imp (fun e => ⟨Homotopy.ofEq e⟩)
      fun e => ⟨Homotopy.ofEq e⟩)).symm
  have hend : ∀ (q : Σ i, Fin (count i)) o, ∃ m, (e' q.1 q.2 o).1 ∈ range (X.link.curve m) := by
    intro q
    obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
    exact (Link.isHoleList_refinedEnds J.isPiece.isHoleList hrefined.refines p).mem_image
  refine hsum.trans (Link.HoleCut.toKobUpToSign_map_eq C C' K.holeCut K.holeCut' hne rfl
    (fun q m hm => ?_) _ _ π fun j => ?_).symm
  · rw [hcirc, hcirc'] at *
    obtain ⟨m₀, hm₀, -⟩ := (Set.ext_iff.1
      (hrefined.isPiece_comp ((J.arcs.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _))).range_circle
        _).1 ⟨q, rfl⟩
    change X.link.refinedCircle e' (Fin.cases Z.rim J.outsideEnds) U.rim J.arcCircle
      (fun i => (D i).circle) _ = _ at hm hm₀
    show Y.link.refinedCircle e' (Fin.cases Z.rim J.outsideEnds) U.rim J.arcCircle
      (fun i => (D' i).circle) _ = X.link.refinedCircle e' (Fin.cases Z.rim J.outsideEnds) U.rim
        J.arcCircle (fun i => (D i).circle) _
    revert hm hm₀
    generalize ((J.arcs.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _)) q = z
    rcases z with a | ⟨i, a⟩ | S₀
    · intros; rfl
    · revert a
      refine Fin.cases (fun a _ _ => rfl) (fun y a => (Fin.cast rfl a : Fin 0).elim0) i
    · intro hm hm₀
      refine (Link.loopCircle_eq_of_range_eq (hm.symm.trans hm₀) hm₀ fun z _ => ?_).trans hm₀.symm
      rcases z with ⟨i, ⟨j, o⟩ | o⟩ | ⟨i, o⟩ | o
      · exact hend ⟨i, j⟩ o
      · exact (J.isPiece.isHoleList i).mem_image o
      · exact (J.isPiece.isHoleList i).mem_image o
      · exact o.elim0
  · have hj := hπ j
    have key : ∀ {q q' : ℝ × ℝ} {t t' : Fin 4 → PictureEnd} (hq : X.link.IsSlotList q t)
        (hq' : Y.link.IsSlotList q t) (hr : X.link.IsSlotList q' t')
        (hr' : Y.link.IsSlotList q' t'), q = q' → 4 = 4 ∧
          PictureHole.crossing q = PictureHole.crossing q' ∧ HEq t t' ∧
          HEq hq.holeFilling hr.holeFilling ∧ HEq hq'.holeFilling hr'.holeFilling ∧
          HEq (𝟙 ((crossingTangle (t 1).2).bracket ℤ (isPlanar_crossingTangle _)))
            (𝟙 ((crossingTangle (t' 1).2).bracket ℤ (isPlanar_crossingTangle _))) := by
      rintro q _ t t' hq hq' hr hr' rfl
      obtain rfl : t = t' := Link.IsSlotList.unique hq hr
      exact ⟨rfl, rfl, .rfl, .rfl, .rfl, .rfl⟩
    suffices H : ∀ z : Σ i, Fin (count i),
        H' z.1 z.2 = (Fin.cons (.disc c r) fun x => .crossing (K.outside x) :
          Fin (K.numOutside + 1) → PictureHole) j →
        (Fin.cons b fun _ => 4 : Fin (K.numOutside + 1) → ℕ) j = k' z.1 z.2 ∧
          (Fin.cons (.disc c r) fun x => .crossing (K.outside x) :
            Fin (K.numOutside + 1) → PictureHole) j = H' z.1 z.2 ∧
          HEq (Fin.cases (motive := fun i =>
              Fin ((Fin.cons b fun _ => 4 : Fin (K.numOutside + 1) → ℕ) i) → PictureEnd)
            W.rim K.outsideEnds j) (e' z.1 z.2) ∧
          HEq (W.fillings K.isOver rfl K.isSlotList j) (S z.1 z.2) ∧
          HEq (W'.fillings K.isOver' K.rim_eq K.isSlotList' j) (S' z.1 z.2) ∧
          HEq (f.family (fun x => (K.outsideEnds x 1).2) j) (g z.1 z.2) from H _ hj
    rintro ⟨i, a⟩
    revert a
    refine Fin.cases (fun a => ?_) (fun y a => ?_) i
    · refine Fin.cases (fun h => ?_) (fun x h => ?_) a <;> revert h <;>
        refine Fin.cases (fun h => ?_) (fun w h => ?_) j
      · exact ⟨rfl, rfl, .rfl, .rfl, .rfl, .rfl⟩
      · exact PictureHole.noConfusion h
      · exact PictureHole.noConfusion h
      · exact key (K.isSlotList w) (K.isSlotList' w) (I.isSlotList x) (I.isSlotList' x)
          (PictureHole.crossing.inj h).symm
    · revert a
      refine Fin.cases (fun a h => ?_) (fun w a h => ?_) j
      · exact PictureHole.noConfusion h
      · exact key (K.isSlotList w) (K.isSlotList' w) (J.isSlotList y) (J.isSlotList' y)
          (PictureHole.crossing.inj h).symm

/-- An insertion followed by one of agreeing links into their diagrams has a composite insertion,
when these links agree outside the small disc. -/
theorem exists_composite (I : Insertion X₀ Y₀ c c₁ r r₁ W W' Z Z')
    (J : Insertion X Y c₁ c₂ r₁ r₂ Z Z' X.asTangle Y.asTangle)
    (hX : X₀.link.AgreesOn X.link (roundDisc c₁ r₁))
    (hY : Y₀.link.AgreesOn Y.link (roundDisc c₁ r₁))
    (hag : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ) :
    ∃ K : Insertion X Y c c₂ r r₂ W W' X.asTangle Y.asTangle, ∀ f : W.MapTo W',
      (toKobUpToSign ℤ).map (K.map f) = (toKobUpToSign ℤ).map (J.map (I.map f)) := by
  obtain ⟨K⟩ := exists_insertion hag (I.congr hX hY).isOver (I.congr hX hY).isOver' I.rim_eq
    J.isOver_big J.isOver_big' J.rim_eq' fun Q hQ => J.isPiece.proper.subset 0
      (le_of_lt (α := ℝ) (I.isPiece.proper.subset 0 hQ))
  refine ⟨K, fun f => ?_⟩
  rw [← (I.congr hX hY).toKobUpToSign_map_map J K f, congr_map]

end DrawnTangle.Insertion

end Canon

end
