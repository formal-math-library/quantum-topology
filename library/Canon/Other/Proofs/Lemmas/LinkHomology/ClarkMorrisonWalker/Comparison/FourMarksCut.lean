import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SingletonPieces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.OpenSeam
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Interchange

/-!
# Cutting a surface along the curves of four marks

A surface from a markless diagram to one with four alternating marks on a circle has two seams
ending in these, and they pair the marks by rows or by columns. Either way three boundary curves
run along the intervals and these seams. Cut along parallels of them, the surface is one with
fewer seams, having three circles at the top, under a collar.

## Main definitions

* `ClarkMorrisonWalker.FourMarks.collar`, `ClarkMorrisonWalker.FourMarks.cut`.

## Main results

* `ClarkMorrisonWalker.FourMarks.exists_paired`,
  `ClarkMorrisonWalker.FourMarks.isHomeomorphic_cut_stack`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.FourMarks

open BarNatan ComponentData Sum DisorientedSurface LocalPictures Relation

/-- The seam at a mark when seams join marks of one row (`p`) or of one column. -/
def seamIndex (p : Bool) (m : Bool × Bool) : Bool :=
  cond p m.1 m.2

/-- A mark on each of the two seams. -/
def seamMark (p i : Bool) : Bool × Bool :=
  cond p (i, false) (false, i)

/-- The boundary curve of a side of one of the two seams: two small ones and a large one. -/
def curveOf (p : Bool) (x : Bool × Bool) : Fin 3 :=
  if x.2 = p then cond x.1 1 0 else 2

/-- The number of sides of marks on a curve. -/
def curveSides (c : Fin 3) : ℕ :=
  if c = 2 then 4 else 2

/-- The collar of the three curves. -/
def collar (p : Bool) : DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks :=
  ofPieces (Z := Bool) (Sum.elim Empty.elim (seamIndex p)) (by cases p <;> decide)
    (by cases p <;> decide) (Sum.elim id (Sum.elim Empty.elim (curveOf p)))
    (by cases p <;> decide)

variable {X Y : DisorientedSmoothing} [IsEmpty X.Mark] [IsEmpty Y.Mark]
  (W : DisorientedSurface X (DisorientedSmoothing.disjointUnion Y fourMarks))

/-- The seam of the surface at the mark of one of the two seams. -/
def seamAt (p i : Bool) : W.Seam :=
  W.seamOf (inr (inr (seamMark p i)))

/-- The seams join the marks in the given pattern. -/
structure IsPaired (p : Bool) : Prop where
  seamOf_eq : ∀ m, W.seamOf (inr (inr m)) = seamAt W p (seamIndex p m)
  ne : seamAt W p false ≠ seamAt W p true

omit [IsEmpty X.Mark] [IsEmpty Y.Mark] in
/-- The two marks of a seam are in one row or one column, and so are the other two. -/
theorem exists_paired [IsEmpty X.Mark] [IsEmpty Y.Mark] : ∃ p, IsPaired W p := by
  classical
  have hmate : ∀ m : Bool × Bool, ∃ m', W.mate (inr (inr m)) = inr (inr m') ∧
      (m' = (!m.1, m.2) ∨ m' = (m.1, !m.2)) := by
    intro m
    have he := W.isEntry_mate (inr (inr m))
    rcases h : W.mate (inr (inr m)) with x | x | m'
    · exact isEmptyElim x
    · exact isEmptyElim x
    · refine ⟨m', rfl, ?_⟩
      rw [h] at he
      have key : ∀ m m' : Bool × Bool, (!(m'.1 == m'.2)) = !!(m.1 == m.2) →
          m' = (!m.1, m.2) ∨ m' = (m.1, !m.2) := by decide
      exact key m m' he
  have hiff : ∀ m m', W.seamOf (inr (inr m)) = W.seamOf (inr (inr m')) ↔
      m = m' ∨ W.mate (inr (inr m)) = inr (inr m') := fun m m' => by
    rw [eq_comm, W.seamOf_eq_iff]
    simp [eq_comm]
  obtain ⟨n, hn, hn'⟩ := hmate (false, false)
  obtain ⟨k, hk, hk'⟩ := hmate (true, true)
  have hsym : W.mate (inr (inr n)) = inr (inr (false, false)) := by rw [← hn, W.mate_mate]
  have hsym' : W.mate (inr (inr k)) = inr (inr (true, true)) := by rw [← hk, W.mate_mate]
  have hnk : n ≠ k := fun e => by
    subst e
    exact absurd (hsym.symm.trans hsym') (by simp)
  refine ⟨decide (n = (false, true)), ⟨fun m => ?_, fun e => ?_⟩⟩
  · rw [seamAt, hiff]
    rcases hn' with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp at hnk hn hk hsym hsym' ⊢ <;>
      rcases m with ⟨⟨⟩, ⟨⟩⟩ <;> simp [seamIndex, seamMark, hn, hk, hsym, hsym']
  · rw [seamAt, seamAt, hiff] at e
    rcases hn' with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp at hnk hn hk hsym hsym' e <;>
      simp [seamMark, hn] at e

variable (p : Bool)

/-- The seams that do not end in the four marks. -/
abbrev KeptSeam : Type :=
  {w : W.Seam // w ≠ seamAt W p false ∧ w ≠ seamAt W p true}

/-- The atoms after the cut: the sides of the two seams go to their curves. -/
def cutAtom : SurfaceAtom X (DisorientedSmoothing.disjointUnion Y fourMarks) W.Seam →
    SurfaceAtom X (DisorientedSmoothing.disjointUnion Y (DisorientedSmoothing.ofCircles (Fin 3)))
      (KeptSeam W p) :=
  Sum.map id (Sum.elim (inl ∘ Sum.elim inl fun c : Empty => c.elim) fun x =>
    if h : x.1 = seamAt W p false then inl (inr (curveOf p (false, x.2)))
    else if h' : x.1 = seamAt W p true then inl (inr (curveOf p (true, x.2)))
    else inr (⟨x.1, h, h'⟩, x.2))

variable {W p}

omit [IsEmpty X.Mark] [IsEmpty Y.Mark] in
/-- The side of a seam at a mark goes to its curve. -/
theorem cutAtom_sideAtom (hp : IsPaired W p) (m : Bool × Bool) (b : Bool) :
    cutAtom W p (sideAtom W.seamOf (inr (inr m), b)) =
      inr (inl (inr (curveOf p (seamIndex p m, b)))) := by
  simp only [cutAtom, sideAtom, Sum.map_inr, Sum.elim_inr, hp.seamOf_eq]
  cases seamIndex p m <;> simp [hp.ne.symm]

/-- Atoms on one boundary curve are those that go to one atom. -/
theorem cutAtom_eq_iff (hp : IsPaired W p)
    (a b : SurfaceAtom X (DisorientedSmoothing.disjointUnion Y fourMarks) W.Seam) :
    cutAtom W p a = cutAtom W p b ↔ EqvGen (IntervalStep W.seamOf) a b := by
  constructor
  · intro h
    have hbig : EqvGen (IntervalStep W.seamOf)
        (inr (inr (seamAt W p false, !p))) (inr (inr (seamAt W p true, !p))) := by
      refine .rel _ _ ⟨(inr (inr (seamMark p false)), !p), rfl, ?_⟩
      have : boundaryInterval X (DisorientedSmoothing.disjointUnion Y fourMarks)
          (inr (inr (seamMark p false)), !p) = (inr (inr (seamMark p true)), !p) := by
        cases p <;> rfl
      rw [this]; rfl
    rcases a with a | (a | a) | ⟨w, i⟩ <;> rcases b with b | (b | b) | ⟨v, j⟩ <;>
      first | exact a.elim | exact b.elim | skip
    all_goals simp only [cutAtom, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, id_eq] at h
    all_goals try split_ifs at h
    all_goals simp at h
    all_goals subst_vars
    all_goals try exact .refl _
    all_goals revert h
    all_goals cases p <;> cases i <;> cases j <;> simp [curveOf] <;>
      first
        | exact .refl _
        | exact hbig
        | exact .symm _ _ hbig
        | (rintro rfl; exact .refl _)
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨⟨m, i⟩, rfl, rfl⟩ := h
      rcases m with m | m | m
      · exact isEmptyElim m
      · exact isEmptyElim m
      · have key : ∀ (p : Bool) (m : Bool × Bool) (i : Bool),
            curveOf p (seamIndex p m, i) = curveOf p (seamIndex p (fourMarks.interval (m, i)).1,
              (fourMarks.interval (m, i)).2) := by decide
        have e : boundaryInterval X (DisorientedSmoothing.disjointUnion Y fourMarks)
            (inr (inr m), i) = (inr (inr (fourMarks.interval (m, i)).1),
              (fourMarks.interval (m, i)).2) := rfl
        rw [e, cutAtom_sideAtom hp, cutAtom_sideAtom hp, key p m i]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A region contains every atom that goes to the atom of one of its own. -/
theorem mem_of_cutAtom_eq (hp : IsPaired W p)
    {q : ComponentData (SurfaceAtom X (DisorientedSmoothing.disjointUnion Y fourMarks) W.Seam)}
    (hq : q ∈ W.regions) {a b}
    (h : cutAtom W p a = cutAtom W p b) : a ∈ q.boundary ↔ b ∈ q.boundary := by
  have hclosed := (W.isRegion q hq).1
  have key : ∀ u v, EqvGen (IntervalStep W.seamOf) u v → (u ∈ q.boundary ↔ v ∈ q.boundary) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨x, rfl, rfl⟩ := h
      constructor <;> intro hx
      · simpa [regionSides] using hclosed x (by simpa [regionSides] using hx)
      · simpa [regionSides, boundaryInterval_boundaryInterval] using
          hclosed (boundaryInterval _ _ x) (by simpa [regionSides] using hx)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key a b ((cutAtom_eq_iff hp a b).1 h)

/-- The sides of marks on a region are those of its curves among the three. -/
theorem card_regionSides (hp : IsPaired W p)
    {q : ComponentData (SurfaceAtom X (DisorientedSmoothing.disjointUnion Y fourMarks) W.Seam)}
    (hq : q ∈ W.regions) :
    ((regionSides W.seamOf q).card : ℤ) = ∑ c ∈ Finset.univ.filter (fun c : Fin 3 =>
      inr (inl (inr c)) ∈ q.boundary.image (cutAtom W p)), (curveSides c : ℤ) := by
  classical
  set C := Finset.univ.filter (fun c : Fin 3 =>
      inr (inl (inr c)) ∈ q.boundary.image (cutAtom W p)) with hC
  have hcard : (regionSides W.seamOf q).card =
      (Finset.univ.filter fun x : (Bool × Bool) × Bool =>
        curveOf p (seamIndex p x.1, x.2) ∈ C).card := by
    refine (Finset.card_bij (fun x _ => ((inr (inr x.1) : X.Mark ⊕ Y.Mark ⊕ Bool × Bool), x.2))
      (fun x hx => ?_) (fun x _ y _ e => by simpa [Prod.ext_iff] using e) ?_).symm
    · simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hx
      obtain ⟨a, ha, e⟩ := hx
      simp only [regionSides, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_of_cutAtom_eq hp hq (e.trans (cutAtom_sideAtom hp x.1 x.2).symm)).1 ha
    · rintro ⟨m | m | m, i⟩ hx
      · exact isEmptyElim m
      · exact isEmptyElim m
      · refine ⟨(m, i), ?_, rfl⟩
        simp only [regionSides, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨_, hx, cutAtom_sideAtom hp m i⟩
  have key : ∀ (p : Bool) (C : Finset (Fin 3)), (Finset.univ.filter
      fun x : (Bool × Bool) × Bool => curveOf p (seamIndex p x.1, x.2) ∈ C).card =
        ∑ c ∈ C, curveSides c := by
    decide
  rw [hcard, key p C]
  push_cast
  rfl

variable (W p) in
/-- The surface cut along the three curves. -/
def cut (hp : IsPaired W p) : DisorientedSurface X
    (DisorientedSmoothing.disjointUnion Y (DisorientedSmoothing.ofCircles (Fin 3))) where
  Seam := KeptSeam W p
  seamOf m := isEmptyElim m
  card_ends_le w := by simp [Finset.eq_empty_of_isEmpty]
  card_entries_eq w := by simp [Finset.eq_empty_of_isEmpty]
  regions := W.regions.map fun q => ⟨q.boundary.image (cutAtom W p),
    q.degree + ∑ c ∈ Finset.univ.filter (fun c : Fin 3 =>
      inr (inl (inr c)) ∈ q.boundary.image (cutAtom W p)), (curveSides c : ℤ), q.dots⟩
  countP_eq_one a := by
    classical
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    obtain ⟨b, rfl⟩ : ∃ b, cutAtom W p b = a := by
      rcases a with a | (a | c) | ⟨⟨w, h, h'⟩, i⟩
      · exact ⟨inl a, rfl⟩
      · exact ⟨inr (inl (inl a)), rfl⟩
      · have key : ∀ (p : Bool) (c : Fin 3), ∃ x : (Bool × Bool) × Bool,
            curveOf p (seamIndex p x.1, x.2) = c := by decide
        obtain ⟨⟨m, i⟩, rfl⟩ := key p c
        exact ⟨_, cutAtom_sideAtom hp m i⟩
      · exact ⟨inr (inr (w, i)), by simp [cutAtom, h, h']⟩
    rw [← W.countP_eq_one b]
    refine Multiset.countP_congr rfl fun q hq => propext ⟨fun h => ?_, fun h =>
      Finset.mem_image_of_mem _ h⟩
    obtain ⟨b', hb', e⟩ := Finset.mem_image.1 h
    exact (mem_of_cutAtom_eq hp hq e).1 hb'
  isRegion r hr := by
    classical
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨-, g, hg⟩ := W.isRegion q hq
    refine isRegion_of_markless _ (g := g) ?_
    have hcurve : (q.boundary.image (boundaryCurve W.seamOf)).card =
        (q.boundary.image (cutAtom W p)).card := by
      have hfib : boundaryCurve W.seamOf = (fun n => Finset.univ.filter fun b =>
          cutAtom W p b = n) ∘ cutAtom W p := by
        funext a
        ext b
        simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        rw [← cutAtom_eq_iff hp, eq_comm]
      rw [hfib, ← Finset.image_image]
      refine Finset.card_image_of_injOn fun n hn n' _ e => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
      have := (Finset.ext_iff.1 e a).1 (by simp)
      simpa using this
    show q.degree + _ = 4 * (2 - 2 * (g : ℤ) - ((q.boundary.image (cutAtom W p)).card : ℤ))
    rw [← hcurve, ← card_regionSides hp hq]
    exact hg

/-- Boundary curves are the fibres of a classifier that intervals respect and that separates
only atoms which no single interval joins. -/
theorem boundaryCurve_eq_filter {S T : DisorientedSmoothing} {Z N : Type} [Fintype Z]
    [DecidableEq N] (o : S.Mark ⊕ T.Mark → Z) (κ : SurfaceAtom S T Z → N)
    (hstep : ∀ x, κ (sideAtom o (boundaryInterval S T x)) = κ (sideAtom o x))
    (hconn : ∀ a b, κ a = κ b → a = b ∨
      ∃ x, sideAtom o x = a ∧ sideAtom o (boundaryInterval S T x) = b)
    (a : SurfaceAtom S T Z) :
    boundaryCurve o a = Finset.univ.filter fun b => κ a = κ b := by
  ext b
  simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel u v h => obtain ⟨x, rfl, rfl⟩ := h; exact (hstep x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rcases hconn a b h with rfl | ⟨x, hx⟩
    · exact .refl _
    · exact .rel _ _ ⟨x, hx⟩

/-- The boundary curves of the collar. -/
theorem boundaryCurve_collar (p : Bool)
    (a : SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks Bool) :
    boundaryCurve (Sum.elim Empty.elim (seamIndex p)) a = Finset.univ.filter fun b =>
      Sum.elim inl (Sum.elim Empty.elim (inr ∘ curveOf p)) a =
        (Sum.elim inl (Sum.elim Empty.elim (inr ∘ curveOf p)) b : Fin 3 ⊕ Fin 3) :=
  boundaryCurve_eq_filter _ _ (by cases p <;> decide) (by cases p <;> decide) a

/-- The regions of the collar: a cylinder to each curve, less its sides of marks. -/
theorem regions_collar (p : Bool) :
    (collar p).regions = (Finset.univ : Finset (Fin 3)).val.map fun c =>
      (⟨Finset.univ.filter fun a =>
          Sum.elim id (Sum.elim Empty.elim (curveOf p)) a = c, -(curveSides c : ℤ), 0⟩ :
        ComponentData (SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks Bool)) := by
  have himg : (Finset.univ.image (Sum.elim id (Sum.elim Empty.elim (curveOf p)) :
      SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks Bool → Fin 3)) =
      Finset.univ := by
    cases p <;> decide
  unfold collar ofPieces
  dsimp only
  rw [himg]
  refine Multiset.map_congr rfl fun c _ => ComponentData.ext rfl ?_ rfl
  show 4 * (2 - _) - _ = -(curveSides c : ℤ)
  rw [funext (boundaryCurve_collar p)]
  revert p c
  decide +kernel

/-- The surface cut along the curves, under the collar, is the surface. -/
theorem isHomeomorphic_cut_stack (hp : IsPaired W p) :
    ((cut W p hp).stack ((DisorientedSurface.refl Y).sideBySide (collar p))).IsHomeomorphic W := by
  set f := cut W p hp
  set g := (DisorientedSurface.refl Y).sideBySide (collar p) with hg
  have : IsEmpty (DisorientedSmoothing.disjointUnion Y
      (DisorientedSmoothing.ofCircles (Fin 3))).Mark :=
    inferInstanceAs (IsEmpty (Y.Mark ⊕ Empty))
  let k : KeptSeam W p ⊕ (Y.Mark ⊕ Bool) → W.Seam :=
    Sum.elim Subtype.val (Sum.elim (fun m => isEmptyElim m) (seamAt W p))
  let e : f.StackedSeam g ≃ W.Seam := (stackedSeamEquiv f g).symm.trans
    { toFun := k
      invFun := fun w =>
        if h : w = seamAt W p false then inr (inr false)
        else if h' : w = seamAt W p true then inr (inr true) else inl ⟨w, h, h'⟩
      left_inv := by
        rintro (⟨w, h, h'⟩ | m | i)
        · exact (dif_neg h).trans (dif_neg h')
        · exact isEmptyElim (show Y.Mark from m)
        · cases i
          · exact dif_pos rfl
          · exact (dif_neg hp.ne.symm).trans (dif_pos rfl)
      right_inv := fun w => by
        by_cases h : w = seamAt W p false
        · simp only [dif_pos h]; exact h.symm
        · by_cases h' : w = seamAt W p true
          · simp only [dif_neg h, dif_pos h']; exact h'.symm
          · simp only [dif_neg h, dif_neg h']; rfl }
  refine ⟨e, ?_, ?_⟩
  · rintro (m | m | m)
    · exact isEmptyElim m
    · exact isEmptyElim m
    · show seamAt W p (seamIndex p m) = _
      exact (hp.seamOf_eq m).symm
  let ν : f.StackAtom g → SurfaceAtom X (DisorientedSmoothing.disjointUnion Y
      (DisorientedSmoothing.ofCircles (Fin 3))) (KeptSeam W p) :=
    Sum.elim inl (Sum.elim (inr ∘ inl) fun u => cutAtom W p (inr (Sum.map id (Prod.map e id) u)))
  have hout : ν ∘ outerAtom f g = cutAtom W p ∘ renameSeams e := by
    funext a; rcases a with a | a | a <;> rfl
  have hlow : ∀ a, ν (lowerAtom f g a) = a := by
    rintro (a | a | ⟨⟨w, h, h'⟩, i⟩)
    · rfl
    · rfl
    · show cutAtom W p (inr (inr (w, i))) = _
      simp [cutAtom, h, h']
      rfl
  have hcurve : ∀ i b, ν (upperAtom f g (inr (inr (inr i, b)))) =
      inr (inl (inr (curveOf p (i, b)))) := fun i b => by
    show cutAtom W p (inr (inr (seamAt W p i, b))) = _
    cases i <;> simp [cutAtom, hp.ne.symm]
  have hmem : ∀ (c : Fin 3) (x : SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks
      Bool), x ∈ Finset.univ.filter (fun a =>
        (Sum.elim id (Sum.elim Empty.elim (curveOf p)) a : Fin 3) = c) ↔
      (Sum.elim id (Sum.elim Empty.elim (curveOf p)) x : Fin 3) = c := fun c x => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  -- the pieces of the upper surface
  have hupper : ∀ q ∈ g.regions, q.dots = 0 ∧ ∃ n : SurfaceAtom X
      (DisorientedSmoothing.disjointUnion Y (DisorientedSmoothing.ofCircles (Fin 3)))
      (KeptSeam W p),
      (∀ a, a ∈ q.boundary ↔ ν (upperAtom f g a) = n) := by
    intro q hq
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    · obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hr
      obtain ⟨c | x, -, rfl⟩ := Finset.mem_image.1 hB
      · refine ⟨rfl, inr (inl (inl c)), fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
          rcases Finset.mem_insert.1 hw with rfl | hw
          · rfl
          · obtain rfl := Finset.mem_singleton.1 hw
            rfl
        · refine Finset.mem_image.2 ?_
          rcases a with (a | a) | (a | a) | ⟨m | i, b⟩
          · simp [ν, upperAtom] at ha
            subst ha
            exact ⟨inl a, Finset.mem_insert_self _ _, rfl⟩
          · simp [ν, upperAtom] at ha
          · simp [ν, upperAtom, cutAtom] at ha
            subst ha
            exact ⟨inr (inl a), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
          · exact a.elim
          · exact isEmptyElim (show Y.Mark from m)
          · rw [hcurve] at ha; simp at ha
      · exact isEmptyElim x.1
    · rw [regions_collar] at hr
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hr
      refine ⟨rfl, inr (inl (inr c)), fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        replace hw := (hmem c w).1 hw
        rcases w with w | w | ⟨i, b⟩
        · exact congrArg (inr ∘ inl ∘ inr) hw
        · exact w.elim
        · exact (hcurve i b).trans (congrArg (inr ∘ inl ∘ inr) hw)
      · refine Finset.mem_image.2 ?_
        rcases a with (a | a) | (a | a) | ⟨m | i, b⟩
        · simp [ν, upperAtom] at ha
        · simp [ν, upperAtom] at ha
          exact ⟨inl a, (hmem c (inl a)).2 ha, rfl⟩
        · simp [ν, upperAtom, cutAtom] at ha
        · exact a.elim
        · exact isEmptyElim (show Y.Mark from m)
        · rw [hcurve] at ha
          exact ⟨inr (inr (i, b)), (hmem c (inr (inr (i, b)))).2
            (inr_injective (inl_injective (inr_injective ha))), rfl⟩
  have hglue : ∀ a b, ν a = ν b → GluedTogether (stackPieces f g) a b := by
    have key : ∀ a, GluedTogether (stackPieces f g) a (lowerAtom f g (ν a)) := by
      have up : ∀ u, GluedTogether (stackPieces f g) (upperAtom f g u)
          (lowerAtom f g (ν (upperAtom f g u))) := fun u Q hQ => by
        obtain ⟨q, hq, hu⟩ := Multiset.countP_pos.1 (by rw [g.countP_eq_one u]; exact Nat.one_pos)
        obtain ⟨-, n, hn⟩ := hupper q hq
        have hmid : ∀ c, n = inr (inl c) → lowerAtom f g n = upperAtom f g (inl c) :=
          fun c hc => by rw [hc]; rfl
        obtain ⟨c, hc⟩ : ∃ c, n = inr (inl c) := by
          rcases u with (c | c) | (c | c) | ⟨m | i, b⟩
          · exact ⟨inl c, ((hn _).1 hu).symm⟩
          · exact ⟨inr c, ((hn _).1 hu).symm⟩
          · exact ⟨inl c, ((hn _).1 hu).symm⟩
          · exact c.elim
          · exact isEmptyElim (show Y.Mark from m)
          · exact ⟨_, ((hn _).1 hu).symm.trans (hcurve i b)⟩
        rw [(hn _).1 hu, hmid c hc]
        exact GluedTogether.of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hq)))
          (Finset.mem_image_of_mem _ hu)
          (Finset.mem_image_of_mem _ ((hn (inl c)).2 hc.symm)) Q hQ
      rintro (a | a | a | ⟨w, b⟩)
      · exact fun _ _ => Iff.rfl
      · exact fun _ _ => Iff.rfl
      · exact up (inr (inl a))
      · induction w using Quot.ind with | mk w => ?_
        rcases w with w | w
        · rw [show (inr (inr (inr (Quot.mk _ (inl w), b))) : f.StackAtom g) =
            lowerAtom f g (inr (inr (w, b))) from rfl, hlow]
          exact fun _ _ => Iff.rfl
        · exact up (inr (inr (w, b)))
    intro a b hab Q hQ
    exact (key a Q hQ).trans ((by rw [hab] : _ ↔ lowerAtom f g (ν b) ∈ Q.boundary).trans
      (key b Q hQ).symm)
  have hZ : (g.regions.map (ComponentData.map (upperAtom f g))).map (ComponentData.map ν) =
      (Finset.univ : Finset Y.Circle).val.map (fun c => ⟨{inr (inl (inl c))}, 0, 0⟩) +
        (Finset.univ : Finset (Fin 3)).val.map
          (fun c => ⟨{inr (inl (inr c))}, -(curveSides c : ℤ), 0⟩) := by
    show ((_ + _ : Multiset (ComponentData _)).map _).map _ = _
    refine ((congrArg _ (Multiset.map_add _ _ _)).trans (Multiset.map_add _ _ _)).trans
      (congrArg₂ (· + ·) ?_ ?_)
    · have himg : (Finset.univ.image fun a : Y.Circle ⊕ Y.Mark × Bool =>
          Sum.elim (fun c => ({inl c, inr (inl c)} : Finset (SurfaceAtom Y Y Y.Mark)))
            (fun x => {inr (inr x), inr (inr (Y.interval x))}) a) =
          Finset.univ.image fun c => {inl c, inr (inl c)} := by
        ext B
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c | x, hc⟩
          · exact ⟨c, hc⟩
          · exact isEmptyElim x.1
        · rintro ⟨c, hc⟩
          exact ⟨inl c, hc⟩
      show ((((Finset.image _ _).val.map _).map _).map _).map _ = _
      rw [himg, Finset.image_val_of_injOn fun c _ c' _ hc => by
          simpa using Finset.ext_iff.1 hc (inl c)]
      refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
        ((Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
          (Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl))))
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun n hn => ?_⟩
      · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_image.2
          ⟨inl c, Finset.mem_insert_self _ _, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rfl
        · obtain rfl := Finset.mem_singleton.1 hw
          rfl
    · rw [regions_collar]
      refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
        ((Multiset.map_map _ _ _).trans
          (Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl)))
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun n hn => ?_⟩
      · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_image.2
          ⟨inl c, (hmem c (inl c)).2 rfl, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        replace hw := (hmem c w).1 hw
        rcases w with w | w | ⟨i, b⟩
        · exact congrArg (inr ∘ inl ∘ inr) hw
        · exact w.elim
        · exact (hcurve i b).trans (congrArg (inr ∘ inl ∘ inr) hw)
  show (stackedRegions f g).map (ComponentData.map (renameSeams e)) = W.regions
  rw [stackedRegions, amalgamate_eq_comap_map ν hglue, stackPieces, Multiset.map_add,
    add_comm, hZ]
  have hF : (f.regions.map (ComponentData.map (lowerAtom f g))).map (ComponentData.map ν) =
      f.regions := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id' _)
    refine (ComponentData.map_map _ _ q).trans ?_
    exact (congrArg (fun h => ComponentData.map h q) (funext hlow)).trans (ComponentData.map_id q)
  rw [hF]
  refine (congrArg (fun M => Multiset.map (ComponentData.map (renameSeams e))
    (Multiset.map (comap (outerAtom f g)) (Multiset.map (comap ν) M)))
    (amalgamate_singletons_add f.countP_eq_one fun z hz => ?_)).trans ?_
  · rcases Multiset.mem_add.1 hz with hz | hz <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hz <;>
      exact ⟨_, rfl⟩
  refine ((Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
    ((Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
      (Multiset.map_congr rfl fun q hq => ?_))))).trans (Multiset.map_id' W.regions)
  simp only [Function.comp_apply, ComponentData.comap_comap, hout]
  refine ComponentData.ext (Finset.ext fun a => ?_) ?_ (add_eq_left.2 (Multiset.sum_eq_zero ?_))
  · simp only [map_boundary, Finset.mem_image, mem_comap_boundary, Function.comp_apply]
    constructor
    · rintro ⟨b, ⟨b', hb', e'⟩, rfl⟩
      exact (mem_of_cutAtom_eq hp hq e').1 hb'
    · intro ha
      refine ⟨renameSeams e.symm a, ⟨a, ha, ?_⟩, ?_⟩ <;> rcases a with a | a | ⟨w, i⟩ <;>
        simp [renameSeams]
  · show (q.degree + _) + _ = q.degree
    rw [Multiset.filter_add, Multiset.map_add, Multiset.sum_add, Multiset.filter_map,
      Multiset.filter_map, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def]
    rw [Multiset.sum_map_zero, zero_add, ← Finset.filter_val, ← Finset.sum_eq_multiset_sum,
      Finset.sum_neg_distrib]
    simp only [Finset.singleton_subset_iff]
    exact add_neg_cancel_right _ _
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hd
    rcases Multiset.mem_add.1 (Multiset.mem_filter.1 hw).1 with hw | hw <;>
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hw <;> rfl

end Canon.ClarkMorrisonWalker.FourMarks

end
