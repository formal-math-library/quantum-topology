import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Existence
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Lists
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Renumber
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Cutting a picture along round discs

A picture in general position is cut along disjoint round discs whose rims it crosses
transversally, at no crossing: the discs and the crossings outside them are the holes of a region
in which the link leaves a planar piece, and each hole is filled with the tangle code of the link
there. Inside a larger disc this is the cut of the tangle over that disc, so that nested discs
are cut one after the other.

## Main results

* `Link.exists_piece_of_rimLists`, `Link.exists_piece_of_discs`, `Link.exists_cut`: the piece outside given discs;
* `Link.exists_isTangleIn`, `Link.IsPiece.exists_isFilling`: the codes that fill the holes.
-/

noncomputable section

open Set Function

namespace Canon.Link

variable {L : Link}

/-- The crossings of a picture in general position in a given set of places. -/
theorem exists_crossingsIn (hL : L.IsGeneric) (U : Set (ℝ × ℝ)) :
    ∃ (N : ℕ) (P : Fin N → ℝ × ℝ), Injective P ∧
      (∀ x, P x ∈ U ∧ (∃ i s, L.shadow i s = P x) ∧
        ∃ e : Fin 4 → PictureEnd, L.IsSlotList (P x) e) ∧
      ∀ i j s t, L.shadow i s = L.shadow j t → L.curve i s ≠ L.curve j t → L.shadow i s ∈ U →
        ∃ x, P x = L.shadow i s := by
  classical
  obtain ⟨D, hD⟩ := hL.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_drawing
  let S := Finset.univ.filter fun x => V.crossingPoint x ∈ U
  refine ⟨S.card, fun x => V.crossingPoint (S.equivFin.symm x), fun x y h =>
    S.equivFin.symm.injective (Subtype.ext (V.crossingPoint_injective h)),
    fun x => ⟨(Finset.mem_filter.1 (S.equivFin.symm x).2).2,
      ⟨_, _, V.shadow_strand _ true⟩, _, V.isSlotList_slotEnd _⟩,
    fun i j s t hst hne hU => ?_⟩
  have hfract : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  have hp : L.IsDoublePoint (i, Int.fract s) := L.isDoublePoint_of_eq (q := (j, t)) (by
    rw [hfract, L.shadow_add_int, hst]) fun ⟨hij, n, hn⟩ =>
    hne (by
      obtain rfl : j = i := hij
      rw [show s = t + ((n + ⌊s⌋ : ℤ) : ℝ) by
        push_cast; linarith [Int.fract_add_floor s], L.curve_add_int])
  obtain ⟨⟨x, b⟩, hx⟩ := (V.mem_range _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, hp⟩
  have hxs : V.crossingPoint x = L.shadow i s := by
    have := V.shadow_strand x b
    rw [hx, hfract, L.shadow_add_int] at this
    exact this.symm
  refine ⟨S.equivFin ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxs ▸ hU⟩⟩, ?_⟩
  simpa using hxs

/-- Over a disc with numbered rim a picture in general position has a planar tangle code. -/
theorem exists_isTangleIn (hL : L.IsGeneric) {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {m : ℕ}
    {e : Fin m → PictureEnd} (he : L.IsRimList c r e) :
    ∃ (T : VirtualTangleDiagram m) (point : Fin T.numCrossings → ℝ × ℝ)
      (ends : Fin T.numCrossings → Fin 4 → PictureEnd)
      (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      T.IsPlanar ∧ L.IsTangleIn c r T point ends e circle := by
  obtain ⟨N, P, hP, hmem, hall⟩ := exists_crossingsIn hL (openRoundDisc c r)
  choose ends hends using fun x => (hmem x).2.2
  have hR : PictureRegion.IsProper ⟨c, r, fun x => .crossing (P x)⟩ :=
    ⟨hr, fun _ _ _ h => PictureHole.noConfusion h,
      fun x Q hQ => by
        obtain rfl : Q = P x := hQ
        exact (hmem x).1,
      fun x y hxy => Set.disjoint_singleton.2 (hP.ne hxy)⟩
  obtain ⟨A, circle, hA⟩ := exists_isPiece (k := fun _ : Fin N => 4) hR
    (hole := fun x => ends x) hends he hL fun i j s t hin hst => by
      by_contra hne
      obtain ⟨x, hx⟩ := hall i j s t hst hne hin.1
      exact hin.2 (mem_iUnion.2 ⟨x, hx.symm⟩)
  have hD : A.IsDirected (ArcCode.crossingString fun x => (ends x 1).2) fun o => !(e o).2 := by
    have hstring : (fun x j => !(ends x j).2) =
        ArcCode.crossingString fun x => (ends x 1).2 := funext fun x => by
      obtain ⟨_, u, w, positive, -, -, -, -, -, -, hj⟩ := hends x
      funext j
      show (!(ends x j).2) = ![true, !(ends x 1).2, false, (ends x 1).2] j
      rw [hj j, hj 1]
      fin_cases j <;> simp
    exact hstring ▸ hA.isDirected
  refine ⟨A.orientedTangleCode _ _ hD, P, ends, circle, A.isPlanar_toTangleCode, ?_,
    fun _ => rfl, fun _ => rfl⟩
  show L.IsPiece _ _ _ _ (tangleArc (A.orientedTangleCode _ _ hD))
  rw [tangleArc_eq_arc (E := A) rfl]
  exact hA

/-- A numbered hole has a planar filling. -/
theorem IsHoleList.exists_isFilling (hL : L.IsGeneric) {H : PictureHole} {k : ℕ}
    {e : Fin k → PictureEnd} (hH : ∀ c r, H = .disc c r → 0 < r) (h : L.IsHoleList H e) :
    ∃ (T : VirtualTangleDiagram k) (point : Fin T.numCrossings → ℝ × ℝ)
      (ends : Fin T.numCrossings → Fin 4 → PictureEnd)
      (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      T.IsPlanar ∧ L.IsFilling H e T point ends circle := by
  cases H with
  | disc c r =>
    obtain ⟨T, point, ends, circle, hT, hin⟩ := exists_isTangleIn hL (hH c r rfl) h
    exact ⟨T, point, ends, circle, hT, hin.isFilling⟩
  | crossing P =>
    obtain ⟨rfl, _⟩ := id h
    exact ⟨_, _, _, _, isPlanar_crossingTangle _, IsSlotList.exists_isFilling h⟩

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- The holes of a piece have planar fillings. -/
theorem IsPiece.exists_isFilling (h : L.IsPiece R hole rim circle arc) (hL : L.IsGeneric) :
    ∃ (T : ∀ i, VirtualTangleDiagram (k i)) (point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ)
      (ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd)
      (circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, (T i).IsPlanar) ∧
      ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i) := by
  choose T point ends circle' hT hfill using fun i =>
    IsHoleList.exists_isFilling hL (h.proper.hole_radius_pos i) (h.isHoleList i)
  exact ⟨T, point, ends, circle', hT, hfill⟩

/-- Outside disjoint discs with numbered rims the picture is a piece with these numberings,
the other holes being the crossings there. -/
theorem exists_piece_of_rimLists (hL : L.IsGeneric) {C : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    {rim : Fin l → PictureEnd} (hrim : L.IsRimList C ρ rim) {m : ℕ} (c : Fin m → ℝ × ℝ)
    (r : Fin m → ℝ) (hr : ∀ a, 0 < r a)
    (hsub : ∀ a, roundDisc (c a) (r a) ⊆ openRoundDisc C ρ)
    (hdisj : Pairwise fun a b => Disjoint (roundDisc (c a) (r a)) (roundDisc (c b) (r b)))
    {size : Fin m → ℕ} (e : ∀ a, Fin (size a) → PictureEnd)
    (he : ∀ a, L.IsRimList (c a) (r a) (e a)) :
    ∃ (N : ℕ) (P : Fin N → ℝ × ℝ) (k : Fin (m + N) → ℕ) (A : ArcCode k l)
      (hole : ∀ i, Fin (k i) → PictureEnd)
      (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.IsPiece ⟨C, ρ, Fin.append (fun a => .disc (c a) (r a)) fun x => .crossing (P x)⟩ hole rim
        circle A.arc ∧ (∀ x a, P x ∉ roundDisc (c a) (r a)) ∧
      ∀ a, ∃ h : size a = k (Fin.castAdd N a), ∀ j, hole (Fin.castAdd N a) (Fin.cast h j) = e a j := by
  obtain ⟨N, P, hP, hmem, hall⟩ :=
    exists_crossingsIn hL (openRoundDisc C ρ \ ⋃ a, roundDisc (c a) (r a))
  set H : Fin (m + N) → PictureHole :=
    Fin.append (fun a => .disc (c a) (r a)) fun x => .crossing (P x)
  have hlists : ∀ i, ∃ (k : ℕ) (ee : Fin k → PictureEnd), L.IsHoleList (H i) ee ∧
      ∀ a, i = Fin.castAdd N a → ∃ h : size a = k, ∀ j, ee (Fin.cast h j) = e a j := fun i => by
    refine Fin.addCases (fun a => ?_) (fun x => ?_) i
    · refine ⟨size a, e a, by simpa [H, IsHoleList] using he a, fun b hb => ?_⟩
      obtain rfl := Fin.castAdd_injective _ _ hb
      exact ⟨rfl, fun j => rfl⟩
    · obtain ⟨ex, hex⟩ := (hmem x).2.2
      exact ⟨4, ex, by simpa [H, IsHoleList] using hex,
        fun b hb => absurd (congrArg Fin.val hb) (by simp; omega)⟩
  choose k hole hhole hsize using hlists
  have hout : ∀ x a, P x ∉ roundDisc (c a) (r a) := fun x a h =>
    (hmem x).1.2 (mem_iUnion.2 ⟨a, h⟩)
  have hR : PictureRegion.IsProper ⟨C, ρ, H⟩ := by
    refine ⟨hρ, fun i c' r' h => ?_, fun i => ?_, fun i j hij => ?_⟩
    · revert h
      refine Fin.addCases (fun a h => ?_) (fun x h => ?_) i
      · simp only [H, PictureRegion.hole_mk, Fin.append_left, PictureHole.disc.injEq] at h
        exact h.2 ▸ hr a
      · simp [H] at h
    · refine Fin.addCases (fun a => ?_) (fun x => ?_) i
      · simpa [H, PictureHole.carrier] using hsub a
      · simpa [H, PictureHole.carrier] using (hmem x).1.1
    · revert hij
      refine Fin.addCases (fun a => ?_) (fun x => ?_) i <;>
        refine Fin.addCases (fun b => ?_) (fun y => ?_) j <;> intro hij
      · simpa [H, PictureHole.carrier] using hdisj fun e => hij (by rw [e])
      · simpa [H, PictureHole.carrier] using hout y a
      · simpa [H, PictureHole.carrier] using hout x b
      · simpa [H, PictureHole.carrier, eq_comm] using
          hP.ne fun e : x = y => hij (by rw [e])
  obtain ⟨A, circle, hA⟩ := exists_isPiece hR hhole hrim hL fun i j s t hin hst => by
    by_contra hne'
    obtain ⟨x, hx⟩ := hall i j s t hst hne' ⟨hin.1, fun hmem' => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hmem'
      exact hin.2 (mem_iUnion.2 ⟨Fin.castAdd N a, by simpa [H, PictureHole.carrier] using ha⟩)⟩
    exact hin.2 (mem_iUnion.2 ⟨Fin.natAdd m x, by simp [H, PictureHole.carrier, hx]⟩)
  exact ⟨N, P, k, A, hole, circle, hA, hout, fun a => hsize _ a rfl⟩

/-- Inside a disc with numbered rim the discs given and the crossings outside them leave a
piece. -/
theorem exists_piece_of_discs (hL : L.IsGeneric) {C : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    {rim : Fin l → PictureEnd} (hrim : L.IsRimList C ρ rim) {m : ℕ} (c : Fin m → ℝ × ℝ)
    (r : Fin m → ℝ) (hr : ∀ a, 0 < r a)
    (hsub : ∀ a, roundDisc (c a) (r a) ⊆ openRoundDisc C ρ)
    (hdisj : Pairwise fun a b => Disjoint (roundDisc (c a) (r a)) (roundDisc (c b) (r b)))
    (hne : ∀ a i s, ((L.shadow i s).1 - (c a).1) ^ 2 + ((L.shadow i s).2 - (c a).2) ^ 2 =
      r a ^ 2 → L.radialSpeed (c a) i s ≠ 0)
    (hinj : ∀ a i j s t, ((L.shadow i s).1 - (c a).1) ^ 2 + ((L.shadow i s).2 - (c a).2) ^ 2 =
      r a ^ 2 → L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    ∃ (N : ℕ) (P : Fin N → ℝ × ℝ) (k : Fin (m + N) → ℕ) (A : ArcCode k l)
      (hole : ∀ i, Fin (k i) → PictureEnd)
      (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.IsPiece ⟨C, ρ, Fin.append (fun a => .disc (c a) (r a)) fun x => .crossing (P x)⟩ hole rim
        circle A.arc ∧ ∀ x a, P x ∉ roundDisc (c a) (r a) := by
  choose size e he using fun a => exists_isRimList (hr a) (hne a) (hinj a)
  obtain ⟨N, P, k, A, hole, circle, hA, hout, -⟩ :=
    exists_piece_of_rimLists hL hρ hrim c r hr hsub hdisj e he
  exact ⟨N, P, k, A, hole, circle, hA, hout⟩

/-- A picture in general position is cut along disjoint discs with transversal rims free of
crossings. -/
theorem exists_cut (hL : L.IsGeneric) {m : ℕ} (c : Fin m → ℝ × ℝ) (r : Fin m → ℝ)
    (hr : ∀ a, 0 < r a)
    (hdisj : Pairwise fun a b => Disjoint (roundDisc (c a) (r a)) (roundDisc (c b) (r b)))
    (hne : ∀ a i s, ((L.shadow i s).1 - (c a).1) ^ 2 + ((L.shadow i s).2 - (c a).2) ^ 2 =
      r a ^ 2 → L.radialSpeed (c a) i s ≠ 0)
    (hinj : ∀ a i j s t, ((L.shadow i s).1 - (c a).1) ^ 2 + ((L.shadow i s).2 - (c a).2) ^ 2 =
      r a ^ 2 → L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    ∃ (ρ : ℝ) (N : ℕ) (P : Fin N → ℝ × ℝ) (k : Fin (m + N) → ℕ) (A : ArcCode k 0)
      (hole : ∀ i, Fin (k i) → PictureEnd)
      (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.IsPiece ⟨(0, 0), ρ, Fin.append (fun a => .disc (c a) (r a)) fun x => .crossing (P x)⟩
        hole (fun o => o.elim0) circle A.arc ∧
      (∀ i s, L.shadow i s ∈ openRoundDisc (0, 0) ρ) ∧ ∀ x a, P x ∉ roundDisc (c a) (r a) := by
  obtain ⟨r₀, hr₀, hshadow⟩ := L.exists_openRoundDisc_shadow
  set B := ∑ a, (|(c a).1| + |(c a).2| + 2 * r a)
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => by
    linarith [abs_nonneg (c a).1, abs_nonneg (c a).2, hr a]
  have hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc (0, 0) (r₀ + B) := fun i s =>
    lt_of_lt_of_le (hshadow i s) (pow_le_pow_left₀ hr₀.le (by linarith) 2)
  have hsub : ∀ a, roundDisc (c a) (r a) ⊆ openRoundDisc (0, 0) (r₀ + B) := fun a Q hQ => by
    have ha : |(c a).1| + |(c a).2| + 2 * r a ≤ B :=
      Finset.single_le_sum (f := fun a => |(c a).1| + |(c a).2| + 2 * r a) (fun b _ => by
        linarith [abs_nonneg (c b).1, abs_nonneg (c b).2, hr b]) (Finset.mem_univ a)
    have hQ' : (Q.1 - (c a).1) ^ 2 + (Q.2 - (c a).2) ^ 2 ≤ r a ^ 2 := hQ
    have h₁ : |Q.1 - (c a).1| ≤ r a :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Q.2 - (c a).2)]) (hr a).le
    have h₂ : |Q.2 - (c a).2| ≤ r a :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Q.1 - (c a).1)]) (hr a).le
    have hlt : |Q.1| + |Q.2| < r₀ + B := by
      linarith [abs_sub_abs_le_abs_sub Q.1 (c a).1, abs_sub_abs_le_abs_sub Q.2 (c a).2]
    show (Q.1 - 0) ^ 2 + (Q.2 - 0) ^ 2 < (r₀ + B) ^ 2
    nlinarith [sq_abs Q.1, sq_abs Q.2, abs_nonneg Q.1, abs_nonneg Q.2]
  have hrim : L.IsRimList (0, 0) (r₀ + B) (fun o : Fin 0 => o.elim0) :=
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hdisc i s).ne, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0, fun o => o.elim0⟩
  obtain ⟨N, P, k, A, hole, circle, hA, hout⟩ :=
    exists_piece_of_discs hL (by linarith) hrim c r hr hsub hdisj hne hinj
  exact ⟨r₀ + B, N, P, k, A, hole, circle, hA, hdisc, hout⟩

end Canon.Link

end
