import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Grouping
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.InnerColumnPieces

/-!
# Outer pictures with a disc among the holes

Outside one disc a picture in general position has an outer picture with a second disc and the
crossings outside both for holes, and the outer picture whose holes are all crossings is gathered
into every other one of the same link, a hole being refined by the crossings of a piece over it.

## Main results

* `Link.IsPiece.exists_refinesHole_crossings`;
* `OuterPicture.exists_fits_apart`;
* `OuterPicture.Fits.exists_grouping`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {n : ℕ} {rim : Fin 0 → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))} {arc : ArcCode.Point k 0 → ArcCode.Point k 0}

/-- A hole apart from the disc holes of a piece is refined by the crossings of the piece over
it, each once. -/
theorem IsPiece.exists_refinesHole_crossings (h : L.IsPiece R hole rim circle arc)
    (hL : L.IsGeneric) {H : PictureHole} {m : ℕ} {e : Fin m → PictureEnd}
    (hH : L.IsHoleList H e) (hpos : ∀ c r, H = .disc c r → 0 < r)
    (hsub : H.carrier ⊆ openRoundDisc R.centre R.radius)
    (hsep : ∀ j c r, R.hole j = .disc c r → Disjoint (R.hole j).carrier H.carrier) :
    ∃ (q : ℕ) (ξ : Fin q → Fin d) (E : ArcCode (fun j => k (ξ j)) m)
      (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.RefinesHole H e (fun j => R.hole (ξ j)) (fun j => hole (ξ j)) circ E.arc ∧ Injective ξ ∧
        ∀ j, j ∈ range ξ ↔ ¬ Disjoint (R.hole j).carrier H.carrier := by
  classical
  -- a hole meeting `H` is a crossing over it
  have hone : ∀ j, ¬ Disjoint (R.hole j).carrier H.carrier →
      ∃ x, R.hole j = .crossing x ∧ x ∈ H.carrier ∧ L.IsSlotList x (hole j) := fun j hj => by
    cases hj' : R.hole j with
    | disc c r => exact absurd (hsep j c r hj') hj
    | crossing x =>
      rw [hj'] at hj
      have hl := h.isHoleList j
      rw [hj'] at hl
      exact ⟨x, rfl, by simpa [PictureHole.carrier] using hj, hl⟩
  have hcov : ∀ {i u j v}, L.curve i u ≠ L.curve j v → L.shadow i u = L.shadow j v →
      L.shadow i u ∈ H.carrier → ∃ l, L.shadow i u ∈ (R.hole l).carrier ∧
        ¬ Disjoint (R.hole l).carrier H.carrier := fun {i u j v} hne huv hin => by
    obtain ⟨l, hl⟩ := h.exists_hole (mem_iUnion.2 ⟨i, u, rfl⟩) (mem_iUnion.2 ⟨j, v, rfl⟩) hne huv
      (hsub hin)
    exact ⟨l, hl, not_disjoint_iff.2 ⟨_, hl, hin⟩⟩
  cases H with
  | disc c r =>
    let J := {j // ¬ Disjoint (R.hole j).carrier (roundDisc c r)}
    let ξ : Fin (Fintype.card J) → Fin d := fun j => ((Fintype.equivFin J).symm j).1
    have hξ : Injective ξ := Subtype.val_injective.comp (Fintype.equivFin J).symm.injective
    have hrange : ∀ j, j ∈ range ξ ↔ ¬ Disjoint (R.hole j).carrier (roundDisc c r) := fun j =>
      ⟨fun ⟨l, hl⟩ => hl ▸ ((Fintype.equivFin J).symm l).2,
        fun hj => ⟨Fintype.equivFin J ⟨j, hj⟩, by simp [ξ]⟩⟩
    have hr := hpos c r rfl
    have hproper : PictureRegion.IsProper ⟨c, r, fun j => R.hole (ξ j)⟩ :=
      ⟨hr, fun j => h.proper.hole_radius_pos (ξ j), fun j => by
        obtain ⟨x, hx, hxD, hslot⟩ := hone (ξ j) ((hrange _).1 ⟨j, rfl⟩)
        show (R.hole (ξ j)).carrier ⊆ openRoundDisc c r
        rw [hx]
        rintro P (rfl : P = x)
        refine lt_of_le_of_ne (α := ℝ) hxD fun heq => ?_
        obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := hslot
        rw [← hu] at heq
        obtain ⟨a, ha⟩ := hH.2.1 u.1 u.2 heq
        obtain ⟨b, hb⟩ := hH.2.1 w.1 w.2 (by rw [hw, ← hu]; exact heq)
        have hab : a = b := Link.IsRimList.injective_shadow hH hr
          (show ((e a).1 0, (e a).1 1) = ((e b).1 0, (e b).1 1) by
            rw [ha, hb]; exact hu.trans hw.symm)
        exact hz.ne' (congrArg (fun z => z 2) (ha.symm.trans (hab ▸ hb))),
      fun j j' hjj' => h.proper.disjoint (hξ.ne hjj')⟩
    obtain ⟨E, circ, hE⟩ := Link.exists_isPiece hproper (hole := fun j => hole (ξ j))
      (fun j => h.isHoleList (ξ j)) hH hL fun i j u v hu huv => by
        by_contra hne
        obtain ⟨hB, hno⟩ := Link.mem_interior_iff.1 hu
        obtain ⟨l, hl, hl'⟩ := hcov hne huv (le_of_lt (α := ℝ) hB)
        obtain ⟨q, hq⟩ := (hrange l).2 hl'
        exact hno q (show _ ∈ (R.hole (ξ q)).carrier by rw [hq]; exact hl)
    exact ⟨_, ξ, E, circ, .inl ⟨c, r, rfl, hE⟩, hξ, hrange⟩
  | crossing y =>
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := id hH
    obtain ⟨l, hl, hl'⟩ := hcov (fun he => hz.ne' (congrArg (fun z => z 2) he)) (hu.trans hw.symm)
      hu
    rw [hu] at hl
    obtain ⟨x, hx, hxy, hslot⟩ := hone l hl'
    obtain rfl : x = y := hxy
    obtain ⟨E, circ, hE⟩ := Link.IsSlotList.exists_refinesHole hH hslot
    refine ⟨_, fun _ : Fin (0 + 1) => l, E, circ, ?_, fun a b _ => Fin.ext (by omega), fun j => ?_⟩
    · simp only [hx]
      exact hE
    · refine ⟨fun ⟨_, hj⟩ => hj ▸ hl', fun hj => ⟨0, ?_⟩⟩
      by_contra hne
      obtain ⟨x', hx', rfl, -⟩ := hone j hj
      exact disjoint_left.1 (h.proper.disjoint hne) hl (by rw [hx']; rfl)

end Link

namespace OuterPicture

open BarNatan

variable {n : ℕ} {L : Link} {c c' : ℝ × ℝ} {r r' ρ : ℝ}

/-- A picture in general position has an outer picture round a disc that has a given disc apart
from it and the crossings outside both for holes. -/
theorem exists_fits_apart (hL : L.IsGeneric)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) (hρ : 0 < ρ) (hr : 0 < r)
    (hsub : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) (hr' : 0 < r')
    (hsub' : roundDisc c' r' ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hdisj : Disjoint (roundDisc c r) (roundDisc c' r')) {e : Fin n → PictureEnd}
    (he : L.IsRimList c r e) {m : ℕ} {e' : Fin m → PictureEnd} (he' : L.IsRimList c' r' e') :
    ∃ (P : OuterPicture n) (i₀ : Fin P.numHoles), P.Fits L c r ρ ∧ P.rim = e ∧
      P.place i₀ = .disc c' r' ∧ (∀ i, i ≠ i₀ → ∃ Q, P.place i = .crossing Q) ∧
      ∃ h : m = P.size i₀, ∀ j, P.ends i₀ (Fin.cast h j) = e' j := by
  obtain ⟨N, Q, hQ, hmem, hall⟩ := Link.exists_crossingsIn hL
    (openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ \ (roundDisc c r ∪ roundDisc c' r'))
  choose x hx using fun i => (hmem i).2.2
  let size : Fin (N + 1) → ℕ := Fin.cons m fun _ : Fin N => 4
  let place : Fin (N + 1) → PictureHole := Fin.cons (.disc c' r') fun i => .crossing (Q i)
  let ends : ∀ i, Fin (size i) → PictureEnd :=
    Fin.cases (motive := fun i => Fin (size i) → PictureEnd) e' x
  let k : Fin (N + 1 + 1) → ℕ := Fin.cons n size
  let H : Fin (N + 1 + 1) → PictureHole := Fin.cons (.disc c r) place
  let E : ∀ i, Fin (k i) → PictureEnd :=
    Fin.cases (motive := fun i => Fin (k i) → PictureEnd) e ends
  have hR : PictureRegion.IsProper ⟨((0 : ℝ), (0 : ℝ)), ρ, H⟩ := by
    refine ⟨hρ, fun i c₁ r₁ => ?_, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases (fun h => ?_) (Fin.cases (fun h => ?_) fun i h => ?_) i
      · obtain ⟨-, rfl⟩ : c = c₁ ∧ r = r₁ := by simpa [H] using h
        exact hr
      · obtain ⟨-, rfl⟩ : c' = c₁ ∧ r' = r₁ := by simpa [H, place] using h
        exact hr'
      · simp [H, place] at h
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
      · simpa [H, PictureHole.carrier] using hsub
      · simpa [H, place, PictureHole.carrier] using hsub'
      · simpa [H, place, PictureHole.carrier] using (hmem i).1.1
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;>
        refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) j <;> intro hij
      · exact (hij rfl).elim
      · simpa [H, place, PictureHole.carrier] using hdisj
      · simpa [H, place, PictureHole.carrier] using fun h => (hmem j).1.2 (.inl h)
      · simpa [H, place, PictureHole.carrier] using hdisj.symm
      · exact (hij rfl).elim
      · simpa [H, place, PictureHole.carrier] using fun h => (hmem j).1.2 (.inr h)
      · simpa [H, place, PictureHole.carrier] using fun h => (hmem i).1.2 (.inl h)
      · simpa [H, place, PictureHole.carrier] using fun h => (hmem i).1.2 (.inr h)
      · simpa [H, place, PictureHole.carrier, eq_comm] using
          hQ.ne fun e : i = j => hij (by rw [e])
  have hlists : ∀ i, L.IsHoleList (H i) (E i) := Fin.cases he (Fin.cases he' hx)
  obtain ⟨A, circle, hA⟩ := Link.exists_isPiece hR hlists
    (rim := fun o : Fin 0 => o.elim0)
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hdisc i s).ne, fun o => o.elim0, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0⟩ hL fun i j s t hin hst => by
    by_contra hne
    obtain ⟨y, hy⟩ := hall i j s t hst hne ⟨hin.1, fun h => hin.2 <| h.elim
      (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨(0 : Fin (N + 1)).succ, h⟩⟩
    exact hin.2 (mem_iUnion.2 ⟨y.succ.succ, by simp [H, place, PictureHole.carrier, hy]⟩)
  choose T point crossingEnds inner hT hfill using fun i : Fin (N + 1) =>
    Link.IsHoleList.exists_isFilling hL (H := place i)
      (fun _ _ h => hR.hole_radius_pos i.succ _ _ h) (hlists i.succ)
  exact ⟨⟨N + 1, size, A, e, place, ends, circle, T, point, crossingEnds, inner, hT⟩, (0 : Fin (N + 1)),
    ⟨hA, hfill⟩, rfl, rfl, fun i hi => (Fin.exists_succ_eq.2 hi).elim fun j h => ⟨Q j, h ▸ rfl⟩,
    rfl, fun _ => rfl⟩

/-- An outer picture with crossings for holes is gathered into every outer picture of the same
link round the same disc. -/
theorem Fits.exists_grouping {P Q : OuterPicture n} (hL : L.IsGeneric) (hP : P.Fits L c r ρ)
    (hQ : Q.Fits L c r ρ) (hcr : ∀ i, ∃ x, P.place i = .crossing x) :
    ∃ G : Grouping P Q, G.Fits L := by
  classical
  choose x hx using hcr
  have hcar : ∀ j, (P.place j).carrier = {x j} := fun j => by rw [hx j]; rfl
  have hslot : ∀ j, L.IsSlotList (x j) (P.ends j) := fun j => by
    have h := hP.isPiece.isHoleList j.succ
    change L.IsHoleList (P.place j) (P.ends j) at h
    rwa [hx j] at h
  have hdisj : ∀ {i i'}, i ≠ i' → Disjoint (Q.place i).carrier (Q.place i').carrier :=
    fun h => hQ.isPiece.proper.disjoint ((Fin.succ_injective _).ne h)
  -- each crossing outside is over a hole of the other picture
  have hlift : ∀ j, ∃ i, x j ∈ (Q.place i).carrier := fun j => by
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := hslot j
    have hin : x j ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ :=
      hP.isPiece.proper.subset j.succ (show x j ∈ (P.place j).carrier by rw [hcar]; rfl)
    obtain ⟨i, hi⟩ := hQ.isPiece.exists_hole (mem_iUnion.2 ⟨u.1, u.2, rfl⟩)
      (mem_iUnion.2 ⟨w.1, w.2, rfl⟩) (fun he => hz.ne' (congrArg (fun z => z 2) he))
      (hu.trans hw.symm) (show L.shadow u.1 u.2 ∈ _ by rw [hu]; exact hin)
    replace hi : L.shadow u.1 u.2 ∈ (Q.holes c r i).carrier := hi
    rw [hu] at hi
    revert hi
    refine Fin.cases (fun hi => ?_) (fun i hi => ⟨i, hi⟩) i
    exact (disjoint_left.1 (hP.place_disjoint j) (by rw [hcar]; rfl) hi).elim
  have main : ∀ i, ∃ (k : ℕ) (ξ : Fin k → Fin P.numHoles)
      (E : ArcCode (fun j => P.size (ξ j)) (Q.size i))
      (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
      (cut : Cut E (fun j => P.tangle (ξ j)) (Q.tangle i)),
      L.RefinesHole (Q.place i) (Q.ends i) (fun j => P.place (ξ j)) (fun j => P.ends (ξ j)) circ
          E.arc ∧
        (∀ j a, Q.point i (cut.crossing ⟨j, a⟩) = P.point (ξ j) a) ∧
        (∀ z, Q.innerCircle i (cut.circle z) = L.filledCircle (fun j => P.crossingEnds (ξ j))
          (fun j => P.ends (ξ j)) (Q.ends i) circ (fun j => P.innerCircle (ξ j))
            (Equiv.sumAssoc _ _ _ z)) ∧
        Injective ξ ∧ ∀ j, x j ∈ (Q.place i).carrier ↔ j ∈ range ξ := by
    intro i
    obtain ⟨k, ξ₁, E₁, circ₁, href₁, hinj₁, hrange₁⟩ :=
      hP.isPiece.exists_refinesHole_crossings hL (hQ.isPiece.isHoleList i.succ)
        (hQ.isPiece.proper.hole_radius_pos i.succ) (hQ.isPiece.proper.subset i.succ)
        (Fin.cases (fun _ _ _ => (hQ.place_disjoint i).symm) fun j c₁ r₁ hj => by
          rw [show (show PictureRegion _ from ⟨((0 : ℝ), (0 : ℝ)), ρ, P.holes c r⟩).hole j.succ =
            P.place j from rfl, hx j] at hj
          exact PictureHole.noConfusion hj)
    -- none of them is the first hole
    have hsucc : ∀ j, ∃ l : Fin P.numHoles, ξ₁ j = l.succ := fun j => by
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 fun h0 : ξ₁ j = 0 =>
        (hrange₁ 0).1 ⟨j, h0⟩ (hQ.place_disjoint i).symm
      exact ⟨l, hl.symm⟩
    choose ξ hξ using hsucc
    obtain rfl : ξ₁ = fun j => (ξ j).succ := funext hξ
    obtain ⟨cut, hcut, hcut'⟩ := href₁.exists_cut (hQ.isFilling i) (fun j => P.isPlanar (ξ j))
      fun j => hP.isFilling (ξ j)
    refine ⟨k, ξ, E₁, circ₁, cut, href₁, hcut, hcut',
      fun a b hab => hinj₁ (congrArg Fin.succ hab), fun j => ?_⟩
    rw [← disjoint_singleton_left.not_left, ← hcar j]
    refine (hrange₁ j.succ).symm.trans ⟨fun ⟨a, ha⟩ => ⟨a, Fin.succ_injective _ ha⟩,
      fun ⟨a, ha⟩ => ⟨a, congrArg Fin.succ ha⟩⟩
  choose k ξ E circ cut href hpoint hcircle hinj hrange using main
  refine ⟨⟨k, ξ, ⟨fun p q hpq => ?_, fun j => ?_⟩, E, circ, cut, hpoint⟩, href, hcircle⟩
  · obtain ⟨i, a⟩ := p
    obtain ⟨i', a'⟩ := q
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ((hrange i _).2 ⟨a, rfl⟩) ((hrange i' _).2 ⟨a', hpq.symm⟩)
    exact congrArg (Sigma.mk i) (hinj i hpq)
  · obtain ⟨i, hi⟩ := hlift j
    obtain ⟨a, ha⟩ := (hrange i j).1 hi
    exact ⟨⟨i, a⟩, ha⟩

end OuterPicture

end Canon

end
