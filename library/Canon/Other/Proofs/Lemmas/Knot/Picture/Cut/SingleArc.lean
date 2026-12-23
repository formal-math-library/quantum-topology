import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Existence
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole

/-!
# A disc over which a link is one arc

If no two points of a link lie over one point of a closed disc then the tangle there has no
crossings. If moreover what lies over the disc is one arc, the tangle has no circles and two ends;
if it is some paths from rim to rim and some closed ones, it has no more circles than the latter.

## Main results

* `Link.IsFilling.isEmpty_crossings`;
* `Link.IsFilling.eq_two_of_homeomorph`;
* `Link.IsFilling.numFreeCircles_le`: the circles are among the closed paths over the disc.
-/

noncomputable section

open Set Filter Function Topology Sum

namespace Canon

/-- A continuous function of period one takes a value twice in a period. -/
private theorem exists_ne_int_of_periodic {g : ℝ → ℝ} (hg : Continuous g) (hper : Periodic g 1) :
    ∃ s t, g s = g t ∧ ∀ k : ℤ, t ≠ s + k := by
  have hfract : ∀ s t : ℝ, 0 ≤ s → t < 1 → s < t → ∀ k : ℤ, t ≠ s + k :=
      fun s t hs ht hlt k h => by
    have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  rcases eq_or_ne (g 0) (g (1 / 2)) with he | hne
  · exact ⟨0, 1 / 2, he, hfract _ _ le_rfl (by norm_num) (by norm_num)⟩
  -- the value half way is taken before the middle and after it
  have h1 : g 1 = g 0 := by simpa using hper 0
  have hy : (g 0 + g (1 / 2)) / 2 ∈ uIcc (g 0) (g (1 / 2)) := by
    rcases le_total (g 0) (g (1 / 2)) with h | h
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc hg.continuousOn hy
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc (a := 1 / 2) (b := 1) hg.continuousOn
    (by rwa [h1, uIcc_comm])
  rw [uIcc_of_le (by norm_num)] at hs ht
  have hs' : s < 1 / 2 := hs.2.lt_of_ne fun h => hne (by rw [h] at hsy; linarith)
  have ht' : t < 1 := ht.2.lt_of_ne fun h => hne (by rw [h, h1] at hty; linarith)
  exact ⟨s, t, hsy.trans hty.symm, hfract s t hs.1 ht' (by linarith [ht.1])⟩

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The part of a link over a closed disc. -/
def overDisc (L : Link) (c : ℝ × ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ L.image | (x 0, x 1) ∈ roundDisc c r}

section Piece

variable {d : ℕ} {k : Fin d → ℕ} {m n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin m → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k m → ArcCode.Point k m} [IsEmpty (Fin d)]

/-- The strand of the piece from the entering end `o`: the points up to its exit. -/
private def strand (L : Link) (rim : Fin m → PictureEnd) (U : Set (ℝ × ℝ)) (o : Fin m) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (i : Fin L.numComponents) (s δ u : ℝ), L.curve i s = (rim o).1 ∧ u ∈ Icc s (s + δ) ∧
    (∀ v ∈ Ioo s (s + δ), L.shadow i v ∈ U) ∧ L.curve i u = x}

omit [IsEmpty (Fin d)] in
private theorem interior_eq [IsEmpty (Fin d)] : R.interior = openRoundDisc R.centre R.radius := by
  simp [PictureRegion.interior]

omit [IsEmpty (Fin d)] in
private theorem exists_run (h : L.IsPiece R hole rim circle arc) {o : Fin m}
    (ho : (rim o).2 = false) : ∃ (i : Fin L.numComponents) (s δ : ℝ), 0 < δ ∧
      L.curve i s = (rim o).1 ∧ (setsOff hole rim (arc (inr o))).1 = L.curve i (s + δ) ∧
      L.shadow i s ∉ R.interior ∧ L.shadow i (s + δ) ∉ R.interior ∧
      ∀ v ∈ Ioo s (s + δ), L.shadow i v ∈ R.interior := by
  obtain ⟨i, s, δ, hδ, hx, hy, h1, h2, h3⟩ := h.runsThrough (inr o) (by simp [setsOff, ho])
  exact ⟨i, s, δ, hδ, hx, hy.symm, h1, h2, h3⟩

/-- Two strands through a common point start at one end. -/
private theorem strand_inj (h : L.IsPiece R hole rim circle arc) {o o' : Fin m}
    (ho : (rim o).2 = false) (ho' : (rim o').2 = false) {x : EuclideanSpace ℝ (Fin 3)}
    {i i' : Fin L.numComponents} {s δ u s' δ' u' : ℝ} (hx : L.curve i s = (rim o).1)
    (hy : (setsOff hole rim (arc (inr o))).1 = L.curve i (s + δ))
    (hin : ∀ v ∈ Ioo s (s + δ), L.shadow i v ∈ R.interior) (hu : u ∈ Icc s (s + δ))
    (hux : L.curve i u = x) (hx' : L.curve i' s' = (rim o').1)
    (hy' : (setsOff hole rim (arc (inr o'))).1 = L.curve i' (s' + δ'))
    (hin' : ∀ v ∈ Ioo s' (s' + δ'), L.shadow i' v ∈ R.interior) (hu' : u' ∈ Icc s' (s' + δ'))
    (hux' : L.curve i' u' = x) : o = o' := by
  have hinj := h.setsOff_injective
  have hout : ∀ p, ((setsOff hole rim p).1 0, (setsOff hole rim p).1 1) ∉ R.interior :=
    fun p => setsOff_notMem_interior h.isHoleList h.isRimList p
  have hflag : ∀ {o}, (rim o).2 = false → (setsOff hole rim (inr o)).2 = true := fun ho => by
    simp [setsOff, ho]
  have hne : ∀ {o o'}, (rim o).2 = false → (rim o').2 = false →
      (setsOff hole rim (inr o)).1 ≠ (setsOff hole rim (arc (inr o'))).1 := fun {a b} ha hb e => by
    have hfl : (setsOff hole rim (arc (inr b))).2 = false := by rw [h.arc_flag, hflag hb]; rfl
    rcases hp : arc (inr b) with ⟨z, -⟩ | z
    · exact isEmptyElim z
    · rw [hp] at e hfl
      obtain rfl := (h.isRimList.injective_shadow h.proper.radius_pos
        (a₁ := a) (a₂ := z) (by simpa [setsOff] using congrArg (fun q => (q 0, q 1)) e))
      rw [hflag ha] at hfl
      exact Bool.noConfusion hfl
  obtain ⟨rfl, q, rfl⟩ := L.eq_imp i i' u u' (hux.trans hux'.symm)
  by_cases hxint : (x 0, x 1) ∈ R.interior
  · -- inside: both strands start at the last point before it that is not inside
    have hsu : s < u := hu.1.lt_of_ne fun e => hout (inr o) (by
      simpa [setsOff, ← hx, e, hux] using hxint)
    have hsu' : s' < u + q := hu'.1.lt_of_ne fun e => hout (inr o') (by
      simpa [setsOff, ← hx', e, hux'] using hxint)
    have hs : s' = s + q := by
      rcases lt_trichotomy s' (s + q) with hlt | heq | hlt
      · refine absurd (hin' (s + q) ⟨hlt, by linarith [hu'.2]⟩) ?_
        rw [L.shadow_add_int]
        simpa [setsOff, ← hx, shadow] using hout (inr o)
      · exact heq
      · refine absurd (hin (s' - q) ⟨by linarith, by linarith [hu.2]⟩) ?_
        rw [← L.shadow_add_int i (s' - q) q, sub_add_cancel]
        simpa [setsOff, ← hx', shadow] using hout (inr o')
    rw [hs, L.curve_add_int, hx] at hx'
    exact h.isRimList.injective_shadow h.proper.radius_pos (by simp only [hx'])
  · -- at an end of both
    have hu_end : u = s ∨ u = s + δ := by
      by_contra hcon
      push Not at hcon
      exact hxint (hux ▸ hin u ⟨hu.1.lt_of_ne' hcon.1, hu.2.lt_of_ne hcon.2⟩)
    have hu'_end : u + q = s' ∨ u + q = s' + δ' := by
      by_contra hcon
      push Not at hcon
      exact hxint (hux' ▸ hin' _ ⟨hu'.1.lt_of_ne' hcon.1, hu'.2.lt_of_ne hcon.2⟩)
    rcases hu_end with e | e <;> rcases hu'_end with e' | e'
    · rw [← e', hux', ← hux, e, hx] at hx'
      exact h.isRimList.injective_shadow h.proper.radius_pos (by simp only [hx'])
    · refine absurd ?_ (hne ho ho')
      rw [hy', ← e', hux', ← hux, e, hx]
      rfl
    · refine absurd ?_ (hne ho' ho)
      rw [hy, ← e, hux, ← hux', e', hx']
      rfl
    · have hruns := (h.runsThrough (inr o) (hflag ho))
      have hruns' := (h.runsThrough (inr o') (hflag ho'))
      rw [hy, ← e, hux] at hruns
      rw [hy', ← e', hux'] at hruns'
      exact h.isRimList.injective_shadow h.proper.radius_pos
        (by simpa [setsOff] using congrArg (fun p => (p 0, p 1)) (hruns.unique_left hruns'))

/-- Over the disc the link is made of the strands from the entering ends and the circles. -/
private theorem exists_strand (h : L.IsPiece R hole rim circle arc)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.overDisc R.centre R.radius) :
    (∃ o, (rim o).2 = false ∧ x ∈ L.strand rim R.interior o) ∨ ∃ a, x ∈ circle a := by
  obtain ⟨hximg, hxd⟩ := hx
  obtain ⟨i, u, rfl⟩ : ∃ i u, L.curve i u = x := by simpa [Link.image] using hximg
  by_cases hall : ∀ v, L.shadow i v ∈ R.interior
  · right
    obtain ⟨a, ha⟩ : range (L.curve i) ∈ range circle := h.range_circle.symm.subset ⟨i, rfl, hall⟩
    exact ⟨a, ha ▸ mem_range_self u⟩
  left
  push Not at hall
  obtain ⟨v, hv⟩ := hall
  set g : ℝ → ℝ := fun w => ((L.shadow i w).1 - R.centre.1) ^ 2 +
    ((L.shadow i w).2 - R.centre.2) ^ 2 with hgdef
  have hgc : Continuous g :=
    have hsc := (L.contDiff_shadow_infty i).continuous
    (((continuous_fst.comp hsc).sub continuous_const).pow 2).add
      (((continuous_snd.comp hsc).sub continuous_const).pow 2)
  have hint : ∀ w, L.shadow i w ∈ R.interior ↔ g w < R.radius ^ 2 := fun w => by
    rw [interior_eq]; rfl
  by_cases huint : L.shadow i u ∈ R.interior
  swap
  · -- on the rim
    have hon : g u = R.radius ^ 2 := le_antisymm hxd (not_lt.1 (mt (hint u).2 huint))
    obtain ⟨j, hj⟩ := h.isRimList.2.1 i u hon
    cases hjf : (rim j).2
    · obtain ⟨i', s, δ, hδ, hs, -, -, -, hin⟩ := exists_run h hjf
      exact ⟨j, hjf, i', s, δ, s, hs, ⟨le_rfl, by linarith⟩, hin, hs.trans hj⟩
    · rcases hp : arc (inr j) with ⟨z, -⟩ | o
      · exact isEmptyElim z
      have hof : (rim o).2 = false := by
        have := h.arc_flag (inr j)
        simpa [hp, setsOff, hjf] using this
      have hback : arc (inr o) = inr j := hp ▸ h.arc_arc _
      obtain ⟨i', s, δ, hδ, hs, he, -, -, hin⟩ := exists_run h hof
      rw [hback] at he
      exact ⟨o, hof, i', s, δ, s + δ, hs, ⟨by linarith, le_rfl⟩, hin,
        he.symm.trans (by simpa [setsOff] using hj)⟩
  -- inside: go back to the last point that is not
  set v₀ : ℝ := v + (⌊u - v⌋ : ℤ) with hv₀
  have hv₀u : v₀ ≤ u := by linarith [Int.floor_le (u - v)]
  have hne : (Icc v₀ u ∩ {w | R.radius ^ 2 ≤ g w}).Nonempty := by
    refine ⟨v₀, left_mem_Icc.2 hv₀u, ?_⟩
    show R.radius ^ 2 ≤ g v₀
    refine not_lt.1 fun hlt => hv ?_
    rw [← L.shadow_add_int i v ⌊u - v⌋]
    exact (hint _).2 hlt
  obtain ⟨s₀, ⟨hs₀, hgs₀⟩, hmax⟩ := (isCompact_Icc.inter_right
    (isClosed_le continuous_const hgc)).exists_isGreatest hne
  have hs₀u : s₀ < u := hs₀.2.lt_of_ne fun e => by
    rw [e] at hgs₀
    exact absurd ((hint u).1 huint) (not_lt.2 hgs₀)
  have hbetween : ∀ w ∈ Ioc s₀ u, g w < R.radius ^ 2 := fun w hw => not_le.1 fun hle =>
    (hmax ⟨⟨hs₀.1.trans hw.1.le, hw.2⟩, hle⟩).not_gt hw.1
  have hev : ∀ᶠ w in 𝓝[>] s₀, g w < R.radius ^ 2 :=
    eventually_of_mem (Ioc_mem_nhdsGT hs₀u) hbetween
  have hon : g s₀ = R.radius ^ 2 := le_antisymm
    (le_of_tendsto ((hgc.tendsto s₀).mono_left nhdsWithin_le_nhds) (hev.mono fun _ => le_of_lt))
    hgs₀
  obtain ⟨j, hj⟩ := h.isRimList.2.1 i s₀ hon
  obtain ⟨i', s', hs', hne', hflag⟩ := h.isRimList.1 j
  obtain ⟨rfl, q, rfl⟩ := L.eq_imp i i' s₀ s' (hj.symm.trans hs'.symm)
  have hjf : (rim j).2 = false := by
    refine Bool.eq_false_iff.2 fun ht => ?_
    have hpos : 0 < L.radialSpeed R.centre i s₀ := by
      have := hflag.1 ht
      simpa [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int] using this
    obtain ⟨t, ht₁, ht₂, ht₃⟩ := ((eventually_gt_of_deriv_pos
      (L.hasDerivAt_sqDist R.centre i s₀ true) (by simp [dirSign]; linarith)).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 hs₀u))).and
          self_mem_nhdsWithin)).exists
    simp only [dirSign, if_true, mul_zero, add_zero, one_mul] at ht₁
    have h3 : (0 : ℝ) < t := ht₃
    have := hbetween (s₀ + t) ⟨by linarith, by linarith⟩
    simp only [hgdef] at this hon
    linarith
  obtain ⟨i'', s, δ, hδ, hs, -, hs_out, he_out, hin⟩ := exists_run h hjf
  obtain ⟨rfl, p, rfl⟩ := L.eq_imp i i'' s₀ s (hj.symm.trans hs.symm)
  refine ⟨j, hjf, i, s₀ + p, δ, u + p, hs, ⟨by linarith, ?_⟩, hin, L.curve_add_int i u p⟩
  by_contra hgt
  refine he_out ?_
  rw [show s₀ + p + δ = (s₀ + δ) + (p : ℤ) by ring, L.shadow_add_int]
  exact (hint _).2 (hbetween _ ⟨by linarith, by push Not at hgt; linarith⟩)

end Piece

variable {m : ℕ} {e : Fin m → PictureEnd} {T : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A tangle over a disc is a piece there. -/
theorem IsFilling.isPiece (h : L.IsFilling (.disc c r) e T point ends circle) :
    L.IsPiece ⟨c, r, fun x => .crossing (point x)⟩ (fun x => ends x) e circle (tangleArc T) := by
  rcases h.refines with ⟨c', r', hH, hP⟩ | ⟨hk, -⟩
  · obtain ⟨rfl, rfl⟩ := PictureHole.disc.inj hH
    exact hP
  · have := hk.hole_eq (Fin.cast hk.eq_one.symm 0)
    simp at this

/-- Where no two points of the link lie over one the tangle has no crossings. -/
theorem IsFilling.isEmpty_crossings (h : L.IsFilling (.disc c r) e T point ends circle)
    (hinj : ∀ i s j t, L.shadow i s ∈ roundDisc c r → L.shadow i s = L.shadow j t →
      L.curve i s = L.curve j t) : IsEmpty (Fin T.numCrossings) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := h.isPiece.isHoleList x
  have hmem : point x ∈ roundDisc c r :=
    le_of_lt (α := ℝ) (h.isPiece.proper.subset x (mem_singleton (point x)))
  rw [hinj u.1 u.2 w.1 w.2 (hu ▸ hmem) (hu.trans hw.symm)] at hz
  exact lt_irrefl _ hz

/-- Where the link over the disc is one arc the tangle has no circle and two ends. -/
theorem IsFilling.eq_two_of_homeomorph (h : L.IsFilling (.disc c r) e T point ends circle)
    [IsEmpty (Fin T.numCrossings)] (φ : L.overDisc c r ≃ₜ Icc (0 : ℝ) 1) :
    T.numFreeCircles = 0 ∧ m = 2 := by
  classical
  have hP := h.isPiece
  let ι := {o : Fin m // (e o).2 = false} ⊕ Fin T.numFreeCircles
  set U : Set (ℝ × ℝ) := (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior
  let C : ι → Set (EuclideanSpace ℝ (Fin 3)) := Sum.elim (fun o => L.strand e U o.1) circle
  have hcirc : ∀ a, ∃ i, circle a = range (L.curve i) ∧ ∀ s, L.shadow i s ∈ U := fun a =>
    hP.range_circle.subset (mem_range_self a)
  -- each strand is one compact run
  have hrun : ∀ o : {o // (e o).2 = false}, ∃ i s δ, 0 < δ ∧ L.curve i s = (e o).1 ∧
      (setsOff (fun x => ends x) e (tangleArc T (inr o.1))).1 = L.curve i (s + δ) ∧
      (∀ v ∈ Ioo s (s + δ), L.shadow i v ∈ U) ∧
        C (inl o) = L.curve i '' Icc s (s + δ) := fun o => by
    obtain ⟨i, s, δ, hδ, hs, he, hs_out, he_out, hin⟩ := exists_run hP o.2
    refine ⟨i, s, δ, hδ, hs, he, hin, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨i', s', δ', u, hs', hu, hin', hux⟩
      obtain ⟨rfl, q, rfl⟩ := L.eq_imp i i' s s' (hs.trans hs'.symm)
      refine ⟨u - q, ⟨by linarith [hu.1], ?_⟩, ?_⟩
      · by_contra hgt
        push Not at hgt
        refine he_out ?_
        rw [← L.shadow_add_int i (s + δ) q]
        exact hin' _ ⟨by linarith, by linarith [hu.2]⟩
      · rw [← L.curve_add_int i (u - q) q, sub_add_cancel, hux]
    · rintro x ⟨u, hu, rfl⟩
      exact ⟨i, s, δ, u, hs, hu, hin, rfl⟩
  have hsub : ∀ a, C a ⊆ L.overDisc c r := by
    have hUsub : U ⊆ roundDisc c r := fun P hP' => le_of_lt (α := ℝ) hP'.1
    rintro (o | a) x hx
    · obtain ⟨i, s, δ, hδ, hs, he, hin, hC⟩ := hrun o
      rw [hC] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine ⟨mem_iUnion.2 ⟨i, u, rfl⟩, ?_⟩
      have hcl : MapsTo (L.shadow i) (closure (Ioo s (s + δ))) (roundDisc c r) :=
        MapsTo.closure_left (fun v hv => hUsub (hin v hv)) (L.contDiff_shadow_infty i).continuous
          (isClosed_le (by fun_prop) continuous_const)
      exact hcl ((closure_Ioo (show s < s + δ by linarith).ne).symm ▸ hu)
    · obtain ⟨i, hi, hin⟩ := hcirc a
      rw [show C (inr a) = circle a from rfl, hi] at hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hUsub (hin u)⟩
  have hclosed : ∀ a, IsClosed (C a) := by
    rintro (o | a)
    · obtain ⟨i, s, δ, -, -, -, -, hC⟩ := hrun o
      exact hC ▸ (isCompact_Icc.image (L.smooth i).continuous).isClosed
    · obtain ⟨i, hi, -⟩ := hcirc a
      rw [show C (inr a) = circle a from rfl, hi,
        ← Function.Periodic.image_uIcc (L.periodic i) one_ne_zero 0]
      exact (isCompact_uIcc.image (L.smooth i).continuous).isClosed
  have hdisj : ∀ a b, (C a ∩ C b).Nonempty → a = b := by
    have hsc : ∀ o a x, x ∈ C (inl o) → x ∈ C (inr a) → False := fun o a x hxo hxa => by
      obtain ⟨i, hi, hin⟩ := hcirc a
      obtain ⟨i', s, δ, -, hs, -, -, hC⟩ := hrun o
      rw [hC] at hxo
      obtain ⟨u, -, rfl⟩ := hxo
      rw [show C (inr a) = circle a from rfl, hi] at hxa
      obtain ⟨v, hv⟩ := hxa
      obtain ⟨rfl, -⟩ := L.eq_imp i i' v u hv
      refine setsOff_notMem_interior hP.isHoleList hP.isRimList (inr o.1) ?_
      simp only [setsOff, Sum.elim_inr, ← hs]
      exact hin s
    rintro (o | a) (o' | a') ⟨x, hx, hx'⟩
    · obtain ⟨i, s, δ, -, hs, he, hin, hC⟩ := hrun o
      obtain ⟨i', s', δ', -, hs', he', hin', hC'⟩ := hrun o'
      rw [hC] at hx
      rw [hC'] at hx'
      obtain ⟨u, hu, hux⟩ := hx
      obtain ⟨u', hu', hux'⟩ := hx'
      exact congrArg inl (Subtype.ext
        (strand_inj hP o.2 o'.2 hs he hin hu hux hs' he' hin' hu' hux'))
    · exact (hsc o a' x hx hx').elim
    · exact (hsc o' a x hx' hx).elim
    · obtain ⟨i, hi, -⟩ := hcirc a
      obtain ⟨i', hi', -⟩ := hcirc a'
      refine congrArg inr (hP.circle_injective ?_)
      rw [show C (inr a) = circle a from rfl, hi] at hx
      rw [show C (inr a') = circle a' from rfl, hi'] at hx'
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hx'
      obtain ⟨rfl, -⟩ := L.eq_imp i i' u u' (hu.trans hu'.symm)
      exact hi.trans hi'.symm
  have hcover : ∀ x ∈ L.overDisc c r, ∃ a, x ∈ C a := fun x hx => by
    rcases exists_strand hP hx with ⟨o, ho, hxo⟩ | ⟨a, ha⟩
    exacts [⟨inl ⟨o, ho⟩, hxo⟩, ⟨inr a, ha⟩]
  -- connected: there is one
  have hpre : IsPreconnected (L.overDisc c r) := by
    have := φ.symm.surjective.range_eq ▸ isPreconnected_range φ.symm.continuous
    simpa using this.image _ continuous_subtype_val.continuousOn
  obtain ⟨z₀, hz₀⟩ : (L.overDisc c r).Nonempty := ⟨_, (φ.symm ⟨0, left_mem_Icc.2 zero_le_one⟩).2⟩
  obtain ⟨a₀, ha₀⟩ := hcover z₀ hz₀
  have hall : L.overDisc c r ⊆ C a₀ := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre (C a₀) (⋃ b ∈ ({a₀}ᶜ : Set ι), C b)
      (hclosed a₀) (Set.Finite.isClosed_biUnion (Set.toFinite _) fun b _ => hclosed b) ?_
      ?_).resolve_right fun hsub' => ?_
    · intro x hx
      obtain ⟨a, ha⟩ := hcover x hx
      rcases eq_or_ne a a₀ with rfl | hne
      exacts [.inl ha, .inr (mem_biUnion hne ha)]
    · refine eq_empty_of_forall_notMem fun x ⟨_, hxa, hxb⟩ => ?_
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxb
      exact hb (hdisj b a₀ ⟨x, hxb, hxa⟩)
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hsub' hz₀)
      exact hb (hdisj b a₀ ⟨z₀, hxb, ha₀⟩)
  have hne : ∀ a, (C a).Nonempty := by
    rintro (o | a)
    · obtain ⟨i, s, δ, hδ, -, -, -, hC⟩ := hrun o
      exact ⟨_, hC ▸ mem_image_of_mem _ (left_mem_Icc.2 (by linarith : s ≤ s + δ))⟩
    · obtain ⟨i, hi, -⟩ := hcirc a
      exact ⟨L.curve i 0, by show _ ∈ circle a; rw [hi]; exact mem_range_self 0⟩
  have huniq : ∀ a, a = a₀ := fun a => by
    obtain ⟨x, hx⟩ := hne a
    exact hdisj a a₀ ⟨x, hx, hall (hsub a hx)⟩
  rcases a₀ with o₀ | a₀
  · refine ⟨?_, ?_⟩
    · by_contra hnf
      exact Sum.inr_ne_inl (huniq (inr ⟨0, Nat.pos_of_ne_zero hnf⟩))
    · rcases hp : tangleArc T (inr o₀.1) with ⟨z, -⟩ | o₁
      · exact isEmptyElim z
      have ho₁ : (e o₁).2 = true := by
        have := hP.arc_flag (inr o₀.1)
        simpa [hp, setsOff, o₀.2] using this
      have honly : ∀ o, o = o₀.1 ∨ o = o₁ := fun o => by
        cases ho : (e o).2
        · exact .inl (congrArg Subtype.val (Sum.inl_injective (huniq (inl ⟨o, ho⟩))))
        · rcases hq : tangleArc T (inr o) with ⟨z, -⟩ | o'
          · exact isEmptyElim z
          have ho' : (e o').2 = false := by
            have := hP.arc_flag (inr o)
            simpa [hq, setsOff, ho] using this
          obtain rfl : o' = o₀.1 :=
            congrArg Subtype.val (Sum.inl_injective (huniq (inl ⟨o', ho'⟩)))
          refine .inr (Sum.inr_injective (α := Σ i : Fin T.numCrossings, Fin 4) ?_)
          rw [← hp, ← hq, hP.arc_arc]
      have hne' : o₀.1 ≠ o₁ := fun heq => by
        rw [← heq, o₀.2] at ho₁; exact Bool.noConfusion ho₁
      have huniv : (Finset.univ : Finset (Fin m)) = {o₀.1, o₁} :=
        Finset.ext fun o => by simpa using honly o
      simpa [Finset.card_pair hne'] using congrArg Finset.card huniv
  · -- a circle in an interval
    exfalso
    obtain ⟨i, hi, hin⟩ := hcirc a₀
    have hmem : ∀ u, L.curve i u ∈ L.overDisc c r := fun u =>
      hsub (inr a₀) (show _ ∈ circle a₀ from hi ▸ mem_range_self u)
    obtain ⟨s, t, hst, hne⟩ := exists_ne_int_of_periodic
      (g := fun u => (φ ⟨L.curve i u, hmem u⟩ : ℝ))
      (continuous_subtype_val.comp (φ.continuous.comp ((L.smooth i).continuous.subtype_mk _)))
      fun u => by simp [L.periodic i u]
    obtain ⟨-, q, hq⟩ := L.eq_imp i i s t (congrArg Subtype.val (φ.injective (Subtype.ext hst)))
    exact hne q hq

/-- Where the link over the disc is made of paths, those not in `closed` reaching the rim, the
tangle has at most as many circles as there are paths in `closed`. -/
theorem IsFilling.numFreeCircles_le (h : L.IsFilling (.disc c r) e T point ends circle) {p : ℕ}
    {closed : Finset (Fin p)} {γ : Fin p → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (hcover : L.overDisc c r = ⋃ j, γ j '' Icc 0 1)
    (hrim : ∀ j ∉ closed, (γ j 0 0 - c.1) ^ 2 + (γ j 0 1 - c.2) ^ 2 = r ^ 2) :
    T.numFreeCircles ≤ closed.card := by
  classical
  have hP := h.isPiece
  -- each circle contains the first point of a closed path
  have key : ∀ a, ∃ j ∈ closed, γ j 0 ∈ circle a := fun a => by
    obtain ⟨i, hi, hin⟩ := hP.range_circle.subset (mem_range_self a)
    have hmem : L.curve i 0 ∈ L.overDisc c r :=
      ⟨mem_iUnion.2 ⟨i, 0, rfl⟩, le_of_lt (α := ℝ) (hin 0).1⟩
    rw [hcover] at hmem
    obtain ⟨j, s, hs, hjs⟩ := mem_iUnion.1 hmem
    have hsub : γ j '' Icc 0 1 ⊆ L.image := fun x hx =>
      (show x ∈ L.overDisc c r from hcover ▸ mem_iUnion.2 ⟨j, hx⟩).1
    have hclosed : ∀ l, IsClosed (range (L.curve l)) := fun l => by
      rw [← Function.Periodic.image_uIcc (L.periodic l) one_ne_zero 0]
      exact (isCompact_uIcc.image (L.smooth l).continuous).isClosed
    have hle : γ j '' Icc 0 1 ⊆ range (L.curve i) := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_Icc.image _ (hγ j)) (range (L.curve i))
        (⋃ l ∈ ({i}ᶜ : Set (Fin L.numComponents)), range (L.curve l)) (hclosed i)
        (Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ => hclosed l) ?_ ?_).resolve_right
        fun hsub' => ?_
      · intro x hx
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hx)
        rcases eq_or_ne l i with rfl | hne
        exacts [.inl hl, .inr (mem_biUnion hne hl)]
      · refine eq_empty_of_forall_notMem fun x ⟨_, ⟨u, hu⟩, hx⟩ => ?_
        obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.1 hx
        exact hl (L.eq_imp l i v u (hv.trans hu.symm)).1
      · obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.1 (hsub' ⟨s, hs, hjs⟩)
        exact hl (L.eq_imp l i v 0 hv).1
    obtain ⟨u, hu⟩ := hle ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    refine ⟨j, ?_, hi ▸ ⟨u, hu⟩⟩
    by_contra hj
    have hlt := (hin u).1
    have hon := hrim j hj
    simp only [openRoundDisc, shadow, mem_ofPred_eq, hu] at hlt
    linarith
  choose f hf hfmem using key
  have hinj : Function.Injective f := fun a b hab => by
    obtain ⟨i, hi, -⟩ := hP.range_circle.subset (mem_range_self a)
    obtain ⟨l, hl, -⟩ := hP.range_circle.subset (mem_range_self b)
    obtain ⟨u, hu⟩ := (show γ (f a) 0 ∈ range (L.curve i) from hi ▸ hfmem a)
    obtain ⟨v, hv⟩ := (show γ (f a) 0 ∈ range (L.curve l) from hl ▸ hab ▸ hfmem b)
    obtain ⟨rfl, -⟩ := L.eq_imp i l u v (hu.trans hv.symm)
    exact hP.circle_injective (hi.trans hl.symm)
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card
    (show Finset.univ.image f ⊆ closed from Finset.image_subset_iff.2 fun a _ => hf a)

end Link

end Canon

end
