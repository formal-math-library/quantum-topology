/-
Squares with paired sides and the surfaces of polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.PairedDisc
import Canon.Published3.Surface.PolygonScheme
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Squares with paired sides

Some proofs cut the boundary of a square into `n` sides of equal length and glue them in pairs,
reversed.  A polygon with its sides identified in pairs is a closed disc whose boundary circle is
cut into arcs.  A homeomorphism of the disc to the square carries arcs to sides, and then the
surface of the polygon is the space that arises from the square.

## Main definitions and results

* `Published3.Links.PairedDisc.scheme`: the polygon of a pairing of the sides.
* `Published3.Links.PairedDisc.discSquare`: the homeomorphism of the disc to the square.
* `Published3.Links.PairedDisc.mk_eq_iff`: the points that are glued.
* `Published3.Links.PairedDisc.exists_homeomorph`: a set with a paired disc is the surface of the
  polygon.
* `Published3.Links.PairedDisc.exists_pairedDisc_iff`: which maps and sections are paired discs.
-/

noncomputable section

open LowDimensionalTopology.Tower Metric Relation Set Topology

namespace Published3.Links.PairedDisc

/-! ### The disc and the square -/

/-- The perimeter of the square as a map of the circle of length one. -/
def rim : AddCircle (1 : ℝ) → ℝ × ℝ :=
  Function.Periodic.lift (f := perimeter) fun u => by simpa using perimeter_add_intCast u 1

theorem rim_coe (u : ℝ) : rim u = perimeter u := rfl

theorem continuous_rim : Continuous rim :=
  continuous_perimeter.quotient_lift _

theorem norm_rim (x : AddCircle (1 : ℝ)) : ‖rim x‖ = 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H u => exact norm_perimeter u

theorem injective_rim : Function.Injective rim := by
  intro x y h
  induction x using QuotientAddGroup.induction_on with | H u => ?_
  induction y using QuotientAddGroup.induction_on with | H v => ?_
  have h' : Int.fract u = Int.fract v := by
    rw [← perimeterArg_perimeter, ← perimeterArg_perimeter]
    exact congrArg perimeterArg h
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h'
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by simp [← hk, neg_add_eq_sub]⟩

/-- Points of a normed space in polar coordinates. -/
theorem smul_eq_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r • u = s • v ↔ r = s ∧ (r = 0 ∨ u = v) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := congrArg norm h
    rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg hs] at h'
    subst h'
    exact ⟨rfl, or_iff_not_imp_left.2 fun h0 => smul_right_injective E h0 h⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

/-- The point of the disc with given polar coordinates. -/
def discPoint : C(unitInterval × AddCircle (1 : ℝ), closedBall (0 : ℂ) 1) where
  toFun p := ⟨(p.1 : ℝ) • (AddCircle.toCircle p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))

/-- The point of the square with given polar coordinates. -/
def squarePoint : C(unitInterval × AddCircle (1 : ℝ), closedBall (0 : ℝ × ℝ) 1) where
  toFun p := ⟨(p.1 : ℝ) • rim p.2, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_rim, mul_one, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).smul (continuous_rim.comp continuous_snd)

/-- Equal points of the disc are equal points of the square. -/
theorem discPoint_eq_iff (p q : unitInterval × AddCircle (1 : ℝ)) :
    discPoint p = discPoint q ↔ squarePoint p = squarePoint q := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  refine (smul_eq_smul_iff (Circle.norm_coe _) (Circle.norm_coe _) p.1.2.1 q.1.2.1).trans
    (Iff.trans ?_ (smul_eq_smul_iff (norm_rim _) (norm_rim _) p.1.2.1 q.1.2.1).symm)
  rw [Circle.coe_inj, (AddCircle.injective_toCircle one_ne_zero).eq_iff, injective_rim.eq_iff]

theorem isQuotientMap_discPoint : IsQuotientMap discPoint := by
  refine discPoint.continuous.isClosedMap.isQuotientMap discPoint.continuous fun z => ?_
  refine ⟨(⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩,
    ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))), Subtype.ext ?_⟩
  have h : 2 * Real.pi / 1 * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    rw [div_one, mul_div_cancel₀ _ (by positivity)]
  change (‖(z : ℂ)‖ : ℝ) • (AddCircle.toCircle _ : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, h, Circle.coe_exp, Complex.real_smul,
    Complex.norm_mul_exp_arg_mul_I]

theorem isQuotientMap_squarePoint : IsQuotientMap squarePoint := by
  refine squarePoint.continuous.isClosedMap.isQuotientMap squarePoint.continuous fun z => ?_
  have hu : ∃ u : ℝ, ‖(z : ℝ × ℝ)‖ • perimeter u = z := by
    rcases eq_or_ne (z : ℝ × ℝ) 0 with h | h
    · exact ⟨0, by rw [h, norm_zero, zero_smul]⟩
    · obtain ⟨u, -, hu⟩ := exists_perimeter_eq (x := ‖(z : ℝ × ℝ)‖⁻¹ • (z : ℝ × ℝ)) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])
      exact ⟨u, by rw [hu, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]⟩
  obtain ⟨u, hu⟩ := hu
  exact ⟨(⟨‖(z : ℝ × ℝ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩, (u : AddCircle (1 : ℝ))),
    Subtype.ext hu⟩

theorem factorsThrough_squarePoint : Function.FactorsThrough squarePoint discPoint :=
  fun p q => (discPoint_eq_iff p q).1

theorem factorsThrough_discPoint : Function.FactorsThrough discPoint squarePoint :=
  fun p q => (discPoint_eq_iff p q).2

theorem lift_discPoint (p : unitInterval × AddCircle (1 : ℝ)) :
    isQuotientMap_discPoint.lift squarePoint factorsThrough_squarePoint (discPoint p) =
      squarePoint p :=
  DFunLike.congr_fun (isQuotientMap_discPoint.lift_comp squarePoint factorsThrough_squarePoint) p

theorem lift_squarePoint (p : unitInterval × AddCircle (1 : ℝ)) :
    isQuotientMap_squarePoint.lift discPoint factorsThrough_discPoint (squarePoint p) =
      discPoint p :=
  DFunLike.congr_fun (isQuotientMap_squarePoint.lift_comp discPoint factorsThrough_discPoint) p

/-- The homeomorphism of the disc to the square that keeps the polar coordinates. -/
def discSquare : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun := isQuotientMap_discPoint.lift squarePoint factorsThrough_squarePoint
  invFun := isQuotientMap_squarePoint.lift discPoint factorsThrough_discPoint
  left_inv z := by
    obtain ⟨p, rfl⟩ := isQuotientMap_discPoint.surjective z
    rw [lift_discPoint, lift_squarePoint]
  right_inv z := by
    obtain ⟨p, rfl⟩ := isQuotientMap_squarePoint.surjective z
    rw [lift_squarePoint, lift_discPoint]

/-! ### The polygon of a pairing -/

variable {n K : ℕ} {pair : Fin n → Fin n} (hinv : Function.Involutive pair)
  (hne : ∀ i, pair i ≠ i)

include hinv in
/-- A pair of sides is known from the first of them. -/
theorem min_eq_min_iff (i j : Fin n) : min i (pair i) = min j (pair j) ↔ j = i ∨ j = pair i := by
  constructor
  · intro h
    rcases min_choice i (pair i) with h1 | h1 <;> rcases min_choice j (pair j) with h2 | h2 <;>
      rw [h1, h2] at h
    · exact .inl h.symm
    · exact .inr (by rw [h, hinv])
    · exact .inr h.symm
    · exact .inl (hinv.injective h.symm)
  · rintro (rfl | rfl)
    · rfl
    · rw [hinv, min_comm]

/-- The polygon whose sides are identified in the pairs of `pair`, reversed: the letter of a pair is
its first side, and it is inverted at the second one. -/
def scheme : PolygonScheme (Fin n) where
  word := List.ofFn fun i => (min i (pair i), decide (i < pair i))
  count_letter x hx := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    have h : (Finset.univ.filter fun l => min k (pair k) = min l (pair l)) = {k, pair k} := by
      ext l
      simpa using min_eq_min_iff hinv k l
    rw [List.map_ofFn, ← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
    exact (congrArg Finset.card h).trans (Finset.card_pair (hne k).symm)

theorem length_word : (scheme hinv hne).word.length = n :=
  List.length_ofFn

theorem get_word (r : Fin (scheme hinv hne).word.length) {i : Fin n} (hi : (r : ℕ) = i) :
    (scheme hinv hne).word.get r = (min i (pair i), decide (i < pair i)) := by
  obtain rfl : Fin.cast (length_word hinv hne) r = i := Fin.ext hi
  exact List.get_ofFn _ r

/-- The homeomorphism carries the arcs of the polygon to the sides of the square. -/
theorem discSquare_sidePoint (r : Fin (scheme hinv hne).word.length) (t : unitInterval) {i : Fin n}
    (hi : (r : ℕ) = i) : (discSquare ((scheme hinv hne).sidePoint r t) : ℝ × ℝ) =
      side n i (if i < pair i then t else 1 - t) := by
  have h : (scheme hinv hne).sidePoint r t = discPoint (1,
      (((i + (if i < pair i then (t : ℝ) else 1 - t)) / n : ℝ) : AddCircle (1 : ℝ))) := by
    refine Subtype.ext ?_
    simp only [PolygonScheme.sidePoint, discPoint]
    rw [get_word hinv hne r hi]
    simp only [length_word, hi, decide_eq_true_eq]
    refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [AddCircle.toCircle_apply_mk, div_one, mul_div_assoc]
  rw [h]
  exact (congrArg Subtype.val (lift_discPoint _)).trans (one_smul ℝ _)

/-- The arcs that are glued go to paired sides, run in opposite directions. -/
theorem eqvGen_of_glued {z w : closedBall (0 : ℂ) 1} (h : (scheme hinv hne).Glued z w) :
    EqvGen (PairRel pair) (discSquare z) (discSquare w) := by
  obtain ⟨r, s, t, hrs, rfl, rfl⟩ := h
  let i : Fin n := Fin.cast (length_word hinv hne) r
  let j : Fin n := Fin.cast (length_word hinv hne) s
  rw [get_word hinv hne r (i := i) rfl, get_word hinv hne s (i := j) rfl] at hrs
  rw [discSquare_sidePoint hinv hne r t (i := i) rfl,
    discSquare_sidePoint hinv hne s t (i := j) rfl]
  rcases (min_eq_min_iff hinv i j).1 hrs with h | h <;> rw [h]
  · exact .refl _
  · refine .rel _ _ ⟨i, _, ?_, rfl, ?_⟩
    · split_ifs
      exacts [t.2, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩]
    · rw [hinv]
      rcases lt_or_gt_of_ne (hne i) with h' | h'
      · rw [if_pos h', if_neg h'.not_gt, sub_sub_cancel]
      · rw [if_neg h'.not_gt, if_pos h']

/-- Paired points of two sides are glued in the polygon. -/
theorem glued_of_pairRel {z w : closedBall (0 : ℂ) 1}
    (h : PairRel pair (discSquare z) (discSquare w)) : (scheme hinv hne).Glued z w := by
  obtain ⟨i, s, hs, hz, hw⟩ := h
  let r (j : Fin n) : Fin (scheme hinv hne).word.length := Fin.cast (length_word hinv hne).symm j
  let t : unitInterval := ⟨if i < pair i then s else 1 - s, by
    split_ifs
    exacts [hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩]⟩
  refine ⟨r i, r (pair i), t, ?_, discSquare.injective (Subtype.ext (hz.trans ?_)),
    discSquare.injective (Subtype.ext (hw.trans ?_))⟩
  · rw [get_word hinv hne (r i) (i := i) rfl, get_word hinv hne (r (pair i)) (i := pair i) rfl]
    exact (min_eq_min_iff hinv i (pair i)).2 (.inr rfl)
  · rw [discSquare_sidePoint hinv hne (r i) t (i := i) rfl]
    simp only [t]
    split_ifs <;> simp
  · rw [discSquare_sidePoint hinv hne (r (pair i)) t (i := pair i) rfl, hinv]
    simp only [t]
    rcases lt_or_gt_of_ne (hne i) with h' | h'
    · rw [if_pos h', if_neg h'.not_gt]
    · rw [if_neg h'.not_gt, if_pos h']

/-- **The relations agree.**  Two points of the polygon are the same point of its surface exactly if
the relation that identifies reversed points of paired sides of the square relates their images. -/
theorem mk_eq_iff (z w : closedBall (0 : ℂ) 1) :
    (Quot.mk _ z : (scheme hinv hne).Surface) = Quot.mk _ w ↔
      EqvGen (PairRel pair) (discSquare z) (discSquare w) := by
  classical
  constructor
  · intro h
    exact PairedDisc.eqvGen_map (f := fun z => (discSquare z : ℝ × ℝ))
      (fun _ _ => eqvGen_of_glued hinv hne) (Quot.eqvGen_exact h)
  · intro h
    let f : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun x =>
      if hx : x ∈ closedBall 0 1 then discSquare.symm ⟨x, hx⟩ else z
    have hf : ∀ {x} (hx : x ∈ closedBall (0 : ℝ × ℝ) 1), discSquare (f x) = x := fun {x} hx => by
      simp only [f, dif_pos hx, discSquare.apply_symm_apply]
    have h' := PairedDisc.eqvGen_map (r' := (scheme hinv hne).Glued) (f := f) (fun x y hxy => by
      refine .rel _ _ (glued_of_pairRel hinv hne ?_)
      obtain ⟨i, s, hs, rfl, rfl⟩ := hxy
      rw [hf (side_mem _ _), hf (side_mem _ _)]
      exact ⟨i, s, hs, rfl, rfl⟩) h
    have hz : ∀ z, f (discSquare z) = z := fun z =>
      discSquare.injective (Subtype.ext (hf (discSquare z).2))
    rw [hz, hz] at h'
    exact Quot.eqvGen_sound h'

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W}

/-- **Paired discs are polygons.**  If the square is mapped onto a set `T` by a paired disc, then
`T` is homeomorphic to the surface of the polygon with the same pairs of sides, and the
homeomorphism is given by the map of the square. -/
theorem exists_homeomorph (D : PairedDisc T n K) :
    ∃ e : (scheme D.pair_pair D.pair_ne).Surface ≃ₜ T,
      ∀ z, (e (Quot.mk _ z) : W) = D.map (discSquare z) := by
  have hrel : ∀ {x y}, EqvGen (PairRel D.pair) x y → D.map x = D.map y := fun h => by
    induction h with
    | rel x y h => obtain ⟨i, s, hs, rfl, rfl⟩ := h; exact D.map_side i s hs
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let g : closedBall (0 : ℂ) 1 → T := fun z =>
    ⟨D.map (discSquare z), D.mapsTo_map (discSquare z).2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact D.continuousOn_map.comp_continuous
      (continuous_subtype_val.comp discSquare.continuous) fun z => (discSquare z).2
  have hiff : ∀ z w, g z = g w ↔
      (Quot.mk _ z : (scheme D.pair_pair D.pair_ne).Surface) = Quot.mk _ w := fun z w => by
    rw [mk_eq_iff, Subtype.ext_iff]
    exact ⟨D.eqvGen_of_map_eq _ (discSquare z).2 _ (discSquare w).2, hrel⟩
  let f : (scheme D.pair_pair D.pair_ne).Surface → T :=
    Quot.lift g fun z w h => (hiff z w).2 (Quot.sound h)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨z⟩ ⟨w⟩ h
      exact (hiff z w).1 h
    · refine ⟨Quot.mk _ (discSquare.symm ⟨D.sect x, D.mapsTo_sect x.2⟩), Subtype.ext ?_⟩
      show D.map (discSquare (discSquare.symm _)) = x
      rw [discSquare.apply_symm_apply]
      exact D.map_sect x x.2
  have : CompactSpace (scheme D.pair_pair D.pair_ne).Surface :=
    inferInstanceAs (CompactSpace (Quot _))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (continuous_quot_lift _ hg), fun _ => rfl⟩

/-- **Paired discs are polygons with coordinates.**  A map of the square with a section is a paired
disc on `T` with given pairs of sides exactly if it gives a homeomorphism of the surface of the
polygon with these pairs to `T`, and the map and the section have at most `K` pieces. -/
theorem exists_pairedDisc_iff {f : ℝ × ℝ → W} {s : W → ℝ × ℝ} :
    (∃ D : PairedDisc T n K, D.pair = pair ∧ D.map = f ∧ D.sect = s) ↔
      (∃ e : (scheme hinv hne).Surface ≃ₜ T, ∀ z, (e (Quot.mk _ z) : W) = f (discSquare z)) ∧
        MapsTo s T (closedBall 0 1) ∧ (∀ x ∈ T, f (s x) = x) ∧
          HasPiecesOn K f (closedBall 0 1) ∧ HasPiecesOn K s T := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl⟩
    exact ⟨exists_homeomorph D, D.mapsTo_sect, D.map_sect, D.hasPiecesOn_map, D.hasPiecesOn_sect⟩
  · rintro ⟨⟨e, he⟩, hs, hfs, hf, hs'⟩
    have hz : ∀ z (hz : z ∈ closedBall (0 : ℝ × ℝ) 1),
        f z = e (Quot.mk _ (discSquare.symm ⟨z, hz⟩)) := fun z hz => by
      rw [he, discSquare.apply_symm_apply]
    have heq : ∀ z (hz : z ∈ closedBall (0 : ℝ × ℝ) 1) w (hw : w ∈ closedBall (0 : ℝ × ℝ) 1),
        f z = f w ↔ EqvGen (PairRel pair) z w := fun z hz' w hw' => by
      have h := mk_eq_iff hinv hne (discSquare.symm ⟨z, hz'⟩) (discSquare.symm ⟨w, hw'⟩)
      rw [discSquare.apply_symm_apply, discSquare.apply_symm_apply] at h
      rw [hz z hz', hz w hw', ← h]
      exact Subtype.coe_inj.trans e.injective.eq_iff
    exact ⟨{
      pair := pair
      map := f
      sect := s
      pair_pair := hinv
      pair_ne := hne
      continuousOn_map := continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        (continuous_subtype_val.comp (e.continuous.comp (continuous_quot_mk.comp
          discSquare.symm.continuous))) fun z => (hz z z.2).symm)
      mapsTo_map := fun z hz' => hz z hz' ▸ Subtype.coe_prop _
      mapsTo_sect := hs
      map_sect := hfs
      map_side := fun i t ht => (heq _ (side_mem _ _) _ (side_mem _ _)).2
        (.rel _ _ ⟨i, t, ht, rfl, rfl⟩)
      eqvGen_of_map_eq := fun z hz' w hw' => (heq z hz' w hw').1
      hasPiecesOn_map := hf
      hasPiecesOn_sect := hs' }, rfl, rfl, rfl⟩

end Published3.Links.PairedDisc
