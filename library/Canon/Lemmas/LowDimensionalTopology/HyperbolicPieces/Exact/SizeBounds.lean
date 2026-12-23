/-
Exact conditions on the sizes of the certificates of two lattices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Demands
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeCode
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.IsoList

/-!
# Sizes

The two lattices of a finite list of isomorphisms have their own algebraic numbers, so their
certificates are compared through rational bounds: on the translations and the radius of the
target and on the displacements of the base points by the generators.  Each side then has its own
exact inequalities.

## Main definitions

* `LowDimensionalTopology.Exact.SizeBounds`, `LowDimensionalTopology.Exact.sourceSize`,
  `LowDimensionalTopology.Exact.sourceDemands`, `LowDimensionalTopology.Exact.targetSize`,
  `LowDimensionalTopology.Exact.genSet`.

## Main results

* `LowDimensionalTopology.Exact.isSmallFor_of_sizes`: the certified sizes are those the finite list needs.
* `LowDimensionalTopology.Exact.exists_sizeBounds`: sizes that hold strictly have bounds.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Exact

/-- A rational number by numerator and denominator less one. -/
abbrev Ratio : Type := ℤ × ℕ

/-- The value of a rational. -/
def ratioVal (q : Ratio) : ℝ := q.1 / (q.2 + 1)

/-- The rational as an exact number. -/
def ratioNum (q : Ratio) : Num := numConst q.1 q.2

/-- The bounds: half the squared translations and the squared radius of the target, and the
displacements by the generators of the source and of the target. -/
abbrev SizeBounds : Type := (Ratio × Ratio) × (Ratio × Ratio)

/-- The single letters. -/
def letters (P : Presentation) : List GenWord :=
  (List.range P.1).map fun k => [(k, true)]

/-- The set of the generators. -/
def genSet (P : Presentation) : Finset (listedGroup P) :=
  valueSet P (letters P)

/-- The number is positive when the room of the radius `Q` exceeds `x`. -/
def roomGap (Q x : Num) : Num :=
  numSub (numAdd (numMul (numMul Q Q) (numMul Q Q)) (numConst 1 0))
    (numMul (numConst 2 0) (numMul (numMul Q Q) x))

/-- The inequalities of the source. -/
def sourceSize (P : Presentation) (Ms : List Mat) (D L : LatticeCode) (b : SizeBounds) :
    Obligations :=
  ([], roomGap L.bigRadius (numMul (ratioNum b.1.2) (ratioNum b.2.2)) ::
    roomGap D.bigRadius (numAdd (numConst 1 0) (ratioNum b.1.1)) ::
      (letters P).map fun w => numSub (ratioNum b.2.1) (orbit P Ms w).1)

/-- The displacements by the listed elements of the source. -/
def sourceDemands (P : Presentation) (Ms : List Mat) (D : LatticeCode) (b : SizeBounds) :
    Demands :=
  D.nearList.map fun u =>
    [(([], [numSub (orbit P Ms u).1 (numAdd (numConst 1 0) (ratioNum b.1.1))]), []),
      (([], []), [([], u)])]

/-- The inequalities of the target. -/
def targetSize (P : Presentation) (Ms : List Mat) (D L : LatticeCode) (b : SizeBounds) :
    Obligations :=
  ([], roomGap L.bigRadius (numMul (ratioNum b.1.2) (ratioNum b.2.1)) ::
    numSub (ratioNum b.1.2) (numMul D.bigRadius D.bigRadius) ::
      ((letters P).map (fun w => numSub (ratioNum b.2.2) (orbit P Ms w).1) ++
        D.cusps.map fun c => numAdd (numMul (numConst 2 0) (ratioNum b.1.1))
          (lorentzNum c.fstVec c.fstVec)))

variable {P P' : Presentation} {Ms Ms' : List Mat} {θ θ' : ℝ}

/-- The generators generate. -/
theorem closure_genSet : Subgroup.closure (genSet P : Set (listedGroup P)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨w, rfl⟩ := exists_listedVal_eq x
  suffices H : ∀ l : GenWord, (∀ p ∈ l, p.1 < P.1) →
      listedVal P l ∈ Subgroup.closure (genSet P : Set (listedGroup P)) by
    rw [← listedVal_trim w]
    exact H _ fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
  intro l hw
  induction l with
  | nil => exact listedVal_nil.symm ▸ one_mem _
  | cons p t ih =>
    rw [show p :: t = [p] ++ t from rfl, listedVal_append]
    refine mul_mem ?_ (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have hgen : listedVal P [(p.1, true)] ∈ Subgroup.closure (genSet P : Set (listedGroup P)) :=
      Subgroup.subset_closure (mem_valueSet.2
        ⟨_, List.mem_map.2 ⟨p.1, List.mem_range.2 (hw p List.mem_cons_self), rfl⟩, rfl⟩)
    obtain ⟨k, _ | _⟩ := p
    · rw [listedVal_neg]
      exact inv_mem hgen
    · exact hgen

/-- A positive gap bounds the number. -/
theorem lt_of_roomGap {Q x : Num} (hQ : 0 < numVal θ Q) (h : 0 < numVal θ (roomGap Q x)) :
    numVal θ x < (numVal θ Q ^ 2 + (numVal θ Q ^ 2)⁻¹) / 2 := by
  simp only [roomGap, numVal_sub, numVal_add, numVal_mul, numVal_const, Int.cast_one,
    Nat.cast_zero, zero_add, div_one, Int.cast_ofNat] at h
  rw [lt_div_iff₀ two_pos, ← sub_pos,
    show numVal θ Q ^ 2 + (numVal θ Q ^ 2)⁻¹ - numVal θ x * 2 =
      (numVal θ Q * numVal θ Q * (numVal θ Q * numVal θ Q) + 1 -
        2 * (numVal θ Q * numVal θ Q * numVal θ x)) / numVal θ Q ^ 2 by field_simp]
  exact div_pos h (pow_pos hQ 2)

/-- **Certified sizes are those the finite list needs.** -/
theorem isSmallFor_of_sizes {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {ρ' : listedGroup P' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (h : Realizes θ P Ms ρ)
    (h' : Realizes θ' P' Ms' ρ')
    {D L D' L' : LatticeCode} {b : SizeBounds} (hD : 0 < numVal θ D.bigRadius)
    (hL : 0 < numVal θ L.bigRadius) (hL' : 0 < numVal θ' L'.bigRadius)
    (hs : Holds θ (sourceSize P Ms D L b)) (hd : Meets θ P (sourceDemands P Ms D b))
    (ht : Holds θ' (targetSize P' Ms' D' L' b)) :
    (D.data θ P).IsSmallFor (D'.data θ' P') ρ ∧
      (∀ s ∈ genSet P, (D'.data θ' P').bigRadius ^ 2 *
        cosh (dist (ρ s (D.data θ P).center) (D.data θ P).center) ≤
          (L'.data θ' P').twiceCosh) ∧
      ∀ s ∈ genSet P', (D'.data θ' P').bigRadius ^ 2 *
        cosh (dist (ρ' s (D'.data θ' P').center) (D'.data θ' P').center) ≤
          (L.data θ P).twiceCosh := by
  have hone : ∀ {t : ℝ}, numVal t (numConst 1 0) = 1 := fun {t} => by simp
  have htwo : ∀ {t : ℝ}, numVal t (numConst 2 0) = 2 := fun {t} => by simp
  have hrat : ∀ {t : ℝ} (q : Ratio), numVal t (ratioNum q) = ratioVal q := fun {t} q =>
    numVal_const t q.1 q.2
  simp only [Holds, sourceSize, targetSize, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map] at hs ht
  obtain ⟨-, hrL, hrD, hgen⟩ := hs
  obtain ⟨-, hrL', hr, hgen', hcusp⟩ := ht
  have e1 := lt_of_roomGap hL hrL
  have e2 := lt_of_roomGap hD hrD
  have e3 := lt_of_roomGap hL' hrL'
  simp only [numVal_mul, numVal_add, hrat, hone] at e1 e2 e3
  simp only [numVal_sub, numVal_mul, hrat, sub_pos, ← sq] at hr hgen hgen'
  have hb : ∀ j, -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 <
      ratioVal b.1.1 := fun j => by
    have := hcusp _ (List.getElem_mem j.2)
    rw [numVal_add, numVal_mul, htwo, hrat, ← lorentz_vecVal] at this
    show -lorentzProd (vecVal θ' D'.cusps[j].fstVec) (vecVal θ' D'.cusps[j].fstVec) / 2 < _
    rw [Fin.getElem_fin]
    linarith
  refine ⟨⟨fun j => (le_of_lt ((add_lt_add_right (hb j) 1).trans e2)), fun j u hu hne => ?_⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hu
    obtain ⟨a, ha, hm⟩ := hd _ (List.mem_map_of_mem hw)
    rw [List.mem_cons, List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have := hm.1.2 _ List.mem_cons_self
      rw [numVal_sub, numVal_add, hone, hrat, ← h.cosh_dist_base, sub_pos] at this
      exact ((add_lt_add_right (hb j) 1).trans this).le
    · refine absurd ?_ hne
      simpa [wordsSubgroup, Subgroup.closure_empty] using hm.2 _ List.mem_cons_self
  · obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hs
    have := hgen w hw
    rw [← h.cosh_dist_base] at this
    exact (mul_le_mul hr.le this.le (cosh_pos _).le ((sq_nonneg _).trans hr.le)).trans e3.le
  · obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hs
    have := hgen' w hw
    rw [← h'.cosh_dist_base] at this
    exact (mul_le_mul hr.le this.le (cosh_pos _).le ((sq_nonneg _).trans hr.le)).trans e1.le

/-- Rationals are dense. -/
theorem exists_ratio_between {x y : ℝ} (h : x < y) : ∃ q : Ratio, x < ratioVal q ∧
    ratioVal q < y := by
  obtain ⟨q, hx, hy⟩ := exists_rat_btwn h
  have hq : ratioVal (q.num, q.den - 1) = (q : ℝ) := by
    rw [ratioVal, Nat.cast_pred q.den_pos, sub_add_cancel, ← Rat.cast_def]
  exact ⟨(q.num, q.den - 1), hq ▸ hx, hq ▸ hy⟩

/-- A radius with room above the number has a positive gap. -/
theorem roomGap_pos {Q x : Num} (hQ : 0 < numVal θ Q)
    (h : numVal θ x < (numVal θ Q ^ 2 + (numVal θ Q ^ 2)⁻¹) / 2) :
    0 < numVal θ (roomGap Q x) := by
  simp only [roomGap, numVal_sub, numVal_add, numVal_mul, numVal_const, Int.cast_one,
    Nat.cast_zero, zero_add, div_one, Int.cast_ofNat]
  rw [lt_div_iff₀ two_pos, ← sub_pos,
    show numVal θ Q ^ 2 + (numVal θ Q ^ 2)⁻¹ - numVal θ x * 2 =
      (numVal θ Q * numVal θ Q * (numVal θ Q * numVal θ Q) + 1 -
        2 * (numVal θ Q * numVal θ Q * numVal θ x)) / numVal θ Q ^ 2 by field_simp] at h
  exact (div_pos_iff_of_pos_right (pow_pos hQ 2)).1 h

open scoped Classical in
/-- **Sizes that hold strictly have rational bounds.** -/
theorem exists_sizeBounds {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {ρ' : listedGroup P' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (h : Realizes θ P Ms ρ) (h' : Realizes θ' P' Ms' ρ') {D L D' L' : LatticeCode}
    (hD : 0 < numVal θ D.bigRadius) (hL : 0 < numVal θ L.bigRadius)
    (hD' : 0 < numVal θ' D'.bigRadius) (hL' : 0 < numVal θ' L'.bigRadius)
    (htwice : ∀ j, 1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 <
      (D.data θ P).twiceCosh)
    (hnear : ∀ j, ∀ u ∈ (D.data θ P).nearList, u ≠ 1 →
      1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 <
        cosh (dist (ρ u (D.data θ P).center) (D.data θ P).center))
    (hS : ∀ s ∈ insert 1 (genSet P), (D'.data θ' P').bigRadius ^ 2 *
      cosh (dist (ρ s (D.data θ P).center) (D.data θ P).center) < (L'.data θ' P').twiceCosh)
    (hS' : ∀ s ∈ insert 1 (genSet P'), (D'.data θ' P').bigRadius ^ 2 *
      cosh (dist (ρ' s (D'.data θ' P').center) (D'.data θ' P').center) <
        (L.data θ P).twiceCosh) :
    ∃ b : SizeBounds, Holds θ (sourceSize P Ms D L b) ∧ Meets θ P (sourceDemands P Ms D b) ∧
      Holds θ' (targetSize P' Ms' D' L' b) := by
  classical
  -- one rational above all half squared translations
  obtain ⟨e, he, heD, henear⟩ : ∃ e : Ratio, (∀ j,
      -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 < ratioVal e) ∧
        1 + ratioVal e < (D.data θ P).twiceCosh ∧ ∀ u ∈ (D.data θ P).nearList, u ≠ 1 →
          1 + ratioVal e < cosh (dist (ρ u (D.data θ P).center) (D.data θ P).center) := by
    obtain ⟨m, hm, hmin⟩ := (insert ((D.data θ P).twiceCosh) (((D.data θ P).nearList.erase 1).image
      fun u => cosh (dist (ρ u (D.data θ P).center) (D.data θ P).center))).exists_min_image id
        (Finset.insert_nonempty _ _)
    obtain ⟨t, ht, htj⟩ : ∃ t < m, ∀ j,
        1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 ≤ t := by
      rcases isEmpty_or_nonempty (Fin D'.cusps.length) with hj | hj
      · exact ⟨m - 1, sub_one_lt m, fun j => isEmptyElim j⟩
      · obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j =>
          1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2
        refine ⟨_, ?_, hj₀⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact htwice j₀
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
          exact hnear j₀ u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
    obtain ⟨e, h1, h2⟩ := exists_ratio_between (sub_lt_sub_right ht 1)
    refine ⟨e, fun j => by linarith [htj j], ?_, fun u hu hu1 => ?_⟩
    · have := hmin _ (Finset.mem_insert_self _ _)
      simp only [id] at this
      linarith
    · have := hmin _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hu1, hu⟩)))
      simp only [id] at this
      linarith
  -- the largest displacements
  set q := (D'.data θ' P').bigRadius ^ 2 with hq
  have hq0 : 0 < q := pow_pos hD' 2
  obtain ⟨a, ha, hamax⟩ := (insert 1 (genSet P)).exists_max_image
    (fun s => cosh (dist (ρ s (D.data θ P).center) (D.data θ P).center))
        (Finset.insert_nonempty _ _)
  obtain ⟨a', ha', hamax'⟩ := (insert 1 (genSet P')).exists_max_image
    (fun s => cosh (dist (ρ' s (D'.data θ' P').center) (D'.data θ' P').center))
    (Finset.insert_nonempty _ _)
  obtain ⟨c, hc, hc2⟩ := exists_ratio_between ((lt_div_iff₀' hq0).2 (hS a ha))
  obtain ⟨c', hc', hc2'⟩ := exists_ratio_between ((lt_div_iff₀' hq0).2 (hS' a' ha'))
  have hc0 : 0 < ratioVal c := (cosh_pos _).trans hc
  have hc0' : 0 < ratioVal c' := (cosh_pos _).trans hc'
  obtain ⟨r, hr, hr2⟩ := exists_ratio_between (lt_min
    (((lt_div_iff₀ hc0).2 ((lt_div_iff₀' hq0).1 hc2)))
    (((lt_div_iff₀ hc0').2 ((lt_div_iff₀' hq0).1 hc2'))))
  obtain ⟨hr3, hr4⟩ := lt_min_iff.1 hr2
  have hrat : ∀ {t : ℝ} (q : Ratio), numVal t (ratioNum q) = ratioVal q := fun {t} q =>
    numVal_const t q.1 q.2
  have hone : ∀ {t : ℝ}, numVal t (numConst 1 0) = 1 := fun {t} => by simp
  refine ⟨((e, r), (c, c')), ⟨fun x hx => absurd hx (List.not_mem_nil), ?_⟩, fun cl hcl => ?_,
    ⟨fun x hx => absurd hx (List.not_mem_nil), ?_⟩⟩
  · simp only [sourceSize, List.forall_mem_cons, List.forall_mem_map]
    refine ⟨roomGap_pos hL ?_, roomGap_pos hD ?_, fun w hw => ?_⟩
    · rw [numVal_mul, hrat, hrat]
      exact (lt_div_iff₀ hc0').1 hr4
    · rw [numVal_add, hone, hrat]
      exact heD
    · rw [numVal_sub, hrat, sub_pos, ← h.cosh_dist_base]
      exact (hamax _ (Finset.mem_insert_of_mem (mem_valueSet.2 ⟨w, hw, rfl⟩))).trans_lt hc
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hcl
    by_cases h1 : listedVal P u = 1
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ⟨by simp, by simp⟩, fun m hm => ?_⟩
      rw [List.mem_singleton] at hm
      subst hm
      rw [h1]
      exact one_mem _
    · refine ⟨_, List.mem_cons_self, ⟨by simp, fun x hx => ?_⟩, by simp⟩
      rw [List.mem_singleton] at hx
      subst hx
      rw [numVal_sub, numVal_add, hone, hrat, ← h.cosh_dist_base, sub_pos]
      exact henear _ (mem_valueSet.2 ⟨u, hu, rfl⟩) h1
  · simp only [targetSize, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    refine ⟨roomGap_pos hL' ?_, ?_, fun w hw => ?_, fun k hk => ?_⟩
    · rw [numVal_mul, hrat, hrat]
      exact (lt_div_iff₀ hc0).1 hr3
    · rw [numVal_sub, hrat, numVal_mul, sub_pos, ← sq]
      exact hr
    · rw [numVal_sub, hrat, sub_pos, ← h'.cosh_dist_base]
      exact (hamax' _ (Finset.mem_insert_of_mem (mem_valueSet.2 ⟨w, hw, rfl⟩))).trans_lt hc'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      have := he ⟨i, hi⟩
      rw [numVal_add, numVal_mul, hrat, ← lorentz_vecVal, numVal_const]
      change -lorentzProd (vecVal θ' D'.cusps[i].fstVec) (vecVal θ' D'.cusps[i].fstVec) /
          2 < _ at this
      push_cast
      linarith

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The letters are primitive recursive. -/
theorem primrec_letters : Primrec letters :=
  list_map (list_range.comp fst)
    (list_cons.comp (Primrec.pair snd (Primrec.const true)) (Primrec.const [])).to₂

/-- A rational as an exact number is primitive recursive. -/
theorem primrec_ratioNum : Primrec ratioNum :=
  Primrec.pair (list_cons.comp fst (Primrec.const [])) snd

/-- The gap of a radius is primitive recursive. -/
theorem primrec_roomGap : Primrec₂ roomGap :=
  (primrec_numSub.comp
    (primrec_numAdd.comp
      (primrec_numMul.comp (primrec_numMul.comp fst fst) (primrec_numMul.comp fst fst))
      (Primrec.const _))
    (primrec_numMul.comp (Primrec.const _)
      (primrec_numMul.comp (primrec_numMul.comp fst fst) snd))).to₂

/-- The image of the base point is primitive recursive. -/
theorem primrec_orbitVec :
    Primrec fun z : (Presentation × List Mat) × GenWord => orbit z.1.1 z.1.2 z.2 :=
  (primrec_applyWord.comp (Primrec.pair
    (Primrec.pair (snd.comp fst) (primrec_trim.comp (fst.comp (fst.comp fst)) snd))
    (Primrec.const unitVecs.1))).of_eq fun _ => rfl

/-- The bounds on the letters are primitive recursive. -/
theorem primrec_letterGaps :
    Primrec fun z : (Presentation × List Mat) × Ratio =>
      (letters z.1.1).map fun w => numSub (ratioNum z.2) (orbit z.1.1 z.1.2 w).1 :=
  list_map (primrec_letters.comp (fst.comp fst))
    (primrec_numSub.comp (primrec_ratioNum.comp (snd.comp fst))
      (fst.comp (primrec_orbitVec.comp (Primrec.pair (fst.comp fst) snd)))).to₂

/-- **The inequalities of the source are primitive recursive.** -/
theorem primrec_sourceSize :
    Primrec fun z : (Presentation × List Mat) × (LatticeCode × LatticeCode) × SizeBounds =>
      sourceSize z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2 := by
  have hQ : Primrec fun L : LatticeCode => L.bigRadius :=
    (fst.comp fst).comp (Primrec.of_equiv (e := LatticeCode.equiv))
  refine (Primrec.pair (Primrec.const [])
    (list_cons.comp
      (primrec_roomGap.comp (hQ.comp (snd.comp (fst.comp snd)))
        (primrec_numMul.comp (primrec_ratioNum.comp (snd.comp (fst.comp (snd.comp snd))))
          (primrec_ratioNum.comp (snd.comp (snd.comp (snd.comp snd))))))
      (list_cons.comp
        (primrec_roomGap.comp (hQ.comp (fst.comp (fst.comp snd)))
          (primrec_numAdd.comp (Primrec.const (numConst 1 0))
            (primrec_ratioNum.comp (fst.comp (fst.comp (snd.comp snd))))))
        (primrec_letterGaps.comp
          (Primrec.pair fst (fst.comp (snd.comp (snd.comp snd)))))))).of_eq fun _ => rfl

/-- The alternatives of a listed element are primitive recursive. -/
theorem primrec_displacementClause :
    Primrec fun y : ((Presentation × List Mat) × Ratio) × GenWord =>
      ([(([], [numSub (orbit y.1.1.1 y.1.1.2 y.2).1 (numAdd (numConst 1 0) (ratioNum y.1.2))]), []),
        (([], []), [([], y.2)])] : List Alternative) := by
  have ho : Primrec fun y : ((Presentation × List Mat) × Ratio) × GenWord =>
      orbit y.1.1.1 y.1.1.2 y.2 :=
    (primrec_orbitVec.comp (Primrec.pair (fst.comp fst) snd)).of_eq fun _ => rfl
  have hgap : Primrec fun y : ((Presentation × List Mat) × Ratio) × GenWord =>
      numSub (orbit y.1.1.1 y.1.1.2 y.2).1 (numAdd (numConst 1 0) (ratioNum y.1.2)) :=
    primrec_numSub.comp (fst.comp ho)
      (primrec_numAdd.comp (Primrec.const (numConst 1 0))
        (primrec_ratioNum.comp (snd.comp fst)))
  have hfirst : Primrec fun y : ((Presentation × List Mat) × Ratio) × GenWord =>
      ((([], [numSub (orbit y.1.1.1 y.1.1.2 y.2).1 (numAdd (numConst 1 0) (ratioNum y.1.2))]), []) :
        Alternative) :=
    Primrec.pair (Primrec.pair (Primrec.const []) (list_cons.comp hgap (Primrec.const [])))
      (Primrec.const [])
  have hsecond : Primrec fun y : ((Presentation × List Mat) × Ratio) × GenWord =>
      ((([], []), [([], y.2)]) : Alternative) :=
    Primrec.pair (Primrec.const (([], []) : Obligations))
      (list_cons.comp (Primrec.pair (Primrec.const []) snd) (Primrec.const []))
  exact list_cons.comp hfirst (list_cons.comp hsecond (Primrec.const []))

/-- **The demands of the source are primitive recursive.** -/
theorem primrec_sourceDemands :
    Primrec fun z : (Presentation × List Mat) × LatticeCode × SizeBounds =>
      sourceDemands z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hnear : Primrec fun z : (Presentation × List Mat) × LatticeCode × SizeBounds =>
      z.2.1.nearList :=
    ((fst.comp (fst.comp snd)).comp (Primrec.of_equiv (e := LatticeCode.equiv))).comp (fst.comp snd)
  have hp : Primrec fun y : ((Presentation × List Mat) × LatticeCode × SizeBounds) × GenWord =>
      ((y.1.1, y.1.2.2.1.1), y.2) :=
    Primrec.pair (Primrec.pair (fst.comp fst) (fst.comp (fst.comp (snd.comp (snd.comp fst))))) snd
  exact list_map hnear (primrec_displacementClause.comp hp).to₂

/-- **The inequalities of the target are primitive recursive.** -/
theorem primrec_targetSize :
    Primrec fun z : (Presentation × List Mat) × (LatticeCode × LatticeCode) × SizeBounds =>
      targetSize z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2 := by
  have hQ : Primrec fun L : LatticeCode => L.bigRadius :=
    (fst.comp fst).comp (Primrec.of_equiv (e := LatticeCode.equiv))
  have hcusps : Primrec fun L : LatticeCode => L.cusps :=
    (fst.comp (snd.comp snd)).comp (Primrec.of_equiv (e := LatticeCode.equiv))
  have hfst : Primrec fun c : CuspCode => c.fstVec :=
    (fst.comp (snd.comp fst)).comp (Primrec.of_equiv (e := CuspCode.equiv))
  have hc : Primrec fun z :
      (Presentation × List Mat) × (LatticeCode × LatticeCode) × SizeBounds =>
        z.2.1.1.cusps.map fun c => numAdd (numMul (numConst 2 0) (ratioNum z.2.2.1.1))
          (lorentzNum c.fstVec c.fstVec) :=
    list_map (hcusps.comp (fst.comp (fst.comp snd)))
      (primrec_numAdd.comp
        (primrec_numMul.comp (Primrec.const (numConst 2 0))
          (primrec_ratioNum.comp (fst.comp (fst.comp (snd.comp (snd.comp fst))))))
        (primrec_lorentzNum.comp (hfst.comp snd) (hfst.comp snd))).to₂
  refine (Primrec.pair (Primrec.const [])
    (list_cons.comp
      (primrec_roomGap.comp (hQ.comp (snd.comp (fst.comp snd)))
        (primrec_numMul.comp (primrec_ratioNum.comp (snd.comp (fst.comp (snd.comp snd))))
          (primrec_ratioNum.comp (fst.comp (snd.comp (snd.comp snd))))))
      (list_cons.comp
        (primrec_numSub.comp (primrec_ratioNum.comp (snd.comp (fst.comp (snd.comp snd))))
          (primrec_numMul.comp (hQ.comp (fst.comp (fst.comp snd)))
            (hQ.comp (fst.comp (fst.comp snd)))))
        (list_append.comp
          (primrec_letterGaps.comp (Primrec.pair fst (snd.comp (snd.comp (snd.comp snd)))))
          hc)))).of_eq fun _ => rfl

end Computability

end LowDimensionalTopology.Exact
