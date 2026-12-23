/-
The places of the labels of a cut complex in the complex that is cut.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList

/-!
# The places of the labels of a cut complex

A label of the cut complex is the centre of a face of a cell.  Its numerators are listed, and the
linear map of these points takes the space of the cut complex to what the open bands leave of the
tetrahedra.  Lists of points are composed by taking weighted means.

## Main definitions and results

* `NormalSurfaces.Haken.composePoints`, with `point_composePoints` and `primrec_composePoints`.
* `NormalSurfaces.Haken.cutPoints`, with `primrec_cutPoints` and `length_cutPoints`.
* `NormalSurfaces.Haken.exists_homeomorph_cutPoints`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface Manifold3

namespace NormalSurfaces.Haken

open Retriangulate

/-- The product of the denominators of a list of points. -/
def denominatorNat (Q : List (List ℕ)) : ℕ := Q.foldr (fun a r => a.sum * r) 1

/-- The numerators of the mean of a list of points with given weights. -/
def meanPoint (n : ℕ) (Q : List (List ℕ)) (w : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun v => sumBelow Q.length fun j =>
    w.getD j 0 * (entryNat Q j v * (denominatorNat Q / totalNat Q j))

/-- The images of the points `P` under the linear map that sends the corners to the points `Q`. -/
def composePoints (n : ℕ) (Q P : List (List ℕ)) : List (List ℕ) := P.map (meanPoint n Q)

/-- A new member in front, an old one dropped. -/
def addKey (a : List ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  bif decide (acc.idxOf a < acc.length) then acc else a :: acc

/-- The members of a list, each one once. -/
def distinctKeys (L : List (List ℕ)) : List (List ℕ) := L.foldr addKey []

/-- The numerators of the centre of a face with listed corners. -/
def facePoint (n : ℕ) (C : List (List ℕ)) : List ℕ :=
  meanPoint n ((distinctKeys C).map List.tail) ((distinctKeys C).map fun _ => 1)

/-- **The numerators of the places of the labels of the cut complex.**  No simplex has the label
zero, and its place is the centre of all labels. -/
def cutPoints (d : ℕ × List (List ℕ)) (l : List ℕ) : List (List ℕ) :=
  ((List.range (d.1 + 1)).map fun _ => 1) :: (allFaces (cutCells d l)).map (facePoint d.1)

section Computability

open Primrec

variable {α : Type*} [Primcodable α]

/-- The product of the denominators is primitive recursive. -/
theorem primrec_denominatorNat : Primrec denominatorNat :=
  list_foldr Primrec.id (const 1)
    (nat_mul.comp (primrec_sum (fst.comp snd)) (snd.comp snd)).to₂

/-- Means are primitive recursive. -/
theorem primrec_meanPoint {n : α → ℕ} {Q : α → List (List ℕ)} {w : α → List ℕ} (hn : Primrec n)
    (hQ : Primrec Q) (hw : Primrec w) : Primrec fun x => meanPoint (n x) (Q x) (w x) := by
  have hQ' : Primrec fun q : (α × ℕ) × ℕ => Q q.1.1 := hQ.comp (fst.comp fst)
  exact list_map (list_range.comp (succ.comp hn))
    (primrec_sumBelow (list_length.comp (hQ.comp fst))
      (nat_mul.comp ((list_getD 0).comp (hw.comp (fst.comp fst)) snd)
        (nat_mul.comp (primrec_entryNat hQ' snd (snd.comp fst))
          (nat_div.comp (primrec_denominatorNat.comp hQ')
            (primrec_sum ((list_getD []).comp hQ' snd))))).to₂).to₂

/-- **Composition is primitive recursive.** -/
theorem primrec_composePoints {n : α → ℕ} {Q P : α → List (List ℕ)} (hn : Primrec n)
    (hQ : Primrec Q) (hP : Primrec P) : Primrec fun x => composePoints (n x) (Q x) (P x) :=
  list_map hP (primrec_meanPoint (hn.comp fst) (hQ.comp fst) snd).to₂

/-- Keeping each member once is primitive recursive. -/
theorem primrec_distinctKeys : Primrec distinctKeys :=
  list_foldr Primrec.id (const [])
    (Primrec.cond (nat_lt.comp (list_idxOf.comp (fst.comp snd) (snd.comp snd))
      (list_length.comp (snd.comp snd))).decide (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂ |>.of_eq fun L => by
    simp only [distinctKeys, List.idxOf_lt_length_iff]
    congr 1
    funext a acc
    simp [addKey, List.idxOf_lt_length_iff]

/-- **The places of the labels are primitive recursive.** -/
theorem primrec_cutPoints : Primrec₂ cutPoints := by
  have hD : Primrec fun q : ((ℕ × List (List ℕ)) × List ℕ) × List (List ℕ) => distinctKeys q.2 :=
    primrec_distinctKeys.comp snd
  exact list_cons.comp (list_map (list_range.comp (succ.comp (fst.comp fst))) (const 1).to₂)
    (list_map (primrec_allFaces.comp (primrec_cutCells.comp fst snd))
      (primrec_meanPoint (fst.comp (fst.comp fst)) (list_map hD (list_tail.comp snd).to₂)
        (list_map hD (const 1).to₂)).to₂)

end Computability

section Means

variable {n : ℕ} {Q : List (List ℕ)} {w : List ℕ}

/-- The sum of a list over its places. -/
theorem sum_eq_univ_getD {a : List ℕ} {m : ℕ} (h : a.length = m) :
    a.sum = ∑ i : Fin m, a.getD i 0 := by
  rw [← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr h) _ _ fun i => ?_
  rw [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ i.isLt]

/-- Each denominator divides the product. -/
theorem sum_dvd_denominatorNat {a : List ℕ} (ha : a ∈ Q) : a.sum ∣ denominatorNat Q := by
  induction Q with
  | nil => simp at ha
  | cons b Q ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact dvd_mul_right _ _
    · exact (ih ha).trans (dvd_mul_left _ _)

/-- The product of positive denominators is positive. -/
theorem denominatorNat_pos (hQ : ∀ a ∈ Q, a.length = n + 1 ∧ 0 < a.sum) : 0 < denominatorNat Q := by
  induction Q with
  | nil => exact one_pos
  | cons b Q ih =>
    exact Nat.mul_pos (hQ b List.mem_cons_self).2 (ih fun a ha => hQ a (List.mem_cons_of_mem _ ha))

/-- A mean has all numerators. -/
theorem length_meanPoint : (meanPoint n Q w).length = n + 1 := by simp [meanPoint]

variable (hQ : ∀ a ∈ Q, a.length = n + 1 ∧ 0 < a.sum)
include hQ

/-- A numerator of a mean. -/
theorem getD_meanPoint (v : Fin (n + 1)) : ((meanPoint n Q w).getD v 0 : ℝ) =
    denominatorNat Q * ∑ j : Fin Q.length, (w.getD j 0 : ℝ) * PLEncoding.point n Q j v := by
  rw [meanPoint, List.getD_eq_getElem _ _ (by
    rw [List.length_map, List.length_range]
    exact v.isLt), List.getElem_map, List.getElem_range,
    sumBelow_eq_univ, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : totalNat Q j = Q[j].sum := by rw [totalNat, List.getD_eq_getElem _ _ j.isLt]; rfl
  have hT : (totalNat Q j : ℝ) ≠ 0 := by
    rw [e]
    exact_mod_cast (hQ _ (List.getElem_mem j.isLt)).2.ne'
  have hp : PLEncoding.point n Q j v = (entryNat Q j v : ℝ) / totalNat Q j := rfl
  rw [hp, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_div (e ▸ sum_dvd_denominatorNat (List.getElem_mem j.isLt)) hT]
  field_simp

/-- The denominator of a mean. -/
theorem sum_meanPoint (hw : w.length = Q.length) :
    (meanPoint n Q w).sum = denominatorNat Q * w.sum := by
  have h : ((meanPoint n Q w).sum : ℝ) = denominatorNat Q * w.sum := by
    rw [sum_eq_univ_getD length_meanPoint, sum_eq_univ_getD hw, Nat.cast_sum, Nat.cast_sum]
    simp only [getD_meanPoint hQ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,
      (sum_point_eq_one (fun a ha => ⟨(hQ a ha).1, (hQ a ha).2.ne'⟩) j.isLt).2, mul_one]
  exact_mod_cast h

/-- A mean with positive weight has a positive denominator. -/
theorem sum_meanPoint_pos (hw : w.length = Q.length) (hpos : 0 < w.sum) :
    0 < (meanPoint n Q w).sum := by
  rw [sum_meanPoint hQ hw]
  exact Nat.mul_pos (denominatorNat_pos hQ) hpos

/-- The point of a mean. -/
theorem ratPoint_meanPoint (hw : w.length = Q.length) (hpos : 0 < w.sum) :
    PLEncoding.ratPoint n (meanPoint n Q w) =
      ∑ j : Fin Q.length, ((w.getD j 0 : ℝ) / w.sum) • PLEncoding.point n Q j := by
  funext v
  have hD : (denominatorNat Q : ℝ) ≠ 0 := by exact_mod_cast (denominatorNat_pos hQ).ne'
  have hW : (w.sum : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  show ((meanPoint n Q w).getD v 0 : ℝ) / (meanPoint n Q w).sum = _
  rw [getD_meanPoint hQ, sum_meanPoint hQ hw, Nat.cast_mul, mul_div_mul_left _ _ hD,
    Finset.sum_div, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]

variable {N : ℕ} {P : List (List ℕ)} (hN : Q.length = N + 1)
  (hP : ∀ a ∈ P, a.length = N + 1 ∧ 0 < a.sum)
include hN hP

/-- **The composed points are the images of the points.** -/
theorem point_composePoints {j : ℕ} (hj : j < P.length) :
    PLEncoding.point n (composePoints n Q P) j = pointMap n Q N (PLEncoding.point N P j) := by
  obtain ⟨hlen, hpos⟩ := hP _ (List.getElem_mem hj)
  have e : (composePoints n Q P).getD j [] = meanPoint n Q P[j] := by
    rw [List.getD_eq_getElem _ _ (by simpa [composePoints] using hj)]
    simp [composePoints]
  rw [PLEncoding.point, e, ratPoint_meanPoint hQ (hlen.trans hN.symm) hpos, pointMap_apply]
  refine Fintype.sum_equiv (finCongr hN) _ _ fun i => congrArg (· • _) ?_
  show _ = ((P.getD j []).getD i 0 : ℝ) / (P.getD j []).sum
  rw [List.getD_eq_getElem _ _ hj]

/-- The composed points have all numerators, with a positive sum. -/
theorem length_composePoints : ∀ a ∈ composePoints n Q P, a.length = n + 1 ∧ 0 < a.sum := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨length_meanPoint, sum_meanPoint_pos hQ ((hP b hb).1.trans hN.symm) (hP b hb).2⟩

end Means

section Faces

/-- A member is kept once. -/
theorem mem_distinctKeys {L : List (List ℕ)} {a : List ℕ} : a ∈ distinctKeys L ↔ a ∈ L := by
  induction L with
  | nil => simp [distinctKeys]
  | cons b L ih =>
    have e : distinctKeys (b :: L) = bif decide ((distinctKeys L).idxOf b < (distinctKeys L).length)
        then distinctKeys L else b :: distinctKeys L := rfl
    rw [e, List.mem_cons, ← ih]
    simp only [List.idxOf_lt_length_iff]
    by_cases h : b ∈ distinctKeys L
    · simp only [h, decide_true, cond_true]
      exact ⟨Or.inr, fun h' => h'.elim (fun h' => h' ▸ h) id⟩
    · simp [h]

/-- No member is kept twice. -/
theorem nodup_distinctKeys (L : List (List ℕ)) : (distinctKeys L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons b L ih =>
    have e : distinctKeys (b :: L) = bif decide ((distinctKeys L).idxOf b < (distinctKeys L).length)
        then distinctKeys L else b :: distinctKeys L := rfl
    rw [e]
    simp only [List.idxOf_lt_length_iff]
    by_cases h : b ∈ distinctKeys L <;> simp [h, ih]

/-- **The listed centre is the centre of the face.** -/
theorem ratPoint_facePoint {n : ℕ} [DecidableEq (Fin (n + 1) → ℝ)] {C : List (List ℕ)} (hC : C ≠ [])
    (hkey : ∀ key ∈ C, (key.tail.length = n + 1 ∧ 0 < key.tail.sum) ∧
      PLEncoding.ratPoint n key.tail = keyPoint (n + 1) key)
    (hinj : InjOn (keyPoint (n + 1)) {key | key ∈ C}) :
    PLEncoding.ratPoint n (facePoint n C) = centreOf (C.toFinset.image (keyPoint (n + 1))) ∧
      0 < (facePoint n C).sum := by
  set D := distinctKeys C with hD
  have hmem : ∀ key, key ∈ D ↔ key ∈ C := fun _ => mem_distinctKeys
  have hQ : ∀ a ∈ D.map List.tail, a.length = n + 1 ∧ 0 < a.sum := by
    intro a ha
    obtain ⟨key, hk, rfl⟩ := List.mem_map.1 ha
    exact (hkey key ((hmem key).1 hk)).1
  have hlen : (D.map fun _ => (1 : ℕ)).length = (D.map List.tail).length := by simp
  have hsum : (D.map fun _ => (1 : ℕ)).sum = D.length := by simp
  have hpos : 0 < (D.map fun _ => (1 : ℕ)).sum := by
    rw [hsum]
    obtain ⟨key, hk⟩ := List.exists_mem_of_ne_nil C hC
    exact List.length_pos_of_mem ((hmem key).2 hk)
  refine ⟨?_, sum_meanPoint_pos hQ hlen hpos⟩
  have hnd : D.Nodup := nodup_distinctKeys C
  have hfin : D.toFinset = C.toFinset := by
    ext key
    simp [hmem]
  have hcard : C.toFinset.card = D.length := by rw [← hfin, List.toFinset_card_of_nodup hnd]
  have hinj' : InjOn (keyPoint (n + 1)) C.toFinset := fun a ha b hb =>
    hinj (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb)
  rw [centreOf, Finset.sum_image hinj', Finset.card_image_of_injOn hinj', hcard, ← hfin,
    List.sum_toFinset _ hnd, ← Fin.sum_univ_fun_getElem]
  refine (ratPoint_meanPoint hQ hlen hpos).trans
    (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun j => ?_)
  have hj : (j : ℕ) < D.length := by simpa using j.isLt
  have e₁ : (D.map fun _ => (1 : ℕ)).getD j 0 = 1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have e₂ : (D.map List.tail).getD j [] = D[(j : ℕ)].tail := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [hsum, e₁, PLEncoding.point, e₂, (hkey _ ((hmem _).1 (List.getElem_mem hj))).2, Nat.cast_one,
    one_div]
  rfl

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- The weights on the labels add up to the weights on the corners. -/
theorem sum_placeMap {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (t : τ) (y : Fin 4 → ℝ) :
    ∑ v, placeMap V t y v = ∑ b, y b := by
  simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_pi_single']
  simp

variable (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4),
  cornerLabel (tetraList d) t b = V t b)
include hV

/-- The key of a corner holds the numerators of its point, with their sum in front. -/
theorem tail_of_mem_allKeys {key : List ℕ} (hkey : key ∈ allKeys (cutCells d (coordinateList x))) :
    (key.tail.length = d.1 + 1 ∧ 0 < key.tail.sum) ∧
      PLEncoding.ratPoint d.1 key.tail = keyPoint (d.1 + 1) key := by
  classical
  simp only [allKeys, List.mem_flatMap, List.mem_map] at hkey
  obtain ⟨cell, hcell, c, hc, rfl⟩ := hkey
  obtain ⟨t, ht, hcell⟩ := List.mem_flatMap.1 hcell
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hcell
  have ht := List.mem_range.1 ht
  obtain ⟨p, hp⟩ : ∃ p : Position x ⟨t, ht⟩, ∀ k : Fin 7, pl.getD k 0 = p k := by
    obtain ⟨-, h⟩ := List.mem_filter.1 hpl
    rw [allBelow_iff] at h
    refine ⟨fun k => ⟨pl.getD k 0, Nat.lt_succ_of_le ?_⟩, fun k => rfl⟩
    rw [← coordAt_coordinateList x ⟨t, ht⟩ (k.castLE (by norm_num))]
    exact of_decide_eq_true (h k k.isLt)
  obtain ⟨h₁, h₂⟩ := IsLabelledNumbers.isListedCell hV p hp
  obtain ⟨f, D, hD, e⟩ := h₂ c hc
  obtain ⟨j, hj, -⟩ := h₁.1 c hc
  obtain ⟨m, hm, ⟨hm₀, -⟩, -⟩ := reduceKey_spec (num := (List.range (d.1 + 1)).map f) hD
  set a := ((List.range (d.1 + 1)).map f).map fun z => z * m / D with ha
  have hk : c.1 = m :: a := e.trans hm
  have hlen : a.length = d.1 + 1 := by simp [ha]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hpt : ∀ v, keyPoint (d.1 + 1) c.1 v = (a.getD v 0 : ℝ) / m := fun v => by
    rw [keyPoint, hk, List.headI_cons, List.getD_cons_succ]
  have h₁ : ∑ v, keyPoint (d.1 + 1) c.1 v = 1 := by
    rw [hj]
    exact (sum_placeMap V _ _).trans (cutPoint_mem j)
  have hs : a.sum = m := by
    have : (a.sum : ℝ) = m := by
      simp only [hpt] at h₁
      rw [← Finset.sum_div, div_eq_one_iff_eq hm'] at h₁
      rw [sum_eq_univ_getD hlen, Nat.cast_sum, h₁]
    exact_mod_cast this
  have ht' : c.1.tail = a := by rw [hk, List.tail_cons]
  rw [ht']
  refine ⟨⟨hlen, hs ▸ hm₀⟩, funext fun v => ?_⟩
  rw [hpt, PLEncoding.ratPoint, hs]

/-- The listed centre of a listed face. -/
theorem ratPoint_facePoint_of_mem [DecidableEq (Fin (d.1 + 1) → ℝ)] {C : List (List ℕ)}
    (hC : C ∈ allFaces (cutCells d (coordinateList x))) :
    PLEncoding.ratPoint d.1 (facePoint d.1 C) = centreOf (C.toFinset.image (keyPoint (d.1 + 1))) ∧
      0 < (facePoint d.1 C).sum := by
  classical
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  have hsub : ∀ key ∈ C, key ∈ allKeys (cutCells d (coordinateList x)) := by
    obtain ⟨F, hF, hCF⟩ := mem_allFaces.1 hC
    obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hCF
    exact fun key h => (List.mem_filter.1 h).1
  refine ratPoint_facePoint (fun h0 => ?_) (fun key h => tail_of_mem_allKeys hV (hsub key h))
    (hl.key_injective.mono hsub)
  have hlt : (allFaces (cutCells d (coordinateList x))).idxOf C + 1 <
      (chainList (cutCells d (coordinateList x))).1 + 1 :=
    Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 hC)
  obtain ⟨p, hp⟩ := hl.labelFace_spec.2 ⟨_, hlt⟩ (Nat.succ_ne_zero _)
  rw [IsCellListing.labelFace_idxOf hC hlt, h0] at hp
  exact hp.nonempty.ne_empty (by simp)

/-- **The places of the labels have all numerators, with a positive sum.** -/
theorem length_cutPoints : (cutPoints d (coordinateList x)).length =
    (cutList d (coordinateList x)).1 + 1 ∧
      ∀ a ∈ cutPoints d (coordinateList x), a.length = d.1 + 1 ∧ 0 < a.sum := by
  classical
  refine ⟨by simp [cutPoints, cutList, chainList], fun a ha => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · simp
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ha
    exact ⟨length_meanPoint, (ratPoint_facePoint_of_mem hV hC).2⟩

/-- **The space of the cut list is what the open bands leave of the tetrahedra**, by the linear map
to the listed points. -/
theorem exists_homeomorph_cutPoints (h : IsLabelledNumbers V x) :
    ∃ f : tetrahedraSpace (cutList d (coordinateList x)) ≃ₜ ↥(cutComplement V x),
      ∀ p, (f p : Fin (d.1 + 1) → ℝ) =
        pointMap d.1 (cutPoints d (coordinateList x)) (cutList d (coordinateList x)).1 p := by
  classical
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  obtain ⟨φ, hφ⟩ := hl.exists_homeomorph h.isCellFamily
  refine ⟨φ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell), fun p => (hφ p).trans ?_⟩
  rw [pointMap_apply, chainPoint]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨a, ha⟩ := a
  obtain _ | b := a
  · have h0 : (p : Fin ((cutList d (coordinateList x)).1 + 1) → ℝ) ⟨0, ha⟩ = 0 := by
      by_contra hne
      obtain ⟨-, l, hl', hp⟩ := mem_tetrahedraSpace_list.1 p.2
      exact Nat.not_succ_le_zero 0
        ((IsLabelledNumbers.isTetrahedronList_cutList hV h l hl').2.2 _ (hp _ hne)).1
    exact (congrArg (· • _) h0).trans ((zero_smul ℝ _).trans
      ((congrArg (· • _) h0).trans (zero_smul ℝ _)).symm)
  · have hb : b < (allFaces (cutCells d (coordinateList x))).length := Nat.lt_of_succ_lt_succ ha
    refine congrArg (_ • ·) ?_
    have e : (cutPoints d (coordinateList x)).getD (b + 1) [] =
        facePoint d.1 (allFaces (cutCells d (coordinateList x)))[b] := by
      rw [cutPoints, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hb),
        List.getElem_map]
    rw [PLEncoding.point, e, (ratPoint_facePoint_of_mem hV (List.getElem_mem hb)).1,
      IsCellListing.labelFace, if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hb]

end Faces

end NormalSurfaces.Haken
