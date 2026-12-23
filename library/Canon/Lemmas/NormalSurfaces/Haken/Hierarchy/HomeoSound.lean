/-
A certificate that passes the test gives a homeomorphism.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoTest

/-!
# Soundness of certificates of homeomorphisms

When a certificate passes, the simplices fill both spaces and meet in common faces, so the
piecewise linear map on their numbers is a homeomorphism.

## Main results

* `NormalSurfaces.Haken.exists_homeomorph_pointMap`,
  `NormalSurfaces.Haken.nonempty_homeomorph_of_homeoTest`.
-/

open Set Function NormalSurface Manifold3

namespace NormalSurfaces.Haken

section Soundness

open Retriangulate

/-- Two simplices separated by a function overlap in a proper subspace only. -/
theorem exists_submodule_of_separated {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : (κ → ℝ) →ₗ[ℝ] κ → ℝ) (ψ : (κ → ℝ) →ₗ[ℝ] ℝ) {a : κ}
    (hA : ∀ b, 0 ≤ ψ (A (Pi.single b 1))) (ha : 0 < ψ (A (Pi.single a 1)))
    (hB : ∀ b, ψ (B (Pi.single b 1)) ≤ 0) :
    ∃ s : Submodule ℝ (κ → ℝ), s ≠ ⊤ ∧ A '' solidSimplex κ ∩ B '' solidSimplex κ ⊆ s := by
  refine ⟨LinearMap.ker ψ, fun h => ha.ne' (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)), ?_⟩
  have key : ∀ (F : (κ → ℝ) →ₗ[ℝ] κ → ℝ) (y : κ → ℝ),
      ψ (F y) = ∑ b, y b * ψ (F (Pi.single b 1)) := fun F y => by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul, smul_eq_mul]
  rintro _ ⟨⟨y, hy, rfl⟩, y', hy', e⟩
  refine LinearMap.mem_ker.2 (le_antisymm ?_ ?_)
  · rw [← e, key]
    exact Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (hy'.1 b) (hB b)
  · rw [key]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hy.1 b) (hA b)

/-- The map of a simplex in the coordinates of a member. -/
noncomputable def chartMap (P : List (List ℕ)) (m l : List ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
  Matrix.toLin' (Matrix.of fun b a : Fin 4 =>
    (entryNat P (l.getD a 0) (m.getD b 0) : ℝ) / totalNat P (l.getD a 0))

/-- The linear map that sends the corners to the points. -/
noncomputable def pointMap (n : ℕ) (P : List (List ℕ)) (N : ℕ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ :=
  ∑ j : Fin (N + 1), (LinearMap.proj j).smulRight (PLEncoding.point n P j)

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)} {W : List (List ℕ × List ℕ)} {N : ℕ}

/-- The map of the corners is the sum of the weighted points. -/
theorem pointMap_apply (n : ℕ) (x : Fin (N + 1) → ℝ) :
    pointMap n P N x = ∑ j : Fin (N + 1), x j • PLEncoding.point n P j := by
  simp [pointMap]

/-- A coordinate of the image of a weight vector in a member. -/
theorem chartMap_apply (m l : List ℕ) (u : Fin 4 → ℝ) (b : Fin 4) :
    chartMap P m l u b =
      ∑ a : Fin 4, (entryNat P (l.getD a 0) (m.getD b 0) : ℝ) / totalNat P (l.getD a 0) * u a :=
  rfl

/-- A point is zero outside a member it lies in. -/
theorem point_eq_zero_of_liesIn {n : ℕ} {m l : List ℕ} (hlm : liesIn n P m l = true) {j : ℕ}
    (hj : j ∈ l) {v : Fin (n + 1)} (hv : (v : ℕ) ∉ m) : PLEncoding.point n P j v = 0 := by
  simp only [liesIn, List.all_eq_true, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff,
    List.idxOf_lt_length_iff] at hlm
  show (entryNat P j v : ℝ) / totalNat P j = 0
  simp [(hlm j hj v v.isLt).resolve_left hv]

/-- The facts stated by a passing certificate. -/
theorem of_isSubdivisionCert (h : isSubdivisionCert c P L W = true) :
    (∀ a ∈ P, a.length = c.1 + 1 ∧ 0 < a.sum) ∧
      (∀ l ∈ L, l.length = 4 ∧ (∀ j ∈ l, j < P.length) ∧
        ∃ m ∈ c.2, liesIn c.1 P m l = true ∧ 0 < chartDet P m l) ∧
      isSeparated c.1 P L W = true ∧ ∀ m ∈ c.2, fillsMember c.1 P L m = true := by
  simpa only [isSubdivisionCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_iff] using h

/-- A point with numerators not all zero has a positive denominator and sum one. -/
theorem sum_point_eq_one {n : ℕ} (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {j : ℕ}
    (hj : j < P.length) :
    (0 : ℝ) < totalNat P j ∧ ∑ v, PLEncoding.point n P j v = 1 := by
  obtain ⟨hlen, hne⟩ := hP _ (List.getElem_mem hj)
  have e : P.getD j [] = P[j] := List.getD_eq_getElem _ _ hj
  have hT : (0 : ℝ) < totalNat P j := by
    rw [totalNat, e]
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hs : ∑ v : Fin (n + 1), (entryNat P j v : ℝ) = totalNat P j := by
    simp only [totalNat, entryNat, e]
    rw [← Nat.cast_sum, Nat.cast_inj, ← Fin.sum_univ_getElem]
    refine (Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_).symm
    rw [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ i.isLt]
  refine ⟨hT, ?_⟩
  show ∑ v : Fin (n + 1), (entryNat P j v : ℝ) / totalNat P j = 1
  rw [← Finset.sum_div, hs, div_self hT.ne']

/-- The denominator of a point is positive and the point has sum one. -/
theorem total_pos_and_sum_point (h : isSubdivisionCert c P L W = true) {j : ℕ}
    (hj : j < P.length) :
    (0 : ℝ) < totalNat P j ∧ ∑ v, PLEncoding.point c.1 P j v = 1 :=
  sum_point_eq_one (fun a ha => ⟨((of_isSubdivisionCert h).1 a ha).1,
    ((of_isSubdivisionCert h).1 a ha).2.ne'⟩) hj

/-- The corners of a simplex are numbers of points. -/
theorem getD_mem_and_lt (h : isSubdivisionCert c P L W = true) {l : List ℕ} (hl : l ∈ L)
    (a : Fin 4) : l.getD a 0 ∈ l ∧ l.getD a 0 < P.length := by
  obtain ⟨h4, hlt, -⟩ := (of_isSubdivisionCert h).2.1 l hl
  rw [List.getD_eq_getElem _ _ (by rw [h4]; exact a.isLt)]
  exact ⟨List.getElem_mem _, hlt _ (List.getElem_mem _)⟩

/-- The product of the denominators of a simplex is positive. -/
theorem totalProd_pos (h : isSubdivisionCert c P L W = true) {l : List ℕ} (hl : l ∈ L) :
    0 < totalProd P l := by
  have h' : ∀ a : Fin 4, 0 < totalNat P (l.getD a 0) := fun a =>
    Nat.cast_pos.1 (total_pos_and_sum_point h (getD_mem_and_lt h hl a).2).1
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (h' 0) (h' 1)) (h' 2)) (h' 3)

/-- The determinant of the map of a simplex is the fraction summed by the test. -/
theorem abs_det_chartMap (m l : List ℕ) :
    |LinearMap.det (chartMap P m l)| = (chartDet P m l : ℝ) / totalProd P l := by
  have e : (Matrix.of fun b a : Fin 4 =>
      (entryNat P (l.getD a 0) (m.getD b 0) : ℝ) / totalNat P (l.getD a 0)).transpose =
      Matrix.of fun a b : Fin 4 => (totalNat P (l.getD a 0) : ℝ)⁻¹ *
        (Matrix.of fun a b : Fin 4 => (entryNat P (l.getD a 0) (m.getD b 0) : ℝ)) a b := by
    ext a b
    simp [div_eq_inv_mul]
  rw [chartMap, LinearMap.det_toLin', ← Matrix.det_transpose, e, Matrix.det_mul_column, abs_mul,
    ← chartDet_eq _ fun a b => rfl, abs_of_nonneg (Finset.prod_nonneg fun a _ => by positivity),
    Fin.prod_univ_four, div_eq_inv_mul, totalProd]
  push_cast
  simp only [mul_inv]
  rfl

/-- A function that separates two simplices of a passing certificate. -/
theorem exists_separating (h : isSubdivisionCert c P L W = true) {i k : ℕ} (hi : i < L.length)
    (hk : k < L.length) (hik : i ≠ k) :
    ∃ φ : (Fin (c.1 + 1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ j ∈ L[i], (j ∈ L[k] → φ (PLEncoding.point c.1 P j) = 0) ∧
        (j ∉ L[k] → 0 < φ (PLEncoding.point c.1 P j))) ∧
      (∀ j ∈ L[k], φ (PLEncoding.point c.1 P j) ≤ 0) ∧ ∃ j ∈ L[i], j ∉ L[k] := by
  obtain ⟨-, hL, hsep, -⟩ := of_isSubdivisionCert h
  simp only [isSeparated, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff] at hsep
  have hs := (hsep i hi k hk).resolve_left hik
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at hs
  generalize W.getD (i * L.length + k) ([], []) = w at hs
  simp only [separates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff,
    List.idxOf_lt_length_iff] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  let φ : (Fin (c.1 + 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ v : Fin (c.1 + 1), (((w.1.getD v 0 : ℕ) : ℝ) - (w.2.getD v 0 : ℕ)) • LinearMap.proj v
  have hφ : ∀ j < P.length, φ (PLEncoding.point c.1 P j) * totalNat P j =
      (sepValue c.1 P w.1 j : ℝ) - sepValue c.1 P w.2 j := by
    intro j hj
    have hpos := (total_pos_and_sum_point h hj).1
    have hpt : ∀ v, PLEncoding.point c.1 P j v = (entryNat P j v : ℝ) / totalNat P j := fun v => rfl
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sepValue, sumBelow_eq_univ, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, hpt]
    refine Finset.sum_congr rfl fun v _ => ?_
    field_simp
  refine ⟨φ, fun j hj => ?_, fun j hj => ?_, h3⟩
  · have hj' := (hL _ (List.getElem_mem hi)).2.1 j hj
    have e := hφ j hj'
    have hT := (total_pos_and_sum_point h hj').1
    have hv := h1 j hj
    refine ⟨fun hjk => ?_, fun hjk => ?_⟩
    · simp only [decide_eq_true hjk, cond_true, decide_eq_true_iff] at hv
      rw [hv, sub_self] at e
      exact (mul_eq_zero.1 e).resolve_right hT.ne'
    · simp only [decide_eq_false hjk, cond_false, decide_eq_true_iff] at hv
      have : (sepValue c.1 P w.2 j : ℝ) < sepValue c.1 P w.1 j := by exact_mod_cast hv
      by_contra hneg
      nlinarith
  · have hj' := (hL _ (List.getElem_mem hk)).2.1 j hj
    have e := hφ j hj'
    have hT := (total_pos_and_sum_point h hj').1
    rcases h2 j hj with hji | hlt
    · have hv := h1 j hji
      simp only [decide_eq_true hj, cond_true, decide_eq_true_iff] at hv
      rw [hv, sub_self] at e
      exact ((mul_eq_zero.1 e).resolve_right hT.ne').le
    · have : (sepValue c.1 P w.1 j : ℝ) < sepValue c.1 P w.2 j := by exact_mod_cast hlt
      by_contra hneg
      nlinarith

/-- The place of a label of a member. -/
theorem getD_mem_member (hc : IsTetrahedronList c) {m : List ℕ} (hm : m ∈ c.2) (b : Fin 4) :
    m.getD b 0 ∈ m ∧ m.getD b 0 < c.1 + 1 := by
  obtain ⟨h4, -, hle⟩ := hc m hm
  rw [List.getD_eq_getElem _ _ (by rw [h4]; exact b.isLt)]
  exact ⟨List.getElem_mem _, Nat.lt_succ_of_le (hle _ (List.getElem_mem _)).2⟩

/-- The four labels of a member among all labels. -/
def memberPlace (hc : IsTetrahedronList c) (m : {m // m ∈ c.2}) (b : Fin 4) : Fin (c.1 + 1) :=
  ⟨m.1.getD b 0, (getD_mem_member hc m.2 b).2⟩

/-- The places of a member are different. -/
theorem memberPlace_injective (hc : IsTetrahedronList c) (m : {m // m ∈ c.2}) :
    Injective (memberPlace hc m) := fun a b hab => by
  obtain ⟨h4, hnd, -⟩ := hc m.1 m.2
  have := congrArg Fin.val hab
  simp only [memberPlace] at this
  rw [List.getD_eq_getElem _ _ (by rw [h4]; exact a.isLt),
    List.getD_eq_getElem _ _ (by rw [h4]; exact b.isLt)] at this
  exact Fin.ext (hnd.getElem_inj_iff.1 this)

/-- A label of a member has a place. -/
theorem exists_memberPlace (hc : IsTetrahedronList c) (m : {m // m ∈ c.2}) {v : Fin (c.1 + 1)}
    (hv : (v : ℕ) ∈ m.1) : ∃ b, memberPlace hc m b = v := by
  obtain ⟨b, hb, hbv⟩ := List.mem_iff_getElem.1 hv
  refine ⟨⟨b, (hc m.1 m.2).1 ▸ hb⟩, Fin.ext ?_⟩
  show m.1.getD b 0 = v
  rw [List.getD_eq_getElem _ _ hb, hbv]

/-- A simplex in a member, seen among all labels, has the given points as corners. -/
theorem placeMap_chartMap (hc : IsTetrahedronList c) (h : isSubdivisionCert c P L W = true)
    (m : {m // m ∈ c.2}) {l : List ℕ} (hl : l ∈ L) (hlm : liesIn c.1 P m l = true)
    (u : Fin 4 → ℝ) : placeMap (memberPlace hc) m (chartMap P m l u) =
      ∑ a : Fin 4, u a • PLEncoding.point c.1 P (l.getD a 0) := by
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : ∃ b, memberPlace hc m b = v
  · obtain ⟨b, rfl⟩ := hv
    rw [placeMap_apply_label (memberPlace_injective hc), chartMap_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · push Not at hv
    rw [placeMap_apply_of_notMem _ _ hv]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [point_eq_zero_of_liesIn hlm (getD_mem_and_lt h hl a).1 fun hvm => ?_, mul_zero]
    obtain ⟨b, hb⟩ := exists_memberPlace hc m hvm
    exact hv b hb

/-- A sum of corners of a simplex goes to the sum of their points. -/
theorem pointMap_sum_single (n : ℕ) (lab : Fin 4 → Fin (N + 1)) (u : Fin 4 → ℝ) :
    pointMap n P N (∑ a, Pi.single (lab a) (u a)) =
      ∑ a, u a • PLEncoding.point n P (lab a) := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pointMap_apply, Finset.sum_eq_single (lab a)
    (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same]

/-- The points of the space of a list of simplices. -/
theorem mem_tetrahedraSpace_list {x : Fin (N + 1) → ℝ} : x ∈ tetrahedraSpace (N, L) ↔
    x ∈ stdSimplex ℝ (Fin (N + 1)) ∧ ∃ l ∈ L, ∀ j, x j ≠ 0 → (j : ℕ) ∈ l := by
  simp only [tetrahedraSpace, AbstractSimplicialComplex.closedFace, mem_iUnion, exists_prop,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, hx, hz⟩
    exact ⟨hx, l, hl, fun j hj => by_contra fun hn => hj (hz j hn)⟩
  · rintro ⟨hx, l, hl, hz⟩
    exact ⟨l, hl, hx, fun j hj => by_contra fun hn => hj (hz j hn)⟩

/-- The map to the points is injective on the space of the simplices. -/
theorem injOn_pointMap (hc : IsTetrahedronList c) (hN : ∀ l ∈ L, ∀ j ∈ l, j ≤ N)
    (h : isSubdivisionCert c P L W = true) :
    InjOn (pointMap c.1 P N) (tetrahedraSpace (N, L)) := by
  intro x hx y hy hxy
  obtain ⟨⟨hxpos, -⟩, l, hl, hxl⟩ := mem_tetrahedraSpace_list.1 hx
  obtain ⟨⟨hypos, -⟩, k, hk, hyk⟩ := mem_tetrahedraSpace_list.1 hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hk
  have hxk : ∀ j, x j ≠ 0 → (j : ℕ) ∈ L[i'] := by
    rcases eq_or_ne i i' with rfl | hne
    · exact hxl
    obtain ⟨φ, h1, h2, -⟩ := exists_separating h hi hi' hne
    have hterm : ∀ j, 0 ≤ x j * φ (PLEncoding.point c.1 P j) := fun j => by
      rcases eq_or_ne (x j) 0 with h0 | h0
      · simp [h0]
      · refine mul_nonneg (hxpos j) ?_
        by_cases hjk : (j : ℕ) ∈ L[i']
        · exact ((h1 j (hxl j h0)).1 hjk).ge
        · exact ((h1 j (hxl j h0)).2 hjk).le
    have hle : ∑ j : Fin (N + 1), x j * φ (PLEncoding.point c.1 P j) ≤ 0 := by
      have e : ∑ j : Fin (N + 1), x j * φ (PLEncoding.point c.1 P j) =
          ∑ j : Fin (N + 1), y j * φ (PLEncoding.point c.1 P j) := by
        have := congrArg φ hxy
        simpa [pointMap_apply, map_sum, map_smul] using this
      rw [e]
      refine Finset.sum_nonpos fun j _ => ?_
      rcases eq_or_ne (y j) 0 with h0 | h0
      · simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (hypos j) (h2 j (hyk j h0))
    intro j hj
    by_contra hjk
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1
      (le_antisymm hle (Finset.sum_nonneg fun j _ => hterm j)) j (Finset.mem_univ j)
    exact (mul_pos (lt_of_le_of_ne (hxpos j) (Ne.symm hj)) ((h1 j (hxl j hj)).2 hjk)).ne' this
  obtain ⟨-, -, m, hm, hlm, hpos⟩ := (of_isSubdivisionCert h).2.1 _ hk
  set lab : Fin 4 → Fin (N + 1) := fun a =>
    ⟨L[i'].getD a 0, Nat.lt_succ_of_le (hN _ hk _ (getD_mem_and_lt h hk a).1)⟩
  have hdet : LinearMap.det (chartMap P m L[i']) ≠ 0 := fun h0 => by
    have e := abs_det_chartMap (P := P) m L[i']
    rw [h0, abs_zero] at e
    exact (div_pos (Nat.cast_pos.2 hpos) (Nat.cast_pos.2 (totalProd_pos h hk))).ne' e.symm
  have hlab : Injective lab := fun a b hab => by
    by_contra hne
    have e := congrArg Fin.val hab
    simp only [lab] at e
    refine hdet ?_
    rw [chartMap, LinearMap.det_toLin']
    exact Matrix.det_zero_of_column_eq hne fun r => by simp only [Matrix.of_apply, e]
  have hdecomp : ∀ z : Fin (N + 1) → ℝ, (∀ j, z j ≠ 0 → (j : ℕ) ∈ L[i']) →
      z = ∑ a, Pi.single (lab a) (z (lab a)) := by
    intro z hz
    funext v
    rw [Finset.sum_apply]
    by_cases hv : ∃ a, lab a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [Finset.sum_eq_single a (fun a' _ ha' => Pi.single_eq_of_ne (hlab.ne ha'.symm) _)
        (by simp), Pi.single_eq_same]
    · push Not at hv
      rw [Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne (hv a).symm _]
      by_contra hne
      obtain ⟨a, ha, hav⟩ := List.mem_iff_getElem.1 (hz v hne)
      refine hv ⟨a, ((of_isSubdivisionCert h).2.1 _ hk).1 ▸ ha⟩ (Fin.ext ?_)
      show L[i'].getD a 0 = v
      rw [List.getD_eq_getElem _ _ ha, hav]
  rw [hdecomp x hxk, hdecomp y hyk] at hxy ⊢
  rw [pointMap_sum_single, pointMap_sum_single] at hxy
  simp only [lab] at hxy
  rw [← placeMap_chartMap hc h ⟨m, hm⟩ hk hlm (fun a => x (lab a)),
    ← placeMap_chartMap hc h ⟨m, hm⟩ hk hlm (fun a => y (lab a))] at hxy
  have hu := placeMap_injective (memberPlace_injective hc) _ hxy
  simp only [chartMap, LinearMap.det_toLin', Matrix.toLin'_apply] at hdet hu
  have := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet)) hu
  exact Finset.sum_congr rfl fun a _ => by rw [congrFun this a]

/-- The map to the points keeps the space of the simplices inside that of the list. -/
theorem mapsTo_pointMap (h : isSubdivisionCert c P L W = true) :
    MapsTo (pointMap c.1 P N) (tetrahedraSpace (N, L)) (tetrahedraSpace c) := by
  intro x hx
  obtain ⟨⟨hxpos, hxsum⟩, l, hl, hxl⟩ := mem_tetrahedraSpace_list.1 hx
  obtain ⟨-, hlt, m, hm, hlm, -⟩ := (of_isSubdivisionCert h).2.1 l hl
  refine mem_iUnion₂.2 ⟨m, hm, ⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · rw [pointMap_apply, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hxpos j) (by
      show 0 ≤ (entryNat P j v : ℝ) / totalNat P j
      positivity)
  · simp only [pointMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hxsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne (x j) 0 with h0 | h0
    · simp [h0]
    · rw [← Finset.mul_sum, (total_pos_and_sum_point h (hlt j (hxl j h0))).2, mul_one]
  · rw [pointMap_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne (x j) 0 with h0 | h0
    · simp [h0]
    · rw [Pi.smul_apply, point_eq_zero_of_liesIn hlm (hxl j h0) fun hvm => hv ?_, smul_zero]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hvm⟩

/-- In a member the simplices inside cover the member, as their determinants add up to one. -/
theorem exists_chartMap_eq (hc : IsTetrahedronList c) (h : isSubdivisionCert c P L W = true)
    (m : {m // m ∈ c.2}) {u₀ : Fin 4 → ℝ} (hu₀ : u₀ ∈ stdSimplex ℝ (Fin 4)) :
    ∃ l ∈ L, liesIn c.1 P m l = true ∧ ∃ u ∈ stdSimplex ℝ (Fin 4), chartMap P m l u = u₀ := by
  classical
  let ι := {i : Fin L.length // liesIn c.1 P m L[i] = true}
  let f : ι → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := fun i => chartMap P m L[i.1]
  have hpl := memberPlace_injective hc
  have hcorner : ∀ (i : ι) (b : Fin 4), placeMap (memberPlace hc) m (f i (Pi.single b 1)) =
      PLEncoding.point c.1 P (L[i.1].getD b 0) := fun i b => by
    have e := placeMap_chartMap hc h m (List.getElem_mem i.1.isLt) i.2 (Pi.single b 1)
    simp [Pi.single_apply, ite_smul] at e
    exact e
  have hmap : ∀ i, MapsTo (f i) (stdSimplex ℝ (Fin 4)) (stdSimplex ℝ (Fin 4)) := by
    intro i u hu
    refine ⟨fun b => ?_, ?_⟩
    · rw [chartMap_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hu.1 a)
    show ∑ b : Fin 4, ∑ a : Fin 4,
      PLEncoding.point c.1 P (L[i.1].getD a 0) (memberPlace hc m b) * u a = 1
    rw [Finset.sum_comm, ← hu.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨hmem, hlt⟩ := getD_mem_and_lt h (List.getElem_mem i.1.isLt) a
    rw [← Finset.sum_mul, ← Finset.sum_image
      (f := fun v => PLEncoding.point c.1 P (L[i.1].getD a 0) v) fun b _ b' _ e => hpl m e,
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_]
    · exact (congrArg (· * u a) (total_pos_and_sum_point h hlt).2).trans (one_mul _)
    · refine point_eq_zero_of_liesIn i.2 hmem fun hvm => hv ?_
      obtain ⟨b, hb⟩ := exists_memberPlace hc m hvm
      exact Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩
  have hdet : ∑ i, |LinearMap.det (f i)| = 1 := by
    have hfill := (of_isSubdivisionCert h).2.2.2 m m.2
    simp only [fillsMember, decide_eq_true_iff] at hfill
    obtain ⟨hqpos, hq⟩ := foldr_fraction_eq (chartDet P m) (totalProd P)
      (L.filter (liesIn c.1 P m)) fun l hl => totalProd_pos h (List.mem_filter.1 hl).1
    simp only [f, abs_det_chartMap]
    refine (sum_subtype_eq_sum_filter (fun l => (chartDet P m l : ℝ) / totalProd P l) _ L).trans ?_
    rw [← hq, hfill, div_self (Nat.cast_pos.2 hqpos).ne']
  have hover : ∀ i k : ι, i ≠ k → ∃ s : Submodule ℝ (Fin 4 → ℝ), s ≠ ⊤ ∧
      f i '' solidSimplex (Fin 4) ∩ f k '' solidSimplex (Fin 4) ⊆ s := by
    intro i k hik
    obtain ⟨φ, h1, h2, j₀, hj₀, hj₀k⟩ := exists_separating h i.1.isLt k.1.isLt
      fun e => hik (Subtype.ext (Fin.ext e))
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_iff_getElem.1 hj₀
    refine exists_submodule_of_separated (f i) (f k) (φ.comp (placeMap (memberPlace hc) m))
      (a := ⟨a₀, ((of_isSubdivisionCert h).2.1 _ (List.getElem_mem i.1.isLt)).1 ▸ ha₀⟩)
      (fun b => ?_) ?_ fun b => ?_
    · rw [LinearMap.comp_apply, hcorner]
      have hb := h1 _ (getD_mem_and_lt h (List.getElem_mem i.1.isLt) b).1
      exact (em _).elim (fun hbk => (hb.1 hbk).ge) fun hbk => (hb.2 hbk).le
    · rw [LinearMap.comp_apply, hcorner]
      have e : L[i.1].getD a₀ 0 = L[i.1][a₀] := List.getD_eq_getElem _ _ ha₀
      rw [e]
      exact (h1 _ hj₀).2 hj₀k
    · rw [LinearMap.comp_apply, hcorner]
      exact h2 _ (getD_mem_and_lt h (List.getElem_mem k.1.isLt) b).1
  obtain ⟨i, u, hu, hi⟩ := exists_preimage_of_sum_abs_det_eq_one f hmap hdet hover hu₀
  exact ⟨_, List.getElem_mem i.1.isLt, i.2, u, hu, hi⟩

/-- The map to the points reaches the whole space. -/
theorem surjOn_pointMap (hc : IsTetrahedronList c) (hN : ∀ l ∈ L, ∀ j ∈ l, j ≤ N)
    (h : isSubdivisionCert c P L W = true) :
    SurjOn (pointMap c.1 P N) (tetrahedraSpace (N, L)) (tetrahedraSpace c) := by
  intro z hz
  simp only [tetrahedraSpace, mem_iUnion, exists_prop] at hz
  obtain ⟨m, hm, hz, hzout⟩ := hz
  have hpl := memberPlace_injective hc
  let u₀ : Fin 4 → ℝ := fun b => z (memberPlace hc ⟨m, hm⟩ b)
  have hout : ∀ v, (∀ b, memberPlace hc ⟨m, hm⟩ b ≠ v) → z v = 0 := fun v hv =>
    hzout v fun hmem => by
      obtain ⟨b, hb⟩ := exists_memberPlace hc ⟨m, hm⟩ (Finset.mem_filter.1 hmem).2
      exact hv b hb
  have hu₀ : u₀ ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun b => hz.1 _, ?_⟩
    rw [← Finset.sum_image (f := z) fun b _ b' _ e => hpl _ e,
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hout v fun b hb =>
        hv (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩)]
    exact hz.2
  obtain ⟨l, hl, hlm, u, hu, hi⟩ := exists_chartMap_eq hc h ⟨m, hm⟩ hu₀
  let lab : Fin 4 → Fin (N + 1) := fun a =>
    ⟨l.getD a 0, Nat.lt_succ_of_le (hN l hl _ (getD_mem_and_lt h hl a).1)⟩
  refine ⟨∑ a, Pi.single (lab a) (u a),
    mem_tetrahedraSpace_list.2 ⟨⟨fun v => ?_, ?_⟩, l, hl, fun v hv => ?_⟩, ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun a _ => by
      simp only [Pi.single_apply]
      split_ifs
      exacts [hu.1 a, le_rfl]
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm, ← hu.2]
    simp
  · rw [Finset.sum_apply] at hv
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain rfl : v = lab a := by_contra fun hne => ha (Pi.single_eq_of_ne hne _)
    exact (getD_mem_and_lt h hl a).1
  · rw [pointMap_sum_single]
    simp only [lab]
    rw [← placeMap_chartMap hc h ⟨m, hm⟩ hl hlm, hi]
    funext v
    by_cases hv : ∃ b, memberPlace hc ⟨m, hm⟩ b = v
    · obtain ⟨b, rfl⟩ := hv
      exact placeMap_apply_label hpl _ _ b
    · push Not at hv
      rw [placeMap_apply_of_notMem _ _ hv, hout v hv]

/-- **A subdivided space is that of the list of simplices**, by the map to the points. -/
theorem exists_homeomorph_pointMap (hc : IsTetrahedronList c)
    (hN : ∀ l ∈ L, ∀ j ∈ l, j ≤ N) (h : isSubdivisionCert c P L W = true) :
    ∃ f : tetrahedraSpace (N, L) ≃ₜ tetrahedraSpace c,
      ∀ x, (f x : Fin (c.1 + 1) → ℝ) = pointMap c.1 P N x := by
  have : CompactSpace (tetrahedraSpace (N, L)) := by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ _).of_isClosed_subset ?_
      fun x hx => (mem_tetrahedraSpace_list.1 hx).1)
    refine (Set.Finite.isClosed_biUnion (s := {l | l ∈ L}) L.finite_toSet fun l _ => ?_)
    simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
    exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const)
  let F := BijOn.equiv _ (BijOn.mk (mapsTo_pointMap h) (injOn_pointMap hc hN h)
    (surjOn_pointMap hc hN h))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := F)
    (((pointMap c.1 P N).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _),
    fun _ => rfl⟩

/-- **A passing certificate shows homeomorphic spaces.** -/
theorem nonempty_homeomorph_of_homeoTest {c d : ℕ × List (List ℕ)}
    (hc : IsTetrahedronList c) (hd : IsTetrahedronList d)
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List (List ℕ × List ℕ) × List (List ℕ × List ℕ)} (h : homeoTest c d e = true) :
    Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
  have hN : ∀ l ∈ e.2.2.1, ∀ j ∈ l, j ≤ e.1.length := fun l hl j hj =>
    (((of_isSubdivisionCert h1).2.1 l hl).2.1 j hj).le
  obtain ⟨f, -⟩ := exists_homeomorph_pointMap hc hN h1
  obtain ⟨f', -⟩ := exists_homeomorph_pointMap hd hN h2
  exact ⟨f.symm.trans f'⟩

end Soundness

end NormalSurfaces.Haken
