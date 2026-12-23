/-
Signs on the tetrahedra of a listed orientable manifold.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.SignSearch
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Sides
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Signs of a listed orientable manifold

The tetrahedra of a listed orientable manifold have signs that cancel off the sides and give each
side a unit, so the boundary chain of the pairing is a fundamental class of the boundary.

## Main results

* `LowDimensionalTopology.ListedGroup.exists_signs`.
-/

open Canon Canon.TetraComplex
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_tetraList mem_sortLabels)
open NormalSurfaces.Haken (usedLabels labelAt memberNumbers listTriangulation strictMono_labelAt
  mem_tets_listTriangulation exists_labelAt_eq)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)}

/-- The sorted members increase. -/
theorem pairwise_sortLabels (n : ℕ) (l : List ℕ) : (sortLabels n l).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- A tetrahedron of the list is a member sorted. -/
theorem exists_member_of_mem_tetraList (hd : IsTetrahedronList c) {l : List ℕ}
    (hl : l ∈ tetraList c) :
    ∃ k ∈ c.2, (∀ v, v ∈ l ↔ v ∈ k) ∧ l.Pairwise (· < ·) ∧ l.length = 4 := by
  obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hl
  obtain ⟨h4, hnd, hle⟩ := hd k hk
  have hmem : ∀ v, v ∈ sortLabels c.1 k ↔ v ∈ k := fun v => by
    rw [mem_sortLabels]
    exact and_iff_right_of_imp fun hv => (hle v hv).2
  exact ⟨k, hk, hmem, pairwise_sortLabels _ _,
    ((List.perm_ext_iff_of_nodup (NormalSurfaces.nodup_sortLabels _ _) hnd).2 hmem).length_eq.trans
      h4⟩

/-- The numbers of the labels in a list of used labels are as many. -/
theorem image_memberNumbers {m : List ℕ} (hm : ∀ v ∈ m, ∃ i : Fin (usedLabels c).length,
    (labelAt i : ℕ) = v) :
    (memberNumbers (d := c) m).image (fun i => (labelAt i : ℕ)) = m.toFinset := by
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, memberNumbers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hv => (hm v hv).elim fun i e => ⟨i, by rw [e]; exact hv, e⟩⟩

/-- The parity of the face opposite to a place is the place. -/
theorem faceSign_faceWithout {l : List ℕ} (hinc : l.Pairwise (· < ·)) (h4 : l.length = 4)
    (hus : ∀ v ∈ l, ∃ i : Fin (usedLabels c).length, (labelAt i : ℕ) = v) (j : Fin 4) :
    TetraComplex.faceSign (memberNumbers (d := c) l) (memberNumbers (faceWithout l j)) =
      ((j : ℕ) : ZMod 2) := by
  classical
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, l = [x, y, z, w] := by
    match l, h4 with
    | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hinc
  obtain ⟨⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw, -⟩ := hinc
  obtain ⟨a, rfl⟩ := hus x (by simp)
  obtain ⟨b, rfl⟩ := hus y (by simp)
  obtain ⟨d, rfl⟩ := hus z (by simp)
  obtain ⟨e, rfl⟩ := hus w (by simp)
  have hlt : ∀ {p q : Fin (usedLabels c).length}, (labelAt p : ℕ) < labelAt q → p < q :=
    fun h => strictMono_labelAt.lt_iff_lt.1 h
  have hab := hlt hxy
  have hbd := hlt hyz
  have hde := hlt hzw
  have hiff : ∀ p q : Fin (usedLabels c).length, (labelAt p : ℕ) = labelAt q ↔ p = q :=
    fun p q => Fin.val_inj.trans strictMono_labelAt.injective.eq_iff
  have hnum : ∀ p q r : Fin (usedLabels c).length,
      memberNumbers (d := c) [(labelAt p : ℕ), labelAt q, labelAt r] = {p, q, r} := fun p q r => by
    ext k
    simp [memberNumbers, hiff]
  have key : ∀ r p q t : Fin (usedLabels c).length, p ≠ q → p ≠ t → q ≠ t → r ≠ p → r ≠ q →
      r ≠ t → TetraComplex.faceSign (insert r {p, q, t}) {p, q, t} =
        (if p < r then 1 else 0) + ((if q < r then 1 else 0) + if t < r then 1 else 0) := by
    intro r p q t hpq hpt hqt hrp hrq hrt
    rw [TetraComplex.faceSign, Finset.insert_sdiff_of_notMem _ (by simp [hrp, hrq, hrt]),
      Finset.sdiff_self, insert_empty_eq, Finset.sum_singleton,
      Finset.sum_insert (by simp [hpq, hpt]), Finset.sum_pair hqt]
  have hsort : ∀ r p q t : Fin (usedLabels c).length,
      ({a, b, d, e} : Finset _) = insert r {p, q, t} →
      memberNumbers (d := c) [(labelAt a : ℕ), labelAt b, labelAt d, labelAt e] =
        insert r {p, q, t} := fun r p q t h => h ▸ by ext k; simp [memberNumbers, hiff]
  have hne := fun p q (h : p < q) => (⟨h.ne, h.ne', not_lt.2 h.le⟩ :
    p ≠ q ∧ q ≠ p ∧ ¬ (q : Fin (usedLabels c).length) < p)
  obtain ⟨hab1, hab2, hab3⟩ := hne a b hab
  obtain ⟨had1, had2, had3⟩ := hne a d (hab.trans hbd)
  obtain ⟨hae1, hae2, hae3⟩ := hne a e (hab.trans (hbd.trans hde))
  obtain ⟨hbd1, hbd2, hbd3⟩ := hne b d hbd
  obtain ⟨hbe1, hbe2, hbe3⟩ := hne b e (hbd.trans hde)
  obtain ⟨hde1, hde2, hde3⟩ := hne d e hde
  fin_cases j <;> simp only [faceWithout, List.getD_cons_zero, List.getD_cons_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.zero_eta,
    Fin.reduceFinMk, hnum]
  · rw [hsort a b d e rfl, key a b d e hbd1 hbe1 hde1 hab1 had1 hae1]
    simp [hab3, had3, hae3]
  · rw [hsort b a d e (Finset.insert_comm _ _ _), key b a d e had1 hae1 hde1 hab2 hbd1 hbe1]
    simp [hab, hbd3, hbe3]
  · rw [hsort d a b e (by rw [Finset.insert_comm b d, Finset.insert_comm a d]),
      key d a b e hab1 hae1 hbe1 had2 hbd2 hde1]
    simp [hab.trans hbd, hbd, hde3]
    decide
  · rw [hsort e a b d (by rw [Finset.pair_comm d e, Finset.insert_comm b e,
        Finset.insert_comm a e]), key e a b d hab1 had1 hbd1 hae2 hbe2 hde2]
    simp [hab.trans (hbd.trans hde), hbd.trans hde, hde]
    decide

/-- **A listed orientable manifold has signs that cancel off its sides.** -/
theorem exists_signs (hd : IsTetrahedronList c)
    (hX : IsOrientableManifold 3 (tetrahedraSpace c)) :
    ∃ s : List Bool, boundsTest (tetraList c) s (sideList c) = true ∧
      ∀ u ∈ sideList c, faceCoeff (signedFaces (tetraList c) s) u = 1 ∨
        faceCoeff (signedFaces (tetraList c) s) u = -1 := by
  classical
  obtain ⟨ε, hε⟩ := (listTriangulation c).exists_isOrientation_of_injective hX continuous_id
    Function.injective_id
  have hK := (listTriangulation c).isPseudoManifold_tetraComplex hX.1
  set T := tetraList c with hTdef
  set K := (listTriangulation c).tetraComplex
  let num : List ℕ → Finset (Fin (usedLabels c).length) := fun m => memberNumbers m
  have hget : ∀ i < T.length, T.getD i [] ∈ T := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hused : ∀ l ∈ T, ∀ v ∈ l, ∃ i : Fin (usedLabels c).length, (labelAt i : ℕ) = v := by
    intro l hl v hv
    obtain ⟨k, hk, hmem, -, -⟩ := exists_member_of_mem_tetraList hd hl
    obtain ⟨i, hi⟩ := exists_labelAt_eq (d := c)
      (v := ⟨v, Nat.lt_succ_of_le ((hd k hk).2.2 v ((hmem v).1 hv)).2⟩) hk ((hmem v).1 hv)
    exact ⟨i, congrArg Fin.val hi⟩
  have htet : ∀ l ∈ T, num l ∈ K.tets := by
    intro l hl
    obtain ⟨k, hk, hmem, -, -⟩ := exists_member_of_mem_tetraList hd hl
    refine (mem_tets_listTriangulation hd).2 ⟨k, hk, ?_⟩
    exact Finset.filter_congr fun i _ => (hmem _).symm
  have hinj : ∀ l ∈ T, ∀ l' ∈ T, num l = num l' → l = l' := by
    intro l hl l' hl' e
    obtain ⟨-, -, -, hinc, -⟩ := exists_member_of_mem_tetraList hd hl
    obtain ⟨-, -, -, hinc', -⟩ := exists_member_of_mem_tetraList hd hl'
    have h := congrArg (Finset.image fun i => (labelAt i : ℕ)) e
    simp only [num, image_memberNumbers (hused l hl), image_memberNumbers (hused l' hl')] at h
    exact ((List.perm_ext_iff_of_nodup hinc.nodup hinc'.nodup).2 fun v => by
      simpa using Finset.ext_iff.1 h v).eq_of_pairwise'
      (hinc.imp le_of_lt) (hinc'.imp le_of_lt)
  have hface : ∀ i < T.length, ∀ j, TetraComplex.faceSign (num (T.getD i []))
      (num (faceWithout (T.getD i []) j)) = ((j : ℕ) : ZMod 2) := fun i hi j => by
    obtain ⟨-, -, -, hinc, h4⟩ := exists_member_of_mem_tetraList hd (hget i hi)
    exact faceSign_faceWithout hinc h4 (hused _ (hget i hi)) j
  have hsub : ∀ l ∈ T, ∀ u : List ℕ, u ⊆ l → num u ⊆ num l := fun l _ u hul i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hul (Finset.mem_filter.1 hi).2⟩
  have htri : ∀ l ∈ T, ∀ u : List ℕ, u ⊆ l → u.Pairwise (· < ·) → u.length = 3 →
      num u ∈ K.triangles := by
    intro l hl u hul hu h3
    refine (TetraComplex.mem_triangles _).2 ⟨num l, htet l hl, hsub l hl u hul, ?_⟩
    have h := congrArg Finset.card
      (image_memberNumbers (c := c) (m := u) fun v hv => hused l hl v (hul hv))
    rwa [Finset.card_image_of_injective _ fun p q e =>
      strictMono_labelAt.injective (Fin.ext e), List.toFinset_card_of_nodup hu.nodup, h3] at h
  have hinjOn : ∀ u : List ℕ, Set.InjOn (fun i => num (T.getD i [])) (facePlaces T u) := by
    intro u i hi k hk e
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hk' := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have := hinj _ (hget i hi') _ (hget k hk') e
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hk'] at this
    exact (NormalSurfaces.nodup_tetraList c).getElem_inj_iff.1 this
  obtain ⟨s, hs⟩ := exists_signs_of_parity (T := T)
    (fun l hl => by
      obtain ⟨-, -, -, hinc, h4⟩ := exists_member_of_mem_tetraList hd hl
      exact ⟨hinc, h4⟩)
    (fun i => ε (num (T.getD i [])))
    (fun i u => TetraComplex.faceSign (num (T.getD i [])) (num u)) hface fun u hu h3 => by
      have hat : ∀ i ∈ facePlaces T u, num (T.getD i []) ∈ K.tetsAt (num u) := fun i hi => by
        obtain ⟨hi', hul⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨htet _ (hget i (Finset.mem_range.1 hi')),
          hsub _ (hget i (Finset.mem_range.1 hi')) u hul⟩
      have hF : ∀ i ∈ facePlaces T u, num u ∈ K.triangles := fun i hi =>
        htri _ (hget i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) u
          (Finset.mem_filter.1 hi).2 hu h3
      refine ⟨?_, fun i hi k hk hik => hε _ (hF i hi) _ (hat i hi) _ (hat k hk)
        fun e => hik (hinjOn u hi hk e)⟩
      rcases (facePlaces T u).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
      · simp [h0]
      · exact (Finset.card_le_card_of_injOn (fun i => num (T.getD i [])) hat (hinjOn u)).trans
          (hK.card_tetsAt_le _ (hF i hi))
  have hcount : ∀ a b e : ℕ, a < b → b < e →
      (NormalSurfaces.Haken.isSide c a b e = true ↔ (facePlaces T [a, b, e]).card = 1) := by
    intro a b e hab hbe
    have hq : ∀ i < T.length, (NormalSurfaces.Haken.isQuadOver T i a b e = true ↔
        [a, b, e] ⊆ T.getD i []) := fun i hi => by
      obtain ⟨-, -, -, -, h4⟩ := exists_member_of_mem_tetraList hd (hget i hi)
      have hidx : ∀ v : ℕ, (T.getD i []).idxOf v < 4 ↔ v ∈ T.getD i [] := fun v => by
        rw [← h4, List.idxOf_lt_length_iff]
      simp [NormalSurfaces.Haken.isQuadOver, h4, hidx, List.subset_def,
        -List.getD_eq_getElem?_getD]
    simp only [NormalSurfaces.Haken.isSide, hab, hbe, decide_true, Bool.true_and, beq_iff_eq,
      ← hTdef, NormalSurface.sumBelow_eq]
    rw [facePlaces, Finset.card_filter]
    refine Eq.congr (Finset.sum_congr rfl fun i hi => ?_) rfl
    by_cases h : [a, b, e] ⊆ T.getD i []
    · rw [if_pos h, (hq i (Finset.mem_range.1 hi)).2 h, cond_true]
    · rw [if_neg h, Bool.eq_false_iff.2 fun e' => h ((hq i (Finset.mem_range.1 hi)).1 e'),
        cond_false]
  refine ⟨s, List.all_eq_true.2 fun q hq => ?_, fun u hu => ?_⟩
  · obtain ⟨i, hi, j, hj⟩ := mem_signedFaces hq
    obtain ⟨k, hk, hmem, hinc, h4⟩ := exists_member_of_mem_tetraList hd (hget i hi)
    have hle : ∀ v ∈ T.getD i [], v ≤ c.1 := fun v hv => ((hd k hk).2.2 v ((hmem v).1 hv)).2
    obtain ⟨x, y, z, hxyz, hxy, hyz⟩ : ∃ x y z, q.1 = [x, y, z] ∧ x < y ∧ y < z := by
      rw [hj]
      generalize T.getD i [] = l at hinc h4
      match l, h4 with
      | [p, p', p'', p'''], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hinc
        fin_cases j <;> simp [faceWithout] <;> omega
    have hsub3 : [x, y, z] ⊆ T.getD i [] := hxyz ▸ hj ▸
      (exists_faceWithout_iff hinc h4 (by rw [← hj, hxyz]; simp; omega)
        (by rw [← hj, hxyz]; rfl)).1 ⟨j, rfl⟩
    rw [Bool.or_eq_true]
    cases hside : NormalSurfaces.Haken.isSide c x y z
    · refine Or.inr (decide_eq_true ?_)
      rw [hxyz]
      exact (hs _ (by simp; omega) rfl).1 fun h => by
        rw [(hcount x y z hxy hyz).2 h] at hside
        exact Bool.noConfusion hside
    · refine Or.inl (List.any_eq_true.2 ⟨q.1, ?_, decide_eq_true rfl⟩)
      rw [hxyz]
      exact mem_sideList.2 ⟨x, y, z, ⟨hle x (hsub3 (by simp)), hle y (hsub3 (by simp)),
        hle z (hsub3 (by simp))⟩, hside, rfl⟩
  · obtain ⟨x, y, z, -, hside, rfl⟩ := mem_sideList.1 hu
    obtain ⟨hxy, hyz⟩ : x < y ∧ y < z := by
      simp only [NormalSurfaces.Haken.isSide, Bool.and_eq_true, decide_eq_true_eq] at hside
      exact ⟨hside.1, hside.2.1⟩
    exact (hs _ (by simp; omega) rfl).2 ((hcount x y z hxy hyz).1 hside)

end LowDimensionalTopology.ListedGroup
