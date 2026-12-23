/-
Every rational subdivision of a list of tetrahedra into tetrahedra has a certificate.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSeparation

/-!
# Certificates of rational subdivisions

The simplices of a subdivision in a tetrahedron of the list fill it, so their determinants add up
to one, and any two are separated by integer functions.  Hence a rational subdivision into
tetrahedra passes the test.

## Main results

* `NormalSurfaces.Haken.exists_isSubdivisionCert`
-/

open Set Function MeasureTheory NormalSurface Manifold3

namespace NormalSurfaces.Haken

section Certificate

open Retriangulate

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)}

/-- A sum over all labels of a function that vanishes off a member is one over its places. -/
theorem sum_eq_sum_memberPlace (hc : IsTetrahedronList c) (m : {m // m ∈ c.2})
    (f : Fin (c.1 + 1) → ℝ) (hf : ∀ v : Fin (c.1 + 1), (v : ℕ) ∉ m.1 → f v = 0) :
    ∑ v, f v = ∑ b, f (memberPlace hc m b) := by
  classical
  rw [← Finset.sum_image fun a _ b _ h => memberPlace_injective hc m h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hf v fun hvm => hv ?_).symm
  obtain ⟨b, rfl⟩ := exists_memberPlace hc m hvm
  exact Finset.mem_image_of_mem _ (Finset.mem_univ b)

/-- A coordinate of the image in a member is that of the combination of the points. -/
theorem chartMap_eq_sum_point (hc : IsTetrahedronList c) (m : {m // m ∈ c.2}) (l : List ℕ)
    (u : Fin 4 → ℝ) (b : Fin 4) : chartMap P m l u b =
      (∑ a : Fin 4, u a • PLEncoding.point c.1 P (l.getD a 0)) (memberPlace hc m b) := by
  rw [chartMap_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The corners of a simplex are among its numbers. -/
theorem getD_mem_of_length {l : List ℕ} (h : l.length = 4) (a : Fin 4) : l.getD a 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ (by rw [h]; exact a.isLt)]
  exact List.getElem_mem _

/-- A simplex with its hull in a tetrahedron of the list lies in a member. -/
theorem exists_liesIn (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0) {l : List ℕ}
    (hlt : ∀ j ∈ l, j < P.length)
    (hsub : ∃ m ∈ c.2,
      convexHull ℝ (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set (Fin (c.1 + 1) → ℝ)) ⊆
        AbstractSimplicialComplex.closedFace (memberFace c m)) :
    ∃ m : {m // m ∈ c.2}, liesIn c.1 P m l = true ∧
      ∀ x ∈ convexHull ℝ
        (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set (Fin (c.1 + 1) → ℝ)),
        ∀ v : Fin (c.1 + 1), (v : ℕ) ∉ m.1 → x v = 0 := by
  obtain ⟨m, hm, hsub'⟩ := hsub
  have hzero : ∀ x ∈ convexHull ℝ
      (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set (Fin (c.1 + 1) → ℝ)),
      ∀ v : Fin (c.1 + 1), (v : ℕ) ∉ m → x v = 0 := fun x hx v hv =>
    (hsub' hx).2 v (by simp [memberFace, hv])
  refine ⟨⟨m, hm⟩, ?_, hzero⟩
  simp only [liesIn, List.all_eq_true, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff,
    List.idxOf_lt_length_iff]
  intro j hj v hv
  refine or_iff_not_imp_left.2 fun hvm => ?_
  have h0 := hzero (PLEncoding.point c.1 P j) (subset_convexHull ℝ _
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hj)))) ⟨v, hv⟩ hvm
  have := point_mul_totalNat hP (hlt j hj) ⟨v, hv⟩
  rw [h0, zero_mul, eq_comm, Nat.cast_eq_zero] at this
  exact this

/-- A simplex with independent points has a determinant other than zero in a member it lies in. -/
theorem det_chartMap_ne_zero {K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ)}
    (hc : IsTetrahedronList c) (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0) {l : List ℕ}
    (h4 : l.length = 4 ∧ l.Nodup) (hlt : ∀ j ∈ l, j < P.length)
    (hinj : InjOn (PLEncoding.point c.1 P) ↑l.toFinset)
    (hK : l.toFinset.image (PLEncoding.point c.1 P) ∈ K.faces) (m : {m // m ∈ c.2})
    (hlm : liesIn c.1 P m l = true) : LinearMap.det (chartMap P m l) ≠ 0 := by
  classical
  intro h0
  obtain ⟨u, hu, hne⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  refine hne (funext fun a => ?_)
  let w : ℕ → ℝ := fun j => ∑ a : Fin 4, if l.getD a 0 = j then u a else 0
  have hwa : ∀ a : Fin 4, w (l.getD a 0) = u a := fun a => by
    simp only [w]
    rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun e => hb ?_) (by simp), if_pos rfl]
    rw [List.getD_eq_getElem _ _ (by rw [h4.1]; exact b.isLt),
      List.getD_eq_getElem _ _ (by rw [h4.1]; exact a.isLt)] at e
    exact Fin.ext (h4.2.getElem_inj_iff.1 e)
  rw [← hwa a]
  refine eq_zero_of_sum_smul_point hP (fun j hj => hlt j (List.mem_toFinset.1 hj))
    hinj hK w ?_ _ (List.mem_toFinset.2 (getD_mem_of_length h4.1 a))
  simp only [w, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, List.mem_toFinset,
    getD_mem_of_length h4.1, if_true]
  funext v
  by_cases hv : (v : ℕ) ∈ m.1
  · obtain ⟨b, rfl⟩ := exists_memberPlace hc m hv
    rw [← chartMap_eq_sum_point, LinearMap.mem_ker.1 hu]
    rfl
  · rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun a _ => by
      rw [Pi.smul_apply, point_eq_zero_of_liesIn hlm (getD_mem_of_length h4.1 a) hv, smul_zero]

/-- A simplex in a member is carried into it. -/
theorem mapsTo_chartMap (hc : IsTetrahedronList c) (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0)
    (m : {m // m ∈ c.2}) {l : List ℕ} (h4 : l.length = 4) (hlt : ∀ j ∈ l, j < P.length)
    (hlm : liesIn c.1 P m l = true) :
    MapsTo (chartMap P m l) (stdSimplex ℝ (Fin 4)) (stdSimplex ℝ (Fin 4)) := by
  intro u hu
  refine ⟨fun b => ?_, ?_⟩
  · rw [chartMap_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hu.1 a)
  · simp only [chartMap_eq_sum_point hc m]
    rw [← sum_eq_sum_memberPlace hc m _ fun v hv => by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Pi.smul_apply, point_eq_zero_of_liesIn hlm (getD_mem_of_length h4 a) hv, smul_zero]]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hu.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, (sum_point_eq_one hP (hlt _ (getD_mem_of_length h4 a))).2, mul_one]

/-- Two separated simplices of a member overlap in a proper subspace only. -/
theorem exists_submodule_of_sepValue (hc : IsTetrahedronList c)
    (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0) (m : {m // m ∈ c.2}) {l k : List ℕ}
    (hl4 : l.length = 4) (hk4 : k.length = 4) (hl : ∀ j ∈ l, j < P.length)
    (hk : ∀ j ∈ k, j < P.length) (hlm : liesIn c.1 P m l = true)
    (hkm : liesIn c.1 P m k = true) (ω : List ℕ × List ℕ)
    (h0 : ∀ j ∈ l.toFinset ∩ k.toFinset, sepValue c.1 P ω.1 j = sepValue c.1 P ω.2 j)
    (hp : ∀ j ∈ l.toFinset \ k.toFinset, sepValue c.1 P ω.2 j < sepValue c.1 P ω.1 j)
    (hn : ∀ j ∈ k.toFinset \ l.toFinset, sepValue c.1 P ω.1 j < sepValue c.1 P ω.2 j)
    (hdiff : ∃ j ∈ l, j ∉ k) :
    ∃ s : Submodule ℝ (Fin 4 → ℝ), s ≠ ⊤ ∧
      chartMap P m l '' solidSimplex (Fin 4) ∩ chartMap P m k '' solidSimplex (Fin 4) ⊆ s := by
  obtain ⟨j₀, hj₀, hj₀'⟩ := hdiff
  let ψ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ b : Fin 4,
    (((ω.1.getD (m.1.getD b 0) 0 : ℕ) : ℝ) - (ω.2.getD (m.1.getD b 0) 0 : ℕ)) •
      LinearMap.proj b
  have hψ : ∀ q : List ℕ, q.length = 4 → (∀ j ∈ q, j < P.length) → liesIn c.1 P m q = true →
      ∀ a : Fin 4, 0 < (totalNat P (q.getD a 0) : ℝ) ∧
        ψ (chartMap P m q (Pi.single a 1)) * totalNat P (q.getD a 0) =
          (sepValue c.1 P ω.1 (q.getD a 0) : ℝ) - sepValue c.1 P ω.2 (q.getD a 0) := by
    intro q hq4 hq hqm a
    have hj := hq _ (getD_mem_of_length hq4 a)
    refine ⟨(sum_point_eq_one hP hj).1, ?_⟩
    rw [show (sepValue c.1 P ω.1 (q.getD a 0) : ℝ) -
        sepValue c.1 P ω.2 (q.getD a 0) = ∑ v : Fin (c.1 + 1),
          ((ω.1.getD v 0 : ℕ) - (ω.2.getD v 0 : ℕ) : ℝ) * entryNat P (q.getD a 0) v by
        simp only [sepValue, sumBelow_eq_univ, Nat.cast_sum, Nat.cast_mul,
          ← Finset.sum_sub_distrib, sub_mul],
      sum_eq_sum_memberPlace hc m _ fun v hv => by
        rw [← point_mul_totalNat hP hj v,
          point_eq_zero_of_liesIn hqm (getD_mem_of_length hq4 a) hv, zero_mul, mul_zero]]
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← point_mul_totalNat hP hj (memberPlace hc m b)]
    simp only [chartMap_eq_sum_point hc m, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [mul_assoc]
    rfl
  obtain ⟨a₀, ha₀⟩ : ∃ a : Fin 4, l.getD a 0 = j₀ := by
    obtain ⟨a, ha, e⟩ := List.mem_iff_getElem.1 hj₀
    exact ⟨⟨a, hl4 ▸ ha⟩, (List.getD_eq_getElem _ _ ha).trans e⟩
  refine exists_submodule_of_separated _ _ ψ (a := a₀) (fun a => ?_) ?_ fun a => ?_
  · obtain ⟨hT, e⟩ := hψ l hl4 hl hlm a
    refine nonneg_of_mul_nonneg_left ?_ hT
    rw [e, sub_nonneg, Nat.cast_le]
    have hj := List.mem_toFinset.2 (getD_mem_of_length hl4 a)
    by_cases hjk : l.getD a 0 ∈ k.toFinset
    · exact (h0 _ (Finset.mem_inter.2 ⟨hj, hjk⟩)).ge
    · exact (hp _ (Finset.mem_sdiff.2 ⟨hj, hjk⟩)).le
  · obtain ⟨hT, e⟩ := hψ l hl4 hl hlm a₀
    refine pos_of_mul_pos_left ?_ hT.le
    rw [e, sub_pos, Nat.cast_lt, ha₀]
    exact hp _ (Finset.mem_sdiff.2
      ⟨List.mem_toFinset.2 hj₀, fun e => hj₀' (List.mem_toFinset.1 e)⟩)
  · obtain ⟨hT, e⟩ := hψ k hk4 hk hkm a
    refine nonpos_of_mul_nonpos_left ?_ hT
    rw [e, sub_nonpos, Nat.cast_le]
    have hj := List.mem_toFinset.2 (getD_mem_of_length hk4 a)
    by_cases hjl : k.getD a 0 ∈ l.toFinset
    · exact (h0 _ (Finset.mem_inter.2 ⟨hjl, hj⟩)).le
    · exact (hn _ (Finset.mem_sdiff.2 ⟨hj, hjl⟩)).le

/-- The simplices in a member cover the interior of its solid simplex. -/
theorem exists_mem_image_chartMap {K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ)}
    (hc : IsTetrahedronList c) (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0)
    (h4 : ∀ l ∈ L, l.length = 4 ∧ l.Nodup) (hlt : ∀ l ∈ L, ∀ j ∈ l, j < P.length)
    (hinjL : ∀ l ∈ L, InjOn (PLEncoding.point c.1 P) ↑l.toFinset)
    (hfaces : ∀ s : Finset (Fin (c.1 + 1) → ℝ), s ∈ K.faces ↔ s.Nonempty ∧
      ∃ l ∈ L, (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ PLEncoding.point c.1 P '' {j | j ∈ l})
    (hspace : K.space = tetrahedraSpace c)
    (hsub' : ∀ l ∈ L, ∃ m ∈ c.2,
      convexHull ℝ (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set (Fin (c.1 + 1) → ℝ)) ⊆
        AbstractSimplicialComplex.closedFace (memberFace c m))
    {m : List ℕ} (hm : m ∈ c.2) {y : Fin 4 → ℝ} (hy : y ∈ interior (solidSimplex (Fin 4))) :
    ∃ l ∈ L, liesIn c.1 P m l = true ∧ y ∈ chartMap P m l '' solidSimplex (Fin 4) := by
  classical
  have hyC := interior_subset hy
  have hypos : ∀ b, 0 < y b := fun b => by
    have := interior_mono (t := {y : Fin 4 → ℝ | 0 ≤ y b}) (fun z hz => hz.1 b) hy
    rw [show {y : Fin 4 → ℝ | 0 ≤ y b} = (fun y => y b) ⁻¹' Ici 0 from rfl,
      ← (isOpenMap_eval b).preimage_interior_eq_interior_preimage (continuous_apply b),
      interior_Ici] at this
    exact this
  set r := ∑ b, y b
  have hr : 0 < r := Finset.sum_pos (fun b _ => hypos b) Finset.univ_nonempty
  let x := placeMap (memberPlace hc) ⟨m, hm⟩ (r⁻¹ • y)
  have hxb : ∀ b, x (memberPlace hc ⟨m, hm⟩ b) = r⁻¹ * y b := fun b => by
    simp [x, placeMap_apply_label (memberPlace_injective hc)]
  have hxoff : ∀ v : Fin (c.1 + 1), (v : ℕ) ∉ m → x v = 0 := fun v hv =>
    placeMap_apply_of_notMem _ _ fun b e => hv
      (e ▸ (getD_mem_member hc hm b).1)
  have hxmem : x ∈ tetrahedraSpace c := by
    refine mem_tetrahedraSpace_iff.2 ⟨m, hm, ⟨fun v => ?_, ?_⟩, fun v hv => hxoff v ?_⟩
    · by_cases hv : (v : ℕ) ∈ m
      · obtain ⟨b, rfl⟩ := exists_memberPlace hc ⟨m, hm⟩ hv
        rw [hxb]
        exact mul_nonneg (inv_nonneg.2 hr.le) (hypos b).le
      · exact (hxoff v hv).ge
    · rw [sum_eq_sum_memberPlace hc ⟨m, hm⟩ x hxoff]
      simp only [hxb, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hr.ne'
    · simpa [memberFace] using hv
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 (hspace.symm ▸ hxmem)
  obtain ⟨-, l, hl, hsl⟩ := (hfaces s).1 hs
  have hxl : x ∈ convexHull ℝ (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set _) :=
    convexHull_mono (by simpa using hsl) hxs
  obtain ⟨m', hlm', hzero⟩ := exists_liesIn hP (hlt l hl) (hsub' l hl)
  have hmm : ∀ v ∈ m, v ∈ m'.1 := fun v hv => by
    by_contra hv'
    have hlt' : v < c.1 + 1 := Nat.lt_succ_of_le ((hc m hm).2.2 v hv).2
    obtain ⟨b, hb⟩ := exists_memberPlace hc ⟨m, hm⟩ (v := ⟨v, hlt'⟩) hv
    have := hzero x hxl ⟨v, hlt'⟩ hv'
    rw [← hb, hxb] at this
    exact (mul_pos (inv_pos.2 hr) (hypos b)).ne' this
  have hmm' : ∀ v ∈ m'.1, v ∈ m := fun v hv => by
    have e := Finset.eq_of_subset_of_card_le (s := m.toFinset) (t := m'.1.toFinset)
      (fun v hv => List.mem_toFinset.2 (hmm v (List.mem_toFinset.1 hv))) (by
        rw [List.toFinset_card_of_nodup (hc _ m'.2).2.1, (hc _ m'.2).1,
          List.toFinset_card_of_nodup (hc m hm).2.1, (hc m hm).1])
    exact List.mem_toFinset.1 (e ▸ List.mem_toFinset.2 hv)
  have hlm : liesIn c.1 P m l = true := by
    simp only [liesIn, List.all_eq_true, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff,
      List.idxOf_lt_length_iff] at hlm' ⊢
    exact fun j hj v hv => (hlm' j hj v hv).imp (hmm' v) id
  obtain ⟨t, ht0, ht1, hts⟩ := Finset.mem_convexHull'.1 hxl
  refine ⟨l, hl, hlm,
    fun a => r * t (PLEncoding.point c.1 P (l.getD a 0)), ⟨fun a => ?_, ?_⟩,
    funext fun b => ?_⟩
  · exact mul_nonneg hr.le (ht0 _ (Finset.mem_image_of_mem _
      (List.mem_toFinset.2 (getD_mem_of_length (h4 _ hl).1 a))))
  all_goals
    rw [Finset.sum_image (hinjL _ hl), List.sum_toFinset _ (h4 _ hl).2] at ht1 hts
    have hlist : l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0] := by
      match l, (h4 _ hl).1 with
      | [_, _, _, _], _ => rfl
  · rw [hlist] at ht1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ht1
    rw [← Finset.mul_sum, Fin.sum_univ_four]
    have hyr : r ≤ 1 := hyC.2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl]
    rw [show ∀ a b c d : ℝ, a + b + c + d = a + (b + (c + d)) from fun a b c d => by ring,
      ht1, mul_one]
    exact hyr
  · rw [hlist] at hts
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hts
    simp only [chartMap_eq_sum_point hc ⟨m, hm⟩, Fin.sum_univ_four, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    have := congrFun hts (memberPlace hc ⟨m, hm⟩ b)
    rw [hxb] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination r * this + y b * mul_inv_cancel₀ hr.ne'

/-- Simplices at two places have a point that is not common. -/
theorem exists_mem_notMem_of_pairwise (h4 : ∀ l ∈ L, l.length = 4 ∧ l.Nodup)
    (hL : L.Pairwise fun a b => a.toFinset ≠ b.toFinset) {i k : Fin L.length} (hik : i ≠ k) :
    ∃ j ∈ L[i], j ∉ L[k] := by
  by_contra hno
  push Not at hno
  have hne : L[i].toFinset ≠ L[k].toFinset := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt' | hlt'
    · exact List.pairwise_iff_getElem.1 hL i k i.isLt k.isLt hlt'
    · exact (List.pairwise_iff_getElem.1 hL k i k.isLt i.isLt hlt').symm
  refine hne (Finset.eq_of_subset_of_card_le
    (fun j hj => List.mem_toFinset.2 (hno j (List.mem_toFinset.1 hj))) ?_)
  have hcard : ∀ l ∈ L, l.toFinset.card = 4 := fun l hl =>
    (List.toFinset_card_of_nodup (h4 l hl).2).trans (h4 l hl).1
  exact ((hcard _ (List.getElem_mem k.isLt)).trans (hcard _ (List.getElem_mem i.isLt)).symm).le

/-- Separated simplices in a member that cover it fill it. -/
theorem fillsMember_eq_true (hc : IsTetrahedronList c)
    (hP : ∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0) (h4 : ∀ l ∈ L, l.length = 4 ∧ l.Nodup)
    (hlt : ∀ l ∈ L, ∀ j ∈ l, j < P.length) {m : List ℕ} (hm : m ∈ c.2)
    (hsep : ∀ i k : Fin L.length, i ≠ k → ∃ ω : List ℕ × List ℕ,
      (∀ j ∈ L[i].toFinset ∩ L[k].toFinset, sepValue c.1 P ω.1 j = sepValue c.1 P ω.2 j) ∧
      (∀ j ∈ L[i].toFinset \ L[k].toFinset, sepValue c.1 P ω.2 j < sepValue c.1 P ω.1 j) ∧
      ∀ j ∈ L[k].toFinset \ L[i].toFinset, sepValue c.1 P ω.1 j < sepValue c.1 P ω.2 j)
    (hdistinct : ∀ i k : Fin L.length, i ≠ k → ∃ j ∈ L[i], j ∉ L[k])
    (hcover : ∀ y ∈ interior (solidSimplex (Fin 4)),
      ∃ l ∈ L, liesIn c.1 P m l = true ∧ y ∈ chartMap P m l '' solidSimplex (Fin 4)) :
    fillsMember c.1 P L m = true := by
  classical
  set p : List ℕ → Bool := liesIn c.1 P m
  let f : {i : Fin L.length // p L[i] = true} → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    fun i => chartMap P m L[(i.1 : ℕ)]
  have hmem : ∀ i : {i : Fin L.length // p L[i] = true}, L[(i.1 : ℕ)] ∈ L := fun i =>
    List.getElem_mem _
  have hsum := sum_abs_det_eq_one f
    (fun i => mapsTo_chartMap hc hP ⟨m, hm⟩ (h4 _ (hmem i)).1 (hlt _ (hmem i)) i.2)
    (fun i k hik => by
      have hne : i.1 ≠ k.1 := fun e => hik (Subtype.ext e)
      obtain ⟨ω, h0, hp, hn⟩ := hsep _ _ hne
      exact exists_submodule_of_sepValue hc hP ⟨m, hm⟩ (h4 _ (hmem i)).1 (h4 _ (hmem k)).1
        (hlt _ (hmem i)) (hlt _ (hmem k)) i.2 k.2 ω h0 hp hn (hdistinct _ _ hne))
    (fun y hy => by
      obtain ⟨l, hl, hlm, hyl⟩ := hcover y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      exact mem_iUnion.2 ⟨⟨⟨i, hi⟩, hlm⟩, hyl⟩)
  simp only [f, abs_det_chartMap] at hsum
  replace hsum := (sum_subtype_eq_sum_filter
    (fun l => (chartDet P m l : ℝ) / totalProd P l) p L).symm.trans hsum
  have hpos : ∀ l ∈ L.filter p, 0 < totalProd P l := fun l hl => by
    have hl' := (List.mem_filter.1 hl).1
    have hT : ∀ a : Fin 4, 0 < totalNat P (l.getD a 0) := fun a =>
      Nat.cast_pos.1 (sum_point_eq_one hP (hlt l hl' _ (getD_mem_of_length (h4 l hl').1 a))).1
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hT 0) (hT 1)) (hT 2)) (hT 3)
  obtain ⟨hq, hfrac⟩ :=
    foldr_fraction_eq (chartDet P m) (totalProd P) (L.filter p) hpos
  simp only [fillsMember, decide_eq_true_iff]
  rw [hsum, div_eq_one_iff_eq (by positivity)] at hfrac
  exact_mod_cast hfrac

/-- **A rational subdivision into tetrahedra passes the test.** -/
theorem exists_isSubdivisionCert (hc : IsTetrahedronList c)
    (h : PLEncoding.IsRationalSubdivision c P L) (h4 : ∀ l ∈ L, l.length = 4 ∧ l.Nodup)
    (hL : L.Pairwise fun a b => a.toFinset ≠ b.toFinset) :
    ∃ W, isSubdivisionCert c P L W = true := by
  classical
  obtain ⟨hP, hlt, hinj, K, hfaces, hspace, hsub⟩ := h
  have hinjL : ∀ l ∈ L, InjOn (PLEncoding.point c.1 P) ↑l.toFinset := fun l hl =>
    hinj.mono fun j hj => show ∃ l ∈ L, j ∈ l from ⟨l, hl, List.mem_toFinset.1 hj⟩
  have hface : ∀ l ∈ L, l.toFinset.image (PLEncoding.point c.1 P) ∈ K.faces := fun l hl =>
    (hfaces (l.toFinset.image (PLEncoding.point c.1 P))).2
      ⟨⟨_, Finset.mem_image_of_mem _
        (List.mem_toFinset.2 (getD_mem_of_length (h4 l hl).1 0))⟩, l, hl, by simp⟩
  have hsub' : ∀ l ∈ L, ∃ m ∈ c.2,
      convexHull ℝ (↑(l.toFinset.image (PLEncoding.point c.1 P)) : Set (Fin (c.1 + 1) → ℝ)) ⊆
        AbstractSimplicialComplex.closedFace (memberFace c m) := fun l hl => hsub _ (hface l hl)
  -- the separations
  have hsepPair : ∀ i k : Fin L.length, ∃ w : List ℕ × List ℕ, i ≠ k →
      (∀ j ∈ L[i].toFinset ∩ L[k].toFinset, sepValue c.1 P w.1 j = sepValue c.1 P w.2 j) ∧
      (∀ j ∈ L[i].toFinset \ L[k].toFinset, sepValue c.1 P w.2 j < sepValue c.1 P w.1 j) ∧
      ∀ j ∈ L[k].toFinset \ L[i].toFinset, sepValue c.1 P w.1 j < sepValue c.1 P w.2 j := by
    intro i k
    have hi : L[i] ∈ L := List.getElem_mem i.isLt
    have hk : L[k] ∈ L := List.getElem_mem k.isLt
    obtain ⟨w, hw⟩ := exists_separation hP (I := L[i].toFinset) (J := L[k].toFinset)
      (fun j hj => by
        rcases Finset.mem_union.1 hj with h | h
        exacts [hlt _ hi j (List.mem_toFinset.1 h), hlt _ hk j (List.mem_toFinset.1 h)])
      (hinj.mono fun j hj => by
        rcases Finset.mem_union.1 hj with h | h
        exacts [⟨_, hi, List.mem_toFinset.1 h⟩, ⟨_, hk, List.mem_toFinset.1 h⟩])
      (hface _ hi) (hface _ hk)
    exact ⟨w, fun _ => hw⟩
  choose w hw using hsepPair
  let W : List (List ℕ × List ℕ) := (List.range (L.length * L.length)).map fun t =>
    if ht : t / L.length < L.length ∧ t % L.length < L.length then
      w ⟨_, ht.1⟩ ⟨_, ht.2⟩ else ([], [])
  have hdistinct : ∀ i k : Fin L.length, i ≠ k → ∃ j ∈ L[i], j ∉ L[k] := fun _ _ hik =>
    exists_mem_notMem_of_pairwise h4 hL hik
  refine ⟨W, ?_⟩
  simp only [isSubdivisionCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_iff]
  refine ⟨fun a ha => ⟨(hP a ha).1, Nat.pos_of_ne_zero (hP a ha).2⟩,
    fun l hl => ⟨(h4 l hl).1, hlt l hl, ?_⟩, ?_, ?_⟩
  · obtain ⟨m, hlm, -⟩ := exists_liesIn hP (hlt l hl) (hsub' l hl)
    refine ⟨m, m.2, hlm, Nat.pos_of_ne_zero fun h0 =>
      det_chartMap_ne_zero hc hP (h4 l hl) (hlt l hl) (hinjL l hl) (hface l hl) m hlm ?_⟩
    have := abs_det_chartMap (P := P) m l
    rwa [h0, Nat.cast_zero, zero_div, abs_eq_zero] at this
  · simp only [isSeparated, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff]
    intro i hi k hk
    refine or_iff_not_imp_left.2 fun hik => ?_
    have hne : (⟨i, hi⟩ : Fin L.length) ≠ ⟨k, hk⟩ := fun e => hik (congrArg Fin.val e)
    have hlen : 0 < L.length := (Nat.zero_le i).trans_lt hi
    have hlt2 : i * L.length + k < L.length * L.length := by nlinarith
    have hd : (i * L.length + k) / L.length = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hlen, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hm : (i * L.length + k) % L.length = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hW : W.getD (i * L.length + k) ([], []) = w ⟨i, hi⟩ ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa [W] using hlt2)]
      simp only [W, List.getElem_map, List.getElem_range, hd, hm, dif_pos (And.intro hi hk)]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk, hW]
    obtain ⟨h0, hp, hn⟩ := hw _ _ hne
    obtain ⟨j₀, hj₀, hj₀'⟩ := hdistinct _ _ hne
    simp only [Fin.getElem_fin, Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset] at h0 hp hn
    simp only [separates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff, List.idxOf_lt_length_iff]
    refine ⟨fun j hj => ?_, fun j hj => ?_, j₀, hj₀, hj₀'⟩
    · by_cases hjk : j ∈ L[k]
      · simp [decide_eq_true hjk, h0 j ⟨hj, hjk⟩]
      · simp [decide_eq_false hjk, hp j ⟨hj, hjk⟩]
    · exact or_iff_not_imp_left.2 fun hji => hn j ⟨hj, hji⟩
  · exact fun m hm => fillsMember_eq_true hc hP h4 hlt hm (fun i k hik => ⟨_, hw i k hik⟩)
      hdistinct fun y hy => exists_mem_image_chartMap hc hP h4 hlt hinjL hfaces hspace hsub' hm hy

end Certificate

end NormalSurfaces.Haken
