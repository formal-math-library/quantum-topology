import Canon.Other.Proofs.Lemmas.LinearAlgebra.ExtremeRay
import Canon.Other.Proofs.Manifold.NormalSurface
import Mathlib.Data.Nat.Size

/-!
# The size of minimal vertex solutions

Lemma 6.1 (1) of Hass, Lagarias and Pippenger: in a triangulation with `t` tetrahedra the
coordinates of a minimal vertex solution are at most `2 ^ (7 t - 1)`.
-/

open Finset

namespace Canon.Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- A tetrahedron carries seven disc types, so there are at most `7 t` of them in all. -/
theorem card_normalDiscType_le : Fintype.card T.NormalDiscType ≤ 7 * T.numTetrahedra := by
  classical
  have h7 : ∀ s ∈ T.simplicesOfDim 3,
    ({d | d.tetrahedron = s} : Finset T.NormalDiscType).card ≤ 7 := by
    intro s hs
    have h4 : s.card = 4 := by simpa using ((mem_filter.1 hs).2).2
    obtain ⟨m, hm, hmin⟩ := exists_min_image s id (card_pos.1 (by omega))
    refine le_trans (card_le_card_of_injOn NormalDiscType.part (t := s.powersetCard 1 ∪
      (s.erase m).image fun b ↦ ({m, b} : Finset _)) ?_ ?_) ?_
    · intro d hd
      obtain rfl : d.tetrahedron = s := by simpa using hd
      obtain ⟨hA, h1 | ⟨h2, a, ha, hab⟩⟩ :
          d.part ⊆ d.tetrahedron ∧ (d.part.card = 1 ∨
            (d.part.card = 2 ∧ ∃ a ∈ d.part, ∀ b ∈ d.tetrahedron, a ≤ b)) := d.2.2
      · exact mem_union_left _ (mem_powersetCard.2 ⟨hA, h1⟩)
      · obtain rfl : a = m := le_antisymm (hab m hm) (hmin a (hA ha))
        obtain ⟨b, hb⟩ := card_eq_one.1
          (show (d.part.erase a).card = 1 by rw [card_erase_of_mem ha, h2])
        have hb' := mem_erase.1 (hb ▸ mem_singleton_self b)
        refine mem_union_right _ (mem_image.2 ⟨b, mem_erase.2 ⟨hb'.1, hA hb'.2⟩, ?_⟩)
        rw [← insert_erase ha, hb]
    · intro d hd d' hd' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd hd'
      exact Subtype.ext (Prod.ext (hd.trans hd'.symm) h)
    · refine (card_union_le _ _).trans ?_
      have := (card_image_le (s := s.erase m) (f := fun b ↦ ({m, b} : Finset _)))
      rw [card_erase_of_mem hm, h4] at this
      rw [card_powersetCard, h4, Nat.choose_one_right]
      omega
  rw [← Finset.card_univ, numTetrahedra]
  exact (card_le_mul_card_image_of_maps_to (f := NormalDiscType.tetrahedron)
    (t := T.simplicesOfDim 3) (fun d _ ↦ d.2.1) 7 h7)

open Classical in
/-- The coefficient of a disc type in the matching equation of two tetrahedra around a corner. -/
noncomputable def matchingRow (s s' F : Finset (Fin T.numVertices)) (a : Fin T.numVertices)
    (d : T.NormalDiscType) : ℤ :=
  (if d.tetrahedron = s ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a) then 1 else 0) -
    (if d.tetrahedron = s' ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a) then 1 else 0)

/-- The matching row evaluates a vector to the difference of its two arc counts. -/
theorem sum_matchingRow_mul {R : Type*} [Ring R] (x : T.NormalDiscType → R)
    (s s' F : Finset (Fin T.numVertices)) (a : Fin T.numVertices) :
    ∑ d, (T.matchingRow s s' F a d : R) * x d = T.arcCount x s F a - T.arcCount x s' F a := by
  classical
  simp [matchingRow, arcCount, sum_filter, sub_mul]

/-- In one tetrahedron at most two disc types leave arcs around a corner of a given face: a
triangle and a quadrilateral. -/
theorem card_arc_types_le_two {s F : Finset (Fin T.numVertices)} {a : Fin T.numVertices}
    (hs : s ∈ T.simplicesOfDim 3) (hF : F ∈ T.simplicesOfDim 2) (hFs : F ⊆ s) (ha : a ∈ F) :
    open Classical in ({d | d.tetrahedron = s ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a)} :
      Finset T.NormalDiscType).card ≤ 2 := by
  classical
  have h4 : s.card = 4 := by simpa using ((mem_filter.1 hs).2).2
  have h3 : F.card = 3 := by simpa using ((mem_filter.1 hF).2).2
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (s \ F).card = 1 by
    rw [card_sdiff_of_subset hFs, h4, h3])
  have hxF : x ∈ s ∧ x ∉ F := mem_sdiff.1 (hx ▸ mem_singleton_self x)
  obtain ⟨m, hm, hmin⟩ := exists_min_image s id (card_pos.1 (by omega))
  let Q : Finset (Fin T.numVertices) := if m = a ∨ m = x then {a, x} else F.erase a
  refine (card_le_card_of_injOn NormalDiscType.part (t := {{a}, Q}) ?_ ?_).trans card_le_two
  · intro d hd
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd
    obtain ⟨rfl, hd⟩ := hd
    obtain ⟨hA, h1 | ⟨h2, b, hb, hbmin⟩⟩ :
        d.part ⊆ d.tetrahedron ∧ (d.part.card = 1 ∨
          (d.part.card = 2 ∧ ∃ a ∈ d.part, ∀ b ∈ d.tetrahedron, a ≤ b)) := d.2.2
    · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rcases hd with hd | hd
      · refine (eq_of_subset_of_card_le (hd ▸ inter_subset_left) ?_).symm
        exact (h1.trans (card_singleton a).symm).le
      · have h := card_le_card (hd ▸ (inter_subset_left : d.part ∩ F ⊆ d.part))
        rw [card_erase_of_mem ha, h3] at h
        exact absurd (h.trans_eq h1) (by omega)
    · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      obtain rfl : b = m := le_antisymm (hbmin m hm) (hmin b (hA hb))
      rcases hd with hd | hd
      · have hsub : d.part ⊆ {a, x} := by
          intro y hy
          by_cases hyF : y ∈ F
          · have : y ∈ d.part ∩ F := mem_inter.2 ⟨hy, hyF⟩
            rw [hd] at this
            exact mem_insert.2 (Or.inl (mem_singleton.1 this))
          · have : y ∈ d.tetrahedron \ F := mem_sdiff.2 ⟨hA hy, hyF⟩
            rw [hx] at this
            exact mem_insert_of_mem this
        rw [show Q = {a, x} from if_pos (by simpa using hsub hb)]
        exact eq_of_subset_of_card_le hsub (card_le_two.trans h2.ge)
      · have hsub : F.erase a ⊆ d.part := hd ▸ inter_subset_left
        have heq : F.erase a = d.part := eq_of_subset_of_card_le hsub
          (le_of_eq (h2.trans (by rw [card_erase_of_mem ha, h3])))
        rw [show Q = F.erase a from if_neg (by
          rw [← heq, mem_erase] at hb
          rintro (h | h)
          · exact hb.1 h
          · exact hxF.2 (h ▸ hb.2))]
        exact heq.symm
  · intro d hd d' hd' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd hd'
    exact Subtype.ext (Prod.ext (hd.1.trans hd'.1.symm) h)

/-- Each matching equation has at most four non-zero coefficients, all of them `±1`. -/
theorem sum_sq_matchingRow_le {s s' F : Finset (Fin T.numVertices)} {a : Fin T.numVertices}
    (hs : s ∈ T.simplicesOfDim 3) (hs' : s' ∈ T.simplicesOfDim 3) (hF : F ∈ T.simplicesOfDim 2)
    (hFs : F ⊆ s) (hFs' : F ⊆ s') (ha : a ∈ F) :
    ∑ d, T.matchingRow s s' F a d ^ 2 ≤ ((2 : ℕ) : ℤ) ^ 2 := by
  classical
  have h1 := T.card_arc_types_le_two hs hF hFs ha
  have h2 := T.card_arc_types_le_two hs' hF hFs' ha
  refine (sum_le_sum (g := fun d ↦
    (if d.tetrahedron = s ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a) then (1 : ℤ) else 0) +
      if d.tetrahedron = s' ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a) then (1 : ℤ) else 0)
    fun d _ ↦ ?_).trans ?_
  · unfold matchingRow
    split_ifs <;> norm_num
  · rw [sum_add_distrib, sum_boole, sum_boole]
    norm_num
    omega

/-- A vector on an extremal ray is, within its support, the only solution of the matching
equations up to scalars. -/
theorem SpansExtremeRay.exists_smul_eq {v : T.NormalDiscType → ℕ} (hv : T.SpansExtremeRay v)
    {x : T.NormalDiscType → ℝ} (hx0 : ∀ d, v d = 0 → x d = 0)
    (hx : T.SatisfiesMatchingEquations x) : ∃ c : ℝ, x = c • fun d ↦ (v d : ℝ) := by
  classical
  obtain ⟨hne, ⟨hv0, hvm⟩, hext⟩ := hv
  set ε : ℝ := 1 / (2 * (1 + ∑ d, |x d|)) with hε
  have hsum : 0 ≤ ∑ d, |x d| := sum_nonneg fun d _ ↦ abs_nonneg _
  have hεpos : 0 < ε := by positivity
  have hεx : ∀ d, |ε * x d| ≤ (v d : ℝ) / 2 := by
    intro d
    rcases Nat.eq_zero_or_pos (v d) with h | h
    · simp [h, hx0 d h]
    · have h1 : (1 : ℝ) ≤ v d := by exact_mod_cast h
      have h2 : |x d| ≤ ∑ d, |x d| :=
        single_le_sum (f := fun d ↦ |x d|) (fun d _ ↦ abs_nonneg _) (mem_univ d)
      have h3 : ε * (1 + ∑ d, |x d|) = 1 / 2 := by rw [hε]; field_simp
      rw [abs_mul, abs_of_pos hεpos]
      nlinarith
  have hmem : ∀ σ : ℝ, |σ| = 1 →
      (fun d ↦ (v d : ℝ) / 2 + σ * ε * x d) ∈ T.normalCone := by
    intro σ hσ
    refine ⟨fun d ↦ ?_, fun s hs s' hs' F hF hFs hFs' a ha ↦ ?_⟩
    · have hb : |σ * (ε * x d)| ≤ (v d : ℝ) / 2 := by
        rw [abs_mul, hσ, one_mul]
        exact hεx d
      have h := (abs_le.1 hb).1
      change (0 : ℝ) ≤ (v d : ℝ) / 2 + σ * ε * x d
      rw [mul_assoc]
      linarith
    · have e1 := hvm s hs s' hs' F hF hFs hFs' a ha
      have e2 := hx s hs s' hs' F hF hFs hFs' a ha
      simp only [arcCount, sum_add_distrib, ← sum_div, ← mul_sum] at e1 e2 ⊢
      rw [e1, e2]
  obtain ⟨c, hc⟩ := hext _ (hmem 1 (by simp)) _ (hmem (-1) (by simp)) (funext fun d ↦ by simp; ring)
  refine ⟨(c - 1 / 2) / ε, funext fun d ↦ ?_⟩
  have := congrFun hc d
  simp only [Pi.smul_apply, smul_eq_mul, one_mul] at this ⊢
  field_simp
  linarith

/-- The coordinates of a minimal vertex solution in a triangulation with `t` tetrahedra are at
most `2 ^ (7 t - 1)`. -/
theorem IsMinimalVertexSolution.le_two_pow {v : T.NormalDiscType → ℕ}
    (hv : T.IsMinimalVertexSolution v) (d : T.NormalDiscType) :
    v d ≤ 2 ^ (7 * T.numTetrahedra - 1) := by
  classical
  obtain ⟨hray, hmin⟩ := hv
  have : Nonempty T.NormalDiscType := ⟨d⟩
  let ι := {p : Finset (Fin T.numVertices) × Finset (Fin T.numVertices) ×
    Finset (Fin T.numVertices) × Fin T.numVertices //
    p.1 ∈ T.simplicesOfDim 3 ∧ p.2.1 ∈ T.simplicesOfDim 3 ∧ p.2.2.1 ∈ T.simplicesOfDim 2 ∧
      p.2.2.1 ⊆ p.1 ∧ p.2.2.1 ⊆ p.2.1 ∧ p.2.2.2 ∈ p.2.2.1}
  obtain ⟨w, hw, hwv, hwle⟩ := exists_nat_multiple_le (ι := ι)
    (fun i ↦ T.matchingRow i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2) hray.1
    (fun ⟨⟨s, s', F, a⟩, hs, hs', hF, hFs, hFs', ha⟩ ↦ by
      have := hray.2.1.2 s hs s' hs' F hF hFs hFs' a ha
      have h := T.sum_matchingRow_mul (fun d ↦ (v d : ℝ)) s s' F a
      rw [this, sub_self] at h
      exact_mod_cast h)
    (fun x hx0 hx ↦ hray.exists_smul_eq T hx0 fun s hs s' hs' F hF hFs hFs' a ha ↦
      sub_eq_zero.1 ((T.sum_matchingRow_mul x s s' F a).symm.trans
        (hx ⟨⟨s, s', F, a⟩, hs, hs', hF, hFs, hFs', ha⟩)))
    (B := 2) one_le_two
    (fun ⟨_, hs, hs', hF, hFs, hFs', ha⟩ ↦ T.sum_sq_matchingRow_le hs hs' hF hFs hFs' ha)
  exact (hmin w hw hwv d).trans ((hwle d).trans (Nat.pow_le_pow_right two_pos
    (Nat.sub_le_sub_right T.card_normalDiscType_le 1)))

/-- The form of the bound with binary lengths: a minimal vertex solution has coordinates at most
`2 ^ (7 t)`, hence of at most `7 t + 1` bits. -/
theorem IsMinimalVertexSolution.le_two_pow_and_size_le {v : T.NormalDiscType → ℕ}
    (hv : T.IsMinimalVertexSolution v) (d : T.NormalDiscType) :
    v d ≤ 2 ^ (7 * T.numTetrahedra) ∧ Nat.size (v d) ≤ 7 * T.numTetrahedra + 1 := by
  have h := (hv.le_two_pow T d).trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ 1))
  exact ⟨h, Nat.size_le.2 (h.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))⟩

end Canon.Triangulation
