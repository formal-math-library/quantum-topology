/-
Discs of triangles carried onto convex polygons with prescribed corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Stellar
import Mathlib.Data.List.Nodup

/-!
# Charts on convex polygons

A family of triangles is charted by a list of boundary vertices if, for every placing of the list
as a convex polygon, places of the other vertices carry the weights on the triangles bijectively
onto the polygon, some named vertices lying half way between two others.  Fans are charted, charts
survive subdivision, rotation and reversal of the list, and two charts with a common diagonal give
a chart.  So a tree of fans is charted.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsPolygonChart`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_isConvexCycle`: every list without repeats has a placing.
* `LowDimensionalTopology.Tower.Bundle.isPolygonChart_fan`, `isPolygonChart_cornerFan`.
* `LowDimensionalTopology.Tower.Bundle.IsPolygonChart.split`, `rotate`, `reverse`, `glue`.
-/

open Set Jordan LowDimensionalTopology.Tower.Plane

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

attribute [local simp] chordSide_left chordSide_right

variable {V : Type*}

/-- The vertices of a family. -/
def vertsOf (K : Set (Finset V)) : Set V :=
  {v | ∃ σ ∈ K, v ∈ σ}

/-- Points on a parabola in the order of the list. -/
theorem exists_isConvexCycle {l : List V} (hl : l.Nodup) : ∃ p : V → ℂ, IsConvexCycle p l := by
  classical
  refine ⟨fun v => ⟨(l.idxOf v : ℝ), (l.idxOf v : ℝ) ^ 2⟩, fun a b c h => ?_⟩
  have hsub : List.Pairwise (fun x y => l.idxOf x < l.idxOf y) [a, b, c] := by
    refine (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_).sublist h
    rwa [hl.idxOf_getElem, hl.idxOf_getElem]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hsub
  obtain ⟨⟨hab, -⟩, hbc, -⟩ := hsub
  have h1 : (l.idxOf a : ℝ) < l.idxOf b := by exact_mod_cast hab
  have h2 : (l.idxOf b : ℝ) < l.idxOf c := by exact_mod_cast hbc
  have h3 := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 (h1.trans h2))) (sub_pos.2 h2)
  rw [chordSide_eq]
  dsimp only
  nlinarith

/-- Places that agree on the corners give one convex cycle. -/
theorem IsConvexCycle.congr {p q : V → ℂ} {l : List V} (h : IsConvexCycle p l)
    (hpq : ∀ v ∈ l, q v = p v) : IsConvexCycle q l := fun a b c ht => by
  rw [hpq a (ht.subset (by simp)), hpq b (ht.subset (by simp)), hpq c (ht.subset (by simp))]
  exact h a b c ht

theorem polygonOf_eq_of_eqOn {p q : V → ℂ} {l : List V} (hpq : ∀ v ∈ l, q v = p v) :
    polygonOf q l = polygonOf p l := by
  exact congrArg (convexHull ℝ) (image_congr hpq)

variable [Fintype V] [DecidableEq V] {K K₁ K₂ : Set (Finset V)} {l l₁ l₂ : List V}
  {M M₁ M₂ : Set (V × V × V)} {a b e v : V}

omit [DecidableEq V] in
/-- The combination of weights on a family depends on the places of its vertices only. -/
theorem eqOn_combo {p q : V → ℂ} (h : ∀ v ∈ vertsOf K, p v = q v) :
    EqOn (combo p) (combo q) (trianglesSpace K) := by
  intro x hx
  obtain ⟨σ, hσ, -, -, hz⟩ := mem_iUnion₂.1 hx
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ σ
  · rw [h v ⟨σ, hσ, hv⟩]
  · simp [hz v hv]

/-- For every convex placing of the list some places of the other vertices carry the weights on
the family bijectively onto the polygon, the middle of each named triple half way. -/
def IsPolygonChart (K : Set (Finset V)) (l : List V) (M : Set (V × V × V)) : Prop :=
  ∀ p : V → ℂ, IsConvexCycle p l → ∃ q : V → ℂ, (∀ v ∈ l, q v = p v) ∧
    (∀ m ∈ M, q m.2.1 = (2 : ℝ)⁻¹ • q m.1 + (2 : ℝ)⁻¹ • q m.2.2) ∧
      BijOn (combo q) (trianglesSpace K) (polygonOf p l)

/-- A fan with an apex off the list. -/
theorem isPolygonChart_fan (hnd : l.Nodup) (hlen : 3 ≤ l.length) (hv : v ∉ l) :
    IsPolygonChart (fanTriangles v (sidesFrom (l ++ l.take 1))) l ∅ := by
  intro p hp
  set q := Function.update p v ((l.length : ℝ)⁻¹ • (l.map p).sum) with hq
  have hql : ∀ u ∈ l, q u = p u := fun u hu =>
    Function.update_of_ne (fun h : u = v => hv (h ▸ hu)) _ _
  refine ⟨q, hql, by simp, ?_⟩
  rw [← polygonOf_eq_of_eqOn hql]
  refine bijOn_combo_fan (hp.congr hql) hnd hlen ?_
  rw [List.map_congr_left hql, hq, Function.update_self, smul_inv_smul₀]
  exact_mod_cast (by omega : l.length ≠ 0)

/-- A fan with a corner as apex. -/
theorem isPolygonChart_cornerFan (hnd : (v :: l).Nodup) (hlen : 2 ≤ l.length) :
    IsPolygonChart (fanTriangles v (sidesFrom l)) (v :: l) ∅ :=
  fun p hp => ⟨p, fun _ _ => rfl, by simp, bijOn_combo_cornerFan hp hnd hlen⟩

namespace IsPolygonChart

omit [DecidableEq V] in
/-- Fewer named triples. -/
theorem mono (h : IsPolygonChart K l M₁) (hM : M₂ ⊆ M₁) : IsPolygonChart K l M₂ := fun p hp =>
  let ⟨q, h1, h2, h3⟩ := h p hp
  ⟨q, h1, fun m hm => h2 m (hM hm), h3⟩

omit [DecidableEq V] in
/-- The list may start at any corner. -/
theorem rotate (h : IsPolygonChart K (l₁ ++ l₂) M) : IsPolygonChart K (l₂ ++ l₁) M := by
  intro p hp
  obtain ⟨q, h1, h2, h3⟩ := h p hp.rotate_append
  refine ⟨q, fun v hv => h1 v (by simpa [or_comm] using hv), h2, ?_⟩
  rwa [polygonOf_congr fun v => show v ∈ l₂ ++ l₁ ↔ v ∈ l₁ ++ l₂ by simp [or_comm]]

omit [DecidableEq V] in
/-- The list may be read backwards: reflect the plane. -/
theorem reverse (h : IsPolygonChart K l M) : IsPolygonChart K l.reverse M := by
  intro p hp
  have hp' : IsConvexCycle (fun v => Complex.conjCLE (p v)) l := fun a b c ht => by
    have := hp c b a (by simpa using ht.reverse)
    simp only [chordSide_eq, Complex.conjCLE_apply, Complex.conj_re, Complex.conj_im] at this ⊢
    linarith
  obtain ⟨q, h1, h2, h3⟩ := h _ hp'
  refine ⟨fun v => Complex.conjCLE (q v), fun v hv => by simp [h1 v (by simpa using hv)],
    fun m hm => by simp only [h2 m hm, map_add, map_smul], ?_⟩
  have hcomb : combo (fun v => Complex.conjCLE (q v)) = Complex.conjCLE ∘ combo q := by
    funext x
    simp [combo, map_sum]
  rw [hcomb, polygonOf_congr fun v => List.mem_reverse, show polygonOf p l =
    (Complex.conjCLE.toLinearEquiv.toLinearMap : ℂ → ℂ) ''
      polygonOf (fun v => Complex.conjCLE (p v)) l by
      rw [polygonOf, polygonOf, Complex.conjCLE.toLinearEquiv.toLinearMap.image_convexHull,
        ← image_comp]
      congr 1
      exact image_congr fun v _ => (Complex.conj_conj _).symm]
  exact (Complex.conjCLE.injective.injOn.bijOn_image).comp h3

/-- A new vertex half way along a side, named. -/
theorem split (h : IsPolygonChart K l M) (hab : a ≠ b) (he : e ∉ vertsOf K) (hea : e ≠ a)
    (heb : e ≠ b) (hel : e ∉ l) (heM : ∀ m ∈ M, e ≠ m.1 ∧ e ≠ m.2.1 ∧ e ≠ m.2.2) :
    IsPolygonChart (stellarFaces e {a, b} K) l (insert (a, e, b) M) := by
  intro p hp
  obtain ⟨q, h1, h2, h3⟩ := h p hp
  set q' := Function.update q e ((2 : ℝ)⁻¹ • q a + (2 : ℝ)⁻¹ • q b) with hq'
  have hne : ∀ u, u ≠ e → q' u = q u := fun u hu => Function.update_of_ne hu _ _
  refine ⟨q', fun v hv => (hne v fun h => hel (h ▸ hv)).trans (h1 v hv), ?_, ?_⟩
  · rintro m (rfl | hm)
    · simp only [hq', Function.update_self, Function.update_of_ne hea.symm,
        Function.update_of_ne heb.symm]
    · obtain ⟨a1, a2, a3⟩ := heM m hm
      rw [hne _ a1.symm, hne _ a2.symm, hne _ a3.symm]
      exact h2 m hm
  · have hbij := bijOn_spreadMap (c := fun _ => (2 : ℝ)⁻¹) (Finset.insert_nonempty a {b})
      (fun σ hσ hm => he ⟨σ, hσ, hm⟩) (by simp [hea, heb]) (fun _ _ => by norm_num)
      (by rw [Finset.sum_pair hab]; norm_num)
    refine (((h3.congr (eqOn_combo fun v hv => (hne v fun h => he (h ▸ hv)).symm))).comp
      hbij).congr fun x _ => ?_
    refine combo_spreadMap ?_ x
    rw [Finset.sum_pair hab, hne a hea.symm, hne b heb.symm, hq', Function.update_self]

omit [DecidableEq V] in
/-- Two charts whose places agree where they meet, with a common diagonal, give a chart. -/
theorem glue_of_segment (h₁ : IsPolygonChart K₁ (a :: (l₁ ++ [b])) M₁)
    (h₂ : IsPolygonChart K₂ (b :: (l₂ ++ [a])) M₂) (hl₂ : l₂ ≠ [])
    (hl₁v : ∀ v ∈ a :: (l₁ ++ [b]), v ∈ vertsOf K₁)
    (hl₂v : ∀ v ∈ b :: (l₂ ++ [a]), v ∈ vertsOf K₂)
    (hM₁ : ∀ m ∈ M₁, m.1 ∈ vertsOf K₁ ∧ m.2.1 ∈ vertsOf K₁ ∧ m.2.2 ∈ vertsOf K₁)
    (hM₂ : ∀ m ∈ M₂, m.1 ∈ vertsOf K₂ ∧ m.2.1 ∈ vertsOf K₂ ∧ m.2.2 ∈ vertsOf K₂)
    (hcommon : ∀ u ∈ vertsOf K₁, u ∈ vertsOf K₂ →
      u = a ∨ u = b ∨ (a, u, b) ∈ M₁ ∧ (b, u, a) ∈ M₂)
    (hseg : ∀ q : V → ℂ, (∀ u, (a, u, b) ∈ M₁ → (b, u, a) ∈ M₂ →
        q u = (2 : ℝ)⁻¹ • q a + (2 : ℝ)⁻¹ • q b) →
      segment ℝ (q a) (q b) ⊆ combo q '' (trianglesSpace K₁ ∩ trianglesSpace K₂)) :
    IsPolygonChart (K₁ ∪ K₂) (a :: (l₁ ++ b :: l₂)) (M₁ ∪ M₂) := by
  classical
  intro p hp
  obtain ⟨q₁, u1, u2, u3⟩ := h₁ p hp.left_part
  obtain ⟨q₂, w1, w2, w3⟩ := h₂ p hp.right_part
  have ha : q₁ a = p a ∧ q₂ a = p a := ⟨u1 a (by simp), w1 a (by simp)⟩
  have hb : q₁ b = p b ∧ q₂ b = p b := ⟨u1 b (by simp), w1 b (by simp)⟩
  have hag : ∀ u ∈ vertsOf K₁, u ∈ vertsOf K₂ → q₁ u = q₂ u := fun u hu hu' => by
    rcases hcommon u hu hu' with rfl | rfl | ⟨m1, m2⟩
    · rw [ha.1, ha.2]
    · rw [hb.1, hb.2]
    · rw [show q₁ u = _ from u2 _ m1, show q₂ u = _ from w2 _ m2]
      simp only [ha, hb]
      exact add_comm _ _
  set q : V → ℂ := fun u => if u ∈ vertsOf K₁ then q₁ u else q₂ u with hq
  have e₁ : ∀ u ∈ vertsOf K₁, q u = q₁ u := fun u hu => if_pos hu
  have e₂ : ∀ u ∈ vertsOf K₂, q u = q₂ u := fun u hu => by
    simp only [hq]
    split_ifs with h
    exacts [hag u h hu, rfl]
  refine ⟨q, fun v hv => ?_, ?_, ?_⟩
  · by_cases hv' : v ∈ a :: (l₁ ++ [b])
    · rw [e₁ v (hl₁v v hv'), u1 v hv']
    · have hv2 : v ∈ b :: (l₂ ++ [a]) := by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv hv' ⊢
        tauto
      rw [e₂ v (hl₂v v hv2), w1 v hv2]
  · rintro m (hm | hm)
    · obtain ⟨g1, g2, g3⟩ := hM₁ m hm
      rw [e₁ _ g1, e₁ _ g2, e₁ _ g3]
      exact u2 m hm
    · obtain ⟨g1, g2, g3⟩ := hM₂ m hm
      rw [e₂ _ g1, e₂ _ g2, e₂ _ g3]
      exact w2 m hm
  · rw [trianglesSpace_union, hp.hull_split]
    refine bijOn_union (u3.congr (eqOn_combo fun v hv => (e₁ v hv).symm))
      (w3.congr (eqOn_combo fun v hv => (e₂ v hv).symm)) ?_
    rw [hp.hull_inter hl₂, ← show q a = p a from (e₁ a (hl₁v a (by simp))).trans ha.1,
      ← show q b = p b from (e₁ b (hl₁v b (by simp))).trans hb.1]
    refine hseg q fun u g1 g2 => ?_
    obtain ⟨g3, g4, g5⟩ := hM₁ _ g1
    rw [e₁ _ g4, e₁ _ g3, e₁ _ g5]
    exact u2 _ g1

/-- The weights of two members of a face. -/
theorem segment_subset_combo {q : V → ℂ} {σ : Finset V} (ha : a ∈ σ) (hb : b ∈ σ) (hσ : σ ∈ K) :
    segment ℝ (q a) (q b) ⊆ combo q '' trianglesSpace K ∩
      combo q '' (weightsOn {a, b}) := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have hx : (s • Pi.single a 1 + t • Pi.single b 1 : V → ℝ) ∈ weightsOn {a, b} := by
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hst]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
  have hval : combo q (s • Pi.single a 1 + t • Pi.single b 1 : V → ℝ) = s • q a + t • q b := by
    simp [combo, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
  refine ⟨⟨_, mem_iUnion₂.2 ⟨σ, hσ, hx.1, hx.2.1, fun v hv => hx.2.2 v ?_⟩, hval⟩, _, hx, hval⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl) <;> contradiction

omit [DecidableEq V] in
theorem weightsOn_subset {σ τ : Finset V} (h : σ ⊆ τ) (hτ : τ ∈ K) :
    weightsOn σ ⊆ trianglesSpace K :=
  fun _ ⟨h0, h1, hz⟩ => mem_iUnion₂.2 ⟨τ, hτ, h0, h1, fun v hv => hz v fun h' => hv (h h')⟩

/-- **Charts with a common diagonal through a named middle.** -/
theorem glue (h₁ : IsPolygonChart K₁ (a :: (l₁ ++ [b])) M₁)
    (h₂ : IsPolygonChart K₂ (b :: (l₂ ++ [a])) M₂) (hl₂ : l₂ ≠ [])
    (hl₁v : ∀ v ∈ a :: (l₁ ++ [b]), v ∈ vertsOf K₁)
    (hl₂v : ∀ v ∈ b :: (l₂ ++ [a]), v ∈ vertsOf K₂)
    (hM₁ : ∀ m ∈ M₁, m.1 ∈ vertsOf K₁ ∧ m.2.1 ∈ vertsOf K₁ ∧ m.2.2 ∈ vertsOf K₁)
    (hM₂ : ∀ m ∈ M₂, m.1 ∈ vertsOf K₂ ∧ m.2.1 ∈ vertsOf K₂ ∧ m.2.2 ∈ vertsOf K₂)
    (he₁ : (a, e, b) ∈ M₁) (he₂ : (b, e, a) ∈ M₂)
    (hcommon : ∀ u ∈ vertsOf K₁, u ∈ vertsOf K₂ → u = a ∨ u = b ∨ u = e)
    (ha₁ : ∃ σ ∈ K₁, a ∈ σ ∧ e ∈ σ) (hb₁ : ∃ σ ∈ K₁, b ∈ σ ∧ e ∈ σ)
    (ha₂ : ∃ σ ∈ K₂, a ∈ σ ∧ e ∈ σ) (hb₂ : ∃ σ ∈ K₂, b ∈ σ ∧ e ∈ σ) :
    IsPolygonChart (K₁ ∪ K₂) (a :: (l₁ ++ b :: l₂)) (M₁ ∪ M₂) := by
  refine glue_of_segment h₁ h₂ hl₂ hl₁v hl₂v hM₁ hM₂ (fun u hu hu' => ?_) fun q hq => ?_
  · rcases hcommon u hu hu' with h | h | rfl
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨he₁, he₂⟩)]
  have hmid : q e ∈ segment ℝ (q a) (q b) := by
    rw [hq e he₁ he₂]
    exact ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
  refine (segment_subset_segment_union hmid).trans (union_subset ?_ ?_)
  · obtain ⟨σ, hσ, haσ, heσ⟩ := ha₁
    obtain ⟨τ, hτ, haτ, heτ⟩ := ha₂
    intro z hz
    obtain ⟨-, x, hx, rfl⟩ := segment_subset_combo haσ heσ hσ hz
    exact ⟨x, ⟨weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hσ hx,
      weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hτ hx⟩, rfl⟩
  · obtain ⟨σ, hσ, hbσ, heσ⟩ := hb₁
    obtain ⟨τ, hτ, hbτ, heτ⟩ := hb₂
    intro z hz
    obtain ⟨-, x, hx, rfl⟩ := segment_subset_combo heσ hbσ hσ hz
    exact ⟨x, ⟨weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hσ hx,
      weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hτ hx⟩, rfl⟩

/-- **Charts with a diagonal that is an edge of both.** -/
theorem glue_edge (h₁ : IsPolygonChart K₁ (a :: (l₁ ++ [b])) M₁)
    (h₂ : IsPolygonChart K₂ (b :: (l₂ ++ [a])) M₂) (hl₂ : l₂ ≠ [])
    (hl₁v : ∀ v ∈ a :: (l₁ ++ [b]), v ∈ vertsOf K₁)
    (hl₂v : ∀ v ∈ b :: (l₂ ++ [a]), v ∈ vertsOf K₂)
    (hM₁ : ∀ m ∈ M₁, m.1 ∈ vertsOf K₁ ∧ m.2.1 ∈ vertsOf K₁ ∧ m.2.2 ∈ vertsOf K₁)
    (hM₂ : ∀ m ∈ M₂, m.1 ∈ vertsOf K₂ ∧ m.2.1 ∈ vertsOf K₂ ∧ m.2.2 ∈ vertsOf K₂)
    (hcommon : ∀ u ∈ vertsOf K₁, u ∈ vertsOf K₂ → u = a ∨ u = b)
    (hab₁ : ∃ σ ∈ K₁, a ∈ σ ∧ b ∈ σ) (hab₂ : ∃ σ ∈ K₂, a ∈ σ ∧ b ∈ σ) :
    IsPolygonChart (K₁ ∪ K₂) (a :: (l₁ ++ b :: l₂)) (M₁ ∪ M₂) := by
  refine glue_of_segment h₁ h₂ hl₂ hl₁v hl₂v hM₁ hM₂ (fun u hu hu' => ?_) fun q _ z hz => ?_
  · rcases hcommon u hu hu' with h | h
    exacts [.inl h, .inr (.inl h)]
  obtain ⟨σ, hσ, haσ, hbσ⟩ := hab₁
  obtain ⟨τ, hτ, haτ, hbτ⟩ := hab₂
  obtain ⟨-, x, hx, rfl⟩ := segment_subset_combo haσ hbσ hσ hz
  exact ⟨x, ⟨weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hσ hx,
    weightsOn_subset (by simp [Finset.insert_subset_iff, *]) hτ hx⟩, rfl⟩

end IsPolygonChart

end LowDimensionalTopology.Tower.Bundle
