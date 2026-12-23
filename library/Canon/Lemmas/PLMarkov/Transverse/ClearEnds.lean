/-
The transverse Markov theorem for polygonal links: clear ends of a shortened negative edge.
-/
import Canon.Lemmas.PLMarkov.Transverse.Families
import Canon.Lemmas.PLMarkov.Transverse.Freeness

/-!
# Clear ends of a shortened negative edge

Let both ends of an unshaded negative edge move a little into the edge.  An edge that has not
moved blocks the new ends at finitely many places only.  The edge that arrives at a new end and
the one that leaves it lie on the two sides of the contact plane there.  The edge at the other end
blocks it at one place at most: the condition is affine in the shift, and transversality makes
its slope positive.

* `PolyLink.eventually_clear_ends`: small shifts give an admissible link with the shortened edge
  negative, unshaded and with clear ends.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ}

/-- The shifts at which an incident edge at one end passes through the needle of the other end
are at most one.  Here `a`, `b`, `c` are heights and `k`, `m`, `n` the turnings about the axis. -/
private theorem shift_unique {a b c k m n : ℝ} (hk : k < 0) (hd : 0 < b - a + k)
    (hn : 0 < c - b + n) {e e' κ κ' : ℝ} (he : e ∈ Ioo (0 : ℝ) (1 / 2))
    (he' : e' ∈ Ioo (0 : ℝ) (1 / 2)) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (h1 : (1 - κ) * ((1 - 2 * e) * k) + κ * ((1 - e) * m + e * n) = 0)
    (h2 : (1 - κ) * (b - e * (b - a)) + κ * c = a + e * (b - a))
    (h1' : (1 - κ') * ((1 - 2 * e') * k) + κ' * ((1 - e') * m + e' * n) = 0)
    (h2' : (1 - κ') * (b - e' * (b - a)) + κ' * c = a + e' * (b - a)) : e = e' := by
  have hda : 0 < b - a := by linarith
  have key : ∀ {e κ : ℝ}, e ∈ Ioo (0 : ℝ) (1 / 2) → 0 ≤ κ →
      (1 - κ) * ((1 - 2 * e) * k) + κ * ((1 - e) * m + e * n) = 0 →
      (1 - κ) * (b - e * (b - a)) + κ * c = a + e * (b - a) →
      (c - a - e * (b - a)) * k = (b - a) * ((1 - e) * m + e * n) ∧ c < b := by
    intro e κ he hκ h1 h2
    have h3 : κ * (c - b + e * (b - a)) = -((1 - 2 * e) * (b - a)) := by linear_combination h2
    have hpos : 0 < (1 - 2 * e) * (b - a) := mul_pos (by linarith [he.2]) hda
    constructor
    · have h4 : (1 - 2 * e) * ((c - a - e * (b - a)) * k -
          (b - a) * ((1 - e) * m + e * n)) = 0 := by
        linear_combination (c - b + e * (b - a)) * h1 -
          ((1 - e) * m + e * n - (1 - 2 * e) * k) * h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by linarith [he.2]))
    · by_contra hcb
      have := mul_nonneg hκ (add_nonneg (sub_nonneg.2 (not_lt.1 hcb))
        (mul_nonneg he.1.le hda.le))
      linarith
  obtain ⟨hG, hcb⟩ := key he hκ h1 h2
  obtain ⟨hG', -⟩ := key he' hκ' h1' h2'
  have h5 : (1 - e) * ((b - a) * (k - m + n)) = (b - a) * n + k * (b - c) := by
    linear_combination hG
  have h6 : 0 < (b - a) * n + k * (b - c) := by
    have := mul_pos (sub_pos.2 hcb) hd
    have := mul_pos hda hn
    linarith
  have h7 : (e - e') * ((b - a) * (k - m + n)) = 0 := by linear_combination hG' - hG
  refine sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right fun h => ?_)
  rw [h, mul_zero] at h5
  linarith

/-- A point of a needle is at the height of its foot and in one plane through the axis with it. -/
private theorem eq_of_mem_needle {p x : R3} (h : x ∈ needle p) :
    x 2 = p 2 ∧ cross2 p x = 0 := by
  rw [needle, segment_eq_image_lineMap] at h
  obtain ⟨t, -, rfl⟩ := h
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    axisPt_zero, axisPt_one, axisPt_two]
  constructor <;> ring

/-- The area from a point to a point of a segment is affine in its parameter. -/
private theorem cross2_lineMap_snd (p X Y : R3) (t : ℝ) :
    cross2 p (AffineMap.lineMap X Y t) = (1 - t) * cross2 p X + t * cross2 p Y := by
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The area from a point of a segment to a point. -/
private theorem cross2_lineMap_point (A B Z : R3) (t : ℝ) :
    cross2 (AffineMap.lineMap A B t) Z = (1 - t) * cross2 A Z + t * cross2 B Z := by
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The area between the symmetric points of a segment. -/
private theorem cross2_symmetric (A B : R3) (e : ℝ) :
    cross2 (AffineMap.lineMap A B e) (AffineMap.lineMap A B (1 - e)) =
      (1 - 2 * e) * cross2 A B := by
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The edge after the upper end blocks the lower end at one shift at most. -/
private theorem subsingleton_out {A B Z : R3} (hAB : cross2 A B < 0)
    (hI : 0 < contactIncrement A B) (hZ : 0 < contactIncrement B Z) :
    {e ∈ Ioo (0 : ℝ) (1 / 2) | ∃ x ∈ segment ℝ (AffineMap.lineMap A B (1 - e) : R3) Z,
      x ∈ needle (AffineMap.lineMap A B e)}.Subsingleton := by
  rintro e ⟨he, x, hx, hxn⟩ e' ⟨he', x', hx', hxn'⟩
  rw [segment_eq_image_lineMap] at hx hx'
  obtain ⟨κ, hκ, rfl⟩ := hx
  obtain ⟨κ', hκ', rfl⟩ := hx'
  obtain ⟨h2, h1⟩ := eq_of_mem_needle hxn
  obtain ⟨h2', h1'⟩ := eq_of_mem_needle hxn'
  rw [cross2_lineMap_snd, cross2_symmetric, cross2_lineMap_point] at h1 h1'
  simp only [lineMap_height] at h2 h2'
  refine shift_unique (a := A 2) (b := B 2) (c := Z 2) (n := cross2 B Z) hAB
    (by simpa [contactIncrement] using hI) (by simpa [contactIncrement] using hZ) he he' hκ.1 hκ'.1
    h1 ?_ h1' ?_
  · linear_combination h2
  · linear_combination h2'

/-- The edge before the lower end blocks the upper end at one shift at most. -/
private theorem subsingleton_in {A B Y : R3} (hAB : cross2 A B < 0)
    (hI : 0 < contactIncrement A B) (hY : 0 < contactIncrement Y A) :
    {e ∈ Ioo (0 : ℝ) (1 / 2) | ∃ x ∈ segment ℝ Y (AffineMap.lineMap A B e : R3),
      x ∈ needle (AffineMap.lineMap A B (1 - e))}.Subsingleton := by
  rintro e ⟨he, x, hx, hxn⟩ e' ⟨he', x', hx', hxn'⟩
  rw [segment_symm, segment_eq_image_lineMap] at hx hx'
  obtain ⟨κ, hκ, rfl⟩ := hx
  obtain ⟨κ', hκ', rfl⟩ := hx'
  obtain ⟨h2, h1⟩ := eq_of_mem_needle hxn
  obtain ⟨h2', h1'⟩ := eq_of_mem_needle hxn'
  have hs : ∀ t : ℝ, cross2 (AffineMap.lineMap A B (1 - t)) (AffineMap.lineMap A B t) =
      -((1 - 2 * t) * cross2 A B) := fun t => by rw [cross2_antisymm, cross2_symmetric]
  rw [cross2_lineMap_snd, hs, cross2_lineMap_point, cross2_antisymm Y A,
    cross2_antisymm Y B] at h1 h1'
  simp only [lineMap_height] at h2 h2'
  refine shift_unique (a := -B 2) (b := -A 2) (c := -Y 2) (k := cross2 A B) (m := cross2 Y B)
    (n := cross2 Y A) hAB ?_ ?_ he he' hκ.1 hκ'.1 ?_ ?_ ?_ ?_
  · unfold contactIncrement at hI
    linarith
  · unfold contactIncrement at hY
    linarith
  · linear_combination -h1
  · linear_combination -h2
  · linear_combination -h1'
  · linear_combination -h2'

/-- The edge that arrives transversely at a point meets its needle there only. -/
private theorem eq_of_mem_needle_of_arrives {v X x : R3} (h : 0 < contactIncrement X v)
    (hn : x ∈ needle v) (hx : x ∈ segment ℝ X v) : x = v := by
  refine eq_of_mem_triangle_of_contactIncrement_nonneg h h
    (segment_subset_triangle v X X (segment_symm ℝ X v ▸ hx)) ?_
  rw [contactIncrement, (eq_of_mem_needle hn).1, (eq_of_mem_needle hn).2]
  simp

/-- The edge that leaves a point transversely meets its needle there only. -/
private theorem eq_of_mem_needle_of_leaves {v X x : R3} (h : 0 < contactIncrement v X)
    (hn : x ∈ needle v) (hx : x ∈ segment ℝ v X) : x = v := by
  refine eq_of_mem_triangle_of_contactIncrement_nonpos h h (segment_subset_triangle v X X hx) ?_
  rw [contactIncrement, (eq_of_mem_needle hn).1, (eq_of_mem_needle hn).2]
  simp

/-- Changing the last entry changes the last pair only. -/
private theorem mem_zip_snoc (l : List R3) (Z A A' : R3) {g : R3 × R3}
    (h : g ∈ (Z :: l).zip (l ++ [A'])) :
    g = ((Z :: l).getLast (List.cons_ne_nil _ _), A') ∨ g ∈ (Z :: l).zip (l ++ [A]) := by
  induction l generalizing Z with
  | nil => exact Or.inl (by simpa using h)
  | cons W l ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · rcases ih W h with h | h
      · exact Or.inl (by rwa [List.getLast_cons])
      · exact Or.inr (Or.inr h)

/-- The pair at the end is there. -/
private theorem last_mem_zip_snoc (l : List R3) (Z A : R3) :
    ((Z :: l).getLast (List.cons_ne_nil _ _), A) ∈ (Z :: l).zip (l ++ [A]) := by
  induction l generalizing Z with
  | nil => simp
  | cons W l ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact List.mem_cons_of_mem _ (ih W)

/-- **Shortening a negative edge a little gives it clear ends.** -/
theorem eventually_clear_ends {Q : PolyLink n} (hQ : Q.Admissible) {i : Fin n} {A B : R3}
    {l : List R3} (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0)
    (hun : Q.Unshaded (A, B)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      let A₂ : R3 := AffineMap.lineMap A B e
      let B₂ : R3 := AffineMap.lineMap A B (1 - e)
      let Q₂ : PolyLink n := Function.update Q i (A₂ :: B₂ :: l)
      Q₂.Admissible ∧ Q₂.Unshaded (A₂, B₂) ∧ cross2 A₂ B₂ < 0 ∧ Q₂.Clear A₂ ∧ Q₂.Clear B₂ := by
  have h3 := hQ.embedded.three_le i
  rw [hrot.perm.length_eq] at h3
  obtain ⟨Z, l, rfl⟩ : ∃ Z l', l = Z :: l' := by
    cases l with
    | nil => simp at h3
    | cons Z l' => exact ⟨Z, l', rfl⟩
  set Qf : ℝ → PolyLink n := fun e => Function.update Q i
    ((AffineMap.lineMap A B e : R3) :: AffineMap.lineMap A B (1 - e) :: Z :: l) with hQf
  have hcA : Continuous fun e : ℝ => (AffineMap.lineMap A B e : R3) :=
    AffineMap.lineMap_continuous
  have hcB : Continuous fun e : ℝ => (AffineMap.lineMap A B (1 - e) : R3) :=
    AffineMap.lineMap_continuous.comp (continuous_const.sub continuous_id)
  have hf : ContFamily Qf :=
    (ContFamily.const Q).update i ((ContList.const (Z :: l)).cons hcB |>.cons hcA)
  have h0 : Q.Rot (Qf 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [hQf] using hrot
    · simp only [hQf, Function.update_of_ne hj]
      exact List.IsRotated.refl _
  have hadm := h0.admissible hQ
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), (Qf e).Admissible ∧
      (Qf e).Unshaded (AffineMap.lineMap A B e, AffineMap.lineMap A B (1 - e)) :=
    (hf.eventually_admissible hadm).and
      (hf.eventually_unshaded hadm.embedded hadm.transverse hadm.axisGeneric (i := i)
        (l := fun _ => Z :: l) hcA
        (fun p => by simp only [hQf, Function.update_self]; exact List.IsRotated.refl _)
        (by simpa using hAB) (by simpa using h0.unshaded hun))
  have hedge : (A, B) ∈ Q.edges := mem_edges_of_isRotated hrot
  have hblock := finite_not_clear hQ.transverse hQ.axisGeneric ⟨hedge, hAB⟩ hun
  have hI : 0 < contactIncrement A B := hQ.transverse _ hedge
  have hlist : ∀ g, g ∈ edgeList (A :: B :: Z :: l) → g ∈ Q.edges := fun g hg =>
    ⟨i, (mem_edgeList_of_isRotated hrot).2 hg⟩
  set Y := (Z :: l).getLast (List.cons_ne_nil _ _)
  have hBZ : 0 < contactIncrement B Z :=
    hQ.transverse (B, Z) (hlist _ (by simp [edgeList_cons_cons_cons]))
  have hYA : 0 < contactIncrement Y A := hQ.transverse (Y, A) (hlist _ (by
    rw [edgeList_cons_cons_cons]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (last_mem_zip_snoc l Z A))))
  have hbad := ((hblock.union (hblock.preimage (f := fun e : ℝ => 1 - e)
    sub_right_injective.injOn)).union
    ((subsingleton_out hAB hI hBZ).finite.union (subsingleton_in hAB hI hYA).finite))
  filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    ((nhdsGT_le_nhdsNE (0 : ℝ)).trans (nhdsNE_le_cofinite 0)) hbad.compl_mem_cofinite]
    with e ⟨hadm₂, hun₂⟩ he hgood
  simp only [mem_compl_iff, mem_union, mem_preimage, Set.mem_ofPred_eq, not_or, not_and,
    not_not, not_exists] at hgood
  obtain ⟨⟨hA, hB⟩, hout, hin⟩ := hgood
  have hclA : Q.Clear (AffineMap.lineMap A B e) := hA ⟨he.1.le, by linarith [he.2]⟩
  have hclB : Q.Clear (AffineMap.lineMap A B (1 - e)) :=
    hB ⟨by linarith [he.2], by linarith [he.1]⟩
  have hedges : ∀ g ∈ (Qf e).edges, g = (AffineMap.lineMap A B e, AffineMap.lineMap A B (1 - e)) ∨
      g = (AffineMap.lineMap A B (1 - e), Z) ∨ g = (Y, AffineMap.lineMap A B e) ∨
        g ∈ Q.edges := by
    rintro g ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [hQf] at hj
      simp only [Function.update_self, edgeList_cons_cons_cons, List.mem_cons] at hj
      rcases hj with hj | hj | hj
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · refine Or.inr (Or.inr ((mem_zip_snoc l Z A _ hj).imp_right fun hg => hlist g ?_))
        rw [edgeList_cons_cons_cons]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
    · simp only [hQf, Function.update_of_ne hji] at hj
      exact Or.inr (Or.inr (Or.inr ⟨j, hj⟩))
  refine ⟨hadm₂, hun₂, ?_, ?_, ?_⟩
  · rw [cross2_symmetric]
    exact mul_neg_of_pos_of_neg (by linarith [he.2]) hAB
  · rintro x hxn ⟨g, hg, hxg⟩
    have hpos := hadm₂.transverse g hg
    rcases hedges g hg with rfl | rfl | rfl | hgQ
    · exact eq_of_mem_needle_of_leaves hpos hxn hxg
    · exact absurd hxn (hout he x hxg)
    · exact eq_of_mem_needle_of_arrives hpos hxn hxg
    · exact hclA x hxn ⟨g, hgQ, hxg⟩
  · rintro x hxn ⟨g, hg, hxg⟩
    have hpos := hadm₂.transverse g hg
    rcases hedges g hg with rfl | rfl | rfl | hgQ
    · exact eq_of_mem_needle_of_arrives hpos hxn hxg
    · exact eq_of_mem_needle_of_leaves hpos hxn hxg
    · exact absurd hxn (hin he x hxg)
    · exact hclB x hxn ⟨g, hgQ, hxg⟩

end PolyLink
