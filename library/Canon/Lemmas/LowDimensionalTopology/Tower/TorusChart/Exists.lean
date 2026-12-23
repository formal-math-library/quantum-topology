/-
The chart of a triangulated torus.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Orientation
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Reduction
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.TriangleDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift

/-!
# Charts of triangulated tori

The positive triangles of a torus complex are joined one by one to a disc along common edges.  When
all are in it, its sides go in opposite pairs, so it is a paired disc, and the reduction of paired
discs gives flat coordinates whose pieces are bounded by the number of simplices.

## Main definitions and results

* `LowDimensionalTopology.Tower.positiveDarts`.
* `LowDimensionalTopology.Tower.IsTorusComplex.exists_spanned`, `LowDimensionalTopology.Tower.exists_torusChart`,
  `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_torusChart`.
-/

open Set Metric Relation Complex Diagram
open Port.TriangleSurface (Adj edges degree)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]

/-- The darts of a triangle in its positive order. -/
def positiveDarts {X : Set V} (c : C(ℂ, X)) (t : Finset V) : Set (V × V) :=
  {e | ∃ x, t = {e.1, e.2, x} ∧ t.card = 3 ∧ IsPositive c e.1 e.2 x}

/-- The vertices of a dart span a segment of the triangle. -/
theorem lineMap_mem_of_mem_positiveDarts {X : Set V} {c : C(ℂ, X)} {t : Finset V} {e : V × V}
    (he : e ∈ positiveDarts c t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap e.1 e.2 s ∈ convexHull ℝ (t : Set V) := by
  obtain ⟨x, rfl, -, -⟩ := he
  exact lineMap_mem_hull (by simp) (by simp) hs

omit [DecidableEq V] in
/-- Fewer pieces will do. -/
theorem SpannedDisc.nonempty_mono {ι : Type*} {dart : ι → Set (V × V)} {hull : ι → Set V}
    {S : Set ι} {n K L : ℕ} (D : SpannedDisc dart hull S n K) (h : K ≤ L) :
    Nonempty (SpannedDisc dart hull S n L) :=
  ⟨{ D with
    hasPiecesOn_map := D.hasPiecesOn_map.mono h
    hasPiecesOn_emb := fun τ hτ => (D.hasPiecesOn_emb τ hτ).mono h }⟩

namespace IsTorusComplex

variable [FiniteDimensional ℝ V] {F : Finset (Finset V)} {X : Set V} (hF : IsTorusComplex F X)
  {c : C(ℂ, X)} (hc : IsLatticeCover c)
include hF hc

/-- A triangle has three darts. -/
theorem positiveDarts_eq {t : Finset V} (ht : t ∈ hF.triangles) :
    ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ t = {a, b, d} ∧
      positiveDarts c t = {(a, b), (b, d), (d, a)} := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 (hF.mem_triangles.1 ht).2
  wlog hpos : IsPositive c a b d generalizing a b
  · have h' : IsPositive c b a d :=
      not_not.1 fun h => hpos ((hF.isPositive_iff_not_swap hc ht).2 h)
    have e : ({b, a, d} : Finset V) = {a, b, d} := Finset.insert_comm b a {d}
    exact e ▸ this b a hab.symm hbd had (e ▸ ht) h'
  refine ⟨a, b, d, hab, had, hbd, rfl, ?_⟩
  have h3 := (hF.mem_triangles.1 ht).2
  have hno : ¬ IsPositive c b a d := (hF.isPositive_iff_not_swap hc ht).1 hpos
  ext ⟨u, v⟩
  constructor
  · rintro ⟨x, hx, -, hp⟩
    obtain ⟨huv, hux, hvx⟩ : u ≠ v ∧ u ≠ x ∧ v ≠ x := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> rw [hx] at h3 <;> simp at h3 <;>
        exact absurd (Finset.card_le_two.trans_lt' h3.ge) (lt_irrefl _)
    have mem : ∀ w, w ∈ ({u, v, x} : Finset V) → w = a ∨ w = b ∨ w = d := fun w hw => by
      rw [← hx] at hw; simpa using hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    rcases mem u (by simp) with rfl | rfl | rfl <;> rcases mem v (by simp) with rfl | rfl | rfl <;>
      rcases mem x (by simp) with rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv | exact absurd rfl hux | exact absurd rfl hvx
        | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩)
        | exact absurd hp hno | exact absurd hp.rotate hno | exact absurd hp.rotate.rotate hno
  · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨d, rfl, h3, hpos⟩
    · exact ⟨a, by ext; simp; tauto, h3, hpos.rotate⟩
    · exact ⟨b, by ext; simp; tauto, h3, hpos.rotate.rotate⟩

/-- Two vertices of a triangle make a dart one way. -/
theorem exists_dart {t : Finset V} (ht : t ∈ hF.triangles) {u v : V} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u ≠ v) : (u, v) ∈ positiveDarts c t ∨ (v, u) ∈ positiveDarts c t := by
  obtain ⟨x, rfl, -, -⟩ := hF.exists_third ht hu hv huv
  have h3 := (hF.mem_triangles.1 ht).2
  by_cases h : IsPositive c u v x
  · exact .inl ⟨x, rfl, h3, h⟩
  · exact .inr ⟨x, Finset.insert_comm u v {x}, h3,
      not_not.1 fun h' => h ((hF.isPositive_iff_not_swap hc ht).2 h')⟩

/-- A dart is in one triangle. -/
theorem eq_of_mem_positiveDarts {t t' : Finset V} (ht : t ∈ hF.triangles) (ht' : t' ∈ hF.triangles)
    {e : V × V} (he : e ∈ positiveDarts c t) (he' : e ∈ positiveDarts c t') : t = t' := by
  obtain ⟨x, rfl, -, hx⟩ := he
  obtain ⟨y, rfl, -, hy⟩ := he'
  by_contra hne
  have hxy : x ≠ y := fun h => hne (h ▸ rfl)
  have := (hF.isPositive_iff_adjacent hc ht (by rwa [Finset.insert_comm]) hxy).1 hx
  exact (hF.isPositive_iff_not_swap hc ht').1 hy this

/-- The opposite dart is in another triangle. -/
theorem exists_swap {t : Finset V} (ht : t ∈ hF.triangles) {e : V × V}
    (he : e ∈ positiveDarts c t) :
    ∃ t' ∈ hF.triangles, t' ≠ t ∧ e.swap ∈ positiveDarts c t' := by
  classical
  obtain ⟨x, rfl, h3, hx⟩ := he
  obtain ⟨a, b⟩ := e
  obtain ⟨hab, -, -, -⟩ := hF.exists_coord ht
  have hedge : ({a, b} : Finset V) ∈ edges hF.triangles := by
    simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard]
    exact ⟨_, ht, by simp [Finset.insert_subset_iff], Finset.card_pair hab⟩
  obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne
    (show 1 < (hF.triangles.filter fun t => ({a, b} : Finset V) ⊆ t).card by
      have := hF.degree_eq hedge; unfold degree at this; omega) {a, b, x}
  obtain ⟨ht', hsub⟩ := Finset.mem_filter.1 ht'
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  obtain ⟨y, rfl, -, -⟩ := hF.exists_third ht' hsub.2 hsub.1 hab.symm
  have hxy : x ≠ y := fun h => hne (h ▸ Finset.insert_comm b a {x})
  exact ⟨_, ht', hne, y, rfl, (hF.mem_triangles.1 ht').2,
    (hF.isPositive_iff_adjacent hc ht ht' hxy).1 hx⟩

omit hc in
/-- Two triangles at an edge are the only ones there. -/
theorem eq_or_eq {t t' u : Finset V} (ht : t ∈ hF.triangles) (ht' : t' ∈ hF.triangles)
    (hu : u ∈ hF.triangles) (hne : t' ≠ t) {a b : V} (hab : a ≠ b)
    (h : a ∈ t ∧ b ∈ t) (h' : a ∈ t' ∧ b ∈ t') (hu' : a ∈ u ∧ b ∈ u) : u = t ∨ u = t' := by
  by_contra hcon
  rw [not_or] at hcon
  have hedge : ({a, b} : Finset V) ∈ edges hF.triangles := by
    simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard]
    exact ⟨t, ht, by simp [Finset.insert_subset_iff, h], Finset.card_pair hab⟩
  have hle := Finset.card_le_card (show ({t, t', u} : Finset (Finset V)) ⊆
      hF.triangles.filter fun s => ({a, b} : Finset V) ⊆ s by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp [Finset.insert_subset_iff, ht, ht', hu, h, h', hu'])
  have h2 := hF.degree_eq hedge
  unfold degree at h2
  rw [h2, Finset.card_eq_three.2 ⟨t, t', u, hne.symm, hcon.1 ∘ Eq.symm, hcon.2 ∘ Eq.symm, rfl⟩]
    at hle
  omega

/-- **Spanned discs of all sizes.** -/
theorem exists_spanned : ∀ k, 1 ≤ k → k ≤ hF.triangles.card →
    ∃ S ⊆ hF.triangles, S.card = k ∧ Nonempty (SpannedDisc (positiveDarts c)
      (fun t : Finset V => convexHull ℝ (t : Set V)) (S : Set (Finset V)) (k + 2)
      ((2 * stepBound ^ 5) ^ k)) := by
  have hs1 : 1 ≤ stepBound := by unfold stepBound coneBound; norm_num
  have base : ∀ t ∈ hF.triangles, Nonempty (SpannedDisc (positiveDarts c)
      (fun t : Finset V => convexHull ℝ (t : Set V)) {t} 3 (2 * stepBound ^ 5)) := by
    intro t ht
    obtain ⟨a, b, d, hab, had, hbd, rfl, hdart⟩ := hF.positiveDarts_eq hc ht
    obtain ⟨-, -, -, μ, hμ⟩ := hF.exists_coord ht
    obtain ⟨D⟩ := exists_triangleDisc (hull := fun t : Finset V => convexHull ℝ (t : Set V))
      hab had hbd hμ (by simp) hdart
    exact D.nonempty_mono (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) _))
  intro k hk hkc
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨t, ht⟩ := hF.isConnected.1
    obtain ⟨D⟩ := base t ht
    exact ⟨{t}, by simpa using ht, rfl, by simpa using ⟨D⟩⟩
  | succ k hk ih =>
    obtain ⟨S, hS, hcard, ⟨D⟩⟩ := ih (Nat.le_of_succ_le hkc)
    obtain ⟨i, t', ht', hout, hd'⟩ : ∃ i, ∃ t' ∈ hF.triangles, t' ∉ S ∧
        (D.sideDart i).swap ∈ positiveDarts c t' := by
      by_contra hcon
      push Not at hcon
      have hclosed : ∀ s ∈ S, ∀ t, Adj hF.triangles (fun _ => True) s t → t ∈ S := by
        rintro s hsS t ⟨hs, ht, e, he, -, hes, het⟩
        by_contra htS
        simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard] at he
        obtain ⟨-, -, -, he2⟩ := he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hes het
        obtain ⟨u, v, huv, hus, hut, hd⟩ : ∃ u v, u ≠ v ∧ (u ∈ s ∧ v ∈ s) ∧ (u ∈ t ∧ v ∈ t) ∧
            (u, v) ∈ positiveDarts c s := by
          rcases hF.exists_dart hc hs hes.1 hes.2 hab with h | h
          · exact ⟨a, b, hab, hes, het, h⟩
          · exact ⟨b, a, hab.symm, hes.symm, het.symm, h⟩
        obtain ⟨s', hs', hne, hsw⟩ := hF.exists_swap hc hs hd
        have hmem' : u ∈ s' ∧ v ∈ s' := by
          obtain ⟨x, rfl, -, -⟩ := hsw
          simp
        obtain rfl | rfl := hF.eq_or_eq hs hs' ht hne huv hus hmem' hut
        · exact htS hsS
        rcases (D.dart_iff _).1 ⟨s, hsS, hd⟩ with hg | ⟨i, hi⟩
        · obtain ⟨s'', hs'', hd''⟩ := (D.dart_iff _).2 (.inl (D.glued_swap _ hg))
          exact htS (hF.eq_of_mem_positiveDarts hc (hS hs'') hs' hd'' hsw ▸ hs'')
        · exact hcon i t hs' htS (by rw [hi]; exact hsw)
      obtain ⟨t, htS, ht⟩ : ∃ t, t ∈ hF.triangles ∧ t ∉ S := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (show hF.triangles ⊆ S from hall)
        omega
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
      refine ht ?_
      have := hF.isConnected.2 s (hS hs) t htS
      clear ht htS
      induction this with
      | refl => exact hs
      | tail _ hadj ih => exact hclosed _ ih _ hadj
    obtain ⟨D₂⟩ := base t' ht'
    obtain ⟨D₂'⟩ := D₂.nonempty_mono
      (show 2 * stepBound ^ 5 ≤ (2 * stepBound ^ 5) ^ k from Nat.le_self_pow (by omega) _)
    obtain ⟨j, hj⟩ : ∃ j, D₂'.sideDart j = (D.sideDart i).swap := by
      rcases (D₂'.dart_iff _).1 ⟨t', rfl, hd'⟩ with hg | h
      · obtain ⟨τ, hτ, hd⟩ := (D₂'.dart_iff _).2 (.inl (D₂'.glued_swap _ hg))
        rw [Prod.swap_swap] at hd
        obtain ⟨τ₀, hτ₀, hd₀⟩ := (D.dart_iff _).2 (.inr ⟨i, rfl⟩)
        rw [mem_singleton_iff.1 hτ] at hd
        exact absurd (hF.eq_of_mem_positiveDarts hc ht' (hS hτ₀) hd hd₀ ▸ hτ₀) hout
      · exact h
    obtain ⟨D'⟩ := SpannedDisc.exists_join
      (fun τ d hd s hs => lineMap_mem_of_mem_positiveDarts hd hs)
      (fun τ hτ τ' hτ' d hd hd' => by
        have mem : ∀ {s}, s ∈ (S : Set (Finset V)) ∪ {t'} → s ∈ hF.triangles := fun hs =>
          hs.elim (fun h => hS h) fun h => (mem_singleton_iff.1 h) ▸ ht'
        exact hF.eq_of_mem_positiveDarts hc (mem hτ) (mem hτ') hd hd')
      (Set.disjoint_singleton_right.2 hout) (Nat.le_add_left 1 k) one_le_two D D₂' i j hj
    refine ⟨insert t' S, Finset.insert_subset ht' hS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hout, hcard]
    · rw [Finset.coe_insert, Set.insert_eq, union_comm, show k + 1 + 2 = 2 + (k + 1) by omega,
        pow_succ']
      exact ⟨D'⟩

open Classical in
/-- **A paired disc on the whole torus.** -/
theorem exists_pairedDisc : Nonempty (PairedDisc X (hF.triangles.card + 2)
    (hF.triangles.card * (2 * stepBound ^ 5) ^ hF.triangles.card)) := by
  have hk : 1 ≤ hF.triangles.card := hF.isConnected.1.card_pos
  obtain ⟨S, hS, hcard, ⟨D⟩⟩ := hF.exists_spanned hc _ hk le_rfl
  obtain rfl : S = hF.triangles := Finset.eq_of_subset_of_card_le hS hcard.ge
  have hseg : ∀ (t : Finset V), ∀ d ∈ positiveDarts c t, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap d.1 d.2 s ∈ convexHull ℝ (t : Set V) :=
    fun t d hd s hs => lineMap_mem_of_mem_positiveDarts hd hs
  have hswap : ∀ i, ∃ j, D.sideDart j = (D.sideDart i).swap := fun i => by
    obtain ⟨t, ht, hd⟩ := (D.dart_iff _).2 (.inr ⟨i, rfl⟩)
    obtain ⟨t', ht', -, hd'⟩ := hF.exists_swap hc ht hd
    rcases (D.dart_iff _).1 ⟨t', ht', hd'⟩ with hg | h
    · exact absurd (Prod.swap_swap (D.sideDart i) ▸ D.glued_swap _ hg) (D.sideDart_notMem i)
    · exact h
  choose pair hpair using hswap
  have hne : ∀ i, (D.sideDart i).1 ≠ (D.sideDart i).2 := fun i h => by
    obtain ⟨t, ht, x, hx, h3, -⟩ := (D.dart_iff _).2 (.inr ⟨i, rfl⟩)
    rw [hx, h] at h3
    simp at h3
    exact absurd (Finset.card_le_two.trans_lt' h3.ge) (lt_irrefl _)
  have hcov : ∀ x ∈ X, ∃ t ∈ hF.triangles, x ∈ convexHull ℝ (t : Set V) := fun x hx => by
    rw [← hF.iUnion_triangles] at hx
    simpa using hx
  let sect : V → ℝ × ℝ := fun x => if h : x ∈ X then D.emb (hcov x h).choose x else 0
  have hsect : ∀ x (h : x ∈ X), ∃ t ∈ hF.triangles,
      x ∈ convexHull ℝ (t : Set V) ∧ sect x = D.emb t x := fun x h =>
    ⟨_, (hcov x h).choose_spec.1, (hcov x h).choose_spec.2, dif_pos h⟩
  have step : ∀ {t t' : Finset V}, t ∈ hF.triangles → t' ∈ hF.triangles → ∀ {u v : V},
      u ≠ v → u ∈ t → v ∈ t → u ∈ t' → v ∈ t' → ∀ {x}, x ∈ segment ℝ u v →
      EqvGen (PairRel pair) (D.emb t x) (D.emb t' x) := by
    intro t t' ht ht' u v huv hut hvt hut' hvt' x hx
    wlog hd : (u, v) ∈ positiveDarts c t generalizing u v
    · exact this huv.symm hvt hut hvt' hut' (segment_symm ℝ u v ▸ hx)
        ((hF.exists_dart hc ht hut hvt huv).resolve_left hd)
    obtain ⟨s, hs, hne', hsw⟩ := hF.exists_swap hc ht hd
    have hmem : u ∈ s ∧ v ∈ s := by
      obtain ⟨y, rfl, -, -⟩ := hsw
      simp
    obtain rfl | rfl := hF.eq_or_eq ht hs ht' hne' huv ⟨hut, hvt⟩ hmem ⟨hut', hvt'⟩
    · exact .refl _
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rcases (D.dart_iff _).1 ⟨t, ht, hd⟩ with hg | ⟨i, hi⟩
    · rw [D.emb_glued t ht _ hs (u, v) hd hsw hg r hr]
      exact .refl _
    · refine .rel _ _ ⟨i, r, hr, ?_, ?_⟩
      · have := D.emb_side i t ht (hi ▸ hd) r hr
        rwa [hi] at this
      · have := D.emb_side (pair i) _ hs (by rw [hpair, hi]; exact hsw) (1 - r)
          ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rw [hpair, hi] at this
        rw [← this, Prod.fst_swap, Prod.snd_swap, AffineMap.lineMap_apply_one_sub]
  have hrel : ∀ {t t' : Finset V}, t ∈ hF.triangles → t' ∈ hF.triangles → ∀ {x},
      x ∈ convexHull ℝ (t : Set V) → x ∈ convexHull ℝ (t' : Set V) →
      EqvGen (PairRel pair) (D.emb t x) (D.emb t' x) := by
    intro t t' ht ht' x hxt hxt'
    have hx := hF.meet t (hF.mem_triangles.1 ht).1 t' (hF.mem_triangles.1 ht').1 ⟨hxt, hxt'⟩
    rw [← Finset.coe_inter] at hx
    by_cases htt : t = t'
    · rw [htt]; exact .refl _
    have hle : (t ∩ t').card ≤ 2 := by
      by_contra h
      refine htt (Finset.eq_of_subset_of_card_le ?_
        (by rw [(hF.mem_triangles.1 ht).2, (hF.mem_triangles.1 ht').2]))
      rw [← Finset.inter_eq_left]
      exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [(hF.mem_triangles.1 ht).2]; omega)
    have hpos : (t ∩ t').Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hx⟩
    rcases (show (t ∩ t').card = 1 ∨ (t ∩ t').card = 2 by have := hpos.card_pos; omega) with h | h
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h
      rw [hw, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
      subst hx
      obtain ⟨hwt, hwt'⟩ := Finset.mem_inter.1 (hw.symm ▸ Finset.mem_singleton_self x)
      have := hF.star_connected ht hwt ht' hwt'
      clear hxt' hw hwt' h hpos hle htt ht'
      induction this with
      | refl => exact .refl _
      | @tail p q _ hadj ih =>
        obtain ⟨hp, hq, e, he, hxe, hep, heq⟩ := hadj
        simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard] at he
        obtain ⟨-, -, -, he2⟩ := he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hep heq
        have hxseg : x ∈ segment ℝ a b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          exacts [left_mem_segment ℝ x b, right_mem_segment ℝ a x]
        exact .trans _ _ _ ih (step hp hq hab hep.1 hep.2 heq.1 heq.2 hxseg)
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
      rw [he, Finset.coe_pair, convexHull_pair] at hx
      obtain ⟨ha, ha'⟩ := Finset.mem_inter.1 (show a ∈ t ∩ t' by simp [he])
      obtain ⟨hb, hb'⟩ := Finset.mem_inter.1 (show b ∈ t ∩ t' by simp [he])
      exact step ht ht' hab ha hb ha' hb' hx
  refine ⟨{
    pair := pair
    map := D.map
    sect := sect
    pair_pair := fun i => D.injective_sideDart (by rw [hpair, hpair, Prod.swap_swap])
    pair_ne := fun i h => hne i (by
      have := hpair i
      rw [h] at this
      exact congrArg Prod.fst this)
    continuousOn_map := D.continuousOn_map
    mapsTo_map := fun z hz => by
      obtain ⟨t, ht, hm, -⟩ := D.exists_emb z hz
      exact hF.hull_subset (hF.mem_triangles.1 ht).1 hm
    mapsTo_sect := fun x hx => by
      obtain ⟨t, ht, hm, he⟩ := hsect x hx
      rw [he, mem_closedBall_zero_iff]
      exact D.emb_mem t ht x hm
    map_sect := fun x hx => by
      obtain ⟨t, ht, hm, he⟩ := hsect x hx
      rw [he, D.map_emb t ht x hm]
    map_side := fun i s hs => by
      rw [D.map_side hseg i hs, D.map_side hseg (pair i) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        hpair, Prod.fst_swap, Prod.snd_swap, AffineMap.lineMap_apply_one_sub]
    eqvGen_of_map_eq := fun z hz w hw h => by
      obtain ⟨t, ht, hm, he⟩ := D.exists_emb z hz
      obtain ⟨t', ht', hm', he'⟩ := D.exists_emb w hw
      rw [← he, ← he', ← h]
      exact hrel ht ht' hm (h ▸ hm')
    hasPiecesOn_map := D.hasPiecesOn_map.mono (Nat.le_mul_of_pos_left _ hk)
    hasPiecesOn_sect := ?_ }⟩
  refine (hasPiecesOn_of_cover (ι := hF.triangles) (fun t => D.emb t.1)
    (fun t => convexHull ℝ (t.1 : Set V)) (fun t => D.hasPiecesOn_emb _ t.2) fun x hx => ?_).mono
      (by simp)
  obtain ⟨t, ht, hm, he⟩ := hsect x hx
  exact ⟨⟨t, ht⟩, hm, he⟩

end IsTorusComplex

/-- The pieces of the chart of a complex of `k` triangles are in a short tower. -/
theorem chartBound_le_tower {k n : ℕ} (hkn : k ≤ n) :
    chartBound (stepBound ^ (k + 2) * (k * (2 * stepBound ^ 5) ^ k)) ≤
      iteratedExp 8 (n + 10) := by
  have hs : stepBound ≤ 2 ^ 40 := by norm_num [stepBound, coneBound]
  calc chartBound (stepBound ^ (k + 2) * (k * (2 * stepBound ^ 5) ^ k))
      ≤ 64 * ((2 ^ 40) ^ (k + 2) * (2 ^ k * (2 * (2 ^ 40) ^ 5) ^ k) * 2 ^ 40) := by
        unfold chartBound
        gcongr
        exact Nat.lt_two_pow_self.le
    _ = 2 ^ (242 * k + 126) := by
        rw [show (64 : ℕ) = 2 ^ 6 from rfl]
        simp only [← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ 2 ^ (n + 10) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : k < 2 ^ n := hkn.trans_lt Nat.lt_two_pow_self
        have h2 : (2 : ℕ) ^ (n + 10) = 1024 * 2 ^ n := by rw [pow_add]; ring
        omega
    _ = iteratedExp 2 (n + 10) := by simp [iteratedExp_succ, iteratedExp_zero]
    _ ≤ _ := iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **Charts of triangulated tori.**  A complex of simplices of at most four vertices in a
finite-dimensional space whose space is a torus has flat coordinates with boundedly many pieces. -/
theorem exists_torusChart [FiniteDimensional ℝ V] {X : Set V} {F : Finset (Finset V)}
    (hF : ∀ s ∈ F, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → V) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ F)
    (hmeet : ∀ s ∈ F, ∀ u ∈ F, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
      convexHull ℝ ((s : Set V) ∩ u))
    (hX : X = ⋃ s ∈ F, convexHull ℝ (s : Set V)) (hom : Nonempty (X ≃ₜ Circle × Circle)) :
    ∃ c d, IsTorusChart (iteratedExp 8 (F.card + 10)) X c d := by
  have h : IsTorusComplex F X := ⟨hF, hmeet, hX, hom⟩
  obtain ⟨c₀, hc₀⟩ := h.exists_cover
  obtain ⟨D⟩ := h.exists_pairedDisc hc₀
  obtain ⟨e, d, h1, h2, h3, h4, h5, h6⟩ := D.exists_chart hc₀
  have hbd := chartBound_le_tower (n := F.card)
    (show h.triangles.card ≤ F.card from Finset.card_filter_le _ _)
  exact ⟨e, d, h1, h2, h3, h4.mono hbd, h5.mono hbd, h6⟩

/-- **Charts of polyhedral tori in space.** -/
theorem IsPolyhedronWith.exists_torusChart {t : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsPolyhedronWith t T) (hom : Nonempty (T ≃ₜ Circle × Circle)) :
    ∃ c d, IsTorusChart (iteratedExp 10 (t + 10)) T c d := by
  classical
  obtain ⟨F, hcard, hF, hmeet, hun, -⟩ := hT.exists_complex_affine
    ((hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) T).congr
      fun x _ => rfl) continuousOn_const
  obtain ⟨c, d, h⟩ := Tower.exists_torusChart (fun s hs =>
    ⟨(hF s hs).1, (hF s hs).2.1, (hF s hs).2.2.1, (hF s hs).2.2.2.1⟩) hmeet hun hom
  have hle : iteratedExp 8 (F.card + 10) ≤ iteratedExp 10 (t + 10) := by
    rw [show (10 : ℕ) = 8 + 2 from rfl, iteratedExp_add]
    refine iteratedExp_mono_right 8 ?_
    simp only [Module.finrank_self] at hcard
    show F.card + 10 ≤ iteratedExp 2 (t + (8 + 2))
    calc F.card + 10 ≤ (128 * t + 4) ^ 12 + 10 := by norm_num at hcard ⊢; omega
      _ ≤ (2 * (128 * t + 4)) ^ 12 := by
        rw [mul_pow]
        have := Nat.one_le_pow 12 (128 * t + 4) (by omega)
        norm_num
        omega
      _ ≤ (2 ^ (t + 17)) ^ 12 := by
        refine Nat.pow_le_pow_left ?_ 12
        have := Nat.lt_two_pow_self (n := t)
        rw [pow_add]; omega
      _ = 2 ^ (12 * (t + 17)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ 2 ^ (t + 10) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := Nat.lt_two_pow_self (n := t)
        rw [pow_add]; omega
      _ = _ := by simp [iteratedExp_succ, iteratedExp_zero]
  exact ⟨c, d, h.continuous, h.range_eq, h.eq_iff, h.piecesMap.mono hle, h.piecesSection.mono hle,
    h.section_spec⟩

end LowDimensionalTopology.Tower
