import Canon.Other.Proofs.Lemmas.Manifold.PL.AffineWalls
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The two sides of a cycle of triangles in space

A finite set of triangles in space in which every edge lies in an even number of them has two
sides: there is a parity on space that is constant on connected sets off the triangles, changes
across each of them and vanishes along the rays that miss them. It counts the cones on the
triangles from a general point.

## Main result

* `Canon.exists_parity_of_even_degree`
-/

open Set Filter Module
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The barycentric coordinates of a tetrahedron in space as affine functions. -/
theorem exists_affine_coords (hdim : finrank ℝ E = 3) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h4 : s.card = 4) :
    ∃ c : E → E →ᴬ[ℝ] ℝ, (∀ u ∈ s, c u u = 1) ∧ (∀ u ∈ s, ∀ y ∈ s, y ≠ u → c u y = 0) ∧
      (∀ x, ∑ u ∈ s, c u x = 1) ∧ ∀ x, ∑ u ∈ s, c u x • u = x := by
  classical
  choose c hc using fun u : E => exists_affine_interpolation (F := ℝ) hs
    fun y => if y = u then (1 : ℝ) else 0
  refine ⟨c, fun u hu => by simp [hc u u hu], fun u _ y hy hne => by simp [hc u y hy, hne], ?_⟩
  have htop : affineSpan ℝ (range ((↑) : s → E)) = ⊤ :=
    hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [h4, hdim])
  have key : ∀ x, ∃ w : E → ℝ, ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x ∧
      ∀ u ∈ s, c u x = w u := by
    intro x
    obtain ⟨w, hw, hwx⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (show x ∈ affineSpan ℝ (range ((↑) : s → E)) by rw [htop]; trivial)
    let w' : E → ℝ := fun y => if hy : y ∈ s then w ⟨y, hy⟩ else 0
    have h1 : ∑ y ∈ s, w' y = 1 := by
      rw [← hw, ← Finset.sum_coe_sort s w']
      simp [w']
    have h2 : ∑ y ∈ s, w' y • y = x := by
      rw [hwx, Finset.univ.affineCombination_eq_linear_combination _ _ hw,
        ← Finset.sum_coe_sort s fun y => w' y • y]
      simp [w']
    refine ⟨w', h1, h2, fun u hu => ?_⟩
    rw [← h2, affine_sum_smul (c u) h1, Finset.sum_congr rfl fun y hy => by rw [hc u y hy]]
    simp [hu]
  constructor <;> intro x <;> obtain ⟨w, h1, h2, h3⟩ := key x
  · rw [Finset.sum_congr rfl h3, h1]
  · rw [Finset.sum_congr rfl fun u hu => by rw [h3 u hu], h2]

omit [FiniteDimensional ℝ E] in
/-- A point of the open face on a point and a set lies between the point and the open face on the
set. -/
theorem exists_mem_openFace_of_insert [DecidableEq E] {v : E} {e : Finset E} (hv : v ∉ e)
    (he : e.Nonempty) {x : E} (hx : x ∈ openFace (insert v e)) :
    ∃ (a : ℝ) (q : E), q ∈ openFace e ∧ a < 1 ∧ x = a • v + (1 - a) • q := by
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  rw [Finset.sum_insert hv] at hw1 hwx
  have hpos : 0 < ∑ y ∈ e, w y :=
    Finset.sum_pos (fun y hy => hw y (Finset.mem_insert_of_mem hy)) he
  refine ⟨w v, ∑ y ∈ e, ((1 - w v)⁻¹ * w y) • y,
    ⟨fun y => (1 - w v)⁻¹ * w y, fun y hy => ?_, ?_, rfl⟩, by linarith, ?_⟩
  · exact mul_pos (inv_pos.2 (by linarith)) (hw y (Finset.mem_insert_of_mem hy))
  · rw [← Finset.mul_sum, show ∑ y ∈ e, w y = 1 - w v by linarith]
    exact inv_mul_cancel₀ (by linarith)
  · rw [Finset.smul_sum, Finset.sum_congr rfl fun y _ => by
      rw [smul_smul, mul_inv_cancel_left₀ (show (1 : ℝ) - w v ≠ 0 by linarith)]]
    exact hwx.symm

variable [DecidableEq E]

/-- A point off the planes of finitely many triangles and off the spans of the pairs of their
edges that do not span space. -/
private theorem exists_general_apex {T : Finset (Finset E)} (h3 : ∀ t ∈ T, t.card = 3)
    (hdim : finrank ℝ E = 3) (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → E)) :
    ∃ v : E, (∀ t ∈ T, v ∉ affineSpan ℝ (t : Set E)) ∧ ∀ t ∈ T, ∀ t' ∈ T, ∀ e ⊆ t, ∀ e' ⊆ t',
      affineSpan ℝ ((e ∪ e' : Finset E) : Set E) ≠ ⊤ →
        v ∉ affineSpan ℝ ((e ∪ e' : Finset E) : Set E) := by
  classical
  let P := (T ×ˢ T).biUnion fun p => (p.1.powerset ×ˢ p.2.powerset).image fun q => q.1 ∪ q.2
  let B := (T ∪ P).filter fun r : Finset E => affineSpan ℝ (r : Set E) ≠ ⊤
  suffices h : ∀ A ⊆ B, ∀ O : Set E, IsOpen O → O.Nonempty →
      ∃ v ∈ O, ∀ r ∈ A, v ∉ affineSpan ℝ (r : Set E) by
    obtain ⟨v, -, hv⟩ := h B subset_rfl univ isOpen_univ ⟨0, trivial⟩
    refine ⟨v, fun t ht => hv t (Finset.mem_filter.2 ⟨Finset.mem_union_left _ ht, fun htop => ?_⟩),
      fun t ht t' ht' e he e' he' hne => hv _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨(t, t'), Finset.mem_product.2 ⟨ht, ht'⟩, Finset.mem_image.2
          ⟨(e, e'), Finset.mem_product.2 ⟨Finset.mem_powerset.2 he,
            Finset.mem_powerset.2 he'⟩, rfl⟩⟩), hne⟩)⟩
    have := (hind t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.1
      (by rw [Subtype.range_coe]; exact htop)
    simp [h3 t ht, hdim] at this
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ O _ hne => hne.imp fun x hx => ⟨hx, by simp⟩
  | @insert r A _ ih =>
    intro hA O hO hne
    rw [Finset.insert_subset_iff] at hA
    have hne' : (O \ (affineSpan ℝ (r : Set E) : Set E)).Nonempty := by
      refine sdiff_nonempty.2 fun hsub => (Finset.mem_filter.1 hA.1).2 (top_unique ?_)
      rw [← hO.affineSpan_eq_top hne]
      exact affineSpan_le.2 hsub
    obtain ⟨x, hx, hxA⟩ := ih hA.2 _
      (hO.sdiff (AffineSubspace.closed_of_finiteDimensional _)) hne'
    exact ⟨x, hx.1, by simpa using And.intro hx.2 hxA⟩

/-- **The parity of a cycle.** Triangles in space whose edges do not cross and each lie in an even
number of them have a parity of sides: it is constant on connected sets off them, differs on the
two sides of each at points of no other, and vanishes along every ray that misses them. -/
theorem exists_parity_of_even_degree (hdim : finrank ℝ E = 3) {T : Finset (Finset E)}
    (h3 : ∀ t ∈ T, t.card = 3) (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → E))
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, ∀ e ⊆ t, ∀ e' ⊆ t', e.card = 2 → e'.card = 2 →
      (openFace e ∩ openFace e').Nonempty → e = e')
    (heven : ∀ e : Finset E, e.card = 2 → Even (T.filter (e ⊆ ·)).card) :
    ∃ σ : E → ZMod 2,
      (∀ B : Set E, IsPreconnected B → (∀ t ∈ T, Disjoint B (convexHull ℝ (t : Set E))) →
        ∀ x ∈ B, ∀ y ∈ B, σ x = σ y) ∧
      (∀ t ∈ T, ∀ p ∈ openFace t, (∀ t' ∈ T, t' ≠ t → p ∉ convexHull ℝ (t' : Set E)) →
        ∀ w ∉ vectorSpan ℝ (t : Set E),
          ∀ᶠ ε : ℝ in 𝓝[>] 0, σ (p + ε • w) + σ (p - ε • w) = 1) ∧
      ∀ x u : E, u ≠ 0 → (∀ t ∈ T, ∀ ε : ℝ, 0 ≤ ε → x + ε • u ∉ convexHull ℝ (t : Set E)) →
        σ x = 0 := by
  classical
  obtain ⟨v, hvt, hvp⟩ := exists_general_apex h3 hdim hind
  have hvnot : ∀ t ∈ T, v ∉ t := fun t ht h => hvt t ht (mem_affineSpan ℝ h)
  have hcard : ∀ t ∈ T, (insert v t).card = 4 := fun t ht => by
    rw [Finset.card_insert_of_notMem (hvnot t ht), h3 t ht]
  have hindep : ∀ t ∈ T, AffineIndependent ℝ ((↑) : ↥(insert v t) → E) := by
    intro t ht
    refine AffineIndependent.affineIndependent_of_notMem_span
      (i := (⟨v, Finset.mem_insert_self v t⟩ : ↥(insert v t))) ?_ ?_
    · exact (hind t ht).comp_embedding
        ⟨fun y : {x : ↥(insert v t) // x ≠ ⟨v, Finset.mem_insert_self v t⟩} =>
          (⟨y.1.1, (Finset.mem_insert.1 y.1.2).resolve_left fun h => y.2 (Subtype.ext h)⟩ : t),
          fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))⟩
    · refine fun hmem => hvt t ht (affineSpan_mono ℝ ?_ hmem)
      rintro _ ⟨y, hy, rfl⟩
      exact (Finset.mem_insert.1 y.2).resolve_left fun h => hy (Subtype.ext h)
  have : ∀ t : Finset E, ∃ c : E → E →ᴬ[ℝ] ℝ, t ∈ T →
      (∀ u ∈ insert v t, c u u = 1) ∧
      (∀ u ∈ insert v t, ∀ y ∈ insert v t, y ≠ u → c u y = 0) ∧
      (∀ x, ∑ u ∈ insert v t, c u x = 1) ∧ ∀ x, ∑ u ∈ insert v t, c u x • u = x := fun t => by
    by_cases ht : t ∈ T
    · exact (exists_affine_coords hdim (hindep t ht) (hcard t ht)).imp fun c hc _ => hc
    · exact ⟨fun _ => ContinuousAffineMap.const ℝ E 0, fun h => absurd h ht⟩
  choose c hc using this
  -- the coordinates and the count of cones
  let I := T.sigma fun t => insert v t
  let f : ((_ : Finset E) × E) → E →ᴬ[ℝ] ℝ := fun i => c i.1 i.2
  have hI : ∀ {t u}, t ∈ T → u ∈ insert v t → (⟨t, u⟩ : (_ : Finset E) × E) ∈ I :=
    fun ht hu => Finset.mem_sigma.2 ⟨ht, hu⟩
  have hf0 : ∀ i ∈ I, ∃ x, f i x ≠ 0 := fun i hi => by
    obtain ⟨ht, hu⟩ := Finset.mem_sigma.1 hi
    exact ⟨i.2, by simp [f, (hc _ ht).1 _ hu]⟩
  let S : E → ZMod 2 := fun x => ∑ t ∈ T, if ∀ u ∈ insert v t, 0 < c t u x then 1 else 0
  let U : Set E := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hUc : IsClosed U := T.finite_toSet.isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hS : ∀ x, (∀ i ∈ I, f i x ≠ 0) → ∀ᶠ y in 𝓝 x, S y = S x := by
    intro x hx
    have : ∀ t ∈ T, ∀ u ∈ insert v t, ∀ᶠ y in 𝓝 x, (0 < c t u y ↔ 0 < c t u x) := by
      intro t ht u hu
      rcases (hx _ (hI ht hu)).lt_or_gt with hlt | hgt
      · filter_upwards [(c t u).continuous.tendsto x |>.eventually_lt_const hlt] with y hy
        exact iff_of_false hy.not_gt hlt.not_gt
      · filter_upwards [(c t u).continuous.tendsto x |>.eventually_const_lt hgt] with y hy
        exact iff_of_true hy hgt
    filter_upwards [T.eventually_all.2 fun t ht => (insert v t).eventually_all.2 (this t ht)]
      with y hy
    exact Finset.sum_congr rfl fun t ht =>
      if_congr (forall₂_congr fun u hu => hy t ht u hu) rfl rfl
  -- the cones met on one side only
  let X : E → Finset (Finset E) := fun x => T.filter fun t =>
    ∃ u ∈ insert v t, c t u x = 0 ∧ ∀ y ∈ insert v t, y ≠ u → 0 < c t y x
  have hsum : ∀ x d, (∀ i ∈ I, ∀ j ∈ I, f i x = 0 → f j x = 0 → ∀ y, f i y = 0 ↔ f j y = 0) →
      (∀ i ∈ I, f i x = 0 → f i (x + d) ≠ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, S (x + ε • d) + S (x - ε • d) = (X x).card := by
    intro x d hsame hd
    have hone : ∀ t ∈ T, ∀ k ∈ insert v t, ∀ l ∈ insert v t, c t k x = 0 → c t l x = 0 → k = l :=
      fun t ht k hk l hl hk0 hl0 => by_contra fun hne => by
        have := (hsame _ (hI ht hk) _ (hI ht hl) hk0 hl0 l).1
          ((hc t ht).2.1 k hk l hl (Ne.symm hne))
        simp [f, (hc t ht).1 l hl] at this
    filter_upwards [T.eventually_all.2 fun t ht => eventually_indicator_add_indicator (insert v t)
      (c t) (hone t ht) fun k hk h => hd _ (hI ht hk) h] with ε hε
    simp only [S, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hε, Finset.sum_boole]
  have hplaneCone : ∀ t ∈ T, ∀ u ∈ t, ∀ x, c t u x = 0 →
      (∀ y ∈ insert v t, y ≠ u → 0 < c t y x) → x ∈ openFace (insert v (t.erase u)) := by
    intro t ht u hu x hu0 hpos
    have huv : u ≠ v := fun h => hvnot t ht (by rwa [h] at hu)
    refine ⟨fun y => c t y x, fun y hy => ?_, ?_, ?_⟩
    · rw [Finset.mem_insert, Finset.mem_erase] at hy
      rcases hy with rfl | ⟨hne, hy⟩
      · exact hpos _ (Finset.mem_insert_self _ _) huv.symm
      · exact hpos y (Finset.mem_insert_of_mem hy) hne
    all_goals rw [← Finset.erase_insert_of_ne huv.symm]
    · rw [Finset.sum_erase (f := fun y => c t y x) _ hu0, (hc t ht).2.2.1 x]
    · rw [Finset.sum_erase (f := fun y => c t y x • y) _ (by rw [hu0, zero_smul]),
        (hc t ht).2.2.2 x]
  have hhull : ∀ t ∈ T, ∀ x, c t v x = 0 → (∀ y ∈ t, 0 ≤ c t y x) →
      x ∈ convexHull ℝ (t : Set E) := fun t ht x hv0 hpos =>
    Finset.mem_convexHull'.2 ⟨fun y => c t y x, hpos,
      by simpa [Finset.sum_insert (hvnot t ht), hv0] using (hc t ht).2.2.1 x,
      by simpa [Finset.sum_insert (hvnot t ht), hv0] using (hc t ht).2.2.2 x⟩
  have hX : ∀ x ∉ U, (∀ i ∈ I, ∀ j ∈ I, f i x = 0 → f j x = 0 → ∀ y, f i y = 0 ↔ f j y = 0) →
      ((X x).card : ZMod 2) = 0 := by
    intro x hxU hsame
    rcases (X x).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
    · simp [h]
    have hwall : ∀ t ∈ X x, ∃ u ∈ t, x ∈ openFace (insert v (t.erase u)) ∧ c t u x = 0 := by
      intro t htX
      obtain ⟨ht, u, hu, hu0, hpos⟩ := Finset.mem_filter.1 htX
      rcases Finset.mem_insert.1 hu with rfl | hut
      · exact absurd (mem_iUnion₂.2 ⟨t, ht, hhull t ht x hu0 fun y hy =>
          (hpos y (Finset.mem_insert_of_mem hy) fun h => hvnot t ht (by rwa [h] at hy)).le⟩) hxU
      · exact ⟨u, hut, hplaneCone t ht u hut x hu0 hpos, hu0⟩
    obtain ⟨u₀, hu₀, hx₀, hz₀⟩ := hwall t₀ ht₀
    have htT : t₀ ∈ T := (Finset.mem_filter.1 ht₀).1
    have hc₀ : (t₀.erase u₀).card = 2 := by rw [Finset.card_erase_of_mem hu₀, h3 t₀ htT]
    have hedge : ∀ t ∈ X x, ∀ u ∈ t, x ∈ openFace (insert v (t.erase u)) → c t u x = 0 →
        t.erase u = t₀.erase u₀ := by
      intro t htX u hu hx hz
      have ht : t ∈ T := (Finset.mem_filter.1 htX).1
      have hc₁ : (t.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, h3 t ht]
      obtain ⟨a, q, hq, ha, he⟩ := exists_mem_openFace_of_insert
        (fun h => hvnot t ht (Finset.mem_of_mem_erase h)) (Finset.card_pos.1 (by omega)) hx
      obtain ⟨b, q', hq', hb, he'⟩ := exists_mem_openFace_of_insert
        (fun h => hvnot t₀ htT (Finset.mem_of_mem_erase h)) (Finset.card_pos.1 (by omega)) hx₀
      by_cases hqq : q = q'
      · exact hdisj t ht t₀ htT _ (Finset.erase_subset _ _) _ (Finset.erase_subset _ _) hc₁ hc₀
          ⟨q, hq, hqq ▸ hq'⟩
      exfalso
      have hab : a ≠ b := by
        rintro rfl
        rw [he] at he'
        exact hqq (smul_right_injective E (show (1 : ℝ) - a ≠ 0 by linarith)
          (add_left_cancel (G := E) he'))
      set P := t.erase u ∪ t₀.erase u₀
      have hzP : ∀ y ∈ P, c t u y = 0 := fun y hy => by
        rcases Finset.mem_union.1 hy with hy | hy
        · exact (hc t ht).2.1 u (Finset.mem_insert_of_mem hu) y
            (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
        · exact (hsame _ (hI ht (Finset.mem_insert_of_mem hu)) _
            (hI htT (Finset.mem_insert_of_mem hu₀)) hz hz₀ y).2
            ((hc t₀ htT).2.1 u₀ (Finset.mem_insert_of_mem hu₀) y
              (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy))
      have hproper : affineSpan ℝ (P : Set E) ≠ ⊤ := fun htop => by
        have heq := AffineMap.ext_on htop
          (f := (c t u).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) fun y hy => hzP y hy
        have := congrArg (fun g => g u) heq
        simp [(hc t ht).1 u (Finset.mem_insert_of_mem hu)] at this
      have hmem : ∀ r : Finset E, r ⊆ P → ∀ z ∈ openFace r, z ∈ affineSpan ℝ (P : Set E) :=
        fun r hr z hz' => affineSpan_mono ℝ (Finset.coe_subset.2 hr)
          (convexHull_subset_affineSpan _ (openFace_subset_convexHull r hz'))
      refine hvp t ht t₀ htT _ (Finset.erase_subset _ _) _ (Finset.erase_subset _ _) hproper ?_
      have hne := sub_ne_zero.2 hab
      have hv : AffineMap.lineMap q q' ((1 - b) / (a - b)) = v := by
        have h' : (a - b) • v = (1 - b) • q' - (1 - a) • q := by
          linear_combination (norm := module) he.symm.trans he'
        rw [AffineMap.lineMap_apply_module, ← sub_eq_zero]
        have h'' : (a - b) • ((1 - (1 - b) / (a - b)) • q + ((1 - b) / (a - b)) • q' - v) = 0 := by
          rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_div_cancel₀ _ hne, mul_one,
            h']
          module
        exact (smul_eq_zero.1 h'').resolve_left hne
      rw [← hv]
      exact AffineMap.lineMap_mem _ (hmem _ Finset.subset_union_left q hq)
        (hmem _ Finset.subset_union_right q' hq')
    have heq : X x = T.filter (t₀.erase u₀ ⊆ ·) := by
      refine Finset.Subset.antisymm (fun t htX => ?_) fun t ht' => ?_
      · obtain ⟨u, hu, hx, hz⟩ := hwall t htX
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 htX).1,
          hedge t htX u hu hx hz ▸ Finset.erase_subset _ _⟩
      · obtain ⟨ht, hsub⟩ := Finset.mem_filter.1 ht'
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show (t \ t₀.erase u₀).card = 1 by
          rw [Finset.card_sdiff_of_subset hsub, h3 t ht, hc₀])
        obtain ⟨hut, hue⟩ := Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self u :
          u ∈ t \ t₀.erase u₀)
        obtain ⟨w, hw, hw1, hwx⟩ := hx₀
        let w' : E → ℝ := fun y => if y = u then 0 else w y
        have hins : insert v t = insert u (insert v (t₀.erase u₀)) := by
          rw [Finset.insert_comm, Finset.insert_eq u, ← hu, Finset.sdiff_union_of_subset hsub]
        have hun : u ∉ insert v (t₀.erase u₀) := by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hvnot t ht (by rwa [h] at hut), hue⟩
        have hw' : ∀ y ∈ insert v (t₀.erase u₀), w' y = w y := fun y hy =>
          if_neg fun h => hun (by rwa [h] at hy)
        have h1 : ∑ y ∈ insert v t, w' y = 1 := by
          rw [hins, Finset.sum_insert hun, Finset.sum_congr rfl hw', hw1]
          simp [w']
        have h2 : ∑ y ∈ insert v t, w' y • y = x := by
          rw [hins, Finset.sum_insert hun,
            Finset.sum_congr rfl fun y hy => by rw [hw' y hy], hwx]
          simp [w']
        have hcw : ∀ y ∈ insert v t, c t y x = w' y := weights_unique (hindep t ht)
          (by rw [(hc t ht).2.2.1, h1]) (by rw [(hc t ht).2.2.2, h2])
        refine Finset.mem_filter.2 ⟨ht, u, Finset.mem_insert_of_mem hut, ?_, fun y hy hne => ?_⟩
        · rw [hcw u (Finset.mem_insert_of_mem hut)]
          exact if_pos rfl
        · have hy' : y ∈ insert v (t₀.erase u₀) :=
            (Finset.mem_insert.1 (hins ▸ hy : y ∈ insert u _)).resolve_left hne
          rw [hcw y hy, hw' y hy']
          exact hw y hy'
    rw [heq]
    exact ZMod.natCast_eq_zero_iff_even.2 (heven _ hc₀)
  obtain ⟨σ, hσ, hσS⟩ := exists_extension_of_crossing I f hf0 hUc S hS fun x hx d hsame hd =>
    (hsum x d hsame hd).mono fun ε hε => by
      rwa [hX x hx hsame, add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hε
  refine ⟨σ, fun B hB hd => hσ B hB (disjoint_iUnion₂_right.2 hd), ?_, ?_⟩
  · intro t ht p hp hothers w hw
    set ℓ := c t v
    have hℓ : ∀ y ∈ t, ℓ y = 0 := fun y hy => (hc t ht).2.1 v (Finset.mem_insert_self _ _) y
      (Finset.mem_insert_of_mem hy) fun h => hvnot t ht (by rwa [h] at hy)
    have hℓspan : ∀ y ∈ affineSpan ℝ (t : Set E), ℓ y = 0 := fun y hy => by
      simpa using AffineMap.eqOn_affineSpan (f := ℓ.toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ))
        (fun z hz => by simpa using hℓ z hz) hy
    have hspan : ∀ y, ℓ y = 0 → y ∈ affineSpan ℝ (t : Set E) := fun y hy => by
      have h1 : ∑ u : t, c t u y = 1 := by
        rw [Finset.sum_coe_sort t fun u => c t u y]
        simpa [Finset.sum_insert (hvnot t ht), ℓ, hy] using (hc t ht).2.2.1 y
      have h2 : y = ∑ u : t, c t u y • (u : E) := by
        rw [Finset.sum_coe_sort t fun u => c t u y • u]
        simpa [Finset.sum_insert (hvnot t ht), ℓ, hy] using ((hc t ht).2.2.2 y).symm
      rw [h2, ← Finset.univ.affineCombination_eq_linear_combination _ _ h1]
      simpa using affineCombination_mem_affineSpan h1 ((↑) : t → E)
    have hpspan : p ∈ affineSpan ℝ (t : Set E) :=
      convexHull_subset_affineSpan _ (openFace_subset_convexHull t hp)
    have hℓw : ℓ (p + w) ≠ 0 := fun h0 => hw (by
      simpa [direction_affineSpan] using AffineSubspace.vsub_mem_direction (hspan _ h0) hpspan)
    obtain ⟨δ, hδ, hδU, hδpos⟩ : ∃ δ > 0, (∀ t' ∈ T, t' ≠ t →
        Disjoint (Metric.ball p δ) (convexHull ℝ (t' : Set E))) ∧
        ∀ y ∈ t, ∀ z ∈ Metric.ball p δ, 0 < c t y z := by
      obtain ⟨w', hw', hw1, hwp⟩ := hp
      have hpos : ∀ y ∈ t, 0 < c t y p := fun y hy => by
        have hy' : ∀ z ∈ t, c t y z = if z = y then 1 else 0 := fun z hz => by
          split_ifs with h
          · subst h; exact (hc t ht).1 _ (Finset.mem_insert_of_mem hy)
          · exact (hc t ht).2.1 y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) h
        rw [← hwp, affine_sum_smul _ hw1, Finset.sum_congr rfl fun z hz => by rw [hy' z hz]]
        simpa [hy] using hw' y hy
      have hfree : ∀ᶠ z in 𝓝 p, ∀ t' ∈ T, t' ≠ t → z ∉ convexHull ℝ (t' : Set E) := by
        refine T.eventually_all.2 fun t' ht' => ?_
        by_cases hne : t' = t
        · exact Eventually.of_forall fun z h => absurd hne h
        · exact ((t'.finite_toSet.isCompact_convexHull
            (𝕜 := ℝ)).isClosed.isOpen_compl.eventually_mem
            (hothers t' ht' hne)).mono fun z hz _ => hz
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hfree.and (t.eventually_all.2
        fun y hy => (c t y).continuous.tendsto p |>.eventually_const_lt (hpos y hy)))
      exact ⟨δ, hδ, fun t' ht' hne => disjoint_left.2 fun y hy => (h y hy).1 t' ht' hne,
        fun y hy z hz => (h z hz).2 y hy⟩
    -- a point of the plane in no other wall
    let D := vectorSpan ℝ (t : Set E)
    have hD : ∀ d : D, p + (d : E) ∈ affineSpan ℝ (t : Set E) := fun d => by
      have := AffineSubspace.vadd_mem_of_mem_direction
        (show (d : E) ∈ (affineSpan ℝ (t : Set E)).direction by
          rw [direction_affineSpan]; exact d.2) hpspan
      rwa [vadd_eq_add, add_comm] at this
    let others := I.filter fun i => ∃ d : D, f i (p + d) ≠ 0
    obtain ⟨d, hdball, hdo⟩ := exists_forall_apply_ne_zero others
      (fun i => (f i).comp (ContinuousAffineMap.const ℝ D p + D.subtypeL.toContinuousAffineMap))
      (O := {d : D | p + (d : E) ∈ Metric.ball p δ})
      (Metric.isOpen_ball.preimage (by fun_prop)) ⟨0, by simpa using hδ⟩
      fun i hi => (Finset.mem_filter.1 hi).2.imp fun d hd => by simpa using hd
    set p' := p + (d : E)
    have hp't : ℓ p' = 0 := hℓspan _ (hD d)
    have hplane : ∀ i ∈ I, f i p' = 0 → ∀ y, f i y = 0 ↔ ℓ y = 0 := by
      intro i hi h0 y
      have hzero : ∀ y, ℓ y = 0 → f i y = 0 := fun y hy => by
        by_contra hne
        have hyD : y - p ∈ D := by
          simpa [D, direction_affineSpan] using
            AffineSubspace.vsub_mem_direction (hspan y hy) hpspan
        have hother : i ∈ others := Finset.mem_filter.2 ⟨hi, ⟨y - p, hyD⟩, by simpa using hne⟩
        exact (by simpa [p'] using hdo i hother : f i p' ≠ 0) h0
      refine ⟨fun hy => by_contra fun hy' => ?_, hzero y⟩
      obtain ⟨x, hx⟩ := hf0 i hi
      -- a point of space differs from one of the plane by a multiple of `y - p'`
      have hline : ∀ (g : E →ᴬ[ℝ] ℝ) (a : ℝ),
          g (x + a • (y - p')) = g x + a * (g y - g p') := fun g a => by
        have h := affine_apply_add g p' (y - p')
        rw [add_sub_cancel] at h
        rw [affine_apply_add, map_smul, smul_eq_mul, h, add_sub_cancel_left]
      have hz := hzero (x + (-(ℓ x / ℓ y)) • (y - p'))
        (by rw [hline, hp't, sub_zero, neg_mul, div_mul_cancel₀ _ hy', add_neg_cancel])
      rw [hline, hy, h0, sub_zero, mul_zero, add_zero] at hz
      exact hx hz
    have hsame : ∀ i ∈ I, ∀ j ∈ I, f i p' = 0 → f j p' = 0 → ∀ y, f i y = 0 ↔ f j y = 0 :=
      fun i hi j hj h₁ h₂ y => (hplane i hi h₁ y).trans (hplane j hj h₂ y).symm
    have hw' : ℓ (p' + w) ≠ 0 := by
      rw [affine_apply_add, hp't]
      rw [affine_apply_add, hℓspan p hpspan] at hℓw
      exact hℓw
    have hd : ∀ i ∈ I, f i p' = 0 → f i (p' + w) ≠ 0 := fun i hi h₁ h₂ =>
      hw' ((hplane i hi h₁ _).1 h₂)
    have hXone : X p' = {t} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun t' ht' => ?_⟩
      · exact Finset.mem_filter.2 ⟨ht, v, Finset.mem_insert_self _ _, hp't, fun y hy hne =>
          hδpos y ((Finset.mem_insert.1 hy).resolve_left hne) p' hdball⟩
      · obtain ⟨htT, u, hu, hu0, hpos⟩ := Finset.mem_filter.1 ht'
        by_contra hne
        rcases eq_or_ne u v with rfl | huv
        · exact disjoint_left.1 (hδU t' htT hne) hdball (hhull t' htT p' hu0 fun y hy =>
            (hpos y (Finset.mem_insert_of_mem hy) fun h => hvnot t' htT (by rwa [h] at hy)).le)
        · have := (hplane _ (hI htT hu) hu0 v).1
            ((hc t' htT).2.1 u hu v (Finset.mem_insert_self _ _) huv.symm)
          simp [ℓ, (hc t ht).1 v (Finset.mem_insert_self _ _)] at this
    -- each half of the ball is free and has one value
    have hhalf : ∀ a : ℝ, a ≠ 0 → Disjoint (Metric.ball p δ ∩ {y | 0 < a * ℓ y}) U := by
      refine fun a _ => disjoint_left.2 fun y hy hyU => ?_
      obtain ⟨t', ht', hy'⟩ := mem_iUnion₂.1 hyU
      rcases eq_or_ne t' t with rfl | hne
      · simpa [hℓspan y (convexHull_subset_affineSpan _ hy')] using hy.2
      · exact disjoint_left.1 (hδU t' ht' hne) hy.1 hy'
    have hconvex : ∀ a : ℝ, Convex ℝ (Metric.ball p δ ∩ {y | 0 < a * ℓ y}) := fun a => by
      have := ((convex_Ioi (0 : ℝ)).linear_preimage (a • LinearMap.id)).affine_preimage
        ℓ.toAffineMap
      simpa [Set.preimage, Ioi] using (convex_ball p δ).inter this
    have hlin : ∀ (q : E) (a : ℝ), ℓ q = 0 → ℓ (q + a • w) = a * ℓ.contLinear w := fun q a hq => by
      have h : ∀ x, ℓ x = ℓ.contLinear x + ℓ 0 := fun x => congrFun ℓ.decomp x
      rw [h, map_add, map_smul, smul_eq_mul]
      linarith [h q]
    have hw0 : ℓ.contLinear w ≠ 0 := fun h0 => hℓw (by
      rw [← one_smul ℝ w, hlin p 1 (hℓspan p hpspan), one_mul, h0])
    have hnear : ∀ q ∈ Metric.ball p δ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
        q + ε • w ∈ Metric.ball p δ ∧ q + (-ε) • w ∈ Metric.ball p δ := fun q hq =>
      Filter.eventually_and.2
        ⟨((show Continuous fun ε : ℝ => q + ε • w by fun_prop).tendsto' 0 q (by simp)
            |>.eventually (Metric.isOpen_ball.mem_nhds hq)).filter_mono nhdsWithin_le_nhds,
          ((show Continuous fun ε : ℝ => q + (-ε) • w by fun_prop).tendsto' 0 q (by simp)
            |>.eventually (Metric.isOpen_ball.mem_nhds hq)).filter_mono nhdsWithin_le_nhds⟩
    have hgood : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ I,
        f i (p' + ε • w) ≠ 0 ∧ f i (p' + (-ε) • w) ≠ 0 := by
      refine I.eventually_all.2 fun i hi => ?_
      rcases eq_or_ne (f i p') 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [affine_apply_add_smul_eq, affine_apply_add_smul_eq, h0, sub_zero, zero_add, zero_add]
        exact ⟨mul_ne_zero hε.ne' (hd i hi h0), mul_ne_zero (neg_ne_zero.2 hε.ne') (hd i hi h0)⟩
      · exact Filter.eventually_and.2
          ⟨(((f i).continuous.comp (by fun_prop : Continuous fun ε : ℝ => p' + ε • w)).tendsto'
            0 (f i p') (by simp) |>.eventually_ne h0).filter_mono nhdsWithin_le_nhds,
          (((f i).continuous.comp (by fun_prop : Continuous fun ε : ℝ => p' + (-ε) • w)).tendsto'
            0 (f i p') (by simp) |>.eventually_ne h0).filter_mono nhdsWithin_le_nhds⟩
    obtain ⟨e, ⟨hSe, ⟨hep, hem⟩, heg⟩, he0⟩ := (((hsum p' w hsame hd).and
      ((hnear p' hdball).and hgood)).and self_mem_nhdsWithin).exists
    replace he0 : (0 : ℝ) < e := he0
    filter_upwards [hnear p (Metric.mem_ball_self hδ), self_mem_nhdsWithin]
      with ε ⟨hεp, hεm⟩ (hε0 : 0 < ε)
    have key : ∀ a b : ℝ, 0 < a * b → p + a • w ∈ Metric.ball p δ →
        p' + b • w ∈ Metric.ball p δ → (∀ i ∈ I, f i (p' + b • w) ≠ 0) →
        σ (p + a • w) = S (p' + b • w) := by
      intro a b hab ha hb hg
      have hk : a * ℓ.contLinear w ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hab.ne') hw0
      have hb' : p' + b • w ∈ Metric.ball p δ ∩ {y | 0 < a * ℓ.contLinear w * ℓ y} := ⟨hb, by
        show 0 < a * ℓ.contLinear w * ℓ (p' + b • w)
        rw [hlin p' b hp't]
        nlinarith [mul_pos hab (mul_self_pos.2 hw0)]⟩
      rw [← hσS _ (disjoint_left.1 (hhalf _ hk) hb') hg]
      refine hσ _ (hconvex _).isPreconnected (hhalf _ hk) _ ⟨ha, ?_⟩ _ hb'
      show 0 < a * ℓ.contLinear w * ℓ (p + a • w)
      rw [hlin p a (hℓspan p hpspan)]
      exact mul_self_pos.2 hk
    rw [sub_eq_add_neg, ← neg_smul, key ε e (mul_pos hε0 he0) hεp hep fun i hi => (heg i hi).1,
      key (-ε) (-e) (by rw [neg_mul_neg]; exact mul_pos hε0 he0) hεm hem fun i hi => (heg i hi).2]
    rw [sub_eq_add_neg, ← neg_smul, hXone, Finset.card_singleton, Nat.cast_one] at hSe
    exact hSe
  · intro x u hu hray
    obtain ⟨R, hR⟩ := ((T.biUnion (insert v)).finite_toSet.isCompact_convexHull
      (𝕜 := ℝ)).isBounded.exists_norm_le
    set s₀ := (|R| + 1 + ‖x‖ + 1) / ‖u‖
    have hu' := norm_pos_iff.2 hu
    have hs₀ : 0 ≤ s₀ := by positivity
    have hfar : ∀ z ∈ Metric.ball (x + s₀ • u) 1, ∀ t ∈ T,
        z ∉ convexHull ℝ (↑(insert v t) : Set E) := by
      intro z hz t ht hzt
      have h1 := hR z (convexHull_mono (Finset.coe_subset.2 fun y hy =>
        Finset.mem_biUnion.2 ⟨t, ht, hy⟩) hzt)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h2 : s₀ * ‖u‖ = |R| + 1 + ‖x‖ + 1 := div_mul_cancel₀ _ hu'.ne'
      have h3 : ‖s₀ • u‖ = s₀ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs₀]
      have h4 := norm_sub_le (x + s₀ • u) x
      rw [add_sub_cancel_left] at h4
      have h5 := norm_sub_norm_le (x + s₀ • u) z
      rw [norm_sub_rev] at h5
      linarith [le_abs_self R]
    have hzU : ∀ z ∈ Metric.ball (x + s₀ • u) 1, z ∉ U := fun z hz hzU => by
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hzU
      exact hfar z hz t ht
        (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) hzt)
    obtain ⟨g, hg, hgood⟩ := exists_forall_apply_ne_zero I f Metric.isOpen_ball
      ⟨x + s₀ • u, Metric.mem_ball_self one_pos⟩ hf0
    have hSg : S g = 0 := Finset.sum_eq_zero fun t ht => if_neg fun hχ => hfar g hg t ht
      (Finset.mem_convexHull'.2 ⟨fun y => c t y g, fun y hy => (hχ y hy).le, (hc t ht).2.2.1 g,
        (hc t ht).2.2.2 g⟩)
    have hline : IsPreconnected ((fun a : ℝ => x + a • u) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    rw [hσ _ hline (disjoint_iUnion₂_right.2 fun t ht => disjoint_left.2 (by
        rintro _ ⟨a, ha, rfl⟩; exact hray t ht a ha)) x ⟨0, le_refl (0 : ℝ), by simp⟩
        (x + s₀ • u) ⟨s₀, hs₀, rfl⟩,
      hσ _ (convex_ball _ 1).isPreconnected (disjoint_left.2 fun z hz => hzU z hz) _
        (Metric.mem_ball_self one_pos) g hg, hσS g (hzU g hg) hgood, hSg]

end Canon
