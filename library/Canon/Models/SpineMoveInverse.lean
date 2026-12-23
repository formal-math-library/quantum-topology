import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Models.SpineMoveVertices
import Mathlib.Analysis.Convex.Topology

/-!
# The 3–2 move undoes the 2–3 move

The two dual pieces of a bipyramid meet its boundary in the same set, whatever the bipyramid, so
an exchange of one for the other can be read backwards: the embeddings of the pieces change places
and the map of what is left is replaced by its inverse.  In particular a move keeps what lies
outside the piece attached as it was, and so keeps the property that every clopen part has a
vertex.
-/

noncomputable section

open Set Topology Geometry.SimplicialComplex SpineMoveVertices

namespace SpineMoveInverse

section Rim

@[local simp]
theorem basisOf_apply (e : Fin 4 → Fin 3 → ℝ) (h : AffineIndependent ℝ e) (i : Fin 4) :
    basisOf e h i = e i :=
  rfl

variable (b : Bipyramid)

/-- The corners of a butterfly may be renamed away from a corner of weight zero. -/
theorem mem_butterfly_of_coord_eq_zero {e e' : Fin 4 → Fin 3 → ℝ} (h : AffineIndependent ℝ e)
    {m : Fin 4} {σ : Fin 4 → Fin 4} (hσ : Function.Injective σ) (he : ∀ i ≠ m, e i = e' (σ i))
    {v : Fin 3 → ℝ} (hv : v ∈ butterfly e) (hm : (basisOf e h).coord m v = 0) :
    v ∈ butterfly e' := by
  let B := basisOf e h
  simp only [butterfly, mem_iUnion] at hv
  obtain ⟨i, j, k, ⟨hij, hik, hjk⟩, hv⟩ := hv
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hv
  obtain ⟨o, ho, y, ⟨r, u, hr, hu, hru, rfl⟩, c, d, hc, hd, hcd, rfl⟩ := hv
  rw [mem_singleton_iff] at ho
  subst ho
  have hw : B.coord m (c • ((1 / 4 : ℝ) • (e 0 + e 1 + e 2 + e 3)) +
      d • (r • ((1 / 3 : ℝ) • (e i + e j + e k)) + u • ((1 / 2 : ℝ) • (e i + e j)))) =
      c / 4 + d * r / 3 * ((if m = i then 1 else 0) + (if m = j then 1 else 0) +
          (if m = k then 1 else 0)) +
        d * u / 2 * ((if m = i then 1 else 0) + if m = j then 1 else 0) := by
    refine coord_combination B _ (fun l => c / 4 + d * r / 3 * ((if l = i then 1 else 0) +
      (if l = j then 1 else 0) + (if l = k then 1 else 0)) +
        d * u / 2 * ((if l = i then 1 else 0) + if l = j then 1 else 0)) ?_ ?_ m
    · have : ∀ p : Fin 4, (if (0 : Fin 4) = p then (1 : ℝ) else 0) + (if 1 = p then 1 else 0) +
          (if 2 = p then 1 else 0) + (if 3 = p then 1 else 0) = 1 := fun p => by
        fin_cases p <;> simp
      linear_combination hcd + d * hru + (d * r / 3 + d * u / 2) * (this i + this j) +
        d * r / 3 * this k
    · have : ∀ p : Fin 4, ((if (0 : Fin 4) = p then (1 : ℝ) else 0) • B 0 +
          (if 1 = p then (1 : ℝ) else 0) • B 1 + (if 2 = p then (1 : ℝ) else 0) • B 2 +
          (if 3 = p then (1 : ℝ) else 0) • B 3) = e p := fun p => by
        fin_cases p <;> simp [B]
      have h0 : ∀ l, B l = e l := fun l => rfl
      simp only [h0] at this ⊢
      linear_combination (norm := module) (-(d * r / 3 + d * u / 2)) • (this i) -
        (d * r / 3 + d * u / 2) • (this j) - (d * r / 3) • (this k)
  rw [show B.coord m _ = _ from hw] at hm
  have hc0 : c = 0 := by
    have : (0 : ℝ) ≤ d * r / 3 * ((if m = i then 1 else 0) + (if m = j then 1 else 0) +
        (if m = k then 1 else 0)) + d * u / 2 * ((if m = i then 1 else 0) +
          if m = j then 1 else 0) := by positivity
    linarith
  subst hc0
  have hd1 : d = 1 := by linarith
  subst hd1
  simp only [zero_smul, zero_add, one_smul]
  by_cases hmij : m = i ∨ m = j
  · exfalso
    rcases hmij with rfl | rfl <;> simp [hij, hij.symm, hik, hjk] at hm <;> linarith
  push Not at hmij
  by_cases hmk : m = k
  · subst hmk
    simp [hmij.1, hmij.2] at hm
    have hu1 : u = 1 := by linarith
    subst hm hu1
    simp only [zero_smul, zero_add, one_smul, he i hmij.1.symm, he j hmij.2.symm]
    obtain ⟨l, hli, hlj⟩ : ∃ l, σ i ≠ l ∧ σ j ≠ l := by
      revert σ; intro σ _ _; generalize σ i = p; generalize σ j = q; revert p q; decide
    simpa using mem_butterfly_of_triangle (e := e') (hσ.ne hij) hli hlj (s := 0) (r := 0) (m := 1)
      le_rfl le_rfl zero_le_one (by norm_num)
  · simp only [he i hmij.1.symm, he j hmij.2.symm, he k (Ne.symm hmk)]
    simpa using mem_butterfly_of_triangle (e := e') (hσ.ne hij) (hσ.ne hik) (hσ.ne hjk) (s := 0)
      (r := r) (m := u) le_rfl hr hu (by linarith)

/-- Renaming the corners leaves the butterfly. -/
theorem butterfly_subset_comp {e e' : Fin 4 → Fin 3 → ℝ} {σ : Fin 4 → Fin 4}
    (hσ : Function.Injective σ) (he : ∀ i, e i = e' (σ i)) : butterfly e ⊆ butterfly e' := by
  intro v hv
  simp only [butterfly, mem_iUnion] at hv
  obtain ⟨i, j, k, ⟨hij, hik, hjk⟩, hv⟩ := hv
  simp only [butterfly, mem_iUnion]
  refine ⟨σ i, σ j, σ k, ⟨hσ.ne hij, hσ.ne hik, hσ.ne hjk⟩, ?_⟩
  have : e' 0 + e' 1 + e' 2 + e' 3 = e 0 + e 1 + e 2 + e 3 := by
    rw [he 0, he 1, he 2, he 3, ← Fin.sum_univ_four e', ← Fin.sum_univ_four (fun i => e' (σ i))]
    exact ((Finite.injective_iff_bijective.1 hσ).sum_comp e').symm
  rwa [this, ← he i, ← he j, ← he k]

theorem dualTwo_rotate : (rotate b).dualTwo = b.dualTwo := by
  have key : ∀ x : Fin 3 → ℝ,
      butterfly ![x, b.c, b.d, b.a] = butterfly ![x, b.a, b.c, b.d] := fun x =>
    Subset.antisymm
      (butterfly_subset_comp (σ := ![0, 2, 3, 1]) (by decide) fun i => by fin_cases i <;> rfl)
      (butterfly_subset_comp (σ := ![0, 3, 1, 2]) (by decide) fun i => by fin_cases i <;> rfl)
  simp [Bipyramid.dualTwo, rotate, key]

theorem solid_convex : Convex ℝ b.solid :=
  convex_convexHull ℝ _

theorem crossing_mem_interior {t α β γ : ℝ} (ht : 0 < t) (ht' : t < 1) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (heq : (1 - t) • b.p + t • b.q = α • b.a + β • b.c + γ • b.d) :
    α • b.a + β • b.c + γ • b.d ∈ interior b.solid := by
  let B := basisOf _ b.affineIndependent
  have hB : centre B ∈ interior b.solid :=
    interior_mono (convexHull_mono (range_subset_iff.2 fun i => by
      fin_cases i <;> simp [B])) (centre_mem_interior B)
  let ε := min (min (2 * α) (2 * β)) (min (2 * γ) (2 * (1 - t)))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by linarith))
  have hε1 : ε ≤ 2 * α := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 2 * β := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 2 * γ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 2 * (1 - t) := (min_le_right _ _).trans (min_le_right _ _)
  let k := 1 + ε - ε / (4 * (1 - t))
  have hk : 1 / 2 ≤ k := by
    have : ε / (4 * (1 - t)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    simp only [k]
    linarith
  have hpos : ∀ δ, ε ≤ 2 * δ → 0 < δ → 0 ≤ k * δ - ε / 4 := fun δ h h' => by
    nlinarith
  have hy : ∀ εq : ℝ, εq = ε * t / (4 * (1 - t)) →
      εq • b.q + (k * α - ε / 4) • b.a + (k * β - ε / 4) • b.c + (k * γ - ε / 4) • b.d ∈
        b.solid := fun εq hq => by
    have h1 : εq + (k * α - ε / 4) + (k * β - ε / 4) + (k * γ - ε / 4) = 1 := by
      subst hq
      obtain rfl : γ = 1 - α - β := by linarith
      have : (1 : ℝ) - t ≠ 0 := by linarith
      simp only [k]
      field_simp
      ring
    have := (solid_convex b).sum_mem (t := Finset.univ (α := Fin 4))
      (w := ![εq, k * α - ε / 4, k * β - ε / 4, k * γ - ε / 4]) (z := ![b.q, b.a, b.c, b.d])
      (fun l _ => by
        fin_cases l
        · show 0 ≤ εq
          subst hq
          exact div_nonneg (by positivity) (by linarith)
        exacts [hpos α hε1 hα, hpos β hε2 hβ, hpos γ hε3 hγ])
      (by simpa [Fin.sum_univ_four] using h1)
      (fun l _ => subset_convexHull ℝ _ (by fin_cases l <;> simp))
    simpa [Fin.sum_univ_four] using this
  have key := (solid_convex b).combo_interior_self_mem_interior hB (hy _ rfl)
    (a := ε / (1 + ε)) (b := 1 / (1 + ε)) (by positivity) (by positivity) (by field_simp; ring)
  convert key using 1
  have hp : (1 - t) • b.p = α • b.a + β • b.c + γ • b.d - t • b.q := eq_sub_of_add_eq heq
  have hp' : b.p = (1 / (1 - t)) • (α • b.a + β • b.c + γ • b.d - t • b.q) := by
    rw [← hp, smul_smul, one_div_mul_cancel (by linarith), one_smul]
  simp only [centre, B, basisOf_apply, Matrix.cons_val, hp', k]
  match_scalars <;> field_simp <;> ring

/-- A point of a tetrahedron on two sides of the crossing is an inner point. -/
theorem combination_mem_interior {e : Fin 4 → Fin 3 → ℝ} (h : AffineIndependent ℝ e)
    (he : range e ⊆ b.solid) {x : Fin 3 → ℝ} (hx : x ∈ interior b.solid) {z : Fin 4 → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hz1 : z 0 + z 1 + z 2 + z 3 = 1)
    (hxz : x = z 0 • e 0 + z 1 • e 1 + z 2 • e 2 + z 3 • e 3) {v : Fin 3 → ℝ}
    (hv : v ∈ butterfly e) (hpos : ∀ i, 0 < z i → 0 < (basisOf e h).coord i v) :
    v ∈ interior b.solid := by
  let B := basisOf e h
  have hw : ∀ i, 0 ≤ B.coord i v := fun i => by
    have := butterfly_subset_hull B hv
    rw [B.convexHull_eq_nonneg_coord] at this
    exact this i
  have hsum : B.coord 0 v + B.coord 1 v + B.coord 2 v + B.coord 3 v = 1 := by
    rw [← B.sum_coord_apply_eq_one v, Fin.sum_univ_four]
  obtain ⟨μ, hμ, hμ1, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ i, μ * z i ≤ B.coord i v := by
    have aux : ∀ i, ∃ μ : ℝ, 0 < μ ∧ μ * z i ≤ B.coord i v := fun i => by
      rcases (hz i).eq_or_lt with h0 | h0
      · exact ⟨1, one_pos, by rw [← h0, mul_zero]; exact hw i⟩
      · exact ⟨B.coord i v / z i, div_pos (hpos i h0) h0, (div_mul_cancel₀ _ h0.ne').le⟩
    choose μ hμ hle using aux
    refine ⟨min (1 / 2) (min (min (μ 0) (μ 1)) (min (μ 2) (μ 3))),
      lt_min (by norm_num) (lt_min (lt_min (hμ 0) (hμ 1)) (lt_min (hμ 2) (hμ 3))),
      (min_le_left _ _).trans_lt (by norm_num), fun i => le_trans ?_ (hle i)⟩
    refine mul_le_mul_of_nonneg_right ?_ (hz i)
    fin_cases i <;> simp
  have hy : ∑ i, ((B.coord i v - μ * z i) / (1 - μ)) • e i ∈ b.solid :=
    (solid_convex b).sum_mem (fun i _ => div_nonneg (by linarith [hμle i]) (by linarith))
      (by
        simp only [Fin.sum_univ_four]
        rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq (by linarith)]
        linear_combination hsum - μ * hz1)
      (fun i _ => he (mem_range_self i))
  have key := (solid_convex b).combo_interior_self_mem_interior hx hy hμ
    (show (0 : ℝ) ≤ 1 - μ by linarith) (by ring)
  convert key using 1
  conv_lhs => rw [← B.linear_combination_coord_eq_self v]
  have h0 : ∀ l, B l = e l := fun l => rfl
  simp only [Fin.sum_univ_four, h0, hxz, smul_add, smul_smul,
    mul_div_cancel₀ _ (show (1 : ℝ) - μ ≠ 0 by linarith)]
  module

theorem exists_coord_eq_zero {e : Fin 4 → Fin 3 → ℝ} (h : AffineIndependent ℝ e)
    (he : range e ⊆ b.solid) {x : Fin 3 → ℝ} (hx : x ∈ interior b.solid) {z : Fin 4 → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hz1 : z 0 + z 1 + z 2 + z 3 = 1)
    (hxz : x = z 0 • e 0 + z 1 • e 1 + z 2 • e 2 + z 3 • e 3) {v : Fin 3 → ℝ}
    (hv : v ∈ butterfly e) (hfr : v ∈ frontier b.solid) :
    ∃ i, 0 < z i ∧ (basisOf e h).coord i v = 0 := by
  by_contra hne
  push Not at hne
  refine hfr.2 (combination_mem_interior b h he hx hz hz1 hxz hv fun i hi => ?_)
  have := butterfly_subset_hull (basisOf e h) hv
  rw [(basisOf e h).convexHull_eq_nonneg_coord] at this
  exact (this i).lt_of_ne (hne i hi).symm

theorem dualTwo_inter_frontier_subset : b.dualTwo ∩ frontier b.solid ⊆ b.dualThree := by
  obtain ⟨t, α, β, γ, ht, ht', hα, hβ, hγ, hsum, heq⟩ := b.crosses
  have hx := crossing_mem_interior b ht ht' hα hβ hγ hsum heq
  have hz : ∀ i, 0 ≤ (![0, α, β, γ] : Fin 4 → ℝ) i := fun i => by
    fin_cases i <;> simp [hα.le, hβ.le, hγ.le]
  rintro v ⟨hv | hv, hfr⟩
  · obtain ⟨i, hi, h0⟩ := exists_coord_eq_zero b b.affineIndependent
      (range_subset_iff.2 fun i => subset_convexHull ℝ _ (by fin_cases i <;> simp)) hx hz
      (by simpa using hsum) (by simp) hv hfr
    fin_cases i
    · simp at hi
    · exact Or.inl (Or.inr (mem_butterfly_of_coord_eq_zero b.affineIndependent (σ := id)
        Function.injective_id (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0))
    · exact Or.inr (mem_butterfly_of_coord_eq_zero b.affineIndependent (σ := ![0, 3, 1, 2])
        (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0)
    · exact Or.inl (Or.inl (mem_butterfly_of_coord_eq_zero b.affineIndependent (σ := ![0, 2, 3, 1])
        (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0))
  · obtain ⟨i, hi, h0⟩ := exists_coord_eq_zero b (affineIndependent_lower b)
      (range_subset_iff.2 fun i => subset_convexHull ℝ _ (by fin_cases i <;> simp)) hx hz
      (by simpa using hsum) (by simp) hv hfr
    fin_cases i
    · simp at hi
    · exact Or.inl (Or.inr (mem_butterfly_of_coord_eq_zero (affineIndependent_lower b)
        (σ := ![1, 0, 2, 3]) (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0))
    · exact Or.inr (mem_butterfly_of_coord_eq_zero (affineIndependent_lower b)
        (σ := ![1, 3, 0, 2]) (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0)
    · exact Or.inl (Or.inl (mem_butterfly_of_coord_eq_zero (affineIndependent_lower b)
        (σ := ![1, 2, 3, 0]) (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0))

theorem side_inter_frontier_subset :
    butterfly ![b.p, b.q, b.a, b.c] ∩ frontier b.solid ⊆ b.dualTwo := by
  obtain ⟨t, α, β, γ, ht, ht', hα, hβ, hγ, hsum, heq⟩ := b.crosses
  have hx := crossing_mem_interior b ht ht' hα hβ hγ hsum heq
  have hz : ∀ i, 0 ≤ (![1 - t, t, 0, 0] : Fin 4 → ℝ) i := fun i => by
    fin_cases i <;> simp [ht.le, ht'.le]
  rintro v ⟨hv, hfr⟩
  obtain ⟨i, hi, h0⟩ := exists_coord_eq_zero b (affineIndependent_side b)
    (range_subset_iff.2 fun i => subset_convexHull ℝ _ (by fin_cases i <;> simp)) hx hz
    (by simp) (by simpa using heq.symm) hv hfr
  fin_cases i
  · exact Or.inr (mem_butterfly_of_coord_eq_zero (affineIndependent_side b) (σ := ![3, 0, 1, 2])
      (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0)
  · exact Or.inl (mem_butterfly_of_coord_eq_zero (affineIndependent_side b) (σ := ![0, 3, 1, 2])
      (by decide) (fun l hl => by fin_cases l <;> simp at hl ⊢) hv h0)
  · simp at hi
  · simp at hi

/-- The two dual pieces of any bipyramid meet its boundary in the same set. -/
theorem inter_frontier_eq : b.dualTwo ∩ frontier b.solid = b.dualThree ∩ frontier b.solid := by
  refine Subset.antisymm (fun v hv => ⟨dualTwo_inter_frontier_subset b hv, hv.2⟩) ?_
  rintro v ⟨(hv | hv) | hv, hfr⟩
  · exact ⟨side_inter_frontier_subset b ⟨hv, hfr⟩, hfr⟩
  · refine ⟨?_, hfr⟩
    rw [← dualTwo_rotate b]
    exact side_inter_frontier_subset (rotate b) ⟨hv, (solid_rotate b).symm ▸ hfr⟩
  · refine ⟨?_, hfr⟩
    rw [← dualTwo_rotate b, ← dualTwo_rotate (rotate b)]
    exact side_inter_frontier_subset (rotate (rotate b))
      ⟨hv, ((solid_rotate (rotate b)).trans (solid_rotate b)).symm ▸ hfr⟩

end Rim

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The inverse of a PL embedding is a PL embedding of the image. -/
theorem isPLEmbeddingOn_invFunOn [Nonempty E] {X : Set E} {h : E → F}
    (hh : IsPLEmbeddingOn X h) : IsPLEmbeddingOn (h '' X) (Function.invFunOn h X) := by
  classical
  obtain ⟨hi, T, rfl, hT, S, hS, hST, hg⟩ := hh
  refine ⟨Function.invFunOn_injOn_image h T.space, ?_⟩
  let e : T.space ≃ ↥(h '' T.space) := Equiv.Set.imageOfInjOn h T.space hi
  obtain ⟨T', hT', hsp, hg'⟩ := exists_subdivision_inverse_image e ⟨S, hS, hST, hg⟩
  refine ⟨T', hsp, hT', T', hT', rfl, fun u hu => ?_⟩
  obtain ⟨a, ha⟩ := hg' u hu
  refine ⟨a, fun y hy => ?_⟩
  have hy' : (y : F) ∈ h '' T.space := hsp ▸ y.2
  rw [← ha ⟨y, hy'⟩ hy]
  refine hi (Function.invFunOn_mem hy') (e.symm ⟨y, hy'⟩).2 ?_
  rw [Function.invFunOn_eq hy']
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'⟩)).symm

/-- An exchange of pieces with one boundary can be read backwards. -/
theorem exchange_symm [Nonempty E] {B Q Q' : Set (Fin 3 → ℝ)}
    {P : Geometry.SimplicialComplex ℝ E} {P' : Geometry.SimplicialComplex ℝ F}
    (hQ : Q ∩ frontier B = Q' ∩ frontier B) (hex : IsSpineExchange B Q Q' P P') :
    IsSpineExchange B Q' Q P' P := by
  obtain ⟨f, g, h, hf, hfP, ho, hg, hh, hu, hi, hglue⟩ := hex
  set R := P.space \ f '' (Q \ frontier B) with hR
  have hR' : P'.space \ g '' (Q' \ frontier B) = h '' R := by
    ext v
    constructor
    · rintro ⟨hv, hv'⟩
      rcases hu.symm.subset hv with ⟨w, hw, rfl⟩ | hv
      · exact (hi.symm.subset ⟨w, ⟨hw, by_contra fun hwB => hv' ⟨w, ⟨hw, hwB⟩, rfl⟩⟩, rfl⟩).2
      · exact hv
    · intro hv
      refine ⟨hu.subset (Or.inr hv), ?_⟩
      rintro ⟨w, ⟨hw, hwB⟩, rfl⟩
      obtain ⟨w', ⟨hw', hwB'⟩, he⟩ := hi.subset ⟨⟨w, hw, rfl⟩, hv⟩
      exact hwB (hg.1 hw' hw he ▸ hwB')
  have hrim : ∀ x ∈ Q ∩ frontier B, f x ∈ R := fun x hx =>
    ⟨hfP ⟨x, hx.1, rfl⟩, fun ⟨y, hy, hyx⟩ => hy.2 (hf.1 hy.1 hx.1 hyx ▸ hx.2)⟩
  have hinv : Function.invFunOn h R '' (h '' R) = R := by
    rw [image_image]
    exact (EqOn.image_eq fun x hx => hh.1.leftInvOn_invFunOn hx).trans (image_id' R)
  refine ⟨g, f, Function.invFunOn h R, hg, hu ▸ subset_union_left,
    isOpen_glued hg hh hu hi, hf, hR' ▸ isPLEmbeddingOn_invFunOn hh, ?_, ?_, ?_⟩
  · rw [hR', hinv, hR]
    refine Subset.antisymm (union_subset hfP sdiff_subset) fun v hv => ?_
    by_cases hv' : v ∈ f '' (Q \ frontier B)
    · exact Or.inl (image_mono sdiff_subset hv')
    · exact Or.inr ⟨hv, hv'⟩
  · rw [hR', hinv]
    refine Subset.antisymm ?_ (fun v ⟨x, hx, he⟩ => he ▸ ⟨⟨x, hx.1, rfl⟩, hrim x hx⟩)
    rintro _ ⟨⟨w, hw, rfl⟩, hwR⟩
    exact ⟨w, ⟨hw, by_contra fun hwB => hwR.2 ⟨w, ⟨hw, hwB⟩, rfl⟩⟩, rfl⟩
  · intro x hx
    rw [hglue x (hQ ▸ hx)]
    exact (hh.1.leftInvOn_invFunOn (hrim x hx)).symm

/-- `P'` comes from `P` by a 2–3 move exactly when `P` comes from `P'` by a 3–2 move. -/
theorem isSpineMoveTwoThree_iff [Nonempty E] [Nonempty F] {P : Geometry.SimplicialComplex ℝ E}
    {P' : Geometry.SimplicialComplex ℝ F} :
    IsSpineMoveTwoThree P P' ↔ IsSpineMoveThreeTwo P' P :=
  ⟨fun ⟨b, h⟩ => ⟨b, exchange_symm (inter_frontier_eq b) h⟩,
    fun ⟨b, h⟩ => ⟨b, exchange_symm (inter_frontier_eq b).symm h⟩⟩

theorem isPreconnected_butterfly (e : Fin 4 → Fin 3 → ℝ) : IsPreconnected (butterfly e) := by
  let c := (1 / 4 : ℝ) • (e 0 + e 1 + e 2 + e 3)
  have hs : StarConvex ℝ c (butterfly e) := by
    refine starConvex_iUnion fun i => starConvex_iUnion fun j => starConvex_iUnion fun k =>
      starConvex_iUnion fun _ => ?_
    exact (convex_convexHull ℝ _).starConvex (subset_convexHull ℝ _ (mem_insert _ _))
  have hc : c ∈ butterfly e := mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2,
    mem_iUnion.2 ⟨⟨by decide, by decide, by decide⟩, subset_convexHull ℝ _ (mem_insert _ _)⟩⟩⟩⟩
  exact (hs.isPathConnected hc).isConnected.isPreconnected

theorem faceCentre_mem_butterfly {e : Fin 4 → Fin 3 → ℝ} {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : (1 / 3 : ℝ) • (e i + e j + e k) ∈ butterfly e :=
  mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨⟨hij, hik, hjk⟩,
    subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))⟩⟩⟩⟩

theorem isPreconnected_duals (b : Bipyramid) :
    IsPreconnected b.dualTwo ∧ IsPreconnected b.dualThree := by
  have hbf := fun e => isPreconnected_butterfly e
  refine ⟨(hbf _).union ((1 / 3 : ℝ) • (b.a + b.c + b.d)) ?_ ?_ (hbf _), ?_⟩
  · exact faceCentre_mem_butterfly (e := ![b.p, b.a, b.c, b.d]) (i := 1) (j := 2) (k := 3)
      (by decide) (by decide) (by decide)
  · exact faceCentre_mem_butterfly (e := ![b.q, b.a, b.c, b.d]) (i := 1) (j := 2) (k := 3)
      (by decide) (by decide) (by decide)
  · refine ((hbf _).union ((1 / 3 : ℝ) • (b.p + b.q + b.c)) ?_ ?_ (hbf _)).union
      ((1 / 3 : ℝ) • (b.p + b.q + b.d)) (Or.inr ?_) ?_ (hbf _)
    · exact faceCentre_mem_butterfly (e := ![b.p, b.q, b.a, b.c]) (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide)
    · exact faceCentre_mem_butterfly (e := ![b.p, b.q, b.c, b.d]) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide)
    · exact faceCentre_mem_butterfly (e := ![b.p, b.q, b.c, b.d]) (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide)
    · exact faceCentre_mem_butterfly (e := ![b.p, b.q, b.d, b.a]) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide)

/-- If every clopen part has a vertex, so has every clopen part after an exchange. -/
theorem clopen_vertices_of_exchange {B Q Q' : Set (Fin 3 → ℝ)}
    {P : Geometry.SimplicialComplex ℝ E} {P' : Geometry.SimplicialComplex ℝ F}
    (hQ : Q ∩ frontier B = Q' ∩ frontier B) (hex : IsSpineExchange B Q Q' P P')
    (hconn : IsPreconnected Q') {x : Q'} (hx : x ∈ spineVertices Q')
    (hxB : (x : Fin 3 → ℝ) ∈ interior B)
    (hP : ∀ U : Set P.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P.space).Nonempty) :
    ∀ U : Set P'.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P'.space).Nonempty := by
  obtain ⟨f, g, h, hf, hfP, ho, hg, hh, hu, hi, hglue⟩ := hex
  intro U hU ⟨u, huU⟩
  have hgP : g '' Q' ⊆ P'.space := hu ▸ subset_union_left
  have : PreconnectedSpace Q' := isPreconnected_iff_preconnectedSpace.1 hconn
  let j : Q' → P'.space := fun v => ⟨g v, hgP ⟨v, v.2, rfl⟩⟩
  have hj : Continuous j := ((continuousOn_of_isPLEmbeddingOn hg).2.domRestrict).subtype_mk _
  by_cases hmeet : ∃ v, j v ∈ U
  · have : j ⁻¹' U = univ := (hU.preimage hj).eq_univ hmeet
    exact ⟨j x, this.symm.subset (mem_univ x), image_mem_spineVertices hg hgP
      (isOpen_glued hg hh hu hi) hx hxB⟩
  push Not at hmeet
  set R := P.space \ f '' (Q \ frontier B) with hR
  obtain ⟨hRc, hcont⟩ := continuousOn_of_isPLEmbeddingOn hh
  have hRm : ∀ r : R, h r ∈ P'.space := fun r => hu.subset (Or.inr ⟨r, r.2, rfl⟩)
  let k : R → P'.space := fun r => ⟨h r, hRm r⟩
  have hk : Continuous k := hcont.domRestrict.subtype_mk _
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  let i : R → P.space := fun r => ⟨r, r.2.1⟩
  have hic : IsClosedEmbedding i := (continuous_subtype_val.subtype_mk _).isClosedEmbedding
    fun r r' e => Subtype.ext (congrArg Subtype.val e :)
  -- the part of what is left that goes into `U`
  let V : Set P.space := i '' (k ⁻¹' U)
  have hV : IsClopen V := by
    refine ⟨hic.isClosedMap _ (hU.1.preimage hk), isClosed_compl_iff.1 ?_⟩
    have hQc : IsClosed ((↑) ⁻¹' (f '' Q) : Set P.space) :=
      (((continuousOn_of_isPLEmbeddingOn hf).1.image_of_continuousOn
        (continuousOn_of_isPLEmbeddingOn hf).2).isClosed).preimage continuous_subtype_val
    convert hQc.union (hic.isClosedMap _ (hU.compl.1.preimage hk)) using 1
    ext v
    constructor
    · intro hv
      by_cases hvR : (v : E) ∈ R
      · exact Or.inr ⟨⟨v, hvR⟩, fun hvU => hv ⟨⟨v, hvR⟩, hvU, Subtype.ext rfl⟩, Subtype.ext rfl⟩
      · exact Or.inl (image_mono sdiff_subset
          (by_contra fun hn => hvR ⟨v.2, hn⟩))
    · rintro (⟨a, ha, hav⟩ | ⟨r, hr, rfl⟩) ⟨r', hr', he⟩
      · have har : f a = (r' : E) := hav.trans (congrArg Subtype.val he).symm
        have hafr : a ∈ frontier B :=
          by_contra fun hn => r'.2.2 ⟨a, ⟨ha, hn⟩, har⟩
        have haQ : a ∈ Q' ∩ frontier B := hQ ▸ ⟨ha, hafr⟩
        refine hmeet ⟨a, haQ.1⟩ (?_ : j ⟨a, haQ.1⟩ ∈ U)
        have e : j ⟨a, haQ.1⟩ = k r' := Subtype.ext ((hglue a haQ).trans (congrArg h har))
        rw [e]
        exact hr'
      · exact hr (hic.injective he ▸ hr')
  have hVne : V.Nonempty := by
    rcases hu.symm.subset u.2 with ⟨a, ha, he⟩ | ⟨r, hr, he⟩
    · exact absurd (show j ⟨a, ha⟩ ∈ U from (Subtype.ext he : j ⟨a, ha⟩ = u) ▸ huU) (hmeet _)
    · have e : k ⟨r, hr⟩ = u := Subtype.ext he
      exact ⟨i ⟨r, hr⟩, ⟨r, hr⟩, show k ⟨r, hr⟩ ∈ U from e ▸ huU, rfl⟩
  obtain ⟨v, hvV, hv⟩ := hP V hV hVne
  obtain ⟨r, hr, rfl⟩ := id hvV
  have hsource : IsOpenEmbedding fun w : k ⁻¹' U => i w := by
    refine ⟨hic.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    convert hV.2 using 1
    ext w
    exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, he⟩⟩
  have htarget : IsOpenEmbedding fun w : k ⁻¹' U => k w := by
    refine ⟨(hk.isClosedEmbedding fun a a' e =>
      Subtype.ext (hh.1 a.2 a'.2 (congrArg Subtype.val e))).isEmbedding.comp
        Topology.IsEmbedding.subtypeVal, ?_⟩
    convert hU.2 using 1
    ext w
    refine ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hw => ?_⟩
    rcases hu.symm.subset w.2 with ⟨a, ha, he⟩ | ⟨z, hz, he⟩
    · exact absurd (show j ⟨a, ha⟩ ∈ U from (Subtype.ext he : j ⟨a, ha⟩ = w) ▸ hw) (hmeet _)
    · have e : k ⟨z, hz⟩ = w := Subtype.ext he
      exact ⟨⟨⟨z, hz⟩, show k ⟨z, hz⟩ ∈ U from e ▸ hw⟩, e⟩
  have hm := TetrahedralCone.isConeModel_vertexCone
  exact ⟨k r, hr, (SpinePointKinds.kind_openEmbedding_iff htarget hm ⟨r, hr⟩).2
    ((SpinePointKinds.kind_openEmbedding_iff hsource hm ⟨r, hr⟩).1 hv)⟩

/-- A 2–3 or 3–2 move keeps the property that every clopen part has a vertex. -/
theorem clopen_vertices_of_move {P : Geometry.SimplicialComplex ℝ E}
    {P' : Geometry.SimplicialComplex ℝ F} (h : IsSpineMoveTwoThree P P' ∨ IsSpineMoveThreeTwo P P')
    (hP : ∀ U : Set P.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P.space).Nonempty) :
    ∀ U : Set P'.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P'.space).Nonempty := by
  rcases h with ⟨b, hex⟩ | ⟨b, hex⟩
  · obtain ⟨x, -, hx⟩ := exists_vertices_dualThree b
    exact clopen_vertices_of_exchange (inter_frontier_eq b) hex (isPreconnected_duals b).2
      (hx 0).1 (hx 0).2 hP
  · obtain ⟨x, -, hx⟩ := exists_vertices_dualTwo' b
    exact clopen_vertices_of_exchange (inter_frontier_eq b).symm hex (isPreconnected_duals b).1
      (hx 0).1 (hx 0).2 hP

end Inverse

end SpineMoveInverse
