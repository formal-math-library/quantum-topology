/-
Lines of progressive diagrams as graphs over their heights.
-/
import Canon.Lemmas.TangleGeneral.LineProjection
import Canon.Lemmas.Tricategory.ProgressiveGraph

/-!
# Lines over their heights

On a line of a progressive stratification of the cube the height is injective. If the line ends at a
vertex, it meets every height of a box around the vertex that lies on its side of the vertex, as
long as no other vertex is in the box and lines do not leave it through its vertical sides.

* `CategoryTheory.IsGraphStratification.injOn_height`: the height is injective.
* `CategoryTheory.IsGraphStratification.exists_mem_dimStratum_of_box`: the line in the box.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory.IsGraphStratification

variable {dim : (Fin 3 → I) → ℕ} (H : IsGraphStratification dim) {p ν : Fin 3 → I}
include H

/-- Near each of its points a line is the graph of a function of the height. -/
theorem exists_lineSection (hp : dim p = 1) :
    ∃ W ∈ 𝓝 p, ∃ ε > 0, ∃ τ : ℝ → Fin 3 → I, Continuous τ ∧ τ (p 2) = p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |t - p 2| < ε → τ t ∈ dimStratum dim p ∧ (τ t 2 : ℝ) = t) ∧
      ∀ q ∈ W, dim q = 1 → |(q 2 : ℝ) - p 2| < ε ∧ τ (q 2) = q := by
  obtain ⟨f, hf, hdep, he⟩ := H.exists_graph p
  simp only [hp] at hdep he
  have hconst : ∀ q : Fin 3 → I, f (fun l => (q l : ℝ)) = f fun _ => (q 2 : ℝ) := fun q =>
    hdep _ _ fun i hi => by
      obtain rfl : i = 2 := Fin.ext (by have := i.isLt; omega)
      rfl
  let τ : ℝ → Fin 3 → I := fun t i =>
    projIcc 0 1 zero_le_one (if i.val < 2 then f (fun _ => t) i else t)
  have hτ : Continuous τ := continuous_pi fun i =>
    (continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by
      by_cases h : i.val < 2
      · simp only [if_pos h]
        exact (continuous_apply i).comp (hf.continuous.comp (continuous_pi fun _ => continuous_id))
      · simp only [if_neg h]
        exact continuous_id)
  have hfix : ∀ q : Fin 3 → I, (∀ i : Fin 3, i.val < 3 - 1 → (q i : ℝ) = f (fun l => (q l : ℝ)) i) →
      τ (q 2) = q := fun q hq => funext fun i => by
    by_cases h : i.val < 2
    · simp only [τ, if_pos h, ← hconst, ← hq i h, projIcc_val]
    · obtain rfl : i = 2 := Fin.ext (by have := i.isLt; omega)
      simp only [τ, if_neg h, projIcc_val]
  have hpp := hfix p (he.self_of_nhds.1 hp)
  have h1 : ∀ᶠ t in 𝓝 (p 2 : ℝ), ∀ i : Fin 3, i.val < 2 → f (fun _ => t) i ∈ Ioo (0 : ℝ) 1 :=
    eventually_all.2 fun i => by
      by_cases h : i.val < 2
      · have hc : Continuous fun t : ℝ => f (fun _ => t) i :=
          (continuous_apply i).comp (hf.continuous.comp (continuous_pi fun _ => continuous_id))
        have := he.self_of_nhds.1 hp i h
        rw [hconst] at this
        exact ((hc.tendsto' _ _ this.symm).eventually (isOpen_Ioo.eventually_mem
          (H.boundary p i (by rw [hp]; exact h)))).mono fun t ht _ => ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 := (hτ.tendsto' _ _ hpp).eventually (he.and (H.eventually_mem_dimStratum p))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨{q | (dim q = 1 ↔ ∀ i : Fin 3, i.val < 3 - 1 → (q i : ℝ) = f (fun l => (q l : ℝ)) i) ∧
    |(q 2 : ℝ) - p 2| < ε}, he.and ?_, ε, hε, τ, hτ, hpp, fun t ht htε => ?_,
    fun q hq hq1 => ⟨hq.2, hfix q (hq.1.1 hq1)⟩⟩
  · have hc : Continuous fun q : Fin 3 → I => |(q 2 : ℝ) - p 2| := by fun_prop
    exact (hc.tendsto' p 0 (by simp)).eventually (gt_mem_nhds hε)
  · obtain ⟨hi, he', hm⟩ := hball t (by rwa [Metric.mem_ball, Real.dist_eq])
    have h2t : (τ t 2 : ℝ) = t := by
      simp only [τ]
      rw [if_neg (by decide), projIcc_of_mem _ ht]
    refine ⟨hm (hp ▸ he'.2 fun i h => ?_), h2t⟩
    rw [hconst, h2t]
    simp only [τ, if_pos h]
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self (hi i h))]

/-- **The height is injective on each line.** -/
theorem injOn_height (hp : dim p = 1) :
    InjOn (fun q : Fin 3 → I => (q 2 : ℝ)) (dimStratum dim p) := by
  refine TangleGeneral.injOn_of_localSection isPreconnected_connectedComponentIn fun y hy => ?_
  obtain ⟨W, hW, ε, hε, τ, hτ, -, hs, hw⟩ :=
    H.exists_lineSection ((dim_eq_of_mem_dimStratum hy).trans hp)
  rw [dimStratum_eq_of_mem hy] at hs
  refine ⟨W, hW, Icc 0 1 ∩ Metric.ball (y 2 : ℝ) ε, τ,
    ordConnected_Icc.inter (convex_ball _ _).ordConnected, hτ.continuousOn, fun t ht =>
      hs t ht.1 (by simpa [Real.dist_eq] using ht.2), fun q hq => ?_⟩
  have h := hw q hq.2 ((dim_eq_of_mem_dimStratum hq.1).trans hp)
  exact ⟨⟨(q 2).2, by simpa [Real.dist_eq] using h.1⟩, h.2⟩

/-- A line that ends at a vertex never reaches its height. -/
theorem height_ne_of_mem_closure (hp : dim p = 1) (hν : dim ν = 0)
    (hcl : ν ∈ closure (dimStratum dim p)) {q : Fin 3 → I} (hq : q ∈ dimStratum dim p) :
    q 2 ≠ ν 2 := fun h => by
  obtain ⟨W, hW, ε, hε, τ, hτ, hτq, hs, -⟩ :=
    H.exists_lineSection ((dim_eq_of_mem_dimStratum hq).trans hp)
  rw [dimStratum_eq_of_mem hq] at hs
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : Continuous fun x : Fin 3 → I => (x 2 : ℝ) := by fun_prop
  have h1 : Tendsto (fun x : Fin 3 → I => τ (x 2)) (𝓝[dimStratum dim p] ν) (𝓝 q) :=
    ((hτ.comp hc).tendsto' ν q (by simp only [Function.comp_apply, ← h, hτq])).mono_left
      nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[dimStratum dim p] ν, τ (x 2) = x := by
    have hd : ∀ᶠ x : Fin 3 → I in 𝓝 ν, |(x 2 : ℝ) - q 2| < ε :=
      ((by fun_prop : Continuous fun x : Fin 3 → I => |(x 2 : ℝ) - q 2|).tendsto' ν 0
        (by simp [h])).eventually (gt_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd] with x hx hxε
    have := hs _ (x 2).2 hxε
    exact H.injOn_height hp this.1 hx this.2
  have h3 := tendsto_nhds_unique (h1.congr' h2) (tendsto_id.mono_left nhdsWithin_le_nhds)
  have := dim_eq_of_mem_dimStratum hq
  rw [h3] at this
  omega

/-- A line that ends at a vertex stays above it or below it. -/
theorem height_lt_iff_of_mem_closure (hp : dim p = 1) (hν : dim ν = 0)
    (hcl : ν ∈ closure (dimStratum dim p)) {q : Fin 3 → I} (hq : q ∈ dimStratum dim p) :
    q 2 < ν 2 ↔ p 2 < ν 2 := by
  have hO := (isPreconnected_connectedComponentIn.image (fun x : Fin 3 → I => x 2)
    (continuous_apply 2).continuousOn (s := dimStratum dim p)).ordConnected
  have hn : ν 2 ∉ (fun x : Fin 3 → I => x 2) '' dimStratum dim p := by
    rintro ⟨x, hx, e⟩
    exact H.height_ne_of_mem_closure hp hν hcl hx e
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h'
  · exact hn (hO.out ⟨q, hq, rfl⟩ ⟨p, mem_dimStratum p, rfl⟩ ⟨h.le, not_lt.1 h'⟩)
  · exact hn (hO.out ⟨p, mem_dimStratum p, rfl⟩ ⟨q, hq, rfl⟩ ⟨h.le, not_lt.1 h'⟩)

/-- **A line that ends at a vertex crosses every box around it**: it meets each height of the box on
its side of the vertex. -/
theorem exists_mem_dimStratum_of_box {r : Fin 3 → ℝ} (hr : ∀ i, 0 < r i) (hν : dim ν = 0)
    (hiso : ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν i| ≤ r i) → dim q = 0 → q = ν)
    (hside : ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν i| ≤ r i) →
      ∀ i : Fin 3, i.val < 3 - dim q → |(q i : ℝ) - ν i| < r i)
    (hp : dim p = 1) (hcl : ν ∈ closure (dimStratum dim p)) {t : I} (ht : |(t : ℝ) - ν 2| ≤ r 2)
    (hne : t ≠ ν 2) (hlt : t < ν 2 ↔ p 2 < ν 2) :
    ∃ q ∈ dimStratum dim p, (∀ i, |(q i : ℝ) - ν i| ≤ r i) ∧ q 2 = t := by
  set S := dimStratum dim p
  set B : Set (Fin 3 → I) := {q | ∀ i, |(q i : ℝ) - ν i| ≤ r i}
  have hBc : IsClosed B := by
    simp only [B, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have htν : 0 < |(t : ℝ) - ν 2| := abs_pos.2 (sub_ne_zero.2 fun h => hne (Subtype.ext h))
  -- a point of the line in the box, nearer to the vertex than `t`
  obtain ⟨x, hx, hxS⟩ : ∃ x : Fin 3 → I, ((∀ i, |(x i : ℝ) - ν i| < r i) ∧
      |(x 2 : ℝ) - ν 2| < |(t : ℝ) - ν 2|) ∧ x ∈ S := by
    refine (mem_closure_iff_nhds.1 hcl _ (Filter.inter_mem (eventually_all.2 fun i => ?_) ?_))
    · exact ((by fun_prop : Continuous fun x : Fin 3 → I => |(x i : ℝ) - ν i|).tendsto' ν 0
        (by simp)).eventually (gt_mem_nhds (hr i))
    · exact ((by fun_prop : Continuous fun x : Fin 3 → I => |(x 2 : ℝ) - ν 2|).tendsto' ν 0
        (by simp)).eventually (gt_mem_nhds htν)
  have hxt : t < ν 2 ↔ x 2 < ν 2 := hlt.trans (H.height_lt_iff_of_mem_closure hp hν hcl hxS).symm
  have hxν := H.height_ne_of_mem_closure hp hν hcl hxS
  -- the heights in between
  have hJ : ∀ s ∈ uIcc t (x 2), s ≠ ν 2 ∧ |(s : ℝ) - ν 2| ≤ r 2 := fun s hs => by
    have hs' : ((t : ℝ) ≤ s ∧ (s : ℝ) ≤ x 2) ∨ (x 2 : ℝ) ≤ s ∧ (s : ℝ) ≤ t := mem_uIcc.1 hs
    have hxr := hx.2
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (t : ℝ) < ν 2 := h
      have h2 : (x 2 : ℝ) < ν 2 := hxt.1 h
      rw [abs_of_neg (sub_neg.2 h1)] at hxr ht
      rw [abs_of_neg (sub_neg.2 h2)] at hxr
      have h3 : (s : ℝ) < ν 2 := by rcases hs' with h | h <;> linarith
      refine ⟨ne_of_lt h3, ?_⟩
      rw [abs_of_neg (sub_neg.2 h3)]
      rcases hs' with h | h <;> linarith
    · have h1 : (ν 2 : ℝ) < t := h
      have h2 : (ν 2 : ℝ) < x 2 :=
        lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hxt.2 h')) fun h' => hxν (Subtype.ext h'.symm)
      rw [abs_of_pos (sub_pos.2 h1)] at hxr ht
      rw [abs_of_pos (sub_pos.2 h2)] at hxr
      have h3 : (ν 2 : ℝ) < s := by rcases hs' with h | h <;> linarith
      refine ⟨ne_of_gt h3, ?_⟩
      rw [abs_of_pos (sub_pos.2 h3)]
      rcases hs' with h | h <;> linarith
  suffices h : uIcc t (x 2) ⊆ (fun q : Fin 3 → I => q 2) '' (S ∩ B) by
    obtain ⟨q, hq, e⟩ := h left_mem_uIcc
    exact ⟨q, hq.1, hq.2, e⟩
  have := Subtype.preconnectedSpace (isPreconnected_uIcc (a := t) (b := x 2))
  have hclopen : IsClopen {s : uIcc t (x 2) | s.1 ∈ (fun q : Fin 3 → I => q 2) '' (S ∩ B)} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
    · have e : {s : uIcc t (x 2) | s.1 ∈ (fun q : Fin 3 → I => q 2) '' (S ∩ B)} =
          Subtype.val ⁻¹' ((fun q : Fin 3 → I => q 2) '' (closure S ∩ B)) := by
        refine Subset.antisymm
          (fun s hs => image_mono (inter_subset_inter_left _ subset_closure) hs) ?_
        rintro s ⟨q, hq, e⟩
        refine ⟨q, ⟨?_, hq.2⟩, e⟩
        have h1 := (H.frontier q p ⟨q, mem_dimStratum q, hq.1⟩).1
        have h0 : dim q ≠ 0 := fun h => (hJ s s.2).1 (by rw [← e, hiso q hq.2 h])
        exact mem_dimStratum_of_mem_closure hq.1 (by omega)
      rw [e]
      exact ((isClosed_closure.inter hBc).isCompact.image
        (continuous_apply 2)).isClosed.preimage continuous_subtype_val
    · rintro ⟨s, hs⟩ ⟨q, hq, e⟩
      have hq1 : dim q = 1 := (dim_eq_of_mem_dimStratum hq.1).trans hp
      obtain ⟨W, -, ε, hε, τ, hτ, hτq, hsec, -⟩ := H.exists_lineSection hq1
      rw [dimStratum_eq_of_mem hq.1] at hsec
      have e' : q 2 = s := e
      have h1 : ∀ᶠ u : uIcc t (x 2) in 𝓝 ⟨s, hs⟩, |((u : I) : ℝ) - q 2| < ε :=
        ((by fun_prop : Continuous fun u : uIcc t (x 2) => |((u : I) : ℝ) - q 2|).tendsto' _ 0
          (by simp [e'])).eventually (gt_mem_nhds hε)
      have h2 : ∀ᶠ u : uIcc t (x 2) in 𝓝 ⟨s, hs⟩, ∀ i : Fin 3, i.val < 2 →
          |(τ (u : I) i : ℝ) - ν i| < r i := eventually_all.2 fun i => by
        by_cases hi : i.val < 2
        · refine (((by fun_prop : Continuous fun u : uIcc t (x 2) => |(τ (u : I) i : ℝ) - ν i|
            ).tendsto' _ |(q i : ℝ) - ν i| ?_).eventually
              (gt_mem_nhds (hside q hq.2 i (by rw [hq1]; exact hi)))).mono fun u hu _ => hu
          show |(τ (s : ℝ) i : ℝ) - ν i| = _
          rw [← e', hτq]
        · exact Eventually.of_forall fun _ h => absurd h hi
      filter_upwards [h1, h2] with u hu1 hu2
      have h3 := hsec _ (u : I).2 hu1
      refine ⟨τ (u : I), ⟨h3.1, fun i => ?_⟩, Subtype.ext h3.2⟩
      by_cases hi : i.val < 2
      · exact (hu2 i hi).le
      · obtain rfl : i = 2 := Fin.ext (by have := i.isLt; omega)
        rw [h3.2]
        exact (hJ u u.2).2
  exact fun s hs => (Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨⟨x 2, right_mem_uIcc⟩, x,
    ⟨hxS, fun i => (hx.1 i).le⟩, rfl⟩) ⟨s, hs⟩ :)

end CategoryTheory.IsGraphStratification

end
