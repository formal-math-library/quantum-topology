/-
The fibre integral of a graph with symmetric edge forms collapsing at an interior point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.MovingPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Reflection
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction

/-!
# The fibre integral of a graph

Let `n ≥ 2` be even and let a graph without loops have three or more points, edges of symmetric
forms.  If a point has at most one edge it moves alone and the product vanishes.  If it has two,
its reflection in the middle of their other ends keeps the product and reverses the orientation.
Otherwise the degree of the product exceeds the dimension.

## Main results

* `QuantisationTheory.BVBFV.integral_interiorFaceValue_symmetric_eq_zero`: **the integral is zero.**
-/

open Set Filter Function Module MeasureTheory
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j q : ℕ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}

/-- Reflecting in the middle of `a` and `c` is reflecting in the middle of `c` and `a`. -/
theorem clusterReflection_comm (v a c : Fin (j + 2)) :
    clusterReflection (n := n) v a c = clusterReflection v c a := by
  have h : reflectedPoint (n := n) v a c = reflectedPoint v c a :=
    funext fun w => by simp only [reflectedPoint, add_comm (relativePoint a)]
  simp only [clusterReflection, h]

/-- The forms of a list of edges. -/
abbrev edgeList {m : ℕ} (β : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ)
    (ε : ℝ) (u : ConfigurationVector n j 1) (es : List (Fin (j + 2) × Fin (j + 2))) :
    List (HomForm (InteriorSpace n j)) :=
  es.map fun e => ⟨m, edgeTerm β ε u e⟩

/-- Factors of one even degree may be reordered. -/
theorem wedgeValue_edgeList_perm {m : ℕ} (hm : Even m)
    {β : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
    {es es' : List (Fin (j + 2) × Fin (j + 2))} (h : es.Perm es') (ε : ℝ)
    (u : ConfigurationVector n j 1) {N : ℕ} (w : Fin N → InteriorSpace n j) :
    wedgeValue (edgeList β ε u es) w = wedgeValue (edgeList β ε u es') w := by
  induction h generalizing N with
  | nil => rfl
  | @cons x l l' hp ih =>
    simpa using wedgeValue_cons_congr (⟨m, edgeTerm β ε u x⟩ : HomForm (InteriorSpace n j))
      (c := 1) (degreeSum_perm (hp.map fun e => (⟨m, edgeTerm β ε u e⟩ : HomForm _)))
      (fun M v => (ih v).trans (one_mul _).symm) w
  | swap x y l =>
    simp only [edgeList, List.map_cons]
    rw [wedgeValue_swap]
    show (-1) ^ (m * m) * _ = _
    rw [(hm.mul_right m).neg_one_pow, one_mul]
  | trans _ _ ih ih' => exact (ih w).trans (ih' w)

variable {m m' : ℕ}
  {β : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
  {δβ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ}
  {γ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m']→L[ℝ] ℝ}
  {δγ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m']→L[ℝ] ℝ}

/-- The form of the base point less that of an edge. -/
theorem baseForm_sub_edgeTerm {ε : ℝ} {u : ConfigurationVector n j 1}
    (e : Fin (j + 2) × Fin (j + 2)) :
    baseForm δβ - edgeTerm β ε u e = (-1 : ℝ) • edgeTerm β ε u e + (1 : ℝ) • baseForm δβ := by
  rw [neg_one_smul, one_smul, sub_eq_neg_add]

/-- Edges away from the reflected point. -/
theorem map_comp_edgeList (hβ : IsSymmetricEdgeForm β δβ) {w a c : Fin (j + 2)}
    {es : List (Fin (j + 2) × Fin (j + 2))} (hes : ∀ e ∈ es, e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w)
    {ε ε' : ℝ} (hε' : ε' * ε' = 1) {u : ConfigurationVector n j 1}
    (hu : u ∈ positionsDomain (clusterReflection (n := n) w a c) ε ε') :
    (edgeList β ε' (positionsChange (clusterReflection w a c) ε ε' u) es).map
        (·.comp (reflectionTransport (clusterReflection w a c) ε ε' u)) =
      edgeList β ε u es := by
  rw [List.map_map]
  exact List.map_congr_left fun e he => Sigma.ext rfl (heq_of_eq
    (comp_reflectionTransport_of_ne hβ hε' hu.2.1 hu.1 (hes e he).1 (hes e he).2.1 (hes e he).2.2))

/-- **The reflection exchanges the forms of the two edges at the point.** -/
theorem wedgeValue_pair_eq_det_mul (hβ : IsSymmetricEdgeForm β δβ)
    (hγ : IsSymmetricEdgeForm γ δγ) (hj : 1 ≤ j) {w a c : Fin (j + 2)} (ha : a ≠ w) (hc : c ≠ w)
    {L L' : List (HomForm (InteriorSpace n j))} {ε ε' : ℝ} (hε : ε * ε = 1) (hε' : ε' * ε' = 1)
    {u : ConfigurationVector n j 1}
    (hu : u ∈ positionsDomain (clusterReflection (n := n) w a c) ε ε')
    (hL : ∀ b ∈ L, ∃ (p : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin p]→L[ℝ] ℝ),
      (∀ w, w ≠ 0 → ∀ (v : Fin p → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin p) (c : ℝ), v i = (0, c • w) → θ w v = 0) ∧
      ∃ e : Fin (j + 2) × Fin (j + 2),
        b = ⟨p, edgeTerm θ ε u e⟩ ∧ e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w)
    (hLL : L'.map (·.comp (reflectionTransport (clusterReflection w a c) ε ε' u)) = L)
    (z : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (positionsChangeDeriv (clusterReflection w a c) ε ε' u).det *
        wedgeValue
          (⟨m, edgeTerm β ε' (positionsChange (clusterReflection w a c) ε ε' u) (a, w)⟩ ::
            ⟨m', edgeTerm γ ε' (positionsChange (clusterReflection w a c) ε ε' u) (c, w)⟩ :: L')
          (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
            fun i => (0, interiorFrame n j i)) =
      wedgeValue (⟨m, edgeTerm β ε u (c, w)⟩ :: ⟨m', edgeTerm γ ε u (a, w)⟩ :: L)
        (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
          fun i => (0, interiorFrame n j i)) := by
  obtain ⟨hinj, hρ, -⟩ := hu
  have hA : (edgeTerm β ε' (positionsChange (clusterReflection w a c) ε ε' u) (a, w)
      ).compContinuousLinearMap (reflectionTransport (clusterReflection w a c) ε ε' u) =
      (-1 : ℝ) • edgeTerm β ε u (c, w) + (1 : ℝ) • baseForm δβ :=
    (comp_reflectionTransport_left hβ hε' hρ hinj ha hc).trans (baseForm_sub_edgeTerm (c, w))
  have hC : (edgeTerm γ ε' (positionsChange (clusterReflection w a c) ε ε' u) (c, w)
      ).compContinuousLinearMap (reflectionTransport (clusterReflection w a c) ε ε' u) =
      (-1 : ℝ) • edgeTerm γ ε u (a, w) + (1 : ℝ) • baseForm δγ := by
    rw [clusterReflection_comm w a c] at hρ ⊢
    exact (comp_reflectionTransport_left hγ hε' hρ hinj hc ha).trans
      (baseForm_sub_edgeTerm (a, w))
  rw [det_mul_wedgeValue_eq, List.map_cons, List.map_cons, hLL]
  simp only [HomForm.comp, hA, hC]
  rw [wedgeValue_pair_reduce hβ hγ (fun h => by simp [h] at hε) hj hinj hc ha hL]
  ring

/-- **A function which is a multiple of the two products exchanged by the reflection has no
integral.** -/
theorem integral_exchanged_eq_zero (hn : Even n) (hβ : IsSymmetricEdgeForm β δβ)
    (hγ : IsSymmetricEdgeForm γ δγ) (hj : 1 ≤ j) {w a c : Fin (j + 2)} (ha : a ≠ w) (hc : c ≠ w)
    (L : ℝ → ConfigurationVector n j 1 → List (HomForm (InteriorSpace n j)))
    (hL : ∀ ε u, ∀ b ∈ L ε u, ∃ (p : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin p]→L[ℝ] ℝ),
      (∀ w, w ≠ 0 → ∀ (v : Fin p → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin p) (c : ℝ), v i = (0, c • w) → θ w v = 0) ∧
      ∃ e : Fin (j + 2) × Fin (j + 2),
        b = ⟨p, edgeTerm θ ε u e⟩ ∧ e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w)
    (hLL : ∀ ε ε' : ℝ, ε' * ε' = 1 →
      ∀ u ∈ positionsDomain (clusterReflection (n := n) w a c) ε ε',
        (L ε' (positionsChange (clusterReflection w a c) ε ε' u)).map
          (·.comp (reflectionTransport (clusterReflection w a c) ε ε' u)) = L ε u)
    (z : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (K : ℝ)
    {f : ℝ → ConfigurationVector n j 1 → ℝ}
    (hint : ∀ ε : ℝ, ε * ε = 1 → IntegrableOn (f ε) (interiorDomain ε))
    (hf : ∀ ε : ℝ, ε * ε = 1 → ∀ u, Injective (interiorRelative ε u) → f ε u = K *
      (wedgeValue (⟨m, edgeTerm β ε u (a, w)⟩ :: ⟨m', edgeTerm γ ε u (c, w)⟩ :: L ε u)
          (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
            fun i => (0, interiorFrame n j i)) +
        wedgeValue (⟨m, edgeTerm β ε u (c, w)⟩ :: ⟨m', edgeTerm γ ε u (a, w)⟩ :: L ε u)
          (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
            fun i => (0, interiorFrame n j i)))) :
    (∫ u in interiorDomain 1, f 1 u) - ∫ u in interiorDomain (-1), f (-1) u = 0 := by
  refine integral_interiorDomain_eq_zero_of_involution (L := clusterReflection (n := n) w a c)
    (clusterReflection_involutive ha hc) (det_clusterReflection hn ha hc)
    hint fun ε ε' hε hε' u hu => ?_
  have h₁ := wedgeValue_pair_eq_det_mul hβ hγ hj ha hc hε hε' hu (hL ε u) (hLL ε ε' hε' u hu) z
  have hu' : u ∈ positionsDomain (clusterReflection (n := n) w c a) ε ε' :=
    clusterReflection_comm (n := n) w a c ▸ hu
  have h₂ := wedgeValue_pair_eq_det_mul hβ hγ hj hc ha hε hε' hu' (hL ε u)
    (L' := L ε' (positionsChange (clusterReflection w a c) ε ε' u))
    (by rw [← clusterReflection_comm w a c]; exact hLL ε ε' hε' u hu) z
  rw [← clusterReflection_comm w a c] at h₂
  rw [hf ε hε u hu.1, hf ε' hε' _ hu.2.2, ← h₁, ← h₂]
  ring

/-- The edges of a list, as factors. -/
theorem exists_edgeTerm_of_mem (hβ : IsSymmetricEdgeForm β δβ) {w : Fin (j + 2)}
    {es : List (Fin (j + 2) × Fin (j + 2))} (hes : ∀ e ∈ es, e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w)
    (ε : ℝ) (u : ConfigurationVector n j 1) :
    ∀ b ∈ edgeList β ε u es, ∃ (p : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin p]→L[ℝ] ℝ),
      (∀ w, w ≠ 0 → ∀ (v : Fin p → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin p) (c : ℝ), v i = (0, c • w) → θ w v = 0) ∧
      ∃ e : Fin (j + 2) × Fin (j + 2),
        b = ⟨p, edgeTerm θ ε u e⟩ ∧ e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w := fun b hb => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
  exact ⟨m, β, hβ.radial, e, rfl, hes e he⟩

/-- The two edges at a point with at most two. -/
theorem exists_two_edges_at {es : List (Fin (j + 2) × Fin (j + 2))} {w : Fin (j + 2)}
    {e₁ e₂ : Fin (j + 2) × Fin (j + 2)}
    (hI : es.filter (fun e => decide (e.1 = w ∨ e.2 = w)) = [e₁, e₂]) :
    ∃ rest, es.Perm (e₁ :: e₂ :: rest) ∧ (∀ e ∈ rest, e.1 ≠ w ∧ e.2 ≠ w) ∧
      (e₁.1 = w ∨ e₁.2 = w) ∧ (e₂.1 = w ∨ e₂.2 = w) := by
  refine ⟨es.filter (fun e => !decide (e.1 = w ∨ e.2 = w)), ?_, fun e he => ?_, ?_, ?_⟩
  · exact (List.filter_append_perm (fun e => decide (e.1 = w ∨ e.2 = w)) es).symm.trans
      (List.Perm.of_eq (by rw [hI]; rfl))
  · simpa [not_or] using (List.mem_filter.1 he).2
  · exact of_decide_eq_true (List.mem_filter.1 (hI.symm ▸ List.mem_cons_self : e₁ ∈ es.filter _)).2
  · exact of_decide_eq_true (List.mem_filter.1
      (hI.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self : e₂ ∈ es.filter _)).2

/-- Each edge has two ends. -/
theorem sum_countP_incident {N : ℕ} (es : List (Fin N × Fin N)) (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    ∑ w : Fin N, (es.filter fun e => e.1 = w ∨ e.2 = w).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hloop e List.mem_cons_self
    have h1 : ∀ w : Fin N, ((e :: es).filter fun e => e.1 = w ∨ e.2 = w).length =
        (if e.1 = w ∨ e.2 = w then 1 else 0) + (es.filter fun e => e.1 = w ∨ e.2 = w).length := by
      intro w
      by_cases h : e.1 = w ∨ e.2 = w
      · simp [h, add_comm]
      · simp [h]
    simp only [h1, Finset.sum_add_distrib, ih fun e he => hloop e (List.mem_cons_of_mem _ he),
      List.length_cons, Finset.sum_boole, Nat.cast_id]
    rw [show Finset.univ.filter (fun w => e.1 = w ∨ e.2 = w) = {e.1, e.2} by
      ext w; simp [eq_comm], Finset.card_pair he]
    omega

/-- **The fibre integral vanishes.** -/
theorem integral_interiorFaceValue_symmetric_eq_zero (hα : IsSymmetricEdgeForm α δ) (hn : Even n)
    (hn0 : n ≠ 0) (hj : 1 ≤ j) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (hint : ∀ ε : ℝ, ε * ε = 1 → IntegrableOn (interiorFaceValue α ε es v) (interiorDomain ε)) :
    (∫ u in interiorDomain 1, interiorFaceValue α 1 es v u) -
      ∫ u in interiorDomain (-1), interiorFaceValue α (-1) es v u = 0 := by
  classical
  have hn2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  -- it is enough that the product vanish pointwise
  have hpoint : (∀ ε : ℝ, ε ≠ 0 → ∀ u : ConfigurationVector n j 1,
      Injective (interiorRelative ε u) → interiorFaceValue α ε es v u = 0) →
      (∫ u in interiorDomain 1, interiorFaceValue α 1 es v u) -
        ∫ u in interiorDomain (-1), interiorFaceValue α (-1) es v u = 0 := fun h => by
    rw [setIntegral_eq_zero_of_forall_eq_zero
        (fun u (hu : u ∈ interiorDomain 1) => h 1 one_ne_zero u hu),
      setIntegral_eq_zero_of_forall_eq_zero
        (fun u (hu : u ∈ interiorDomain (-1)) => h (-1) (neg_ne_zero.2 one_ne_zero) u hu), sub_zero]
  by_cases hex : ∃ w, (es.filter fun e => e.1 = w ∨ e.2 = w).length ≤ 2
  · obtain ⟨w, hw⟩ := hex
    set p := fun e : Fin (j + 2) × Fin (j + 2) => decide (e.1 = w ∨ e.2 = w) with hp
    rcases hI : es.filter p with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, l⟩⟩⟩
    · -- no edge at `w`
      refine hpoint fun ε hε u hu => wedgeValue_eq_zero_of_moving hε hj hu w
        (x := EuclideanSpace.single 0 1) (by simp) (fun b hb => ?_) v
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      have h := List.filter_eq_nil_iff.1 hI e he
      simp only [hp, decide_eq_true_eq, not_or] at h
      exact Or.inr ⟨n, α, hα.radial, e, rfl, hloop e he, 0, by simp [h.1, h.2]⟩
    · -- one edge at `w`
      have he₁ : e₁ ∈ es := (List.mem_filter.1 (hI ▸ List.mem_singleton_self e₁)).1
      refine hpoint fun ε hε u hu => wedgeValue_eq_zero_of_moving hε hj hu w
        (x := interiorRelative ε u e₁.2 - interiorRelative ε u e₁.1)
        (sub_ne_zero.2 (hu.ne (hloop e₁ he₁).symm)) (fun b hb => ?_) v
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      by_cases h : e.1 = w ∨ e.2 = w
      · obtain rfl : e = e₁ := List.mem_singleton.1 (hI ▸ List.mem_filter.2 ⟨he, by simp [hp, h]⟩)
        rcases h with h | h
        · refine Or.inr ⟨n, α, hα.radial, e, rfl, hloop e he, -1, ?_⟩
          rw [if_pos h, if_neg fun h2 => hloop e he (h.trans h2.symm), zero_sub, neg_one_smul]
        · refine Or.inr ⟨n, α, hα.radial, e, rfl, hloop e he, 1, ?_⟩
          rw [if_pos h, if_neg fun h1 => hloop e he (h1.trans h.symm), sub_zero, one_smul]
      · obtain ⟨h1, h2⟩ := not_or.1 h
        exact Or.inr ⟨n, α, hα.radial, e, rfl, hloop e he, 0, by simp [h1, h2]⟩
    · -- two edges at `w`
      obtain ⟨rest, hperm, hrest', hv₁, hv₂⟩ := exists_two_edges_at hI
      have he₁ : e₁ ∈ es := hperm.mem_iff.2 (by simp)
      have he₂ : e₂ ∈ es := hperm.mem_iff.2 (by simp)
      have hrest : ∀ e ∈ rest, e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w := fun e he =>
        ⟨hloop e (hperm.mem_iff.2 (by simp [he])), hrest' e he⟩
      obtain ⟨a, ha, s, t, -, h₁⟩ := exists_edge_towards (n := n) (hloop e₁ he₁) hv₁
      obtain ⟨c, hc, s', t', -, h₂⟩ := exists_edge_towards (n := n) (hloop e₂ he₂) hv₂
      refine integral_exchanged_eq_zero hn hα hα hj ha hc (fun ε u => edgeList α ε u rest)
        (fun ε u => exists_edgeTerm_of_mem hα hrest ε u)
        (fun ε ε' hε' u hu => map_comp_edgeList hα hrest hε' hu) v (s * s' / 2) hint
        fun ε hε u hu => ?_
      refine (wedgeValue_edgeList_perm (m := n) (β := α) hn hperm ε u _).trans ?_
      simp only [edgeList, List.map_cons, h₁ hα hu, h₂ hα hu]
      rw [wedgeValue_pair_reduce hα hα (fun h => by simp [h] at hε) hj hu ha hc
          (exists_edgeTerm_of_mem hα hrest ε u) s t s' t' v,
        wedgeValue_swap ⟨n, edgeTerm α ε u (c, w)⟩]
      show _ = _ * (_ + (-1) ^ (n * n) * _)
      rw [(hn.mul_right n).neg_one_pow]
      ring
    · rw [hI] at hw
      simp at hw
  · -- three edges at each point: the degree exceeds the dimension
    push Not at hex
    refine hpoint fun ε _ u _ => ?_
    have hsum : 3 * (j + 2) ≤ 2 * es.length := by
      rw [← sum_countP_incident es hloop]
      calc 3 * (j + 2) = ∑ _w : Fin (j + 2), 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun w _ => hex w
    by_cases hdeg : degreeSum (es.map (interiorEdgeForm α ε u)) = q + (j * (n + 1) + 1 * n)
    swap
    · exact wedgeValue_of_degreeSum_ne hdeg _
    have hd : degreeSum (es.map (interiorEdgeForm α ε u)) = es.length * n := by
      rw [show es.map (interiorEdgeForm α ε u) = es.map (fun e => (⟨n, edgeTerm α ε u e⟩ :
        HomForm (InteriorSpace n j))) from rfl, degreeSum_map_mk]
      simp
    rw [hd] at hdeg
    have hq : n + 1 < q := by nlinarith
    unfold interiorFaceValue
    rw [← fibreContraction_apply]
    refine (fibreContraction q (interiorFrame n j)
      (es.map (interiorEdgeForm α ε u))).toAlternatingMap.map_linearDependent v fun hli => ?_
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace] at this
    omega

end QuantisationTheory.BVBFV
