/-
The chain dual to a cocycle that is supported next to a subcomplex.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Colour

/-!
# Dual chains

In a coloured complex let a cocycle of the pair vanish on the triangles that have no vertex in a
set `A` of vertices, closed downwards in the order of colours, as the derived subcomplex of a
2-dimensional polyhedron is.  The dual chain gives a triangle of `A` the sum of the cocycle round
it.  It is a cycle, and the products with any cocycle are its values on that cycle.

## Main results

* `SimplicialCochain.cupSum_eq_dualChain`: the products are the values on the dual chain.
* `SimplicialCochain.isFrontCycle_dualChain`: the dual chain is a cycle.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Equiv

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

open Classical in
/-- The triangles with the colours `0, 1, 2` whose vertices lie in `A`. -/
def fronts (hK : K.faces.Finite) (col : E → Fin 5) (A : Set E) : Finset (Fin 3 → E) :=
  {t ∈ listings 2 hK | ∀ i, t i ∈ A ∧ (col (t i) : ℕ) = i}

/-- The sum of `φ` on the back triangles of the coloured 4-simplices with the front `t`. -/
def dualChain (hK : K.faces.Finite) (c : (Fin 5 → E) → ℤ) (col : E → Fin 5)
    (φ : (Fin 3 → E) → ℝ) (t : Fin 3 → E) : ℝ :=
  ∑ v ∈ listings 4 hK with col ∘ v = id ∧ ![v 0, v 1, v 2] = t, (c v : ℝ) * φ ![v 2, v 3, v 4]

/-- A function on triangles whose sums round the edges vanish. -/
def IsFrontCycle (S : Finset (Fin 3 → E)) (n : (Fin 3 → E) → ℝ) : Prop :=
  ∀ (j : Fin 3) (g : Fin 2 → E), ∑ t ∈ S with t ∘ j.succAbove = g, n t = 0

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- Weights that cancel on each fibre of a map are orthogonal to its pullbacks. -/
theorem sum_mul_comp_eq_zero {ι κ : Type*} [DecidableEq κ] {S : Finset ι} {w : ι → ℝ} {p : ι → κ}
    (hw : ∀ k, ∑ t ∈ S with p t = k, w t = 0) (f : κ → ℝ) : ∑ t ∈ S, w t * f (p t) = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := p) (t := S.image p) fun t ht => mem_image_of_mem _ ht]
  refine sum_eq_zero fun k _ => ?_
  rw [sum_congr rfl (g := fun t => w t * f k) fun t ht => by rw [(mem_filter.1 ht).2],
    ← sum_mul, hw k, zero_mul]

theorem mem_fronts {hK : K.faces.Finite} {col : E → Fin 5} {A : Set E} {t : Fin 3 → E} :
    t ∈ fronts hK col A ↔ K.IsOrderedFace t ∧ ∀ i, t i ∈ A ∧ (col (t i) : ℕ) = i := by
  classical
  simp [fronts]

variable {col : E → Fin 5} {A : Set E}

/-- A face whose colours are distinct is listed with distinct colours. -/
theorem injective_col_comp (hinj : ∀ s ∈ K.faces, Set.InjOn col s) {n : ℕ}
    {v : Fin (n + 1) → E} (hv : K.IsOrderedFace v) : Function.Injective (col ∘ v) :=
  fun _ _ h => hv.1 (hinj _ hv.2 (by simp) (by simp) h)

variable {hK : K.faces.Finite} {φ : (Fin 3 → E) → ℝ}
  (hdown : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, col x < col y → y ∈ A → x ∈ A)
  (hsupp : ∀ u, (∀ i, u i ∉ A) → φ u = 0)
include hdown hsupp

/-- A coloured 4-simplex on whose back triangle `φ` does not vanish has its front in `A`. -/
theorem front_mem_fronts {v : Fin 5 → E} (hv : K.IsOrderedFace v) (hvc : col ∘ v = id)
    (hne : φ ![v 2, v 3, v 4] ≠ 0) : ![v 0, v 1, v 2] ∈ fronts hK col A := by
  have hc : ∀ i, col (v i) = i := fun i => congrFun hvc i
  have hd : ∀ i j, i < j → v j ∈ A → v i ∈ A := fun i j hij hj =>
    hdown _ hv.2 (v i) (by simp) (v j) (by simp) (by rwa [hc, hc]) hj
  have h2 : v 2 ∈ A := by
    by_contra h
    refine hne (hsupp _ fun i => ?_)
    fin_cases i
    · exact h
    · exact fun h' => h (hd 2 3 (by decide) h')
    · exact fun h' => h (hd 2 4 (by decide) h')
  refine mem_fronts.2 ⟨?_, fun i => ?_⟩
  · convert isOrderedFace_comp hv (e := (![0, 1, 2] : Fin 3 → Fin 5)) (by decide) using 1
    funext i; fin_cases i <;> rfl
  · fin_cases i
    · exact ⟨hd 0 2 (by decide) h2, congrArg Fin.val (hc 0)⟩
    · exact ⟨hd 1 2 (by decide) h2, congrArg Fin.val (hc 1)⟩
    · exact ⟨h2, congrArg Fin.val (hc 2)⟩

variable {ω : K.Orientation 4} (hinj : ∀ s ∈ K.faces, Set.InjOn col s)
  (hφ : φ ∈ cocycles K (K.boundary 4) 2)
include hinj hφ

/-- **The products as values on a chain.** -/
theorem cupSum_eq_dualChain {χ : (Fin 3 → E) → ℝ} (hχ : IsAlternating χ)
    (hχc : ∀ u, K.IsOrderedFace u → coboundary E 2 χ u = 0) :
    cupSum hK ω.toFun χ φ =
      120 * ∑ t ∈ fronts hK col A, χ t * dualChain hK ω.toFun col φ t := by
  classical
  rw [cupSum_eq_colourSum (fun v hv => injective_col_comp hinj hv) hχ hχc hφ, colourSum]
  congr 1
  simp only [dualChain, mul_sum]
  rw [filter_congr (q := fun v => col ∘ v = id) fun v _ => by simp]
  rw [← sum_filter_of_ne (p := fun v => ![v 0, v 1, v 2] ∈ fronts hK col A) fun v hv hne =>
      front_mem_fronts hdown hsupp (mem_listings.1 (mem_filter.1 hv).1) (mem_filter.1 hv).2
        (right_ne_zero_of_mul (right_ne_zero_of_mul hne)),
    ← sum_fiberwise_of_maps_to (g := fun v : Fin 5 → E => ![v 0, v 1, v 2])
      fun v hv => (mem_filter.1 hv).2]
  refine sum_congr rfl fun t ht => sum_congr ?_ fun v hv => ?_
  · ext v
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2 ▸ ht⟩, h.2.2⟩⟩
  · rw [(mem_filter.1 hv).2.2]
    ring

omit hφ in
/-- The dual chain adds up to zero round an edge ending at a triangle's last vertex, and round
every edge if `φ` is closed. -/
theorem sum_dualChain_eq_zero (hφ : φ ∈ cochains K (K.boundary 4) 2) (j : Fin 3) (g : Fin 2 → E)
    (hc : j = 2 → ∀ u, K.IsOrderedFace u → coboundary E 2 φ u = 0) :
    ∑ t ∈ fronts hK col A with t ∘ j.succAbove = g, dualChain hK ω.toFun col φ t = 0 := by
  classical
  let f : (Fin 4 → E) → ℝ := fun h => if ![h 0, h 1] = g then φ ![h 1, h 2, h 3] else 0
  have hom : ∀ i : Fin 5, ∑ v ∈ listings 4 hK with col ∘ v = id,
      (ω.toFun v : ℝ) * f (v ∘ i.succAbove) = 0 := fun i =>
    sum_omit_of_colour (fun v hv => injective_col_comp hinj hv) ω 1 i f fun h hh => by
      simp only [f]
      split_ifs
      · refine hφ.2.2 _ ?_
        convert isOrderedFace_comp hh (Fin.succ_injective 3) using 1
        funext k; fin_cases k <;> rfl
      · rfl
  have e : ∑ t ∈ fronts hK col A with t ∘ j.succAbove = g, dualChain hK ω.toFun col φ t =
      ∑ v ∈ listings 4 hK with col ∘ v = id,
        (ω.toFun v : ℝ) *
          if ![v 0, v 1, v 2] ∘ j.succAbove = g then φ ![v 2, v 3, v 4] else 0 := by
    simp only [dualChain]
    rw [sum_comm' (s := {t ∈ fronts hK col A | t ∘ j.succAbove = g})
      (t' := {v ∈ listings 4 hK | col ∘ v = id ∧ ![v 0, v 1, v 2] ∈ fronts hK col A ∧
        ![v 0, v 1, v 2] ∘ j.succAbove = g})
      (s' := fun v => {![v 0, v 1, v 2]}) fun t v => ?_]
    · simp only [mul_ite, mul_zero]
      rw [← sum_filter, filter_filter]
      simp only [sum_singleton]
      refine sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun _ _ => rfl
      · simp only [mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.2⟩
      · simp only [mem_sdiff, mem_filter, not_and] at hv
        by_contra hne
        exact hv.2 hv.1.1 hv.1.2.1 (front_mem_fronts hdown hsupp (mem_listings.1 hv.1.1) hv.1.2.1
          (right_ne_zero_of_mul hne)) hv.1.2.2
    · simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨ht, htg⟩, hv, hvc, rfl⟩; exact ⟨rfl, hv, hvc, ht, htg⟩
      · rintro ⟨rfl, hv, hvc, ht, htg⟩; exact ⟨⟨ht, htg⟩, hv, hvc, rfl⟩
  rw [e]
  have hfr : ∀ v : Fin 5 → E, (![v 0, v 1, v 2] ∘ (0 : Fin 3).succAbove = ![v 1, v 2]) ∧
      (![v 0, v 1, v 2] ∘ (1 : Fin 3).succAbove = ![v 0, v 2]) ∧
        ![v 0, v 1, v 2] ∘ (2 : Fin 3).succAbove = ![v 0, v 1] := fun v =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  have h0 := hom 0
  have h1 := hom 1
  have h2 := hom 2
  have h3 := hom 3
  have h4 := hom 4
  simp only [f, Function.comp_apply, show (0 : Fin 5).succAbove = ![1, 2, 3, 4] by decide,
    show (1 : Fin 5).succAbove = ![0, 2, 3, 4] by decide,
    show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide,
    show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide,
    show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide, Matrix.cons_val] at h0 h1 h2 h3 h4
  fin_cases j <;> simp only [Fin.reduceFinMk, (hfr _).1, (hfr _).2.1, (hfr _).2.2]
  · exact h0
  · exact h1
  · rw [sum_congr rfl (g := fun v =>
      ((ω.toFun v : ℝ) * if ![v 0, v 1] = g then φ ![v 1, v 3, v 4] else 0) -
      ((ω.toFun v : ℝ) * if ![v 0, v 1] = g then φ ![v 1, v 2, v 4] else 0) +
      ((ω.toFun v : ℝ) * if ![v 0, v 1] = g then φ ![v 1, v 2, v 3] else 0)) fun v hv => ?_,
      sum_add_distrib, sum_sub_distrib]
    · exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) h2 h3) h4).trans (by norm_num)
    split_ifs with hv'
    · have h := hc rfl _ (isOrderedFace_comp (mem_listings.1 (mem_filter.1 hv).1)
        (Fin.succ_injective 4))
      rw [coboundary_apply, Fin.sum_univ_four,
        show (v ∘ Fin.succ) ∘ (0 : Fin 4).succAbove = ![v 2, v 3, v 4] by
          funext k; fin_cases k <;> rfl,
        show (v ∘ Fin.succ) ∘ (1 : Fin 4).succAbove = ![v 1, v 3, v 4] by
          funext k; fin_cases k <;> rfl,
        show (v ∘ Fin.succ) ∘ (2 : Fin 4).succAbove = ![v 1, v 2, v 4] by
          funext k; fin_cases k <;> rfl,
        show (v ∘ Fin.succ) ∘ (3 : Fin 4).succAbove = ![v 1, v 2, v 3] by
          funext k; fin_cases k <;> rfl] at h
      norm_num at h
      linear_combination (ω.toFun v : ℝ) * h
    · simp

/-- **The dual chain is a cycle.** -/
theorem isFrontCycle_dualChain :
    IsFrontCycle (fronts hK col A) (dualChain hK ω.toFun col φ) :=
  fun j g => sum_dualChain_eq_zero hdown hsupp hinj hφ.1 j g fun _ => hφ.2

end SimplicialCochain
