/-
Products of reflections of hyperbolic 3-space in pairwise orthogonal planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Wall

/-!
# Reflections in pairwise orthogonal planes

The reflections of hyperbolic 3-space in finitely many pairwise orthogonal planes commute, and
their product subtracts from the linear coordinates of a point twice its components along the
normal vectors of the planes.

## Main definitions and results

* `ComparisonTheorems.RightAngled.mirror u K`: the product of the reflections in the planes of `K`.
* `ComparisonTheorems.RightAngled.value_mirror`: the linear functions of planes after this product.
* `ComparisonTheorems.RightAngled.mirror_mirror`: the products for two disjoint sets of planes.
-/

open Hyperbolic Hyperbolic.Wall

noncomputable section

namespace ComparisonTheorems.RightAngled

variable {ι : Type*} (u : ι → Wall)

/-- The planes of the finite set `K` are pairwise orthogonal. -/
def IsOrthogonal (K : Finset ι) : Prop :=
  (K : Set ι).Pairwise fun i j => (u i).inner (u j) = 0

/-- The product of the reflections in the planes of a finite set, in some order. -/
def mirror (K : Finset ι) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  (K.toList.map fun i => (u i).refl).prod

variable {u}

/-- A part of a set of pairwise orthogonal planes is one. -/
theorem IsOrthogonal.mono {K L : Finset ι} (h : IsOrthogonal u L) (hKL : K ⊆ L) :
    IsOrthogonal u K :=
  Set.Pairwise.mono (Finset.coe_subset.2 hKL) h

/-- The product of the reflections of a list of pairwise orthogonal planes: the linear functions of
planes and two of the linear coordinates. -/
theorem list_prod_apply {l : List ι} (hl : l.Nodup)
    (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (u i).inner (u j) = 0) (p : UpperHalfSpace) :
    (∀ v : Wall, v.value ((l.map fun i => (u i).refl).prod p) =
      v.value p - 2 * (l.map fun i => (u i).inner v * (u i).value p).sum) ∧
    coordD ((l.map fun i => (u i).refl).prod p) =
      coordD p + (l.map fun i => (u i).a * (u i).value p).sum ∧
    coordW ((l.map fun i => (u i).refl).prod p) =
      coordW p - (l.map fun i => (u i).b * (u i).value p).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2, h3⟩ := ih hl' fun j hj k hk => h j (List.mem_cons_of_mem _ hj) k
      (List.mem_cons_of_mem _ hk)
    have h4 : (u i).value ((l.map fun i => (u i).refl).prod p) = (u i).value p := by
      rw [h1, sub_eq_self, List.map_congr_left (g := fun _ => (0 : ℝ))]
      · simp
      · intro j hj
        rw [h j (List.mem_cons_of_mem _ hj) i List.mem_cons_self (fun e => hi (e ▸ hj)), zero_mul]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, IsometryEquiv.mul_apply, value_refl,
      coordD_refl, coordW_refl, h4]
    refine ⟨fun v => ?_, ?_, ?_⟩
    · rw [h1]
      ring
    · rw [h2]
      ring
    · rw [h3]
      ring

section

variable {K : Finset ι} (hK : IsOrthogonal u K) (p : UpperHalfSpace)
include hK

/-- The linear function of a plane after the reflections in pairwise orthogonal planes. -/
theorem value_mirror (v : Wall) :
    v.value (mirror u K p) = v.value p - 2 * ∑ i ∈ K, (u i).inner v * (u i).value p := by
  rw [mirror, (list_prod_apply K.nodup_toList (fun i hi j hj => hK (Finset.mem_toList.1 hi)
    (Finset.mem_toList.1 hj)) p).1, Finset.sum_map_toList]

/-- The coordinate `1 / t` after the reflections in pairwise orthogonal planes. -/
theorem coordD_mirror :
    coordD (mirror u K p) = coordD p + ∑ i ∈ K, (u i).a * (u i).value p := by
  rw [mirror, (list_prod_apply K.nodup_toList (fun i hi j hj => hK (Finset.mem_toList.1 hi)
    (Finset.mem_toList.1 hj)) p).2.1, Finset.sum_map_toList]

/-- The coordinate `z / t` after the reflections in pairwise orthogonal planes. -/
theorem coordW_mirror :
    coordW (mirror u K p) = coordW p - ∑ i ∈ K, (u i).b * (u i).value p := by
  rw [mirror, (list_prod_apply K.nodup_toList (fun i hi j hj => hK (Finset.mem_toList.1 hi)
    (Finset.mem_toList.1 hj)) p).2.2, Finset.sum_map_toList]

/-- The function of a plane orthogonal to all the planes does not change. -/
theorem value_mirror_of_inner_eq_zero {v : Wall} (hv : ∀ i ∈ K, (u i).inner v = 0) :
    v.value (mirror u K p) = v.value p := by
  rw [value_mirror hK, Finset.sum_eq_zero fun i hi => by rw [hv i hi, zero_mul], mul_zero,
    sub_zero]

/-- The function of one of the planes changes its sign. -/
theorem value_mirror_of_mem {j : ι} (hj : j ∈ K) :
    (u j).value (mirror u K p) = -(u j).value p := by
  rw [value_mirror hK, Finset.sum_eq_single_of_mem j hj fun i hi hij => by
    rw [hK hi hj hij, zero_mul], inner_self]
  ring

end

/-- The reflections in two disjoint sets of planes, all pairwise orthogonal. -/
theorem mirror_mirror [DecidableEq ι] {K L : Finset ι} (h : IsOrthogonal u (K ∪ L))
    (hd : Disjoint K L) (p : UpperHalfSpace) :
    mirror u K (mirror u L p) = mirror u (K ∪ L) p := by
  have hK := h.mono Finset.subset_union_left
  have hL := h.mono Finset.subset_union_right
  have hKL : ∀ i ∈ K, (u i).value (mirror u L p) = (u i).value p := fun i hi =>
    value_mirror_of_inner_eq_zero hL p fun j hj => h (Finset.mem_union_right _ hj)
      (Finset.mem_union_left _ hi) fun e => Finset.disjoint_left.1 hd hi (e ▸ hj)
  refine ext_coord ?_ ?_
  · rw [coordW_mirror hK, Finset.sum_congr rfl fun i hi => by rw [hKL i hi], coordW_mirror hL,
      coordW_mirror h, Finset.sum_union hd]
    ring
  · rw [coordD_mirror hK, Finset.sum_congr rfl fun i hi => by rw [hKL i hi], coordD_mirror hL,
      coordD_mirror h, Finset.sum_union hd]
    ring

/-- The product of the reflections is an involution. -/
theorem mirror_self {K : Finset ι} (hK : IsOrthogonal u K) (p : UpperHalfSpace) :
    mirror u K (mirror u K p) = p := by
  refine ext_coord ?_ ?_
  · rw [coordW_mirror hK, Finset.sum_congr rfl fun i hi => by
      rw [value_mirror_of_mem hK p hi, Complex.ofReal_neg, mul_neg], Finset.sum_neg_distrib,
      coordW_mirror hK]
    ring
  · rw [coordD_mirror hK, Finset.sum_congr rfl fun i hi => by
      rw [value_mirror_of_mem hK p hi, mul_neg], Finset.sum_neg_distrib, coordD_mirror hK]
    ring

/-- The coordinate `1 / t` is positive. -/
theorem coordD_pos (p : UpperHalfSpace) : 0 < coordD p := one_div_pos.2 p.t_pos

/-- A map to hyperbolic space is continuous when two of its linear coordinates are. -/
theorem continuous_of_coord {X : Type*} [TopologicalSpace X] {f : X → UpperHalfSpace}
    (hW : Continuous fun x => coordW (f x)) (hD : Continuous fun x => coordD (f x)) :
    Continuous f := by
  have hD0 : ∀ x, coordD (f x) ≠ 0 := fun x => (coordD_pos _).ne'
  have h : (fun x => ((f x).z, (f x).t)) =
      fun x => (coordW (f x) / coordD (f x), (coordD (f x))⁻¹) := funext fun x => by
    have ht : ((f x).t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (f x).t_pos.ne'
    refine Prod.ext ?_ ?_
    · simp only [coordW, coordD]
      push_cast
      field_simp
    · simp [coordD]
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => ((f x).z, (f x).t)
  rw [h]
  exact (hW.div (Complex.continuous_ofReal.comp hD) fun x =>
    Complex.ofReal_ne_zero.2 (hD0 x)).prodMk (hD.inv₀ hD0)

/-- The coordinates `1 / t` and `z / t` are continuous. -/
theorem continuous_coordD : Continuous coordD := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  exact continuous_const.div ht fun p => p.t_pos.ne'

/-- The coordinate `z / t` is continuous. -/
theorem continuous_coordW : Continuous coordW := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  exact hz.div (Complex.continuous_ofReal.comp ht) fun p => Complex.ofReal_ne_zero.2 p.t_pos.ne'

end ComparisonTheorems.RightAngled
