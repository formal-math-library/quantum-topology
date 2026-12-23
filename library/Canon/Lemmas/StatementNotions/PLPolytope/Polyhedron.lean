import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convex polyhedra and polytopes

A convex polyhedron is an intersection of finitely many closed half-spaces, a polytope the convex
hull of a finite set.  The polytopes are the compact polyhedra.

## Main definitions

* `PLBlob.IsPolyhedron P`: the set `P` is an intersection of finitely many closed half-spaces.
* `PLBlob.IsPolytope P`: the set `P` is the convex hull of a finite set.

## Main results

* `PLBlob.IsPolyhedron.exists_prod`: the shadow of a polyhedron.
* `PLBlob.isPolytope_iff`: the polytopes are the compact polyhedra.
-/

open Filter Set Topology

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A **convex polyhedron**: an intersection of finitely many closed half-spaces. -/
def IsPolyhedron (P : Set V) : Prop :=
  ∃ S : Finset (V →ᵃ[ℝ] ℝ), P = {x | ∀ l ∈ S, 0 ≤ l x}

theorem isPolyhedron_halfSpace (l : V →ᵃ[ℝ] ℝ) : IsPolyhedron {x | 0 ≤ l x} :=
  ⟨{l}, by simp⟩

theorem IsPolyhedron.inter {P Q : Set V} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) :
    IsPolyhedron (P ∩ Q) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, rfl⟩ := hQ
  exact ⟨S ∪ T, by ext; simp [or_imp, forall_and]⟩

theorem isPolyhedron_hyperplane (l : V →ᵃ[ℝ] ℝ) : IsPolyhedron {x | l x = 0} := by
  convert (isPolyhedron_halfSpace l).inter (isPolyhedron_halfSpace (-l)) using 1
  ext x
  simp [le_antisymm_iff, and_comm]

theorem isPolyhedron_biInter {ι : Type*} (S : Finset ι) {P : ι → Set V}
    (h : ∀ i ∈ S, IsPolyhedron (P i)) : IsPolyhedron (⋂ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert i S _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self i S)).inter
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsPolyhedron.preimage {P : Set W} (hP : IsPolyhedron P) (a : V →ᵃ[ℝ] W) :
    IsPolyhedron (a ⁻¹' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image fun l => l.comp a, by ext; simp⟩

theorem IsPolyhedron.convex {P : Set V} (hP : IsPolyhedron P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  simp only [ofPred_forall]
  exact convex_iInter₂ fun l _ => (convex_Ici 0).affine_preimage l

theorem exists_between_finset (L U : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    ∃ t, (∀ a ∈ L, a ≤ t) ∧ ∀ b ∈ U, t ≤ b := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · obtain ⟨t, ht⟩ := U.bddBelow
    exact ⟨t, by simp, fun b hb => ht hb⟩
  · exact ⟨L.max' hL, fun a => L.le_max' a, h _ (L.max'_mem hL)⟩

/-- The shadow of a polyhedron is a polyhedron. -/
theorem IsPolyhedron.exists_prod {P : Set (V × ℝ)} (hP : IsPolyhedron P) :
    IsPolyhedron {x | ∃ t, (x, t) ∈ P} := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let α (l : V × ℝ →ᵃ[ℝ] ℝ) : V →ᵃ[ℝ] ℝ := l.comp ((AffineMap.id ℝ V).prod (.const ℝ V 0))
  let β (l : V × ℝ →ᵃ[ℝ] ℝ) : ℝ := l.linear (0, 1)
  have key (l : V × ℝ →ᵃ[ℝ] ℝ) (x : V) (t : ℝ) : l (x, t) = α l x + t * β l := by
    have h : ((x, t) : V × ℝ) = t • ((0, 1) : V × ℝ) +ᵥ ((x, 0) : V × ℝ) := by simp
    rw [h, AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, add_comm]
    rfl
  suffices {x | ∃ t, (x, t) ∈ {x | ∀ l ∈ S, 0 ≤ l x}} =
      (⋂ l ∈ S.filter (β · = 0), {x | 0 ≤ α l x}) ∩
        ⋂ p ∈ S.filter (0 < β ·) ×ˢ S.filter (β · < 0),
          {x | 0 ≤ (β p.1 • α p.2 - β p.2 • α p.1) x} by
    rw [this]
    exact (isPolyhedron_biInter _ fun l _ => isPolyhedron_halfSpace _).inter
      (isPolyhedron_biInter _ fun l _ => isPolyhedron_halfSpace _)
  ext x
  simp only [mem_ofPred_eq, key, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_product,
    and_imp, Prod.forall, AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun l hl h0 => by simpa [h0] using ht l hl, fun l m hl hl0 hm hm0 => ?_⟩
    have h1 := mul_nonneg hl0.le (ht m hm)
    have h2 := mul_nonneg (neg_pos.2 hm0).le (ht l hl)
    linarith
  · rintro ⟨h0, h⟩
    obtain ⟨t, ht, ht'⟩ := exists_between_finset ((S.filter (0 < β ·)).image fun l => -α l x / β l)
      ((S.filter (β · < 0)).image fun l => -α l x / β l) (by
        simp only [Finset.mem_image, Finset.mem_filter]
        rintro _ ⟨l, ⟨hl, hl0⟩, rfl⟩ _ ⟨m, ⟨hm, hm0⟩, rfl⟩
        rw [div_le_iff₀ hl0, div_mul_eq_mul_div, le_div_iff_of_neg hm0]
        linarith [h l m hl hl0 hm hm0])
    refine ⟨t, fun l hl => ?_⟩
    rcases lt_trichotomy (β l) 0 with hl0 | hl0 | hl0
    · have := ht' _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hl, hl0⟩))
      rw [le_div_iff_of_neg hl0] at this
      linarith
    · simpa [hl0] using h0 l hl hl0
    · have := ht _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hl, hl0⟩))
      rw [div_le_iff₀ hl0] at this
      linarith

theorem affineMap_add_smul (l : V →ᵃ[ℝ] ℝ) (x d : V) (t : ℝ) :
    l (x + t • d) = l x + t * l.linear d := by
  rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, add_comm]

/-- A bounded set contains no ray. -/
theorem eq_zero_of_forall_add_smul_mem {P : Set V} (hP : Bornology.IsBounded P) {x d : V}
    (h : ∀ t : ℝ, 0 ≤ t → x + t • d ∈ P) : d = 0 := by
  by_contra hd
  obtain ⟨C, hC⟩ := hP.exists_norm_le
  have hd := norm_pos_iff.2 hd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (h 0 le_rfl))
  have h1 := hC _ (h ((C + ‖x‖ + 1) / ‖d‖) (by positivity))
  have h2 : ‖((C + ‖x‖ + 1) / ‖d‖) • d‖ = C + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  have h3 := norm_sub_le (x + ((C + ‖x‖ + 1) / ‖d‖) • d) x
  rw [add_sub_cancel_left, h2] at h3
  linarith

theorem convexHull_insert_convexHull (v : V) (s : Set V) :
    convexHull ℝ (insert v (convexHull ℝ s)) = convexHull ℝ (insert v s) :=
  (convexHull ℝ).closure_sup_closure_right {v} s

/-- The cone over a compact polyhedron is a polyhedron. -/
theorem IsPolyhedron.convexHull_insert {P : Set V} (hP : IsPolyhedron P)
    (hb : Bornology.IsBounded P) (hne : P.Nonempty) (v : V) :
    IsPolyhedron (convexHull ℝ (insert v P)) := by
  have hc := hP.convex
  obtain ⟨S, rfl⟩ := hP
  let τ : V × ℝ →ᵃ[ℝ] ℝ := AffineMap.snd
  have hR := ((isPolyhedron_halfSpace τ).inter (isPolyhedron_halfSpace (.const ℝ _ 1 - τ))).inter
    (isPolyhedron_biInter S fun l _ => isPolyhedron_halfSpace (l.comp AffineMap.fst - l v • τ))
  convert hR.exists_prod using 1
  ext x
  rw [_root_.convexHull_insert hne, hc.convexHull_eq, convexJoin_singleton_left]
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_iInter, exists_prop, AffineMap.coe_sub,
    Pi.sub_apply, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul, AffineMap.coe_comp,
    Function.comp_apply, AffineMap.coe_fst, AffineMap.coe_snd, τ, AffineMap.coe_const,
    Function.const_apply]
  constructor
  · rintro ⟨q, hq, a, b, ha, hb, hab, rfl⟩
    refine ⟨a, ⟨ha, by linarith⟩, fun l hl => ?_⟩
    rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    linarith [mul_nonneg hb (hq l hl)]
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    rcases (sub_nonneg.1 h1).eq_or_lt with rfl | h1
    · obtain ⟨q, hq⟩ := hne
      have : x - v = 0 := eq_zero_of_forall_add_smul_mem hb fun t ht l hl => by
        rw [affineMap_add_smul, ← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub]
        have := h l hl
        exact add_nonneg (hq l hl) (mul_nonneg ht (by linarith))
      exact ⟨q, hq, by rw [sub_eq_zero.1 this]; exact left_mem_segment ℝ v q⟩
    · have h1 := sub_pos.2 h1
      have hx : t • v + (1 - t) • (1 - t)⁻¹ • (x - t • v) = x := by
        rw [smul_inv_smul₀ h1.ne', add_sub_cancel]
      refine ⟨(1 - t)⁻¹ • (x - t • v), fun l hl => ?_, t, 1 - t, h0, h1.le, by ring, hx⟩
      have := h l hl
      rw [← hx, Convex.combo_affine_apply (by ring), smul_eq_mul, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right (by linarith) h1

section FiniteDimensional

variable [FiniteDimensional ℝ V]

theorem isPolyhedron_singleton (v : V) : IsPolyhedron {v} := by
  let b := Module.finBasis ℝ V
  have h := isPolyhedron_biInter Finset.univ fun i _ =>
    (isPolyhedron_halfSpace ((b.coord i).toAffineMap - .const ℝ V (b.coord i v))).inter
      (isPolyhedron_halfSpace (.const ℝ V (b.coord i v) - (b.coord i).toAffineMap))
  convert h using 1
  ext x
  simp [← le_antisymm_iff, b.ext_elem_iff, eq_comm]

theorem IsPolyhedron.isClosed {P : Set V} (hP : IsPolyhedron P) : IsClosed P := by
  obtain ⟨S, rfl⟩ := hP
  simp only [ofPred_forall]
  exact isClosed_biInter fun l _ => isClosed_Ici.preimage l.continuous_of_finiteDimensional

/-- A polyhedron has finitely many extreme points. -/
theorem IsPolyhedron.finite_extremePoints {P : Set V} (hP : IsPolyhedron P) :
    (P.extremePoints ℝ).Finite := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine Finite.of_finite_image (f := fun x => S.filter fun l => l x = 0)
    (S.powerset.finite_toSet.subset ?_) fun x hx y hy hxy => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ S, 0 ≤ l (x + t • (x - y)) := by
      refine (Finset.eventually_all S).2 fun l hl => ?_
      rcases (hx.1 l hl).eq_or_lt with h | h
      · have hy := (Finset.ext_iff.1 hxy l).1 (Finset.mem_filter.2 ⟨hl, h.symm⟩)
        refine Eventually.of_forall fun t => ?_
        rw [affineMap_add_smul, ← vsub_eq_sub, AffineMap.linearMap_vsub, ← h,
          (Finset.mem_filter.1 hy).2]
        simp
      · have : Continuous fun t : ℝ => l (x + t • (x - y)) :=
          l.continuous_of_finiteDimensional.comp (by fun_prop)
        exact nhdsWithin_le_nhds ((this.tendsto' 0 (l x) (by simp)).eventually_const_le h)
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
    refine ((mem_extremePoints.1 hx).2 _ ht _ hy.1 ⟨1 / (1 + t), t / (1 + t), by positivity,
      by positivity, by field_simp, ?_⟩).2.symm
    match_scalars <;> field_simp
    ring

end FiniteDimensional

/-- A **polytope**: the convex hull of a finite set. -/
def IsPolytope (P : Set V) : Prop :=
  ∃ s : Finset V, P = convexHull ℝ s

namespace IsPolytope

variable {P Q : Set V}

theorem convex (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨s, rfl⟩ := hP
  exact convex_convexHull ℝ _

theorem isCompact (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨s, rfl⟩ := hP
  exact s.finite_toSet.isCompact_convexHull ℝ

theorem image (hP : IsPolytope P) (a : V →ᵃ[ℝ] W) : IsPolytope (a '' P) := by
  classical
  obtain ⟨s, rfl⟩ := hP
  exact ⟨s.image a, by rw [AffineMap.image_convexHull, Finset.coe_image]⟩

theorem convexHull_union (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (convexHull ℝ (P ∪ Q)) := by
  classical
  obtain ⟨s, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := hQ
  exact ⟨s ∪ t, by
    rw [Finset.coe_union]
    exact (convexHull ℝ).closure_sup_closure (s : Set V) t⟩

variable [FiniteDimensional ℝ V]

/-- A polytope is a polyhedron. -/
theorem isPolyhedron (hP : IsPolytope P) : IsPolyhedron P := by
  classical
  obtain ⟨s, rfl⟩ := hP
  induction s using Finset.induction_on with
  | empty => exact ⟨{.const ℝ V (-1)}, by ext; simp⟩
  | insert v s _ ih =>
    rw [Finset.coe_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using isPolyhedron_singleton v
    · rw [← convexHull_insert_convexHull]
      exact ih.convexHull_insert (isBounded_convexHull.2 s.finite_toSet.isBounded)
        hs.to_set.convexHull v

end IsPolytope

section FiniteDimensional

variable [FiniteDimensional ℝ V] {P Q : Set V}

/-- A compact polyhedron is a polytope. -/
theorem IsPolyhedron.isPolytope (hP : IsPolyhedron P) (hc : IsCompact P) : IsPolytope P := by
  refine ⟨hP.finite_extremePoints.toFinset, ?_⟩
  have := hP.finite_extremePoints.isClosed_convexHull (𝕜 := ℝ)
  rw [Finite.coe_toFinset, ← this.closure_eq, closure_convexHull_extremePoints hc hP.convex]

/-- The polytopes are the compact polyhedra. -/
theorem isPolytope_iff : IsPolytope P ↔ IsPolyhedron P ∧ IsCompact P :=
  ⟨fun h => ⟨h.isPolyhedron, h.isCompact⟩, fun h => h.1.isPolytope h.2⟩

theorem IsPolytope.inter (hP : IsPolytope P) (hQ : IsPolyhedron Q) : IsPolytope (P ∩ Q) :=
  (hP.isPolyhedron.inter hQ).isPolytope (hP.isCompact.inter_right hQ.isClosed)

end FiniteDimensional

end PLBlob
