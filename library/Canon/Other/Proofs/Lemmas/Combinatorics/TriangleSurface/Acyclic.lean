import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Acyclic sets of triangles

A set of triangles has no first homology mod 2 when every cycle of edges is the boundary of a
sum of triangles. For a connected set with a boundary, no edge in more than two triangles, this
is the same as Euler characteristic one.
-/

namespace Canon.TriangleSurface

open Finset Matrix

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- Every cycle of edges mod 2 bounds a sum of triangles mod 2. -/
def IsAcyclic (T : Finset (Finset α)) : Prop :=
  ∀ c : Finset α → ZMod 2, (∀ v, edgeSum (edges T) c v = 0) →
    ∃ R : Finset α → ZMod 2, ∀ e ∈ edges T, coboundary T R e = c e

/-- The incidence matrix of triangles at edges. -/
private abbrev faceMatrix (T : Finset (Finset α)) : Matrix (edges T) T (ZMod 2) :=
  Matrix.of fun e t => if e.1 ⊆ t.1 then 1 else 0

/-- The incidence matrix of edges at vertices. -/
private abbrev endMatrix (T : Finset (Finset α)) : Matrix (vertices T) (edges T) (ZMod 2) :=
  Matrix.of fun v e => if v.1 ∈ e.1 then 1 else 0

private theorem faceMatrix_mulVec (R : Finset α → ZMod 2) (e : edges T) :
    (faceMatrix T *ᵥ fun t => R t.1) e = coboundary T R e.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul, coboundary,
    sum_filter]
  exact (sum_subtype T (fun _ => Iff.rfl) (fun t => if e.1 ⊆ t then R t else 0)).symm

private theorem endMatrix_mulVec (c : Finset α → ZMod 2) (v : vertices T) :
    (endMatrix T *ᵥ fun e => c e.1) v = edgeSum (edges T) c v.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul, edgeSum,
    sum_filter]
  exact (sum_subtype (edges T) (fun _ => Iff.rfl) (fun e => if v.1 ∈ e then c e else 0)).symm

/-- With a boundary, a connected set of triangles has no nonzero sum without coboundary. -/
private theorem finrank_range_faceMatrix (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    (hT : IsConnected T) (hb : (boundary T).Nonempty) :
    Module.finrank (ZMod 2) (LinearMap.range (faceMatrix T).mulVecLin) = T.card := by
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [injective_iff_map_eq_zero]
  intro R hR
  let R' : Finset α → ZMod 2 := fun t => if h : t ∈ T then R ⟨t, h⟩ else 0
  have hR' : (fun t : T => R' t.1) = R := funext fun t => by simp [R', t.2]
  have h0 : ∀ e ∈ edges T, coboundary T R' e = 0 := fun e he => by
    rw [← faceMatrix_mulVec R' ⟨e, he⟩, hR']
    exact congrFun hR ⟨e, he⟩
  obtain ⟨e, he⟩ := hb
  obtain ⟨s, hs⟩ := card_eq_one.1 (mem_filter.1 he).2
  have hsT : s ∈ T := (mem_filter.1 (hs.ge (mem_singleton_self s))).1
  have hs0 : R' s = 0 := by
    simpa [coboundary, hs] using h0 e (boundary_subset_edges he)
  funext t
  have := eq_of_coboundary_eq_zero hd hT (fun e he => h0 e (mem_sdiff.1 he).1) hsT t.2
  rw [← hR', Pi.zero_apply]
  exact this.symm.trans hs0

/-- The boundary of a sum of triangles is a cycle. -/
private theorem range_faceMatrix_le (h3 : ∀ t ∈ T, t.card = 3) :
    LinearMap.range (faceMatrix T).mulVecLin ≤ LinearMap.ker (endMatrix T).mulVecLin := by
  rintro _ ⟨R, rfl⟩
  let R' : Finset α → ZMod 2 := fun t => if h : t ∈ T then R ⟨t, h⟩ else 0
  have hR' : (fun t : T => R' t.1) = R := funext fun t => by simp [R', t.2]
  rw [LinearMap.mem_ker, ← hR', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    show (faceMatrix T *ᵥ fun t => R' t.1) = fun e : edges T => coboundary T R' e.1 from
      funext (faceMatrix_mulVec R')]
  exact funext fun v => (endMatrix_mulVec _ v).trans (edgeSum_coboundary h3 R' v)

/-- In a connected set of triangles the ends of chains are the sets of even size. -/
private theorem finrank_range_endMatrix (h3 : ∀ t ∈ T, t.card = 3) (hT : IsConnected T) :
    Module.finrank (ZMod 2) (LinearMap.range (endMatrix T).mulVecLin) + 1 =
      (vertices T).card := by
  obtain ⟨s, hs⟩ := hT.1
  obtain ⟨b, hbs⟩ : s.Nonempty := card_pos.1 (by rw [h3 s hs]; norm_num)
  have hb : b ∈ vertices T := mem_vertices.2 ⟨s, hs, hbs⟩
  let σ : (vertices T → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => ∑ v, f v
      map_add' := fun f g => sum_add_distrib
      map_smul' := fun r f => (mul_sum _ _ _).symm }
  have hσs : Function.Surjective σ := fun r => ⟨Pi.single ⟨b, hb⟩ r, by simp [σ]⟩
  have hker := σ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hσs, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hker
  suffices h : LinearMap.range (endMatrix T).mulVecLin = LinearMap.ker σ by rw [h]; omega
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, σ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    have he : (Finset.univ.filter fun v : vertices T => v.1 ∈ e.1).card = 2 := by
      rw [← (mem_edges.1 e.2).1]
      obtain ⟨t, ht, het⟩ := (mem_edges.1 e.2).2
      exact card_bij (fun v _ => v.1) (fun v hv => (mem_filter.1 hv).2)
        (fun v _ w _ h => Subtype.ext h)
        fun w hw => ⟨⟨w, mem_vertices.2 ⟨t, ht, het hw⟩⟩, by simp [hw], rfl⟩
    rw [← sum_mul, sum_boole, he, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  · let P := LinearMap.range (endMatrix T).mulVecLin
    have hpair : ∀ v : vertices T,
        (Pi.single v 1 + Pi.single ⟨b, hb⟩ 1 : vertices T → ZMod 2) ∈ P := by
      rintro ⟨v, hv⟩
      refine vertex_induction hT (P := fun u => ∀ hu : u ∈ vertices T,
        (Pi.single ⟨u, hu⟩ 1 + Pi.single ⟨b, hb⟩ 1 : vertices T → ZMod 2) ∈ P)
        ?_ hb (fun _ => by simp [ZModModule.add_self]) hv hv
      intro e he a ha c hc hPa hcv
      obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
      have hav : a ∈ vertices T := mem_vertices.2 ⟨t, ht, het ha⟩
      rcases eq_or_ne a c with rfl | hac
      · exact hPa hcv
      have hpair : e = {a, c} :=
        (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hc])
          (by rw [(mem_edges.1 he).1, card_pair hac])).symm
      have he' : (Pi.single ⟨c, hcv⟩ 1 + Pi.single ⟨a, hav⟩ 1 : vertices T → ZMod 2) ∈ P := by
        refine ⟨Pi.single ⟨e, he⟩ 1, funext fun w => ?_⟩
        rcases eq_or_ne w.1 a with hw | hw
        · simp [Pi.single_apply, Subtype.ext_iff, hpair, hw, hac]
        · simp [Pi.single_apply, Subtype.ext_iff, hpair, hw]
      have := P.add_mem he' (hPa hav)
      rwa [← add_assoc, add_assoc (Pi.single _ _), ZModModule.add_self, add_zero] at this
    have hrep : f = ∑ v, f v • (Pi.single v 1 + Pi.single ⟨b, hb⟩ 1 : vertices T → ZMod 2) := by
      simp only [smul_add, sum_add_distrib, ← sum_smul]
      rw [show (∑ v, f v) = 0 from hf, zero_smul, add_zero]
      simp only [← Pi.single_smul, smul_eq_mul, mul_one]
      exact (Finset.univ_sum_single f).symm
    rw [hrep]
    exact P.sum_mem fun v _ => P.smul_mem _ (hpair v)

/-- A connected set of triangles with a boundary, no edge in more than two, is acyclic exactly
when its Euler characteristic is one. -/
theorem isAcyclic_iff_eulerChar_eq_one (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T) (hb : (boundary T).Nonempty) :
    IsAcyclic T ↔ eulerChar T = 1 := by
  have hD := finrank_range_faceMatrix hd hT hb
  have hle := range_faceMatrix_le h3
  have hS := finrank_range_endMatrix h3 hT
  have hrn := (endMatrix T).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have key : LinearMap.range (faceMatrix T).mulVecLin = LinearMap.ker (endMatrix T).mulVecLin ↔
      eulerChar T = 1 := by
    constructor
    · intro h
      rw [← h, hD] at hrn
      rw [eulerChar]
      omega
    · intro h
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [eulerChar] at h
      omega
  rw [← key]
  constructor
  · intro h
    refine le_antisymm hle fun c hc => ?_
    let c' : Finset α → ZMod 2 := fun e => if he : e ∈ edges T then c ⟨e, he⟩ else 0
    have hc' : (fun e : edges T => c' e.1) = c := funext fun e => by simp [c', e.2]
    obtain ⟨R, hR⟩ := h c' fun v => by
      by_cases hv : v ∈ vertices T
      · rw [← endMatrix_mulVec c' ⟨v, hv⟩, hc']
        exact congrFun hc ⟨v, hv⟩
      · exact sum_eq_zero fun e he => absurd (mem_filter.1 he).2 fun hve =>
          hv (vertices_edges_subset (mem_vertices.2 ⟨e, (mem_filter.1 he).1, hve⟩))
    exact ⟨fun t => R t.1, funext fun e => (faceMatrix_mulVec R e).trans
      ((hR e.1 e.2).trans (congrFun hc' e))⟩
  · intro h c hc
    have hmem : (fun e : edges T => c e.1) ∈ LinearMap.ker (endMatrix T).mulVecLin := by
      rw [LinearMap.mem_ker]
      exact funext fun v => (endMatrix_mulVec c v).trans (hc v)
    rw [← h] at hmem
    obtain ⟨R, hR⟩ := hmem
    refine ⟨fun t => if ht : t ∈ T then R ⟨t, ht⟩ else 0, fun e he => ?_⟩
    rw [← faceMatrix_mulVec _ ⟨e, he⟩]
    refine Eq.trans (congrArg (fun r => (faceMatrix T *ᵥ r) ⟨e, he⟩) ?_) (congrFun hR ⟨e, he⟩)
    funext t
    simp [t.2]

end Canon.TriangleSurface
