/-
Flips of the triangulations of an ideal octahedron.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Filling
import Canon.Lemmas.Links3.Hyperbolic.KleinProjective
import Canon.Published3.PointConfiguration.Flip
import Canon.Published3.ThreeDIndex.RegularIdealTriangulation

/-!
# Flips of the triangulations of an ideal octahedron

An ideal octahedron is divided into four tetrahedra around any of its diagonals.  If one of these
triangulations is regular, then all of them are, since a symmetry of the octahedron is a projective
map of the Klein model.  A flip exchanges one diagonal for another one.

## Main definitions

* `Published3.IdealOctahedron.vertex M`: the vertices of an ideal octahedron.
* `Published3.IdealOctahedron.aroundDiagonal M d`: the tetrahedra around a diagonal.

## Main results

* `Published3.PointConfiguration.isFlip_image`: flips on a finite set of labels.
* `Published3.IdealOctahedron.IsFrame.isRegular_succ`: the next diagonal.
* `Published3.IdealOctahedron.IsFrame.isFlip`: the flip.
-/

noncomputable section

open Set Function Matrix Hyperbolic SpineCalculus FurtherTheory.OctahedralKnot
open UpperHalfSpace (minkowskiPairing)

namespace Published3

/-- A flip is recognised on a finite set of labels. -/
theorem PointConfiguration.isFlip_image {ι J E : Type*} [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] {p : J → E} {q : ι → J} (hq : Injective q) {P N : Finset ι}
    {T T' L : Finset (Finset ι)} (hc : PointConfiguration.IsCircuit p (q '' P) (q '' N))
    (hL : L.Nonempty) (hd : ∀ τ ∈ L, Disjoint τ (P ∪ N))
    (h : ∀ x ∈ P, {σ ∈ T | (P ∪ N).erase x ⊆ σ} = L.image ((P ∪ N).erase x ∪ ·))
    (h' : T' = {σ ∈ T | ∀ x ∈ P, ¬(P ∪ N).erase x ⊆ σ} ∪
      N.biUnion fun x => L.image ((P ∪ N).erase x ∪ ·)) :
    PointConfiguration.IsFlip p (q '' P) (q '' N) ((fun σ : Finset ι => q '' σ) '' T)
      ((fun σ : Finset ι => q '' σ) '' T') := by
  have he (x : ι) : (q '' P ∪ q '' N) \ {q x} = q '' ((P ∪ N).erase x) := by
    rw [← image_union, ← image_singleton, ← image_sdiff hq, Finset.coe_erase, Finset.coe_union]
  have hs (W σ : Finset ι) : q '' W ⊆ q '' σ ↔ W ⊆ σ := by
    rw [image_subset_image_iff hq, Finset.coe_subset]
  have hi : Injective fun σ : Finset ι => q '' σ := fun σ σ' e =>
    Finset.coe_injective (hq.image_injective e)
  refine ⟨hc, (fun σ : Finset ι => q '' σ) '' L, (Finset.coe_nonempty.2 hL).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [← image_union, disjoint_image_iff hq]
    exact_mod_cast hd τ hτ
  · rintro _ ⟨x, hx, rfl⟩
    rw [he]
    ext σ
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hx'⟩
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ((h x hx).subset
        (Finset.mem_filter.2 ⟨hσ, (hs _ _).1 hx'⟩))
      exact ⟨_, ⟨τ, hτ, rfl⟩, by simp [image_union]⟩
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      obtain ⟨hσ, -⟩ := Finset.mem_filter.1 ((h x hx).symm.subset (Finset.mem_image_of_mem _ hτ))
      exact ⟨⟨_, hσ, by simp [image_union]⟩, subset_union_left⟩
  · ext σ
    rw [h']
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain hσ | hσ := Finset.mem_union.1 (Finset.mem_coe.1 hσ)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
        refine Or.inl ⟨⟨σ, h1, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [he, hs]
        exact h2 x hx
      · obtain ⟨x, hx, hσ⟩ := Finset.mem_biUnion.1 hσ
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
        exact Or.inr ⟨_, ⟨x, hx, rfl⟩, _, ⟨τ, hτ, rfl⟩, by rw [he]; simp [image_union]⟩
    · rintro (⟨⟨σ, hσ, rfl⟩, h2⟩ | ⟨_, ⟨x, hx, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩)
      · refine ⟨σ, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hσ, fun x hx => ?_⟩), rfl⟩
        have := h2 _ ⟨x, hx, rfl⟩
        rwa [he, hs] at this
      · refine ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨x, hx, Finset.mem_image_of_mem _ hτ⟩), ?_⟩
        rw [he]
        simp [image_union]

namespace IdealOctahedron

/-- The tetrahedra around a diagonal of the octahedron. -/
def tetrahedra (d : Fin 6) : Finset (Finset (Fin 6)) :=
  {{d, d + 3, d + 1, d + 2}, {d, d + 3, d + 1, d + 5}, {d, d + 3, d + 4, d + 2},
    {d, d + 3, d + 4, d + 5}}

variable {M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}

/-- `M` carries the vertices of the standard octahedron to null vectors of the future. -/
structure IsFrame (M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) : Prop where
  injective : Injective M
  null : ∀ n, minkowskiPairing (M (axisVector n)) (M (axisVector n)) = 0
  pos : ∀ n, 0 < M (axisVector n) 0

/-- The vertices of an ideal octahedron. -/
def vertex (M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (n : Fin 6) : OnePoint ℂ :=
  idealPoint (M (axisVector n))

/-- The triangulation of an ideal octahedron by the four tetrahedra around a diagonal. -/
def aroundDiagonal (M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (d : Fin 6) : Set (Set (OnePoint ℂ)) :=
  (fun σ : Finset (Fin 6) => vertex M '' σ) '' tetrahedra d

theorem axisVector_injective : Injective axisVector := fun n m e =>
  (by decide : Injective intVertex) (funext fun i => Int.cast_injective (congrFun e i))

/-- The symmetry of the octahedron that carries each vertex to the next one, so that it exchanges
the diagonals cyclically.  It is a rotation followed by a reflection, so it reverses orientation. -/
def symmetry : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  realMap !![1, 0, 0, 0; 0, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0]

theorem symmetry_axisVector (n : Fin 6) : symmetry (axisVector n) = axisVector (n + 1) := by
  have h : ∀ n : Fin 6, !![1, 0, 0, 0; 0, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0] *ᵥ intVertex n =
    intVertex (n + 1) := by decide
  exact (realMap_intCast _ _).trans (by rw [h]; rfl)

theorem symmetry_injective : Injective symmetry := by
  have h : !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0] *
      !![1, 0, 0, 0; 0, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, (0 : ℤ)] = 1 := by decide
  refine LeftInverse.injective
    (g := realMap !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0]) fun x => ?_
  rw [symmetry, ← LinearMap.comp_apply, ← realMap_mul, h, realMap_one, LinearMap.id_apply]

theorem vertex_comp_symmetry (n : Fin 6) : vertex (M ∘ₗ symmetry) n = vertex M (n + 1) := by
  rw [vertex, LinearMap.comp_apply, symmetry_axisVector, vertex]

theorem aroundDiagonal_comp_symmetry (d : Fin 6) :
    aroundDiagonal (M ∘ₗ symmetry) d = aroundDiagonal M (d + 1) := by
  have h : ∀ d, (tetrahedra d).image (Finset.image (· + 1)) = tetrahedra (d + 1) := by
    decide +kernel
  rw [aroundDiagonal, aroundDiagonal, ← h, Finset.coe_image, image_image]
  refine image_congr fun σ _ => ?_
  rw [Finset.coe_image, image_image]
  exact image_congr fun n _ => vertex_comp_symmetry n

namespace IsFrame

variable (hM : IsFrame M)
include hM

theorem comp_symmetry : IsFrame (M ∘ₗ symmetry) :=
  ⟨hM.injective.comp symmetry_injective,
    fun n => by simpa only [LinearMap.comp_apply, symmetry_axisVector] using hM.null (n + 1),
    fun n => by simpa only [LinearMap.comp_apply, symmetry_axisVector] using hM.pos (n + 1)⟩

/-- The vertices in the Klein model. -/
theorem eq_smul_vecCons (n : Fin 6) :
    M (axisVector n) = M (axisVector n) 0 • vecCons 1 (kleinPoint (vertex M n)) :=
  eq_smul_vecCons_kleinPoint (hM.null n) (hM.pos n)

theorem vertex_injective : Injective (vertex M) := fun n m e => by
  have h : M (axisVector n) = (M (axisVector n) 0 / M (axisVector m) 0) • M (axisVector m) := by
    conv_rhs => rw [hM.eq_smul_vecCons m]
    rw [Pi.smul_apply, cons_val_zero, smul_eq_mul, mul_one, smul_smul,
      div_mul_cancel₀ _ (hM.pos m).ne', ← e, ← hM.eq_smul_vecCons]
  rw [← map_smul] at h
  have h1 := hM.injective h
  have h0 := congrFun h1 0
  simp only [axisVector, intVertex_zero, Pi.smul_apply, smul_eq_mul, Int.cast_one, mul_one] at h0
  rw [← h0, one_smul] at h1
  exact axisVector_injective h1

/-- The triangulations around two diagonals are different. -/
theorem aroundDiagonal_ne : aroundDiagonal M 0 ≠ aroundDiagonal M 1 := fun e =>
  (by decide +kernel : tetrahedra 0 ≠ tetrahedra 1) (Finset.coe_injective
    ((hM.vertex_injective.image_injective.comp Finset.coe_injective).image_injective e))

/-- If the triangulation around one diagonal is regular, so is that around the next one. -/
theorem isRegular_succ {d : Fin 6}
    (h : IsRegularIdealTriangulation (range (vertex M)) (aroundDiagonal M d)) :
    IsRegularIdealTriangulation (range (vertex M)) (aroundDiagonal M (d + 1)) := by
  have hr : range (vertex (M ∘ₗ symmetry)) = range (vertex M) := by
    rw [show vertex (M ∘ₗ symmetry) = vertex M ∘ (· + 1) from funext vertex_comp_symmetry]
    exact (Equiv.addRight (1 : Fin 6)).surjective.range_comp _
  have key : ∀ N, (Set.image kleinPoint '' aroundDiagonal N d) =
      Set.image (kleinPoint ∘ vertex N) '' ((↑) '' (tetrahedra d : Set (Finset (Fin 6)))) :=
    fun N => by
      rw [aroundDiagonal, image_image, image_image]
      exact image_congr fun σ _ => (image_comp _ _ _).symm
  have key' : ∀ N, kleinPoint '' range (vertex N) = (kleinPoint ∘ vertex N) '' univ := fun N => by
    rw [image_univ, range_comp]
  have hN := hM.comp_symmetry
  have H := isProjective_of_linearEquiv (P := univ)
    ((LinearEquiv.ofInjectiveEndo M hM.injective).symm.trans
      (LinearEquiv.ofInjectiveEndo _ hN.injective)) (fun n _ => hM.pos n) (fun n _ => hN.pos n)
    (fun n _ => hM.eq_smul_vecCons n) (fun n _ => hN.eq_smul_vecCons n) (fun n _ =>
      congrArg (LinearEquiv.ofInjectiveEndo _ hN.injective)
        (LinearEquiv.symm_apply_apply (LinearEquiv.ofInjectiveEndo M hM.injective) (axisVector n)))
    (FurtherTheory.kleinPoint_injective.comp hM.vertex_injective).injOn
    (FurtherTheory.kleinPoint_injective.comp hN.vertex_injective).injOn
  rw [← aroundDiagonal_comp_symmetry, IsRegularIdealTriangulation]
  rw [IsRegularIdealTriangulation, key, key'] at h
  rw [← hr, key, key']
  exact H.isRegularTriangulation (fun _ _ => subset_univ _) h

/-- Two diagonals of the octahedron are the parts of a circuit. -/
theorem isCircuit : PointConfiguration.IsCircuit kleinPoint
    (vertex M '' ({1, 4} : Finset (Fin 6))) (vertex M '' ({0, 3} : Finset (Fin 6))) := by
  have hmem : ∀ n : Fin 6,
      (M ![2, 0, 0, 0] 0)⁻¹ • LinearMap.funLeft ℝ ℝ Fin.succ (M ![2, 0, 0, 0]) ∈
        convexHull ℝ (kleinPoint '' (vertex M '' ({n, n + 3} : Finset (Fin 6)))) := fun n => by
    have hsum : M ![2, 0, 0, 0] = M (axisVector n) + M (axisVector (n + 3)) := by
      rw [← map_add]
      congr 1
      funext i
      have h := congrFun (intVertex_add_opposite n) i
      simp only [Pi.add_apply] at h
      simp only [Pi.add_apply, axisVector, ← Int.cast_add, h]
      fin_cases i <;> simp
    have htail : ∀ m, LinearMap.funLeft ℝ ℝ Fin.succ (M (axisVector m)) =
        M (axisVector m) 0 • kleinPoint (vertex M m) := fun m => by
      conv_lhs => rw [hM.eq_smul_vecCons m]
      rfl
    have h1 := hM.pos n
    have h2 := hM.pos (n + 3)
    have h := (convex_convexHull ℝ (kleinPoint '' (vertex M '' ({n, n + 3} : Finset (Fin 6)))))
      (subset_convexHull ℝ _ ⟨_, ⟨n, by simp, rfl⟩, rfl⟩)
      (subset_convexHull ℝ _ ⟨_, ⟨n + 3, by simp, rfl⟩, rfl⟩)
      (div_pos h1 (add_pos h1 h2)).le (div_pos h2 (add_pos h1 h2)).le
      (by rw [← add_div, div_self (add_pos h1 h2).ne'])
    convert h using 1
    rw [hsum, map_add, htail, htail, smul_add, smul_smul, smul_smul, Pi.add_apply, inv_mul_eq_div,
      inv_mul_eq_div]
  refine ⟨?_, ⟨_, hmem 1, hmem 0⟩, ?_⟩
  · rw [disjoint_image_iff hM.vertex_injective]
    exact_mod_cast (by decide : Disjoint ({1, 4} : Finset (Fin 6)) {0, 3})
  · rw [← image_union]
    rintro _ ⟨x, hx, rfl⟩
    have e : (vertex M '' (({1, 4} : Finset (Fin 6)) ∪ ({0, 3} : Finset (Fin 6)))) \ {vertex M x} =
        vertex M '' (({0, 3, 1, 4} : Finset (Fin 6)).erase x) := by
      rw [← image_singleton, ← image_sdiff hM.vertex_injective, Finset.coe_erase]
      congr 2
      ext i
      simp
    have h : LinearIndepOn ℝ axisVector (({0, 3, 1, 4} : Finset (Fin 6)).erase x) :=
      linearIndepOn_finset_iff.2 fun c hc => by
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        have h2 := congrFun hc 2
        obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 3 ∨ x = 1 ∨ x = 4 := by simpa using hx
        all_goals
          simp [axisVector, intVertex,
            show ({0, 3, 1, 4} : Finset (Fin 6)).erase 0 = {3, 1, 4} by decide,
            show ({0, 3, 1, 4} : Finset (Fin 6)).erase 3 = {0, 1, 4} by decide,
            show ({0, 3, 1, 4} : Finset (Fin 6)).erase 1 = {0, 3, 4} by decide,
            show ({0, 3, 1, 4} : Finset (Fin 6)).erase 4 = {0, 3, 1} by decide] at h0 h1 h2 ⊢
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    rw [e, ← affineIndependent_equiv (Equiv.Set.image _ _ hM.vertex_injective)]
    exact affineIndependent_of_linearIndependent (fun i => hM.pos i)
      (fun i => hM.eq_smul_vecCons i) (h.linearIndependent.map' M
        (LinearMap.ker_eq_bot.2 hM.injective))

/-- **The flip between two triangulations of an octahedron** exchanges one diagonal for another
one. -/
theorem isFlip : PointConfiguration.IsFlip kleinPoint (vertex M '' ({1, 4} : Finset (Fin 6)))
    (vertex M '' ({0, 3} : Finset (Fin 6))) (aroundDiagonal M 0) (aroundDiagonal M 1) :=
  PointConfiguration.isFlip_image hM.vertex_injective (L := {{2}, {5}}) hM.isCircuit
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end IsFrame

end IdealOctahedron

end Published3

end
