/-
Smooth maps of the ambient spaces of the simplices onto the simplices, natural in faces.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.StableMappingClass.Recon.Structures.MetricSimplices
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The squash of a simplex

The coordinates of a point of the extended simplex, put through `expNegInvGlue` and rescaled, give
a point of the standard simplex.  This is smooth on the ambient space and commutes with the maps
of faces, so a cycle is homologous to the chain of its squashed simplices, by straight lines in
the simplices.

## Main definitions

* `StableMappingClass.Recon.simplexSquash`: the map.
* `StableMappingClass.Recon.squashChain`: its effect on singular chains.

## Main results

* `StableMappingClass.Recon.simplexSquash_map`: it commutes with faces.
* `StableMappingClass.Recon.exists_sbdry_eq_squashChain_sub`: a cycle is homologous to its squash.
-/

open Set HigherBord SingularSubdivision Finsupp
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val contDiff_simplexPoint)

variable {l n : ℕ}

/-- Some coordinate of a point of the extended simplex has positive image. -/
theorem sum_expNegInvGlue_pos (s : ExtSimplex l) : 0 < ∑ i, expNegInvGlue (s.1 i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ : Fin (l + 1) => (0 : ℝ)) (g := s.1)
    (s := Finset.univ) (by simp [s.2])
  exact Finset.sum_pos' (fun j _ => expNegInvGlue.nonneg _)
    ⟨i, Finset.mem_univ i, expNegInvGlue.pos_of_pos hi⟩

/-- The projection to the extended simplex followed by rescaled `expNegInvGlue` in every
coordinate. -/
def simplexSquash (v : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ := fun i =>
  expNegInvGlue ((simplexPoint v).1 i) / ∑ j, expNegInvGlue ((simplexPoint v).1 j)

/-- The squash is smooth. -/
theorem contDiff_simplexSquash : ContDiff ℝ ∞ (simplexSquash (l := l)) :=
  have h : ∀ i, ContDiff ℝ ∞ fun v : Fin (l + 1) → ℝ => expNegInvGlue ((simplexPoint v).1 i) :=
    fun i => expNegInvGlue.contDiff.comp (contDiff_pi.1 contDiff_simplexPoint i)
  contDiff_pi.2 fun i => (h i).div (ContDiff.sum fun j _ => h j) fun _ =>
    (sum_expNegInvGlue_pos _).ne'

/-- The squash takes values in the standard simplex. -/
theorem simplexSquash_mem (v : Fin (l + 1) → ℝ) :
    simplexSquash v ∈ stdSimplex ℝ (Fin (l + 1)) :=
  ⟨fun _ => div_nonneg (expNegInvGlue.nonneg _) (sum_expNegInvGlue_pos _).le, by
    simp only [simplexSquash, ← Finset.sum_div]
    exact div_self (sum_expNegInvGlue_pos _).ne'⟩

/-- The squash commutes with faces. -/
theorem simplexSquash_map (j : Fin (l + 2)) (s : ExtSimplex l) :
    simplexSquash (ExtSimplex.map j.succAbove s).1 =
      ExtSimplex.pushforward j.succAbove (simplexSquash s.1) := by
  funext i
  simp only [simplexSquash, simplexPoint_val, Fin.sum_univ_succAbove _ j,
    ExtSimplex.map_succAbove_val_self, ExtSimplex.map_succAbove_val_succAbove,
    expNegInvGlue.zero, zero_add]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨a, rfl⟩
  · rw [ExtSimplex.map_succAbove_val_self, expNegInvGlue.zero, zero_div,
      ExtSimplex.pushforward_apply_of_forall_ne _ fun a => Fin.succAbove_ne _ a]
  · rw [ExtSimplex.map_succAbove_val_succAbove,
      ExtSimplex.pushforward_apply_of_injective Fin.succAbove_right_injective]
    simp only [simplexSquash, simplexPoint_val]

/-- The squash on the standard simplex. -/
def squashMap (l : ℕ) : C(Splx l, Splx l) :=
  ⟨fun t => ⟨simplexSquash t.1, simplexSquash_mem t.1⟩,
    (contDiff_simplexSquash.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A face of the standard simplex is the map of extended simplices. -/
theorem face_val (i : Fin (n + 2)) (t : Splx n) :
    (face n i t).1 = ExtSimplex.pushforward i.succAbove t.1 := by
  funext k
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 k = _
  simp [FunOnFinite.linearMap_apply_apply, ExtSimplex.pushforward]

variable (X : Type*) [TopologicalSpace X]

/-- The chain of squashed simplices. -/
def squashChain (n : ℕ) : SChain X n →ₗ[ℤ] SChain X n :=
  lmapDomain ℤ ℤ fun σ => σ.comp (squashMap n)

variable {X}

/-- A squashed simplex. -/
theorem squashChain_single (σ : C(Splx n, X)) :
    squashChain X n (single σ 1) = single (σ.comp (squashMap n)) 1 := by
  simp [squashChain, lmapDomain_apply, mapDomain_single]

/-- The weight of the second half lies between zero and one. -/
theorem secondWeight_mem_Icc (x : Splx (n + 1 + n)) :
    Manifold.secondWeight n x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (x.2.1 l) ?_, ?_⟩
  · cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> simp
  · calc Manifold.secondWeight n x ≤ ∑ l, x l := Finset.sum_le_sum fun l _ => by
          refine mul_le_of_le_one_right (x.2.1 l) ?_
          cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> simp
      _ = 1 := x.2.2

/-- The straight homotopy from the identity to the squash, on the doubled simplex. -/
def squashPrism (n : ℕ) : C(Splx (n + 1 + n), Splx n) :=
  ⟨fun x => ⟨(1 - Manifold.secondWeight n x) • (Manifold.collapse n x).1 +
      Manifold.secondWeight n x • simplexSquash (Manifold.collapse n x).1,
    convex_stdSimplex ℝ _ (Manifold.collapse n x).2 (simplexSquash_mem _)
      (sub_nonneg.2 (secondWeight_mem_Icc x).2) (secondWeight_mem_Icc x).1 (sub_add_cancel _ _)⟩,
    by
      have hw : Continuous fun x : Splx (n + 1 + n) => Manifold.secondWeight n x :=
        continuous_finsetSum _ fun l _ =>
          ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
      exact ((((continuous_const.sub hw).smul
        (continuous_subtype_val.comp (Manifold.collapse n).continuous)).add
          (hw.smul (contDiff_simplexSquash.continuous.comp
            (continuous_subtype_val.comp (Manifold.collapse n).continuous)))).subtype_mk _)⟩

/-- The prism of a face is the face of the prism. -/
theorem squashPrism_doubledFace (i : Fin (n + 2)) (x : Splx (n + 1 + n)) :
    squashPrism (n + 1) (doubledFace n i x) = face n i (squashPrism n x) := by
  apply Subtype.ext
  change _ • (Manifold.collapse (n + 1) (doubledFace n i x)).1 +
    _ • simplexSquash (Manifold.collapse (n + 1) (doubledFace n i x)).1 = _
  rw [Manifold.secondWeight_doubledFace, Manifold.collapse_doubledFace]
  have h : simplexSquash (face n i (Manifold.collapse n x)).1 =
      ExtSimplex.pushforward i.succAbove (simplexSquash (Manifold.collapse n x).1) := by
    rw [face_val]
    exact simplexSquash_map i ⟨_, (Manifold.collapse n x).2.2⟩
  rw [h, face_val, face_val, ← map_smul, ← map_smul, ← map_add]
  rfl

/-- The prism on a copy of the simplex. -/
theorem squashPrism_half (e : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1)) (a : ℝ)
    (he : Sum.elim id id ∘ e = id)
    (ha : ∀ i, Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (e i) = a) (t : Splx n) :
    (squashPrism n (affine (doubledVertex n ∘ e) t)).1 =
      (1 - a) • t.1 + a • simplexSquash t.1 := by
  have h1 : Manifold.collapse n (affine (doubledVertex n ∘ e) t) = t := by
    rw [Manifold.collapse_affine, he, Function.comp_id]
    exact affine_vertices t
  have h2 : Manifold.secondWeight n (affine (doubledVertex n ∘ e) t) = a := by
    simp only [Manifold.secondWeight_affine, Function.comp_apply,
      Manifold.secondWeight_doubledVertex, ha]
    rw [← Finset.sum_mul, show ∑ i, t i = 1 from t.2.2, one_mul]
  change (1 - Manifold.secondWeight n _) • (Manifold.collapse n _).1 + _ = _
  rw [h1, h2]

/-- **A cycle is homologous to its squash.** -/
theorem exists_sbdry_eq_squashChain_sub {z : SChain X (n + 1)} (hz : sbdry X n z = 0) :
    ∃ w, sbdry X (n + 1) w = squashChain X (n + 1) z - z := by
  let H : ∀ k, C(Splx k, X) → C(Splx (k + 1 + k), X) := fun k σ => σ.comp (squashPrism k)
  have h := sbdry_prismChain (H := H) n (c := z) fun σ _ =>
    ⟨ContinuousMap.ext fun t => congrArg σ (Subtype.ext
        ((squashPrism_half Sum.inl 0 rfl (fun _ => rfl) t).trans (by simp))),
      fun i => ContinuousMap.ext fun x => congrArg σ (squashPrism_doubledFace i x)⟩
  have hm : moveChain H (n + 1) = squashChain X (n + 1) := by
    refine schain_hom_ext fun σ => ?_
    simp only [moveChain, Finsupp.linearCombination_single, one_smul, squashChain_single]
    exact congrArg (fun τ => single τ (1 : ℤ)) (ContinuousMap.ext fun t => congrArg σ
      (Subtype.ext ((squashPrism_half Sum.inr 1 rfl (fun _ => rfl) t).trans
        (by simp [squashMap]))))
  rw [hz, map_zero, add_zero, hm] at h
  exact ⟨_, h⟩

end StableMappingClass.Recon
