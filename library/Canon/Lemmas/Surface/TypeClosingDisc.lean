/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.MarkedNormalForm
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Capping one boundary circle

Two compact orientable surfaces of the same genus, the one with one boundary circle more than
the other, differ by a disc: the surface with `n + 1` boundary circles is embedded in the surface
with `n` boundary circles as the complement of an open disc.  When the boundary circles of both
surfaces are parametrised, the embedding can be chosen so that the circle that is capped becomes
the unit circle of the disc, and the other circles correspond to each other, in the given order,
up to the orientation of each circle.

## Main statements

* `Surface.IsOfType.exists_embedding_compl_disc_of_circles`: the embedding.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

/-- **Capping one boundary circle.**  Let `A` be a surface of type `(g, n + 1, 0)` whose boundary
circles are parametrised by `c 0, …, c n`, and `P` a surface of type `(g, n, 0)` whose boundary
circles are parametrised by `γ 0, …, γ (n - 1)`.  Then `A` is embedded in `P` as the complement
of an open disc, given by an open embedding `d` of the plane, such that the circle `c 0` is the
unit circle of the disc, and the circle `c (j + 1)` is the circle `γ j`, in the given
parametrisations or after `z ↦ z⁻¹`. -/
theorem IsOfType.exists_embedding_compl_disc_of_circles {A P : Type*} [TopologicalSpace A]
    [TopologicalSpace P] {g n : ℕ} (hA : IsOfType A g (n + 1) 0) (hP : IsOfType P g n 0)
    {c : Fin (n + 1) → Circle → A} (hcc : ∀ i, Continuous (c i))
    (hci : ∀ i, Injective (c i))
    (hcb : ∀ i z, ¬ IsPlanarAt (c i z))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {γ : Fin n → Circle → P} (hγc : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ (e : A → P) (d : EuclideanSpace ℝ (Fin 2) → P) (ε : Fin n → ℤˣ),
      IsEmbedding e ∧ IsOpenEmbedding d ∧ range e = (d '' ball 0 1)ᶜ ∧
      (∀ z, e (c 0 z) = d (circlePlane z)) ∧
      ∀ j z, e (c j.succ z) = γ j (z ^ ((ε j : ℤˣ) : ℤ)) := by
  classical
  obtain ⟨D₀, -, hD₀, hdisj₀, -, -, -⟩ := id hA
  -- a system of discs: the first disc is shrunk so that its chart stays in the old disc
  let sh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    (Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 2))
  have hsh : IsOpenEmbedding sh :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hshr : ∀ v, sh v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun v =>
    ball_subset_closedBall (Homeomorph.unitBall v).2
  let E : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) → standard g :=
    Fin.cases (D₀ 0 ∘ sh) fun j => D₀ j.succ
  have hE : ∀ j, IsOpenEmbedding (E j) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (hD₀ 0).comp hsh
    · exact hD₀ j.succ
  have hEr : range (E 0) ⊆ D₀ 0 '' closedBall 0 1 := by
    rintro _ ⟨v, rfl⟩
    exact ⟨sh v, hshr v, rfl⟩
  have hEsub : ∀ j, E j '' closedBall 0 1 ⊆ D₀ j '' closedBall 0 1 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (image_subset_range _ _).trans hEr
    · exact subset_rfl
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) :=
    fun i j hij => (hdisj₀ hij).mono (hEsub i) (hEsub j)
  -- the normal forms of the two surfaces for this system
  obtain ⟨H₀, ε₀, hH₀⟩ :=
    hA.exists_homeomorph_compl_discs_of_circles (k := n + 1) (m := 0)
      hcc hci hcb hcd ⟨Homeomorph.refl _⟩ (E := E) hE hEd
  obtain ⟨H₁, ε₁, hH₁⟩ := hP.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    hγc hγi hγb hγd ⟨Homeomorph.refl _⟩ (E := fun j => E j.succ) (fun j => hE j.succ)
    (fun i j hij => hEd fun h => hij (Fin.succ_injective n h))
  have hsub :
      (⋃ j : Fin (n + 1), E j '' ball 0 1)ᶜ ⊆ (⋃ j : Fin n, E j.succ '' ball 0 1)ᶜ :=
    compl_subset_compl.2
      (iUnion_subset fun j => subset_iUnion (fun j => E j '' ball 0 1) j.succ)
  have hE0 : ∀ w, E 0 w ∈ (⋃ j : Fin n, E j.succ '' ball 0 1)ᶜ := by
    intro w hw
    obtain ⟨j, v, hv, hvw⟩ := mem_iUnion.1 hw
    exact disjoint_left.1 (hdisj₀ (Fin.succ_ne_zero j).symm) (hEr ⟨w, rfl⟩)
      ⟨v, ball_subset_closedBall hv, hvw⟩
  -- the sign of the capped circle is absorbed by a reflection of the disc
  obtain ⟨σ, hσ⟩ := exists_linearIsometryEquiv_circlePlane_zpow (ε₀ 0)
  have hσb : σ '' ball 0 1 = ball 0 1 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_ball_zero_iff] at hq ⊢
      rwa [σ.norm_map]
    · intro hp
      refine ⟨σ.symm p, ?_, σ.apply_symm_apply p⟩
      rw [mem_ball_zero_iff] at hp ⊢
      rwa [σ.symm.norm_map]
  let ι₀ : EuclideanSpace ℝ (Fin 2) → ↥(⋃ j : Fin n, E j.succ '' ball 0 1)ᶜ := fun w =>
    ⟨E 0 w, hE0 w⟩
  have hι₀ : IsOpenEmbedding ι₀ := by
    refine ⟨(hE 0).isEmbedding.codRestrict _ hE0, ?_⟩
    have : range ι₀ = Subtype.val ⁻¹' range (E 0) := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, hw⟩
        exact ⟨w, Subtype.ext hw⟩
    rw [this]
    exact (hE 0).isOpen_range.preimage continuous_subtype_val
  refine ⟨fun a => H₁.symm (inclusion hsub (H₀ a)), fun v => H₁.symm (ι₀ (σ v)),
    fun j => ε₀ j.succ * ε₁ j,
    H₁.symm.isEmbedding.comp ((IsEmbedding.inclusion hsub).comp H₀.isEmbedding),
    H₁.symm.isOpenEmbedding.comp (hι₀.comp σ.toHomeomorph.isOpenEmbedding), ?_, ?_, ?_⟩
  · -- the range of the embedding
    ext x
    simp only [mem_range, mem_compl_iff, mem_image]
    constructor
    · rintro ⟨a, rfl⟩ ⟨v, hv, hvx⟩
      have h1 : ι₀ (σ v) = inclusion hsub (H₀ a) := H₁.symm.injective hvx
      have h2 : E 0 (σ v) = (H₀ a : standard g) := congrArg Subtype.val h1
      refine (H₀ a).2 (mem_iUnion.2 ⟨0, σ v, ?_, h2⟩)
      rw [← hσb]
      exact mem_image_of_mem _ hv
    · intro hx
      have hmem : ((H₁ x : standard g)) ∈ (⋃ j : Fin (n + 1), E j '' ball 0 1)ᶜ := by
        intro hU
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        revert hj
        refine Fin.cases ?_ (fun j => ?_) j
        · rintro ⟨w, hw, hwx⟩
          refine hx ⟨σ.symm w, ?_, ?_⟩
          · rw [mem_ball_zero_iff] at hw ⊢
            rwa [σ.symm.norm_map]
          · rw [H₁.symm_apply_eq]
            exact Subtype.ext (by simpa [ι₀] using hwx)
        · intro hj
          exact (H₁ x).2 (mem_iUnion.2 ⟨j, hj⟩)
      refine ⟨H₀.symm ⟨_, hmem⟩, ?_⟩
      rw [H₁.symm_apply_eq, H₀.apply_symm_apply]
  · -- the capped circle
    intro z
    show H₁.symm (inclusion hsub (H₀ (c 0 z))) = H₁.symm (ι₀ (σ (circlePlane z)))
    congr 1
    refine Subtype.ext ?_
    show (H₀ (c 0 z) : standard g) = E 0 (σ (circlePlane z))
    rw [hH₀ 0 z, hσ]
    rfl
  · -- the other circles
    intro j z
    show H₁.symm (inclusion hsub (H₀ (c j.succ z))) = _
    rw [H₁.symm_apply_eq]
    refine Subtype.ext ?_
    show (H₀ (c j.succ z) : standard g) =
      H₁ (γ j (z ^ (((ε₀ j.succ * ε₁ j : ℤˣ)) : ℤ)))
    rw [hH₀ j.succ z, hH₁ j]
    have hpow : (z ^ (((ε₀ j.succ * ε₁ j : ℤˣ)) : ℤ)) ^ ((ε₁ j : ℤˣ) : ℤ) =
        z ^ ((ε₀ j.succ : ℤˣ) : ℤ) := by
      rw [← zpow_mul, Units.val_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, mul_one]
    rw [hpow]
    rfl

end Surface
