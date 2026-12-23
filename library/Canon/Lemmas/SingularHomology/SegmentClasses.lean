/-
Classes of singular simplices that are closed under short segments.
-/
import Canon.Lemmas.SingularHomology.NearSimplices
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Classes of simplices closed under short segments

Let short segments between near points of a space be given, which stay in the small sets that
contain their ends.  A class of singular simplices that contains the constant ones and is closed
under affine maps and under the segments to a point carries the homology of the space: a chain whose
boundary lies in the class is homologous to one in the class, relative to the class.

## Main definitions

* `SingularSubdivision.IsSegmentClass 𝒮 s A`: the class `A` is closed under the segments `s` in the
  members of `𝒮`.

## Main results

* `SingularSubdivision.IsSegmentClass.exists_sub_sbdry_mem`: the relative homology vanishes.
-/

open Finsupp Manifold.DeRhamPeriods Set

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X]

/-- The class `A` of singular simplices is closed under affine maps and under the segments `s` to a
point in a member of `𝒮`. -/
structure IsSegmentClass (𝒮 : Set (Set X)) (s : X × X × ℝ → X) (A : ∀ n, Set C(Splx n, X)) :
    Prop where
  isAffineStable : IsAffineStable A
  const_mem (n : ℕ) (x : X) : .const _ x ∈ A n
  apply_zero (x y : X) : s (x, y, 0) = x
  apply_one (x y : X) : s (x, y, 1) = y
  apply_mem {S : Set X} (hS : S ∈ 𝒮) {x y : X} (hx : x ∈ S) (hy : y ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : s (x, y, t) ∈ S
  continuous {S : Set X} (hS : S ∈ 𝒮) {y : X} (hy : y ∈ S) {n : ℕ} {σ : C(Splx n, X)}
    (hσ : range σ ⊆ S) : Continuous (nearDouble s (fun _ _ => .const _ y) n σ)
  mem {S : Set X} (hS : S ∈ 𝒮) {y : X} (hy : y ∈ S) {n : ℕ} {σ : C(Splx n, X)}
    (hσ : range σ ⊆ S) (h : σ ∈ A n) :
    nearSimplex s (fun _ _ => .const _ y) n σ ∈ A (n + 1 + n)

variable (s : X × X × ℝ → X)

/-- The chain of the segments from a chain to the point `y`. -/
def segmentCone (y : X) (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  prismChain (nearSimplex s fun _ _ => .const _ y) n

/-- The segments from a simplex, less those from its boundary, to its first vertex. -/
def segmentFill : ∀ n, SChain X n →ₗ[ℤ] SChain X (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun σ => -segmentCone s (σ (stdSimplex.vertex 0)) (n + 1)
      (single σ 1 - segmentFill n (sbdry X n (single σ 1)))

theorem segmentFill_single {n : ℕ} (σ : C(Splx (n + 1), X)) :
    segmentFill s (n + 1) (single σ 1) = -segmentCone s (σ (stdSimplex.vertex 0)) (n + 1)
      (single σ 1 - segmentFill s n (sbdry X n (single σ 1))) := by
  simp [segmentFill, linearCombination_single]

theorem map_mem_of_single {n : ℕ} {T : Set C(Splx n, X)} {c : SChain X n}
    (hc : c ∈ supported ℤ ℤ T) {M : Type*} [AddCommGroup M] (f : SChain X n →ₗ[ℤ] M)
    (P : Submodule ℤ M) (h : ∀ σ ∈ T, f (single σ 1) ∈ P) : f c ∈ P := by
  rw [supported_eq_span_single] at hc
  refine (Submodule.span_le (p := P.comap f)).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

namespace IsSegmentClass

variable {s} {𝒮 : Set (Set X)} {A : ∀ n, Set C(Splx n, X)} (h : IsSegmentClass 𝒮 s A)

include h

theorem sbdry_segmentCone {S : Set X} (hS : S ∈ 𝒮) {y : X} (hy : y ∈ S) {n : ℕ}
    {c : SChain X (n + 1)} (hc : c ∈ chainsIn S (n + 1)) :
    sbdry X (n + 1) (segmentCone s y (n + 1) c) + segmentCone s y n (sbdry X n c) =
      c.mapDomain (fun _ => .const _ y) - c :=
  sbdry_nearPrism h.apply_zero h.apply_one fun _ hσ => ⟨h.continuous hS hy (hc hσ), fun _ => rfl⟩

theorem segmentCone_mem_chainsIn {S : Set X} (hS : S ∈ 𝒮) {y : X} (hy : y ∈ S) {n : ℕ}
    {c : SChain X n} (hc : c ∈ chainsIn S n) : segmentCone s y n c ∈ chainsIn S (n + 1) :=
  nearPrism_mem_chainsIn h.apply_zero fun _ hσ _ _ ht => h.apply_mem hS (hc hσ ⟨_, rfl⟩) hy ht

theorem segmentCone_mem {S : Set X} (hS : S ∈ 𝒮) {y : X} (hy : y ∈ S) {n : ℕ} {c : SChain X n}
    (hc : c ∈ chainsIn S n) (hA : c ∈ supported ℤ ℤ (A n)) :
    segmentCone s y n c ∈ supported ℤ ℤ (A (n + 1)) := by
  classical
  rw [segmentCone, prismChain, linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ fun τ hτ => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact h.isAffineStable (h.mem hS hy (hc hσ) (hA hσ)) w

theorem segmentFill_mem_chainsIn {S : Set X} (hS : S ∈ 𝒮) (n : ℕ) {c : SChain X n}
    (hc : c ∈ chainsIn S n) : segmentFill s n c ∈ chainsIn S (n + 1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    refine map_mem_of_single hc _ _ fun σ hσ => ?_
    rw [segmentFill_single]
    have hσ' := single_mem_chainsIn hσ 1
    exact neg_mem (h.segmentCone_mem_chainsIn hS (hσ ⟨_, rfl⟩)
      (sub_mem hσ' (ih (sbdry_mem_chainsIn hσ'))))

theorem segmentFill_mem {S : Set X} (hS : S ∈ 𝒮) (n : ℕ) {c : SChain X n} (hc : c ∈ chainsIn S n)
    (hA : c ∈ supported ℤ ℤ (A n)) : segmentFill s n c ∈ supported ℤ ℤ (A (n + 1)) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    refine map_mem_of_single (T := {σ | range σ ⊆ S} ∩ A (n + 1)) ?_ _ _ fun σ hσ => ?_
    · rw [supported_inter]
      exact ⟨hc, hA⟩
    rw [segmentFill_single]
    have hσS := single_mem_chainsIn hσ.1 1
    have hσA := single_mem_supported ℤ (1 : ℤ) hσ.2
    have hb := sbdry_mem_chainsIn hσS
    exact neg_mem (h.segmentCone_mem hS (hσ.1 ⟨_, rfl⟩)
      (sub_mem hσS (h.segmentFill_mem_chainsIn hS n hb))
      (sub_mem hσA (ih hb (h.isAffineStable.sbdry_mem hσA))))

/-- Chains of vertices belong to the class. -/
theorem mem_zero (c : SChain X 0) : c ∈ supported ℤ ℤ (A 0) := fun σ _ => by
  have : σ = .const _ (σ default) := ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _)
  exact this ▸ h.const_mem 0 _

theorem sub_segmentFill_mem_aux {S : Set X} (hS : S ∈ 𝒮) {n : ℕ} {c : SChain X (n + 1)}
    (hc : c ∈ chainsIn S (n + 1)) (hb : ∀ c ∈ chainsIn S (n + 1),
      sbdry X n (c - segmentFill s n (sbdry X n c)) ∈ supported ℤ ℤ (A n)) :
    c - sbdry X (n + 1) (segmentFill s (n + 1) c) - segmentFill s n (sbdry X n c) ∈
      supported ℤ ℤ (A (n + 1)) := by
  refine map_mem_of_single hc (LinearMap.id - sbdry X (n + 1) ∘ₗ segmentFill s (n + 1) -
    segmentFill s n ∘ₗ sbdry X n) _ fun σ hσ => ?_
  have hσS := single_mem_chainsIn hσ 1
  have hy : σ (stdSimplex.vertex 0) ∈ S := hσ ⟨_, rfl⟩
  set d := single σ 1 - segmentFill s n (sbdry X n (single σ 1)) with hd
  have hdS : d ∈ chainsIn S (n + 1) :=
    sub_mem hσS (h.segmentFill_mem_chainsIn hS n (sbdry_mem_chainsIn hσS))
  have hcone := h.sbdry_segmentCone hS hy hdS
  have key : (LinearMap.id - sbdry X (n + 1) ∘ₗ segmentFill s (n + 1) -
      segmentFill s n ∘ₗ sbdry X n : SChain X (n + 1) →ₗ[ℤ] SChain X (n + 1)) (single σ 1) =
        d.mapDomain (fun _ => .const _ (σ (stdSimplex.vertex 0))) -
          segmentCone s (σ (stdSimplex.vertex 0)) n (sbdry X n d) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, segmentFill_single,
      map_neg, ← hd]
    rw [eq_sub_of_add_eq hcone, hd]
    abel
  rw [key]
  refine sub_mem (fun τ hτ => ?_)
    (h.segmentCone_mem hS hy (sbdry_mem_chainsIn hdS) (hb _ hσS))
  classical
  obtain ⟨-, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact h.const_mem _ _

/-- A chain in a small set differs from its segments, and from those of its boundary, by a chain of
the class. -/
theorem sub_segmentFill_mem {S : Set X} (hS : S ∈ 𝒮) (n : ℕ) {c : SChain X (n + 1)}
    (hc : c ∈ chainsIn S (n + 1)) :
    c - sbdry X (n + 1) (segmentFill s (n + 1) c) - segmentFill s n (sbdry X n c) ∈
      supported ℤ ℤ (A (n + 1)) := by
  induction n with
  | zero => exact h.sub_segmentFill_mem_aux hS hc fun _ _ => h.mem_zero _
  | succ n ih =>
    refine h.sub_segmentFill_mem_aux hS hc fun c hc => ?_
    have := ih (sbdry_mem_chainsIn hc)
    rwa [sbdry_sbdry, map_zero, sub_zero, ← map_sub] at this

/-- **The relative homology of the class vanishes.**  If the boundary of a chain lies in the class,
then the chain is homologous to one in the class, relative to the class. -/
theorem exists_sub_sbdry_mem (h𝒮 : ⋃ S ∈ 𝒮, interior S = univ) {n : ℕ} {c : SChain X (n + 1)}
    (hc : sbdry X n c ∈ supported ℤ ℤ (A n)) :
    ∃ b, c - sbdry X (n + 1) b ∈ supported ℤ ℤ (A (n + 1)) := by
  have hA := h.isAffineStable
  set d := toSmall 𝒮 (n + 1) c with hd
  have hdc : d = c - sbdry X (n + 1) (hop 𝒮 (n + 1) c) - hop 𝒮 n (sbdry X n c) := rfl
  have hbd : sbdry X n d ∈ supported ℤ ℤ ({σ | IsSmall 𝒮 σ} ∩ A n) := by
    rw [supported_inter]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, hd, sbdry_toSmall]
      exact smallSupp_toSmall h𝒮 _
    · rw [hdc, map_sub, map_sub, sbdry_sbdry, sub_zero]
      exact sub_mem hc (hA.sbdry_mem (hA.hop_mem 𝒮 hc))
  refine ⟨hop 𝒮 (n + 1) c + segmentFill s (n + 1) d, ?_⟩
  have h1 : d - sbdry X (n + 1) (segmentFill s (n + 1) d) - segmentFill s n (sbdry X n d) ∈
      supported ℤ ℤ (A (n + 1)) :=
    map_mem_of_single (smallSupp_toSmall h𝒮 c) (LinearMap.id -
      sbdry X (n + 1) ∘ₗ segmentFill s (n + 1) - segmentFill s n ∘ₗ sbdry X n) _
        fun σ ⟨S, hS, hσ⟩ => h.sub_segmentFill_mem hS n (single_mem_chainsIn hσ 1)
  have h2 : segmentFill s n (sbdry X n d) ∈ supported ℤ ℤ (A (n + 1)) :=
    map_mem_of_single hbd _ _ fun σ ⟨⟨S, hS, hσ⟩, hσA⟩ =>
      h.segmentFill_mem hS n (single_mem_chainsIn hσ 1) (single_mem_supported ℤ 1 hσA)
  convert add_mem (add_mem h1 h2) (hA.hop_mem 𝒮 hc) using 1
  rw [map_add, hdc]
  abel

end IsSegmentClass

end SingularSubdivision

end
