/-
Twisted cochains glued from their restrictions to three sets.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.ExtendCochain
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Gluing cochains from three sets

Cochains on two sets of a cover, equal on their common part and zero on the common parts with a
third set, are one cochain that is zero on the third; when they are cocycles, so is some cochain
with these restrictions.  On the three sphere a cocycle of degree one is a coboundary.

## Main results

* `FarTopology.Rank.Base.exists_cochain_of_three`, `exists_cocycle_of_three`,
  `exists_primitive_of_three`.
* `FarTopology.Rank.Base.exists_eq_coboundary_sphere`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open SingularSubdivision (IsSmall)

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}
  {φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n} {U₁ U₂ U₃ : Set X}

/-- A cochain is zero on a set exactly when its restriction to it is zero. -/
theorem mem_vanishingCochains_iff_restrict (U : Set X) :
    φ ∈ vanishingCochains U n ↔ pullCochain ((ContinuousMap.id X).restrict U) φ = 0 := by
  have h := Rho.mem_vanishingCochains_range_iff (φ := φ)
    (e := (ContinuousMap.id X).restrict U) IsEmbedding.subtypeVal
  rwa [show range ((ContinuousMap.id X).restrict U) = U from Subtype.range_coe] at h

omit [Group Γ] in
/-- A cochain zero on a set is zero on a smaller one. -/
theorem vanishing_mono {U V : Set X} (h : U ⊆ V) (hφ : φ ∈ vanishingCochains V n) :
    φ ∈ vanishingCochains U n :=
  relativeCochains_le_of_subset h n hφ

/-- On a simplex inside a set, two cochains with the same restriction agree. -/
theorem apply_eq_of_sub_mem {U : Set X} (h : φ - ψ ∈ vanishingCochains U n)
    {σ : Twisted.Simplex X n} (hσ : ∀ t, toMap σ t ∈ U) : φ σ = ψ σ :=
  sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 h σ hσ)

/-- Differences of cochains zero on a set are zero on it. -/
theorem sub_mem_vanishing {U : Set X} (hφ : φ ∈ vanishingCochains U n)
    (hψ : ψ ∈ vanishingCochains U n) : φ - ψ ∈ vanishingCochains U n :=
  (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) U n).sub_mem hφ hψ

/-- The twisted coboundary of a cochain zero on a set is zero on the set. -/
theorem coboundary_mem_vanishing {U : Set X} (hφ : φ ∈ vanishingCochains U n) :
    equivariantCoboundary a φ ∈ vanishingCochains U (n + 1) :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    have h : ∀ i, φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 := fun i =>
      mem_relativeCochains_iff_forall.1 hφ _ (forall_toMap_δ_mem σ i hσ)
    simp [equivariantCoboundary, h]

/-- Cochains with the same restriction have coboundaries with the same restriction. -/
theorem coboundary_sub_mem {U : Set X} (h : φ - ψ ∈ vanishingCochains U n) :
    equivariantCoboundary a φ - equivariantCoboundary a ψ ∈ vanishingCochains U (n + 1) := by
  rw [← twistedCoboundary_apply, ← twistedCoboundary_apply, ← map_sub]
  exact coboundary_mem_vanishing h

/-- **Gluing cochains**: restrictions equal on the common part and zero on the third set. -/
theorem exists_cochain_of_three (h₁₂ : φ - ψ ∈ vanishingCochains (U₁ ∩ U₂) n)
    (h₁₃ : φ ∈ vanishingCochains (U₁ ∩ U₃) n) (h₂₃ : ψ ∈ vanishingCochains (U₂ ∩ U₃) n) :
    ∃ χ : singularCochain X (MonoidAlgebra ℂ Γ) n, χ - φ ∈ vanishingCochains U₁ n ∧
      χ - ψ ∈ vanishingCochains U₂ n ∧ χ ∈ vanishingCochains U₃ n := by
  classical
  refine ⟨fun σ => if ∀ t, toMap σ t ∈ U₁ then φ σ else if ∀ t, toMap σ t ∈ U₂ then ψ σ else 0,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  · simp only [Pi.sub_apply, if_pos hσ, sub_self]
  · simp only [Pi.sub_apply]
    split_ifs with h
    · exact mem_relativeCochains_iff_forall.1 h₁₂ σ fun t => ⟨h t, hσ t⟩
    · exact sub_self _
  · split_ifs with h h'
    · exact mem_relativeCochains_iff_forall.1 h₁₃ σ fun t => ⟨h t, hσ t⟩
    · exact mem_relativeCochains_iff_forall.1 h₂₃ σ fun t => ⟨h' t, hσ t⟩
    · rfl

/-- **Gluing cocycles.** -/
theorem exists_cocycle_of_three (ha : IsGroupCocycle a)
    (hcov : interior U₁ ∪ interior U₂ ∪ interior U₃ = univ)
    (hφ : equivariantCoboundary a φ ∈ vanishingCochains U₁ (n + 1))
    (hψ : equivariantCoboundary a ψ ∈ vanishingCochains U₂ (n + 1))
    (h₁₂ : φ - ψ ∈ vanishingCochains (U₁ ∩ U₂) n) (h₁₃ : φ ∈ vanishingCochains (U₁ ∩ U₃) n)
    (h₂₃ : ψ ∈ vanishingCochains (U₂ ∩ U₃) n) :
    ∃ χ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a χ = 0 ∧
      χ - φ ∈ vanishingCochains U₁ n ∧ χ - ψ ∈ vanishingCochains U₂ n ∧
        χ ∈ vanishingCochains U₃ n := by
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_cochain_of_three h₁₂ h₁₃ h₂₃
  have h𝒰 : ⋃ U ∈ ({U₁, U₂, U₃} : Set (Set X)), interior U = univ := by
    simpa [union_assoc] using hcov
  have hsmall : ∀ σ, IsSmall ({U₁, U₂, U₃} : Set (Set X)) (toMap σ) →
      equivariantCoboundary a χ σ = 0 := by
    rintro σ ⟨U, hU : U = U₁ ∨ U = U₂ ∨ U = U₃, hσU⟩
    have hσ : ∀ t, toMap σ t ∈ U := fun t => hσU ⟨t, rfl⟩
    rcases hU with rfl | rfl | rfl
    · exact (apply_eq_of_sub_mem (coboundary_sub_mem h₁) hσ).trans
        (mem_relativeCochains_iff_forall.1 hφ σ hσ)
    · exact (apply_eq_of_sub_mem (coboundary_sub_mem h₂) hσ).trans
        (mem_relativeCochains_iff_forall.1 hψ σ hσ)
    · exact mem_relativeCochains_iff_forall.1 (coboundary_mem_vanishing h₃) σ hσ
  obtain ⟨χ', hχ', he⟩ := exists_cocycle_eq_on_small h𝒰 ha χ hsmall
  have hsub : ∀ U ∈ ({U₁, U₂, U₃} : Set (Set X)), χ' - χ ∈ vanishingCochains U n :=
    fun U hU => mem_relativeCochains_iff_forall.2 fun σ hσ =>
      sub_eq_zero.2 (he σ ⟨U, hU, range_subset_iff.2 hσ⟩)
  refine ⟨χ', hχ', ?_, ?_, ?_⟩
  · rw [← sub_add_sub_cancel χ' χ φ]
    exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) U₁ n).add_mem (hsub _ (Or.inl rfl)) h₁
  · rw [← sub_add_sub_cancel χ' χ ψ]
    exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) U₂ n).add_mem
      (hsub _ (Or.inr (Or.inl rfl))) h₂
  · rw [← sub_add_cancel χ' χ]
    exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) U₃ n).add_mem
      (hsub _ (Or.inr (Or.inr rfl))) h₃

/-- **Gluing primitives**: a cocycle zero on the third set, with primitives on the first two. -/
theorem exists_primitive_of_three (ha : IsGroupCocycle a)
    (hcov : interior U₁ ∪ interior U₂ ∪ interior U₃ = univ)
    {θ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)} (hθ : equivariantCoboundary a θ = 0)
    (hθ₁ : equivariantCoboundary a φ - θ ∈ vanishingCochains U₁ (n + 1))
    (hθ₂ : equivariantCoboundary a ψ - θ ∈ vanishingCochains U₂ (n + 1))
    (hθ₃ : θ ∈ vanishingCochains U₃ (n + 1)) (h₁₂ : φ - ψ ∈ vanishingCochains (U₁ ∩ U₂) n)
    (h₁₃ : φ ∈ vanishingCochains (U₁ ∩ U₃) n) (h₂₃ : ψ ∈ vanishingCochains (U₂ ∩ U₃) n) :
    ∃ η ∈ vanishingCochains U₃ n, equivariantCoboundary a η = θ := by
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_cochain_of_three h₁₂ h₁₃ h₂₃
  have h𝒰 : ⋃ U ∈ ({U₁, U₂, U₃} : Set (Set X)), interior U = univ := by
    simpa [union_assoc] using hcov
  have hsmall : ∀ σ, IsSmall ({U₁, U₂, U₃} : Set (Set X)) (toMap σ) →
      equivariantCoboundary a χ σ = θ σ := by
    rintro σ ⟨U, hU : U = U₁ ∨ U = U₂ ∨ U = U₃, hσU⟩
    have hσ : ∀ t, toMap σ t ∈ U := fun t => hσU ⟨t, rfl⟩
    rcases hU with rfl | rfl | rfl
    · exact (apply_eq_of_sub_mem (coboundary_sub_mem h₁) hσ).trans
        (apply_eq_of_sub_mem hθ₁ hσ)
    · exact (apply_eq_of_sub_mem (coboundary_sub_mem h₂) hσ).trans
        (apply_eq_of_sub_mem hθ₂ hσ)
    · exact (mem_relativeCochains_iff_forall.1 (coboundary_mem_vanishing h₃) σ hσ).trans
        (mem_relativeCochains_iff_forall.1 hθ₃ σ hσ).symm
  obtain ⟨η, hη, he⟩ := exists_eq_coboundary_of_small h𝒰 ha hθ χ hsmall
  exact ⟨η, mem_relativeCochains_iff_forall.2 fun σ hσ =>
    (he σ ⟨U₃, Or.inr (Or.inr rfl), range_subset_iff.2 hσ⟩).trans
      (mem_relativeCochains_iff_forall.1 h₃ σ hσ), hη⟩

/-- **A cocycle of degree one on the three sphere is a coboundary.** -/
theorem exists_eq_coboundary_sphere
    {φ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (MonoidAlgebra ℂ Γ) 1}
    (hφ : equivariantCoboundary (fun _ => (1 : Γ)) φ = 0) :
    ∃ v, equivariantCoboundary (fun _ => (1 : Γ)) v = φ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let b : Twisted.Simplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      Multiplicative (MonoidAlgebra ℂ Γ) := fun σ => Multiplicative.ofAdd (φ σ)
  have hb : Twisted.IsCocycle b := fun τ => by
    have h : φ ((TopCat.toSSet.obj (TopCat.of
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).δ 0 τ) -
        φ ((TopCat.toSSet.obj (TopCat.of _)).δ 1 τ) +
        φ ((TopCat.toSSet.obj (TopCat.of _)).δ 2 τ) = 0 := by
      refine Eq.trans ?_ (congrFun hφ τ)
      simp [equivariantCoboundary, edgeValue, Fin.sum_univ_two, ← MonoidAlgebra.one_def]
      abel
    refine congrArg Multiplicative.ofAdd ?_
    rw [sub_add_eq_add_sub, sub_eq_zero] at h
    rw [← h]
    exact add_comm _ _
  have x₀ := Classical.arbitrary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  obtain ⟨u, hu⟩ := hb.exists_gauge_of_loops_eq (b := fun _ => 1) (fun _ => one_mul 1) x₀
    fun γ => by
      rw [hb.ofPath_eq_of_homotopic (SimplyConnectedSpace.paths_homotopic γ (Path.refl x₀)),
        hb.ofPath_refl]
  refine ⟨fun p => -Multiplicative.toAdd (u (toMap p (stdSimplex.vertex 0))), funext fun σ => ?_⟩
  have h := congrArg Multiplicative.toAdd (congrFun hu σ)
  simp only [Twisted.gauge, toAdd_mul, toAdd_inv, toAdd_one, b, toAdd_ofAdd] at h
  simp only [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def, one_mul,
    Twisted.toMap_δ_vertex]
  rw [show ((0 : Fin 2).succAbove 0) = 1 from rfl,
    show (Finset.univ : Finset (Fin (0 + 1))) = {0} from rfl, Finset.sum_singleton,
    show ((0 : Fin (0 + 1)).succ.succAbove 0) = (0 : Fin 2) from rfl]
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  simp
  abel

end FarTopology.Rank.Base

end
