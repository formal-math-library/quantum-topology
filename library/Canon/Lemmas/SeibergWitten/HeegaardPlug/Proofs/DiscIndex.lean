/-
The holomorphic discs of a generic Heegaard diagram have positive index.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DegenerationInputs
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GenericDiagram

/-!
# The index of holomorphic discs

At a generic path of a Heegaard diagram all holomorphic discs are regular, and the translations of
the strip act on those that are not constant.  So the Maslov index of such a disc is at least one.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.exists_hasMaslovIndex`
-/

open FloerAnalysis FloerAnalysis.Duality HeegaardFloer Manifold Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}

/-- The ends of a Whitney disc lie on both tori. -/
theorem endpoints_mem {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk A B x y u) : x ∈ A ∩ B ∧ y ∈ A ∩ B := by
  have h (p : closedBall (0 : ℂ) 1) (h1 : ‖(p : ℂ)‖ = 1) (h0 : (p : ℂ).re = 0) : u p ∈ A ∩ B :=
    ⟨hu.2.2.1 p h1 h0.ge, hu.2.2.2 p h1 h0.le⟩
  exact ⟨hu.1 ⟨-Complex.I, by simp⟩ rfl ▸ h _ (by simp) (by simp),
    hu.2.1 ⟨Complex.I, by simp⟩ rfl ▸ h _ (by simp) (by simp)⟩

/-- **Holomorphic discs** of a generic diagram have a positive index, if they are not constant. -/
theorem IsGenericDiagram.exists_hasMaslovIndex (hE : IsGenericDiagram E) {y x : E.SymProduct}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) y x u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u) :
    ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x) := by
  have : IsManifold 𝓘(ℂ, Fin (E.genus + 1 - 1) → ℂ) 1 E.SymProduct :=
    IsManifold.of_le (n := ω) le_top
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨hl, hup, hc⟩ := RationalGrading.crossing_families E
  obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    hup hl (ContinuousMap.HomotopicWith.refl u hu)
  have hv := isWhitneyDisk_halfTurn hu
  have hμ' : IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) (Quot.mk _ ⟨halfTurn u, hv⟩) μ :=
    ⟨_, hv, rfl, hasMaslovIndex_halfTurn SymmetricProductSpace.mk_eq_mk_iff hup hl
      (crosses_symm hc) hu hμ⟩
  obtain ⟨hx, hy⟩ := endpoints_mem hv
  refine ⟨μ, hμ, ?_⟩
  by_cases hne : ∃ c c', halfTurn u c ≠ halfTurn u c'
  · have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
    have hr := FloerTheory.GenericPaths.isRegular_of_mem hd hE.mem_genericPaths
    exact .inl ((AnalyticBridge.data E hd).one_le_index_of_isMinusRegular (by norm_num)
      ENNReal.ofNat_ne_top hr.1 hr.2 ⟨x, hx⟩ ⟨y, hy⟩ _ _
      ⟨hE.mem_genericPaths.1.1, hv, rfl, isHolomorphicDisk_halfTurn (fun _ _ => rfl) h⟩ hne μ hμ')
  · refine .inr ⟨by_contra fun h0 => hne ?_, fun w => ?_⟩
    · exact GLUA.exists_ne_of_isMaslovIndex hl hup hc hx hμ' h0 hv rfl
    simp only [not_exists, not_not] at hne
    rw [← hv.1 StripPath.bottomPoint rfl, ← hne (negDisk w)]
    exact (DFunLike.congr_fun (halfTurn_halfTurn u) w).symm

end SeibergWitten.HeegaardPlug
