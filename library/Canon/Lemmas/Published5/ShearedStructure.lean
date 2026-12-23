/-
Nearly symmetric structures other than the complex structure.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerTheory.SuturedTests.GenericNonconstant
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Nearly symmetric structures other than the complex structure

At a point off the closure of the open set on which they are given, a small shear moves the complex
structure, and it stays nearly symmetric.

## Main results

* `Published5.exists_isNearlySymmetricPathFor_ne_of_notMem`: such a structure.
* `Published5.exists_isNearlySymmetricPathFor_ne`: data of a multi-diagram have one.
-/

open Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5

/-- On a compact surface there is a nearly symmetric structure that is not the complex structure as
soon as there is a point off the closure of the open set. -/
theorem exists_isNearlySymmetricPathFor_ne_of_notMem {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ} (hd : 0 < d)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {x₀ : SymmetricProductSpace S d} (hx₀ : x₀ ∉ closure V) :
    ∃ J : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (fun _ => J) ∧
      J ≠ complexStructure (SymmetricProductSpace S d) := by
  obtain ⟨F, hFc, hF0, hFa, hFV, hFx⟩ :=
    FarFloer.Sutured.exists_shearedStructures hd isClosed_closure.isOpen_compl hx₀
  let c : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) →
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun J _ => J
  have hc : Continuous c := continuous_induced_dom
  have hlim : Tendsto (fun t => c (F t)) (𝓝 0)
      (𝓝[PathSpace.smoothPaths (Fin d → ℂ) (structureValues V)]
        complexStructurePath (SymmetricProductSpace S d)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc.comp hFc).tendsto' 0 _ (congrArg c hF0),
      Eventually.of_forall fun t => mem_smoothPaths_iff.2 ⟨hFa t, fun s _ x hx v => by
        show F t x v = _
        rw [hFV t x fun h => h (subset_closure hx)]
        rfl⟩⟩
  obtain ⟨t, h, ht⟩ := (((hlim.eventually (eventually_isNearlySymmetricPathFor hV hdiag
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g))).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  exact ⟨F t, h, fun e => hFx t ht (congrFun e _)⟩

/-- Data of a multi-diagram admit a nearly symmetric structure that is not the complex structure. -/
theorem exists_isNearlySymmetricPathFor_ne {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) :
    ∃ J : EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (fun _ => J) ∧
      J ≠ complexStructure (SymmetricProductSpace D.Surface D.d) := by
  have i₀ : Fin n := ⟨0, two_pos.trans_le D.two_le⟩
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨⟨-, -, hV, hdiag, -⟩, -⟩ := hJ₀ i₀ i₀
  exact exists_isNearlySymmetricPathFor_ne_of_notMem D.d_pos hV hdiag Δ.metric
    (x₀ := SymmetricProductSpace.mk fun k => D.curve i₀ k 1)
    fun h => disjoint_left.1 (Δ.disjoint_closure i₀) h ⟨_, fun k => ⟨1, rfl⟩, rfl⟩

end Published5

end
