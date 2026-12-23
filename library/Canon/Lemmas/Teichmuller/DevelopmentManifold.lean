/-
The smooth structure of a surface with a developing map.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Teichmuller.SmoothStructure

/-!
# The smooth structure given by a developing map

A developing map of a surface without boundary is a local homeomorphism to the upper half-plane, and
its covering transformations are Möbius transformations.  So the surface has an oriented smooth
structure for which the local inverses of the developing map, followed by the projection, are
orientation-preserving local diffeomorphisms.

* `Teichmuller.IsDevelopment.isLocalHomeomorph_dev`
* `Teichmuller.IsDevelopment.exists_isManifold`
-/

open UpperHalfPlane Topology Filter
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Teichmuller

attribute [local instance] isManifold_real

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {π : X → S} {dev : X → ℍ}

/-- A developing map of a surface without boundary is a local homeomorphism. -/
theorem IsDevelopment.isLocalHomeomorph_dev (h : IsDevelopment π dev)
    (hS : ∀ s : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), s ∈ e.source) :
    IsLocalHomeomorph dev := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
  obtain ⟨V, hV, hinj⟩ := h.2.2.1 a
  obtain ⟨U, hUV, hU, ha⟩ := mem_nhds_iff.1 hV
  refine ⟨U, hU.mem_nhds ha, .of_continuous_injective_isOpenMap
    (h.2.1.comp continuous_subtype_val) (Set.injOn_iff_injective.1 (hinj.mono hUV)) ?_⟩
  refine Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ)
    (by simp) continuous_id Function.injective_id (fun b => ?_)
    (fun z => ⟨chartAt ℂ z, mem_chart_source ℂ z⟩) (h.2.1.comp continuous_subtype_val)
    (Set.injOn_iff_injective.1 (hinj.mono hUV))
  obtain ⟨e₁, hb, -⟩ := h.1.isLocalHomeomorph b
  obtain ⟨e₂, hb'⟩ := hS (e₁ b)
  exact ⟨(e₁.trans e₂).subtypeRestr (s := ⟨U, hU⟩) ⟨b⟩, by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨hb, hb'⟩⟩

/-- A surface with a developing map that is open has an oriented smooth structure for which the
inverse of the developing map, followed by the projection, is near every point an
orientation-preserving local diffeomorphism. -/
theorem IsDevelopment.exists_isManifold (h : IsDevelopment π dev) (hdev : IsLocalHomeomorph dev)
    (hπ : Function.Surjective π) (o₀ : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ) :
    ∃ (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ S) (o : Manifold.Orientation 𝓘(ℝ, ℂ) S),
      ∀ a, ∃ ψ : ℍ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (dev a) ∧
        o₀.PreservesAt o ψ (dev a) ∧ ∀ᶠ b in 𝓝 a, ψ (dev b) = π b := by
  let _ : ChartedSpace ℂ X := hdev.pullbackChartedSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := hdev.isManifold_pullbackChartedSpace _ _
  have hd := hdev.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℝ, ℂ) ∞
  have hd1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 dev := hd.contMDiff.of_le (by simp)
  have hdb : ∀ a, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) dev a) := fun a =>
    (hd a).bijective_mfderiv (by simp)
  set oX := o₀.comap dev hd1 hdb with hoX
  have hoXp : oX.Preserves o₀ dev := o₀.preserves_comap dev hd1 hdb
  -- the covering transformations are smooth and preserve the orientation
  have htr : ∀ a b, π a = π b → ∃ φ : X → X, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ a ∧ φ a = b ∧
      (∀ᶠ c in 𝓝 a, π (φ c) = π c) ∧ oX.PreservesAt oX φ a := fun a b hab => by
    obtain ⟨φ, g, hφa, hφπ, hφ⟩ := h.2.2.2 a b hab
    have e : dev ∘ φ = (fun z : ℍ => g • z) ∘ dev := funext hφ
    have hφs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ a :=
      ((hd (φ a)).contMDiffAt_comp_iff_left φ.continuous.continuousAt).1 (by
        rw [e]
        exact (contMDiff_sl2_smul g).contMDiffAt.comp a hd.contMDiff.contMDiffAt)
    refine ⟨φ, hφs, hφa, .of_forall hφπ, (hoXp (φ a)).of_comp_left ?_
      ((hd (φ a)).contMDiffAt.mdifferentiableAt (by simp)) (hφs.mdifferentiableAt (by simp))⟩
    rw [e]
    exact (preservesAt_smul o₀ (by simp) _).comp (hoXp a)
      ((contMDiff_sl2_smul g).contMDiffAt.mdifferentiableAt (by simp))
      ((hd a).contMDiffAt.mdifferentiableAt (by simp))
  have hπl := h.1.isLocalHomeomorph
  have htr' : Manifold.HasContMDiffTransitions 𝓘(ℝ, ℂ) ∞ π := fun a b hab => by
    obtain ⟨φ, h1, h2, h3, -⟩ := htr a b hab
    exact ⟨φ, h1, h2, h3⟩
  let _ : ChartedSpace ℂ S := hπl.chartedSpace hπ
  have hM : IsManifold 𝓘(ℝ, ℂ) ∞ S := Manifold.isManifold_chartedSpace hπl hπ htr'
  have hπd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π :=
    Manifold.isLocalDiffeomorph_chartedSpace hπl hπ htr'
  obtain ⟨o, ho, -⟩ := oX.existsUnique_preserves_of_isLocalDiffeomorph (by simp) hπd hπ
    fun a b hab => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := htr a b hab
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩
  refine ⟨_, hM, o, fun a => ⟨π ∘ (hd a).localInverse, ?_, ?_, ?_⟩⟩
  all_goals have ha : (hd a).localInverse (dev a) = a :=
    (hd a).localInverse_left_inv (hd a).localInverse_mem_target
  · exact (hd a).localInverse_isLocalDiffeomorphAt.comp _ S (by rw [ha]; exact hπd a)
  · refine (hoXp a).of_comp_right ?_ ?_ ((hd a).contMDiffAt.mdifferentiableAt (by simp))
    · exact (ho a).congr_of_eventuallyEq
        ((hd a).localInverse_eventuallyEq_left.mono fun b hb => (congrArg π hb).symm)
    · exact MDifferentiableAt.comp _
        (by rw [ha]; exact (hπd a).contMDiffAt.mdifferentiableAt (by simp))
        ((hd a).localInverse_mdifferentiableAt (by simp))
  · exact (hd a).localInverse_eventuallyEq_left.mono fun b hb => congrArg π hb

end Teichmuller
