/-
Charts with empty link as families of open embeddings.
-/
import Canon.Lemmas.Topology.Conical.GlobalChart

/-!
# Charts with empty link as open embeddings

A chart with empty link is an open embedding of a Euclidean space, constant as a family over any
space of parameters.

## Main results

* `Topology.isOpenEmbeddingFamily_chart`, `Topology.isConicallySmoothOpenEmbedding_chart`
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel in
/-- A chart with empty link, as a constant family, is a conically smooth open embedding of the
Euclidean space of its dimension. -/
theorem isOpenEmbeddingFamily_chart {Y : ConicallySmoothStratifiedSpace}
    {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hφ : φ ∈ Y.charts)
    [IsEmpty φ.link.carrier] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily (X := Conical.euclidean φ.dim) (Y := Y) E
      fun z : E × EuclideanSpace ℝ (Fin φ.dim) => φ.map (z.2, OpenCone.apex) := by
  have hφe := Y.str.isOpenEmbedding_map hφ
  have hφc := Y.str.compactSpace_link hφ
  let τ : BasicChart ConicallySmoothStructure (Conical.euclidean φ.dim).toStratifiedSpace :=
    ⟨φ.dim, StratifiedSpace.empty, toStructure 1 Conical.emptyLink₁, fun z => z.1⟩
  have hτ : τ ∈ (Conical.euclidean φ.dim).charts := Conical.identityChart_mem_euclidean φ.dim
  have : IsEmpty τ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨hφs, G, hG, -⟩ := Y.str.isStratifiedOpenEmbedding_map hφ
  let e : EuclideanSpace ℝ (Fin φ.dim) ≃ₜ
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
    { toFun := fun p => (p, OpenCone.apex)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  have hpair : IsOpenEmbedding fun p : EuclideanSpace ℝ (Fin φ.dim) =>
      φ.map (p, OpenCone.apex) :=
    hφe.comp e.isOpenEmbedding
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.id.prodMap hpair,
    fun w w' _ => ?_,
    fun χ hχ ψ hψ g hg => ?_, fun k hk χ hχ ψ hψ g hg => ?_⟩
  · refine iff_of_true (le_of_eq ?_) le_rfl
    rw [← hG]
    exact (G.comm (w.2, OpenCone.apex)).trans (G.comm (w'.2, OpenCone.apex)).symm
  · have := Conical.isEmpty_link_euclidean hχ
    have hψe := Y.str.isOpenEmbedding_map hψ
    have hχc : ContDiff ℝ (⊤ : ℕ∞) fun p : EuclideanSpace ℝ (Fin χ.dim) =>
        id (α := EuclideanSpace ℝ (Fin φ.dim)) (χ.map (p, OpenCone.apex)) :=
      contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ
        (smoothOn_transition (Conical.euclidean φ.dim).str hχ hτ
          (fun z => (χ.map z, OpenCone.apex)) univ fun z _ => rfl))
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have h₂ := smoothOn_transition Y.str hφ hψ (Function.invFun ψ.map ∘ φ.map)
      (φ.map ⁻¹' range ψ.map) fun z hz => Function.invFun_eq hz
    let u : (E × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier →
        EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
      fun z => (χ.map (z.1.2, OpenCone.apex), OpenCone.apex)
    have h₁ : conicallySmoothLevel.SmoothOn χ.str φ.str (E × EuclideanSpace ℝ (Fin χ.dim))
        (EuclideanSpace ℝ (Fin φ.dim)) univ u :=
      smoothOn_of_contDiffOn _ _ isOpen_univ (hχc.comp contDiff_snd).contDiffOn
    have hu : ∀ z, φ.map (u z) = φ.map ((χ.prodMap E z).2, OpenCone.apex) := fun z =>
      congrArg φ.map (Prod.ext (congrArg χ.map (Prod.ext rfl (Subsingleton.elim _ _))) rfl)
    refine ((h₂.comp (h₁.mono (subset_univ _)) fun z hz => ?_)).congr fun z hz =>
      hψe.injective ((hg hz).trans ?_)
    · show φ.map (u z) ∈ range ψ.map
      rw [hu z]
      exact hz.2
    · show φ.map ((χ.prodMap E z).2, OpenCone.apex) =
        ψ.map (Function.invFun ψ.map (φ.map (u z)))
      rw [← hu z]
      exact (Function.invFun_eq (show φ.map (u z) ∈ range ψ.map from (hu z).symm ▸ hz.2)).symm
  · have := Conical.isEmpty_link_euclidean hψ
    have := Y.str.compactSpace_link hχ
    have hψe := (Conical.euclidean φ.dim).str.isOpenEmbedding_map hψ
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let P : Set ((E × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier) :=
      χ.prodMap E ⁻¹'
        (range (fun z : E × EuclideanSpace ℝ (Fin φ.dim) => (z.1, φ.map (z.2, OpenCone.apex))) ∩
          k ⁻¹' range ψ.map)
    have hval : ∀ z ∈ P, ∃ p, φ.map (p, OpenCone.apex) = χ.map (z.1.2, z.2) ∧
        k (χ.prodMap E z) = p := fun z hz => by
      obtain ⟨⟨e, p⟩, hp⟩ := hz.1
      exact ⟨p, congrArg Prod.snd hp, hp ▸ hk (e, p)⟩
    have h₀ := Conical.smoothOn_base χ.str (U := P)
      (u := fun q : E × EuclideanSpace ℝ (Fin χ.dim) => q.2) isOpen_univ
      contDiff_snd.contDiffOn (mapsTo_univ _ _)
    have h₁ := smoothOn_transition Y.str hχ hφ (Function.invFun φ.map ∘ χ.map)
      (χ.map ⁻¹' range φ.map) fun z hz => Function.invFun_eq hz
    have h₂ : conicallySmoothLevel.SmoothOn φ.str τ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin φ.dim)) univ fun z => (z.1, OpenCone.apex) :=
      smoothOn_of_contDiffOn _ _ isOpen_univ contDiff_id.contDiffOn
    have h₃ := smoothOn_transition (Conical.euclidean φ.dim).str hτ hψ
      (Function.invFun ψ.map ∘ τ.map) (τ.map ⁻¹' range ψ.map) fun z hz => Function.invFun_eq hz
    have h₁₀ := h₁.comp h₀ fun z hz => by
      obtain ⟨p, hp, -⟩ := hval z hz
      exact ⟨_, hp⟩
    refine ((h₃.comp (h₂.comp h₁₀ (mapsTo_univ _ _)) fun z hz => ?_)).congr fun z hz =>
      hψe.injective ((hg hz).trans ?_)
    · show (Function.invFun φ.map (χ.map (z.1.2, z.2))).1 ∈ range ψ.map
      obtain ⟨p, hp, hkp⟩ := hval z hz
      rw [← hp, Function.leftInverse_invFun hφe.injective (p, OpenCone.apex)]
      exact hkp ▸ hz.2
    · show k (χ.prodMap E z) =
        ψ.map (Function.invFun ψ.map (Function.invFun φ.map (χ.map (z.1.2, z.2))).1)
      obtain ⟨p, hp, hkp⟩ := hval z hz
      rw [← hp, Function.leftInverse_invFun hφe.injective (p, OpenCone.apex), ← hkp]
      exact (Function.invFun_eq hz.2).symm

/-- A chart with empty link is a conically smooth open embedding of the Euclidean space of its
dimension. -/
theorem isConicallySmoothOpenEmbedding_chart {Y : ConicallySmoothStratifiedSpace}
    {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hφ : φ ∈ Y.charts)
    [IsEmpty φ.link.carrier] :
    IsConicallySmoothOpenEmbedding (X := Conical.euclidean φ.dim) (Y := Y)
      fun p : EuclideanSpace ℝ (Fin φ.dim) => φ.map (p, OpenCone.apex) := by
  have hf := isOpenEmbeddingFamily_chart hφ (Fin 0 → ℝ)
  obtain ⟨-, G, hG, -⟩ := Y.str.isStratifiedOpenEmbedding_map hφ
  refine hf.isConicallySmoothOpenEmbedding
    ⟨⟨fun p => φ.map (p, OpenCone.apex), (hf.isOpenEmbedding 0).continuous⟩,
      ContinuousMap.const _ (Y.toStratifiedSpace.strat (φ.map (0, OpenCone.apex))), fun p => ?_⟩
    (fun _ => rfl) fun _ _ _ => le_rfl
  show Y.toStratifiedSpace.strat (φ.map (p, OpenCone.apex)) = _
  rw [← hG]
  exact (G.comm (p, OpenCone.apex)).trans (G.comm (0, OpenCone.apex)).symm

end Topology
