/-
Conical smoothness of a map is decided along the cone-loci.
-/
import Canon.Lemmas.Topology.Conical.Maps

/-!
# Conical smoothness is decided along the cone-loci

A chart of the link of a chart gives a chart of the space off the cone-locus, and every point lies
on the cone-locus of a chart. So a stratified map which is `C^k` for every `k` along the
cone-loci, in all charts where it takes the cone-locus into the cone-locus, is also conically
smooth away from them.

## Main results

* `Topology.ConicallySmoothStructure.exists_coneChart_mem_charts`.
* `Topology.isConicallySmoothMap_iff_along`.
-/

open Set

noncomputable section

namespace Topology

/-- A chart of the link of a chart gives a chart off the cone-locus, up to linear coordinates. -/
theorem ConicallySmoothStructure.exists_coneChart_mem_charts {X : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure X) {φ : BasicChart ConicallySmoothStructure X}
    (hφ : φ ∈ a.charts) {η : BasicChart ConicallySmoothStructure φ.link}
    (hη : η ∈ φ.str.charts) :
    ∃ (n : ℕ) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim)),
      (⟨n, η.link, η.str, fun z => φ.map (η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) (e z.1, z.2))⟩ :
        BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  let e : EuclideanSpace ℝ (Fin (φ.dim + (1 + η.dim))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hη e
  exact ⟨_, e, a.comp_mem_charts hφ _ η.str (φ.str.compactSpace_link hη)
    ((φ.str.rank_lt_of_mem hη).trans (a.rank_lt_of_mem hφ)) _
    ((a.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ⟩

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- A stratified map which is `C^k` for every `k` along the cone-loci, in the charts where it
takes the cone-locus into the cone-locus, is conically smooth in every pair of charts. -/
theorem smoothOn_of_along (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = f)
    (h : ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
      (∀ p, f (φ.map (p, OpenCone.apex)) ∈ range fun q => ψ.map (q, OpenCone.apex)) →
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
          ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hψ : ψ ∈ Y.charts)
    {U : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)}
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : EqOn (ψ.map ∘ g) (f ∘ φ.map) U) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U g := by
  induction hm : φ.str.height + ψ.str.height using WellFoundedLT.induction generalizing φ ψ U g with
  | _ m ih =>
  have hfc : Continuous f := hF ▸ F.toContinuousMap.continuous
  have hφe := X.str.isOpenEmbedding_map hφ
  have hψe := Y.str.isOpenEmbedding_map hψ
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hψe.toIsEmbedding.continuousOn_iff.2
    ((hfc.comp hφe.continuous).continuousOn.congr hg), fun p hp hpe => ?_, fun η hη => ?_,
    fun χ hχ k hk => ?_⟩
  · have hgp : ψ.map (g (p, OpenCone.apex)) = f (φ.map (p, OpenCone.apex)) := hg hp
    obtain ⟨τ, hτ, -, hτ₀, hsub, -⟩ := X.str.exists_chart_shrink hφ p
      (hψe.isOpen_range.preimage hfc) ⟨_, hgp⟩
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    let g' := Function.invFun ψ.map ∘ f ∘ τ.map
    have hg' : ∀ z, ψ.map (g' z) = f (τ.map z) := fun z =>
      Function.invFun_eq (hsub (mem_range_self z)).1
    have hlocus : ∀ v, f (τ.map (v, OpenCone.apex)) ∈
        range fun w => ψ.map (w, OpenCone.apex) := fun v => by
      have hsame : Y.toStratifiedSpace.strat (ψ.map (g' (v, OpenCone.apex))) =
          Y.toStratifiedSpace.strat (ψ.map ((g (p, OpenCone.apex)).1, OpenCone.apex)) := by
        obtain ⟨-, T, hT, -⟩ := X.str.isStratifiedOpenEmbedding_map hτ
        rw [← hpe, Prod.mk.eta, hgp, hg', ← hτ₀, ← hF, F.comm, F.comm, ← hT, T.comm, T.comm]
        rfl
      refine ⟨(g' (v, OpenCone.apex)).1, ?_⟩
      show ψ.map ((g' (v, OpenCone.apex)).1, OpenCone.apex) = _
      rw [← (Y.str.isStratifiedOpenEmbedding_map hψ).snd_eq_apex hsame, Prod.mk.eta, hg']
    have hk := smoothOn_transition X.str hφ hτ (Function.invFun τ.map ∘ φ.map)
      (φ.map ⁻¹' range τ.map) fun y hy => Function.invFun_eq hy
    have hpτ : (p, OpenCone.apex) ∈ φ.map ⁻¹' range τ.map := ⟨_, hτ₀⟩
    rw [ConicalLevel.SmoothOn.eq_1] at hk
    obtain ⟨W, hW, hpW, hA⟩ := hk.2.1 p hpτ (by
      rw [Function.comp_apply, ← hτ₀,
        Function.leftInverse_invFun (X.str.isOpenEmbedding_map hτ).injective])
    refine ⟨φ.map ⁻¹' range τ.map ∩ W, ((X.str.isOpenEmbedding_map hτ).isOpen_range.preimage
      hφe.continuous).inter hW, ⟨hpτ, hpW⟩, fun k => ?_⟩
    refine ((h τ hτ ψ hψ hlocus g' (fun z _ => hg' z) k).comp ((hA k).mono inter_subset_right)
      fun y _ => ⟨_, hg' _⟩).congr fun y hy => hψe.injective ((hg hy.1).trans ?_)
    exact (congrArg f (Function.invFun_eq hy.2.1)).symm.trans (hg' _).symm
  · obtain ⟨n, e, he⟩ := X.str.exists_coneChart_mem_charts hφ hη
    have := φ.str.compactSpace_link hη
    have h₁ := ih _ (hm ▸ Height.add_lt_left (φ.str.height_lt_of_mem hη) _) he hψ
      (U := {z | η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) (e z.1, z.2) ∈ U})
      (g := fun z => g (η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) (e z.1, z.2)))
      (fun z hz => hg hz) rfl
    refine (h₁.comp (Conical.smoothOn_base η.str isOpen_univ e.symm.contDiff.contDiffOn
      (mapsTo_univ _ _)) fun y hy => ?_).congr fun y _ => ?_
    · show η.coneChart _ (e (e.symm y.1), y.2) ∈ U
      rw [e.apply_symm_apply]
      exact hy
    · show g (η.coneChart _ y) = g (η.coneChart _ (e (e.symm y.1), y.2))
      rw [e.apply_symm_apply]
  · obtain ⟨n, e, he⟩ := Y.str.exists_coneChart_mem_charts hψ hχ
    have := ψ.str.compactSpace_link hχ
    have h₁ := ih _ (hm ▸ Height.add_lt_right (ψ.str.height_lt_of_mem hχ) _) hφ he
      (U := U ∩ g ⁻¹' range (χ.coneChart (EuclideanSpace ℝ (Fin ψ.dim))))
      (g := fun z => (e.symm (k z).1, (k z).2)) (fun z hz => by
        show ψ.map (χ.coneChart _ (e (e.symm (k z).1), (k z).2)) = _
        rw [e.apply_symm_apply]
        exact (congrArg ψ.map (hk hz)).trans (hg hz.1)) rfl
    refine ((Conical.smoothOn_base χ.str isOpen_univ e.contDiff.contDiffOn
      (mapsTo_univ _ univ)).comp h₁ (mapsTo_univ _ _)).congr fun z _ => ?_
    exact Prod.ext (e.apply_symm_apply _).symm rfl

/-- A map is conically smooth exactly when it is a stratified map which, in all charts where it
takes the cone-locus into the cone-locus, is `C^k` along the cone-locus for every `k`. -/
theorem isConicallySmoothMap_iff_along : IsConicallySmoothMap f ↔
    (∃ F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
      ⇑F.toContinuousMap = f) ∧
    ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
      (∀ p, f (φ.map (p, OpenCone.apex)) ∈ range fun q => ψ.map (q, OpenCone.apex)) →
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
          ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g :=
  ⟨fun hf => ⟨hf.1, fun φ hφ ψ hψ hl g hg => (hf.2 φ hφ ψ hψ hl g hg).2.1⟩,
    fun ⟨⟨F, hF⟩, h⟩ => isConicallySmoothMap_iff_smoothOn.2
      ⟨⟨F, hF⟩, fun _ hφ _ hψ _ hg => smoothOn_of_along F hF h hφ hψ hg⟩⟩

end Topology
