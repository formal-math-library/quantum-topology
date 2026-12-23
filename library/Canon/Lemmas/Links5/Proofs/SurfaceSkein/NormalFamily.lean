/-
Smooth families of ribbon diagrams over a surface given by band vectors have smooth normals.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Extension
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Shown
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Steady
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Normals along the ribbons of a family of diagrams

Near each time the members of a smooth family of ribbon diagrams given by band vectors have normals
that depend smoothly on the time.

## Main results

* `Links5.SurfaceSkein.exists_isNormalFraming`: the normals.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open Canon.SkeinDiagram (IsDiagramFamily)
open RibbonGraphB (IsOrientedAtlas det3 outward spaceDeriv)

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivatives of a smooth map into `M × ℝ` are smooth. -/
theorem isSmoothAlong_spaceDeriv {P : F → M × ℝ}
    (hP : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ P) (w z : F) :
    IsSmoothAlong (fun z => (P z).1) (fun z => spaceDeriv P z w) univ z where
  horizontal :=
    (((hP.fst.contMDiff_tangentMap (m := ∞) le_rfl).comp (contMDiffOn_univ.1
      (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨contMDiffOn_id, contMDiffOn_const (c := w)⟩))) z).contMDiffWithinAt
  vertical := ((hP.snd.contDiff.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := w))).contDiffAt.contDiffWithinAt

/-- A smooth family of vectors of `M × ℝ`, written as triples, is smooth. -/
theorem isSmoothAlong_triple {Q : F → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
    (hQ : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ Q) (z : F) :
    IsSmoothAlong (fun z => (Q z).proj.1) (fun z => triple (Q z).2) univ z where
  horizontal :=
    ((contMDiff_equivTangentBundleProd (n := ∞)).comp hQ).fst.contMDiffAt.contMDiffWithinAt
  vertical := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
    ((contMDiff_equivTangentBundleProd (n := ∞)).comp hQ).snd).contDiff.contDiffAt.contDiffWithinAt

end Smooth

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} [T2Space M] [IsOrientedAtlas M] {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → M × ℝ}

/-- **Near each time the members of a smooth family of ribbon diagrams have normals that depend
smoothly on the time.** -/
theorem exists_isNormalFraming (hf : IsDiagramFamily T loop edge coupon) (s₀ : ℝ) :
    ∃ (γ : T.graph.Strand → ℝ × ℝ → M × ℝ) (ν : T.graph.Strand → ℝ × ℝ → ℝ × ℝ × ℝ),
      ∀ᶠ s in 𝓝 s₀, (∀ e u, IsSmoothAlong (fun z => (γ e z).1) (ν e) univ (s, u) ∧
        ContDiffAt ℝ ∞ (fun z => (γ e z).2) (s, u)) ∧
          IsNormalFraming (steadyMember hf s₀ s) (fun e u => γ e (s, u)) fun e u => ν e (s, u) := by
  let q : T.graph.Strand → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) :=
    Sum.elim loop edge
  have hband : ∀ s e u, (steadyMember hf s₀ s).graph.band e u = q e (s, u) := by
    rintro s (i | i) u <;> rfl
  have hF : ∀ e, ∃ F : ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ F ∧
        ∀ᶠ s in 𝓝 s₀, ∀ u ∈ T.graph.domain e, F (s, u) = q e (s, u) := by
    rintro (i | i)
    · exact ⟨loop i, hf.smooth_loop i, .of_forall fun _ _ _ => rfl⟩
    · exact exists_extension (.of_forall fun s u hu => hf.smooth_edge i (s, u) ⟨mem_univ _, hu⟩)
  choose F hFs hFq using hF
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ e, ∀ u ∈ T.graph.domain e, F e (s, u) = q e (s, u) :=
    eventually_all.2 hFq
  have hP : ∀ e, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ fun z => (F e z).proj := fun e =>
    (Bundle.contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) : M × ℝ → Type _)).comp (hFs e)
  set v : T.graph.Strand → ℝ × ℝ → ℝ × ℝ × ℝ := fun e z =>
    spaceDeriv (fun z => (F e z).proj) z (0, 1)
  have hv : ∀ s, (∀ e, ∀ u ∈ T.graph.domain e, F e (s, u) = q e (s, u)) →
      ∀ e, ∀ u ∈ T.graph.domain e,
        v e (s, u) = triple ((steadyMember hf s₀ s).graph.velocity e u) := fun s hs e u hu => by
    refine Eq.trans ?_ (spaceDeriv_eq_velocity (T := steadyMember hf s₀ s) (e := e)
      (γ := fun u => (F e (s, u)).proj) ((hP e).comp (contDiff_prodMk_right s).contMDiff)
      (fun u hu => congrArg Bundle.TotalSpace.proj ((hs e u hu).trans (hband s e u).symm)) hu)
    exact (RibbonGraphB.spaceDeriv_comp (P := fun z => (F e z).proj) (g := fun u => (s, u))
      ((hP e).mdifferentiableAt (by simp)) (hasFDerivAt_prodMk_right s u) 1).symm
  -- normals over the compact part of the surface that the ribbons meet
  set P : Set M := range (fun j => (X.point j).proj) ∪ range fun j => (Y.point j).proj
  have hPf : P.Finite := (finite_range _).union (finite_range _)
  set K := (⋃ e, (fun z => (q e z).proj.1) '' (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc 0 1)) ∪ P
  have hK : IsCompact K := by
    refine (isCompact_iUnion fun e => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ?_).union hPf.isCompact
    have hc : ContinuousOn (q e) (univ ×ˢ Icc 0 1) := by
      rcases e with i | i
      exacts [(hf.smooth_loop i).continuous.continuousOn, (hf.smooth_edge i).continuousOn]
    exact ((FiberBundle.continuous_proj ((ℝ × ℝ) × ℝ)
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) : M × ℝ → Type _)).comp_continuousOn
        (hc.mono (prod_mono (subset_univ _) le_rfl))).fst
  have hqK : ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), ∀ e, ∀ u ∈ T.graph.domain e, (q e (s, u)).proj.1 ∈ K :=
    fun s hs e u hu => by
      obtain ⟨u', hu', h⟩ := exists_mem_Icc_band_eq (steadyMember hf s₀ s) e hu
      exact .inl (mem_iUnion.2 ⟨e, (s, u'), ⟨hs, hu'⟩, congrArg (fun d => d.proj.1)
        ((hband s e u).symm.trans (h.trans (hband s e u'))).symm⟩)
  obtain ⟨N, hN, hNP, hNs⟩ := exists_normal hK hPf subset_union_right
  set n : T.graph.Strand → ℝ × ℝ → ℝ × ℝ × ℝ := fun e z =>
    N (F e z).proj.1 (v e z) (triple (F e z).2)
  have hn : ∀ᶠ s in 𝓝 s₀, ∀ e, ∀ u ∈ T.graph.domain e,
      IsSmoothAlong (fun z => (F e z).proj.1) (n e) univ (s, u) := by
    filter_upwards [hev, Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs hsI e u hu
    refine hNs ?_ ?_ (isSmoothAlong_spaceDeriv (hP e) _ _) (isSmoothAlong_triple (hFs e) _)
    · rw [hs e u hu]
      exact hqK s hsI e u hu
    · rw [hv s hs e u hu]
      exact (map_ne_zero_iff _ triple.injective).2
        (((steadyMember hf s₀ s).graph.linearIndependent_band e hu).ne_zero 0)
  have hγν : ∀ e, ∃ (γ : ℝ × ℝ → M × ℝ) (ν : ℝ × ℝ → ℝ × ℝ × ℝ), ∀ᶠ s in 𝓝 s₀,
      (∀ u, IsSmoothAlong (fun z => (γ z).1) ν univ (s, u) ∧
        ContDiffAt ℝ ∞ (fun z => (γ z).2) (s, u)) ∧
      ∀ u ∈ T.graph.domain e, γ (s, u) = (F e (s, u)).proj ∧ ν (s, u) = n e (s, u) := by
    rintro (i | i)
    · refine ⟨_, _, hn.mono fun s hs => ⟨fun u => ⟨hs (Sum.inl i) u (mem_univ u), ?_⟩,
        fun u _ => ⟨rfl, rfl⟩⟩⟩
      exact (hP (Sum.inl i)).snd.contDiff.contDiffAt
    · set e : T.graph.Strand := Sum.inr i
      obtain ⟨G, hG, hGe⟩ := exists_extension (a := s₀)
        (I := 𝓘(ℝ, ℝ × ℝ).tangent.prod 𝓘(ℝ, ℝ × ℝ)) (f := fun z =>
          ((⟨(F e z).proj.1, ((n e z).1, (n e z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M),
            ((n e z).2.2, (F e z).proj.2))) (hn.mono fun s hs u hu => by
        have h := hs e u hu
        exact (h.horizontal.prodMk (h.vertical.prodMk
          (hP e).snd.contDiff.contDiffAt.contDiffWithinAt).contMDiffWithinAt).mono (subset_univ _))
      refine ⟨fun z => ((G z).1.proj, (G z).2.2), fun z => ((G z).1.2.1, (G z).1.2.2, (G z).2.1),
        hGe.mono fun s hs => ⟨fun u => ⟨⟨?_, ?_⟩, ?_⟩, fun u hu => ?_⟩⟩
      · exact hG.fst.contMDiffAt.contMDiffWithinAt
      · exact hG.snd.contDiff.fst.contDiffAt.contDiffWithinAt
      · exact hG.snd.contDiff.snd.contDiffAt
      · dsimp only
        rw [hs u hu]
        exact ⟨rfl, rfl⟩
  choose γ ν hγν using hγν
  refine ⟨γ, ν, ?_⟩
  filter_upwards [hev, eventually_all.2 hγν, Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)]
    with s hs h hsI
  refine ⟨fun e => (h e).1, ?_⟩
  set U := steadyMember hf s₀ s
  have hγ : ∀ e, ∀ u ∈ U.graph.domain e, γ e (s, u) = U.graph.curve e u := fun e u hu =>
    ((h e).2 u hu).1.trans (congrArg Bundle.TotalSpace.proj ((hs e u hu).trans (hband s e u).symm))
  have hν : ∀ e, ∀ u ∈ U.graph.domain e, ν e (s, u) = N (U.graph.curve e u).1
      (triple (U.graph.velocity e u)) (triple (bandVector U e u)) := fun e u hu => by
    refine ((h e).2 u hu).2.trans ?_
    simp only [n]
    rw [hv s hs e u hu, hs e u hu, ← hband s e u]
    rfl
  refine ⟨fun e u => ?_, fun e => contDiff_iff_contDiffAt.2 fun u =>
    ((h e).1 u).2.comp u (contDiff_prodMk_right s).contDiffAt, fun i u => ?_, hγ, fun e u hu => ?_,
    fun Z hZ j e u hu ho => ?_⟩
  · obtain ⟨h₁, h₂⟩ := ((h e).1 u).1
    have hc := contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (F := ℝ) s
    exact ⟨h₁.comp u hc.contMDiff.contMDiffAt.contMDiffWithinAt (mapsTo_univ _ _),
      h₂.comp u hc.contDiffAt.contDiffWithinAt (mapsTo_univ _ _)⟩
  · have hb := U.graph.isFramedLinkBand.periodic i u
    have hvel := U.graph.velocity_eq_of_curve_eq (e := Sum.inl i) (e' := Sum.inl i) (mem_univ _)
      (mem_univ _) (congrArg Bundle.TotalSpace.proj hb)
    rw [hν _ _ (mem_univ _), hν _ _ (mem_univ _), hvel]
    exact congrArg (fun d => N d.proj.1 _ (triple d.2)) hb
  · rw [hν e u hu]
    refine hN _ ?_ _ _ (LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (U.graph.linearIndependent_band e hu) a b (triple.injective ?_))
    · rw [← hγ e u hu, ((h e).2 u hu).1, hs e u hu]
      exact hqK s hsI e u hu
    · exact (map_add triple _ _).trans ((congrArg₂ (· + ·) (map_smul triple a _)
        (map_smul triple b _)).trans (hab.trans (map_zero triple).symm))
  · obtain ⟨hp, hb, -, r, hr, hvel⟩ := ho
    have hr' : (if Z.upward j then r else -r) = r * outward (Z.upward j) := by
      cases Z.upward j <;> simp [outward]
    rw [hν e u hu, hp, bandVector, hb, hvel, hr']
    refine hNP _ ?_ (Z.upward j) (Z.point j).2 r hr
    rcases hZ with rfl | rfl
    exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩]

end Links5.SurfaceSkein

end
