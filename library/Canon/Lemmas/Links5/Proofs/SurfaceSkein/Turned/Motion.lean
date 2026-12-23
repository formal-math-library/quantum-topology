/-
Motions of a thickened surface that keep the coupons of a ribbon diagram climbing are isotopies.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Canon.Published5.RibbonIsotopy

/-!
# Motions that keep the coupons of a ribbon diagram climbing

A smooth family of maps of `M × ℝ`, for an oriented surface `M`, that starts at the identity, does
not move the points near the ends of a ribbon diagram over `M`, and keeps its coupons climbing at
all times, moves the diagram through ribbon diagrams: this is an isotopy.

## Main results

* `Links5.SurfaceSkein.exists_ribbonIsotopyStep_of_motion`.
-/

open Bundle CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Links5.SurfaceSkein

open Published5 (RibbonIsotopyStep)
open FurtherNotions.RibbonGraphB.SurfaceDiagram (Data data data_injective)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The differential of a member of a smooth family, by that of the family. -/
theorem mfderiv_slice_apply {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : ℝ × M × ℝ → N} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) I ∞ g) (t : ℝ)
    (x : M × ℝ) (w : (ℝ × ℝ) × ℝ) :
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) I (fun y => g (t, y)) x w : E) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) I g (t, x) ((0 : ℝ), w) := by
  refine (mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) x
    (f := fun y : M × ℝ => (t, y)) (hg.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) w).trans ?_
  rw [mfderiv_prod_right]
  rfl

/-- The images of a smooth field of vectors along a smooth curve of `M × ℝ` under the differentials
of a smooth family of maps are smooth. -/
theorem contMDiff_spaceMapCLM_family {J : ℝ → M × ℝ → M × ℝ}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => J z.1 z.2))
    {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ fun s => (γ s).2)
    (hν : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)))
    (hν₃ : ContDiff ℝ ∞ fun s => (ν s).2.2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨(J p.1 (γ p.2)).1, ((spaceMapCLM (J p.1) (γ p.2) (ν p.2)).1,
          (spaceMapCLM (J p.1) (γ p.2) (ν p.2)).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (spaceMapCLM (J p.1) (γ p.2) (ν p.2)).2.2 := by
  have hline {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun s => (⟨f s, g s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro s
    rw [contMDiffAt_totalSpace]
    refine ⟨hf.contMDiff.contMDiffAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using hg.contMDiff.contMDiffAt
  have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun p : ℝ × ℝ => (⟨γ p.2, (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ)).comp ((hν.comp contDiff_snd.contMDiff).prodMk
        (hline (hγ.comp contDiff_snd) (hν₃.comp contDiff_snd)))
  have hlift' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))).tangent ∞
      (fun p : ℝ × ℝ => (⟨(p.1, γ p.2), ((0 : ℝ), (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (ℝ × M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M' := M × ℝ)).comp
        ((hline contDiff_fst contDiff_const).prodMk hlift)
  have h1 := ((contMDiff_fst.comp hJ).contMDiff_tangentMap le_rfl).comp hlift'
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, ℝ))).comp
    (((contMDiff_snd.comp hJ).contMDiff_tangentMap le_rfl).comp hlift')
  refine ⟨h1.congr fun p => ?_, contMDiff_iff_contDiff.1 (h2.congr fun p => ?_)⟩
  · have e := mfderiv_slice_apply (contMDiff_fst.comp hJ) p.1 (γ p.2)
      (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2)
    exact congrArg (fun w : ℝ × ℝ => (⟨(J p.1 (γ p.2)).1, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) e
  · exact mfderiv_slice_apply (contMDiff_snd.comp hJ) p.1 (γ p.2)
      (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Motions that keep the coupons climbing are isotopies.** A smooth family of maps of `M × ℝ`
that starts at the identity moves a ribbon diagram by an isotopy if at all times its members are
injective on the diagram and keep the orientation there, keep its inner points inside, are trivial
near its ends, and keep its coupons climbing. -/
theorem exists_ribbonIsotopyStep_of_motion (S : SurfaceDiagram U A B) {J : ℝ → M × ℝ → M × ℝ}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => J z.1 z.2)) (h0 : ∀ x, J 0 x = x)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (J t) S.support)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.1 ∈ U → x.2 ∈ Ioo (0 : ℝ) 1 →
      (J t x).1 ∈ U ∧ (J t x).2 ∈ Ioo (0 : ℝ) 1)
    (hface : ∀ t ∈ Icc (0 : ℝ) 1, ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), J t x = x)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, 0 < det3 (spaceMapDeriv (J t) x (1, 0, 0))
      (spaceMapDeriv (J t) x (0, 1, 0)) (spaceMapDeriv (J t) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (J t) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) :
    ∃ E : SurfaceDiagram U A B,
      RibbonIsotopyStep S E ∧ E.figure = S.figure.mapSpace (J 1) := by
  have hJt (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (J t) :=
    hJ.comp (contMDiff_const.prodMk contMDiff_id)
  have hplaque (c : Fin S.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
      S.plaque c q ∈ S.support := Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  let D (t : unitInterval) : SurfaceDiagram U A B :=
    S.mapSpace (hJt t) (hinj t t.2) (hin t t.2) (hface t t.2)
      (fun x hx => injective_of_det3_pos (spaceMapCLM (J t) x) (hdet t t.2 x hx))
      (fun c q hq => hdet t t.2 _ (hplaque c q hq)) (hup t t.2)
  refine ⟨D 1, ⟨D, ⟨S.graph, S.colouring, fun r p => J p.1 (S.strand r p.2),
    fun r p => spaceMapCLM (J p.1) (S.strand r p.2) (S.framing r p.2),
    fun c p => J p.1 (S.plaque c p.2), fun r => ?_, fun c => ?_, fun t => rfl⟩, ?_, rfl⟩,
    S.figure_mapSpace _ _ _ _ _ _ _⟩
  · have h := contMDiff_spaceMapCLM_family hJ (S.strand_contMDiff r).2 (S.framing_contMDiff r).1
      (S.framing_contMDiff r).2
    exact ⟨(hJ.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_strand r).comp contDiff_snd.contMDiff))).contMDiffOn, h.1.contMDiffOn,
      h.2.contDiffOn⟩
  · exact (hJ.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_plaque c).comp contDiff_snd.contMDiff))).contMDiffOn
  · refine data_injective ?_
    have h (x : M × ℝ) (v : ℝ × ℝ × ℝ) : spaceMapCLM (J 0) x v = v :=
      spaceMapDeriv_of_eventually_eq_id (Filter.Eventually.of_forall h0) v
    show (⟨S.graph, S.colouring, fun r s => J 0 (S.strand r s),
      fun r s => spaceMapCLM (J 0) (S.strand r s) (S.framing r s),
      fun c q => J 0 (S.plaque c q)⟩ : Data C M) = data S
    simp only [h0, h]
    rfl

end Links5.SurfaceSkein

end
