import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.ArcLift
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper

/-!
# Cutting along one arc first

A cutting of a surface factors through the surface cut along one of its arcs: the pieces are
obtained from the latter by cutting along the lifts of the other arcs.

## Main results

* `Canon.SurfaceGluing.exists_factor`: the second cutting.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

variable {S : MarkedSurface}

/-- A continuous map into a piece over a smooth map of manifolds is smooth. -/
theorem contMDiff_lift (G : SurfaceGluing S) {k : Fin G.numPieces} {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → S.punctured}
    (hf : ContMDiff I (𝓡∂ 2) ∞ f) {g : M → (G.piece k).punctured} (hg : Continuous g)
    (he : ∀ x, G.proj k (g x) = f x) : ContMDiff I (𝓡∂ 2) ∞ g := by
  intro x
  set e := extChartAt I x
  have h : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (g ∘ e.symm) e.target :=
    G.contMDiffOn_lift (fun w hw => uniqueDiffOn_extChartAt_target x w hw)
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
      (hg.comp_continuousOn (continuousOn_extChartAt_symm x)) fun w _ => he _
  have hs : (chartAt H x).source ∈ 𝓝 x := chart_source_mem_nhds H x
  refine ((h.comp contMDiffOn_extChartAt fun y hy => e.map_source (by simpa [e] using hy)).congr
    fun y hy => ?_).contMDiffAt hs
  exact congrArg g (e.left_inv (by simpa [e] using hy)).symm

/-- A projection with a smooth lift preserving orientation makes the lift preserve orientation. -/
theorem isOrientationPreserving_lift (G : SurfaceGluing S) {k : Fin G.numPieces} {U : MarkedSurface}
    {f : U.punctured → S.punctured}
    (hf : IsOrientationPreserving U.puncturedOrientation S.puncturedOrientation f)
    {g : U.punctured → (G.piece k).punctured} (hg : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g)
    (he : ∀ x, G.proj k (g x) = f x) :
    IsOrientationPreserving U.puncturedOrientation (G.piece k).puncturedOrientation g := fun x => by
  obtain ⟨h, hv⟩ := hf x
  obtain ⟨h', hv'⟩ := G.proj_orientation k (g x)
  have hd : differential (𝓡∂ 2) (𝓡∂ 2) f x =
      (differential (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (g x)).comp (differential (𝓡∂ 2) (𝓡∂ 2) g x) := by
    rw [show f = G.proj k ∘ g from (funext he).symm]
    exact mfderiv_comp x ((G.proj_contMDiff k).mdifferentiable (by simp) _)
      (hg.mdifferentiable (by simp) x)
  refine ⟨rfl, fun v => (hv v).trans ?_⟩
  rw [hv' (frameMap _ _ v), show f x = G.proj k (g x) from (he x).symm, hd]
  rfl

variable (G : SurfaceGluing S)

/-- **Cutting along one arc first**: `G` is the surface cut along its arc `c₀` followed by a
cutting of that into the same pieces. -/
theorem exists_factor (c₀ : Fin G.numCuts) (G₁ : SurfaceGluing S) (k : Fin G₁.numPieces)
    (hk : ∀ j, j = k) (hpos : 0 < G₁.numCuts)
    (hcut : ∀ c, (G₁.cutArc c).inner = (G.cutArc c₀).inner) :
    ∃ H : SurfaceGluing (G₁.piece k), H.numPieces = G.numPieces ∧ HEq H.piece G.piece ∧
      H.numCuts + 1 = G.numCuts ∧
      (∀ i j x y, HEq i j → HEq x y → G₁.proj k (H.proj i x) = G.proj j y) ∧
      ∀ d, ∃ c, c ≠ c₀ ∧ G₁.projImage k (H.cutArc d).inner = (G.cutArc c).inner := by
  classical
  have hoff₁ : ∀ y : S.punctured, (y : S.carrier) ∉ (G.cutArc c₀).inner → y ∈ G₁.offCut :=
    fun y hy c hc => hy (hcut c ▸ hc)
  have hoff : G.offCut ⊆ G₁.offCut := fun y hy => hoff₁ y (hy c₀)
  -- the lifts of the projections
  have hlift : ∀ j, ∃ g : (G.piece j).punctured → (G₁.piece k).punctured, Continuous g ∧
      ∀ x, G₁.proj k (g x) = G.proj j x := fun j => by
    rcases isEmpty_or_nonempty (G.piece j).punctured with he | ⟨⟨x₀⟩⟩
    · exact ⟨isEmptyElim, continuous_of_discreteTopology, isEmptyElim⟩
    have := (G.piece j).secondCountableTopology_carrier
    obtain ⟨⟨i, z⟩, -⟩ := G₁.isQuotientMap.surjective (G.proj j x₀)
    obtain rfl := hk i
    have : Nonempty (G₁.piece i).punctured := ⟨z⟩
    obtain ⟨f', hf'c, hf'⟩ := G₁.exists_lift_of_forall_eq hk
      (X := (𝓡∂ 2).interior (G.piece j).punctured) (f := fun x => G.proj j x)
      ((G.proj_contMDiff j).continuous.comp continuous_subtype_val)
      fun x => hoff (G.proj_mem_offCut_of_isInteriorPoint x.2)
    obtain ⟨g, hgc, hg⟩ := G₁.exists_extend_lift (subset_univ _)
      (fun x _ => mem_closure_interior x)
      (fun x _ U hU => by
        obtain ⟨N, hN, hNU, -, hNc⟩ := exists_nhds_isPreconnected_inter_interior (J := 𝓡∂ 2) x hU
        exact ⟨N, hN, hNU, hNc⟩) (G.proj_contMDiff j).continuous.continuousOn
      (fun x hx => hoff (G.proj_mem_offCut_of_isInteriorPoint hx)) hf'c hf'
    exact ⟨g, continuousOn_univ.1 hgc, fun x => hg x (mem_univ x)⟩
  choose g hgc hg using hlift
  have hgs : ∀ j, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (g j) := fun j =>
    G₁.contMDiff_lift (G.proj_contMDiff j) (hgc j) (hg j)
  set q₁ := G₁.proj k
  set Φ := fun z : (Σ j, (G.piece j).punctured) => g z.1 z.2
  have hΦ : Continuous Φ := continuous_sigma hgc
  have hcomp : (q₁ ∘ Φ) = fun z => G.proj z.1 z.2 := funext fun z => hg z.1 z.2
  have hΦp : IsProperMap Φ :=
    isProperMap_of_comp_of_t2 hΦ (G₁.proj_contMDiff k).continuous (hcomp ▸ G.isProperMap_proj)
  have hinj₁ : ∀ a b : (G₁.piece k).punctured, q₁ a = q₁ b → q₁ a ∈ G₁.offCut → a = b :=
    fun a b h ha => eq_of_proj_eq_same h ha
  have hsur : Surjective Φ := fun w => by
    have hsub : (𝓡∂ 2).interior (G₁.piece k).punctured ⊆ range Φ := fun z hz => by
      obtain ⟨x, hx⟩ := G.isQuotientMap.surjective (q₁ z)
      exact ⟨x, hinj₁ _ _ ((hg x.1 x.2).trans hx)
        (by rw [show q₁ (Φ x) = q₁ z from (hg x.1 x.2).trans hx]
            exact G₁.proj_mem_offCut_of_isInteriorPoint hz)⟩
    exact closure_minimal hsub hΦp.isClosedMap.isClosed_range (mem_closure_interior w)
  have hquot : Topology.IsQuotientMap Φ := hΦp.isClosedMap.isQuotientMap hΦ hsur
  -- over a point of the first cut the lifts of the two points differ
  have hover : ∀ x x' : Σ j, (G.piece j).punctured, Φ x = Φ x' →
      (G.proj x.1 x.2 : S.carrier) ∈ (G.cutArc c₀).inner → x = x' := by
    intro x x' hxx hc
    set F := {z : Σ j, (G.piece j).punctured | G.proj z.1 z.2 = G.proj x.1 x.2} with hF
    have hF2 : F.ncard = 2 := (G.fibre_cut _ ⟨c₀, hc⟩).1
    have hF1 : (Φ '' F).ncard = 2 := by
      have h2 := (G₁.fibre_cut (G.proj x.1 x.2) ⟨⟨0, hpos⟩, (hcut _).symm ▸ hc⟩).1
      rw [show {z : Σ i, (G₁.piece i).punctured | G₁.proj z.1 z.2 = G.proj x.1 x.2} =
        Sigma.mk k '' (Φ '' F) from ?_] at h2
      · rwa [Set.ncard_image_of_injective _ sigma_mk_injective] at h2
      ext ⟨i, z⟩
      obtain rfl := hk i
      constructor
      · intro hz
        obtain ⟨w, rfl⟩ := hsur z
        exact ⟨Φ w, ⟨w, (hg w.1 w.2).symm.trans hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
        obtain rfl := sigma_mk_injective h
        exact (hg w.1 w.2).trans hw
    have hinjF : InjOn Φ F := (Set.ncard_image_iff (finite_of_ncard_ne_zero (by omega))).1
      (hF1.trans hF2.symm)
    exact hinjF rfl (show G.proj x'.1 x'.2 = G.proj x.1 x.2 by
      rw [← hg, ← hg]; exact congrArg q₁ hxx.symm) hxx
  -- the other arcs lifted
  obtain ⟨n, hn⟩ : ∃ n, G.numCuts = n + 1 := ⟨G.numCuts - 1, by have := c₀.isLt; omega⟩
  let c : Fin n → Fin G.numCuts := fun d => (finCongr hn).symm ((finCongr hn c₀).succAbove d)
  have hc₀ : ∀ d, c d ≠ c₀ := fun d h => Fin.succAbove_ne _ d
    (((finCongr hn).symm_apply_eq).1 h)
  have hcinj : Injective c := fun a b h =>
    Fin.succAbove_right_injective ((finCongr hn).symm.injective h)
  have hcall : ∀ e, e ≠ c₀ → ∃ d, c d = e := fun e he => by
    obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq ((finCongr hn).injective.ne he)
    exact ⟨d, (finCongr hn).symm_apply_eq.2 hd⟩
  have harc : ∀ d, ∃ b : IdealArc (G₁.piece k), b.IsInterior ∧
      G₁.projImage k b.inner = (G.cutArc (c d)).inner ∧
      ∀ z : (G₁.piece k).punctured, (q₁ z : S.carrier) ∈ (G.cutArc (c d)).inner →
        (z : (G₁.piece k).carrier) ∈ b.inner := fun d => by
    obtain ⟨k', b, hb, himg, hall⟩ := G₁.exists_lift_idealArc (G.cutArc (c d))
      (G.cutArc_isInterior _) fun e => hcut e ▸ G.cutArc_disjoint (hc₀ d)
    obtain rfl := hk k'
    refine ⟨b, hb, himg, fun z hz => ?_⟩
    obtain ⟨w, hw, he⟩ := hall ⟨k', z⟩ hz
    obtain rfl := sigma_mk_injective he
    exact hw
  choose b hb himg hall using harc
  have hmem : ∀ d (z : (G₁.piece k).punctured), (z : (G₁.piece k).carrier) ∈ (b d).inner →
      (q₁ z : S.carrier) ∈ (G.cutArc (c d)).inner := fun d z hz =>
    (himg d).subset ⟨z, hz, rfl⟩
  refine ⟨{
    numPieces := G.numPieces
    piece := G.piece
    numCuts := n
    cutArc := b
    cutArc_isInterior := hb
    cutArc_disjoint := fun d d' h => disjoint_left.2 fun x hx hx' => by
      obtain ⟨t, ht, rfl⟩ := hx
      exact (G.cutArc_disjoint (hcinj.ne h)).notMem_of_mem_left
        (hmem d ⟨_, (b d).notMem_marked t ht⟩ ⟨t, ht, rfl⟩)
        (hmem d' ⟨_, (b d).notMem_marked t ht⟩ hx')
    proj := g
    proj_contMDiff := hgs
    proj_orientation := fun j =>
      G₁.isOrientationPreserving_lift (G.proj_orientation j) (hgs j) (hg j)
    isQuotientMap := hquot
    injective_off_cut := fun x y h hz => ?_
    fibre_cut := fun z hz => ?_ }, rfl, HEq.rfl, hn.symm, ?_,
      fun d => ⟨c d, hc₀ d, himg d⟩⟩
  · by_cases hy : (G.proj x.1 x.2 : S.carrier) ∈ (G.cutArc c₀).inner
    · exact hover x y h hy
    refine G.eq_of_proj_eq (by rw [← hg, ← hg]; exact congrArg q₁ h) fun e he => ?_
    obtain ⟨d, rfl⟩ := hcall e fun h' => hy (h' ▸ he)
    exact hz d (hall d _ (by rw [← hg] at he; exact he))
  · obtain ⟨d, hd⟩ := hz
    have hy := hmem d z hd
    obtain ⟨h2, hbd⟩ := G.fibre_cut (q₁ z) ⟨c d, hy⟩
    have he : {x : Σ j, (G.piece j).punctured | g x.1 x.2 = z} =
        {x : Σ j, (G.piece j).punctured | G.proj x.1 x.2 = q₁ z} := by
      ext x
      refine ⟨fun h => (hg x.1 x.2).symm.trans (congrArg q₁ h), fun h => ?_⟩
      exact hinj₁ _ _ ((hg x.1 x.2).trans h) ((hg x.1 x.2).trans h ▸ hoff₁ _
        ((G.cutArc_disjoint (hc₀ d)).notMem_of_mem_left hy))
    exact ⟨he ▸ h2, fun x hx => hbd x (he.subset hx)⟩
  · rintro i j x y hij hxy
    obtain rfl := eq_of_heq hij
    obtain rfl := eq_of_heq hxy
    exact hg i x

end Canon.SurfaceGluing

end
