import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.ExtendFrom

/-!
# Lifts to the pieces, up to the cuts

A map into a cut surface that sends a dense part of its domain off the cuts lifts to one piece,
continuously also where it meets the cuts, if that part is locally connected around each point of
the domain. A continuous lift of a smooth map along the projection of a piece is smooth.

## Main results

* `Canon.SurfaceGluing.exists_lift_extend`: the lift.
* `Canon.SurfaceGluing.contMDiffOn_lift`: its smoothness.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A continuous solution `g` of `f (g t) = a t` is smooth, for a smooth map `f` of manifolds with
boundary with bijective differentials. -/
theorem contMDiffOn_of_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [FiniteDimensional ℝ F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set G} (hD : UniqueDiffOn ℝ D) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x, Bijective (mfderiv I J f x)) {a : G → N} (ha : ContMDiffOn 𝓘(ℝ, G) J ∞ a D)
    {g : G → M} (hg : ContinuousOn g D) (he : ∀ t ∈ D, f (g t) = a t) :
    ContMDiffOn 𝓘(ℝ, G) I ∞ g D := 
  contMDiffOn_of_comp_eq_on hD isOpen_univ hf.contMDiffOn (fun x _ => hbij x) ha hg
    (mapsTo_univ _ _) he

namespace SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- Over each point of the surface lie finitely many points of a piece. -/
lemma finite_fibre (k : Fin G.numPieces) (y : S.punctured) : (G.proj k ⁻¹' {y}).Finite := by
  by_cases h : ∃ c, (y : S.carrier) ∈ (G.cutArc c).inner
  · refine (finite_of_ncard_ne_zero (s := {x : (Σ k, (G.piece k).punctured) | G.proj x.1 x.2 = y})
      (by rw [(G.fibre_cut y h).1]; norm_num)).preimage
        (f := Sigma.mk k) sigma_mk_injective.injOn |>.subset fun x hx => hx
  · push Not at h
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    exact eq_of_proj_eq_same (ha.trans hb.symm) (by rw [show G.proj k a = y from ha]; exact h)

/-- A continuous lift of a smooth map along a projection is smooth. -/
theorem contMDiffOn_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    (hD : UniqueDiffOn ℝ D) {k : Fin G.numPieces} {a : E → S.punctured}
    (ha : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ a D) {g : E → (G.piece k).punctured}
    (hg : ContinuousOn g D) (he : ∀ t ∈ D, G.proj k (g t) = a t) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ g D :=
  contMDiffOn_of_comp_eq hD (G.proj_contMDiff k) (fun x => (G.proj_orientation k x).bijective)
    ha hg he

/-- A continuous lift to a piece, given on a dense part `O` of `K` that is sent off the cuts,
extends continuously to `K`, if `O` is locally connected around each point of `K`. -/
theorem exists_extend_lift {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {k : Fin G.numPieces} [Nonempty (G.piece k).punctured]
    {K O : Set X} (hOK : O ⊆ K) (hdense : K ⊆ closure O)
    (hloc : ∀ x ∈ K, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O))
    {f : X → S.punctured} (hf : ContinuousOn f K) (hoff : ∀ x ∈ O, f x ∈ G.offCut)
    {f' : O → (G.piece k).punctured} (hf'c : Continuous f') (hf' : ∀ x, G.proj k (f' x) = f x) :
    ∃ g : X → (G.piece k).punctured, ContinuousOn g K ∧ ∀ x ∈ K, G.proj k (g x) = f x := by
  classical
  set g₀ : X → (G.piece k).punctured := fun x =>
    if h : x ∈ O then f' ⟨x, h⟩ else Classical.arbitrary _
  have hg₀ : ∀ x ∈ O, G.proj k (g₀ x) = f x := fun x hx => by simp [g₀, hx, hf']
  have hg₀c : ContinuousOn g₀ O := continuousOn_iff_continuous_domRestrict.2
    (hf'c.congr fun x => by simp [g₀, Set.domRestrict, x.2])
  have htend : ∀ x ∈ K, Tendsto f (𝓝[O] x) (𝓝 (f x)) := fun x hx => (hf x hx).mono hOK
  -- near `x` the lift stays near the points over `f x`
  have hnear : ∀ x ∈ K, ∀ W : Set (G.piece k).punctured, IsOpen W →
      G.proj k ⁻¹' {f x} ⊆ W → ∀ᶠ z in 𝓝[O] x, g₀ z ∈ W := by
    intro x hx W hW hPW
    by_contra hnot
    obtain ⟨z, hzx, hz⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hnot).and_eventually self_mem_nhdsWithin)
    set A : Set (Σ k, (G.piece k).punctured) := range fun n => ⟨k, g₀ (z n)⟩
    have hlim : Tendsto (fun n => f (z n)) atTop (𝓝 (f x)) := (htend x hx).comp hzx
    have hAc : IsClosed A := by
      refine isClosed_of_closure_subset fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ : ∃ w ∈ closure (range fun n => g₀ (z n)), Sigma.mk k w = y := by
        rw [show A = Sigma.mk k '' range fun n => g₀ (z n) from
          (range_comp (Sigma.mk k) _), Topology.IsClosedEmbedding.sigmaMk.closure_image_eq] at hy
        exact hy
      have h1 : G.proj k w ∈ insert (f x) (range fun n => f (z n)) := by
        refine hlim.isCompact_insert_range.isClosed.closure_subset_iff.2 subset_rfl
          ((map_mem_closure (G.proj_contMDiff k).continuous hw ?_))
        rintro _ ⟨n, rfl⟩
        exact Or.inr ⟨n, (hg₀ _ (hz n).2).symm⟩
      rcases h1 with h1 | ⟨n, hn⟩
      · obtain ⟨v, hvW, n, rfl⟩ := mem_closure_iff.1 hw W hW (hPW h1)
        exact absurd hvW (hz n).1
      · refine ⟨n, ?_⟩
        show (⟨k, g₀ (z n)⟩ : Σ k, (G.piece k).punctured) = ⟨k, w⟩
        have e : G.proj k (g₀ (z n)) = G.proj k w := (hg₀ _ (hz n).2).trans hn
        rw [eq_of_proj_eq_same e (by rw [hg₀ _ (hz n).2]; exact hoff _ (hz n).2)]
    -- the image of a closed saturated set is closed
    set q := fun y : (Σ k, (G.piece k).punctured) => G.proj y.1 y.2
    have hsat : q ⁻¹' (q '' A) = A := by
      refine Subset.antisymm ?_ (subset_preimage_image q A)
      rintro y ⟨_, ⟨n, rfl⟩, hy⟩
      exact ⟨n, G.eq_of_proj_eq (x := ⟨k, g₀ (z n)⟩) hy
        (show G.proj k (g₀ (z n)) ∈ G.offCut by rw [hg₀ _ (hz n).2]; exact hoff _ (hz n).2)⟩
    have hqc : IsClosed (q '' A) := G.isQuotientMap.isClosed_preimage.1 (hsat.symm ▸ hAc)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hqc.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      show f (z n) ∈ q '' A from ⟨_, mem_range_self n, hg₀ _ (hz n).2⟩)
    exact (hz n).1 (hPW hn)
  have hlimit : ∀ x ∈ K, ∃ y, Tendsto g₀ (𝓝[O] x) (𝓝 y) := by
    intro x hx
    have : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
    set P := G.proj k ⁻¹' {f x}
    obtain ⟨U, hU, hdis⟩ := (G.finite_fibre k (f x)).t2_separation
    have hall := hnear x hx (⋃ p ∈ P, U p) (isOpen_biUnion fun p _ => (hU p).2)
      fun p hp => mem_biUnion hp (hU p).1
    obtain ⟨O', hO', hsub⟩ := Filter.eventually_inf_principal.1 hall |>.exists_mem
    obtain ⟨V, hV, hVO', hpc⟩ := hloc x hx O' hO'
    have hVO : V ∩ O ∈ 𝓝[O] x := inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
    obtain ⟨v, hv⟩ := Filter.nonempty_of_mem hVO
    obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.1 (hsub v (hVO' hv.1) hv.2)
    have himg : g₀ '' (V ∩ O) ⊆ U p := by
      refine (hpc.image g₀ (hg₀c.mono inter_subset_right)).subset_left_of_subset_union (hU p).2
        (v := ⋃ p' ∈ P \ {p}, U p') (isOpen_biUnion fun p' _ => (hU p').2)
        (disjoint_iUnion₂_right.2 fun p' hp' => hdis hp hp'.1 (Ne.symm hp'.2)) ?_
        ⟨g₀ v, mem_image_of_mem _ hv, hvp⟩
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨p', hp', hup⟩ := mem_iUnion₂.1 (hsub u (hVO' hu.1) hu.2)
      by_cases h : p' = p
      · exact Or.inl (h ▸ hup)
      · exact Or.inr (mem_biUnion ⟨hp', h⟩ hup)
    refine ⟨p, tendsto_nhds.2 fun W hW hpW => ?_⟩
    filter_upwards [hnear x hx (W ∪ ⋃ p' ∈ P \ {p}, U p')
      (hW.union (isOpen_biUnion fun p' _ => (hU p').2)) (fun p' hp' => by
        by_cases h : p' = p
        · exact Or.inl (h ▸ hpW)
        · exact Or.inr (mem_biUnion ⟨hp', h⟩ (hU p').1)), hVO] with z hz hzV
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨p', hp', hzp⟩ := mem_iUnion₂.1 hz
      exact absurd hzp (disjoint_left.1 (hdis hp hp'.1 (Ne.symm hp'.2))
        (himg (mem_image_of_mem _ hzV)))
  refine ⟨extendFrom O g₀, continuousOn_extendFrom hdense hlimit, fun x hx => ?_⟩
  have : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
  refine tendsto_nhds_unique ((((G.proj_contMDiff k).continuous.tendsto _).comp
    (tendsto_extendFrom (hlimit x hx)))) ((htend x hx).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (hg₀ z hz).symm

/-- A map of `K` that sends a dense part `O` off the cuts lifts continuously to one piece, if `O`
is connected, also locally around each point of `K`. -/
theorem exists_lift_extend {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K O : Set X} (hOK : O ⊆ K) (hdense : K ⊆ closure O) (hO : IsPreconnected O)
    (hne : O.Nonempty)
    (hloc : ∀ x ∈ K, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O))
    {f : X → S.punctured} (hf : ContinuousOn f K) (hoff : ∀ x ∈ O, f x ∈ G.offCut) :
    ∃ k, ∃ g : X → (G.piece k).punctured, ContinuousOn g K ∧
      ∀ x ∈ K, G.proj k (g x) = f x := by
  have : PreconnectedSpace O := Subtype.preconnectedSpace hO
  have : Nonempty O := hne.to_subtype
  obtain ⟨k, f', hf'c, hf'⟩ := G.exists_lift (X := O) (f := fun x => f x)
    (continuousOn_iff_continuous_domRestrict.1 (hf.mono hOK)) fun x => hoff x x.2
  have : Nonempty (G.piece k).punctured := ⟨f' hne.to_subtype.some⟩
  exact ⟨k, G.exists_extend_lift hOK hdense hloc hf hoff hf'c hf'⟩

/-- A continuous map off the cuts of a cut surface of one piece lifts continuously. -/
theorem exists_lift_of_forall_eq {X : Type*} [TopologicalSpace X] {k : Fin G.numPieces}
    (hk : ∀ j, j = k) {f : X → S.punctured} (hf : Continuous f) (hoff : ∀ x, f x ∈ G.offCut) :
    ∃ f' : X → (G.piece k).punctured, Continuous f' ∧ ∀ x, G.proj k (f' x) = f x := by
  obtain ⟨σ, hσ, hproj⟩ := G.exists_section
  have hmem : ∀ x, ∃ y, σ ⟨f x, hoff x⟩ = ⟨k, y⟩ := fun x => by
    rcases σ ⟨f x, hoff x⟩ with ⟨j, y⟩
    obtain rfl := hk j
    exact ⟨y, rfl⟩
  choose f' hf' using hmem
  refine ⟨f', ?_, fun x => ?_⟩
  · rw [(Topology.IsEmbedding.sigmaMk (σ := fun j => (G.piece j).punctured) (i := k)).continuous_iff,
      show Sigma.mk k ∘ f' = fun x => σ ⟨f x, hoff x⟩ from funext fun x => (hf' x).symm]
    exact hσ.comp (hf.subtype_mk hoff)
  · have h := hproj ⟨f x, hoff x⟩
    rw [hf' x] at h
    exact h

end SurfaceGluing

end Canon
