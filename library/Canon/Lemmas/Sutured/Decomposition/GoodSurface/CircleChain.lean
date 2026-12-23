/-
The circles of a decomposing surface in one annulus as a chain from the edge to the suture.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.HalfAnnulusPaths
import Canon.Lemmas.Topology.SeparatingChain

/-!
# Circle chains

When an annulus contains a bad curve of a decomposing surface, all of the trace there consists of
circles like the suture.  If they lie above the suture, they are ordered from the edge in `R₊`
down to the suture, and between two neighbours the positive side of the lower one is joined to
the negative side of the upper one off the surface.

## Main definitions

* `Sutured.GoodSurface.stripPoint γ i`: the closed annulus `i` by angle and height.

## Main results

* `Sutured.GoodSurface.exists_badCurve_of_mem_carrier`: all the trace consists of bad circles.
* `Sutured.GoodSurface.exists_circle_chain`: the chain.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology Filter

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] curveCharts isManifold_curveCharts boundaryCharts
  isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ) (i : Fin γ.numAnnuli)

/-- The closed annulus `i`, parametrised by angle and height. -/
def stripPoint (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (p : Circle × Icc (-1 : ℝ) 1) : M :=
  γ.collar i (p.1, (p.2 : ℝ))

theorem isEmbedding_stripPoint : IsEmbedding (stripPoint γ i) :=
  (γ.collar_isEmbedding i).comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem range_stripPoint :
    range (stripPoint γ i) = γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, (p.2 : ℝ)), p.2.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩

theorem subset_curve_of_mem {K : Set M} (hK : IsPreconnected K)
    (hsub : K ⊆ S.carrier ∩ (𝓡∂ 3).boundary M) {x : (𝓡∂ 2).boundary S.Surface} {q : M}
    (hq : q ∈ K) (hqx : q ∈ curve S x) : K ⊆ curve S x := by
  obtain ⟨y, -, rfl⟩ := id hqx
  exact curve_eq_of_mem S hqx ▸ subset_curve S hK hsub hq

/-- A boundary curve in an open annulus is a circle like the suture. -/
theorem isSutureLikeCircle_curve {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :
    IsSutureLikeCircle γ S.tube i (curve S x) := by
  set T := S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hT : curve S x ⊆ T := fun q hq => ⟨(curve_subset S x hq).1, by
    obtain ⟨p, hp, he⟩ := hx hq
    exact ⟨p, Ioo_subset_Icc_self hp, he⟩⟩
  have hK : connectedComponentIn T (curvePoint S x) = curve S x :=
    (subset_curve_of_mem S isPreconnected_connectedComponentIn (fun p hp => by
      obtain ⟨h1, p', -, rfl⟩ := connectedComponentIn_subset _ _ hp
      exact ⟨h1, γ.collar_subset i (mem_range_self p')⟩)
      (mem_connectedComponentIn (hT (mem_curve_self S x))) (mem_curve_self S x)).antisymm
      ((isPreconnected_curve S x).subset_connectedComponentIn (mem_curve_self S x) hT)
  rcases S.isDecomposingTube.2.2.2.2.2.2 i _ (hT (mem_curve_self S x)) with
    ⟨⟨h, z, z', h0, -⟩, -⟩ | hc
  · obtain ⟨p, hp, he⟩ := hx (hK.subset (h 0).2)
    rw [h0] at he
    rw [(γ.collar_isEmbedding i).injective he] at hp
    exact absurd hp.1 (lt_irrefl _)
  · exact hK ▸ hc

/-- With a bad curve in the open annulus, all of the surface in the annulus lies on such curves. -/
theorem exists_badCurve_of_mem_carrier
    (hne : ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) {q : M}
    (hq : q ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∧ q ∈ C := by
  obtain ⟨C, ⟨x, rfl, -⟩, hC⟩ := hne
  set T := S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hTb : connectedComponentIn T q ⊆ S.carrier ∩ (𝓡∂ 3).boundary M := fun p hp => by
    obtain ⟨h1, p', -, rfl⟩ := connectedComponentIn_subset _ _ hp
    exact ⟨h1, γ.collar_subset i (mem_range_self p')⟩
  rcases S.isDecomposingTube.2.2.2.2.2.2 i q hq with ⟨⟨h, z, z', h0, h1⟩, -⟩ | hc
  · -- an arc would join the edges beside the circle
    exfalso
    refine (isSutureLikeCircle_curve S i hC).2.1 z' z ?_
    rw [← h0]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (F := γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ curve S x)
      (show γ.collar i (z', 1) ∈ connectedComponentIn T q from h1 ▸ (h 1).2)
      (fun p hp => ⟨(connectedComponentIn_subset _ _ hp).2, fun hpC => ?_⟩) (h 0).2
    obtain ⟨p', hp', he⟩ := hC (subset_curve_of_mem S isPreconnected_connectedComponentIn hTb
      hp hpC (h 0).2)
    rw [h0] at he
    rw [(γ.collar_isEmbedding i).injective he] at hp'
    exact absurd hp'.1 (lt_irrefl _)
  · obtain ⟨⟨e⟩, -, -⟩ := hc
    obtain ⟨hbad, hsub⟩ :=
      mem_badCurves_of_circle (S := S) (i := i) e (connectedComponentIn_subset _ _)
    exact ⟨_, hbad, hsub, mem_connectedComponentIn hq⟩

/-- **The circle chain:** if the annulus `i` contains bad curves and they lie above the suture,
then, listed as the curves through `x 0, …, x n`, the edge point `(1, 1)` is joined to the positive
side of the first, the negative side of each to the positive side of the next and that of the last
to the suture point `(1, 0)`, off the surface through the open upper half. -/
theorem exists_circle_chain
    (hne : ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})
    (hpos : ∀ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} →
      C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1}) :
    ∃ (n : ℕ) (x : Fin (n + 1) → (𝓡∂ 2).boundary S.Surface),
      Injective (fun j => curve S (x j)) ∧
      (range fun j => curve S (x j)) =
        {C ∈ badCurves S | C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} ∧
      γ.collar i (1, (1 : ℝ)) ∉ S.carrier ∧ γ.collar i (1, (0 : ℝ)) ∉ S.carrier ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        JoinedIn ((γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1} \ S.carrier) ∪
            {γ.collar i (1, (1 : ℝ))})
          (γ.collar i (1, (1 : ℝ))) (S.tube ((x 0).1, t)) ∧
        (∀ j : Fin n, JoinedIn (γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1} \ S.carrier)
          (S.tube ((x j.castSucc).1, -t)) (S.tube ((x j.succ).1, t))) ∧
        JoinedIn ((γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1} \ S.carrier) ∪
            {γ.collar i (1, (0 : ℝ))})
          (S.tube ((x (Fin.last n)).1, -t)) (γ.collar i (1, (0 : ℝ))) := by
  have := (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have := compactSpace_boundary S
  set O := γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1}
  set s := stripPoint γ i
  have hs : IsEmbedding s := isEmbedding_stripPoint i
  have hOs : O ⊆ range s := by
    rw [range_stripPoint]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨by linarith [hp.1], hp.2.le⟩, rfl⟩
  have hOmem : ∀ {p : Circle × Icc (-1 : ℝ) 1}, s p ∈ O ↔ (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun {p} =>
    (γ.collar_isEmbedding i).injective.mem_set_image
  -- the circles
  set 𝒞 := {C ∈ badCurves S | C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}
  have : Finite 𝒞 := ((finite_badCurves S).subset fun C hC => hC.1).to_subtype
  have : Nonempty 𝒞 := by
    obtain ⟨C, hC, hC'⟩ := hne
    exact ⟨⟨C, hC, hC'⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := 𝒞)).ne'
  choose x hx using fun C : 𝒞 => (show ∃ x, curve S x = C.1 from C.2.1.imp fun _ h => h.1)
  have hup : ∀ C : 𝒞, C.1 ⊆ O := fun C => hpos _ C.2.1 C.2.2
  have hCs : ∀ C : 𝒞, C.1 ⊆ range s := fun C => (hup C).trans hOs
  have hCS : ∀ C : 𝒞, C.1 ⊆ S.carrier := fun C q hq =>
    (curve_subset S (x C) (by rwa [hx C])).1
  -- their bands in the open upper half
  have hband : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ C : 𝒞, ∀ y ∈ connectedComponent (x C),
      S.tube (y.1, t) ∈ O := by
    rw [eventually_all]
    intro C
    refine isClosed_connectedComponent.isCompact.eventually_forall_of_forall_eventually
      fun y hy => ?_
    let F : ℝ × (𝓡∂ 2).boundary S.Surface → (𝓡∂ 3).boundary M :=
      fun w => ⟨S.tube (w.2.1, w.1), tube_mem_boundary S w.2 w.1⟩
    have hF : Continuous F :=
      (S.isDecomposingTube.1.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
    have hOo := (γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap _
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_snd (X := Circle)))
    have hy0 : F (0, y) ∈ γ.collarToBoundary i '' (Prod.snd ⁻¹' Ioo (0 : ℝ) 1) := by
      obtain ⟨p, hp, he⟩ := hup C ((hx C).subset (mem_image_of_mem (curvePoint S) hy))
      exact ⟨p, hp, Subtype.ext he⟩
    filter_upwards [hF.continuousAt.eventually (hOo.mem_nhds hy0)] with w hw
    obtain ⟨p, hp, he⟩ := hw
    exact ⟨p, hp, congrArg Subtype.val he⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hband
  let band : (𝓡∂ 2).boundary S.Surface → Set ℝ → Set M := fun y I =>
    (fun w : (𝓡∂ 2).boundary S.Surface × ℝ => S.tube (w.1.1, w.2)) '' (connectedComponent y ×ˢ I)
  have hbandc : ∀ y I, IsPreconnected I → IsPreconnected (band y I) := fun y I hI =>
    (isPreconnected_connectedComponent.prod hI).image _
      (S.isDecomposingTube.1.continuous.comp
        (continuous_subtype_val.prodMap continuous_id)).continuousOn
  have hbandO : ∀ (C : 𝒞) I, I ⊆ Ioo (-ε) ε → band (x C) I ⊆ O := by
    rintro C I hI _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hI ht) C y hy
  have hPI : Ioo 0 ε ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_left (by linarith)
  have hNI : Ioo (-ε) 0 ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_right hε.le
  have hpre : ∀ {Z : Set M}, IsPreconnected Z → Z ⊆ range s → IsPreconnected (s ⁻¹' Z) :=
    fun hZ hsub => hs.isInducing.isPreconnected_image.1 (by
      rwa [image_preimage_eq_of_subset hsub])
  set K : 𝒞 → Set (Circle × Icc (-1 : ℝ) 1) := fun C => s ⁻¹' C.1
  set P : 𝒞 → Set (Circle × Icc (-1 : ℝ) 1) := fun C => s ⁻¹' band (x C) (Ioo 0 ε)
  set N : 𝒞 → Set (Circle × Icc (-1 : ℝ) 1) := fun C => s ⁻¹' band (x C) (Ioo (-ε) 0)
  have hU : (⋃ C, K C) = s ⁻¹' S.carrier := by
    ext p
    constructor
    · intro hp
      obtain ⟨C, hC⟩ := mem_iUnion.1 hp
      exact hCS C hC
    · intro hp
      obtain ⟨C, hC, hsub, hpC⟩ := exists_badCurve_of_mem_carrier S i hne
        ⟨hp, (range_stripPoint i).subset (mem_range_self p)⟩
      exact mem_iUnion.2 ⟨⟨C, hC, hsub⟩, hpC⟩
  have hTheight : ∀ p, s p ∈ S.carrier → (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 (hU.symm.subset hp)
    exact hOmem.1 (hup C hC)
  have hoff : ∀ y I, (0 : ℝ) ∉ I → s ⁻¹' band y I ⊆ (⋃ C, K C)ᶜ := by
    intro y I hI p hp
    obtain ⟨⟨w, t⟩, ⟨-, ht⟩, he⟩ := hp
    rw [hU]
    rintro ⟨q, (hq : q.2 = 0), hqe⟩
    have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective (hqe.trans he.symm))
    exact hI (hq ▸ this.symm ▸ ht :)
  have hlim : ∀ (C : 𝒞) (f : ℝ → ℝ) (I : Set ℝ), I ⊆ Ioo (-ε) ε → Continuous f → f 0 = 0 →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ I) → (K C ∩ closure (s ⁻¹' band (x C) I)).Nonempty := by
    intro C f I hI hf hf0 hev
    have hmem : curvePoint S (x C) ∈ C.1 := (hx C).subset (mem_curve_self S _)
    obtain ⟨p, hp⟩ := hCs C hmem
    refine ⟨p, by rwa [mem_preimage, hp], ?_⟩
    rw [hs.isInducing.closure_eq_preimage_closure_image, mem_preimage, hp,
      image_preimage_eq_of_subset ((hbandO C I hI).trans hOs)]
    refine mem_closure_of_tendsto (f := fun t => S.tube ((x C).1, f t)) ?_
      (hev.mono fun t ht => ⟨((x C), f t), ⟨mem_connectedComponent, ht⟩, rfl⟩)
    have := (S.isDecomposingTube.1.continuous.comp
      ((continuous_const (y := (x C).1)).prodMk hf)).tendsto' 0
      (curvePoint S (x C)) (by simp [curvePoint, hf0])
    exact this.mono_left nhdsWithin_le_nhds
  have hnhds : ∀ C : 𝒞, ∀ q ∈ K C, K C ∪ P C ∪ N C ∈ 𝓝 q := by
    intro C q hq
    obtain ⟨U, hUo, hUc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent_boundary S (x C))
    obtain ⟨y, hy, hye⟩ := (hx C).symm.subset hq
    have hyU : y ∈ (Subtype.val ⁻¹' U : Set ((𝓡∂ 2).boundary S.Surface)) := hUc.symm ▸ hy
    refine mem_of_superset (((S.isDecomposingTube.2.1.isOpenMap _
      (hUo.prod isOpen_Ioo)).preimage hs.continuous).mem_nhds
        ⟨(y.1, 0), ⟨hyU, neg_lt_zero.2 hε, hε⟩, hye⟩) ?_
    rintro p ⟨⟨w, t⟩, ⟨hw, ht⟩, he⟩
    have hwb : w ∈ (𝓡∂ 2).boundary S.Surface := (S.isDecomposingTube.2.2.2.1 (w, t)).1
      (he ▸ γ.collar_subset i (mem_range_self _))
    have hwc : (⟨w, hwb⟩ : (𝓡∂ 2).boundary S.Surface) ∈ connectedComponent (x C) :=
      hUc ▸ (show (⟨w, hwb⟩ : (𝓡∂ 2).boundary S.Surface) ∈ Subtype.val ⁻¹' U from hw)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inr ⟨(⟨w, hwb⟩, t), ⟨hwc, ht.1, h⟩, he⟩
    · exact Or.inl (Or.inl ((hx C).subset ⟨_, hwc, he⟩))
    · exact Or.inl (Or.inr ⟨(⟨w, hwb⟩, t), ⟨hwc, h, ht.2⟩, he⟩)
  have hcirc : ∀ C : 𝒞, IsSutureLikeCircle γ S.tube i C.1 := fun C =>
    hx C ▸ isSutureLikeCircle_curve S i ((hx C).symm ▸ C.2.2)
  let top : Circle × Icc (-1 : ℝ) 1 := (1, ⟨1, by norm_num⟩)
  let bot : Circle × Icc (-1 : ℝ) 1 := (1, ⟨-1, by norm_num⟩)
  have htop : top ∉ ⋃ C, K C := fun h => absurd (hTheight top (hU.subset h)).2 (lt_irrefl _)
  have hbot : bot ∉ ⋃ C, K C := fun h => by linarith [(hTheight bot (hU.subset h)).1,
    show ((bot.2 : Icc (-1 : ℝ) 1) : ℝ) = -1 from rfl]
  have hsA : ∀ p, s p ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun p =>
    (range_stripPoint i).subset (mem_range_self p)
  have hPu : ∀ C, P C ⊆ connectedComponentIn (K C)ᶜ top := by
    intro C
    obtain ⟨δ, hδ, hδC⟩ := (hcirc C).2.2 (x C).1 1
      ((hx C).subset (mem_curve_self S _))
    have hd : 0 < min δ ε / 2 := by linarith [lt_min hδ hε]
    have hd1 : min δ ε / 2 < δ := by linarith [min_le_left δ ε]
    have hd2 : min δ ε / 2 < ε := by linarith [min_le_right δ ε]
    obtain ⟨p, hp⟩ := hOs (hball (y := min δ ε / 2)
      (by rwa [Real.dist_eq, sub_zero, abs_of_pos hd]) C (x C) mem_connectedComponent)
    have hpP : p ∈ P C := ⟨((x C), min δ ε / 2), ⟨mem_connectedComponent, hd, hd2⟩, hp.symm⟩
    set A' := γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C.1
    have htA : s top ∈ A' := ⟨hsA top, fun h => htop (mem_iUnion.2 ⟨C, h⟩)⟩
    have hsub := (hpre (isPreconnected_connectedComponentIn (F := A') (x := s top))
      ((connectedComponentIn_subset _ _).trans
        (sdiff_subset.trans (range_stripPoint i).symm.subset))).subset_connectedComponentIn
      (F := (K C)ᶜ) (mem_connectedComponentIn htA)
      (fun w hw => (connectedComponentIn_subset _ _ hw).2)
    rw [connectedComponentIn_eq (hsub (show p ∈ s ⁻¹' _ by
      rw [mem_preimage, hp]; exact hδC _ ⟨hd, hd1⟩))]
    exact (hpre (hbandc _ _ isPreconnected_Ioo) ((hbandO C _ hPI).trans hOs)
      ).subset_connectedComponentIn hpP ((hoff _ _ (fun h => lt_irrefl _ h.1)).trans
        (compl_subset_compl.2 (subset_iUnion K C)))
  have hsep : ∀ C, bot ∉ connectedComponentIn (K C)ᶜ top := by
    intro C h
    refine (hcirc C).2.1 1 1 ((isPreconnected_connectedComponentIn.image s
      hs.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem s (mem_connectedComponentIn (F := (K C)ᶜ)
          (show top ∈ (K C)ᶜ from fun h' => htop (mem_iUnion.2 ⟨C, h'⟩))))
        ?_ (mem_image_of_mem s h))
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hsA p, connectedComponentIn_subset _ _ hp⟩
  obtain ⟨e, he, h0, hj, hlast⟩ := exists_separating_chain (hn) (K := K) (P := P) (N := N)
    (fun C => by
      refine IsClosed.preimage hs.continuous ?_
      rw [← hx C]
      exact (isCompact_curve S _).isClosed)
    (fun C => hpre (hx C ▸ isPreconnected_curve S _) (hCs C))
    (fun C C' hne' => disjoint_left.2 fun p hp hp' => hne' (Subtype.ext (by
      have h1 := (hx C).symm.subset hp
      have h2 := (hx C').symm.subset hp'
      obtain ⟨y, -, hy⟩ := id h1
      rw [← hy] at h1 h2
      rw [← hx C, ← hx C', ← curve_eq_of_mem S h1, ← curve_eq_of_mem S h2])))
    (fun C => hpre (hbandc _ _ isPreconnected_Ioo) ((hbandO C _ hPI).trans hOs))
    (fun C => hoff _ _ fun h => lt_irrefl _ h.1)
    (fun C => hpre (hbandc _ _ isPreconnected_Ioo) ((hbandO C _ hNI).trans hOs))
    (fun C => hoff _ _ fun h => lt_irrefl _ h.2) hnhds
    (fun C => hlim C id _ hPI continuous_id rfl (Ioo_mem_nhdsGT hε))
    (fun C => hlim C (fun t => -t) _ hNI continuous_neg neg_zero
      (mem_of_superset (Ioo_mem_nhdsGT hε) fun t ht =>
        show -t ∈ Ioo (-ε) 0 from ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    htop hbot hPu hsep
  -- paths off the surface, moved into the open upper half
  have hTcpt : IsCompact (s ⁻¹' S.carrier) :=
    (S.isClosed_carrier.preimage hs.continuous).isCompact
  obtain ⟨a, ha, hle⟩ := hTcpt.exists_forall_le'
    (f := fun p : Circle × Icc (-1 : ℝ) 1 => min (p.2 : ℝ) (1 - p.2))
    (a := (0 : ℝ)) (by fun_prop) fun p hp =>
      lt_min (hTheight p hp).1 (by linarith [(hTheight p hp).2])
  have hmid : ∀ p q, s p ∉ S.carrier → q ∈ connectedComponentIn (⋃ C, K C)ᶜ p →
      ∀ d, 0 < d → d < a → d ≤ 1 / 2 → JoinedIn (O \ S.carrier)
        (γ.collar i (p.1, max d (min (p.2 : ℝ) (1 - d))))
        (γ.collar i (q.1, max d (min (q.2 : ℝ) (1 - d)))) := by
    intro p q hp hq d hd hda hd2
    rw [hU] at hq
    have hopen : IsOpen (s ⁻¹' S.carrier)ᶜ :=
      (S.isClosed_carrier.preimage hs.continuous).isOpen_compl
    obtain ⟨γ', hγ'⟩ := ((hopen.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hp)).joinedIn p (mem_connectedComponentIn hp) q hq
    let f : Circle × Icc (-1 : ℝ) 1 → M := fun w =>
      γ.collar i (w.1, max d (min (w.2 : ℝ) (1 - d)))
    have hfc : Continuous f :=
      (γ.collar i).contMDiff.continuous.comp (continuous_fst.prodMk (by fun_prop))
    refine ⟨γ'.map hfc, fun r => ?_⟩
    have hlo : d ≤ max d (min ((γ' r).2 : ℝ) (1 - d)) := le_max_left _ _
    have hhi : max d (min ((γ' r).2 : ℝ) (1 - d)) ≤ 1 - d :=
      max_le (by linarith) (min_le_right _ _)
    refine ⟨⟨_, ⟨hd.trans_le hlo, by show _ < (1 : ℝ); linarith⟩, rfl⟩, fun hS => ?_⟩
    set w : Circle × Icc (-1 : ℝ) 1 :=
      ((γ' r).1, ⟨max d (min ((γ' r).2 : ℝ) (1 - d)), by linarith, by linarith⟩)
    have hw := hle w hS
    have hwne : w ≠ γ' r := fun h => connectedComponentIn_subset _ _ (hγ' r)
      (h ▸ (show s w ∈ S.carrier from hS))
    rcases le_or_gt ((γ' r).2 : ℝ) d with h | h
    · have : (w.2 : ℝ) = d := max_eq_left ((min_le_left _ _).trans h)
      linarith [min_le_left (w.2 : ℝ) (1 - w.2)]
    rcases le_or_gt (1 - d) ((γ' r).2 : ℝ) with h' | h'
    · have : (w.2 : ℝ) = 1 - d := by
        show max d (min ((γ' r).2 : ℝ) (1 - d)) = 1 - d
        rw [min_eq_right h', max_eq_right (by linarith)]
      linarith [min_le_right (w.2 : ℝ) (1 - w.2)]
    · refine hwne (Prod.ext rfl (Subtype.ext ?_))
      show max d (min ((γ' r).2 : ℝ) (1 - d)) = _
      rw [min_eq_left h'.le, max_eq_right h.le]
  -- verticals at the two ends
  have hend : ∀ b c d : ℝ, 0 < d → d < a → d ≤ 1 / 2 → (b = 1 ∧ c = 1 - d ∨ b = 0 ∧ c = d) →
      JoinedIn ((O \ S.carrier) ∪ {γ.collar i (1, b)}) (γ.collar i (1, b)) (γ.collar i (1, c)) := by
    intro b c d hd hda hd2 hbc
    refine JoinedIn.ofLine (f := fun r : ℝ => γ.collar i (1, b + r * (c - b)))
      ((γ.collar i).contMDiff.continuous.comp (by fun_prop)).continuousOn
      (by simp) (by simp) ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact Or.inr (by simp)
    have hmem : b + r * (c - b) ∈ Ioo (0 : ℝ) 1 ∧
        min (b + r * (c - b)) (1 - (b + r * (c - b))) ≤ d := by
      have := mul_le_of_le_one_left hd.le hr.2
      have := mul_pos hr0 hd
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨by linarith, by linarith⟩, (min_le_right _ _).trans (by linarith)⟩
      · exact ⟨⟨by linarith, by linarith⟩, (min_le_left _ _).trans (by linarith)⟩
    refine Or.inl ⟨⟨_, hmem.1, rfl⟩, fun hS => ?_⟩
    have := hle ((1 : Circle), ⟨b + r * (c - b), by linarith [hmem.1.1], hmem.1.2.le⟩) hS
    linarith [hmem.2, this]
  have hpt : ∀ (C : 𝒞) t, |t| < ε → ∃ p, s p = S.tube ((x C).1, t) ∧
      (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun C t ht => by
    have hm := hball (y := t) (by rwa [Real.dist_eq, sub_zero]) C (x C) mem_connectedComponent
    obtain ⟨p, hp⟩ := hOs hm
    exact ⟨p, hp, hOmem.1 (hp ▸ hm)⟩
  have hfix : ∀ (p : Circle × Icc (-1 : ℝ) 1) d, d ≤ (p.2 : ℝ) → d ≤ 1 - (p.2 : ℝ) →
      γ.collar i (p.1, max d (min (p.2 : ℝ) (1 - d))) = s p := fun p d h1 h2 => by
    rw [min_eq_left (by linarith), max_eq_right h1]
    rfl
  refine ⟨n, fun j => x (e j), fun j k h => he.1 (Subtype.ext ?_), ?_, ?_, ?_, ?_⟩
  · rw [← hx (e j), ← hx (e k)]; exact h
  · ext C
    constructor
    · rintro ⟨j, rfl⟩
      show curve S (x (e j)) ∈ 𝒞
      rw [hx]; exact (e j).2
    · intro hC
      obtain ⟨j, hj'⟩ := he.2 ⟨C, hC⟩
      exact ⟨j, by show curve S (x (e j)) = C; rw [hx, hj']⟩
  · exact fun h => htop (hU.symm.subset (show s top ∈ S.carrier from h))
  · exact fun h => absurd (hTheight (1, ⟨0, by norm_num⟩) h).1 (lt_irrefl _)
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have htp : |t| < ε := by rw [abs_of_pos ht.1]; exact ht.2
  have htm : |-t| < ε := by rwa [abs_neg]
  have hPmem : ∀ C p, s p = S.tube ((x C).1, t) → p ∈ P C := fun C p hp =>
    ⟨((x C), t), ⟨mem_connectedComponent, ht⟩, hp.symm⟩
  have hNmem : ∀ C p, s p = S.tube ((x C).1, -t) → p ∈ N C := fun C p hp =>
    ⟨((x C), -t), ⟨mem_connectedComponent, by linarith [ht.2], by linarith [ht.1]⟩, hp.symm⟩
  have hnS : ∀ C p r, r ≠ 0 → s p = S.tube ((x C).1, r) → s p ∉ S.carrier := by
    rintro C p r hr hp ⟨q, (hq : q.2 = 0), hqe⟩
    exact hr ((congrArg Prod.snd (S.isDecomposingTube.2.1.injective
      (hqe.trans hp))).symm.trans hq)
  -- a depth below all the points in question
  have hdepth : ∀ p q : Circle × Icc (-1 : ℝ) 1, (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 → ∃ d, 0 < d ∧ d < a ∧ d ≤ 1 / 2 ∧ d ≤ (p.2 : ℝ) ∧
        d ≤ 1 - (p.2 : ℝ) ∧ d ≤ (q.2 : ℝ) ∧ d ≤ 1 - (q.2 : ℝ) := by
    intro p q hp hq
    have h : 0 < min (min a 1) (min (min (p.2 : ℝ) (1 - p.2)) (min (q.2 : ℝ) (1 - q.2))) :=
      lt_min (lt_min ha one_pos) (lt_min (lt_min hp.1 (by linarith [hp.2]))
        (lt_min hq.1 (by linarith [hq.2])))
    refine ⟨_, half_pos h, ?_⟩
    set d := min (min a 1) (min (min (p.2 : ℝ) (1 - p.2)) (min (q.2 : ℝ) (1 - q.2))) with hd
    have h1 : d ≤ min a 1 := min_le_left _ _
    have h2 : d ≤ min (p.2 : ℝ) (1 - p.2) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : d ≤ min (q.2 : ℝ) (1 - q.2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_min_iff] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨?_, fun j => ?_, ?_⟩
  · obtain ⟨p, hp, hp01⟩ := hpt (e 0) t htp
    obtain ⟨d, hd, hda, hd2, hd1, hd1', -, -⟩ := hdepth p p hp01 hp01
    have key := hmid top p (fun h => htop (hU.symm.subset h)) (h0 (hPmem _ p hp)) d hd hda hd2
    rw [hfix p d hd1 hd1', hp, show max d (min ((top.2 : Icc (-1 : ℝ) 1) : ℝ) (1 - d)) = 1 - d by
      show max d (min (1 : ℝ) (1 - d)) = 1 - d
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]] at key
    exact (hend 1 (1 - d) d hd hda hd2 (Or.inl ⟨rfl, rfl⟩)).trans (key.mono subset_union_left)
  · obtain ⟨p, hp, hp01⟩ := hpt (e j.castSucc) (-t) htm
    obtain ⟨q, hq, hq01⟩ := hpt (e j.succ) t htp
    obtain ⟨d, hd, hda, hd2, hd1, hd1', hd3, hd3'⟩ := hdepth p q hp01 hq01
    have key := hmid p q (hnS _ p _ (by linarith [ht.1]) hp)
      (hj j p (hNmem _ p hp) (hPmem _ q hq)) d hd hda hd2
    rwa [hfix p d hd1 hd1', hp, hfix q d hd3 hd3', hq] at key
  · obtain ⟨p, hp, hp01⟩ := hpt (e (Fin.last n)) (-t) htm
    obtain ⟨d, hd, hda, hd2, hd1, hd1', -, -⟩ := hdepth p p hp01 hp01
    have key := hmid bot p (fun h => hbot (hU.symm.subset h)) (hlast (hNmem _ p hp)) d hd hda hd2
    rw [hfix p d hd1 hd1', hp, show max d (min ((bot.2 : Icc (-1 : ℝ) 1) : ℝ) (1 - d)) = d by
      show max d (min (-1 : ℝ) (1 - d)) = d
      rw [max_eq_left]; exact (min_le_left _ _).trans (by linarith)] at key
    exact ((hend 0 d d hd hda hd2 (Or.inr ⟨rfl, rfl⟩)).trans (key.mono subset_union_left)).symm

end Sutured.GoodSurface
