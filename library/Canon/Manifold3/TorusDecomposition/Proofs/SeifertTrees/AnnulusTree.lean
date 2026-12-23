/-
The tree of the vertical annuli of a bordered Seifert piece.
-/
import Canon.Lemmas.NormalSurfaces.SeifertBase.BaseCurves
import Canon.Lemmas.NormalSurfaces.SeifertBase.PointMoves
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The tree of vertical annuli

In the space of fibres of a piece arcs from the boundary to itself cut off one half disc round
each exceptional point.  Over the arcs stand annuli with product bands, whose tree has an action
of the group of the piece.  An element that fixes an edge has a power in the class of the fibre,
and so has one that fixes a vertex and dies in the space of fibres.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_annulusTree`: the tree.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.SeifertBase

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X}

/-- A class of the group of a subset is represented by a closed curve in it. -/
theorem exists_representsLoop_of_mem_pi1Image {W : Set X} {x : X} {w : W} {γ : Path x (w : X)}
    {g : FundamentalGroup X x} (hg : g ∈ CharacterVariety.pi1Image W w γ) :
    ∃ c : C(Circle, W),
      RepresentsLoop g ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp c) := by
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨c, hc⟩ := exists_representsLoop_self a
  refine ⟨c, (representsLoop_mulEquivOfPath_iff γ).1 ?_⟩
  show RepresentsLoop (fundamentalGroupMulEquivOfPath γ ((fundamentalGroupMulEquivOfPath γ).symm
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ w a))) _
  rw [MulEquiv.apply_symm_apply]
  exact hc.map _

/-- An orbit class lies in the group of a union of fibres. -/
theorem mem_pi1Image_of_isOrbitClass {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) {W : Set X} (hx : x ∈ W)
    (hW : ∀ y, S.fibres.r x y → y ∈ W) :
    h ∈ CharacterVariety.pi1Image W ⟨x, hx⟩ (Path.refl x) := by
  obtain ⟨K, hK, e⟩ := hh
  set y : K.carrier := ⟨x, interior_subset hK⟩
  let o : C(Circle, W) := ⟨fun θ => ⟨K.loop y θ, hW _ ((K.range_loop y).subset ⟨θ, rfl⟩)⟩,
    (K.loop y).continuous.subtype_mk _⟩
  have ho : o 1 = ⟨x, hx⟩ := Subtype.ext (K.loop_one y)
  let ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmem : K.loopClass y rfl ∈ CharacterVariety.pi1Image W ⟨x, hx⟩ (Path.refl x) := by
    refine ⟨FundamentalGroup.mapOfEq o ho (Circle.positiveGenerator 1), ?_⟩
    show (fundamentalGroupMulEquivOfPath (Path.refl x)).symm
      (FundamentalGroup.map ι ⟨x, hx⟩ (FundamentalGroup.mapOfEq o ho
        (Circle.positiveGenerator 1))) = _
    rw [MulEquiv.symm_apply_eq, fundamentalGroupMulEquivOfPath_refl,
      ← SeifertClass.mapOfEq_rfl ι]
    exact (SeifertClass.mapOfEq_mapOfEq ι o ho rfl _).trans (SeifertClass.mapOfEq_congr rfl _ _ _)
  rcases e with e | e <;> rw [e]
  exacts [hmem, inv_mem hmem]

variable (hX : IsToralPiece X)
include hX

/-- The points under interior points of a piece form a connected set. -/
theorem isPreconnected_baseInterior (S : Manifold3.SeifertFibration X) :
    IsPreconnected (baseInterior S) := by
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have := hX.connectedSpace
  have heq : baseInterior S = S.fibreMk '' Canon.manifoldInterior 3 X := by
    ext b
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    refine ⟨fun h => ⟨y, by_contra fun hy => h ⟨y, hbe ▸ hy, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩ ⟨w, hw, hwy⟩
    exact (hbe ▸ S.mem_boundary_of_rel hw (S.fibreMk_eq_iff.1 (hzy.trans hwy.symm)) :
      z ∈ Canon.manifoldBoundary 3 X) hz
  rw [heq]
  exact (hX.isOrientableManifold.1.isPreconnected_manifoldInterior).image _
    S.continuous_fibreMk.continuousOn

/-- An open half plane in the space of fibres holds the exceptional points over the centres. -/
theorem exists_halfPlane_exceptional (S : Manifold3.SeifertFibration X) :
    ∃ (r : ℕ) (j : HalfPlane → Quotient S.fibres), IsOpenEmbedding j ∧
      exceptional S = range (j ∘ cone (r := r)) ∧
      ∀ z, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im := by
  have := hX.compactSpace
  have := S.t2Space_fibreSpace
  obtain ⟨b, hb⟩ := hX.boundary_nonempty
  obtain ⟨j, hj, -, -, him⟩ := exists_halfPlane_chart (S := S)
    (x := b) (by rwa [TopManifold.boundary_eq_other_of_other hX.isIrreducible.1])
  have : Finite (exceptional S) := (finite_exceptional S).to_subtype
  choose c hc using exists_plane_chart S
  let : ChartedSpace ℂ (baseInterior S) := ⟨range c, c, hc, fun b => mem_range_self b⟩
  let e := Finite.equivFin (exceptional S)
  obtain ⟨φ, hfix, hφ⟩ := exists_homeomorph_comp_eq (O := baseInterior S)
    (a := fun k => j (cone k)) (b := fun k => (e.symm k : Quotient S.fibres))
    (isOpen_baseInterior S) (isPreconnected_baseInterior hX S)
    (hj.injective.comp injective_cone) (Subtype.val_injective.comp e.symm.injective)
    (fun k => (him _).2 (im_cone_pos k))
    (fun k => exceptional_subset_baseInterior S (e.symm k).2)
  refine ⟨Nat.card (exceptional S), φ ∘ j, φ.isOpenEmbedding.comp hj, ?_, fun z => ?_⟩
  · rw [show (φ ∘ j) ∘ cone = fun k => (e.symm k : Quotient S.fibres) from funext hφ,
      range_comp', e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (him z) <;> by_contra hc
    · exact hc (by rwa [comp_apply, hfix hc] at h)
    · exact hc (by
        rwa [comp_apply, φ.injective (show φ (φ (j z)) = φ (j z) from hfix hc)])

omit hX in
/-- The annuli over the half circles have product bands, over the bands of the half circles. -/
theorem exists_twoSidedCut {r : ℕ} {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (hE : exceptional S = range (j ∘ cone (r := r))) :
    ∃ C : Canon.TwoSidedCut X,
      C.surface = S.fibreMk ⁻¹' range (fun a => j (bands r (a, 0))) ∧
      (∀ (s : C.surface) (t : ℝ), ∃ a, S.fibreMk (s : X) = j (bands r (a, 0)) ∧
        S.fibreMk (C.collar (s, t)) = j (bands r (a, t))) ∧
      range C.collar = S.fibreMk ⁻¹' range (j ∘ bands r) := by
  obtain ⟨e, he, hr, hp⟩ := exists_bandEmbedding hj hE
  let mid : (Fin r × Icc (-1 : ℝ) 1) × Circle → X := fun a => e ((a.1, 0), a.2)
  have hm : IsEmbedding mid :=
    he.isEmbedding.comp ((isEmbedding_prodMkLeft (0 : ℝ)).prodMap IsEmbedding.id)
  let re : ((Fin r × Icc (-1 : ℝ) 1) × Circle) × ℝ ≃ₜ ((Fin r × Icc (-1 : ℝ) 1) × ℝ) × Circle :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨range mid, fun q => e (re (hm.toHomeomorph.symm q.1, q.2)),
    isCompact_range hm.continuous, (he.comp re.isOpenEmbedding).comp
      (hm.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun s => congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply s)⟩, ?_,
    fun s t => ⟨(hm.toHomeomorph.symm s).1, ?_, hp _⟩, ?_⟩
  rotate_left
  · exact (congrArg (fun y : X => S.fibreMk y)
      (congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply s)).symm).trans (hp _)
  · exact (Surjective.range_comp (fun q => ⟨(hm.toHomeomorph ((re.symm q).1), (re.symm q).2),
      by simp⟩) e).trans hr
  refine Subset.antisymm (range_subset_iff.2 fun a => ⟨a.1, (hp ((a.1, 0), a.2)).symm⟩) ?_
  rintro y ⟨a, ha⟩
  obtain ⟨q, rfl⟩ : y ∈ range e := hr.superset ⟨(a, 0), ha⟩
  exact ⟨(a, q.2), congrArg e (Prod.ext
    ((hj.comp isOpenEmbedding_bands.1).injective (ha.trans (hp q))) rfl)⟩

/-- **The tree of the vertical annuli.** -/
theorem exists_annulusTree (S : Manifold3.SeifertFibration X) {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup X x) V) (T : SimpleGraph V),
      T.IsTree ∧ Canon.TreeSplitting.PreservesAdj (FundamentalGroup X x) T ∧
        Canon.TreeSplitting.NoInversion (FundamentalGroup X x) T ∧
        (∃ v : V, h • v = v) ∧
        (∀ (g : FundamentalGroup X x) (u v : V), T.Adj u v → g • u = u → g • v = v →
          ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h) ∧
        ∀ (g : FundamentalGroup X x) (v : V), g • v = v →
          FundamentalGroup.map (⟨S.fibreMk, S.continuous_fibreMk⟩ : C(X, Quotient S.fibres)) x g
            = 1 → ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ z : X, ∃ N ∈ 𝓝 z, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) :=
    letI := hX.isOrientableManifold.1.atlas
    fun z => Canon.exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) z
  obtain ⟨r, j, hj, hE, -⟩ := exists_halfPlane_exceptional hX S
  obtain ⟨C, hC, -⟩ := exists_twoSidedCut hj hE
  have hpow : ∀ (g : FundamentalGroup X x) (γ : C(Circle, X)), RepresentsLoop g γ →
      IsFibrePower S (circleClass γ) → ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h :=
    fun g γ hγ hp => ((isFibrePower_iff_circleClass hγ).2 hp).exists_zpow_mem hh
  refine ⟨_, inferInstance, C.graph x, C.isTree_graph hloc, C.preservesAdj, C.noInversion hloc,
    ?_, fun g u v huv hu hv => ?_, fun g v hv hg => ?_⟩
  · have hsat : ∀ y, S.fibres.r x y → (y ∈ C.surface ↔ x ∈ C.surface) := fun y hy => by
      simp only [hC, mem_preimage, S.fibreMk_eq_iff.2 hy]
    by_cases hx : x ∈ C.surface
    · refine ⟨C.minus (Piece.of hx (qmk (Path.refl x))), ?_⟩
      rw [← C.minus_smul, (Piece.smul_mk_eq_iff h hx _).2
        (mem_pi1Image_of_isOrbitClass hh hx fun y hy => (hsat y hy).2 hx)]
    · exact ⟨Piece.of (W := C.surfaceᶜ) hx (qmk (Path.refl x)), (Piece.smul_mk_eq_iff h _ _).2
        (mem_pi1Image_of_isOrbitClass hh hx fun y hy hy' => hx ((hsat y hy).1 hy'))⟩
  · obtain ⟨e, he⟩ : ∃ e, C.minus e = u ∧ C.plus e = v ∨ C.minus e = v ∧ C.plus e = u := by
      rcases (C.graph_adj_iff hloc).1 huv with ⟨e, he⟩ | ⟨e, he⟩
      exacts [⟨e, .inl he⟩, ⟨e, .inr he⟩]
    obtain ⟨y, hy, p, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have hmem : g ∈ CharacterVariety.pi1Image C.surface ⟨y, hy⟩ γ := by
      refine (C.mem_pi1Image_of_smul_ends hloc g hy γ).1 ?_
      rw [TwoSidedCut.endsLabelling_apply, Prod.smul_mk]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hu, hv]
    obtain ⟨c, hc⟩ := exists_representsLoop_of_mem_pi1Image hmem
    exact hpow g _ hc (isFibrePower_of_mem_middle hj hE _ fun s => hC.subset (c s).2)
  · obtain ⟨y, hy, p, rfl⟩ := v.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨c, hc⟩ := exists_representsLoop_of_mem_pi1Image ((Piece.smul_mk_eq_iff g hy γ).1 hv)
    refine hpow g _ hc ?_
    let q : C(X, Quotient S.fibres) := ⟨S.fibreMk, S.continuous_fibreMk⟩
    set δ := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, X)).comp c
    set O := (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ
    have hnot : ∀ s, S.fibreMk (δ s) ∈ O ∨ ∃ k : Fin r, S.fibreMk (δ s) ∈ j '' inner k := by
      intro s
      by_cases hO : S.fibreMk (δ s) ∈ O
      · exact .inl hO
      obtain ⟨z, ⟨k, hk⟩, hzs⟩ := not_not.1 hO
      rcases mem_range_middle_or (r := r) (z := z) with ⟨a, ha⟩ | ho | ⟨l, hl⟩
      · exact absurd (hC.superset ⟨a, (congrArg j ha).trans hzs⟩) (c s).2
      · exact absurd (ho k) (not_lt.2 hk)
      · exact .inr ⟨l, z, hl, hzs⟩
    have hconn : IsPreconnected (range fun s => S.fibreMk (δ s)) :=
      isPreconnected_range (S.continuous_fibreMk.comp δ.continuous)
    have hOdisj : ∀ k : Fin r, Disjoint O (j '' inner k) := fun k => disjoint_left.2
      fun _ hO ⟨z, hz, e⟩ => hO ⟨z, ⟨k, (show radius k z < 3 / 8 from hz).le⟩, e⟩
    have hIopen : ∀ k : Fin r, IsOpen (j '' inner k) := fun k => hj.isOpenMap _ (isOpen_inner k)
    rcases hnot 1 with h1 | ⟨k, h1⟩
    · refine isFibrePower_of_mem_outer hj hE δ (fun s => ?_)
        ((hc.map q).eq_one_iff_nullhomotopic.1 hg)
      have hne : (range (fun s => S.fibreMk (δ s)) ∩ O).Nonempty := ⟨_, mem_range_self 1, h1⟩
      refine (hconn.subset_left_of_subset_union (isOpen_outerRegion hj) (isOpen_iUnion hIopen)
        (disjoint_iUnion_right.2 hOdisj) ?_ hne) (mem_range_self s)
      rintro _ ⟨s, rfl⟩
      exact (hnot s).imp id mem_iUnion.2
    · refine isFibrePower_of_mem_inner hj hE δ (k := k) fun s => ?_
      have hne : (range (fun s => S.fibreMk (δ s)) ∩ j '' inner k).Nonempty :=
        ⟨_, mem_range_self 1, h1⟩
      refine (hconn.subset_left_of_subset_union (hIopen k)
        ((isOpen_outerRegion hj).union (isOpen_biUnion (s := {l | l ≠ k}) fun l _ => hIopen l))
        (disjoint_union_right.2 ⟨(hOdisj k).symm, disjoint_iUnion₂_right.2 fun l hl =>
          (disjoint_image_iff hj.injective).2 (disjoint_inner hl.symm)⟩) ?_
        hne) (mem_range_self s)
      rintro _ ⟨s, rfl⟩
      rcases hnot s with h | ⟨l, hl⟩
      · exact .inr (.inl h)
      · by_cases hlk : l = k
        · exact .inl (hlk ▸ hl)
        · exact .inr (.inr (mem_biUnion (x := l) hlk hl))

end NormalSurfaces.TorusUniqueness
