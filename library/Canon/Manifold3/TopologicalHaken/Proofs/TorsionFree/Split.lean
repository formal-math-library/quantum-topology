/-
The fundamental group of a side that is not irreducible.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.CappedSide
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The split lemma

Of the two sides of a connected collared surface, no sphere, in a closed irreducible 3-manifold,
the first is irreducible, or the second is and the fundamental group of the first splits: the group
of the manifold is a retract, killed by an endomorphism that fixes the loops near the surface, and
each involution is conjugate into it.

## Main results

* `NormalSurfaces.Haken.exists_fixed_vertex_of_involution`
* `NormalSurfaces.Haken.exists_split_of_engulfed`
* `NormalSurfaces.Haken.isIrreducible_or_split`
-/

open Set Metric Topology Function
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold

namespace NormalSurfaces.Haken

/-- An involution of a tree without inversions fixes a vertex. -/
theorem exists_fixed_vertex_of_involution {G V : Type*} [Group G] [MulAction G V]
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : Canon.TreeSplitting.PreservesAdj G T)
    (hinv : Canon.TreeSplitting.NoInversion G T) {g : G} (hg : g * g = 1) :
    ∃ v : V, g • v = v := by
  obtain ⟨v⟩ := hT.connected.nonempty
  let f : T →g T := ⟨fun x => g • x, fun h => hadj g h⟩
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path v (g • v)
  have hgg : g • g • v = v := by rw [← mul_smul, hg, one_smul]
  have hq : ((p.map f).copy rfl hgg).reverse.IsPath := by
    rw [SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.isPath_copy]
    exact hp.map (MulAction.injective g)
  have hmove : ∀ k, g • p.getVert k = p.getVert (p.length - k) := fun k => by
    have h := congrArg (fun w => SimpleGraph.Walk.getVert w (p.length - k)) (huniq _ hq)
    simp only [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_copy,
      SimpleGraph.Walk.getVert_map] at h
    rcases le_or_gt k p.length with hk | hk
    · rw [Nat.sub_sub_self hk] at h
      exact h
    · rw [Nat.sub_eq_zero_of_le hk.le, p.getVert_zero, p.getVert_of_length_le hk.le]
      exact hgg
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' p.length
  · exact ⟨p.getVert m, (hmove m).trans (congrArg p.getVert (by omega))⟩
  · refine (hinv g (p.adj_getVert_succ (i := m) (by omega)) ?_ ?_).elim
    · rw [hmove]; congr 1; omega
    · rw [hmove]; congr 1; omega

/-- The change of base point, spelt out. -/
theorem exists_conj_of_mem_pi1Image {X : Type*} [TopologicalSpace X] {x y : X} {W : Set X}
    (hy : y ∈ W) (γ : Path x y) {g : FundamentalGroup X x}
    (hg : g ∈ Canon.CharacterVariety.pi1Image W ⟨y, hy⟩ γ) {P Q : Set X}
    (hW : ∀ l : Path y y, range l ⊆ W → y ∈ P → range l ⊆ Q) (hyP : y ∈ P)
    (σ : Path x y) (hσ : range σ ⊆ Q) :
    ∃ (h : FundamentalGroup X x) (l : Path x x), range l ⊆ Q ∧
      g = h * FundamentalGroup.fromPath (qmk l) * h⁻¹ := by
  obtain ⟨a, rfl⟩ := hg
  induction a using Path.Homotopic.Quotient.ind with | mk l =>
  refine ⟨FundamentalGroup.fromPath ((qmk σ).trans (qmk γ).symm),
    σ.trans ((l.map continuous_subtype_val).trans σ.symm), ?_, ?_⟩
  · rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset hσ (union_subset (hW _ (range_subset_iff.2 fun t => (l t).2) hyP) hσ)
  · show (qmk γ).trans ((qmk (l.map continuous_subtype_val)).trans (qmk γ).symm) =
      ((qmk σ).trans (qmk γ).symm).symm.trans
        ((qmk (σ.trans ((l.map continuous_subtype_val).trans σ.symm))).trans
          ((qmk σ).trans (qmk γ).symm))
    have h : ((qmk σ).trans (qmk γ).symm).symm = (qmk γ).trans (qmk σ).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
        Path.symm_symm, Path.Homotopic.Quotient.mk_trans]
    simp only [h, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    simp only [← Path.Homotopic.Quotient.trans_assoc ((qmk σ).symm) (qmk σ),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable {M : Type} [TopologicalSpace M]

/-- The sphere of a chart cuts a part that holds a shell about it. -/
theorem exists_sphereCut {g : (EuclideanSpace ℝ (Fin 3)) → M} (hg :
    IsOpenEmbedding g) {A : Set M} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : ∀ v, ρ < ‖v‖ → g v ∈ A) :
    ∃ D : Canon.TwoSidedCut A, D.surface = Subtype.val ⁻¹' (g '' sphere 0 1) := by
  set S : Set A := Subtype.val ⁻¹' (g '' sphere 0 1) with hS
  let coord : M → (EuclideanSpace ℝ (Fin 3)) := invFun g
  have hcoord : ∀ v, coord (g v) = v := leftInverse_invFun hg.injective
  have hu : ∀ s : S, coord s.1.1 ∈ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 := fun s => by
    obtain ⟨v, hv, hvs⟩ := s.2
    rw [← hvs, hcoord]
    exact hv
  have hgu : ∀ s : S, g (coord s.1.1) = s.1.1 := fun s => by
    obtain ⟨v, hv, hvs⟩ := s.2
    rw [← hvs, hcoord]
  let lam : ℝ → Ioi (0 : ℝ) := fun t => ⟨1 + (1 - ρ) * (Homeomorph.unitBall t : ℝ), by
    have hb := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb
    show (0 : ℝ) < 1 + (1 - ρ) * _
    nlinarith⟩
  have hlam : ∀ t, ρ < (lam t : ℝ) := fun t => by
    have hb := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb
    show ρ < 1 + (1 - ρ) * _
    nlinarith
  have hlamo : IsOpenEmbedding lam := IsOpenEmbedding.of_comp lam
    isOpen_Ioi.isOpenEmbedding_subtypeVal
    (((Homeomorph.mulLeft₀ (1 - ρ) (by linarith)).trans (Homeomorph.addLeft 1)).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))
  let e : S ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 :=
    { toFun := fun s => ⟨coord s.1.1, hu s⟩
      invFun := fun u => ⟨⟨g u, hA _ (by rw [mem_sphere_zero_iff_norm.1 u.2]; exact hρ1)⟩,
        u, u.2, rfl⟩
      left_inv := fun s => Subtype.ext (Subtype.ext (hgu s))
      right_inv := fun u => Subtype.ext (hcoord u)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        rw [hg.isEmbedding.isInducing.continuous_iff,
          show g ∘ (fun s : S => coord s.1.1) = fun s : S => s.1.1 from funext hgu]
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hg.continuous.comp continuous_subtype_val }
  let m : S × ℝ → M := fun p =>
    g ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm (e p.1, lam p.2) : ({0}ᶜ : Set
        (EuclideanSpace ℝ (Fin 3))))
  have hm : IsOpenEmbedding m := hg.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
      (e.isOpenEmbedding.prodMap hlamo)))
  have hval : ∀ p : S × ℝ, m p = g ((lam p.2 : ℝ) • (e p.1 :
      (EuclideanSpace ℝ (Fin 3)))) := fun p => by
    simp [m, homeomorphUnitSphereProd, homeomorphSphereProd]
  have hmA : ∀ p, m p ∈ A := fun p => by
    rw [hval]
    refine hA _ ?_
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (e p.1).2, mul_one,
      Real.norm_of_nonneg (lam p.2).2.out.le]
    exact hlam _
  refine ⟨{
    surface := S
    collar := fun p => ⟨m p, hmA p⟩
    isCompact := by
      have : CompactSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
      have := e.symm.compactSpace
      exact isCompact_iff_compactSpace.2 inferInstance
    isOpenEmbedding := ?_
    collar_zero := fun s => Subtype.ext ?_ }, rfl⟩
  · refine ⟨hm.isEmbedding.codRestrict A hmA, ?_⟩
    rw [show range (fun p => (⟨m p, hmA p⟩ : A)) = Subtype.val ⁻¹' range m from Set.ext fun y =>
      ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩]
    exact hm.isOpen_range.preimage continuous_subtype_val
  · show m (s, 0) = s.1.1
    rw [hval, show (lam 0 : ℝ) = 1 by simp [lam], one_smul]
    exact hgu s

/-- A part with compact outside in the open unit ball of a chart holds a shell about its
sphere. -/
theorem exists_shell_subset [T2Space M]
    {g : (EuclideanSpace ℝ (Fin 3)) → M} (hg : IsOpenEmbedding g) {A L : Set M} (hL : IsCompact L)
    (hAL : Aᶜ ⊆ L) (hLg : L ⊆ g '' ball 0 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ v, ρ < ‖v‖ → g v ∈ A := by
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hsub⟩ := exists_pos_lt_subset_ball one_pos
    (hL.isClosed.preimage hg.continuous) fun v hv => hg.injective.mem_set_image.1 (hLg hv)
  exact ⟨ρ, hρ, hρ1, fun v hv => by_contra fun h =>
    lt_asymm hv (mem_ball_zero_iff.1 (hsub (hAL h)))⟩

/-- Each involution of the group of a part holding a shell about the sphere of a chart is
conjugate to an involutive loop inside the ball or to one off it. -/
theorem exists_conj_loop_of_involution [T2Space M] {g : (EuclideanSpace ℝ (Fin 3)) → M}
    (hg : IsOpenEmbedding g) {A : Set M} (hA : IsCompact A) (hAc : IsConnected A)
    (hAm : Canon.IsTopologicalManifoldWithBoundary 3 A) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hρA : ∀ v, ρ < ‖v‖ → g v ∈ A) (hout : (g '' ball 0 1)ᶜ ⊆ A)
    (hUp : IsPathConnected (Subtype.val ⁻¹' (g '' closedBall 0 1) : Set A))
    (hSp : IsPathConnected (g '' ball 0 1)ᶜ) {x : A} (hxU : (x : M) ∈ g '' closedBall 0 1)
    (hxO : (x : M) ∈ (g '' ball 0 1)ᶜ) {p : FundamentalGroup A x} (hp : p * p = 1) :
    ∃ (h : FundamentalGroup A x) (l : Path x x),
      (range l ⊆ Subtype.val ⁻¹' (g '' closedBall 0 1) ∨
        range l ⊆ Subtype.val ⁻¹' (g '' ball 0 1)ᶜ) ∧
      p = h * FundamentalGroup.fromPath (qmk l) * h⁻¹ ∧
      FundamentalGroup.fromPath (qmk l) * FundamentalGroup.fromPath (qmk l) = 1 := by
  have hsq : ∀ (h : FundamentalGroup A x) (l : FundamentalGroup A x),
      p = h * l * h⁻¹ → l * l = 1 := fun h l hpl => by
    have h2 : h * (l * l) * h⁻¹ = 1 := by
      rw [← hp, hpl]
      group
    rwa [mul_inv_eq_one, mul_eq_left] at h2
  -- an involution fixes a vertex of the tree of the sphere
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hAm)
  let := cs
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hAc
  have : LocallyPathConnectedSpace A :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := A)
  obtain ⟨D, hD⟩ := exists_sphereCut hg hρ hρ1 hρA
  obtain ⟨v, hv⟩ := exists_fixed_vertex_of_involution (D.isTree_graph (x₀ := x) hloc) D.preservesAdj
    (D.noInversion hloc) hp
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hmem := (Canon.Piece.smul_mk_eq_iff p hy γ).1 hv
  -- a loop off the sphere stays on its side
  have hI : IsOpen (Subtype.val ⁻¹' (g '' ball 0 1) : Set A) :=
    (hg.isOpenMap _ isOpen_ball).preimage continuous_subtype_val
  have hO : IsOpen (Subtype.val ⁻¹' (g '' closedBall 0 1)ᶜ : Set A) :=
    ((isCompact_closedBall 0 1).image hg.continuous).isClosed.isOpen_compl.preimage
      continuous_subtype_val
  have hcov : D.surfaceᶜ ⊆ Subtype.val ⁻¹' (g '' ball 0 1) ∪
      Subtype.val ⁻¹' (g '' closedBall 0 1)ᶜ := fun z hz => by
    rw [hD] at hz
    by_cases h : (z : M) ∈ g '' closedBall 0 1
    · obtain ⟨w, hw, hwz⟩ := h
      exact .inl ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 =>
        hz ⟨w, mem_sphere_zero_iff_norm.2 h1, hwz⟩), hwz⟩
    · exact .inr h
  have hdis : Disjoint (Subtype.val ⁻¹' (g '' ball 0 1) : Set A)
      (Subtype.val ⁻¹' (g '' closedBall 0 1)ᶜ) :=
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)).preimage _
  rcases hcov hy with hyI | hyO
  · have hyU := hUp.joinedIn x hxU y (image_mono ball_subset_closedBall hyI)
    obtain ⟨h, l, hl, hpl⟩ := exists_conj_of_mem_pi1Image hy γ hmem (P := Subtype.val ⁻¹'
      (g '' ball 0 1)) (Q := Subtype.val ⁻¹' (g '' closedBall 0 1)) (fun l hl hy' =>
        ((isPreconnected_range l.continuous).subset_left_of_subset_union hI hO hdis
          (hl.trans hcov) ⟨y, ⟨0, l.source⟩, hy'⟩).trans
            (preimage_mono (image_mono ball_subset_closedBall))) hyI
      hyU.somePath (range_subset_iff.2 hyU.somePath_mem)
    exact ⟨h, l, .inl hl, hpl, hsq h _ hpl⟩
  · have hyS := hSp.joinedIn x.1 hxO y.1 fun h => hyO (image_mono ball_subset_closedBall h)
    let σA : Path x y := ⟨⟨fun t => ⟨hyS.somePath t, hout (hyS.somePath_mem t)⟩,
      hyS.somePath.continuous.subtype_mk _⟩, Subtype.ext hyS.somePath.source,
      Subtype.ext hyS.somePath.target⟩
    obtain ⟨h, l, hl, hpl⟩ := exists_conj_of_mem_pi1Image hy γ hmem (P := Subtype.val ⁻¹'
      (g '' closedBall 0 1)ᶜ) (Q := Subtype.val ⁻¹' (g '' ball 0 1)ᶜ)
      (fun l hl hy' => ((isPreconnected_range l.continuous).subset_right_of_subset_union hI hO
        hdis (hl.trans hcov) ⟨y, ⟨0, l.source⟩, hy'⟩).trans
          (preimage_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))) hyO σA
      (range_subset_iff.2 fun t => hyS.somePath_mem t)
    exact ⟨h, l, .inr hl, hpl, hsq h _ hpl⟩

/-- The conclusion of the split lemma, from the chart. -/
theorem exists_split_of_engulfed [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (C : Canon.TwoSidedCut M)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface] [ConnectedSpace C.surface]
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) {g :
        (EuclideanSpace ℝ (Fin 3)) → M} (hg : IsOpenEmbedding g)
    {a : ℝ} (ha : 0 < a) {A B : Set M} (hA : IsClosed A) (hAc : IsConnected A)
    (hAm : Canon.IsTopologicalManifoldWithBoundary 3 A)
    (hB : IsClosed B) (hBc : IsPreconnected B) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a)
    (hK : C.collar '' (univ ×ˢ Icc (-a) a) ∪ B ⊆ g '' ball 0 1) :
    ∃ (x : A) (U : Set A), x ∈ U ∧ IsPathConnected U ∧
      (∀ s, (⟨C.collar (s, a), (hposA s a).2 le_rfl⟩ : A) ∈ U) ∧
      ∃ (j : FundamentalGroup M x →* FundamentalGroup A x)
        (e : FundamentalGroup A x →* FundamentalGroup A x),
        (∀ p, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) x (j p) = p) ∧
        (∀ p, e (j p) = 1) ∧
        (∀ l : Path x x, range l ⊆ U →
          e (FundamentalGroup.fromPath (qmk l)) = FundamentalGroup.fromPath (qmk l) ∧
          FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) x
            (FundamentalGroup.fromPath (qmk l)) = 1) ∧
        ∀ p, p * p = 1 → ∃ h b, b * b = 1 ∧ p = h * j b * h⁻¹ := by
  obtain ⟨Y, _, r, hY, hUp, hu, T, hT, hrT⟩ :=
    exists_capped_side C hsph hg ha hA hAc hB hBc hdis hun hposA hnegB hK
  obtain ⟨hout, hout'⟩ := side_outside_ball C hg hdis hun hposA hK
  obtain ⟨hSp, hSb⟩ := bijective_map_compl_ball (𝓡∂ 3) hg
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 :
      (EuclideanSpace ℝ (Fin 3)))) (r := 1)).2 zero_le_one
  have hu₁ : g u₀ ∈ (g '' ball 0 1)ᶜ :=
    ((compl_ball_pieces hg).2.2.2.symm.subset (mem_image_of_mem g hu₀)).1
  let x₁ : ((g '' ball 0 1)ᶜ : Set M) := ⟨g u₀, hu₁⟩
  let inO : C(((g '' ball 0 1)ᶜ : Set M), A) :=
    ⟨fun y => ⟨y, hout y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let x : A := inO x₁
  set U : Set A := Subtype.val ⁻¹' (g '' closedBall 0 1) with hU
  have hxU : x ∈ U := ⟨u₀, sphere_subset_closedBall hu₀, rfl⟩
  let inU : C(U, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι : C(A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let iso := MulEquiv.ofBijective _ (hSb x₁)
  let uso := MulEquiv.ofBijective _ (hu ⟨x, hxU⟩)
  let j : FundamentalGroup M x →* FundamentalGroup A x :=
    (FundamentalGroup.map inO x₁).comp iso.symm.toMonoidHom
  let e : FundamentalGroup A x →* FundamentalGroup A x :=
    (FundamentalGroup.map inU ⟨x, hxU⟩).comp
      (uso.symm.toMonoidHom.comp (FundamentalGroup.map r x))
  have hjι : ∀ b, FundamentalGroup.map ι x (FundamentalGroup.map inO x₁ b) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(((g '' ball 0 1)ᶜ : Set M), M)) x₁ b := fun b => by
    induction b using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine ⟨x, U, hxU, hUp,
    fun s => image_mono ball_subset_closedBall
      (hK (.inl ⟨(s, a), ⟨mem_univ _, neg_le_self ha.le, le_rfl⟩, rfl⟩)),
    j, e, fun p => ?_, fun p => ?_, fun l hl => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · exact (hjι _).trans (iso.apply_symm_apply p)
  · have h1 : ∀ b, FundamentalGroup.map r x (FundamentalGroup.map inO x₁ b) = 1 := fun b => by
      induction b using Path.Homotopic.Quotient.ind with | mk γ =>
      refine Path.Homotopic.Quotient.eq.2 (hT.path_homotopic ?_ ?_)
      · rintro _ ⟨t, rfl⟩
        exact hrT _ (γ t).2
      · rintro _ ⟨t, rfl⟩
        exact hrT _ x₁.2
    show FundamentalGroup.map inU ⟨x, hxU⟩ (uso.symm (FundamentalGroup.map r x
      (FundamentalGroup.map inO x₁ (iso.symm p)))) = 1
    rw [h1, map_one, map_one]
  · let l' : Path (⟨x, hxU⟩ : U) ⟨x, hxU⟩ :=
      ⟨⟨fun t => ⟨l t, hl ⟨t, rfl⟩⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
        Subtype.ext l.target⟩
    show FundamentalGroup.map inU ⟨x, hxU⟩ (uso.symm (FundamentalGroup.map r x _)) = _
    rw [show FundamentalGroup.map r x (FundamentalGroup.fromPath (qmk l)) =
      uso (FundamentalGroup.fromPath (qmk l')) from rfl, uso.symm_apply_apply]
    rfl
  · have hball : IsSimplyConnected (g '' closedBall 0 1) :=
      hg.isEmbedding.isSimplyConnected_image.2
        (have := (convex_closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1).contractibleSpace
          ⟨0, mem_closedBall_self zero_le_one⟩
         SimplyConnectedSpace.ofContractible _)
    refine Path.Homotopic.Quotient.eq.2 (hball.path_homotopic ?_ ?_)
    · rintro _ ⟨t, rfl⟩
      exact hl ⟨t, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact hxU
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨ρ, hρ, hρ1, hρA⟩ := exists_shell_subset (A := A) hg
    (((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).union hB.isCompact)
    ((compl_side C hdis hun hposA).subset.trans
      (union_subset_union_left _ (image_mono (prod_mono_right Ioo_subset_Icc_self)))) hK
  obtain ⟨h, l, hl | hl, hpl, hll⟩ := exists_conj_loop_of_involution hg hA.isCompact hAc hAm hρ hρ1
    hρA hout hUp hSp hxU hu₁ hp
  · -- inside the ball it is trivial, as the capped side has no involution
    let l' : Path (⟨x, hxU⟩ : U) ⟨x, hxU⟩ :=
      ⟨⟨fun t => ⟨l t, hl ⟨t, rfl⟩⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
        Subtype.ext l.target⟩
    have h3 : FundamentalGroup.fromPath (qmk l') = 1 := by
      refine (hu ⟨x, hxU⟩).1 ((hY _ _ ?_).trans (map_one _).symm)
      show FundamentalGroup.map r x (FundamentalGroup.fromPath (qmk l)) *
        FundamentalGroup.map r x (FundamentalGroup.fromPath (qmk l)) = 1
      rw [← map_mul, hll, map_one]
    have hl1 : FundamentalGroup.fromPath (qmk l) = 1 := by
      rw [show FundamentalGroup.fromPath (qmk l) = FundamentalGroup.map inU ⟨x, hxU⟩
        (FundamentalGroup.fromPath (qmk l')) from rfl, h3, map_one]
    exact ⟨1, 1, one_mul 1, by
      rw [hpl, hl1, map_one, mul_one, mul_inv_cancel, mul_one, inv_one, mul_one]⟩
  · let l' : Path x₁ x₁ := ⟨⟨fun t => ⟨(l t).1, hl ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp l.continuous).subtype_mk _⟩,
      by apply Subtype.ext; exact (congrArg (fun z : A => (z : M)) l.source :),
      by apply Subtype.ext; exact (congrArg (fun z : A => (z : M)) l.target :)⟩
    have hjl : j (iso (FundamentalGroup.fromPath (qmk l'))) =
        FundamentalGroup.fromPath (qmk l) := by
      show FundamentalGroup.map inO x₁ (iso.symm (iso _)) = _
      rw [iso.symm_apply_apply]
      rfl
    refine ⟨h, iso (FundamentalGroup.fromPath (qmk l')), ?_, by rw [hjl, hpl]⟩
    have h4 := congrArg (FundamentalGroup.map ι x) hll
    rw [map_mul, map_one, ← hjl, show FundamentalGroup.map ι x
      (j (iso (FundamentalGroup.fromPath (qmk l')))) = iso (FundamentalGroup.fromPath (qmk l')) from
        (hjι _).trans (iso.apply_symm_apply _)] at h4
    exact h4

/-- **Split lemma.** Of the two sides of a connected collared surface, no sphere, in a closed
irreducible 3-manifold, the first is irreducible, or the second is and the group of the first has
the group of the manifold as a retract, killed by an endomorphism fixing the loops near the
surface, into which every involution is conjugate. -/
theorem isIrreducible_or_split [CompactSpace M] [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hcl : Canon.manifoldBoundary 3 M = ∅) (C : Canon.TwoSidedCut M) [ConnectedSpace C.surface]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) {a : ℝ} (ha :
        0 < a) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hdis : Disjoint A B) (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    Canon.IsIrreducible A ∨ (Canon.IsIrreducible B ∧
      ∃ (x : A) (U : Set A), x ∈ U ∧ IsPathConnected U ∧
        (∀ s, (⟨C.collar (s, a), (hposA s a).2 le_rfl⟩ : A) ∈ U) ∧
        ∃ (j : FundamentalGroup M x →* FundamentalGroup A x)
          (e : FundamentalGroup A x →* FundamentalGroup A x),
          (∀ p, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) x (j p) =
            p) ∧
          (∀ p, e (j p) = 1) ∧
          (∀ l : Path x x, range l ⊆ U →
            e (FundamentalGroup.fromPath (qmk l)) = FundamentalGroup.fromPath (qmk l) ∧
            FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) x
              (FundamentalGroup.fromPath (qmk l)) = 1) ∧
          ∀ p, p * p = 1 → ∃ h b, b * b = 1 ∧ p = h * j b * h⁻¹) := by
  have := hor.1.1
  have := hor.1.2
  have hint : Canon.manifoldInterior 3 M = univ := Canon.manifoldBoundary_eq_empty_iff.1 hcl
  refine (isIrreducible_or_engulfed C hint hirr ha hB hBc.isPreconnected hdis hun hposA hnegB).imp
    id fun ⟨g, hg, hK⟩ =>
      ⟨isIrreducible_of_engulfed C
        (isTopologicalManifoldWithBoundary_negSide C hint ha hA hdis hun hnegB) hg ha hA
        hAc.isPreconnected hdis hun hposA hnegB hK, ?_⟩
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hor.1)
  let := cs
  exact exists_split_of_engulfed C hsph hg ha hA hAc
    (isTopologicalManifoldWithBoundary_of_level hint C.isOpenEmbedding ha (fun s t _ => hposA s t)
      (isOpen_side_diff_level C ha hB hdis hun hposA)).1
    hB hBc.isPreconnected hdis hun hposA hnegB hK

end NormalSurfaces.Haken
