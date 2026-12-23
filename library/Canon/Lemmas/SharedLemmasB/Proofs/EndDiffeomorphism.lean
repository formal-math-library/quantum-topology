/-
Decorated cobordisms which are diffeomorphic compatibly with the parametrised ends.
-/
import Canon.DefectTQFT.Proofs.Collar.Diffeomorphic
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.SharedLemmasB.Proofs.CollarIsotopy
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# Diffeomorphisms of decorated cobordisms and collars

`CGP.DecoratedCobordism.IsDiffeomorphic` asks for a diffeomorphism which respects the collars of
the two ends near the boundary.  Blanchet, Costantino, Geer and Patureau-Mirand ask for one which
commutes with the parametrisations of the boundary.  The two relations agree: the collars are
straightened by an isotopy that moves neither the graph nor the ends, so that the class is kept.

## Main definitions

* `SharedLemmasB.reversedSurface`, `SharedLemmasB.reversedGraph`: decorated surfaces and graphs with
  the framings of the marked points reversed.

## Main results

* `SharedLemmasB.isPullbackOn_of_isotopy`: the class of a decorated cobordism is kept by a map which
  is homotopic to the identity in the complement of the graph, relative to the base points.
* `SharedLemmasB.isDiffeomorphic_iff_ends`: the criterion.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory QuantumGroup.UnrolledSl2 RibbonGraphB Set Manifold

noncomputable section

namespace SharedLemmasB

variable {r : ℕ}

/-- A decorated surface of the unrolled theory with the framings of its marked points reversed,
without its base points and class. -/
abbrev reversedSurface (S : CGP.DecoratedSurface r) : DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := (fun p => ⟨p.pt, p.positive, -p.vec, neg_ne_zero.2 p.vec_ne_zero, p.colour⟩) '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

/-- The positions of the marked points do not change. -/
theorem image_pt_reversedSurface (S : CGP.DecoratedSurface r) :
    DGGPR.MarkedPoint.pt '' (reversedSurface S).marks = CGP.MarkedPoint.pt '' S.marks :=
  image_image _ _ _

variable [NeZero r] {S S' : CGP.DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- A ribbon graph of the unrolled theory, between the surfaces with reversed framings. -/
def reversedGraph (T : CGP.CobordismGraph (S := S) (S' := S') W) :
    DGGPR.CobordismGraph (S := reversedSurface S) (S' := reversedSurface S') W where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart := T.chart
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart := T.contMDiffOn_chart
  injOn_chart := T.injOn_chart
  preservesAt_chart := T.preservesAt_chart
  bottom_end a ha := by
    obtain ⟨p, hp, h, he⟩ := T.bottom_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, he⟩ := T.marks_bottom p hp
    exact ⟨a, ha, h, he⟩
  top_end a ha := by
    obtain ⟨p, hp, h, he⟩ := T.top_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, he⟩ := T.marks_top p hp
    exact ⟨a, ha, h, he⟩

variable (T : CGP.CobordismGraph (S := S) (S' := S') W)

/-- The points of the graph do not change. -/
theorem support_reversedGraph : (reversedGraph T).support = T.support := by
  show _ ∪ W.inEnd '' (DGGPR.MarkedPoint.pt '' (reversedSurface S).marks) ∪
    W.outEnd '' (DGGPR.MarkedPoint.pt '' (reversedSurface S').marks) = _
  rw [image_pt_reversedSurface, image_pt_reversedSurface]
  rfl

/-- The coloured points of the figure do not change. -/
theorem figure_reversedGraph_fst : (reversedGraph T).figure.1 = T.figure.1 := by
  show (⨆ h, Figure.image (𝓡∂ (2 + 1)) (T.chart h) _).1 =
    (⨆ h, CGP.ManifoldFigure.ofChart (T.chart h) _).1
  rw [Prod.fst_iSup, Prod.fst_iSup]
  rfl

/-- The coupons occur among those of the figure. -/
theorem figure_reversedGraph_snd : T.figure.2 ⊆ (reversedGraph T).figure.2 := by
  show (⨆ h, CGP.ManifoldFigure.ofChart (T.chart h) _).2 ⊆
    (⨆ h, Figure.image (𝓡∂ (2 + 1)) (T.chart h) _).2
  rw [Prod.snd_iSup, Prod.snd_iSup]
  refine iSup_mono fun h => ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩

/-- The class of a decorated cobordism is its own pull-back along a map which is joined to the
identity by maps that fix the base points and do not meet the graph off the graph. -/
theorem isPullbackOn_of_isotopy (M : CGP.DecoratedCobordism S S')
    {f : M.toBordismB.carrier → M.toBordismB.carrier}
    (H : C(unitInterval × M.toBordismB.carrier, M.toBordismB.carrier)) (h0 : ∀ w, H (0, w) = w)
    (h1 : ∀ w, H (1, w) = f w)
    (hsupp : ∀ s w, w ∉ M.graph.support → H (s, w) ∉ M.graph.support)
    (hbase : ∀ s, ∀ w ∈ M.toBordismB.inEnd '' range S.base ∪ M.toBordismB.outEnd '' range S'.base,
      H (s, w) = w) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      M.cohomologyClass M.cohomologyClass := by
  let K : C(unitInterval × ↥M.graph.supportᶜ, ↥M.graph.supportᶜ) :=
    ⟨fun p => ⟨H (p.1, p.2), hsupp p.1 p.2 p.2.2⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hK : ∀ s, ∀ x ∈ M.graph.basePoints, K (s, x) ∈ M.graph.basePoints := fun s x hx => by
    rwa [show K (s, x) = x from Subtype.ext (hbase s x hx)]
  let ι : C(↥M.graph.supportᶜ, ↥M.graph.supportᶜ) :=
    K.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  refine ⟨ι, fun x hx => hK 1 x hx, fun x => h1 x, ?_⟩
  have e := relativeCohomology.map_eq_of_homotopy ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (f := ContinuousMap.id _) (g := ι) (S := M.graph.basePoints) (T := M.graph.basePoints)
    (fun _ hx => hx) (fun x hx => hK 1 x hx) K (fun x => Subtype.ext (h0 x)) (fun _ => rfl) hK
  exact (LinearMap.congr_fun e _).symm.trans (LinearMap.congr_fun (relativeCohomology.map_id
    (R := ℤ) (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
    (h := fun _ h => h)) _)

/-- **Straightening a collar.**  A second collar of an end along which the figure is straight is
carried to the first by a diffeomorphism that keeps the graph, the class and the other points of
the boundary. -/
theorem exists_straighten (M : CGP.DecoratedCobordism S S') {F : ClosedOrientedManifold 2}
    {c c' : EuclideanHalfSpace 1 × F.carrier → M.toBordismB.carrier} {top : Bool}
    {P : Set (DGGPR.MarkedPoint (WeightModuleB r) F)} (hP : P.Finite)
    (hpt : InjOn DGGPR.MarkedPoint.pt P) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hS : (reversedGraph M.graph).IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c')
    (hinj' : Function.Injective c') (h0 : ∀ x, c' (halfLineMk 0, x) = c (halfLineMk 0, x))
    (hsub : DGGPR.ribbonsOver (DGGPR.collarLine c' top) P
      {v | -outward top * v ∈ Ioo 0 ε'} ⊆ M.graph.figure.1)
    (hends : ∀ w ∈ range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd,
      w ∉ c '' {q | halfLineCoord q.1 ∈ Ioo 0 ε}) :
    ∃ (Φ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.toBordismB.carrier) (δ : ℝ),
      0 < δ ∧ (∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 < δ → Φ (c' q) = c q) ∧
      (∀ w, w ∉ c '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} → Φ w = w) ∧
      (∀ (oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × F.carrier))
        (o : Manifold.Orientation (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        oP.Preserves o c → o.Preserves o Φ) ∧
      M.graph.figure.map Φ = M.graph.figure ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Φ
        M.cohomologyClass M.cohomologyClass := by
  obtain ⟨Φ, δ, hδ, hnear, hor, hfig, H, H0, H1, Hsupp, Hfix⟩ :=
    exists_isotopy_straighten (reversedGraph M.graph) hP hpt hε hε' hS hc hinj hc' hinj' h0
      (hsub.trans (figure_reversedGraph_fst M.graph).ge)
  have hfix : ∀ w, w ∉ c '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} → Φ w = w := fun w hw =>
    (Φ.toEquiv.symm_apply_eq.1 ((H1 w).symm.trans (Hfix 1 w hw))).symm
  have hsupp : ∀ w, Φ w ∈ M.graph.support ↔ w ∈ M.graph.support := fun w => by
    rw [← support_reversedGraph, ← Hsupp 1 (Φ w), H1, Φ.symm_apply_apply]
  refine ⟨Φ, δ, hδ, hnear, hfix, hor, Prod.ext ?_ ?_, ?_⟩
  · have e := congrArg Prod.fst hfig
    rw [figure_reversedGraph_fst] at e
    refine Eq.trans ?_ e
    show _ '' M.graph.figure.1 = _ '' (reversedGraph M.graph).figure.1
    rw [figure_reversedGraph_fst]
  · show (fun w => (Φ ∘ w.1, w.2)) '' M.graph.figure.2 = M.graph.figure.2
    conv_rhs => rw [← image_id' M.graph.figure.2]
    refine image_congr fun w hw => Prod.ext (funext fun x => hfix _ fun h => ?_) rfl
    obtain ⟨q, hq, e⟩ := h
    exact disjoint_left.1 (hS.2.2 w (figure_reversedGraph_snd M.graph hw)) ⟨x, rfl⟩
      ⟨q, hq.2, e⟩
  · have hbase : ∀ w ∈ M.toBordismB.inEnd '' range S.base ∪ M.toBordismB.outEnd '' range S'.base,
        w ∉ c '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} := fun w hw => hends w
      (hw.imp (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h)
    refine (isPullbackOn_of_isotopy M H H0 H1 (fun s w hw => ?_)
      fun s w hw => Hfix s w (hbase w hw)).symm Φ.continuous Φ.symm_apply_apply
      (fun w hw => by rwa [hsupp]) fun w hw => ?_
    · rwa [← support_reversedGraph, Hsupp, support_reversedGraph]
    · show Φ w ∈ M.toBordismB.inEnd '' range S.base ∪ M.toBordismB.outEnd '' range S'.base
      rw [hfix w (hbase w hw)]
      exact hw

/-- **Decorated cobordisms are diffeomorphic as soon as an orientation-preserving diffeomorphism
commutes with the parametrisations of the boundary, carries graph to graph and pulls the class
back to the class, and the weights agree.** -/
theorem isDiffeomorphic_of_ends {M M' : CGP.DecoratedCobordism S S'}
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x)
    (hout : ∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd x)
    (hfig : (M.graph.figure.map ψ).IsSame M'.graph.figure)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass M'.cohomologyClass) (hw : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  -- the straight ribbons of the collars of `M` lie in the figure of `M'`
  have hsub : ∀ (χ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier),
      (M.graph.figure.map χ).1 = M'.graph.figure.1 → ∀ {F : ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × F.carrier → M.toBordismB.carrier} {top : Bool}
      {P : Set (DGGPR.MarkedPoint (WeightModuleB r) F)} {ε : ℝ},
      (reversedGraph M.graph).IsStraightBelow c top P ε →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c →
      DGGPR.ribbonsOver (DGGPR.collarLine (χ ∘ c) top) P {v | -outward top * v ∈ Ioo 0 ε} ⊆
        M'.graph.figure.1 := by
    intro χ hχ F c top P ε hS hc
    refine (DefectTQFT.ribbonsOver_map_subset (reversedGraph M.graph) hS hc χ).trans ?_
    rw [← hχ]
    show _ '' (reversedGraph M.graph).figure.1 ⊆ _ '' M.graph.figure.1
    rw [figure_reversedGraph_fst]
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hin₀ : ∀ {ε : ℝ}, ∀ w ∈ range M'.toBordismB.inEnd ∪ range M'.toBordismB.outEnd,
      w ∉ M'.toBordismB.inCollar '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} := by
    rintro ε _ (⟨x, rfl⟩ | ⟨x, rfl⟩) ⟨q, hq, e⟩
    · rw [M'.toBordismB.injective_inCollar e] at hq
      exact hq.1.ne' hzero
    · exact M'.toBordismB.inCollar_ne_outCollar _ _ e
  have hout₀ : ∀ {ε : ℝ}, ∀ w ∈ range M'.toBordismB.inEnd ∪ range M'.toBordismB.outEnd,
      w ∉ M'.toBordismB.outCollar '' {q | halfLineCoord q.1 ∈ Ioo 0 ε} := by
    rintro ε _ (⟨x, rfl⟩ | ⟨x, rfl⟩) ⟨q, hq, e⟩
    · exact M'.toBordismB.inCollar_ne_outCollar _ _ e.symm
    · rw [M'.toBordismB.injective_outCollar e] at hq
      exact hq.1.ne' hzero
  -- straighten the incoming collar
  obtain ⟨ε₁, hε₁, hS₁⟩ := (reversedGraph M.graph).exists_isStraightBelow_inCollar
  obtain ⟨ε₁', hε₁', hS₁'⟩ := (reversedGraph M'.graph).exists_isStraightBelow_inCollar
  obtain ⟨Φ₁, δ₁, hδ₁, hΦ₁, hΦ₁fix, hΦ₁or, hΦ₁fig, hΦ₁c⟩ := exists_straighten M'
    (c := M'.toBordismB.inCollar) (c' := ψ ∘ M.toBordismB.inCollar)
    (reversedSurface S).finite_marks (reversedSurface S).injOn_pt hε₁' hε₁ hS₁'
    M'.toBordismB.isLocalDiffeomorph_inCollar M'.toBordismB.injective_inCollar
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) M'.toBordismB.carrier
      (M.toBordismB.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp M.toBordismB.injective_inCollar) hin
    (hsub ψ hfig.1 hS₁ M.toBordismB.isLocalDiffeomorph_inCollar) hin₀
  -- then the outgoing one, which has not moved along the end
  have hstep : ∀ (χ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
      (Φ : M'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier),
      (M.graph.figure.map χ).IsSame M'.graph.figure → M'.graph.figure.map Φ = M'.graph.figure →
      (M.graph.figure.map (χ.trans Φ)).IsSame M'.graph.figure := fun χ Φ h h' => by
    rw [Diffeomorph.coe_trans, ← CGP.ManifoldFigure.map_map χ Φ _
      (fun z _ => χ.mdifferentiable (by simp) _) fun z _ => Φ.mdifferentiable (by simp) _]
    exact (h.map Φ).trans (.of_eq h')
  have hfig₁ := hstep ψ Φ₁ hfig hΦ₁fig
  have hout₁ : ∀ y, (ψ.trans Φ₁) (M.toBordismB.outCollar (halfLineMk 0, y)) =
      M'.toBordismB.outCollar (halfLineMk 0, y) := fun y => by
    show Φ₁ (ψ (M.toBordismB.outEnd y)) = M'.toBordismB.outEnd y
    rw [hout y]
    exact hΦ₁fix _ (hin₀ _ (Or.inr ⟨y, rfl⟩))
  obtain ⟨ε₂, hε₂, hS₂⟩ := (reversedGraph M.graph).exists_isStraightBelow_outCollar
  obtain ⟨ε₂', hε₂', hS₂'⟩ := (reversedGraph M'.graph).exists_isStraightBelow_outCollar
  obtain ⟨Φ₂, δ₂, hδ₂, hΦ₂, hΦ₂fix, hΦ₂or, hΦ₂fig, hΦ₂c⟩ := exists_straighten M'
    (c := M'.toBordismB.outCollar) (c' := ψ.trans Φ₁ ∘ M.toBordismB.outCollar)
    (reversedSurface S').finite_marks (reversedSurface S').injOn_pt hε₂' hε₂ hS₂'
    M'.toBordismB.isLocalDiffeomorph_outCollar M'.toBordismB.injective_outCollar
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) M'.toBordismB.carrier
      (M.toBordismB.isLocalDiffeomorph_outCollar p) ((ψ.trans Φ₁).isLocalDiffeomorph _))
    ((ψ.trans Φ₁).injective.comp M.toBordismB.injective_outCollar) hout₁
    (hsub (ψ.trans Φ₁) hfig₁.1 hS₂ M.toBordismB.isLocalDiffeomorph_outCollar) hout₀
  refine ⟨(ψ.trans Φ₁).trans Φ₂, ⟨?_, ⟨δ₁, hδ₁, fun p hp => ?_⟩, ⟨δ₂, hδ₂, fun p hp => ?_⟩⟩,
    hstep _ Φ₂ hfig₁ hΦ₂fig, (hclass.trans hΦ₁c).trans hΦ₂c, hw⟩
  · exact (hψ.diffeomorph_trans (hΦ₁or _ _ M'.toBordismB.preserves_inCollar)).diffeomorph_trans
      (hΦ₂or _ _ (Manifold.Orientation.neg_preserves_iff.2 M'.toBordismB.reverses_outCollar))
  · show Φ₂ (Φ₁ (ψ (M.toBordismB.inCollar p))) = M'.toBordismB.inCollar p
    rw [show Φ₁ (ψ (M.toBordismB.inCollar p)) = M'.toBordismB.inCollar p from hΦ₁ p hp]
    exact hΦ₂fix _ (M'.toBordismB.inCollar_notMem_image_outCollar _ _)
  · exact hΦ₂ p hp

/-- **The collars do not matter**: decorated cobordisms are diffeomorphic if and only if some
orientation-preserving diffeomorphism commutes with the parametrisations of the boundary, carries
graph to graph and pulls the class back to the class, and the weights agree. -/
theorem isDiffeomorphic_iff_ends {M M' : CGP.DecoratedCobordism S S'} :
    M.IsDiffeomorphic M' ↔
      ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
        M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
        ψ ∘ M.toBordismB.inEnd = M'.toBordismB.inEnd ∧
        ψ ∘ M.toBordismB.outEnd = M'.toBordismB.outEnd ∧
        (M.graph.figure.map ψ).IsSame M'.graph.figure ∧
        relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
          M.cohomologyClass M'.cohomologyClass ∧ M.weight = M'.weight :=
  ⟨fun ⟨ψ, hψ, hfig, hc, hw⟩ => ⟨ψ, hψ.1, funext hψ.apply_inEnd, funext hψ.apply_outEnd, hfig, hc,
    hw⟩, fun ⟨ψ, hψ, hin, hout, hfig, hc, hw⟩ => isDiffeomorphic_of_ends ψ hψ (congrFun hin)
      (congrFun hout) hfig hc hw⟩

end SharedLemmasB

end
