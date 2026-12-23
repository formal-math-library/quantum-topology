import Canon.Other.Proofs.Lemmas.FiniteGauge.BundleMap
import Canon.Other.Proofs.Lemmas.FiniteGauge.DisjointUnion
import Canon.Other.Proofs.Lemmas.FiniteGauge.Transgression
import Canon.Other.Proofs.TQFT.FiniteGauge.BordismMap
import Mathlib.Algebra.Group.Action.Sum

/-!
# States on a disjoint union of surfaces

Bundles and choices on a disjoint union are pairs, and the product of states identifies the space
of a disjoint union isometrically with the tensor product.
-/

noncomputable section

open Set Topology
open scoped Manifold TensorProduct

namespace Canon

section Manifold

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I 1 X] [ChartedSpace H Y] [IsManifold I 1 Y]
  [ChartedSpace H Z] [IsManifold I 1 Z]
  {o : ManifoldOrientation I X} {o' : ManifoldOrientation I Y} {n : ℕ}

private theorem IsLocalOrientationSimplex.comp_of_chart {oZ : ManifoldOrientation I Z}
    {j : C(X, Z)} {x : X} (htar : (extChartAt I (j x)).target = (extChartAt I x).target)
    (hpt : extChartAt I (j x) (j x) = extChartAt I x x)
    (hsymm : ∀ y ∈ (extChartAt I x).target,
      (extChartAt I (j x)).symm y = j ((extChartAt I x).symm y))
    (ho : oZ.orient (j x) = o.orient x) {σ : SingularSimplex X n} {s : ℤ}
    (h : IsLocalOrientationSimplex o x σ s) :
    IsLocalOrientationSimplex oZ (j x) (j.comp σ) s := by
  obtain ⟨hE, v, hsub, ⟨t, ht, htx⟩, hσ, hs⟩ := h
  refine ⟨hE, v, htar.symm ▸ hsub, ⟨t, ht, htx.trans hpt.symm⟩, fun t ↦ ?_, ?_⟩
  · rw [ContinuousMap.comp_apply, hσ t, hsymm]
    exact hsub (mem_convexHull_of_exists_fintype (fun k ↦ (t : Fin (n + 1) → ℝ) k) v
      t.2.1 (stdSimplex.sum_eq_one t) (fun k ↦ mem_range_self k) rfl)
  · rw [ho]
    exact hs

variable [BoundarylessManifold I X] [BoundarylessManifold I Y]

/-- Fundamental cycles of two manifolds add up to one of their disjoint union. -/
theorem IsFundamentalCycle.union {c : singularChains X n} {c' : singularChains Y n}
    (h : IsFundamentalCycle o c) (h' : IsFundamentalCycle o' c') :
    IsFundamentalCycle (o.sum o') (pushChain inlMap n c + pushChain inrMap n c') := by
  constructor
  · have hd : (singularChainComplex (X ⊕ Y)).d n (n - 1)
        (pushChain inlMap n c + pushChain inrMap n c') = 0 := by
      cases n with
      | zero => rw [(singularChainComplex (X ⊕ Y)).shape 0 0 (by simp)]; rfl
      | succ m =>
        show singularBoundary (X ⊕ Y) m _ = 0
        rw [map_add, ← pushChain_singularBoundary, ← pushChain_singularBoundary,
          show singularBoundary X m c = 0 from h.isSingularCycle,
          show singularBoundary Y m c' = 0 from h'.isSingularCycle, map_zero, map_zero, add_zero]
    rw [hd]
    exact zero_mem _
  · rintro (x | y) -
    · obtain ⟨σ, s, b, hσ, hb⟩ := h.2 x BoundarylessManifold.isInteriorPoint
      refine ⟨(inlMap (Y := Y)).comp σ, s, pushChain inlMap (n + 1) b,
        hσ.comp_of_chart (j := inlMap (Y := Y)) (by simp [extChartAt, ChartedSpace.sum_chartAt_inl])
          (by simp [extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply])
          (fun z _ ↦ by simp [extChartAt, ChartedSpace.sum_chartAt_inl]) rfl, ?_⟩
      rw [← pushChain_toChain, ← map_zsmul, ← pushChain_singularBoundary,
        show ∀ a a' d e : singularChains (X ⊕ Y) n, a + a' - d - e = a - d - e + a' from
          fun a a' d e ↦ by abel, ← map_sub, ← map_sub]
      exact add_mem (pushChain_mem_chainsWithin inlMap (A := {x}ᶜ)
          (B := {Sum.inl x}ᶜ)
          (fun _ hy hyx ↦ hy (Sum.inl_injective hyx)) hb)
        (pushChain_mem inrMap (fun _ ↦ Sum.inr_ne_inl) c')
    · obtain ⟨σ, s, b, hσ, hb⟩ := h'.2 y BoundarylessManifold.isInteriorPoint
      refine ⟨(inrMap (X := X)).comp σ, s, pushChain inrMap (n + 1) b,
        hσ.comp_of_chart (j := inrMap (X := X)) (by simp [extChartAt, ChartedSpace.sum_chartAt_inr])
          (by simp [extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply])
          (fun z _ ↦ by simp [extChartAt, ChartedSpace.sum_chartAt_inr]) rfl, ?_⟩
      rw [← pushChain_toChain, ← map_zsmul, ← pushChain_singularBoundary,
        show ∀ a a' d e : singularChains (X ⊕ Y) n, a + a' - d - e = a + (a' - d - e) from
          fun a a' d e ↦ by abel, ← map_sub, ← map_sub]
      exact add_mem (pushChain_mem inlMap (fun _ ↦ Sum.inl_ne_inr) c)
        (pushChain_mem_chainsWithin inrMap (A := {y}ᶜ)
          (B := {Sum.inr y}ᶜ)
          (fun _ hz hzy ↦ hz (Sum.inr_injective hzy)) hb)

end Manifold

namespace FiniteGauge

variable {G : Type} [Group G]

namespace PrincipalBundle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Q : PrincipalBundle G X)
  (R : PrincipalBundle G Y)

/-- The bundle on a disjoint union made of bundles on the parts. -/
def union : PrincipalBundle G (X ⊕ Y) where
  TotalSpace := Q.TotalSpace ⊕ R.TotalSpace
  proj := Sum.map Q.proj R.proj
  isQuotientCoveringMap :=
    { toIsQuotientMap :=
        ((Q.isCoveringMap.isOpenMap).sumMap R.isCoveringMap.isOpenMap).isQuotientMap
          (Q.isCoveringMap.continuous.sumMap R.isCoveringMap.continuous)
          (Q.isQuotientCoveringMap.surjective.sumMap R.isQuotientCoveringMap.surjective)
      continuous_const_smul := fun g ↦
        (Q.isQuotientCoveringMap.continuous_const_smul g).sumMap
          (R.isQuotientCoveringMap.continuous_const_smul g)
      apply_eq_iff_mem_orbit := by
        rintro (a | a) (b | b)
        · refine (Sum.inl_injective.eq_iff (a := Q.proj a) (b := Q.proj b)).trans
            (Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.trans ?_)
          simp [MulAction.mem_orbit_iff]
        · simp [MulAction.mem_orbit_iff]
        · simp [MulAction.mem_orbit_iff]
        · refine (Sum.inr_injective.eq_iff (a := R.proj a) (b := R.proj b)).trans
            (R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.trans ?_)
          simp [MulAction.mem_orbit_iff]
      disjoint := by
        rintro (a | a)
        · obtain ⟨U, hU, hd⟩ := Q.isQuotientCoveringMap.disjoint a
          refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.image_mem_nhds.mpr hU, fun g hg ↦ hd g ?_⟩
          obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, c, hc, hcb⟩ := hg
          obtain rfl : g • b = c := Sum.inl_injective hcb.symm
          exact ⟨_, ⟨b, hb, rfl⟩, hc⟩
        · obtain ⟨U, hU, hd⟩ := R.isQuotientCoveringMap.disjoint a
          refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.image_mem_nhds.mpr hU, fun g hg ↦ hd g ?_⟩
          obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, c, hc, hcb⟩ := hg
          obtain rfl : g • b = c := Sum.inr_injective hcb.symm
          exact ⟨_, ⟨b, hb, rfl⟩, hc⟩ }

/-- The inclusion of the bundle on the first part. -/
def unionInl : Q.Map (Q.union R) Sum.inl where
  toFun := Sum.inl
  continuous' := continuous_inl
  map_smul' _ _ := rfl
  proj_apply' _ := rfl

/-- The inclusion of the bundle on the second part. -/
def unionInr : R.Map (Q.union R) Sum.inr where
  toFun := Sum.inr
  continuous' := continuous_inr
  map_smul' _ _ := rfl
  proj_apply' _ := rfl

variable {Q R}

/-- A bundle with maps from bundles on the two parts is their union. -/
theorem exists_unionIso {P : PrincipalBundle G (X ⊕ Y)} (iQ : Q.Map P Sum.inl)
    (iR : R.Map P Sum.inr) :
    ∃ φ : (Q.union R).Iso P,
      (∀ q, φ (unionInl Q R q) = iQ q) ∧ ∀ r, φ (unionInr Q R r) = iR r := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_equivariant (Q := Q.union R) (R := P) (Sum.elim iQ iR)
    (iQ.continuous'.sumElim iR.continuous')
    (by rintro g (q | r); exacts [iQ.map_smul' g q, iR.map_smul' g r])
    (by rintro (q | r); exacts [iQ.proj_apply' q, iR.proj_apply' r])
  exact ⟨φ, fun q ↦ hφ (Sum.inl q), fun r ↦ hφ (Sum.inr r)⟩

/-- Bundles with maps to one bundle over the same open embedding are isomorphic. -/
theorem nonempty_iso_of_map {Z : Type} [TopologicalSpace Z] {P : PrincipalBundle G Z}
    (j : C(X, Z)) (hj : IsOpenEmbedding j) {Q' : PrincipalBundle G X} (i : Q.Map P j)
    (i' : Q'.Map P j) : Nonempty (Q.Iso Q') := by
  obtain ⟨φ, -⟩ := exists_iso_comapEmbedding P j hj i i.continuous' i.map_smul' i.proj_apply'
  obtain ⟨ψ, -⟩ := exists_iso_comapEmbedding P j hj i' i'.continuous' i'.map_smul' i'.proj_apply'
  exact ⟨φ.trans ψ.symm⟩

/-- The automorphisms of a union are the pairs of automorphisms of the parts. -/
theorem card_aut_union (Q : PrincipalBundle G X) (R : PrincipalBundle G Y) :
    Nat.card (Q.union R).Aut = Nat.card Q.Aut * Nat.card R.Aut := by
  have key : ∀ ab : Q.Aut × R.Aut, ∃ φ : (Q.union R).Aut,
      (∀ q, φ (unionInl Q R q) = unionInl Q R (ab.1 q)) ∧
        ∀ r, φ (unionInr Q R r) = unionInr Q R (ab.2 r) := fun ab ↦
    exists_unionIso ((unionInl Q R).comp ab.1.toMap) ((unionInr Q R).comp ab.2.toMap)
  choose F hl hr using key
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective F ⟨fun ab ab' h ↦ ?_, fun φ ↦ ?_⟩).symm
  · refine Prod.ext (Iso.ext fun q ↦ Sum.inl_injective (β := R.TotalSpace) ?_)
      (Iso.ext fun r ↦ Sum.inr_injective (α := Q.TotalSpace) ?_)
    · exact (hl ab q).symm.trans ((congrArg (fun φ : (Q.union R).Aut ↦ φ _) h).trans (hl ab' q))
    · exact (hr ab r).symm.trans ((congrArg (fun φ : (Q.union R).Aut ↦ φ _) h).trans (hr ab' r))
  · have hql : ∀ q, ∃ q', φ (Sum.inl q) = Sum.inl q' := fun q ↦ by
      have hp := φ.proj_apply (Sum.inl q)
      generalize φ (Sum.inl q) = z at hp ⊢
      rcases z with q' | r'
      · exact ⟨q', rfl⟩
      · exact absurd hp Sum.inr_ne_inl
    have hqr : ∀ r, ∃ r', φ (Sum.inr r) = Sum.inr r' := fun r ↦ by
      have hp := φ.proj_apply (Sum.inr r)
      generalize φ (Sum.inr r) = z at hp ⊢
      rcases z with q' | r'
      · exact absurd hp Sum.inl_ne_inr
      · exact ⟨r', rfl⟩
    choose a ha using hql
    choose b hb using hqr
    obtain ⟨α, hα⟩ := exists_iso_of_equivariant (Q := Q) (R := Q) a
      (IsEmbedding.inl.continuous_iff.mpr
        (((φ.toHomeomorph.continuous.comp continuous_inl).congr ha)))
      (fun g q ↦ Sum.inl_injective ((ha _).symm.trans
        ((φ.map_smul g (Sum.inl q)).trans (congrArg (g • ·) (ha q)))))
      (fun q ↦ Sum.inl_injective ((congrArg (Q.union R).proj (ha q)).symm.trans
        (φ.proj_apply (Sum.inl q))))
    obtain ⟨β, hβ⟩ := exists_iso_of_equivariant (Q := R) (R := R) b
      (IsEmbedding.inr.continuous_iff.mpr
        (((φ.toHomeomorph.continuous.comp continuous_inr).congr hb)))
      (fun g r ↦ Sum.inr_injective ((hb _).symm.trans
        ((φ.map_smul g (Sum.inr r)).trans (congrArg (g • ·) (hb r)))))
      (fun r ↦ Sum.inr_injective ((congrArg (Q.union R).proj (hb r)).symm.trans
        (φ.proj_apply (Sum.inr r))))
    refine ⟨(α, β), Iso.ext ?_⟩
    rintro (q | r)
    · exact (hl (α, β) q).trans ((congrArg Sum.inl (hα q)).trans (ha q).symm)
    · exact (hr (α, β) r).trans ((congrArg Sum.inr (hβ r)).trans (hb r).symm)

end PrincipalBundle

variable {X Y : ClosedOrientedManifold 2}

/-- The mass of a bundle on a disjoint union is the product of the masses of its parts. -/
theorem mass_of_parts {P : PrincipalBundle G (X.disjointUnion Y).carrier}
    {Q : PrincipalBundle G X.carrier} {R : PrincipalBundle G Y.carrier} (iQ : Q.Map P Sum.inl)
    (iR : R.Map P Sum.inr) : P.isoClass.mass = Q.isoClass.mass * R.isoClass.mass := by
  obtain ⟨φ, -⟩ := PrincipalBundle.exists_unionIso iQ iR
  show (Nat.card P.Aut : ℚ)⁻¹ = (Nat.card Q.Aut : ℚ)⁻¹ * (Nat.card R.Aut : ℚ)⁻¹
  rw [← PrincipalBundle.card_aut_congr φ, PrincipalBundle.card_aut_union, Nat.cast_mul, mul_inv]

/-- The inclusion of the restriction of a bundle to the first part. -/
def leftBundleMap (P : PrincipalBundle G (X.disjointUnion Y).carrier) :
    (leftBundle P).Map P Sum.inl where
  toFun := P.comapEmbeddingMap inlMap IsOpenEmbedding.inl
  continuous' := P.continuous_comapEmbeddingMap _ _
  map_smul' := P.comapEmbeddingMap_smul _ _
  proj_apply' := P.proj_comapEmbeddingMap _ _

/-- The inclusion of the restriction of a bundle to the second part. -/
def rightBundleMap (P : PrincipalBundle G (X.disjointUnion Y).carrier) :
    (rightBundle P).Map P Sum.inr where
  toFun := P.comapEmbeddingMap inrMap IsOpenEmbedding.inr
  continuous' := P.continuous_comapEmbeddingMap _ _
  map_smul' := P.comapEmbeddingMap_smul _ _
  proj_apply' := P.proj_comapEmbeddingMap _ _

/-- Classes of bundles on a disjoint union are pairs of classes on the parts. -/
def isoClassesUnionEquiv :
    IsoClasses G X.carrier × IsoClasses G Y.carrier ≃ IsoClasses G (X.disjointUnion Y).carrier :=
  Equiv.ofBijective (fun p ↦ ((Quot.out p.1 : PrincipalBundle G X.carrier).union
      (Quot.out p.2 : PrincipalBundle G Y.carrier)).isoClass) <| by
    refine ⟨fun p p' h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨φ⟩ := PrincipalBundle.isoClass_eq_iff.mp h
      obtain ⟨α⟩ := PrincipalBundle.nonempty_iso_of_map inlMap IsOpenEmbedding.inl
        (φ.toMap.comp (PrincipalBundle.unionInl _ _)) (PrincipalBundle.unionInl _ _)
      obtain ⟨β⟩ := PrincipalBundle.nonempty_iso_of_map inrMap IsOpenEmbedding.inr
        (φ.toMap.comp (PrincipalBundle.unionInr _ _)) (PrincipalBundle.unionInr _ _)
      exact Prod.ext ((Quot.out_eq _).symm.trans ((Quot.sound ⟨α⟩).trans (Quot.out_eq _)))
        ((Quot.out_eq _).symm.trans ((Quot.sound ⟨β⟩).trans (Quot.out_eq _)))
    · obtain ⟨P, rfl⟩ := PrincipalBundle.exists_isoClass_eq c
      refine ⟨((leftBundle P).isoClass, (rightBundle P).isoClass), ?_⟩
      obtain ⟨α⟩ := PrincipalBundle.isoClass_eq_iff.mp
        (Quot.out_eq (leftBundle P).isoClass : PrincipalBundle.isoClass _ = _)
      obtain ⟨β⟩ := PrincipalBundle.isoClass_eq_iff.mp
        (Quot.out_eq (rightBundle P).isoClass : PrincipalBundle.isoClass _ = _)
      exact PrincipalBundle.isoClass_eq_iff.mpr ⟨(PrincipalBundle.exists_unionIso
        ((leftBundleMap P).comp α.toMap) ((rightBundleMap P).comp β.toMap)).choose⟩

/-- The class of a union is the pair of the classes. -/
theorem isoClassesUnionEquiv_mk (Q : PrincipalBundle G X.carrier)
    (R : PrincipalBundle G Y.carrier) :
    isoClassesUnionEquiv (Q.isoClass, R.isoClass) =
      (Q.union R : PrincipalBundle G (X.disjointUnion Y).carrier).isoClass := by
  obtain ⟨α⟩ := PrincipalBundle.isoClass_eq_iff.mp
    (Quot.out_eq Q.isoClass : PrincipalBundle.isoClass _ = _)
  obtain ⟨β⟩ := PrincipalBundle.isoClass_eq_iff.mp
    (Quot.out_eq R.isoClass : PrincipalBundle.isoClass _ = _)
  exact PrincipalBundle.isoClass_eq_iff.mpr ⟨(PrincipalBundle.exists_unionIso
    ((PrincipalBundle.unionInl Q R).comp α.toMap)
    ((PrincipalBundle.unionInr Q R).comp β.toMap)).choose⟩

/-- Choices on the parts combine to a choice on the union. -/
def unionChoice {Q : PrincipalBundle G X.carrier} {R : PrincipalBundle G Y.carrier}
    (tQ : Q.LineChoice 2 X.orientation) (tR : R.LineChoice 2 Y.orientation) :
    (Q.union R : PrincipalBundle G (X.disjointUnion Y).carrier).LineChoice 2
      (X.disjointUnion Y).orientation where
  label := Sum.elim tQ.label tR.label
  isLabelling g := by rintro (q | r); exacts [tQ.isLabelling g q, tR.isLabelling g r]
  cycle := pushChain inlMap 2 tQ.cycle + pushChain inrMap 2 tR.cycle
  isFundamentalCycle := tQ.isFundamentalCycle.union tR.isFundamentalCycle

/-- Choices on the parts come from a choice on any bundle made of the parts. -/
theorem exists_union_choice {P : PrincipalBundle G (X.disjointUnion Y).carrier}
    {Q : PrincipalBundle G X.carrier} {R : PrincipalBundle G Y.carrier} (iQ : Q.Map P Sum.inl)
    (iR : R.Map P Sum.inr) (tQ : Q.LineChoice 2 X.orientation)
    (tR : R.LineChoice 2 Y.orientation) :
    ∃ t : P.LineChoice 2 (X.disjointUnion Y).orientation,
      (∀ q, t.label (iQ q) = tQ.label q) ∧ (∀ r, t.label (iR r) = tR.label r) ∧
      t.cycle = pushChain ⟨Sum.inl, continuous_inl⟩ 2 tQ.cycle +
        pushChain ⟨Sum.inr, continuous_inr⟩ 2 tR.cycle := by
  obtain ⟨φ, hl, hr⟩ := PrincipalBundle.exists_unionIso iQ iR
  refine ⟨(unionChoice tQ tR).comap φ.symm, fun q ↦ ?_, fun r ↦ ?_, rfl⟩
  · exact (congrArg (Sum.elim tQ.label tR.label)
      ((congrArg φ.symm (hl q).symm).trans (φ.toHomeomorph.symm_apply_apply _))).trans rfl
  · exact (congrArg (Sum.elim tQ.label tR.label)
      ((congrArg φ.symm (hr r).symm).trans (φ.toHomeomorph.symm_apply_apply _))).trans rfl

/-- Transition factors between combined choices are products. -/
theorem transitionFactor_unionChoice (f : CircleCochain G 3) {Q : PrincipalBundle G X.carrier}
    {R : PrincipalBundle G Y.carrier} (tQ tQ' : Q.LineChoice 2 X.orientation)
    (tR tR' : R.LineChoice 2 Y.orientation) (a : singularChains X.carrier 3)
    (b : singularChains Y.carrier 3) :
    PrincipalBundle.transitionFactor
        (Q.union R : PrincipalBundle G (X.disjointUnion Y).carrier) f (unionChoice tQ tR)
        (unionChoice tQ' tR') (pushChain inlMap 3 a + pushChain inrMap 3 b) =
      Q.transitionFactor f tQ tQ' a * R.transitionFactor f tR tR' b := by
  have hψ := (unionChoice tQ tR).isLabelling
  have hψ' := (unionChoice tQ' tR').isLabelling
  have e₁ : (Q.union R).pullbackEval f (unionChoice tQ tR).label
      (pushChain inlMap 3 a + pushChain inrMap 3 b) =
        Q.pullbackEval f tQ.label a + R.pullbackEval f tR.label b :=
    (map_add _ _ _).trans (congrArg₂ (· + ·)
      (PrincipalBundle.pullbackEval_pushChain (P := Q.union R) (i := Sum.inl) continuous_inl
        (fun _ ↦ rfl) hψ a)
      (PrincipalBundle.pullbackEval_pushChain (P := Q.union R) (i := Sum.inr) continuous_inr
        (fun _ ↦ rfl) hψ b))
  have e₂ : evalChain ((Q.union R).labellingPrism f (unionChoice tQ tR).label
      (unionChoice tQ' tR').label) (unionChoice tQ' tR').cycle =
        evalChain (Q.labellingPrism f tQ.label tQ'.label) tQ'.cycle +
          evalChain (R.labellingPrism f tR.label tR'.label) tR'.cycle :=
    (map_add _ _ _).trans (congrArg₂ (· + ·)
      (PrincipalBundle.labellingPrism_pushChain (P := Q.union R) (i := Sum.inl) continuous_inl
        (fun _ ↦ rfl) f hψ hψ' _)
      (PrincipalBundle.labellingPrism_pushChain (P := Q.union R) (i := Sum.inr) continuous_inr
        (fun _ ↦ rfl) f hψ hψ' _))
  show ((Additive.toMul (_ + _) : Circle) : ℂ) = _
  rw [e₁, e₂]
  simp only [PrincipalBundle.transitionFactor]
  rw [← Circle.coe_mul, ← toMul_add]
  congr 2
  abel

private theorem transitionFactor_self {Z : ClosedOrientedManifold 2} {f : CircleCochain G 3}
    (hf : IsCircleCocycle f) {P : PrincipalBundle G Z.carrier}
    (t : P.LineChoice 2 Z.orientation) : P.transitionFactor f t t 0 = 1 := by
  obtain ⟨s, hs⟩ := PrincipalBundle.exists_apply_eq_one hf t
  simpa [hs] using (s.2 t t 0 (by simp)).symm

variable [Finite G] {f : CircleCochain G 3}

/-- The product of states is the state that has the products of their values. -/
theorem isProductState_productState (v : (twistedStateSpace X.orientation f).1)
    (w : (twistedStateSpace Y.orientation f).1) : IsProductState f v w (productState v w) := by
  intro P Q R iQ iR t tQ tR hl hr hc
  obtain ⟨φ, hφ⟩ := PrincipalBundle.exists_iso_comapEmbedding P inlMap IsOpenEmbedding.inl iQ
    iQ.continuous' iQ.map_smul' iQ.proj_apply'
  obtain ⟨ψ, hψ⟩ := PrincipalBundle.exists_iso_comapEmbedding P inrMap IsOpenEmbedding.inr iR
    iR.continuous' iR.map_smul' iR.proj_apply'
  have eQ : tQ = (leftChoice t).comap φ := PrincipalBundle.LineChoice.ext'
    (funext fun q ↦ (hl q).symm.trans (congrArg t.label (hφ q).symm))
    (((congrArg (fun c ↦ leftPart c) hc).trans (leftPart_add _ _)).symm)
  have eR : tR = (rightChoice t).comap ψ := PrincipalBundle.LineChoice.ext'
    (funext fun r ↦ (hr r).symm.trans (congrArg t.label (hψ r).symm))
    (((congrArg (fun c ↦ rightPart c) hc).trans (rightPart_add _ _)).symm)
  rw [eQ, eR, productState_apply]
  exact (congrArg₂ (· * ·) (state_apply_comap v φ _) (state_apply_comap w ψ _)).symm

/-- A state of a disjoint union as a state of the first part, a bundle and choice over the second
being fixed. -/
private def leftSlice (hf : IsCircleCocycle f)
    (u : (twistedStateSpace (X.disjointUnion Y).orientation f).1)
    (R : PrincipalBundle G Y.carrier) (tR : R.LineChoice 2 Y.orientation) :
    (twistedStateSpace X.orientation f).1 :=
  (stateSpaceEquivInvariantSections X.orientation f).symm
    ⟨fun Q tQ ↦ u.1 _ ⟨Q.union R, rfl⟩ (unionChoice tQ tR), fun Q t t' a ha ↦ by
      refine (state_line_mem u _ (unionChoice t tR) (unionChoice t' tR)
        (pushChain inlMap 3 a + pushChain inrMap 3 0) ?_).trans (congrArg (· * _) ?_)
      · show pushChain inlMap 2 t'.cycle + pushChain inrMap 2 tR.cycle =
          pushChain inlMap 2 t.cycle + pushChain inrMap 2 tR.cycle +
            singularBoundary _ 2 (pushChain inlMap 3 a + pushChain inrMap 3 0)
        rw [ha, map_zero, add_zero, ← pushChain_singularBoundary, map_add]
        abel
      · rw [transitionFactor_unionChoice, transitionFactor_self hf, mul_one],
    fun Q Q' φ ↦ Subtype.ext (funext fun t ↦ by
      obtain ⟨χ, hl, hr⟩ := PrincipalBundle.exists_unionIso (P := Q'.union R) (Q := Q)
        ((PrincipalBundle.unionInl Q' R).comp φ.toMap) (PrincipalBundle.unionInr Q' R)
      show u.1 _ ⟨Q.union R, rfl⟩ (unionChoice (t.comap φ) tR) = _
      refine (congrArg (u.1 _ ⟨Q.union R, rfl⟩) ?_).trans
        (state_apply_comap u χ (unionChoice t tR))
      refine PrincipalBundle.LineChoice.ext' (funext ?_) rfl
      rintro (q | r)
      exacts [congrArg (unionChoice t tR).label (hl q).symm,
        congrArg (unionChoice t tR).label (hr r).symm])⟩

/-- A state of a disjoint union as a state of the second part, a bundle and choice over the first
being fixed. -/
private def rightSlice (hf : IsCircleCocycle f)
    (u : (twistedStateSpace (X.disjointUnion Y).orientation f).1)
    (Q : PrincipalBundle G X.carrier) (tQ : Q.LineChoice 2 X.orientation) :
    (twistedStateSpace Y.orientation f).1 :=
  (stateSpaceEquivInvariantSections Y.orientation f).symm
    ⟨fun R tR ↦ u.1 _ ⟨Q.union R, rfl⟩ (unionChoice tQ tR), fun R t t' b hb ↦ by
      refine (state_line_mem u _ (unionChoice tQ t) (unionChoice tQ t')
        (pushChain inlMap 3 0 + pushChain inrMap 3 b) ?_).trans (congrArg (· * _) ?_)
      · show pushChain inlMap 2 tQ.cycle + pushChain inrMap 2 t'.cycle =
          pushChain inlMap 2 tQ.cycle + pushChain inrMap 2 t.cycle +
            singularBoundary _ 2 (pushChain inlMap 3 0 + pushChain inrMap 3 b)
        rw [hb, map_zero, zero_add, ← pushChain_singularBoundary, map_add]
        abel
      · rw [transitionFactor_unionChoice, transitionFactor_self hf, one_mul],
    fun R R' φ ↦ Subtype.ext (funext fun t ↦ by
      obtain ⟨χ, hl, hr⟩ := PrincipalBundle.exists_unionIso (P := Q.union R') (R := R)
        (PrincipalBundle.unionInl Q R') ((PrincipalBundle.unionInr Q R').comp φ.toMap)
      show u.1 _ ⟨Q.union R, rfl⟩ (unionChoice tQ (t.comap φ)) = _
      refine (congrArg (u.1 _ ⟨Q.union R, rfl⟩) ?_).trans
        (state_apply_comap u χ (unionChoice tQ t))
      refine PrincipalBundle.LineChoice.ext' (funext ?_) rfl
      rintro (q | r)
      exacts [congrArg (unionChoice tQ t).label (hl q).symm,
        congrArg (unionChoice tQ t).label (hr r).symm])⟩

/-- A choice at the representative of a class. -/
private def classChoice {Z : ClosedOrientedManifold 2} (q : IsoClasses G Z.carrier) :
    (Quot.out q : PrincipalBundle G Z.carrier).LineChoice 2 Z.orientation :=
  (PrincipalBundle.nonempty_lineChoice _ _).some

/-- The values of a state at the representatives of the classes. -/
private def classValue {Z : ClosedOrientedManifold 2} :
    (twistedStateSpace Z.orientation f).1 →ₗ[ℂ] IsoClasses G Z.carrier → ℂ where
  toFun v q := v.1 _ ⟨(Quot.out q : PrincipalBundle G Z.carrier), rfl⟩ (classChoice q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a state of a disjoint union at pairs of representatives. -/
private def pairValue : (twistedStateSpace (X.disjointUnion Y).orientation f).1 →ₗ[ℂ]
    IsoClasses G X.carrier → IsoClasses G Y.carrier → ℂ where
  toFun u q r := u.1 _ ⟨(Quot.out q : PrincipalBundle G X.carrier).union
    (Quot.out r : PrincipalBundle G Y.carrier), rfl⟩ (unionChoice (classChoice q) (classChoice r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pairValue_productState (v : (twistedStateSpace X.orientation f).1)
    (w : (twistedStateSpace Y.orientation f).1) (q : IsoClasses G X.carrier)
    (r : IsoClasses G Y.carrier) :
    pairValue (productState v w) q r = classValue v q * classValue w r :=
  isProductState_productState v w _ _ _ (PrincipalBundle.unionInl _ _)
    (PrincipalBundle.unionInr _ _) _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

private theorem classValue_injective {Z : ClosedOrientedManifold 2}
    {v v' : (twistedStateSpace Z.orientation f).1} (h : classValue v = classValue v') :
    v = v' := by
  refine state_ext_isoClass fun P t ↦ ?_
  obtain ⟨φ⟩ := PrincipalBundle.isoClass_eq_iff.mp
    (Quot.out_eq P.isoClass : PrincipalBundle.isoClass _ = _).symm
  refine congrArg (fun s ↦ s.1 t) (PrincipalBundle.transgressionLine_ext
    (s := ⟨_, state_line_mem v P⟩) (s' := ⟨_, state_line_mem v' P⟩)
    ((classChoice P.isoClass).comap φ) ?_)
  exact ((state_apply_comap v φ _).trans (congrFun h _)).trans (state_apply_comap v' φ _).symm

private theorem pairValue_injective {u u' : (twistedStateSpace (X.disjointUnion Y).orientation f).1}
    (h : pairValue u = pairValue u') : u = u' := by
  refine state_ext_isoClass fun P t ↦ ?_
  obtain ⟨⟨q, r⟩, hqr⟩ := isoClassesUnionEquiv.surjective P.isoClass
  obtain ⟨φ⟩ := PrincipalBundle.isoClass_eq_iff.mp hqr.symm
  refine congrArg (fun s ↦ s.1 t) (PrincipalBundle.transgressionLine_ext
    (s := ⟨_, state_line_mem u P⟩) (s' := ⟨_, state_line_mem u' P⟩)
    ((unionChoice (classChoice q) (classChoice r)).comap φ) ?_)
  exact ((state_apply_comap u φ _).trans (congrFun (congrFun h q) r)).trans
    (state_apply_comap u' φ _).symm

private theorem exists_unitState {Z : ClosedOrientedManifold 2} (q : IsoClasses G Z.carrier) :
    ∃ δ : (twistedStateSpace Z.orientation f).1, (∀ q', q' ≠ q → classValue δ q' = 0) ∧
      ∀ v : (twistedStateSpace Z.orientation f).1,
        classValue v q * classValue δ q = classValue v q := by
  classical
  by_cases h : ∃ v : (twistedStateSpace Z.orientation f).1, classValue v q ≠ 0
  · obtain ⟨v₀, hv₀⟩ := h
    let δ : (twistedStateSpace Z.orientation f).1 :=
      ⟨Pi.single q ((classValue v₀ q)⁻¹ • v₀.1 q), fun q' _ ↦ by
        by_cases hq : q' = q
        · subst hq
          rw [Pi.single_eq_same]
          exact Submodule.smul_mem _ _ (v₀.2 q' trivial)
        · rw [Pi.single_eq_of_ne hq]
          exact zero_mem _⟩
    have e : ∀ (v : (twistedStateSpace Z.orientation f).1) (q' : IsoClasses G Z.carrier),
        classValue v q' = v.1 q' ⟨Quot.out q', Quot.out_eq q'⟩ (classChoice q') := fun v q' ↦
      congrFun (apply_isoClass v.1 (Quot.out_eq q')) _
    refine ⟨δ, fun q' hq ↦ (e δ q').trans ?_, fun v ↦ ?_⟩
    · simp [δ, Pi.single_eq_of_ne hq]
    · have hδ : classValue δ q = 1 := (e δ q).trans <| by
        simp only [δ, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, ← e v₀ q]
        exact inv_mul_cancel₀ hv₀
      rw [hδ, mul_one]
  · exact ⟨0, fun q' _ ↦ rfl, fun v ↦ by simp [not_not.mp (not_exists.mp h v)]⟩

/-- The product of states as a linear map on the tensor product. -/
private def productStateLift : (twistedStateSpace X.orientation f).1 ⊗[ℂ]
    (twistedStateSpace Y.orientation f).1 →ₗ[ℂ]
      (twistedStateSpace (X.disjointUnion Y).orientation f).1 :=
  TensorProduct.lift (LinearMap.mk₂ ℂ productState
    (fun _ _ _ ↦ state_ext_isoClass fun _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ state_ext_isoClass fun _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ state_ext_isoClass fun _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ state_ext_isoClass fun _ _ ↦ mul_left_comm _ _ _))

private theorem productStateLift_tmul (v : (twistedStateSpace X.orientation f).1)
    (w : (twistedStateSpace Y.orientation f).1) :
    productStateLift (v ⊗ₜ[ℂ] w) = productState v w :=
  rfl

open scoped Classical in
private theorem bijective_of_values {ι κ V W U : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {a : V →ₗ[ℂ] ι → ℂ} {b : W →ₗ[ℂ] κ → ℂ} {c : U →ₗ[ℂ] ι → κ → ℂ} {μ : V ⊗[ℂ] W →ₗ[ℂ] U}
    (hμ : ∀ v w q r, c (μ (v ⊗ₜ w)) q r = a v q * b w r) (ha : Function.Injective a)
    (hb : Function.Injective b) (hc : Function.Injective c) {δ : ι → V} {ε : κ → W}
    (hδ : ∀ q q', q' ≠ q → a (δ q) q' = 0) (hδ' : ∀ q v, a v q * a (δ q) q = a v q)
    (hε : ∀ r r', r' ≠ r → b (ε r) r' = 0) (hε' : ∀ r w, b w r * b (ε r) r = b w r)
    (hu : ∀ u q r, c u q r * (a (δ q) q * b (ε r) r) = c u q r) : Function.Bijective μ := by
  have hv : ∀ v, ∑ q, a v q • δ q = v := fun v ↦ ha <| funext fun q ↦ by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q (fun q' _ h ↦ by rw [hδ q' q h.symm, mul_zero]) (by simp), hδ']
  have hw : ∀ w, ∑ r, b w r • ε r = w := fun w ↦ hb <| funext fun r ↦ by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r (fun r' _ h ↦ by rw [hε r' r h.symm, mul_zero]) (by simp), hε']
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun u ↦ ?_⟩
  · have key : ∀ y, y = ∑ q, ∑ r, c (μ y) q r • (δ q ⊗ₜ[ℂ] ε r) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        conv_lhs => rw [← hv v, ← hw w]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, hμ]
        exact Finset.sum_comm
      | add y z hy hz =>
        conv_lhs => rw [hy, hz]
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [key x, hx]
    simp
  · refine ⟨∑ q, ∑ r, c u q r • (δ q ⊗ₜ[ℂ] ε r), hc (funext fun q ↦ funext fun r ↦ ?_)⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμ]
    rw [Finset.sum_eq_single q
      (fun q' _ h ↦ Finset.sum_eq_zero fun r' _ ↦ by rw [hδ q' q h.symm, zero_mul, mul_zero])
      (by simp), Finset.sum_eq_single r (fun r' _ h ↦ by rw [hε r' r h.symm, mul_zero, mul_zero])
      (by simp), hu]

private theorem bijective_productStateLift (hf : IsCircleCocycle f) :
    Function.Bijective (productStateLift (X := X) (Y := Y) (f := f)) := by
  have := (finite_isoClasses_and_aut (G := G) (X := X.carrier) (EuclideanSpace ℝ (Fin 2))).1
  have := (finite_isoClasses_and_aut (G := G) (X := Y.carrier) (EuclideanSpace ℝ (Fin 2))).1
  let _ := Fintype.ofFinite (IsoClasses G X.carrier)
  let _ := Fintype.ofFinite (IsoClasses G Y.carrier)
  choose δ hδ hδ' using fun q : IsoClasses G X.carrier ↦ exists_unitState (f := f) q
  choose ε hε hε' using fun r : IsoClasses G Y.carrier ↦ exists_unitState (f := f) r
  refine bijective_of_values (c := pairValue) (fun v w q r ↦ pairValue_productState v w q r)
    (fun _ _ h ↦ classValue_injective h) (fun _ _ h ↦ classValue_injective h)
    (fun _ _ h ↦ pairValue_injective h) hδ hδ' hε hε' fun u q r ↦ ?_
  exact (mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) (hδ' q (leftSlice hf u (Quot.out r) (classChoice r)))).trans
      (hε' r (rightSlice hf u (Quot.out q) (classChoice q))))

/-- The product of states identifies the tensor product of the spaces of the parts with the space
of the disjoint union. -/
def productStateEquiv (hf : IsCircleCocycle f) (X Y : ClosedOrientedManifold 2) :
    (twistedStateSpace X.orientation f).1 ⊗[ℂ] (twistedStateSpace Y.orientation f).1 ≃ₗ[ℂ]
      (twistedStateSpace (X.disjointUnion Y).orientation f).1 :=
  LinearEquiv.ofBijective productStateLift (bijective_productStateLift hf)

/-- The identification sends a pure tensor to the product of the states. -/
theorem productStateEquiv_tmul (hf : IsCircleCocycle f) (v : (twistedStateSpace X.orientation f).1)
    (w : (twistedStateSpace Y.orientation f).1) :
    productStateEquiv hf X Y (v ⊗ₜ[ℂ] w) = productState v w :=
  productStateLift_tmul v w

private theorem line_form_eq {Z : ClosedOrientedManifold 2}
    (u u' : (twistedStateSpace Z.orientation f).1) (q : IsoClasses G Z.carrier)
    (P : PrincipalBundle G Z.carrier) (hP : P.isoClass = q)
    (t : P.LineChoice 2 Z.orientation) :
    (q.line Z.orientation f).2 (u.1 q) (u'.1 q) =
      starRingEnd ℂ (u.1 _ ⟨P, rfl⟩ t) * u'.1 _ ⟨P, rfl⟩ t := by
  obtain ⟨φ⟩ := PrincipalBundle.isoClass_eq_iff.mp
    (hP.trans (Quot.out_eq q : PrincipalBundle.isoClass _ = _).symm)
  rw [IsoClasses.line_form_apply, ← apply_isoClass u.1 (Quot.out_eq q),
    ← apply_isoClass u'.1 (Quot.out_eq q), ← state_apply_comap u φ.symm t,
    ← state_apply_comap u' φ.symm t]
  exact PrincipalBundle.transgressionLine_form_apply
    (fun _ _ h h' ↦ IsFundamentalCycle.exists_eq_add_boundary (m := 1) h h') (t.comap φ.symm)
    ⟨_, state_line_mem u _⟩ ⟨_, state_line_mem u' _⟩

private theorem form_eq_sum {Z : ClosedOrientedManifold 2} {ι : Type*} [Fintype ι]
    (e : ι ≃ IsoClasses G Z.carrier) (P : ι → PrincipalBundle G Z.carrier)
    (hP : ∀ i, (P i).isoClass = e i) (t : ∀ i, (P i).LineChoice 2 Z.orientation)
    (u u' : (twistedStateSpace Z.orientation f).1) :
    (twistedStateSpace Z.orientation f).2 u.1 u'.1 = ∑ i, ((e i).mass : ℂ) *
      (starRingEnd ℂ (u.1 _ ⟨P i, rfl⟩ (t i)) * u'.1 _ ⟨P i, rfl⟩ (t i)) := by
  have := Finite.of_equiv _ e
  rw [twistedStateSpace_form_apply, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (line_form_eq u u' _ _ (hP i) (t i))

/-- The product of states multiplies inner products. -/
theorem productState_form
    (v v' : (twistedStateSpace X.orientation f).1) (w w' : (twistedStateSpace Y.orientation f).1) :
    (twistedStateSpace (X.disjointUnion Y).orientation f).2 (productState v w).1
        (productState v' w').1 =
      (twistedStateSpace X.orientation f).2 v.1 v'.1 *
        (twistedStateSpace Y.orientation f).2 w.1 w'.1 := by
  have := (finite_isoClasses_and_aut (G := G) (X := X.carrier) (EuclideanSpace ℝ (Fin 2))).1
  have := (finite_isoClasses_and_aut (G := G) (X := Y.carrier) (EuclideanSpace ℝ (Fin 2))).1
  let _ := Fintype.ofFinite (IsoClasses G X.carrier)
  let _ := Fintype.ofFinite (IsoClasses G Y.carrier)
  refine (form_eq_sum isoClassesUnionEquiv
    (fun p : IsoClasses G X.carrier × IsoClasses G Y.carrier ↦
      (Quot.out p.1 : PrincipalBundle G X.carrier).union
        (Quot.out p.2 : PrincipalBundle G Y.carrier))
    (fun _ ↦ rfl)
    (fun p : IsoClasses G X.carrier × IsoClasses G Y.carrier ↦
      unionChoice (classChoice p.1) (classChoice p.2)) _ _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    (form_eq_sum (Equiv.refl _) _ (fun q ↦ Quot.out_eq q) classChoice v v')
    (form_eq_sum (Equiv.refl _) _ (fun r ↦ Quot.out_eq r) classChoice w w')).symm
  refine (Fintype.sum_prod_type _).trans (Eq.trans ?_ (Finset.sum_mul_sum _ _ _ _).symm)
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hm : (isoClassesUnionEquiv (q, r)).mass = q.mass * r.mass :=
    (mass_of_parts (PrincipalBundle.unionInl _ _) (PrincipalBundle.unionInr _ _)).trans
      (congrArg₂ (fun a b ↦ IsoClasses.mass a * IsoClasses.mass b) (Quot.out_eq q) (Quot.out_eq r))
  refine (congrArg₂ (· * ·) ((congrArg (Rat.cast : ℚ → ℂ) hm).trans (Rat.cast_mul q.mass r.mass))
    (congrArg₂ (fun a b ↦ starRingEnd ℂ a * b) (pairValue_productState v w q r)
      (pairValue_productState v' w' q r))).trans ?_
  simp only [map_mul, Equiv.refl_apply]
  exact (congrArg _ (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

end FiniteGauge

end Canon

end
