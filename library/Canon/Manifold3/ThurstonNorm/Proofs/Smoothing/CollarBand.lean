/-
Smoothing an embedded product near the boundary of a three-manifold.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Topology.CircleCollapse
import Canon.Lemmas.Topology.CollarRetraction
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.BoundaryCurves
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# Smoothing an embedded product near the boundary

An open embedding `e : F × ℝ → N` of the product of a compact surface with the line into a compact
three-manifold carries `∂F × ℝ` to `∂N`.  Pushing it off the boundary along collars and moving the
collar by an isotopy of `∂N` makes it a local diffeomorphism near `∂F × [-1, 1]`, and the collapse
around the circle changes by a homotopy only, as does the middle level, whose boundary stays in
`∂N`.

## Main results

* `Manifold3.mem_boundary_iff_of_prodLine`
* `Manifold3.exists_regular_near_boundary`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {N F : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- An open embedding of the product of a surface with the line into a three-manifold carries
exactly the boundary of the surface times the line into the boundary. -/
theorem mem_boundary_iff_of_prodLine {e : F × ℝ → N} (he : IsOpenEmbedding e) (p : F × ℝ) :
    e p ∈ (𝓡∂ 3).boundary N ↔ p.1 ∈ (𝓡∂ 2).boundary F := by
  set φ := chartAt (EuclideanHalfSpace 2) p.1
  have hφ : p.1 ∈ φ.source := mem_chart_source _ _
  rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary,
    Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding he,
    Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (Canon.prodLineChart φ) (x := p)
      (by simp [hφ]),
    Canon.mem_manifoldBoundary_halfSpace_iff, Canon.prodLineChart_apply_zero,
    Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hφ,
    Canon.mem_manifoldBoundary_halfSpace_iff]

/-- A family of bijections of a compact space, applied in each fibre of a product by a parameter
read off the other factor, is a homeomorphism of the product. -/
theorem exists_homeomorph_fibrewise {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {H : unitInterval → B → B}
    (hH : Continuous fun p : unitInterval × B => H p.1 p.2)
    (hb : ∀ s, Bijective (H s)) {μ : Y → unitInterval} (hμ : Continuous μ) :
    ∃ f : Y × B ≃ₜ Y × B, ∀ p, f p = (p.1, H (μ p.1) p.2) := by
  let E : unitInterval × B ≃ unitInterval × B := Equiv.ofBijective (fun p => (p.1, H p.1 p.2))
    ⟨fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext h1 ((hb q.1).1 ((congrArg (fun s => H s p.2) h1).symm.trans h2)),
      fun p => ⟨(p.1, ((hb p.1).2 p.2).choose),
        Prod.ext rfl ((hb p.1).2 p.2).choose_spec⟩⟩
  let Hh : unitInterval × B ≃ₜ unitInterval × B :=
    (show Continuous E from continuous_fst.prodMk hH).homeoOfEquivCompactToT2
  have hHh : ∀ p, Hh p = (p.1, H p.1 p.2) := fun p => rfl
  have hfst : ∀ p, (Hh.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Hh.apply_symm_apply p, hHh]
  refine ⟨{ toFun := fun p => (p.1, (Hh (μ p.1, p.2)).2)
            invFun := fun p => (p.1, (Hh.symm (μ p.1, p.2)).2)
            left_inv := fun p => Prod.ext rfl ?_
            right_inv := fun p => Prod.ext rfl ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun p => Prod.ext rfl rfl⟩
  · show (Hh.symm (μ p.1, (Hh (μ p.1, p.2)).2)).2 = p.2
    rw [show (μ p.1, (Hh (μ p.1, p.2)).2) = Hh (μ p.1, p.2) from Prod.ext rfl rfl,
      Hh.symm_apply_apply]
  · show (Hh (μ p.1, (Hh.symm (μ p.1, p.2)).2)).2 = p.2
    rw [show (μ p.1, (Hh.symm (μ p.1, p.2)).2) = Hh.symm (μ p.1, p.2) from
      Prod.ext (hfst (μ p.1, p.2)).symm rfl, Hh.apply_symm_apply]

/-- An isotopy of the bottom of a collar gives an isotopy of the space that is the end of that
isotopy in the unit collar. -/
theorem exists_isotopicToId_collarShift {X B : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] {c : EuclideanHalfSpace 1 × B → X}
    (hc : IsOpenEmbedding c) {H : unitInterval → B → B}
    (hH : Continuous fun p : unitInterval × B => H p.1 p.2)
    (hb : ∀ s, Bijective (H s)) (h0 : ∀ y, H 0 y = y) :
    ∃ G : X ≃ₜ X, Canon.IsIsotopicToIdRel ∅ G ∧
      ∀ r b, Manifold.halfLineCoord r ≤ 1 → G (c (r, b)) = c (r, H 1 b) := by
  let κ : EuclideanHalfSpace 1 → unitInterval := fun r =>
    Set.projIcc 0 1 zero_le_one (2 - Manifold.halfLineCoord r)
  have hκ : Continuous κ :=
    continuous_projIcc.comp (continuous_const.sub Manifold.continuous_halfLineCoord)
  have hκ2 : ∀ r, 2 ≤ Manifold.halfLineCoord r → κ r = 0 := fun r hr =>
    Set.projIcc_of_le_left zero_le_one (sub_nonpos.2 hr)
  have hκ1 : ∀ r, Manifold.halfLineCoord r ≤ 1 → κ r = 1 := fun r hr =>
    Set.projIcc_of_right_le zero_le_one (le_sub_comm.1 (hr.trans (by norm_num)))
  obtain ⟨f, hf⟩ := exists_homeomorph_fibrewise hH hb hκ
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_fibrewise hH hb
    (show Continuous fun p : unitInterval × EuclideanHalfSpace 1 => p.1 * κ p.2 by fun_prop)
  let A := Homeomorph.prodAssoc unitInterval (EuclideanHalfSpace 1) B
  have hiso : Canon.IsIsotopicToIdRel {p : EuclideanHalfSpace 1 × B |
      2 ≤ Manifold.halfLineCoord p.1} f := by
    have happ : ∀ s r b, (A.symm.trans (Φ.trans A)) (s, r, b) = (s, r, H (s * κ r) b) :=
      fun s r b => congrArg A (hΦ ((s, r), b))
    refine ⟨A.symm.trans (Φ.trans A), fun ⟨s, r, b⟩ => by rw [happ], fun ⟨r, b⟩ => ?_,
      fun ⟨r, b⟩ => ?_, fun s ⟨r, b⟩ hr => ?_⟩
    · rw [happ, zero_mul, h0]
    · rw [happ, one_mul, hf]
    · rw [happ, hκ2 r hr, mul_zero, h0]
  obtain ⟨G, hG, hGc, -⟩ := hiso.exists_extend hc
    (D := (Manifold.halfLineMk '' Icc 0 2) ×ˢ univ)
    ((isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ) fun p hp => by
      by_contra h
      exact hp ⟨⟨Manifold.halfLineCoord p.1,
        ⟨Manifold.halfLineCoord_nonneg _, (not_le.1 h).le⟩, Manifold.halfLineMk_coord _⟩, trivial⟩
  refine ⟨G, hG.mono (empty_subset _), fun r b hr => ?_⟩
  rw [hGc, hf, hκ1 r hr]

/-- Moving an embedded product by an isotopy changes its collapse by a homotopy. -/
theorem homotopic_collapseCircle_of_isotopicToId {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Type*} [TopologicalSpace S] [CompactSpace S] {σ : ℝ → ℝ} (hσ : IsSaturatingProfile σ)
    {e : S × ℝ → X} (he : IsOpenEmbedding e) {A : Set X} {G : X ≃ₜ X}
    (hG : Canon.IsIsotopicToIdRel A G) :
    ContinuousMap.Homotopic ⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩
      ⟨collapseCircle σ (G ∘ e),
        continuous_collapseCircle hσ (G.isOpenEmbedding.comp he)⟩ := by
  obtain ⟨K, -, -⟩ := hG.symm.exists_homotopy
  have h := (ContinuousMap.Homotopic.refl
    (⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩ : C(X, Circle))).comp ⟨K⟩
  refine (Eq.mp ?_ h)
  congr 1
  exact ContinuousMap.ext fun y =>
    (congrFun (collapseCircle_comp_homeomorph σ G he.injective) y).symm

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  [T2Space F] [CompactSpace F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An embedded product is, up to a homotopy of its collapse, a local diffeomorphism near the
boundary band. The new product lies over the old one by a map of the three-manifold to itself
that fixes the boundary off the old product. -/
theorem exists_regular_near_boundary {σ : ℝ → ℝ} (hσ : IsSaturatingProfile σ) {e : F × ℝ → N}
    (he : IsOpenEmbedding e) :
    ∃ (e₂ : F × ℝ → N) (he₂ : IsOpenEmbedding e₂) (O : Set F),
      IsOpen O ∧ (𝓡∂ 2).boundary F ⊆ O ∧
      (∀ x ∈ O, ∀ t ∈ Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e₂ (x, t)) ∧
      (∃ Q : C(N, N), Q ⁻¹' range e = range e₂ ∧ (∀ x t, ∃ x', Q (e₂ (x, t)) = e (x', t)) ∧
        ∀ y ∈ (𝓡∂ 3).boundary N, y ∉ range e → Q y = y) ∧
      ContinuousMap.Homotopic ⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩
        ⟨collapseCircle σ e₂, continuous_collapseCircle hσ he₂⟩ ∧
      (∃ K : C(unitInterval × F, N), ∀ x, K (0, x) = e (x, 0) ∧ K (1, x) = e₂ (x, 0)) ∧
      ∃ L : C(unitInterval × (𝓡∂ 2).boundary F, N), ∀ x, L (0, x) = e (x, 0) ∧
        L (1, x) = e₂ (x, 0) ∧ ∀ s, L (s, x) ∈ (𝓡∂ 3).boundary N := by
  let BN := (𝓡∂ 3).boundary N
  let BF := (𝓡∂ 2).boundary F
  let csN : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BN :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 N
  let csF : ChartedSpace (EuclideanSpace ℝ (Fin 1)) BF :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 2) ∞ BN :=
    Manifold.BoundaryChart.isManifold_boundary 3 N
  have : IsManifold (𝓡 1) ∞ BF :=
    Manifold.BoundaryChart.isManifold_boundary 2 F
  have : CompactSpace BN := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := N) (n := ∞) (by simp)).isCompact
  have : CompactSpace BF := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)).isCompact
  by_contra hgoal
  obtain ⟨cN, hcN, hcNe, hcN0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  obtain ⟨cF, hcF, hcFe, hcF0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 1) (M := F)
  let e' : BF × ℝ → BN := fun q =>
    ⟨e (q.1.1, q.2), (mem_boundary_iff_of_prodLine he _).2 q.1.2⟩
  have he' : IsOpenEmbedding e' := by
    refine ⟨.of_comp (Continuous.subtype_mk (he.continuous.comp (by fun_prop)) _)
      continuous_subtype_val (he.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)),
      ?_⟩
    rw [show range e' = Subtype.val ⁻¹' range e from ext fun y => ⟨
      fun ⟨q, hq⟩ => ⟨(q.1.1, q.2), congrArg Subtype.val hq⟩, fun ⟨p, hp⟩ =>
        ⟨(⟨p.1, (mem_boundary_iff_of_prodLine he p).1 (hp ▸ y.2)⟩, p.2), Subtype.ext hp⟩⟩]
    exact he.isOpen_range.preimage continuous_subtype_val
  obtain ⟨e₁, he₁, hrange, hret, hprod⟩ := Manifold.exists_collarPush hcNe hcFe he e'
    (fun b t => by rw [hcF0, hcN0])
    (fun x t b h => ⟨⟨x, (mem_boundary_iff_of_prodLine he (x, t)).1 (by
      rw [h, hcN0]; exact b.2)⟩, (hcF0 ⟨x, _⟩).symm⟩)
  obtain ⟨Q, hQ, hQid⟩ := Manifold.exists_collarRetract_homotopy hcNe
  have h₁ : ContinuousMap.Homotopic ⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩
      ⟨collapseCircle σ e₁, continuous_collapseCircle hσ he₁⟩ := by
    refine Eq.mp ?_ ((ContinuousMap.Homotopic.refl
      (⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩ : C(N, Circle))).comp hQid)
    congr 1
    refine ContinuousMap.ext fun y => ?_
    show collapseCircle σ e (Q y) = collapseCircle σ e₁ y
    rw [hQ]
    by_cases hy : y ∈ range e₁
    · obtain ⟨⟨x, t⟩, rfl⟩ := hy
      rw [hret, collapseCircle_apply he.injective, collapseCircle_apply he₁.injective]
    · rw [collapseCircle_of_notMem hy, collapseCircle_of_notMem]
      exact fun h => hy (hrange.superset h)
  obtain ⟨H, hH, hHb, hH0, hHout, hHr⟩ := exists_isotopy_regular_band he' 1
  obtain ⟨G, hG, hGc⟩ := exists_isotopicToId_collarShift hcNe hH hHb hH0
  obtain ⟨KG, hKG, -⟩ := hG.exists_homotopy
  obtain ⟨QF, hQF, hQFid⟩ := Manifold.exists_collarRetract_homotopy hcFe
  -- the middle level: retracted, pushed and shifted
  obtain ⟨K⟩ : (⟨fun x => e (x, 0), he.continuous.comp (by fun_prop)⟩ : C(F, N)).Homotopic
      ⟨fun x => G (e₁ (x, 0)), G.continuous.comp (he₁.continuous.comp (by fun_prop))⟩ := by
    have hret' : Q.comp ⟨fun x => e₁ (x, 0), he₁.continuous.comp (by fun_prop)⟩ =
        (⟨fun x => e (x, 0), he.continuous.comp (by fun_prop)⟩ : C(F, N)).comp QF := by
      refine ContinuousMap.ext fun x => ?_
      show Q (e₁ (x, 0)) = e (QF x, 0)
      rw [hQ, hQF, hret]
    refine (((ContinuousMap.Homotopic.refl
      (⟨fun x => e (x, 0), he.continuous.comp (by fun_prop)⟩ : C(F, N))).comp hQFid).trans ?_)
    rw [← hret']
    exact (hQid.symm.comp (ContinuousMap.Homotopic.refl _)).trans
      ((ContinuousMap.Homotopic.comp (⟨KG⟩ : (ContinuousMap.id N).Homotopic (G : C(N, N))))
        (ContinuousMap.Homotopic.refl _))
  -- on the boundary the push changes nothing and the shift keeps to the boundary
  have he₁b : ∀ x : BF, e₁ (x, 0) = e (x, 0) := fun x => by
    conv_lhs => rw [← hcF0 x, hprod _ _ _ (by simp), hcN0]
  have hmoved : ∀ s, ∀ y ∈ BN, KG (s, y) ∈ BN := fun s y hy => by
    let g : N ≃ₜ N := (show Continuous (Equiv.ofBijective _ (hKG s)) from
      KG.continuous.comp (Continuous.prodMk_right s)).homeoOfEquivCompactToT2
    show g y ∈ (𝓡∂ 3).boundary N
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary g]
    exact mem_image_of_mem g (by rwa [Canon.manifoldBoundary_eq_boundary])
  refine hgoal ⟨G ∘ e₁, G.isOpenEmbedding.comp he₁,
    cF '' {p | Manifold.halfLineCoord p.1 < 1},
    hcFe.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const), fun x hx => ⟨(Manifold.halfLineMk 0, ⟨x, hx⟩), by
        simp, hcF0 _⟩, ?_, ⟨Q.comp (G.symm : C(N, N)), ?_, ?_, ?_⟩,
    h₁.trans (homotopic_collapseCircle_of_isotopicToId hσ he₁ hG),
    ⟨K.toContinuousMap, fun x => ⟨K.apply_zero x, K.apply_one x⟩⟩,
    ⟨⟨fun p => KG (p.1, e (p.2, 0)), KG.continuous.comp (continuous_fst.prodMk
      (he.continuous.comp (by fun_prop)))⟩, fun x => ⟨KG.apply_zero _,
        (KG.apply_one _).trans (congrArg G (he₁b x).symm),
        fun s => hmoved s _ ((mem_boundary_iff_of_prodLine he _).2 x.2)⟩⟩⟩
  rotate_left
  · show (Q ∘ G.symm) ⁻¹' range e = range (G ∘ e₁)
    rw [hQ, range_comp, hrange, preimage_comp, G.preimage_symm]
  · refine fun x t => ⟨Manifold.collarRetract cF x, ?_⟩
    show Q (G.symm (G (e₁ (x, t)))) = _
    rw [G.symm_apply_apply, hQ, hret]
  · intro y hy hye
    obtain ⟨b, rfl⟩ : ∃ b : BN, (b : N) = y := ⟨⟨y, hy⟩, rfl⟩
    have hb : b ∉ range e' := fun ⟨q, hq⟩ => hye ⟨_, congrArg Subtype.val hq⟩
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) ≤ 1 := by simp
    have hG0 : G (b : N) = b := by
      conv_lhs => rw [← hcN0 b, hGc _ _ h0, hHout 1 b hb, hcN0]
    show Q (G.symm b) = (b : N)
    conv_lhs => rw [← hG0, G.symm_apply_apply, hQ, ← hcN0 b,
      Manifold.collarRetract_of_le_one hcNe.injective b h0, hcN0]
  rintro _ ⟨⟨r, b⟩, hr, rfl⟩ t ht
  have hA : IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map cF id) ((r, b), t) :=
    (hcF (r, b)).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
  have hB : IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (fun q => cN (q.1.1, H 1 (e' (q.1.2, q.2)))) ((r, b), t) := by
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (Prod.map id (H 1 ∘ e')) (r, b, t) :=
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph r).prodMap
        (hHr (b, t) ⟨trivial, ht⟩)
    let A : ((EuclideanHalfSpace 1 × BF) × ℝ) ≃ₘ⟮((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ),
        (𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))⟯ EuclideanHalfSpace 1 × BF × ℝ :=
      { toEquiv := Equiv.prodAssoc _ _ _
        contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
        contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd) }
    exact ((A.isLocalDiffeomorph ((r, b), t)).comp (K := (𝓡∂ 1).prod (𝓡 2))
        (P := EuclideanHalfSpace 1 × BN) h1).comp (K := 𝓡∂ 3) (P := N) (hcN _)
  refine hA.of_comp_right (hB.congr_of_eventuallyEq ?_)
  have ho : IsOpen {q : (EuclideanHalfSpace 1 × BF) × ℝ | Manifold.halfLineCoord q.1.1 < 1} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_fst))
      continuous_const
  filter_upwards [ho.mem_nhds hr] with q hq
  show G (e₁ (cF (q.1.1, q.1.2), q.2)) = _
  rw [hprod _ _ _ hq.le, hGc _ _ hq.le]

end Manifold3
