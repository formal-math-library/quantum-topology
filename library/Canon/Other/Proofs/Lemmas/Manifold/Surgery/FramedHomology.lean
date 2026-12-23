import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CentralLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Manifold.HomologySphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The homology of surgery on a framed link in a simply connected manifold

The meridians generate every commutative image of the group of the complement and the longitudes
die in the surgery. So if maps of the complement to the circle wind along the longitudes by a
unimodular matrix, the surgery is an integral homology sphere.

## Main results

* `Canon.IsFramedSurgeryGluing.isIntegralHomologySphere_of_windings`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon

open SolidTorusCore

/-- The degree under a map to the circle of the loops at a point. -/
def windingHom {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (x : X) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  Circle.degreeEquiv.toMonoidHom.comp
    (FundamentalGroup.mapOfEq (⟨fun y => f y * (f x)⁻¹, f.continuous.mul continuous_const⟩ :
      C(X, Circle)) (mul_inv_cancel (f x)))

/-- The degree of a loop carried to the base point is that of the loop. -/
theorem windingHom_conj {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) {x a : X}
    (c : Path x a) (l : Path a a) {k : ℤ} (L : C(unitInterval, ℝ))
      (hL : ∀ s, Circle.exp (L s) = f (l s))
    (hd : L 1 - L 0 = 2 * Real.pi * k) :
    windingHom f x (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) =
      Multiplicative.ofAdd k := by
  simp only [windingHom, MonoidHom.comp_apply, mapOfEq_fromPath]
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = f x := ⟨_, Circle.exp_arg _⟩
  let Lc : C(unitInterval, ℝ) := Circle.isCoveringMap_exp.liftPath (f.comp c.toContinuousMap) b
    (by simp [hb])
  have hLc : ∀ s, Circle.exp (Lc s) = f (c s) := fun s =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ b _) s
  have hLc0 : Lc 0 = b := Circle.isCoveringMap_exp.liftPath_zero _ _ _
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hLc 1).trans ((congrArg f c.target).trans
    ((congrArg f l.source).symm.trans (hL 0).symm)))
  let P₁ : Path (0 : ℝ) (Lc 1 - b) :=
    ⟨⟨fun s => Lc s - b, Lc.continuous.sub continuous_const⟩, by simp [hLc0], rfl⟩
  let P₂ : Path (Lc 1 - b) (Lc 1 - b + 2 * Real.pi * k) :=
    ⟨⟨fun s => Lc 1 - b + (L s - L 0), by fun_prop⟩, by simp, by simp [hd]⟩
  let P₃ : Path (Lc 1 - b + 2 * Real.pi * k) (2 * Real.pi * k) :=
    ⟨⟨fun s => Lc (unitInterval.symm s) - b + 2 * Real.pi * k, by fun_prop⟩, by simp, by
      simp [hLc0]⟩
  have hk : Circle.exp (2 * Real.pi * k) = 1 := by
    rw [mul_comm, Circle.exp_int_mul_two_pi]
  refine Circle.degreeEquiv_of_lift ((P₁.trans P₂).trans P₃).toContinuousMap (fun s => ?_) ?_
  · show Circle.exp (((P₁.trans P₂).trans P₃) s) = _
    simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, ContinuousMap.coe_mk,
      Path.trans_apply]
    split_ifs <;> simp only [P₁, P₂, P₃, Path.coe_mk_mk, Path.symm_apply, Function.comp_apply,
      Circle.exp_sub, Circle.exp_add, hLc, hb, hk, mul_one, div_eq_mul_inv]
    rw [hL, hL, Path.target, Path.source]
    apply Circle.ext
    simp only [Circle.coe_mul, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  · show ((P₁.trans P₂).trans P₃) 1 - ((P₁.trans P₂).trans P₃) 0 = _
    simp

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The punctured plane times the circle is path connected. -/
theorem isPathConnected_puncturedTube :
    IsPathConnected ((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)) := by
  have hcircle : IsPathConnected (univ : Set Circle) := by
    rw [← (show Surjective Circle.exp from fun z => ⟨_, Circle.exp_arg z⟩).range_eq]
    exact isPathConnected_range Circle.exp.continuous
  exact hcircle.prod
    (isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; simp) 0)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The open part of the closed unit tube of an open tube is open. -/
theorem isOpen_closedUnitTube_openPart {f : Circle × ℂ → M} (hf : IsOpenEmbedding f) :
    IsOpen (closedUnitTube f '' SolidTorus.openPart) := by
  have e : closedUnitTube f '' SolidTorus.openPart = f '' (univ ×ˢ ball 0 1) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1), rfl⟩
  rw [e]
  exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)

/-- The complement of the components of a framed link in a connected manifold is path
connected. -/
theorem IsFramedLinkTubes.isPathConnected_compl_cores [T2Space M] [ConnectedSpace M]
    (h : IsFramedLinkTubes o τ) {w : M} (hw : w ∈ (⋃ i, coreCircle (τ i))ᶜ) :
    IsPathConnected (⋃ i, coreCircle (τ i))ᶜ := by
  classical
  have := h.finite
  have hU : IsOpen (⋃ i, coreCircle (τ i))ᶜ :=
    (isCompact_iUnion fun i => isCompact_range ((h.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  set U := (⋃ i, coreCircle (τ i))ᶜ with hUdef
  refine isPathConnected_iff.2 ⟨⟨w, hw⟩, ?_⟩
  suffices key : ∀ x ∈ U, JoinedIn U w x from fun x hx y hy => (key x hx).symm.trans (key y hy)
  have hpunct : ∀ i, ∀ p q : Circle × ℂ, p.2 ≠ 0 → q.2 ≠ 0 → JoinedIn U (τ i p) (τ i q) := by
    intro i p q hp hq
    refine ((isPathConnected_puncturedTube.image (h.tube i).isOpenEmbedding.continuous).joinedIn _
      ⟨p, ⟨trivial, hp⟩, rfl⟩ _ ⟨q, ⟨trivial, hq⟩, rfl⟩).mono ?_
    rintro _ ⟨r, ⟨-, hr⟩, rfl⟩ hm
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    by_cases hij : i = j
    · subst hij
      exact hr (congrArg Prod.snd ((h.tube i).isOpenEmbedding.injective hz)).symm
    · exact Set.disjoint_left.1 (h.disjoint hij) ⟨r, rfl⟩ ⟨_, hz⟩
  -- the component of the base point, extended over the cores
  let G : Set M := {x | JoinedIn U w x} ∪
    ⋃ i ∈ {i | JoinedIn U w (τ i (1, 1))}, range (τ i)
  have hGo : IsOpen G := (hU.pathComponentIn w).union
    (isOpen_biUnion fun i _ => (h.tube i).isOpenEmbedding.isOpen_range)
  have hGc : IsOpen Gᶜ := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    by_cases hxU : x ∈ U
    · refine Filter.mem_of_superset ((hU.pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self hxU)) ?_
      rintro y hy (hyw | hyi)
      · exact hx (.inl (hyw.trans (JoinedIn.symm hy)))
      · obtain ⟨i, hi, p, rfl⟩ := mem_iUnion₂.1 hyi
        have hp : p.2 ≠ 0 := fun h0 => (pathComponentIn_subset hy) (mem_iUnion.2 ⟨i, p.1, by
          show τ i (p.1, 0) = _
          rw [← h0]⟩)
        exact hx (.inl ((JoinedIn.trans hi (hpunct i _ _ one_ne_zero hp)).trans
          (JoinedIn.symm hy)))
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (not_not.1 hxU)
      refine Filter.mem_of_superset
        ((h.tube i).isOpenEmbedding.isOpen_range.mem_nhds ⟨_, rfl⟩) ?_
      rintro _ ⟨p, rfl⟩ (hpw | hpj)
      · have hp : p.2 ≠ 0 := fun h0 => hpw.target_mem (mem_iUnion.2 ⟨i, p.1, by
          show τ i (p.1, 0) = _
          rw [← h0]⟩)
        exact hx (.inr (mem_iUnion₂.2 ⟨i, hpw.trans (hpunct i _ _ hp one_ne_zero), _, rfl⟩))
      · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hpj
        obtain rfl : j = i := by_contra fun hne =>
          Set.disjoint_left.1 (h.disjoint hne) hpj ⟨p, rfl⟩
        exact hx (.inr (mem_iUnion₂.2 ⟨j, hj, _, rfl⟩))
  have hG : G = univ := IsClopen.eq_univ ⟨⟨hGc⟩, hGo⟩ ⟨w, .inl (JoinedIn.refl hw)⟩
  intro x hx
  rcases hG.ge (mem_univ x) with hxw | hxi
  · exact hxw
  · obtain ⟨i, hi, p, rfl⟩ := mem_iUnion₂.1 hxi
    refine JoinedIn.trans hi (hpunct i _ _ one_ne_zero fun h0 => hx (mem_iUnion.2 ⟨i, p.1, ?_⟩))
    show τ i (p.1, 0) = _
    rw [← h0]

/-- A surgery on a framed link in a simply connected closed manifold, with maps of the complement
to the circle which wind along the longitudes by a unimodular matrix, is an integral homology
sphere. -/
theorem IsFramedSurgeryGluing.isIntegralHomologySphere_of_windings [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] [T2Space N] [CompactSpace N]
    (g : IsFramedSurgeryGluing o o' τ σ ψ)
    (θ : ι → C(↥(⋃ k, coreCircle (τ k))ᶜ, Circle)) (A : Matrix ι ι ℤ) (hA : IsUnit A.det)
    (hθ : ∀ i k, ∃ L : C(ℝ, ℝ), (∀ t, Circle.exp (L t) =
        θ k ⟨τ i (Circle.exp t, 1), g.tube_notMem_cores i one_ne_zero⟩) ∧
      L (2 * Real.pi) - L 0 = 2 * Real.pi * A i k) :
    IsIntegralHomologySphere N := by
  let U := (⋃ k, coreCircle (τ k))ᶜ
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w₀ : U := ⟨τ i₀ (1, 1), g.tube_notMem_cores i₀ one_ne_zero⟩
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 (g.link.isPathConnected_compl_cores w₀.2)
  -- the tubes in the manifold and in the surgery
  let T : ι → SolidTorus → M := fun i => closedUnitTube (τ i)
  let S : ι → SolidTorus → N := fun i => closedUnitTube (σ i)
  have hT : ∀ i, IsClosedEmbedding (T i) := fun i =>
    Continuous.isClosedEmbedding ((g.link.tube i).isOpenEmbedding.continuous.comp (by fun_prop))
      fun p q e => Prod.ext (congrArg Prod.fst ((g.link.tube i).isOpenEmbedding.injective e) :)
        (Subtype.ext (congrArg Prod.snd ((g.link.tube i).isOpenEmbedding.injective e) :))
  have hS : ∀ i, IsClosedEmbedding (S i) := fun i =>
    Continuous.isClosedEmbedding ((g.newTube_isOpenEmbedding i).continuous.comp (by fun_prop))
      fun p q e => Prod.ext (congrArg Prod.fst ((g.newTube_isOpenEmbedding i).injective e) :)
        (Subtype.ext (congrArg Prod.snd ((g.newTube_isOpenEmbedding i).injective e) :))
  have hTd : ∀ i k p q, T i p = T k q → i = k := fun i k p q e => by_contra fun hne =>
    Set.disjoint_left.1 (g.link.disjoint hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
  have hSd : ∀ i k p q, S i p = S k q → i = k := fun i k p q e => (g.newTube_injective e).1
  have hTc : coresCompl T = U := rfl
  have hSc : coresCompl S = (⋃ k, coreCircle (σ k))ᶜ := rfl
  have : PathConnectedSpace (coresCompl T) := ‹PathConnectedSpace U›
  -- the exterior map
  let J : C(U, coresCompl S) := ⟨fun q => ⟨ψ q, hSc ▸ g.image_compl ▸ mem_image_of_mem ψ q.2⟩,
    (g.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun q => q.2).subtype_mk _⟩
  have hJb : Bijective J := by
    refine ⟨fun p q e => Subtype.ext (g.injOn p.2 q.2 (congrArg Subtype.val e)), fun p => ?_⟩
    obtain ⟨q, hq, e⟩ := g.image_compl.ge p.2
    exact ⟨⟨q, hq⟩, Subtype.ext e⟩
  have hJo : IsOpenMap J := by
    have hloc : IsLocalHomeomorphOn ψ U :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞) fun p =>
        g.isLocalDiffeomorphAt p.2
    intro W hW
    have hO : IsOpen (ψ '' (Subtype.val '' W)) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q, hqW, rfl⟩ := hq
      rw [← hloc.map_nhds_eq q.2]
      exact Filter.image_mem_map
        ((g.isOpen_compl_core.isOpenMap_subtype_val _ hW).mem_nhds ⟨q, hqW, rfl⟩)
    convert hO.preimage (continuous_subtype_val (p := (· ∈ coresCompl S))) using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, e⟩
      exact ⟨q, hq, Subtype.ext e⟩
  let E : U ≃ₜ coresCompl S :=
    (Equiv.ofBijective J hJb).toHomeomorphOfContinuousOpen J.continuous hJo
  have : PathConnectedSpace (coresCompl S) := E.surjective.pathConnectedSpace E.continuous
  let incl : C(coresCompl S, N) := ⟨Subtype.val, continuous_subtype_val⟩
  let JN : C(U, N) := incl.comp J
  have hconn : PathConnectedSpace N := by
    refine ⟨⟨ψ w₀⟩, ?_⟩
    suffices key : ∀ x : N, Joined (JN w₀) x from fun x y => (key x).symm.trans (key y)
    intro x
    by_cases hx : x ∈ coresCompl S
    · exact (PathConnectedSpace.joined (J w₀) (⟨x, hx⟩ : coresCompl S)).map incl.continuous
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      have h1 : σ i (z, 1) ∈ coresCompl S := (mem_coresCompl_iff hS hSd i
        (z, ⟨1, by simp⟩)).2 one_ne_zero
      refine ((PathConnectedSpace.joined (J w₀) (⟨_, h1⟩ : coresCompl S)).map
        incl.continuous).trans ?_
      exact (PathConnectedSpace.joined ((1 : ℂ)) 0).map
        (f := fun c : ℂ => σ i (z, c))
        ((g.newTube_isOpenEmbedding i).continuous.comp (by fun_prop))
  have hJsurj : Surjective (FundamentalGroup.map JN w₀) := fun γ => by
    obtain ⟨β, rfl⟩ := surjective_map_coresCompl hS hSd
      (fun i => isOpen_closedUnitTube_openPart (g.newTube_isOpenEmbedding i)) (J w₀) γ
    obtain ⟨α, rfl⟩ := surjective_map_of_homotopic_id (f := J)
      (r := ⟨E.symm, E.symm.continuous⟩) (E.symm_apply_apply w₀)
      (by rw [show J.comp ⟨E.symm, E.symm.continuous⟩ =
        ContinuousMap.id _ from ContinuousMap.ext E.apply_symm_apply]) β
    exact ⟨α, fundamentalGroup_map_comp incl J α⟩
  -- every homomorphism to a commutative group is trivial
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨⟨⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩,
    inferInstance, isOrientableManifold_of_manifoldOrientation o'⟩, fun x => ?_⟩
  refine _root_.subsingleton_of_forall_eq 0 ?_
  refine Additive.ofMul.surjective.forall.2 fun c => ?_
  refine QuotientGroup.induction_on c fun z => ?_
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (JN w₀) x)
  let φ₀ := Abelianization.of.comp e.toMonoidHom
  let φ := φ₀.comp (FundamentalGroup.map JN w₀)
  suffices hφ : φ = 1 by
    obtain ⟨a, ha⟩ := hJsurj (e.symm z)
    refine congrArg Additive.ofMul ?_
    show Abelianization.of z = 1
    rw [← e.apply_symm_apply z, ← ha]
    exact DFunLike.congr_fun hφ a
  let P := (MonoidHom.pi fun k => windingHom (θ k) w₀).prod φ
  let cm := fun k => PathConnectedSpace.somePath w₀ (coresMeridian hT hTd k 1 : U)
  let μ := fun k => (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((cm k).trans (circlePath.map (coresMeridian hT hTd k).continuous)).trans (cm k).symm)) :
      FundamentalGroup U w₀)
  let m := fun k => P (μ k)
  have hgen : ∀ γ, P γ ∈ Subgroup.closure (range m) := fun γ =>
    (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun
      (eq_one_of_meridians hT hTd
        (fun i => isOpen_closedUnitTube_openPart (g.link.tube i).isOpenEmbedding)
        (EuclideanSpace ℝ (Fin 3))
        ((QuotientGroup.mk' (Subgroup.closure (range m))).comp P) fun k =>
          killsLoopsThrough_of_curve _ _ (cm k)
            ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure ⟨k, rfl⟩))) γ)
  have hcomb : ∀ p ∈ Subgroup.closure (range m), ∃ n : ι → ℤ,
      (∀ j, (p.1 j).toAdd = ∑ k, n k * ((m k).1 j).toAdd) ∧
      Additive.ofMul p.2 = ∑ k, n k • Additive.ofMul (m k).2 := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      obtain ⟨k, rfl⟩ := hq
      exact ⟨Pi.single k 1, by simp [Pi.single_apply],
        by simp [Pi.single_apply, ite_smul]⟩
    | one => exact ⟨0, by simp, by simp⟩
    | mul q r _ _ hq hr =>
      obtain ⟨n, h1, h2⟩ := hq
      obtain ⟨n', h1', h2'⟩ := hr
      exact ⟨n + n', by simp [h1, h1', add_mul, Finset.sum_add_distrib],
        by simp [h2, h2', add_smul, Finset.sum_add_distrib]⟩
    | inv q _ hq =>
      obtain ⟨n, h1, h2⟩ := hq
      exact ⟨-n, by simp [h1], by simp [h2, neg_smul]⟩
  -- the longitudes
  let lon : ι → C(Circle, U) := fun i =>
    ⟨fun z => ⟨τ i (z, 1), g.tube_notMem_cores i one_ne_zero⟩,
      ((g.link.tube i).isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let cl := fun i => PathConnectedSpace.somePath w₀ (lon i 1)
  let γ := fun i => (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((cl i).trans (circlePath.map (lon i).continuous)).trans (cl i).symm)) :
      FundamentalGroup U w₀)
  have hγ₁ : ∀ i k, windingHom (θ k) w₀ (γ i) = Multiplicative.ofAdd (A i k) := fun i k => by
    obtain ⟨L, hL, hd⟩ := hθ i k
    exact windingHom_conj (θ k) (cl i) (circlePath.map (lon i).continuous)
      ⟨fun s => L (2 * Real.pi * s), L.continuous.comp (by fun_prop)⟩ (fun s => hL _)
      (by simpa using hd)
  have hγ₂ : ∀ i, φ (γ i) = 1 := fun i => by
    -- the longitude bounds a meridian disc of the new solid torus
    let D : C(Circle, N) := ⟨fun w => S i (SolidTorus.boundaryMap (1, w)),
      (hS i).continuous.comp (SolidTorus.continuous_boundaryMap.comp (by fun_prop))⟩
    have hnull : D.Nullhomotopic := by
      have : ContractibleSpace ClosedDisc :=
        (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
      let d : C(Circle, ClosedDisc) := ⟨fun w => (SolidTorus.boundaryMap (1, w)).2,
        continuous_snd.comp (SolidTorus.continuous_boundaryMap.comp (by fun_prop))⟩
      let D' : C(ClosedDisc, N) := ⟨fun p => S i (1, p), (hS i).continuous.comp (by fun_prop)⟩
      exact ((id_nullhomotopic ClosedDisc).comp_right D').comp_left d
    have hpt : ∀ w : Circle, JN (lon i w) = D w := fun w => by
      show ψ (τ i (w, 1)) = σ i (1, (w : ℂ))
      rw [g.gluing i w 1 one_ne_zero]
      congr 1
      simp [exchangeCircles]
    have hk := killsLoopsThrough_of_nullhomotopic φ₀ hnull 1
      (((cl i).map JN.continuous).cast rfl (hpt 1).symm) circlePath
    show φ₀ (FundamentalGroup.map JN w₀ (γ i)) = 1
    convert hk using 2
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
      Path.cast_coe]
    split_ifs <;> first | rfl | exact hpt _
  choose n hn₁ hn₂ using fun i => hcomb _ (hgen (γ i))
  have hAn : A = Matrix.of n * Matrix.of fun k j => ((m k).1 j).toAdd := by
    ext i j
    have h1 := hn₁ i j
    rw [show ((P (γ i)).1 j).toAdd = A i j from congrArg Multiplicative.toAdd (hγ₁ i j)] at h1
    simpa [Matrix.mul_apply] using h1
  have hn : IsUnit (Matrix.of n).det :=
    isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, ← hAn]; exact hA)
  have hzero : ∀ j, Additive.ofMul (m j).2 = 0 := fun j => by
    have e : ∑ i, (Matrix.of n)⁻¹ j i • ∑ k, n i k • Additive.ofMul (m k).2 =
        ∑ k, ((Matrix.of n)⁻¹ * Matrix.of n) j k • Additive.ofMul (m k).2 := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
      exact Finset.sum_comm
    have h0 : ∀ i, ∑ k, n i k • Additive.ofMul (m k).2 = 0 := fun i =>
      (hn₂ i).symm.trans (congrArg Additive.ofMul (hγ₂ i))
    simp only [h0, smul_zero, Finset.sum_const_zero, Matrix.nonsing_inv_mul _ hn,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at e
    exact e.symm
  refine MonoidHom.ext fun a => ?_
  obtain ⟨nβ, -, h2⟩ := hcomb _ (hgen a)
  simp only [hzero, smul_zero, Finset.sum_const_zero] at h2
  exact Additive.ofMul.injective h2

end Canon

end
