/-
Isotopy of curves off marked points: families of smooth curves and isotopies of the surface.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Lemmas.SharedLemmasB.SurfaceIsotopy
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.NormalCurveCores
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov
import Canon.Skein.MultiCurve.DehnThurston
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy

/-!
# Isotopic curves of a surface with marked points

Two smooth simple closed curves of a closed oriented surface, which miss a closed set of marked
points, are joined by a smooth family of such curves if and only if an isotopy of the surface
which fixes the marked points carries the one onto the other.

## Main results

* `Published3.Links.isIsotopicRel_iff`
-/

noncomputable section

open Set Function Metric Filter Topology Module Canon Surface
open scoped Manifold ContDiff

namespace Published3.Links

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {P : Set F} {c d : SimpleClosedCurve (𝓡 2) F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve which an isotopy off the marked points carries onto another is joined to it by the
curves in between. -/
theorem isIsotopicRel_of_image {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) Pᶜ h)
    (hc : Disjoint c.range P) (hd : h '' c.range = d.range) : c.IsIsotopicRel d P := by
  obtain ⟨Φ, hΦ, -, h0, rfl, K, -, hKP, hfix⟩ := hh
  refine ⟨fun s => c.mapDiffeomorph (Φ s),
    hΦ.comp (contMDiff_fst.prodMk (c.contMDiff_toFun.comp contMDiff_snd)), fun s => ?_,
    funext fun t => h0 _, (c.range_mapDiffeomorph _).trans hd⟩
  rw [c.range_mapDiffeomorph, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hP
  have e : Φ s (Φ s x) = Φ s x := hfix s _ fun hK => hKP hK hP
  exact disjoint_left.1 hc hx ((Φ s).injective e ▸ hP)

/-- A family of curves off the marked points is covered by an isotopy of the surface which fixes
them. -/
theorem isotopicRel_of_isIsotopicRel (o : ManifoldOrientation (𝓡 2) F) (hP : IsClosed P)
    (h : c.IsIsotopicRel d P) : SimpleCurveSystem.IsotopicRel P c.range d.range := by
  obtain ⟨Φ, hΦ, hΦP, h0, h1⟩ := h
  obtain ⟨_, ⟨Ψ, hΨ, -, hΨ0, rfl, K, -, hKP, hfix⟩, hgc⟩ := exists_isIsotopicToIdIn_of_family o
    (H := fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΦ.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
    (fun u _ => ⟨Φ u, fun _ => rfl⟩) (fun u t => (Φ u).periodic t) hP.isOpen_compl
    (fun u _ t hp => disjoint_left.1 (hΦP u) ⟨t, rfl⟩ hp)
  refine ⟨fun t => (Ψ t).toHomeomorph, hΨ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    Homeomorph.ext fun x => by simpa using hΨ0 x, fun t x hx => hfix t x fun hK => hKP hK hx, ?_⟩
  rw [← h1]
  change Ψ ((1 : unitInterval) : ℝ) '' Set.range c.toFun = Set.range (Φ 1).toFun
  rw [← range_comp, ← h0, Set.Icc.coe_one]
  exact congrArg Set.range (funext hgc)

/-- Two parametrised discs in a connected open set with the same orientation are carried to one
another by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_disc {U : Set F} (hU : IsOpen U) (hUc : IsPreconnected U)
    {o : ManifoldOrientation (𝓡 2) F} {e e' : EuclideanSpace ℝ (Fin 2) → F}
    (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e)
    (hei : Injective e) (heU : range e ⊆ U) (he' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e')
    (hei' : Injective e') (heU' : range e' ⊆ U)
    (ho : PreservesOrientationAt (standardOrientation 2) o e 0)
    (ho' : PreservesOrientationAt (standardOrientation 2) o e' 0) :
    ∃ g, IsIsotopicToIdIn (𝓡 2) U g ∧
      ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (e u) = e' u := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨g₁, hg₁, h0⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hUc
    (heU (mem_range_self 0)) (heU' (mem_range_self 0))
  obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
  have hd₁ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (g₁ ∘ e) 0 :=
    IsLocalDiffeomorphAt.comp _ _ (he 0) (hΦ ▸ Φ.isLocalDiffeomorph (e 0))
  have ho₁ : PreservesOrientationAt (standardOrientation 2) o (g₁ ∘ e) 0 :=
    (show PreservesOrientationAt o o g₁ (e 0) from
      hg₁.isCompactlyIsotopicToId.isOrientationPreserving (o := o) (e 0)).comp ho
      (hg₁.contMDiff.mdifferentiableAt (by simp)) ((he 0).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨g₂, hg₂, hgerm⟩ := exists_isIsotopicToIdIn_germ hd₁ (he' 0) ho₁ ho' h0 hU
    (hg₁.mapsTo (heU (mem_range_self 0)))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      rw [show ((ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
          (ε / 2) • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (half_pos hε) _) 1
  have hH := isIsotopicToIdIn_extendById_of_supported he hei heU hL
  have hH' := isIsotopicToIdIn_extendById_of_supported he' hei' heU' hL
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  refine ⟨G ∘ (g₂ ∘ g₁) ∘ extendById e L, hG.comp ((hg₂.comp hg₁).comp hH), fun u hu => ?_⟩
  have hsmall : L u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [hLe u hu, mem_ball_zero_iff]
    show ‖(ε / 2) • u‖ < ε
    rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    nlinarith [mem_closedBall_zero_iff.1 hu]
  have h1 : g₂ (g₁ (e (L u))) = e' (L u) := hb _ hsmall
  simp only [comp_apply, extendById_apply hei, h1]
  rw [show e' (L u) = extendById e' L (e' u) by rw [extendById_apply hei'], hGl]

end General

section Closed

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

/-- A disc in an open set, whose rim is a smooth curve, is the unit disc of a parametrised plane in
it. -/
theorem exists_disc_of_isDiscMap {U : Set S.carrier} (hU : IsOpen U)
    {c : SimpleClosedCurve (𝓡 2) S.carrier} {G : ℂ → S.carrier} (hG : IsDiscMap G)
    (hGc : G '' sphere 0 1 = c.range) (hGU : G '' closedBall 0 1 ⊆ U) :
    ∃ q : EuclideanSpace ℝ (Fin 2) → S.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q ∧ Injective q ∧ range q ⊆ U ∧
      PreservesOrientationAt (standardOrientation 2) S.orientation q 0 ∧
      q '' sphere 0 1 = c.range ∧ q '' closedBall 0 1 = G '' closedBall 0 1 := by
  obtain ⟨g, hg, hgs, hgd, hgB, hgS⟩ := c.exists_planeChart_of_isDiscMap hG hGc
  set L := Complex.orthonormalBasisOneI.repr.symm
  have hLB : g ∘ L '' closedBall 0 1 = G '' closedBall 0 1 := by
    rw [image_comp, L.image_closedBall, map_zero, hgB]
  have hLS : g ∘ L '' sphere 0 1 = c.range := by
    rw [image_comp, L.image_sphere, map_zero, hgS]
  -- the plane cut down to the open set
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_thickening_subset_open (hU.preimage (hg.continuous.comp L.continuous))
      (image_subset_iff.1 (hLB.trans_subset hGU))
  rw [thickening_closedBall hδ zero_le_one] at hδU
  obtain ⟨φ, hφ, hφi, -, hφr, hφ1⟩ :=
    Manifold.exists_isLocalDiffeomorph_smul (n := 2) one_pos (lt_add_of_pos_left 1 hδ)
  have hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ((g ∘ L) ∘ φ) := fun v => by
    have hL : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L (φ v) :=
      L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _
    exact (hφ v).comp (g := g ∘ L) (hg := hL.comp (g := g)
      (hg := isLocalDiffeomorph_of_bijective_mfderiv hgs
        (fun z => bijective_mfderiv_of_injective (hgd z)) _))
  have hqi : Injective ((g ∘ L) ∘ φ) := (hg.injective.comp L.injective).comp hφi
  have himage : ∀ {A : Set (EuclideanSpace ℝ (Fin 2))}, A ⊆ closedBall 0 1 →
      (g ∘ L) ∘ φ '' A = g ∘ L '' A := fun {A} hA => image_congr fun v hv =>
    congrArg (g ∘ L) ((hφ1 v (hA hv)).trans (one_smul ℝ v))
  by_cases ho : PreservesOrientationAt (standardOrientation 2) S.orientation ((g ∘ L) ∘ φ) 0
  · exact ⟨_, hq, hqi, range_subset_iff.2 fun v => hδU (hφr v), ho,
      (himage sphere_subset_closedBall).trans hLS, (himage Subset.rfl).trans hLB⟩
  · have hRS : Cone.reflectPlane '' sphere 0 1 = sphere 0 1 :=
      (LinearIsometryEquiv.image_sphere _ 0 1).trans (by rw [map_zero])
    have hRB : Cone.reflectPlane '' closedBall 0 1 = closedBall 0 1 :=
      (LinearIsometryEquiv.image_closedBall _ 0 1).trans (by rw [map_zero])
    refine ⟨((g ∘ L) ∘ φ) ∘ Cone.reflectPlane, fun v =>
      (Cone.reflectPlane.toDiffeomorph.isLocalDiffeomorph v).comp (g := (g ∘ L) ∘ φ) (hg := hq _),
      hqi.comp Cone.reflectPlane.injective, range_subset_iff.2 fun v => hδU (hφr _),
      preservesOrientationAt_comp_reflectPlane (hq 0) ho, ?_, ?_⟩
    · rw [image_comp, hRS, himage sphere_subset_closedBall, hLS]
    · rw [image_comp, hRB, himage Subset.rfl, hLB]

/-- A smooth curve which is null-homotopic in an open set is the rim of a parametrised disc in
it. -/
theorem exists_disc_of_loopHomotopic {U : TopologicalSpace.Opens S.carrier}
    {c : SimpleClosedCurve (𝓡 2) S.carrier} {γ : ℝ → U} (hγ : ∀ t, (γ t : S.carrier) = c t) {x : U}
    (hx : LoopHomotopic γ fun _ => x) :
    ∃ q : EuclideanSpace ℝ (Fin 2) → S.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q ∧ Injective q ∧ range q ⊆ U ∧
      PreservesOrientationAt (standardOrientation 2) S.orientation q 0 ∧
      q '' sphere 0 1 = c.range := by
  -- a disc in the open set
  obtain ⟨u, hu⟩ := exists_circleMap_of_periodic
    (continuous_induced_rng.2 (c.contMDiff_toFun.continuous.congr fun t => (hγ t).symm))
    fun t => Subtype.ext (by rw [hγ, hγ]; exact c.periodic t)
  let e : C(Circle, (univ : Set U)) := ⟨fun z => ⟨u z, mem_univ _⟩, u.continuous.subtype_mk _⟩
  have hun : u.Homotopic (ContinuousMap.const Circle x) := hx.homotopic hu fun _ => rfl
  obtain ⟨f, hf, -, hfz⟩ := Chartwise.exists_disc_of_nullhomotopic e
    ⟨⟨x, mem_univ _⟩, (ContinuousMap.Homotopic.refl
      (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ : C(U, (univ : Set U)))).comp hun⟩
  have hexp : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, (Circle.exp (2 * Real.pi * t) : ℂ) = z := by
    intro z hz
    obtain ⟨t, ht⟩ := Circle.exists_exp_two_pi_mul
      ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have hft : ∀ t : ℝ, (f (Circle.exp (2 * Real.pi * t)) : S.carrier) = c t := fun t => by
    rw [hfz, ← hγ, ← hu]
    rfl
  have hcharts : HasPlaneCharts U := hasPlaneCharts_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hcharts hf fun a ha b hb hab => by
    obtain ⟨s, rfl⟩ := hexp a ha
    obtain ⟨t, rfl⟩ := hexp b hb
    obtain ⟨n, rfl⟩ := c.injective_mod s t (by rw [← hft, ← hft, hab])
    rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (n : ℝ), Circle.exp_int_mul_two_pi, mul_one]
  have hG' : IsDiscMap (Subtype.val ∘ G : ℂ → S.carrier) :=
    ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      Subtype.val_injective.comp_injOn hG.injOn⟩
  have hGc : Subtype.val ∘ G '' sphere 0 1 = c.range := by
    rw [image_comp, hGs, ← image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := hexp z hz
      exact ⟨t, (hft t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), hft t⟩
  obtain ⟨q, hq, hqi, hqU, hqo, hqc, -⟩ := exists_disc_of_isDiscMap U.isOpen hG' hGc (by
    rintro _ ⟨z, -, rfl⟩
    exact (G z).2)
  exact ⟨q, hq, hqi, hqU, hqo, hqc⟩

end Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {U : TopologicalSpace.Opens M} {c d : SimpleClosedCurve (𝓡 2) M} {γ δ : ℝ → U}

/-- Smooth curves of an open set which are freely homotopic in it, up to direction, and not
null-homotopic are joined by curves of it. -/
theorem isIsotopicRel_of_not_loopHomotopic (o : ManifoldOrientation (𝓡 2) M)
    (hγ : ∀ t, (γ t : M) = c t) (hδ : ∀ t, (δ t : M) = d t)
    (hne : ∀ x, ¬ LoopHomotopic γ fun _ => x) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : LoopHomotopic γ fun t => δ (ε * t)) : c.IsIsotopicRel d (U : Set M)ᶜ := by
  have hinj : ∀ x : U, Injective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → M) x) := fun x =>
    (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) U x).1
  -- the curves in the open set
  have restrict : ∀ {x : SimpleClosedCurve (𝓡 2) M} {ξ : ℝ → U}, (∀ t, (ξ t : M) = x t) →
      ∃ y : SimpleClosedCurve (𝓡 2) U, y.toFun = ξ := fun {x ξ} hξ => by
    have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ξ := fun t =>
      (ContMDiffAt.subtypeVal_comp_iff U ξ t).1
        (by rw [show Subtype.val ∘ ξ = x.toFun from funext hξ]; exact x.contMDiff_toFun t)
    exact ⟨{
      toFun := ξ
      contMDiff_toFun := hs
      periodic := fun t => Subtype.ext (by rw [hξ, hξ]; exact x.periodic t)
      injective_mod := fun s t h => x.injective_mod s t (by rw [← hξ, ← hξ, h])
      immersion := fun t hz => x.immersion t (by
        rw [show x.toFun = Subtype.val ∘ ξ from funext fun t => (hξ t).symm,
          mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
            (hs.mdifferentiableAt (n := ∞) (by simp))]
        show mfderiv (𝓡 2) (𝓡 2) Subtype.val _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) _ t (1 : ℝ)) = 0
        rw [hz, map_zero]) }, rfl⟩
  obtain ⟨a, rfl⟩ := restrict hγ
  obtain ⟨b, rfl⟩ := restrict hδ
  obtain ⟨N, _, _, _, _, _, o', ⟨Φ⟩⟩ := exists_overHalfSpace_two (o.restrict U)
  have hsys : ∀ (x : SimpleClosedCurve (𝓡 2) U) (s : ℝ), (s = 1 ∨ s = -1) →
      IsCurveSystem fun (_ : Fin 1) t => Φ (x (s * t)) := fun x s hs =>
    isCurveSystem_comp Φ (z := fun _ : Fin 1 => x)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => s) fun _ => hs
  obtain ⟨-, hiso⟩ := (hsys a 1 (.inl rfl)).smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys b ε hε) (fun _ y hy => hne (Φ.symm y) (by
      simpa [Function.comp_def] using hy.comp Φ.symm.continuous))
    fun _ => by simpa [Function.comp_def] using h.comp Φ.continuous
  simp only [iUnion_const, a.range_comp_mul Φ (.inl rfl), b.range_comp_mul Φ hε] at hiso
  obtain ⟨g, hg, -, -, ψ, hψ, h0, rfl⟩ := SharedLemmasB.smoothIsotopic_iff.1 hiso
  rw [range_comp, Subtype.range_coe] at hg
  refine ⟨fun s => (a.mapDiffeomorph ((Φ.trans (ψ s)).trans Φ.symm)).map contMDiff_subtype_val
    Subtype.val_injective hinj, ?_, fun s => ?_, funext fun t => ?_, ?_⟩
  · exact contMDiff_subtype_val.comp (Φ.symm.contMDiff.comp (hψ.comp (contMDiff_fst.prodMk
      (Φ.contMDiff.comp (a.contMDiff_toFun.comp contMDiff_snd)))))
  · rw [SimpleClosedCurve.range_map, disjoint_compl_right_iff_subset]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  · show ((Φ.symm (ψ 0 (Φ (a t))) : U) : M) = c t
    rw [h0, ← hγ]
    exact congrArg Subtype.val (Φ.symm_apply_apply _)
  · rw [SimpleClosedCurve.range_map, SimpleClosedCurve.range_mapDiffeomorph,
      Diffeomorph.coe_trans, Diffeomorph.coe_trans, image_comp, image_comp, hg, ← image_comp Φ.symm,
      show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, image_id]
    show Subtype.val '' Set.range b.toFun = Set.range d.toFun
    rw [← range_comp]
    exact congrArg Set.range (funext hδ)

/-- **Isotopic curves.**  On a closed connected oriented surface with a closed set of marked points
`P`, a smooth simple closed curve `c` which misses `P` is joined to the curve `d` by smooth simple
closed curves which miss `P` if and only if an isotopy of the surface which fixes `P` carries the
points of `c` onto those of `d`. -/
theorem isIsotopicRel_iff [CompactSpace M] [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    {P : Set M} (hP : IsClosed P) (hc : Disjoint c.range P) :
    c.IsIsotopicRel d P ↔ SimpleCurveSystem.IsotopicRel P c.range d.range := by
  refine ⟨isotopicRel_of_isIsotopicRel o hP, fun ⟨h, hh, h0, hfix, h1⟩ => ?_⟩
  let U : TopologicalSpace.Opens M := ⟨Pᶜ, hP.isOpen_compl⟩
  have hmem : ∀ t, ∀ x ∈ U, h t x ∈ U := fun t x hx hP => hx (by
    rwa [(h t).injective (hfix t _ hP)] at hP)
  have hcU : ∀ t, c t ∈ U := fun t => disjoint_left.1 hc ⟨t, rfl⟩
  have hdU : ∀ t, d t ∈ U := fun t => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h1.symm.subset (show d t ∈ d.range from ⟨t, rfl⟩)
    exact hs ▸ hmem 1 _ (hcU s)
  let γ : ℝ → U := fun t => ⟨c t, hcU t⟩
  let δ : ℝ → U := fun t => ⟨d t, hdU t⟩
  have hδc : Continuous δ := d.contMDiff_toFun.continuous.subtype_mk _
  -- the curves are freely homotopic off the marked points
  obtain ⟨ε, hε, hγδ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun t => δ (ε * t) := by
    have hmid : LoopHomotopic γ fun t => ⟨h 1 (c t), hmem 1 _ (hcU t)⟩ :=
      ⟨fun p => ⟨h (projIcc 0 1 zero_le_one p.1) (c p.2), hmem _ _ (hcU _)⟩,
        (hh.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
          (c.contMDiff_toFun.continuous.comp continuous_snd))).subtype_mk _,
        fun t => Subtype.ext (by simp [projIcc_left, h0, γ]),
        fun t => Subtype.ext (by simp [projIcc_right]),
        fun u t => Subtype.ext (congrArg (h _) (c.periodic t))⟩
    obtain ⟨ε, hε, h'⟩ := exists_sign_loopHomotopic (γ := δ) hδc
      (fun t => Subtype.ext (d.periodic t))
      (fun s t hst => d.injective_mod s t (congrArg Subtype.val hst))
      (((h 1).continuous.comp c.contMDiff_toFun.continuous).subtype_mk _)
      (fun t => Subtype.ext (congrArg (h 1) (c.periodic t)))
      (fun s t hst => c.injective_mod s t ((h 1).injective (congrArg Subtype.val hst)))
      (range_subset_iff.2 fun t => by
        obtain ⟨s, hs⟩ := h1.subset (mem_image_of_mem (h 1) (show c t ∈ c.range from ⟨t, rfl⟩))
        exact ⟨s, Subtype.ext hs⟩)
    exact ⟨ε, hε, hmid.trans h'⟩
  by_cases hn : ∃ x, LoopHomotopic γ fun _ => x
  · -- both are rims of discs, which lie in one component
    obtain ⟨x, hx⟩ := hn
    have hx' : LoopHomotopic δ fun _ => x := by
      have e : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      simpa [← mul_assoc, e] using (hγδ.symm.trans hx).comp_mul hε
    let S : ClosedOrientedManifold 2 := { carrier := M, orientation := o }
    have : ConnectedSpace S.carrier := ‹ConnectedSpace M›
    obtain ⟨q, hq, hqi, hqU, hqo, hqc⟩ :=
      exists_disc_of_loopHomotopic (S := S) (c := c) (γ := γ) (fun t => rfl) hx
    obtain ⟨q', hq', hqi', hqU', hqo', hqc'⟩ :=
      exists_disc_of_loopHomotopic (S := S) (c := d) (γ := δ) (fun t => rfl) hx'
    have : LocallyConnectedSpace M :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
    have hp : h 1 (c 0) ∈ connectedComponentIn (U : Set M) (c 0) :=
      (isPreconnected_range (f := fun t => h t (c 0))
        (hh.comp (continuous_id.prodMk continuous_const))).subset_connectedComponentIn
        ⟨0, by simp [h0]⟩ (range_subset_iff.2 fun t => hmem t _ (hcU 0)) ⟨1, rfl⟩
    have hsub : ∀ {p : EuclideanSpace ℝ (Fin 2) → M} {x : M}, Continuous p → range p ⊆ U →
        x ∈ p '' sphere 0 1 → range p ⊆ connectedComponentIn (U : Set M) x := fun hp hU hx =>
      (isPreconnected_range hp).subset_connectedComponentIn (image_subset_range _ _ hx) hU
    obtain ⟨g, hg, hgq⟩ := exists_isIsotopicToIdIn_disc
      (U.isOpen.connectedComponentIn (x := c 0)) isPreconnected_connectedComponentIn hq hqi
      (hsub hq.contMDiff.continuous hqU (hqc ▸ ⟨0, rfl⟩)) hq' hqi'
      (connectedComponentIn_eq hp ▸ hsub hq'.contMDiff.continuous hqU'
        (hqc' ▸ h1 ▸ mem_image_of_mem _ ⟨0, rfl⟩)) hqo hqo'
    refine isIsotopicRel_of_image (hg.mono (connectedComponentIn_subset _ _)) hc ?_
    rw [← hqc, ← hqc', image_image]
    exact image_congr fun v hv => hgq v (sphere_subset_closedBall hv)
  · push Not at hn
    have := isIsotopicRel_of_not_loopHomotopic (c := c) (d := d) o (fun t => rfl) (fun t => rfl) hn
      hε hγδ
    rwa [show (U : Set M)ᶜ = P from compl_compl P] at this

end Published3.Links
