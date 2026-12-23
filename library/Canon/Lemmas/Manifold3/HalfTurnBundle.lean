/-
The surface bundle over the circle whose monodromy is the half turn of the standard surface.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.CircleFibration.Smooth
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.GroupTheory.HomLattice
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold3.RealClass
import Canon.Manifold3.SmoothlyFibred
import Canon.Manifold3.ThurstonNormOfHom

/-!
# The half-turn bundle

The mapping torus of the half turn of the standard closed surface of genus `g` is a closed,
connected, oriented 3-manifold.  The half turn negates the classes of the surface, so every
integral class of the bundle is a multiple of the class of the projection to the circle, and the
Thurston norm is known on all of `H¹`: it is `|n| (2 g - 2)` on `n` times that class.

## Main results

* `Manifold3.HalfTurnBundle.exists_eq_zpow`: every class is a multiple of the projection class.
* `Manifold3.HalfTurnBundle.isSmoothlyFibred_projClass`: that class is smoothly fibred.
* `Manifold3.HalfTurnBundle.thurstonNormOfHom_zpow`: the norm of its multiples.
* `Manifold3.HalfTurnBundle.scaledAbs c`: the seminorm `c |a|` of the coordinate `a` of
  `H¹ = ℝ`, whose unit ball has the point `c⁻¹` as a top-dimensional face.
-/

open Set Manifold Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

variable (g : ℕ)

namespace HalfTurnBundle

/-- The bijection of the coordinates of the half-plane and the line with those of the
half-space. -/
def coordEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv

/-- The bounding coordinate of the half-plane becomes that of the half-space. -/
theorem coordEquiv_inl_zero : coordEquiv (Sum.inl 0) = 0 := rfl

/-- The fibre: the standard surface of genus `g`, charted over the half-plane. -/
abbrev Fibre : Type := Manifold.OverHalfSpace 2 (Surface.standard g)

/-- The half turn of the fibre. -/
def halfTurn : Fibre g ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Fibre g :=
  ((Manifold.OverHalfSpace.diffeomorph 2 (Surface.standard g) ∞).symm.trans
    { toEquiv := (Surface.standardHalfTurn g).toEquiv
      contMDiff_toFun := Surface.contMDiff_standardHalfTurn g
      contMDiff_invFun := Surface.contMDiff_standardHalfTurn_symm g }).trans
    (Manifold.OverHalfSpace.diffeomorph 2 (Surface.standard g) ∞)

end HalfTurnBundle

/-- The mapping torus of the half turn of the standard surface of genus `g`, charted over the
half-space. -/
abbrev HalfTurnBundle : Type :=
  Manifold.HalfSpaceProdRealOverHalfSpace HalfTurnBundle.coordEquiv
    HalfTurnBundle.coordEquiv_inl_zero (MappingTorusB (HalfTurnBundle.halfTurn g).toHomeomorph)

namespace HalfTurnBundle

/-- The identity from the mapping torus, as a diffeomorphism. -/
def ofMappingTorus : MappingTorusB (halfTurn g).toHomeomorph
    ≃ₘ^∞⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), 𝓡∂ 3⟯ HalfTurnBundle g :=
  Manifold.HalfSpaceProdRealOverHalfSpace.diffeomorph coordEquiv coordEquiv_inl_zero
    (MappingTorusB (halfTurn g).toHomeomorph) ∞

/-- The quotient map from the product of the fibre and the line. -/
def quot (a : Fibre g × ℝ) : HalfTurnBundle g :=
  ofMappingTorus g (MappingTorusB.mk (halfTurn g).toHomeomorph a)

/-- The projection to the circle. -/
def proj : C(HalfTurnBundle g, Circle) :=
  (MappingTorusB.proj (halfTurn g).toHomeomorph).comp
    ⟨(ofMappingTorus g).symm, (ofMappingTorus g).symm.continuous⟩

/-- The projection in the coordinates of the product. -/
theorem proj_quot (a : Fibre g × ℝ) : proj g (quot g a) = Circle.exp (2 * π * a.2) := by
  show MappingTorusB.proj (halfTurn g).toHomeomorph
    ((ofMappingTorus g).symm (ofMappingTorus g (MappingTorusB.mk _ a))) = _
  rw [Diffeomorph.symm_apply_apply]
  exact MappingTorusB.proj_mk _ a.1 a.2

/-- The quotient map presents the bundle as a mapping torus. -/
theorem isPresentation_quot :
    MappingTorusB.IsPresentation (halfTurn g).toHomeomorph (quot g) :=
  (MappingTorusB.isPresentation_mk _).homeomorph_comp (ofMappingTorus g).toHomeomorph

/-- The quotient map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_quot :
    IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (quot g) := fun p =>
  IsLocalDiffeomorphAt.comp (K := 𝓡∂ 3) (P := HalfTurnBundle g)
    (MappingTorusB.isLocalDiffeomorph_mk (halfTurn g) p)
    ((ofMappingTorus g).isLocalDiffeomorph _)

/-- The fibre is compact. -/
instance compactSpace_fibre : CompactSpace (Fibre g) :=
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  inferInstanceAs (CompactSpace (Surface.standard g))

/-- The fibre is connected. -/
instance connectedSpace_fibre : ConnectedSpace (Fibre g) :=
  have : ConnectedSpace (Surface.standard g) := Surface.Hyperelliptic.connectedSpace_standard g
  inferInstanceAs (ConnectedSpace (Surface.standard g))

/-- The bundle is connected and locally path-connected, hence path-connected. -/
instance pathConnectedSpace : PathConnectedSpace (HalfTurnBundle g) :=
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (HalfTurnBundle g)
  pathConnectedSpace_iff_connectedSpace.mpr inferInstance

/-- The bundle is oriented. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation (𝓡∂ 3) (HalfTurnBundle g)) := by
  obtain ⟨o, -⟩ := MappingTorusB.existsUnique_orientation
    (Manifold.OverHalfSpace.orientation 2 (Surface.standardOrientation g)) (halfTurn g)
    (by
      show (Manifold.OverHalfSpace.orientation 2 (Surface.standardOrientation g)).Preserves
        (Manifold.OverHalfSpace.orientation 2 (Surface.standardOrientation g))
        (fun y => ModelChange.equiv _ (Surface.standard g) _
          (Surface.standardHalfTurn g ((ModelChange.equiv _ (Surface.standard g) _).symm y)))
      refine (ModelChange.preserves_comp_equiv_symm_iff _ _
        (f := fun x => ModelChange.equiv _ (Surface.standard g) _ (Surface.standardHalfTurn g x))
        ?_).2 ((ModelChange.preserves_equiv_comp_iff _ _ ?_).2
          (Surface.preserves_standardHalfTurn g))
      · exact ((Manifold.OverHalfSpace.diffeomorph 2 (Surface.standard g) ∞).contMDiff.comp
          (Surface.contMDiff_standardHalfTurn g)).mdifferentiable (by simp)
      · exact (Surface.contMDiff_standardHalfTurn g).mdifferentiable (by simp))
    (Orientation.map (Fin (Module.finrank ℝ ℝ)) (LinearEquiv.refl ℝ ℝ)
      ((Module.Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (Module.finrank_self ℝ).symm)).orientation)
  exact ⟨ModelChange.orientation
    (Manifold.contMDiffOn_halfSpaceProdReal coordEquiv coordEquiv_inl_zero 1 _)
    (Manifold.contMDiffOn_halfSpaceProdReal_symm coordEquiv coordEquiv_inl_zero 1 _) o⟩

/-- The winding number is the isomorphism `π₁(S¹, z) ≃ ℤ` of the lemma library. -/
private theorem windingNumber_eq (z : Circle) (γ : FundamentalGroup Circle z) :
    Circle.windingNumber z γ = Circle.fundamentalGroupEquiv z γ :=
  Circle.ofAdd_round_monodromy_exp z γ

/-- The point of the fibre on the axis of the half turn. -/
def axisPoint : Fibre g := ⟨!₂[1, 0, 0], by simp [Surface.standard]⟩

/-- The half turn fixes the point on the axis. -/
theorem halfTurn_axisPoint : halfTurn g (axisPoint g) = axisPoint g :=
  Subtype.ext ((Surface.standardHalfTurn_val g _).trans (by
    ext i; fin_cases i <;> simp [axisPoint]))

/-- The base point. -/
def base : HalfTurnBundle g := quot g (axisPoint g, 0)

/-- The class of the projection. -/
def projClass : FundamentalGroup (HalfTurnBundle g) (base g) →* Multiplicative ℤ :=
  (Circle.windingNumber (proj g (base g))).comp (FundamentalGroup.map (proj g) (base g))

/-- The value of the class of a map to the circle on the loop through the axis, read on a
logarithm. -/
theorem apply_axisLoop : ∃ L : FundamentalGroup (HalfTurnBundle g) (base g),
    ∀ (f : C(HalfTurnBundle g, Circle)) (Γ : C(ℝ, ℝ)) (k : ℤ),
      (∀ t : ℝ, Circle.exp (Γ t) = f (quot g (axisPoint g, t))) →
      Γ 1 = Γ 0 + k * (2 * π) →
      Circle.windingNumber (f (base g)) (FundamentalGroup.map f (base g) L) =
        Multiplicative.ofAdd k := by
  let p : Path (base g) (base g) :=
    { toFun := fun t => quot g (axisPoint g, (t : ℝ))
      continuous_toFun := (isPresentation_quot g).continuous.comp (by fun_prop)
      source' := rfl
      target' := by
        have h := (isPresentation_quot g).apply_apply_add_one (axisPoint g) 0
        simpa [halfTurn_axisPoint, base] using h }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), fun f Γ k hΓ hk => ?_⟩
  rw [windingNumber_eq]
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map f.continuous)
    (Γ.comp ⟨(↑), continuous_subtype_val⟩) (fun t => hΓ t) k).2 (by simpa using hk)

/-- A map of the bundle to the circle whose class kills the loop through the axis has a
logarithm: on the fibre its class is negated by the half turn and fixed by the gluing. -/
theorem exists_log {L : FundamentalGroup (HalfTurnBundle g) (base g)}
    (hL : ∀ (f : C(HalfTurnBundle g, Circle)) (Γ : C(ℝ, ℝ)) (k : ℤ),
      (∀ t : ℝ, Circle.exp (Γ t) = f (quot g (axisPoint g, t))) →
      Γ 1 = Γ 0 + k * (2 * π) →
      Circle.windingNumber (f (base g)) (FundamentalGroup.map f (base g) L) =
        Multiplicative.ofAdd k)
    (f : C(HalfTurnBundle g, Circle))
    (hf : Circle.windingNumber (f (base g)) (FundamentalGroup.map f (base g) L) = 1) :
    ∃ Γ : C(HalfTurnBundle g, ℝ), ∀ y, Circle.exp (Γ y) = f y := by
  have hτ := fun x t => (isPresentation_quot g).apply_apply_add_one x t
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (Fibre g)
  have : PathConnectedSpace (Fibre g) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let slice : ℝ → C(Fibre g, HalfTurnBundle g) := fun t =>
    ⟨fun x => quot g (x, t), (isPresentation_quot g).continuous.comp (by fun_prop)⟩
  let τ : C(Fibre g, Fibre g) := ⟨halfTurn g, (halfTurn g).continuous⟩
  let u : C(Fibre g, Circle) := f.comp (slice 0)
  -- the gluing carries `u` to a homotopic map
  have h1 : (u.comp τ).Homotopic u := by
    refine ⟨{
      toFun := fun a => f (quot g (a.2, -1 + (a.1 : ℝ)))
      continuous_toFun := f.continuous.comp ((isPresentation_quot g).continuous.comp (by fun_prop))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · simp only [u, τ, slice, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [Set.Icc.coe_zero, add_zero, ← hτ x (-1)]
      simp
    · simp [u, slice]
  -- the product with the half turn descends to the sphere
  let w : C(Fibre g, Circle) := u * u.comp τ
  have hw : ∀ x y : Surface.standard g, Surface.Hyperelliptic.standardQuot g x = Surface.Hyperelliptic.standardQuot g y →
      w x = w y := by
    intro x y h
    rcases (Surface.Hyperelliptic.standardQuot_eq_iff g x y).1 h with rfl | rfl
    · rfl
    · rw [Surface.Hyperelliptic.standardRot_eq_standardHalfTurn]
      change u x * u (halfTurn g x) = u (halfTurn g x) * u (halfTurn g (halfTurn g x))
      rw [show halfTurn g (halfTurn g x) = x from
        Surface.standardHalfTurn_standardHalfTurn g x, mul_comm]
  have hq : Topology.IsQuotientMap (Surface.Hyperelliptic.standardQuot g) := Surface.Hyperelliptic.isQuotientMap_standardQuot g
  obtain ⟨v, hv⟩ : ∃ v : C(Fibre g, ℝ), ∀ x, Circle.exp (v x) = w x := by
    let Q : C(Fibre g, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨Surface.Hyperelliptic.standardQuot g, Surface.Hyperelliptic.continuous_standardQuot g⟩
    have hQ : Topology.IsQuotientMap Q := hq
    let W : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle) := hQ.lift w hw
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    obtain ⟨V, hV⟩ := Circle.exists_lift_of_forall_map_eq_one W
      (Surface.Hyperelliptic.standardQuot g (axisPoint g)) fun γ => by rw [Subsingleton.elim γ 1, map_one]
    exact ⟨V.comp Q, fun x => (hV _).trans (DFunLike.congr_fun (hQ.lift_comp w hw) x)⟩
  -- so the class of `u` vanishes
  have h2 : ∀ γ : FundamentalGroup (Fibre g) (axisPoint g),
      Circle.fundamentalGroupEquiv (u (axisPoint g))
        (FundamentalGroup.map u (axisPoint g) γ) = 1 := by
    intro γ
    have hsum := Circle.fundamentalGroupEquiv_map_mul u (u.comp τ) (axisPoint g) γ
    rw [Circle.fundamentalGroupEquiv_map_eq_of_homotopic h1 (axisPoint g) γ,
      show u * u.comp τ = w from rfl, Circle.map_eq_one_of_lift w v hv, map_one] at hsum
    refine Multiplicative.toAdd.injective ?_
    have := congrArg Multiplicative.toAdd hsum
    simp only [toAdd_one, toAdd_mul] at this ⊢
    omega
  obtain ⟨ℓ, hℓ⟩ := Circle.exists_lift_of_forall_map_eq_one u (axisPoint g) fun γ =>
    (Circle.fundamentalGroupEquiv _).injective ((h2 γ).trans (map_one _).symm)
  -- the composite with the quotient map lifts to the line
  let G : C(Fibre g × ℝ, Circle) := f.comp ⟨quot g, (isPresentation_quot g).continuous⟩
  have hG : G.Homotopic ((u.comp ContinuousMap.fst)) := by
    refine ⟨{
      toFun := fun a => G (a.2.1, (1 - (a.1 : ℝ)) * a.2.2)
      continuous_toFun := G.continuous.comp (by fun_prop)
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [G, u, slice] }⟩
  obtain ⟨M, hM⟩ := Circle.exists_lift_of_forall_map_eq_one G (axisPoint g, 0) fun γ => by
    refine (Circle.fundamentalGroupEquiv _).injective ?_
    rw [Circle.fundamentalGroupEquiv_map_eq_of_homotopic hG, map_one,
      Circle.map_eq_one_of_lift (u.comp ContinuousMap.fst) (ℓ.comp ContinuousMap.fst)
        (fun a => hℓ a.1), map_one]
  -- the lift is invariant under the gluing
  have hper : ∀ x t, ∃ k : ℤ, M (halfTurn g x, t + 1) = M (x, t) + k * (2 * π) := fun x t =>
    Circle.exp_eq_exp.1 (by
      rw [hM, hM]
      exact congrArg f (hτ x t))
  obtain ⟨k, hk⟩ := hper (axisPoint g) 0
  rw [halfTurn_axisPoint, zero_add] at hk
  have hk0 : k = 0 := by
    have h3 := hL f (M.comp ⟨fun t => (axisPoint g, t), by fun_prop⟩) k (fun t => hM _) hk
    rw [hf] at h3
    simpa using congrArg Multiplicative.toAdd h3.symm
  have hinv : ∀ a : Fibre g × ℝ, M ((halfTurn g).toHomeomorph a.1, a.2 + 1) = M a := by
    intro a
    have hconst : ∀ b : Fibre g × ℝ,
        (fun c : Fibre g × ℝ => M (halfTurn g c.1, c.2 + 1) - M c) b = k * (2 * π) := by
      intro b
      have hc : Continuous fun c : Fibre g × ℝ => M (halfTurn g c.1, c.2 + 1) - M c :=
        (M.continuous.comp (((halfTurn g).continuous.comp continuous_fst).prodMk
          (continuous_snd.add continuous_const))).sub M.continuous
      have hd : (range fun m : ℤ => (m : ℝ) * (2 * π)).Countable := countable_range _
      have hpre : IsPreconnected
          (range fun c : Fibre g × ℝ => M (halfTurn g c.1, c.2 + 1) - M c) :=
        isPreconnected_range hc
      have hsub : (range fun c : Fibre g × ℝ => M (halfTurn g c.1, c.2 + 1) - M c).Subsingleton :=
        (hd.mono (by
          rintro _ ⟨c, rfl⟩
          obtain ⟨m, hm⟩ := hper c.1 c.2
          exact ⟨m, by dsimp only; rw [hm]; ring⟩)).isTotallyDisconnected
            _ subset_rfl hpre
      refine hsub ⟨b, rfl⟩ ⟨(axisPoint g, 0), ?_⟩
      simp [halfTurn_axisPoint, hk]
    have := hconst a
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at this
    exact this
  refine ⟨⟨(isPresentation_quot g).desc M, (isPresentation_quot g).continuous_desc M.continuous
    (MappingTorusB.apply_shift_of_invariant _ hinv)⟩, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := (isPresentation_quot g).surjective y
  change Circle.exp ((isPresentation_quot g).desc M (quot g a)) = _
  rw [(isPresentation_quot g).desc_apply (MappingTorusB.apply_shift_of_invariant _ hinv), hM]
  rfl

/-- Every integral class of the bundle is a multiple of the class of the projection, which is
not trivial. -/
theorem exists_eq_zpow : (∀ φ : FundamentalGroup (HalfTurnBundle g) (base g) →* Multiplicative ℤ,
      ∃ n : ℤ, φ = projClass g ^ n) ∧
    ∃ L, projClass g L = Multiplicative.ofAdd 1 := by
  obtain ⟨L, hL⟩ := apply_axisLoop g
  have hp : projClass g L = Multiplicative.ofAdd 1 :=
    hL (proj g) ⟨fun t => 2 * π * t, by fun_prop⟩ 1 (fun t => (proj_quot g (axisPoint g, t)).symm)
      (by simp)
  refine ⟨fun φ => ⟨(φ L).toAdd, ?_⟩, L, hp⟩
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (HalfTurnBundle g)
  obtain ⟨f, -, hf⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡∂ 3)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) (HalfTurnBundle g))
    (φ * (projClass g ^ (φ L).toAdd)⁻¹)
  obtain ⟨Γ, hΓ⟩ := exists_log g hL f (by
    rw [windingNumber_eq, hf]
    apply Multiplicative.toAdd.injective
    simp [MonoidHom.zpow_apply, hp])
  refine MonoidHom.ext fun γ => ?_
  have h := hf γ
  rw [Circle.map_eq_one_of_lift f Γ hΓ, map_one] at h
  exact mul_inv_eq_one.1 h.symm

/-- The projection is a smooth surface bundle. -/
theorem isSmoothSurfaceBundle_proj : IsSmoothSurfaceBundle (proj g) := by
  intro b
  have hP := isPresentation_quot g
  set s : ℝ := MappingTorusB.circleTurn 0 b + 1 / 2 with hs
  refine ⟨Fibre g, inferInstance, inferInstance, inferInstance,
    hP.trivialization (proj_quot g) s, ?_, ?_, ?_⟩
  · show b ≠ Circle.exp (2 * π * s)
    intro h
    conv_lhs at h => rw [← MappingTorusB.exp_circleTurn 0 b]
    obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.mp h
    have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · intro m hm
    have hm' : proj g m ≠ Circle.exp (2 * π * s) := hm
    set a := hP.rep s m with ha
    have hma : quot g a = m := hP.apply_rep s m
    have ha2 : a.2 ∈ Ioo s (s + 1) := by
      refine ⟨lt_of_le_of_ne (hP.rep_mem s m).1 fun h => hm' ?_, (hP.rep_mem s m).2⟩
      rw [← hma, proj_quot, ← h]
    have hU : {a' : Fibre g × ℝ | a'.2 ∈ Ioo s (s + 1)} ∈ 𝓝 a :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds ha2
    have hG : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 2)) ∞
        (fun a' : Fibre g × ℝ => (Circle.exp (2 * π * a'.2), a'.1)) a :=
      ((((Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞)
        (c := 2 * π) (by positivity)).contMDiff).comp contMDiff_snd).prodMk
          contMDiff_fst).contMDiffAt
    have hcomp : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 2)) ∞
        ((hP.trivialization (proj_quot g) s : HalfTurnBundle g → Circle × Fibre g) ∘ quot g) a := by
      refine hG.congr_of_eventuallyEq ?_
      filter_upwards [hU] with a' ha'
      exact hP.trivialization_apply (proj_quot g) ⟨ha'.1.le, ha'.2⟩
    have h := (isLocalDiffeomorph_quot g a).contMDiffAt_comp_iff.1 hcomp
    rw [hma] at h
    exact h.contMDiffWithinAt
  · rintro ⟨z, x⟩ hc
    have hc1 : z ≠ Circle.exp (2 * π * s) := hc.1
    set t := MappingTorusB.circleTurn s z with ht
    have htz : Circle.exp (2 * π * t) = z := MappingTorusB.exp_circleTurn s z
    have ht2 : t ∈ Ioo s (s + 1) :=
      ⟨lt_of_le_of_ne (MappingTorusB.circleTurn_mem s z).1 fun h => hc1 (by rw [← htz, ← h]),
        (MappingTorusB.circleTurn_mem s z).2⟩
    have hU : {a : ℝ × Fibre g | a.1 ∈ Ioo s (s + 1)} ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ht2
    have hQ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡 1).prod (𝓡∂ 2)) ∞
        (Prod.map (fun r : ℝ => Circle.exp (2 * π * r)) (id : Fibre g → Fibre g)) (t, x) :=
      (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) (c := 2 * π) (by positivity) t).prodMap
        ((Diffeomorph.refl (𝓡∂ 2) (Fibre g) ∞).isLocalDiffeomorph x)
    have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
        (fun a : ℝ × Fibre g => quot g (a.2, a.1)) (t, x) :=
      ((isLocalDiffeomorph_quot g).contMDiff.comp
        (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
        (((hP.trivialization (proj_quot g) s).toOpenPartialHomeomorph.symm :
            Circle × Fibre g → HalfTurnBundle g) ∘
          Prod.map (fun r : ℝ => Circle.exp (2 * π * r)) id) (t, x) := by
      refine hG.congr_of_eventuallyEq ?_
      filter_upwards [hU] with a ha
      show quot g (a.2, MappingTorusB.circleTurn s (Circle.exp (2 * π * a.1))) = _
      rw [MappingTorusB.circleTurn_exp ⟨ha.1.le, ha.2⟩]
    have h := hQ.contMDiffAt_comp_iff.1 hcomp
    rw [show Prod.map (fun r : ℝ => Circle.exp (2 * π * r)) (id : Fibre g → Fibre g) (t, x) =
      (z, x) from Prod.ext htz rfl] at h
    exact h.contMDiffWithinAt

/-- The projection class is smoothly fibred. -/
theorem isSmoothlyFibred_projClass : IsSmoothlyFibred (projClass g) :=
  ⟨proj g, isSmoothSurfaceBundle_proj g, fun _ => rfl⟩

/-- The fibre over a point is the standard surface. -/
def fibreHomeomorph (t : ℝ) : Surface.standard g ≃ₜ ↥(proj g ⁻¹' {Circle.exp (2 * π * t)}) :=
  ((Manifold.OverHalfSpace.diffeomorph 2 (Surface.standard g) ∞).toHomeomorph.trans
    ((isPresentation_quot g).isEmbedding_slice t).toHomeomorph).trans
    (Homeomorph.setCongr ((isPresentation_quot g).preimage_singleton_exp (proj_quot g) t).symm)

/-- Every fibre is a closed surface of genus `g`. -/
theorem isOfType_fibre (b : Circle) : Surface.IsOfType ↥(proj g ⁻¹' {b}) g 0 0 := by
  rw [← MappingTorusB.exp_circleTurn 0 b]
  exact (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)).of_homeomorph
    (fibreHomeomorph g _)

/-- The trivial class has norm `0`: the empty surface is dual to it. -/
theorem thurstonNormOfHom_one :
    thurstonNormOfHom (1 : FundamentalGroup (HalfTurnBundle g) (base g) →* Multiplicative ℤ) = 0 := by
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have h' := congrArg (fun w : Circle => (w : ℂ)) h
    norm_num at h'
  have h1 : IsEmpty ↥(⇑(ContinuousMap.const (HalfTurnBundle g) (1 : Circle)) ⁻¹'
      {w : Circle | w ≠ 1}) := ⟨fun x => x.2 rfl⟩
  have h2 : IsEmpty (↥{w : Circle | w ≠ 1} × ↥(∅ : Set (HalfTurnBundle g))) :=
    ⟨fun x => x.2.2⟩
  have hd : IsDualSurface
      (1 : FundamentalGroup (HalfTurnBundle g) (base g) →* Multiplicative ℤ) ∅ := by
    refine ⟨ContinuousMap.const _ 1, -1, {w | w ≠ 1}, Homeomorph.empty, isOpen_ne, hne,
      Set.ext fun x => ⟨fun hx => hne hx.symm, fun hx => hx.elim⟩,
      fun x => (h1.false x).elim, fun γ => ?_⟩
    rw [Circle.map_eq_one_of_forall_eq _ 1 (fun _ => rfl), map_one]
    rfl
  exact nonpos_iff_eq_zero.1 (iInf_le_of_le (∅ : Set (HalfTurnBundle g)) (iInf_le_of_le (0 : ℕ)
    (iInf_le_of_le hd (iInf_le_of_le (Surface.hasChiMinus_zero_of_isEmpty _) (by simp)))))

/-- The norm of the multiples of the projection class: `|n|` parallel fibres are least. -/
theorem thurstonNormOfHom_zpow (n : ℤ) :
    thurstonNormOfHom (projClass g ^ n) = ((n.natAbs * (2 * g - 2) : ℕ) : ℕ∞) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [thurstonNormOfHom_one]
  let f : C(HalfTurnBundle g, Circle) := (Circle.zpowMap n).comp (proj g)
  have hφ : ∀ γ : FundamentalGroup (HalfTurnBundle g) (base g),
      Circle.windingNumber (f (base g)) (FundamentalGroup.map f (base g) γ) =
        (projClass g ^ n) γ := by
    intro γ
    rw [FundamentalGroup.map_comp_apply, windingNumber_eq]
    exact (Circle.fundamentalGroupEquiv_map_zpow n _ _).trans (by
      rw [MonoidHom.zpow_apply, projClass, MonoidHom.comp_apply,
        windingNumber_eq])
  -- `f` is locally trivial
  have hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
    intro b
    obtain ⟨e₁, he₁⟩ := Circle.exists_trivialization_zpow hn b
    set s : ℝ := (MappingTorusB.circleTurn 0 b + 1 / 2) / n with hs
    have hsb : b ≠ Circle.exp (2 * π * s) ^ n := by
      intro h
      conv_lhs at h => rw [← MappingTorusB.exp_circleTurn 0 b]
      rw [← Circle.exp_zsmul, zsmul_eq_mul, hs,
        show (n : ℝ) * (2 * π * ((MappingTorusB.circleTurn 0 b + 1 / 2) / n)) =
          2 * π * (MappingTorusB.circleTurn 0 b + 1 / 2) by field_simp] at h
      obtain ⟨m, hm⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.mp h
      have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega
    obtain ⟨e, he⟩ := Bundle.Trivialization.exists_comp (continuous_zpow n) (proj g).continuous
      (e₁.restrOpen _ (isOpen_ne : IsOpen {z : Circle | z ≠ Circle.exp (2 * π * s) ^ n}))
      ((isPresentation_quot g).trivialization (proj_quot g) s)
      (fun z hz hzs => hz.2 (congrArg (· ^ n) hzs))
    obtain ⟨e', he'⟩ := e.exists_preimage_singleton (b := b) (he ▸ ⟨he₁, hsb⟩)
    exact ⟨e', he' ▸ he ▸ ⟨he₁, hsb⟩⟩
  -- the fibre of `f` is one fibre of the projection over each root
  let ι := ↥((fun z : Circle => z ^ n) ⁻¹' {f (base g)})
  obtain ⟨hfin, hcard⟩ : Finite ι ∧ Nat.card ι = n.natAbs := by
    obtain ⟨m, hm⟩ := n.eq_nat_or_neg
    have hm0 : 0 < m := by omega
    have hcard : n.natAbs = m := by omega
    obtain ⟨q, hq⟩ : ∃ q, (fun z : Circle => z ^ n) ⁻¹' {f (base g)} =
        (fun z : Circle => z ^ (m : ℤ)) ⁻¹' {q} := by
      obtain rfl | rfl := hm
      · exact ⟨_, rfl⟩
      · exact ⟨(f (base g))⁻¹, by ext z; simp [inv_eq_iff_eq_inv]⟩
    have e : ι ≃ ↥((fun z : Circle => z ^ (m : ℤ)) ⁻¹' {q}) := Equiv.setCongr hq
    have := Circle.finite_zpow_preimage hm0 q
    exact ⟨Finite.of_equiv _ e.symm, by
      rw [Nat.card_congr e, Circle.card_zpow_preimage hm0 q, hcard]⟩
  let σ : Fin n.natAbs ≃ ι := (Finite.equivFinOfCardEq hcard).symm
  let κ : ↥(f ⁻¹' {f (base g)}) → ι := fun x => ⟨proj g x, x.2⟩
  have hκ : Continuous κ := ((proj g).continuous.comp continuous_subtype_val).subtype_mk _
  let C : Fin n.natAbs → Set ↥(f ⁻¹' {f (base g)}) := fun i => κ ⁻¹' {σ i}
  have hopen : ∀ i, IsOpen (C i) := fun i => (isOpen_discrete _).preimage hκ
  have hdisj : Pairwise fun i j => Disjoint (C i) (C j) := fun i j hij =>
    Disjoint.preimage _ (disjoint_singleton.2 fun h => hij (σ.injective h))
  have hcover : ⋃ i, C i = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨σ.symm (κ x), (σ.apply_symm_apply (κ x)).symm⟩
  have htype : ∀ i, Surface.IsOfType (C i) g 0 0 := fun i =>
    (isOfType_fibre g (σ i : Circle)).of_homeomorph
      { toFun := fun y => ⟨⟨y.1, (congrArg (· ^ n) y.2).trans (σ i).2⟩, Subtype.ext y.2⟩
        invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hsum : ∑ _i : Fin n.natAbs, Surface.chiMinusOfType g 0 = n.natAbs * (2 * g - 2) := by
    simp [Surface.chiMinusOfType]
  refine le_antisymm (Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hφ
    (hsum ▸ Surface.hasChiMinus_of_fintype C (fun _ => g) (fun _ => 0) hopen hdisj hcover htype))
    (le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_)
  have h := Topology.CircleBundle.mul_chiMinusOfType_le_of_forall_isOfType (base g)
    (projClass g ^ n) f hf hφ C hopen hdisj hcover htype hS hc
  exact_mod_cast (show n.natAbs * (2 * g - 2) ≤ c by simpa [Surface.chiMinusOfType] using h)

/-! ### Real classes -/

/-- A loop on which the projection class is `1`. -/
def axisLoop : FundamentalGroup (HalfTurnBundle g) (base g) := (exists_eq_zpow g).2.choose

/-- The projection winds once on it. -/
theorem projClass_axisLoop : projClass g (axisLoop g) = Multiplicative.ofAdd 1 :=
  (exists_eq_zpow g).2.choose_spec

/-- The value on that loop, a linear coordinate of `H¹`. -/
def coord : RealFirstCohomology (HalfTurnBundle g) (base g) →ₗ[ℝ] ℝ where
  toFun v := v (Additive.ofMul (axisLoop g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate of a multiple of the projection class. -/
theorem coord_realClass_zpow (n : ℤ) : coord g (realClass (projClass g ^ n)) = n := by
  change (((projClass g ^ n) (axisLoop g)).toAdd : ℝ) = n
  simp [MonoidHom.zpow_apply, projClass_axisLoop]

/-- The coordinate of the projection class is `1`. -/
theorem coord_realClass : coord g (realClass (projClass g)) = 1 := by
  simpa using coord_realClass_zpow g 1

/-- A real class is its coordinate times the projection class. -/
theorem eq_coord_smul (v : RealFirstCohomology (HalfTurnBundle g) (base g)) :
    v = coord g v • realClass (projClass g) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (HalfTurnBundle g)
  have : Group.FG (FundamentalGroup (HalfTurnBundle g) (base g)) :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3)
      (HalfTurnBundle g)).fundamentalGroup_fg (base g)
  let A := Additive (Abelianization (FundamentalGroup (HalfTurnBundle g) (base g)))
  have hA : AddGroup.FG A :=
    have := Group.fg_of_surjective
      (f := Abelianization.of (G := FundamentalGroup (HalfTurnBundle g) (base g)))
      fun c => QuotientGroup.mk_surjective c
    inferInstance
  obtain ⟨n, b, hb⟩ := AddMonoidHom.exists_basis_realPart A
  let e : (A →+ ℝ) →ₗ[ℝ] RealFirstCohomology (HalfTurnBundle g) (base g) :=
    { toFun := fun w => w.comp (MonoidHom.toAdditive Abelianization.of)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : v = e (MonoidHom.toAdditiveLeft
      (Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))) := by
    refine AddMonoidHom.ext fun γ => ?_
    obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
    change v (Additive.ofMul γ) = ((Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))
      (Abelianization.of γ)).toAdd
    rw [Abelianization.lift_apply_of]
    rfl
  suffices h : ∀ w, e w = coord g (e w) • realClass (projClass g) by rw [hv]; exact h _
  have hspan : ∀ w, w ∈ Submodule.span ℝ (Set.range b) := fun w => by simp [b.span_eq]
  intro w
  induction hspan w using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, rfl⟩ : x ∈ Set.range fun φ : A →+ ℤ => (Int.castAddHom ℝ).comp φ := by
      rw [hb]
      exact Submodule.subset_span hx
    obtain ⟨k, hk⟩ := (exists_eq_zpow g).1 (AddMonoidHom.toMultiplicativeRight
      (φ.comp (MonoidHom.toAdditive Abelianization.of)))
    have he : e ((Int.castAddHom ℝ).comp φ) = realClass (projClass g ^ k) := by
      rw [← hk]
      rfl
    rw [he, coord_realClass_zpow]
    refine AddMonoidHom.ext fun γ => ?_
    simp [realClass, MonoidHom.zpow_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, add_smul, ← hx, ← hy]
  | smul r x _ hx => rw [map_smul, map_smul, smul_eq_mul, mul_smul, ← hx]

/-- The seminorm `c |a|` of the coordinate `a`. -/
def scaledAbs (c : ℝ) : Seminorm ℝ (RealFirstCohomology (HalfTurnBundle g) (base g)) :=
  (normSeminorm ℝ ℝ).comp (c • coord g)

/-- The values of this seminorm. -/
theorem scaledAbs_apply (c : ℝ) (v : RealFirstCohomology (HalfTurnBundle g) (base g)) :
    scaledAbs g c v = |c * coord g v| :=
  rfl

/-- For `c > 0` the projection class divided by `c` is a top-dimensional face of the unit ball of
`c |a|`, and the class is in the open cone over it. -/
theorem isTopDimensionalFace_singleton {c : ℝ} (hc : 0 < c) :
    (scaledAbs g c).IsTopDimensionalFace {c⁻¹ • realClass (projClass g)} ∧
      realClass (projClass g) ∈ Seminorm.openConeOver {c⁻¹ • realClass (projClass g)} := by
  have hv : c * coord g (c⁻¹ • realClass (projClass g)) = 1 := by
    rw [map_smul, coord_realClass, smul_eq_mul, mul_one, mul_inv_cancel₀ hc.ne']
  have hcoord : Function.Bijective (coord g) := by
    refine ⟨fun v w h => ?_, fun r => ⟨r • realClass (projClass g), by simp [coord_realClass]⟩⟩
    rw [eq_coord_smul g v, eq_coord_smul g w, h]
  refine ⟨⟨⟨singleton_nonempty _, c • coord g, fun v hv' => ?_, ?_⟩, ?_⟩,
    c, hc, _, ?_, (smul_inv_smul₀ hc.ne' _).symm⟩
  · rw [Seminorm.mem_closedBall_zero, scaledAbs_apply] at hv'
    exact (le_abs_self _).trans hv'
  · ext v
    simp only [mem_singleton_iff, mem_inter_iff, Seminorm.mem_closedBall_zero, scaledAbs_apply,
      mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨by rintro rfl; simp [coord_realClass, hc.ne'], fun h => hcoord.1 (mul_left_cancel₀ hc.ne' (h.2.trans hv.symm))⟩
  · rw [direction_affineSpan, vectorSpan_singleton, finrank_bot,
      (LinearEquiv.ofBijective (coord g) hcoord).finrank_eq, Module.finrank_self]
  · simp

end HalfTurnBundle

end Manifold3
