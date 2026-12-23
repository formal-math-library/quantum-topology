import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadPattern
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The disc in the exterior of an unknotted tube

A tube is unknotted when its exterior is a solid torus in which the meridian of the tube runs
once along the core and the longitude bounds a disc. The meridian disc of that solid torus is a
straight surface of slope `0` with one circle and Euler characteristic `1`.

## Main results

* `Canon.CableSurface.isUnknottedTube_standardTube`
* `Canon.CableSurface.discSurface`
* `Canon.CableSurface.isBoundaryInjective_discSurface`
-/

noncomputable section

open Set Metric Topology
open scoped Real

namespace Canon.CableSurface

/-- The exterior of the tube is a solid torus with the meridian of the tube along its core and the
longitude around its disc. -/
def IsUnknottedTube {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ) : Prop :=
  ∃ Φ : SolidTorus ≃ₜ knotExterior τ, ∀ z : Torus,
    Φ (SolidTorus.boundaryMap (z.2, z.1)) = hτ.isTubeFamily.boundaryTorus () z

/-- The standard tube is unknotted. -/
theorem isUnknottedTube_standardTube : IsUnknottedTube isTube_standardTube :=
  ⟨(planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr knotExterior_standardTube.symm),
    fun z => Subtype.ext (planeSwap_standardTube_boundaryMap z.2 z.1)⟩

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X}

/-- The collar of the boundary of the solid torus, with the factors of the torus exchanged. -/
def discCollar (y : Torus × Ico (0 : ℝ) 1) : SolidTorus :=
  (y.1.2, ⟨((1 - (y.2 : ℝ) / 2 : ℝ) : ℂ) * y.1.1, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [y.2.2.2])]
    linarith [y.2.2.1])⟩)

theorem norm_discCollar (y : Torus × Ico (0 : ℝ) 1) :
    ‖((discCollar y).2 : ℂ)‖ = 1 - (y.2 : ℝ) / 2 := by
  show ‖((1 - (y.2 : ℝ) / 2 : ℝ) : ℂ) * y.1.1‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [y.2.2.2])]

theorem isOpenEmbedding_discCollar : IsOpenEmbedding discCollar := by
  let O : Set SolidTorus := {y | 1 / 2 < ‖(y.2 : ℂ)‖}
  have hO : IsOpen O :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have hne : ∀ y : O, (y.1.2 : ℂ) ≠ 0 := fun y h => by
    have : (1 : ℝ) / 2 < ‖(y.1.2 : ℂ)‖ := y.2
    rw [h, norm_zero] at this
    norm_num at this
  let e : Torus × Ico (0 : ℝ) 1 ≃ₜ O :=
    { toFun := fun y => ⟨discCollar y, by
        show _ < ‖((discCollar y).2 : ℂ)‖
        rw [norm_discCollar]
        linarith [y.2.2.2]⟩
      invFun := fun y => ((unitDirection ⟨y.1.2, hne y⟩, y.1.1),
        ⟨2 * (1 - ‖(y.1.2 : ℂ)‖), by linarith [mem_closedBall_zero_iff.1 y.1.2.2],
          by linarith [show (1 : ℝ) / 2 < ‖(y.1.2 : ℂ)‖ from y.2]⟩)
      left_inv := fun y => by
        refine Prod.ext (Prod.ext (Circle.ext ?_) rfl) (Subtype.ext ?_)
        · show ((discCollar y).2 : ℂ) / (‖((discCollar y).2 : ℂ)‖ : ℂ) = _
          rw [norm_discCollar]
          exact mul_div_cancel_left₀ _
            (by exact_mod_cast (by linarith [y.2.2.2] : (1 - (y.2 : ℝ) / 2) ≠ 0))
        · show 2 * (1 - ‖((discCollar y).2 : ℂ)‖) = y.2
          rw [norm_discCollar]
          ring
      right_inv := fun y => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        show ((1 - 2 * (1 - ‖(y.1.2 : ℂ)‖) / 2 : ℝ) : ℂ) *
          ((y.1.2 : ℂ) / (‖(y.1.2 : ℂ)‖ : ℂ)) = y.1.2
        rw [show 1 - 2 * (1 - ‖(y.1.2 : ℂ)‖) / 2 = ‖(y.1.2 : ℂ)‖ by ring]
        exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hne y))
      continuous_toFun := by unfold discCollar; fun_prop
      continuous_invFun := by fun_prop }
  exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

variable (hτ : IsTube τ) (Φ : SolidTorus ≃ₜ knotExterior τ)
  (hΦ : ∀ z : Torus, Φ (SolidTorus.boundaryMap (z.2, z.1)) = hτ.isTubeFamily.boundaryTorus () z)

/-- The disc as a straight surface. -/
def discSurface : StraightSurface hτ 0 where
  carrier := Φ '' {y | y.1 = 1}
  numCircles := 1
  numCircles_pos := one_pos
  numCircles_le := one_le_two
  value := 1
  collar y := Φ (discCollar y)
  isOpenEmbedding_collar := Φ.isOpenEmbedding.comp isOpenEmbedding_discCollar
  collar_zero x := by
    rw [← hΦ x]
    exact congrArg Φ (Prod.ext rfl (Subtype.ext (by simp [discCollar, SolidTorus.boundaryMap])))
  collar_mem_iff x r := by
    rw [Φ.injective.mem_set_image]
    simp [discCollar, lineAngle]
  width y := Φ (Circle.exp (π * y.2) * (Φ.symm y.1).1, (Φ.symm y.1).2)
  isOpenEmbedding_width := by
    have hmem : ∀ y : Φ '' {y : SolidTorus | y.1 = 1}, (Φ.symm y).1 = 1 := by
      rintro ⟨_, y, hy, rfl⟩
      rwa [Φ.symm_apply_apply]
    let d : Φ '' {y : SolidTorus | y.1 = 1} ≃ₜ ClosedDisc :=
      { toFun := fun y => (Φ.symm y).2
        invFun := fun D => ⟨Φ (1, D), _, rfl, rfl⟩
        left_inv := fun y => Subtype.ext
          ((congrArg Φ
            (Prod.ext (hmem y).symm rfl : ((1 : Circle), (Φ.symm y.1).2) = Φ.symm y.1)).trans
            (Φ.apply_symm_apply y.1))
        right_inv := fun D => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    convert Φ.isOpenEmbedding.comp
      ((isOpenEmbedding_circleExp_pi_mul.prodMap IsOpenEmbedding.id).comp
        ((d.prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodComm _ _)).isOpenEmbedding)
      using 1
    ext y
    refine congrArg (fun z => (Φ z : X)) (Prod.ext ?_ rfl)
    simp [hmem y.1]
  width_zero x := by simp
  side _ := 1
  side_eq _ _ := Or.inl rfl
  side_ne z z' hz hz' hne := absurd (by simp_all) hne
  drift := 0
  width_collar x r t h := by
    simp only [Φ.symm_apply_apply]
    exact congrArg Φ (Prod.ext (by simp [discCollar, mul_comm]) (by simp [discCollar]))
  isClosed_carrier := Φ.isClosedMap _ (isClosed_eq continuous_fst continuous_const)
  isConnected_carrier := by
    have : ContractibleSpace ClosedDisc :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    refine IsConnected.image ?_ Φ Φ.continuous.continuousOn
    convert (isConnected_singleton (x := (1 : Circle))).prod (isConnected_univ (α := ClosedDisc))
      using 1
    ext y
    simp
  isSurface := ((isTopologicalManifoldWithBoundary_closedBall (n := 2)).of_homeomorph
    ((Φ.image _).symm.trans (meridianLevelHomeomorph 1)).symm)
  euler := 1
  hasEulerChar := by
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ 1).contractibleSpace ⟨0, by simp⟩
    exact hasEulerChar_of_contractible.of_homeomorph
      ((Φ.image _).symm.trans (meridianLevelHomeomorph 1)).symm

theorem simplyConnectedSpace_discSurface :
    SimplyConnectedSpace (discSurface hτ Φ hΦ).carrier := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (discSurface hτ Φ hΦ).carrier :=
    ((Φ.image _).symm.trans (meridianLevelHomeomorph 1)).contractibleSpace
  infer_instance

/-- The disc is injective on fundamental groups. -/
theorem isPi1Injective_discSurface : IsPi1Injective (discSurface hτ Φ hΦ).carrier :=
  have := simplyConnectedSpace_discSurface hτ Φ hΦ
  IsPi1Injective.of_simplyConnected

/-- The disc is boundary injective. -/
theorem isBoundaryInjective_discSurface : (discSurface hτ Φ hΦ).IsBoundaryInjective := by
  have := simplyConnectedSpace_discSurface hτ Φ hΦ
  intro x y α β hβ _
  obtain ⟨u, hu⟩ := hβ 0
  obtain ⟨v, hv⟩ := hβ 1
  rw [β.source] at hu
  rw [β.target] at hv
  have hrim : ∀ {u : Torus} {x : (discSurface hτ Φ hΦ).carrier},
      hτ.isTubeFamily.boundaryTorus () u = (x : knotExterior τ) → u.2 = 1 := fun {u x} h => by
    have hx : Φ (discCollar (u, ⟨0, by simp⟩)) ∈ (discSurface hτ Φ hΦ).carrier := by
      rw [show Φ (discCollar (u, ⟨0, by simp⟩)) = _ from (discSurface hτ Φ hΦ).collar_zero u, h]
      exact x.2
    simpa [discSurface, discCollar] using Φ.injective.mem_set_image.1 hx
  have hu1 := hrim hu
  have hv1 := hrim hv
  let c : Path u.1 v.1 := PathConnectedSpace.somePath _ _
  refine ⟨⟨⟨fun t => ⟨hτ.isTubeFamily.boundaryTorus () (c t, 1), ?_⟩, ?_⟩, ?_, ?_⟩,
    fun t => ⟨_, rfl⟩, SimplyConnectedSpace.paths_homotopic _ _⟩
  · rw [← hΦ]
    exact ⟨_, rfl, rfl⟩
  · exact ((hτ.continuous_boundaryTorus).comp (c.continuous.prodMk continuous_const)).subtype_mk _
  · refine Subtype.ext (Eq.trans ?_ hu)
    show hτ.isTubeFamily.boundaryTorus () (c 0, 1) = _
    rw [c.source, ← hu1]
  · refine Subtype.ext (Eq.trans ?_ hv)
    show hτ.isTubeFamily.boundaryTorus () (c 1, 1) = _
    rw [c.target, ← hv1]

end Canon.CableSurface

end
