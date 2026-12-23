/-
Solid balls with a drawing, glued to cylinders with a drawing.
-/
import Canon.Lemmas.Supplements.CollarDrawings.Closing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallVector

/-!
# Cylinders with drawings carry balls to balls

A drawing in the collar of a solid ball may be pushed inwards and replaced by a coupon with its
value.  So the ball with a coupon, glued to the cylinder over its sphere with a drawing, has the
vector of the ball with the coupon followed by the value of the drawing.

## Main definitions

* `RefinedNotions.InvariantStates.faceDisc`: the face of the cube as a disc in the round sphere.
* `RefinedNotions.InvariantStates.faceCylinder`: the cylinder over the sphere with a drawing.

## Main results

* `RefinedNotions.InvariantStates.map_drawnBall_comp`: **the gluing.**
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR DGGPR.Spanning Function
  Supplements FurtherTheorems.GeneralisedOrbifolds MonoidalCategory RibbonDiagramB RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

section Disc

open Module

theorem contMDiff_faceDisc :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun v : EuclideanSpace ℝ (Fin 2) => facePoint (v 0, v 1) := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1) := by fun_prop
  exact contMDiff_facePoint.comp h.contMDiff

theorem preserves_faceDisc :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2)
      fun v : EuclideanSpace ℝ (Fin 2) => facePoint (v 0, v 1) := by
  intro v
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_faceDisc.mdifferentiableAt (by simp))]
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
    (√(1 + (y 1 - 2⁻¹) ^ 2 + (1 - y 0 - 2⁻¹) ^ 2))⁻¹
  have hpos : ∀ y : EuclideanSpace ℝ (Fin 2),
      0 < √(1 + (y 1 - 2⁻¹) ^ 2 + (1 - y 0 - 2⁻¹) ^ 2) := fun y =>
    Real.sqrt_pos.2 (by positivity)
  have hS : ContDiff ℝ ∞ S :=
    ((by fun_prop : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
      1 + (y 1 - 2⁻¹) ^ 2 + (1 - y 0 - 2⁻¹) ^ 2).sqrt fun y => ne_of_gt (by positivity)).inv
        fun y => (hpos y).ne'
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun y =>
    !₂[S y * (y 1 - 2⁻¹), -S y, S y * (1 - y 0 - 2⁻¹)]
  have hF : (fun y : EuclideanSpace ℝ (Fin 2) => (facePoint (y 0, y 1)).1) = F := by
    funext y
    simp only [facePoint, squarePoint, quarterTurn, planeOfSquare, coe_planePoint, F, S]
    ext i
    fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  have hFd : ContDiff ℝ ∞ F := by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have key : ∀ j : Fin 2, ∃ σ : ℝ, fderiv ℝ F v (EuclideanSpace.single j 1) =
      ![!₂[σ * (v 1 - 2⁻¹), -σ, σ * (1 - v 0 - 2⁻¹) - S v],
        !₂[σ * (v 1 - 2⁻¹) + S v, -σ, σ * (1 - v 0 - 2⁻¹)]] j := fun j => by
    have h1 := HasFDerivAt.hasLineDerivAt (hFd.differentiable (by simp) v).hasFDerivAt
      (EuclideanSpace.single j (1 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => S (v + t • EuclideanSpace.single j 1)) _ 0 :=
      HasFDerivAt.hasLineDerivAt (hS.differentiable (by simp) v).hasFDerivAt
        (EuclideanSpace.single j (1 : ℝ))
    have hid := hasDerivAt_id' (0 : ℝ)
    refine ⟨fderiv ℝ S v (EuclideanSpace.single j 1), HasDerivAt.unique h1 ?_⟩
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun t => EuclideanSpace.equiv (Fin 3) ℝ (F (v + t • EuclideanSpace.single j 1)))
      (f' := EuclideanSpace.equiv (Fin 3) ℝ _) (hasDerivAt_pi.2 fun i => ?_) |>.congr_deriv
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply _)
    fin_cases j <;> fin_cases i <;> simp [F]
    · exact h2.mul_const (v 1 - 2⁻¹)
    · exact h2.neg
    · refine (h2.fun_mul ((((hid.const_add (v 0)).const_sub 1)).sub_const 2⁻¹)).congr_deriv ?_
      simp [sub_eq_add_neg]
    · refine (h2.fun_mul ((hid.const_add (v 1)).sub_const 2⁻¹)).congr_deriv ?_
      simp
    · exact h2.neg
    · exact h2.mul_const (1 - v 0 - 2⁻¹)
  obtain ⟨σ₀, h₀⟩ := key 0
  obtain ⟨σ₁, h₁⟩ := key 1
  have hfam : (fun j : Fin 2 => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
      (facePoint (y 0, y 1)).1) v (EuclideanSpace.single j 1)) =
      ![!₂[σ₀ * (v 1 - 2⁻¹), -σ₀, σ₀ * (1 - v 0 - 2⁻¹) - S v],
        !₂[σ₁ * (v 1 - 2⁻¹) + S v, -σ₁, σ₁ * (1 - v 0 - 2⁻¹)]] := by
    funext j
    rw [hF]
    fin_cases j
    exacts [h₀, h₁]
  have hv : (facePoint (v 0, v 1)).1 = F v := congrFun hF v
  erw [hfam]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_zero, Fin.cons_succ]
  have hp : 0 < S v := inv_pos.2 (hpos v)
  have := pow_pos hp 3
  simp [hv, F]
  nlinarith

/-- The face of the cube as a disc in the round sphere. -/
def faceDisc : PlaneDisc StereoSphere.extended.surface where
  toFun v := facePoint (v 0, v 1)
  injective v w h := by
    have h := injective_facePoint h
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  contMDiff := contMDiff_faceDisc
  preserves := preserves_faceDisc

end Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} {S' : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface S'.surface}
  {c : ℝ × ℝ × ℝ → W.carrier}

/-- The graph `R` shows the drawing `Q` in the layer `c`. -/
def Shows (c : ℝ × ℝ × ℝ → W.carrier) (Q : RibbonDiagramB C .unit Y)
    (R : CobordismGraph (S := .empty) (S' := S') W) : Prop :=
  R.figure = Figure.image (𝓡∂ (2 + 1)) c (openPart Q.figure)

/-- Drawings below vertical ribbons satisfy every linear relation between their values. -/
theorem isSkeinRelation_shows {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hc : IsLayerChart W c) {n : ℕ}
    {X : Fin n → FreeMonoidalCategory (C × Bool)} (a : Fin n → k)
    (P : ∀ i, RibbonDiagramB C FreeMonoidalCategory.unit (X i)) (U : ∀ i, RibbonDiagramB C (X i) Y)
    (R : Fin n → CobordismGraph (S := .empty) (S' := S') W)
    (hR : ∀ i, Shows c (((RibbonDiagramB.id _).comp (P i)).comp ((U i).comp (.id Y))) (R i))
    (h : ∑ i, a i • ((P i).comp (U i)).eval θ = 0) :
    IsSkeinRelation θ a R := by
  obtain ⟨h, hs, hpos, hI, ε, hε, hh⟩ := exists_affineHeights (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  choose D hD using fun i => ((P i).comp (U i)).isDrawn
  have hfig : ∀ i, openPart (((RibbonDiagramB.id _).comp (P i)).comp ((U i).comp (.id Y))).figure =
      openPart (((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true)) ⊔
        (D i).figure.map (heightMap h) := fun i => by
    rw [figure_below_id hε hh hs, openPart_sup, ← hD, openPart_map_heightMap _ hI]
  obtain ⟨DY, hDY⟩ := (RibbonDiagramB.id Y).isDrawn
  have hempty : (((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true)).2 = ∅ :=
    (congrArg _ (image_empty _)).trans (image_empty _)
  have key := fun i => hc.part_image_sup ((contDiff_heightMap hs).differentiable (by simp))
    (fun p => hI p.2.2) (D i).figure_subset_cube.1
    (by
      rintro w hw _ ⟨q, rfl⟩
      exact interior_subset (openCube_subset_interior_cube ((D i).figure_subset_cube.2 w hw q)))
    (G := openPart (((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true)))
    (fun z hz => openCube_subset_layer hz.2) (fun w hw => (hempty.le hw).elim)
    (fun z hz ⟨u, hu, e⟩ => by
      obtain ⟨DU, hDU⟩ := (U i).isDrawn
      have hz' : z.1.2.2 ≤ 3 / 4 := by
        rw [← e]
        refine ((strictMono_of_deriv_pos hpos).monotone (mem_Icc_space_iff.1 hu).2.2.2).trans ?_
        rw [hh 1 ⟨by linarith, by linarith⟩]
        norm_num
      have h₁ := DU.mem_map_slab_of_mem_map_squeeze_true DY (hDY ▸ hz.1) hz'
      rw [hDU, show (((U i).figure.map (squeeze false)).map (squeeze true)) = _ from
        (map_squeeze_heightMap hε hh hs (U i) true).symm] at h₁
      rw [hD]
      exact (Figure.map_sup _ _ _).ge.1 (Or.inr h₁))
    (fun w hw => (hempty.le hw).elim)
  refine ⟨_, _, _, D, fun i => (P i).comp (U i), hc.isOrientedCube (contDiff_heightMap hs)
    (fun p => hI p.2.2) (fun p => preservesAt_heightMap (hs.differentiable (by simp) _) (hpos _))
    (heightMap_injective (strictMono_of_deriv_pos hpos).injective), fun i j => ?_, fun i => ?_,
    fun i => ⟨D i, .refl _, hD i⟩, ‹_›⟩
  · show ManifoldFigure.part (R i).figure _ = ManifoldFigure.part (R j).figure _
    rw [hR i, hR j, hfig, hfig]
    exact (key i).2.trans (key j).2.symm
  · show ManifoldFigure.part (R i).figure _ = _
    rw [hR i, hfig]
    exact (key i).1

section Map

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S₁ S₂ : DecoratedSurface C}, DecoratedCobordism S₁ S₂ → (S S₁ ⟶ S S₂)}
  (hcalc : ∀ {S₁ S₂ : DecoratedSurface C} (M N : DecoratedCobordism S₁ S₂),
    IsEqualInCalculus k θ M N → map M = map N)

include hcalc

/-- Drawings in one layer with the same value have the same map. -/
theorem map_eq_of_eval_eq (hc : IsLayerChart W c) {X X' : FreeMonoidalCategory (C × Bool)}
    (P : RibbonDiagramB C .unit X) (U : RibbonDiagramB C X Y) (P' : RibbonDiagramB C .unit X')
    (U' : RibbonDiagramB C X' Y) (h : (P.comp U).eval θ = (P'.comp U').eval θ)
    {R R' : CobordismGraph (S := .empty) (S' := S') W}
    (hR : Shows c (((RibbonDiagramB.id _).comp P).comp (U.comp (.id Y))) R)
    (hR' : Shows c (((RibbonDiagramB.id _).comp P').comp (U'.comp (.id Y))) R') :
    map (S₁ := .empty) (S₂ := S') ⟨W, R, 0⟩ = map (S₁ := .empty) (S₂ := S') ⟨W, R', 0⟩ := by
  have hrel := isSkeinRelation_shows (θ := θ) hc (X := ![X, X']) (![1, -1] : Fin 2 → k)
    (Fin.cons P (Fin.cons P' finZeroElim)) (Fin.cons U (Fin.cons U' finZeroElim)) ![R, R']
    (Fin.forall_fin_two.2 ⟨hR, hR'⟩) (by
      rw [Fin.sum_univ_two]
      show (1 : k) • (P.comp U).eval θ + (-1 : k) • (P'.comp U').eval θ = 0
      rw [h]
      simp)
  exact hcalc _ _ ⟨BordismB.Equiv.refl _, Submodule.subset_span (Or.inr ⟨W, 0, 2, ![1, -1], _,
    hrel, by simp [sub_eq_add_neg]⟩)⟩

end Map

section Up

/-- The drawing `Q`, pushed into the upper half. -/
def up (Q : RibbonDiagramB C .unit Y) : RibbonDiagramB C .unit Y :=
  (RibbonDiagramB.id .unit).comp Q

/-- The drawing `P` below vertical ribbons. -/
def low (P : RibbonDiagramB C .unit Y) : RibbonDiagramB C .unit Y :=
  (up P).comp (.id Y)

theorem figure_id_comp_id (Y : FreeMonoidalCategory (C × Bool)) :
    ((RibbonDiagramB.id Y).comp (.id Y)).figure =
      (RibbonDiagramB.id Y : RibbonDiagramB C Y Y).figure :=
  cylinder_sup _

theorem figure_low (P : RibbonDiagramB C .unit Y) :
    (low P).figure =
      (((RibbonDiagramB.id _).comp P).comp ((RibbonDiagramB.id Y).comp (.id Y))).figure :=
  congrArg (((RibbonDiagramB.id _).comp P).figure.map (squeeze false) ⊔ Figure.map (squeeze true) ·)
    (figure_id_comp_id Y).symm

theorem figure_up_low (P : RibbonDiagramB C .unit Y) :
    (up (low P)).figure =
      (((RibbonDiagramB.id _).comp (.id _)).comp ((up P).comp (.id Y))).figure :=
  congrArg (Figure.map (squeeze false) · ⊔ (low P).figure.map (squeeze true))
    (figure_id_comp_id _).symm

theorem squeeze_mem_layer {p : ℝ × ℝ × ℝ} (hp : p ∈ layer) : squeeze true p ∈ layer := by
  obtain ⟨h₀, h₁⟩ := hp
  constructor <;> simp only [squeeze, level, if_true] <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The upper half of a layer is a layer. -/
theorem isLayerChart_comp_squeeze (hc : IsLayerChart W c) :
    IsLayerChart W (c ∘ squeeze true) where
  contMDiffOn := hc.contMDiffOn.comp (contDiff_squeeze true).contMDiff.contMDiffOn
    fun _ hp => squeeze_mem_layer hp
  injOn p hp q hq e := by
    have h := hc.injOn (squeeze_mem_layer hp) (squeeze_mem_layer hq) e
    simp only [squeeze, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.2.2]))
  preservesAt p hp := by
    have hd : HasDerivAt (fun t : ℝ => (level true + t) / 2) (1 / 2) p.2.2 :=
      ((hasDerivAt_id _).const_add _).div_const 2
    exact (hc.preservesAt _ (squeeze_mem_layer hp)).comp
      (preservesAt_heightMap hd.differentiableAt (by rw [hd.deriv]; norm_num))
      (hc.mdifferentiableAt (squeeze_mem_layer hp))
      ((contDiff_squeeze true).differentiable (by simp) p).mdifferentiableAt

/-- A drawing in the upper half is the same drawing in the upper layer. -/
theorem image_openPart_up (hc : IsLayerChart W c) (Q : RibbonDiagramB C .unit Y) :
    Figure.image (𝓡∂ (2 + 1)) c (openPart (up Q).figure) =
      Figure.image (𝓡∂ (2 + 1)) (c ∘ squeeze true) (openPart Q.figure) := by
  obtain ⟨D, hD⟩ := Q.isDrawn
  have h₀ : (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB C _ _).figure = ⊥ :=
    Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
  have h₁ : (up Q).figure = D.figure.map (squeeze true) := by
    show (RibbonDiagramB.id _).figure.map (squeeze false) ⊔ Q.figure.map (squeeze true) = _
    rw [h₀, (Figure.map_eq_bot_iff _ _).2 rfl, bot_sup_eq, hD]
  have h₂ : openPart (D.figure.map (squeeze true)) = (openPart D.figure).map (squeeze true) := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      obtain h | ⟨_ | _, a, ha, e⟩ := mem_openCube_or_face D (D.fst_mem_support_of_mem_figure hw)
      · exact ⟨w, ⟨hw, h⟩, rfl⟩
      · exact ha.elim
      · refine absurd hz.2.2 ?_
        show ¬(squeeze true w.1).2.2 < 1
        rw [e]
        norm_num [squeeze, level]
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hz.1, (squeeze_mem_layer hz.2 :)⟩
  have h₃ := map_image_openPart (isLayerChart_comp_squeeze hc) (j := id) (c' := c)
    (s := squeeze true) (fun _ _ => mdifferentiableAt_id)
    (fun p hp => hc.mdifferentiableAt (squeeze_mem_layer hp))
    ((contDiff_squeeze true).differentiable (by simp)) (fun _ _ => rfl) D.figure
    fun w hw q => openCube_subset_layer (D.figure_subset_cube.2 w hw q)
  rw [h₁, h₂, ← h₃, BordismFigure.map_id_eq, hD]

theorem image_openPart_iterate (j : ℕ) : ∀ {c : ℝ × ℝ × ℝ → W.carrier} (_ : IsLayerChart W c)
    (Q : RibbonDiagramB C .unit Y), IsLayerChart W (c ∘ (squeeze true)^[j]) ∧
      Figure.image (𝓡∂ (2 + 1)) c (openPart (up^[j] Q).figure) =
        Figure.image (𝓡∂ (2 + 1)) (c ∘ (squeeze true)^[j]) (openPart Q.figure) := by
  induction j with
  | zero => exact fun hc Q => ⟨hc, rfl⟩
  | succ j ih =>
    intro c hc Q
    obtain ⟨h, e⟩ := ih (isLayerChart_comp_squeeze hc) Q
    rw [Function.iterate_succ', Function.iterate_succ']
    exact ⟨h, (image_openPart_up hc _).trans e⟩

end Up

section Chain

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S₁ S₂ : DecoratedSurface C}, DecoratedCobordism S₁ S₂ → (S S₁ ⟶ S S₂)}
  (hcalc : ∀ {S₁ S₂ : DecoratedSurface C} (M N : DecoratedCobordism S₁ S₂),
    IsEqualInCalculus k θ M N → map M = map N)

include hcalc

/-- A drawing may be pushed up in its layer. -/
theorem map_eq_of_iterate_up (P : RibbonDiagramB C .unit Y) (j : ℕ) :
    ∀ {c : ℝ × ℝ × ℝ → W.carrier} (_ : IsLayerChart W c)
      (_ : ∀ Q : RibbonDiagramB C .unit Y, ∃ R : CobordismGraph (S := .empty) (S' := S') W,
        Shows c Q R) {R R' : CobordismGraph (S := .empty) (S' := S') W},
      Shows c (low P) R → Shows c (up^[j] (low P)) R' →
        map (S₁ := .empty) (S₂ := S') ⟨W, R, 0⟩ = map (S₁ := .empty) (S₂ := S') ⟨W, R', 0⟩ := by
  induction j with
  | zero =>
    intro c hc hex R R' hR hR'
    refine map_eq_of_eval_eq hcalc hc P (.id Y) P (.id Y) rfl ?_ ?_
    · exact hR.trans (congrArg (fun F => Figure.image _ c (openPart F)) (figure_low P))
    · exact hR'.trans (congrArg (fun F => Figure.image _ c (openPart F)) (figure_low P))
  | succ j ih =>
    intro c hc hex R R' hR hR'
    obtain ⟨R₁, hR₁⟩ := hex (up (low P))
    refine (map_eq_of_eval_eq hcalc hc P (.id Y) (.id _) (up P) (by
        show P.eval θ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ P.eval θ
        simp)
      (hR.trans (congrArg (fun F => Figure.image _ c (openPart F)) (figure_low P)))
      (hR₁.trans (congrArg (fun F => Figure.image _ c (openPart F)) (figure_up_low P)))).trans ?_
    refine ih (isLayerChart_comp_squeeze hc) (fun Q => ?_) (R := R₁)
      (hR₁.trans (image_openPart_up hc _)) ?_
    · obtain ⟨R₂, hR₂⟩ := hex (up Q)
      exact ⟨R₂, hR₂.trans (image_openPart_up hc _)⟩
    · rw [Function.iterate_succ_apply'] at hR'
      exact hR'.trans (image_openPart_up hc _)

end Chain

section Ball

variable (M₀ : CGP.UnitBall.Model)

theorem isLayerChart_faceChart : IsLayerChart M₀.W (faceChart M₀) :=
  ⟨contMDiffOn_faceChart M₀, injOn_faceChart M₀, fun _ hp => preservesAt_faceChart M₀ hp⟩

/-- Near the sphere the cube in the ball is the collar. -/
theorem collarChart_eq_faceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ layer) :
    faceDisc.collarChart M₀.W (fun t => 2 * (1 - t)) ((squeeze true)^[5] p) =
      faceChart M₀ ((squeeze true)^[4] p) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨h₀, h₁⟩ : 0 < t ∧ t < 1 := hp
  have e₅ : (squeeze true)^[5] (x, y, t) = (x, y, 1 - (1 - t) / 32) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id_eq, squeeze, level,
      if_true]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  have e₄ : (squeeze true)^[4] (x, y, t) = (x, y, 1 - (1 - t) / 16) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id_eq, squeeze, level,
      if_true]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  have hmem : ((x, y, 1 - (1 - t) / 16) : ℝ × ℝ × ℝ) ∈ coneSlab :=
    ⟨by linarith, by linarith⟩
  have hu : 2 * (1 - (1 - (1 - t) / 32)) = (1 - t) / 16 := by ring
  have hc : (Manifold.halfLineMk ((1 - t) / 16)).1 0 = (1 - t) / 16 := by
    simp [Manifold.halfLineMk]
    linarith
  rw [e₅, e₄]
  refine M₀.isSpaceModel.2.1 ?_
  show M₀.ι
      (M₀.W.outCollar (Manifold.halfLineMk (2 * (1 - (1 - (1 - t) / 32))), facePoint (x, y))) =
    M₀.ι (faceChart M₀ (x, y, 1 - (1 - t) / 16))
  rw [hu, faceChart, ι_ballChart M₀ (turnSpace_mem_coneSlab hmem),
    M₀.ι_outCollar _ (by rw [hc]; linarith), hc, ballCone_eq]
  simp [coneTime, spacePoint, facePoint, squarePoint, quarterTurn, turnSpace]

variable (Q : RibbonDiagramB C .unit Y)

/-- A drawing pushed up far enough in the collar lies in the cube of the ball. -/
theorem image_collarChart_eq :
    Figure.image (𝓡∂ (2 + 1)) (faceDisc.collarChart M₀.W fun t => 2 * (1 - t))
        (openPart (up^[5] Q).figure) =
      Figure.image (𝓡∂ (2 + 1)) (faceChart M₀) (openPart (up^[4] Q).figure) := by
  obtain ⟨D, hD⟩ := Q.isDrawn
  obtain ⟨h₁, e₁⟩ := image_openPart_iterate (S' := faceSphere (RibbonDiagramB.boundary Y))
    (W := M₀.W) 5 (PlaneDisc.isLayerChart_collar StereoSphere.extended faceDisc M₀.W two_pos) Q
  obtain ⟨h₂, e₂⟩ := image_openPart_iterate (S' := faceSphere (RibbonDiagramB.boundary Y))
    (W := M₀.W) 4 (isLayerChart_faceChart M₀) Q
  have h₃ := map_image_openPart h₁ (j := id) (c' := faceChart M₀ ∘ (squeeze true)^[4])
    (s := id) (fun _ _ => mdifferentiableAt_id)
    (fun p hp => h₂.mdifferentiableAt hp)
    differentiable_id (fun p hp => collarChart_eq_faceChart M₀ hp) D.figure
    fun w hw q => openCube_subset_layer (D.figure_subset_cube.2 w hw q)
  rw [BordismFigure.map_id_eq, Figure.map_id, hD] at h₃
  exact e₁.trans (h₃.trans e₂.symm)

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S₁ S₂ : DecoratedSurface C}, DecoratedCobordism S₁ S₂ → (S S₁ ⟶ S S₂)}
  (hcalc : ∀ {S₁ S₂ : DecoratedSurface C} (M N : DecoratedCobordism S₁ S₂),
    IsEqualInCalculus k θ M N → map M = map N)

include hcalc

/-- **A drawing in the collar of the ball** has the vector of the ball with its value on a
coupon. -/
theorem map_collarGraph (P : RibbonDiagramB C .unit Y)
    {H : Diagram Boundary.empty (RibbonDiagramB.boundary Y)} (hH : H.figure = (low P).figure) :
    map (S₁ := .empty) (S₂ := faceSphere (RibbonDiagramB.boundary Y))
        ⟨M₀.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M₀.W two_pos H, 0⟩ =
      map (drawnBall M₀ (couponDrawing (.id Y) (P.eval θ))) := by
  let G (D : Diagram Boundary.empty (RibbonDiagramB.boundary Y)) :
      CobordismGraph (S := .empty) (S' := faceSphere (RibbonDiagramB.boundary Y)) M₀.W :=
    PlaneDisc.collarGraph StereoSphere.extended faceDisc M₀.W two_pos D
  have hG (D : Diagram Boundary.empty (RibbonDiagramB.boundary Y)) (Q : RibbonDiagramB C .unit Y)
      (h : D.figure = Q.figure) :
      Shows (faceDisc.collarChart M₀.W fun t => 2 * (1 - t)) Q (G D) :=
    (PlaneDisc.figure_collarGraph ..).trans
      (congrArg (fun F => Figure.image _ (faceDisc.collarChart M₀.W _) (openPart F)) h)
  have hF (D : Diagram Boundary.empty (RibbonDiagramB.boundary Y)) (Q : RibbonDiagramB C .unit Y)
      (h : D.figure = Q.figure) : Shows (faceChart M₀) Q (drawnGraph M₀ D) :=
    (figure_drawnGraph M₀ D).trans (by rw [← h]; rfl)
  have hc := isLayerChart_faceChart M₀
  refine (map_eq_of_iterate_up hcalc P 5
    (PlaneDisc.isLayerChart_collar StereoSphere.extended faceDisc M₀.W two_pos)
    (fun Q => ⟨G (drawing Q), hG _ _ (figure_drawing Q)⟩) (hG H _ hH)
    (hG (drawing (up^[5] (low P))) _ (figure_drawing _))).trans ?_
  refine (map_eq_of_iterate_up hcalc P 4 hc
    (fun Q => ⟨drawnGraph M₀ (drawing Q), hF _ _ (figure_drawing Q)⟩)
    (hF (drawing (low P)) _ (figure_drawing _))
    ((hG (drawing (up^[5] (low P))) _ (figure_drawing _)).trans
      (image_collarChart_eq M₀ _))).symm.trans ?_
  refine map_eq_of_eval_eq hcalc hc P (.id Y) (.id _)
    ((RibbonDiagramB.coupon .unit Y (P.eval θ)).comp (.id Y)) ?_
    ((hF _ _ (figure_drawing _)).trans
      (congrArg (fun F => Figure.image _ (faceChart M₀) (openPart F)) (figure_low P)))
    ((hF _ _ (figure_couponDrawing _ _)).trans
      (congrArg (fun F => Figure.image _ (faceChart M₀) (openPart F)) ?_))
  · show P.eval θ ≫ 𝟙 _ = 𝟙 _ ≫ P.eval θ ≫ 𝟙 _
    simp
  · exact congrArg (Figure.map (squeeze false) · ⊔ Figure.map (squeeze true) _)
      (figure_id_comp_id _).symm

end Ball

section Cylinder

variable (M₀ : CGP.UnitBall.Model) {k : Type v} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The cylinder over the sphere with the drawing `T`. -/
def faceCylinder (T : RibbonDiagramB C X Y) :
    DecoratedCobordism (faceSphere (RibbonDiagramB.boundary X))
      (faceSphere (RibbonDiagramB.boundary Y)) where
  toBordismB := .cylinder _
  graph := PlaneDisc.cylinderGraph StereoSphere.extended faceDisc
    exists_isCylinderReparam.choose_spec (drawing (T.comp (.id Y)))
  weight := 0

variable {S : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S₁ S₂ : DecoratedSurface C}, DecoratedCobordism S₁ S₂ → (S S₁ ⟶ S S₂)}
  {μ : ∀ S₁ S₂ : DecoratedSurface C, S S₁ ⊗ S S₂ ≅ S (S₁.sum S₂)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ S DecoratedSurface.empty} (hZ : IsGraphFunctor S map μ ε)
  (hcalc : ∀ {S₁ S₂ : DecoratedSurface C} (M N : DecoratedCobordism S₁ S₂),
    IsEqualInCalculus k θ M N → map M = map N)

include hZ hcalc

/-- **A cylinder with a drawing carries balls to balls.** -/
theorem map_drawnBall_comp (T : RibbonDiagramB C X Y) (v : 𝟙_ C ⟶ obj X) :
    map (drawnBall M₀ (couponDrawing (.id X) v)) ≫ map (faceCylinder T) =
      map (drawnBall M₀ (couponDrawing (.id Y) (v ≫ T.eval θ))) := by
  let P : RibbonDiagramB C .unit X := .coupon .unit X v
  let M : DecoratedCobordism .empty (faceSphere (RibbonDiagramB.boundary X)) :=
    ⟨M₀.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M₀.W one_pos (drawing (up P)), 0⟩
  have key : ∀ {Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y),
      map M ≫ map (faceCylinder T) =
        map (drawnBall M₀ (couponDrawing (.id Y) (v ≫ T.eval θ))) := fun {Y} T => by
    obtain ⟨H, hH⟩ := (drawing (up P)).exists_isStack (drawing (T.comp (.id Y)))
    have hH' := Diagram.isStack_iff.1 hH
    rw [figure_drawing, figure_drawing] at hH'
    refine (hZ.map_comp M (faceCylinder T) ⟨M₀.W, PlaneDisc.collarGraph StereoSphere.extended
      faceDisc M₀.W two_pos H, 0⟩ (PlaneDisc.isGluing_collarGraph StereoSphere.extended faceDisc
        M₀.W exists_isCylinderReparam.choose_spec hH 0)).symm.trans ?_
    refine (map_eq_of_eval_eq hcalc
      (PlaneDisc.isLayerChart_collar StereoSphere.extended faceDisc M₀.W two_pos) P T
      (P.comp T) (.id Y) ?_
      ((PlaneDisc.figure_collarGraph ..).trans
        (congrArg (fun F => Figure.image _ (faceDisc.collarChart M₀.W _) (openPart F)) hH'))
      ((PlaneDisc.figure_collarGraph ..).trans
        (congrArg (fun F => Figure.image _ (faceDisc.collarChart M₀.W _) (openPart F))
          ((figure_drawing (low (P.comp T))).trans (figure_low _))))).trans
      (map_collarGraph M₀ hcalc (P.comp T) (figure_drawing _))
    exact (Category.comp_id _).symm
  have e := key (.id X)
  rw [hZ.map_id _ (faceCylinder (.id X)) (PlaneDisc.isMappingCylinder_cylinderGraph
    StereoSphere.extended faceDisc _ ((figure_drawing _).trans (cylinder_sup _))),
    Category.comp_id] at e
  rw [← key T, e]
  congr 4
  exact (Category.comp_id v).symm

end Cylinder

end RefinedNotions.InvariantStates
