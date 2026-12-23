/-
The value of a ribbonised foam in the 3-sphere.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.CGP.Modification.DiscWinding
import Canon.Lemmas.DefectTQFT.Orbifold.Networks
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Along
import Canon.Lemmas.DefectTQFT.Orbifold.Triangles
import Canon.Lemmas.Supplements.OrbifoldSphere.FigureParts
import Canon.Lemmas.Supplements.OrbifoldSphere.UprightCube
import Canon.Lemmas.RibbonDiagram.SquareShape
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Ribbonised foams with the value of their lines and points

The foam dual to the boundary of the 4-simplex is drawn in one chart of the 3-sphere.  When the
points of its discs carry the identity, it has a ribbonisation with the value of the diagram of its
lines and points.

## Main results

* `Supplements.exists_isRibbonisation_presentedVal_eq`.
-/

open scoped Topology
open BordismB CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DefectTQFT
  DefectTQFT.SphereDual FurtherNotions.CubeReplace

noncomputable section

universe w v u

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Diagram

open scoped Manifold

variable [RightRigidCategory C]

/-- The ribbons along the dual lines go up at some of their points. -/
theorem exists_deriv_strand_pos {I : Finset (Fin 10)} (K : (graph I).Colouring C)
    (r : Fin I.card) : ∃ s ∈ Ioo (0 : ℝ) 1, 0 < (deriv ((diagram K).strand r) s).2.2 := by
  have hc : Continuous fun s => (deriv ((diagram K).strand r) s).2.2 :=
    (((diagram K).strand_contDiff r).continuous_deriv (by simp)).snd.snd
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (deriv ((diagram K).strand r) s).2.2 :=
    continuousAt_const.eventually_lt hc.continuousAt (deriv_curve_pos _)
  exact (Filter.Eventually.and (p := (· ∈ Ioo (0 : ℝ) 1)) (Ioo_mem_nhdsGT one_pos)
    (h.filter_mono nhdsWithin_le_nhds)).exists

/-- The figure of a diagram put into the 3-sphere. -/
theorem figure_inSphere (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (T : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (inSphere A A' T).figure = Figure.image (𝓡∂ (2 + 1)) FurtherTheory.DualSphere.chart T.figure :=
  (iSup_pos univ_nonempty).trans (congrArg _ (Prod.ext (sep_eq_self_iff_mem_true.2 fun _ hz =>
    support_subset_openCube_of_pts_eq_empty T rfl rfl (T.fst_mem_support_of_mem_figure hz)) rfl))

end Diagram

variable [BraidedCategory C]

/-- The unit acts as the identity through the two factors of an action of `A ⊗ A`. -/
theorem one_actFactor {A M : C} [MonObj A] {r : M ⊗ (A ⊗ A) ⟶ M}
    (hr : M ◁ η[A ⊗ A] ≫ r = (ρ_ M).hom) : M ◁ η[A] ≫ actFactorFst r = (ρ_ M).hom ∧
      M ◁ η[A] ≫ actFactorSnd r = (ρ_ M).hom := by
  have hι : IsMonHom η[A] := ⟨by simp [MonObj.one_def], by
    simp [MonObj.mul_def, MonoidalCategory.tensorHom_def, unitors_equal]⟩
  have key (j : A ⟶ A ⊗ A) (hj : η[A] ≫ j = η[A ⊗ A]) : M ◁ η[A] ≫ M ◁ j ≫ r = (ρ_ M).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hj, hr]
  exact ⟨key _ (IsMonHom.one_hom ((ρ_ A).inv ≫ A ◁ η[A])),
    key _ (IsMonHom.one_hom ((λ_ A).inv ≫ η[A] ▷ A))⟩

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- A line with networks whose points carry the identity has the value of the line. -/
theorem eval_lineWithNetworks {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
    (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (𝟙 D.A) (N e) 1) (L : D.LineLabel) (F : t.toTriangulation.Simplex 2) :
    RibbonDiagramB.eval θ (D.lineWithNetworks t f N L F) = 𝟙 _ := by
  obtain ⟨E, hE, h⟩ := D.exists_lineWithNetworks_eq t f (fun _ => ⟨by simp, by simp⟩) hN L F
  have h1 := one_actFactor L.2.actRight_one
  have hp : ∀ i, D.actOnLine L i (𝟙 D.A) = 𝟙 L.1 := fun i => by
    fin_cases i
    exacts [actRightBy_id h1.2, actLeftBy_id L.2.one_actLeft, actRightBy_id h1.1]
  simp only [hp, ite_self, Category.comp_id] at h
  rw [hE]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans h)

section Sphere

open scoped Manifold

variable [MonoidalPreadditive C]

/-- **A ribbonised foam with the value of its lines and points.** -/
theorem exists_isRibbonisation_presentedVal_eq (hθ : TensorCat.IsRibbon θ)
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    {m : SphereModel.bordism.toTriangulation.Simplex 2 → D.LineLabel}
    {a : SphereModel.bordism.toTriangulation.Simplex 3 → Arrow C}
    {I : Finset (Fin 10)} (hI : ∀ r, r ∈ I) (K : (graph I).Colouring C)
    (hm : ∀ r, K.ribbon r = (m (ribbonLine I r)).1)
    (ha : ∀ c, Arrow.mk (K.coupon c) = a (cell c)) :
    ∃ T : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.IsRibbonisation (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism m
        (fun _ => 𝟙 D.A) a (inSphere A A' T) ∧
      T.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
        (diagram K).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty := by
  let T₀ := diagram K
  let line : Fin I.card ≃ SphereModel.bordism.toTriangulation.Simplex 2 :=
    Equiv.ofBijective (ribbonLine I) ⟨(ribbonLine I).injective, fun F => by
      obtain ⟨r, rfl⟩ := ridge.surjective F
      exact ridge_mem_range_ribbonLine.2 (hI r)⟩
  have : Finite (SphereModel.bordism.toTriangulation.Simplex 2) := Finite.of_equiv _ line
  -- disjoint upright cubes about the lines
  choose s hs hup using exists_deriv_strand_pos K
  obtain ⟨N, hN, hNd⟩ := (finite_range fun r => T₀.strand r (s r)).t2_separation
  have hcube : ∀ r, T₀.strand r (s r) ∈ openCube := fun r =>
    T₀.strand_mem_openCube r _ (Ioo_subset_Icc_self (hs r)) fun e he =>
      absurd he (not_isFree (I := I) (r, e))
  choose Φ hΦ hΦN hΦo hΦi hΦu hΦs hΦm using fun r => exists_uprightCube T₀ r (hs r)
    ((congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (one_smul ℝ (deriv (T₀.strand r) (s r)))).symm ▸ hup r)
    (isOpen_openCube.inter (hN (T₀.strand r (s r))).2) ⟨hcube r, (hN _).1⟩
  have hd : Pairwise fun F F' => Disjoint (Φ (line.symm F) '' Icc 0 1)
      (Φ (line.symm F') '' Icc 0 1) := fun F F' hne => by
    refine (hNd (mem_range_self (line.symm F)) (mem_range_self (line.symm F')) fun e => hne ?_).mono
      (image_subset_iff.2 fun p _ => (hΦN _ p).2) (image_subset_iff.2 fun p _ => (hΦN _ p).2)
    exact line.symm.injective (T₀.strand_injective _ _ _ _ (Ioo_subset_Icc_self (hs _))
      (Ioo_subset_Icc_self (hs _)) e).1
  -- the networks
  choose f hf using exists_triangle SphereModel.bordism
  let N' : SphereModel.bordism.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true)) :=
    fun _ => RibbonDiagramB.coupon _ _ (𝟙 D.A)
  have hN' : ∀ e, IsNetwork (𝟙 D.A) (N' e) 1 := fun _ _ _ _ _ h _ _ => h
  choose E hE using fun F => RibbonDiagramB.isDrawn_id (FreeMonoidalCategory.of ((m F).1, true))
  choose G hG using fun F =>
    (D.lineWithNetworks SphereModel.bordism f N' (m F) F).isDrawn
  have hline : ∀ F, ribbonLine I (line.symm F) = F := line.apply_symm_apply
  have hin : ∀ F, MeetsIn T₀.figure (Φ (line.symm F)) (E F).figure := fun F => by
    have h := hΦm (line.symm F)
    rw [show T₀.colouring.ribbon (line.symm F) = (m F).1 from
      (hm _).trans (congrArg (fun F => (m F).1) (hline F))] at h
    rwa [hE]
  have hup' : ∀ F c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (Φ (line.symm F) ∘ (G F).plaque c) q (0, 1)).2.2 := fun F c q hq => by
    obtain ⟨-, d, hd, h⟩ := RibbonDiagramB.fderiv_plaque_of_figure (hG F) c hq
    have h1 := ((hΦ (line.symm F)).differentiable (by simp) ((G F).plaque c q)).hasFDerivAt.comp q
      (((G F).plaque_contDiff c).differentiable (by simp) q).hasFDerivAt
    have h2 : ((0 : ℝ), (0 : ℝ), d) = d • (0, 0, 1) := by simp
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, h, h2, map_smul]
    exact mul_pos hd (hΦu _ _ (openCube_subset_Icc ((G F).plaque_mem_openCube c q hq)))
  have hval : ∀ F, (E F).presentedVal hθ (RibbonDiagramB.isCentred_boundary _)
      (RibbonDiagramB.isCentred_boundary _) = (G F).presentedVal hθ
        (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _) := fun F => by
    refine (RibbonDiagramB.hasValue_presentedVal hθ _ (E F) (hE F)).trans
      (Eq.trans ?_ (RibbonDiagramB.hasValue_presentedVal hθ _ (G F) (hG F)).symm)
    rw [eval_lineWithNetworks D _ f hN']
    rfl
  obtain ⟨T, hT, hv⟩ := exists_replaced_all hθ (Φ := fun F => Φ (line.symm F)) (fun F => hΦ _)
    (fun F => hΦi _) (fun F x _ => (hΦN _ x).1)
    (fun F x _ => det3_fderiv_pos_of_preservesAt_space (hΦo _ x)) hd Boundary.isCentred_empty
    Boundary.isCentred_empty (fun F => RibbonDiagramB.isCentred_boundary _)
    (fun F => RibbonDiagramB.isCentred_boundary _) T₀ E G hin hup' hval
  -- the new graph is a ribbonisation
  have hcoupon : ∀ w ∈ T₀.figure.2, ∀ F, Disjoint (range w.1) (Φ (line.symm F) '' Icc 0 1) :=
    fun w hw F => by
      by_contra h
      obtain ⟨v, hv, -⟩ := (hΦm (line.symm F)).2.subset ⟨hw, not_disjoint_iff_nonempty_inter.1 h⟩
      exact hv.elim
  obtain ⟨hi, ho⟩ := inside_outside_sup hd hcoupon
    (P := fun F => (G F).figure.map (Φ (line.symm F))) fun F => map_subset (G F) _
  rw [← hT] at hi ho
  let β := fun F => FurtherTheory.DualSphere.chart ∘ Φ (line.symm F)
  have hpre : ∀ F, FurtherTheory.DualSphere.chart ⁻¹' (β F '' Icc 0 1) =
      Φ (line.symm F) '' Icc 0 1 := fun F => by
    rw [image_comp, preimage_image_eq _ FurtherTheory.DualSphere.injective_chart]
  have hmap : ∀ F (U : Figure C), Figure.image (𝓡∂ (2 + 1)) FurtherTheory.DualSphere.chart
      (U.map (Φ (line.symm F))) = Figure.image (𝓡∂ (2 + 1)) (β F) U := fun F U =>
    Figure.image_map (FurtherTheory.DualSphere.contMDiff_chart.mdifferentiable (by simp))
      ((hΦ _).differentiable (by simp)) U
  refine ⟨T, ⟨inSphere A A' T₀, line, cell, f, N', β, isAlongDual_diagram A A' K, hm, ha,
    fun e => ⟨hf e, hN' e⟩, fun F => ⟨⟨?_, ?_, ?_⟩, ⟨univ_nonempty, s (line.symm F), ?_, ?_, ?_⟩,
      ?_, ?_⟩, ?_, ?_⟩, hv⟩
  · exact FurtherTheory.DualSphere.contMDiff_chart.comp (hΦ _).contMDiff
  · exact fun p => (FurtherTheory.DualSphere.preserves_chart _).comp (hΦo _ p)
      (FurtherTheory.DualSphere.contMDiff_chart.mdifferentiable (by simp) _)
      ((hΦ _).differentiable (by simp) p).mdifferentiableAt
  · exact FurtherTheory.DualSphere.injective_chart.injOn.comp (hΦi _) (mapsTo_univ _ _)
  · exact Ioo_subset_Icc_self (hs _)
  · exact hcube _
  · obtain ⟨p, hp, h⟩ := hΦs (line.symm F)
    exact ⟨p, hp, congrArg FurtherTheory.DualSphere.chart h⟩
  · rw [figure_inSphere, part_image, hpre, ← hE, ← hmap]
    exact congrArg _ (Prod.ext (hin F).1 (hin F).2)
  · rw [figure_inSphere, part_image, hpre, hi, hmap]
    exact congrArg _ (hG F)
  · exact fun F F' hne => disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, e⟩ := hx'
      exact disjoint_left.1 (hd hne) (mem_image_of_mem _ hp)
        ⟨q, hq, FurtherTheory.DualSphere.injective_chart e⟩
  · rw [figure_inSphere, figure_inSphere, part_image, part_image, preimage_compl, preimage_iUnion]
    simp only [hpre]
    rw [ho]

end Sphere

end Supplements

end
