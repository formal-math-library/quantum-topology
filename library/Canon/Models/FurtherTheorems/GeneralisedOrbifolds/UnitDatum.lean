/-
The unit object as a special orbifold datum, and the 3-sphere with its foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Canon.Lemmas.FurtherTheory.UnitColours.Evaluation
import Canon.Lemmas.FurtherNotions.CommutativeDatum
import Canon.Lemmas.RibbonDiagram.CouponRows
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.Models.FurtherTheorems.GeneralisedOrbifolds.CouponRows

/-!
# The unit object as a special orbifold datum

The unit object of a modular category with `T = A = 𝟙` and without weights is a special orbifold
datum.  All coupons of the foam dual to a triangulation then respect the identities of the unit
object, so a Reshetikhin–Turaev theory gives the foam in the 3-sphere the number of the 3-sphere.

## Main definitions

* `DefectTQFT.OrbifoldRTTheorySanity.unitDatum`: the datum.

## Main results

* `DefectTQFT.OrbifoldRTTheorySanity.map_sphere_unitDatum`: the number of the 3-sphere with the foam.
-/

open BordismB CategoryTheory MonoidalCategory ComonObj MonObj DGGPR RibbonGraphB Set TensorCat
open DefectTQFT.SpecialOrbifoldDatum FurtherTheory.UnitColours
open FurtherNotions.CommutativeDatum (actFactorFst_mul actFactorSnd_mul)
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT.OrbifoldRTTheorySanity

attribute [local instance] FrobeniusObj.instTensorUnit

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V}

/-- The coupons of the expression respect the morphisms to the unit object. -/
def AreUnital (t : ∀ V : C, V ⟶ 𝟙_ C) (s : ∀ V : C, 𝟙_ C ⟶ V)
    {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) : Prop :=
  ∀ x ∈ RibbonDiagramB.couponRows E, IsUnital t s x

theorem areUnital_coupon {X Y : FreeMonoidalCategory (C × Bool)}
    {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y} (h : f ≫ rowMap t s Y = rowMap t s X) :
    AreUnital t s (.coupon X Y f) := by
  rintro _ rfl
  exact ⟨X, Y, f, rfl, h⟩

theorem areUnital_comp {X Y Z : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
    {F : RibbonDiagramB C Y Z} (h : AreUnital t s E) (h' : AreUnital t s F) :
    AreUnital t s (E.comp F) := fun x hx => hx.elim (h x) (h' x)

theorem areUnital_tensor {X Y X' Y' : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
    {F : RibbonDiagramB C X' Y'} (h : AreUnital t s E) (h' : AreUnital t s F) :
    AreUnital t s (E.tensor F) := fun x hx => hx.elim (h x) (h' x)

theorem areUnital_of_isNetwork (ht : t (𝟙_ C) = 𝟙 _) {X Y : FreeMonoidalCategory (C × Bool)}
    {N : RibbonDiagramB C X Y} {n : ℕ} (h : IsNetwork (𝟙 (𝟙_ C)) N n) : AreUnital t s N := by
  refine h (fun N _ => AreUnital t s N) (fun _ _ h => h.elim) (areUnital_coupon ?_)
    (areUnital_coupon ?_) (areUnital_coupon (Category.id_comp _)) areUnital_comp areUnital_tensor
  · change Δ[𝟙_ C] ≫ (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C)
    simp [ht]
  · change μ[𝟙_ C] ≫ t (𝟙_ C) = (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
    simp [ht, mul_def]

end Rows

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k}

/-- The unit object as a special orbifold datum: `A` and `T` are the unit object, the points are
identities and all weights are `1`. -/
def unitDatum (hθ : IsModular k θ) : SpecialOrbifoldDatum k θ :=
  FurtherNotions.CommutativeDatum.datum (𝟙_ C)
    ⟨MulEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hθ.1.1.unit_end,
      Algebra.algebraMap_eq_smul_one⟩
    hθ.1.2 (by
      rw [SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing]
      simp [mul_def, unitors_equal, unitors_inv_equal, hθ.1.2.1.app_unit]) (λ_ (𝟙_ C)).inv_hom_id

omit [Preadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The coactions of the unit object are its unitors. -/
theorem coaction_tensorUnit : coRight (A := 𝟙_ C) μ[𝟙_ C] = (λ_ (𝟙_ C)).inv ∧
    coLeft (A := 𝟙_ C) μ[𝟙_ C] = (λ_ (𝟙_ C)).inv := by
  constructor
  · simp only [coRight, mul_def, one_def, instTensorUnit_comul]
    monoidal
  · simp only [coLeft, mul_def, one_def, instTensorUnit_comul]
    monoidal

section Foam

variable {S S' : BordismB.ClosedOrientedManifold 2} {W : BordismB S S'}
  {τ : OrderedTriangulation S} {τ' : OrderedTriangulation S'} (T : BordismTriangulation W τ τ')
  {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V}

/-- The coupons of the lines of the foam with their networks. -/
theorem areUnital_lineWithNetworks (hθ : IsModular k θ) (ht : t (𝟙_ C) = 𝟙 _)
    (f : T.toTriangulation.Simplex 1 → T.toTriangulation.Simplex 2)
    (N : T.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of ((unitDatum hθ).A, true))
      (FreeMonoidalCategory.of ((unitDatum hθ).A, true)))
    (hN : ∀ e, AreUnital t s (N e)) (F : T.toTriangulation.Simplex 2) :
    AreUnital t s ((unitDatum hθ).lineWithNetworks T f N
      ⟨(unitDatum hθ).T, (unitDatum hθ).bimodule⟩ F) := by
  have hid : ∀ X : FreeMonoidalCategory (C × Bool), AreUnital t s (.id X) := fun _ _ h => h.elim
  have hm : μ[𝟙_ C] ≫ t (𝟙_ C) = (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
    simp [ht, mul_def]
  have hc : (λ_ (𝟙_ C)).inv ≫ (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C) := by simp [ht]
  refine areUnital_comp (hid _) (areUnital_comp (areUnital_comp ?_ (areUnital_comp ?_ ?_)) (hid _))
    <;> beta_reduce <;> split_ifs <;> try exact hid _
  · refine areUnital_comp (areUnital_coupon ?_)
      (areUnital_comp (areUnital_tensor (hid _) (hN _)) (areUnital_coupon ?_))
    · change coRight (actFactorSnd ((𝟙_ C ◁ μ[𝟙_ C]) ≫ μ[𝟙_ C])) ≫
        (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C)
      rw [actFactorSnd_mul, coaction_tensorUnit.1, hc]
    · change actFactorSnd ((𝟙_ C ◁ μ[𝟙_ C]) ≫ μ[𝟙_ C]) ≫ t (𝟙_ C) = _
      rw [actFactorSnd_mul]
      exact hm
  · refine areUnital_comp (areUnital_coupon ?_)
      (areUnital_comp (areUnital_tensor (hN _) (hid _)) (areUnital_coupon hm))
    change coLeft μ[𝟙_ C] ≫ (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C)
    rw [coaction_tensorUnit.2, hc]
  · refine areUnital_comp (areUnital_coupon ?_)
      (areUnital_comp (areUnital_tensor (hid _) (hN _)) (areUnital_coupon ?_))
    · change coRight (actFactorFst ((𝟙_ C ◁ μ[𝟙_ C]) ≫ μ[𝟙_ C])) ≫
        (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C)
      rw [actFactorFst_mul, coaction_tensorUnit.1, hc]
    · change actFactorFst ((𝟙_ C ◁ μ[𝟙_ C]) ≫ μ[𝟙_ C]) ≫ t (𝟙_ C) = _
      rw [actFactorFst_mul]
      exact hm

/-- The coupons at the points of the foam. -/
theorem isUnital_pointLabel (hθ : IsModular k θ) (σ : T.toTriangulation.Simplex 3) :
    IsUnital t s ((legFaces (T.sign σ) false).map fun _ => ((unitDatum hθ).T, true),
      (legFaces (T.sign σ) true).map fun _ => ((unitDatum hθ).T, true),
      (unitDatum hθ).pointLabel T σ) := by
  have hr : RibbonDiagramB.rowIso (.tensor (.of (𝟙_ C, true)) (.of (𝟙_ C, true))) = Iso.refl _ :=
    Iso.ext ((Category.id_comp _).trans (id_tensorHom_id _ _))
  have hl : ∀ top, (legFaces (T.sign σ) top).map (fun _ => ((unitDatum hθ).T, true)) =
      [(𝟙_ C, true), (𝟙_ C, true)] := fun top => by
    unfold legFaces
    split_ifs <;> rfl
  have ha : (unitDatum hθ).pointLabel T σ = Arrow.mk (𝟙 (𝟙_ C ⊗ 𝟙_ C)) := by
    have h : μ[𝟙_ C] ≫ Δ[𝟙_ C] = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := (λ_ (𝟙_ C)).hom_inv_id
    unfold pointLabel
    split_ifs
    exacts [congrArg Arrow.mk h, congrArg Arrow.mk h]
  rw [hl, hl, ha]
  refine ⟨.tensor (.of (𝟙_ C, true)) (.of (𝟙_ C, true)),
    .tensor (.of (𝟙_ C, true)) (.of (𝟙_ C, true)), 𝟙 _, ?_, Category.id_comp _⟩
  rw [hr]
  exact congrArg (fun f => ([(𝟙_ C, true), (𝟙_ C, true)], [(𝟙_ C, true), (𝟙_ C, true)], Arrow.mk f))
    ((Category.id_comp _).trans (Category.comp_id _))

end Foam

/-- A graph in the 3-sphere that is drawn in one chart of all of space has the number of the
3-sphere, when its colours are isomorphic to the unit object by morphisms that its coupons
respect. -/
theorem map_sphere_of_isUnital (Z : RTTheory k θ r) (hθ : θ.hom.app (𝟙_ C) = 𝟙 _)
    {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V} {X Y : DecoratedSurface C}
    (hX : (DecoratedSurface.empty : DecoratedSurface C) = X)
    (hY : (DecoratedSurface.empty : DecoratedSurface C) = Y)
    {W : BordismB X.surface Y.surface} (hW : HEq W (BordismB.sphere 2))
    (G : CobordismGraph (S := X) (S' := Y) W) (hn : G.nhd = univ)
    (hcol : ∀ z ∈ G.figure.1, t z.2.2.2 ≫ s z.2.2.2 = 𝟙 _ ∧ s z.2.2.2 ≫ t z.2.2.2 = 𝟙 _)
    (hrow : ∀ c, IsUnital t s (G.diagram.couponRow c)) :
    Z.unit.hom ≫ eqToHom (congrArg Z.obj hX) ≫ Z.map ⟨W, G, 0⟩ ≫
      eqToHom (congrArg Z.obj hY.symm) ≫ Z.unit.inv = r⁻¹ • 𝟙 _ := by
  subst hX hY
  obtain rfl := eq_of_heq hW
  obtain ⟨b, b', Λ, N, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := G
  obtain rfl : N = univ := hn
  have he : ∀ b : Boundary C,
      (∀ a ∈ b.pts, ∃ p, p ∈ (DecoratedSurface.empty : DecoratedSurface C).marks) →
        b = Boundary.empty := fun b h => by
    cases b
    refine (Boundary.mk.injEq ..).mpr (eq_empty_of_forall_notMem fun a ha => ?_)
    exact (h a ha).elim fun _ hp => hp
  obtain rfl := he b fun a ha => (h6 a ha).imp fun _ hp => hp.1
  obtain rfl := he b' fun a ha => (h8 a ha).imp fun _ hp => hp.1
  have hu : (univ : Set (ℝ × ℝ × ℝ)).Nonempty := univ_nonempty
  have hΛ := RibbonGraphB.support_subset_openCube_of_pts_eq_empty Λ rfl rfl
  rw [Λ.support_eq_figure] at hΛ
  have hsub : ({z ∈ Λ.figure.1 | z.1 ∈ openCube}, Λ.figure.2) = Λ.figure :=
    Prod.ext (sep_eq_self_iff_mem_true.2 fun z hz => hΛ (Or.inl ⟨z, hz, rfl⟩)) rfl
  let G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
    (S' := DecoratedSurface.empty) (BordismB.sphere 2) :=
    ⟨Boundary.empty, Boundary.empty, Λ, univ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hfig : G.figure = Figure.image (𝓡∂ (2 + 1)) (χ hu) Λ.figure :=
    (iSup_pos hu).trans (congrArg (Figure.image (𝓡∂ (2 + 1)) (χ hu)) hsub)
  obtain ⟨E, D, hD, hdef⟩ := RibbonGraphB.Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ
  have hP : Λ.IsPresentedBy E := ⟨D, hD, hdef.symm⟩
  have hV : ∀ V ∈ E.strandColours, t V ≫ s V = 𝟙 _ ∧ s V ≫ t V = 𝟙 _ := fun V h => by
    have h' := RibbonDiagramB.strandColours_subset_colours_figure E h
    rw [← hD, ← hdef.colours_eq] at h'
    obtain ⟨z, hz, rfl⟩ := h'
    exact hcol _ ((congrArg Prod.fst hfig).superset ⟨z, hz, rfl⟩)
  have hE : RibbonDiagramB.eval θ E = (1 : k) • 𝟙 (𝟙_ C) := by
    rw [one_smul]
    refine eval_eq_id θ hθ E (fun x hx => ?_) (fun V h => (hV V h).1) fun V h => (hV V h).2
    obtain ⟨c, rfl⟩ := hP.exists_couponRow_eq hx
    exact hrow c
  exact ModuleCat.hom_ext (LinearMap.ext_ring (FurtherTheory.FRSCorrelator.closedValue_sphere Z
    (contMDiffOn_univ.1 (h3 hu)) (injOn_univ.1 (h4 hu)) (fun p => h5 hu p trivial) G hfig hP hE))

/-- **The number of the 3-sphere with the foam of the unit datum** is the number `r⁻¹` of the
3-sphere, if the foam is drawn in one chart of all of space. -/
theorem map_sphere_unitDatum (hθ : IsModular k θ) (Z : RTTheory k θ r) {X Y : DecoratedSurface C}
    (hX : (DecoratedSurface.empty : DecoratedSurface C) = X)
    (hY : (DecoratedSurface.empty : DecoratedSurface C) = Y)
    {W : BordismB X.surface Y.surface} (hW : HEq W (BordismB.sphere 2))
    {τ : OrderedTriangulation X.surface} {τ' : OrderedTriangulation Y.surface}
    {T : BordismTriangulation W τ τ'} {G : CobordismGraph (S := X) (S' := Y) W} (hn : G.nhd = univ)
    (hG : (unitDatum hθ).IsRibbonisation T (fun _ => ⟨(unitDatum hθ).T, (unitDatum hθ).bimodule⟩)
      ((unitDatum hθ).discLabel T) ((unitDatum hθ).pointLabel T) G) :
    (unitDatum hθ).volumeFactor T • (Z.unit.hom ≫ eqToHom (congrArg Z.obj hX) ≫ Z.map ⟨W, G, 0⟩ ≫
      eqToHom (congrArg Z.obj hY.symm) ≫ Z.unit.inv) = r⁻¹ • 𝟙 _ := by
  classical
  let t : ∀ V : C, V ⟶ 𝟙_ C := fun V => if h : V = 𝟙_ C then eqToHom h else 0
  let s : ∀ V : C, 𝟙_ C ⟶ V := fun V => if h : V = 𝟙_ C then eqToHom h.symm else 0
  have ht : t (𝟙_ C) = 𝟙 _ := dif_pos rfl
  have hs : s (𝟙_ C) = 𝟙 _ := dif_pos rfl
  have hv : (unitDatum hθ).volumeFactor T = 1 := congrArg Units.val (one_pow (M := kˣ) _)
  have hd : (unitDatum hθ).discLabel T = fun _ => 𝟙 (𝟙_ C) :=
    funext fun _ => one_pow (M := End (𝟙_ C)) _
  obtain ⟨f, N, hN, hc⟩ := exists_couponRow_of_isRibbonisation hG
  rw [hv, one_smul]
  refine map_sphere_of_isUnital Z hθ.1.2.1.app_unit hX hY hW G hn (t := t) (s := s)
    (fun z hz => ?_) fun c => ?_
  · have hz' : z.2.2.2 = 𝟙_ C := (exists_colour_eq hG hz).elim id fun ⟨_, h⟩ => h
    rw [hz', ht, hs]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  · obtain ⟨σ, h⟩ | ⟨F, h⟩ := hc c
    · rw [h]
      exact isUnital_pointLabel T hθ σ
    · exact areUnital_lineWithNetworks T hθ ht f N
        (fun e => areUnital_of_isNetwork ht ((congrFun hd e) ▸ (hN e).2)) F _ h

end DefectTQFT.OrbifoldRTTheorySanity

end
