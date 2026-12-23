import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.Coordinates

/-!
# Maps given by homogeneous coordinates

Functions without common zeros are the homogeneous coordinates of a map to projective space. They
are determined by the map up to a unit, if one of them is invertible, and determine the map.

## Main definitions

* `StatementNotions.HasCoordinates D g a`: the map `g` is given by the functions `a`.

## Main results

* `StatementNotions.HasCoordinates.eq`: the coordinates determine the map.
* `StatementNotions.HasCoordinates.exists_unit`: the map determines the coordinates up to a unit.
* `StatementNotions.exists_hasCoordinates`: functions without common zeros give a map.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace StatementNotions

section Functions

variable {S T X : Scheme.{u}}

/-- The restriction of a function to an open set. -/
def restrictFunction (V : S.Opens) : Γ(S, ⊤) →+* Γ(S, V) :=
  (S.presheaf.map (homOfLE le_top).op).hom

@[simp]
theorem restrictFunction_top (x : Γ(S, ⊤)) : restrictFunction ⊤ x = x :=
  ConcreteCategory.congr_hom (S.presheaf.map_id _) x

theorem map_restrictFunction {V W : S.Opens} (h : V ≤ W) (x : Γ(S, ⊤)) :
    S.presheaf.map (homOfLE h).op (restrictFunction W x) = restrictFunction V x :=
  (ConcreteCategory.congr_hom (S.presheaf.map_comp (homOfLE le_top).op (homOfLE h).op) x).symm

theorem app_restrictFunction (f : T ⟶ S) (V : S.Opens) (x : Γ(S, ⊤)) :
    f.app V (restrictFunction V x) = restrictFunction _ (f.appTop x) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : V ≤ ⊤)).op) x

theorem basicOpen_restrictFunction (V : S.Opens) (x : Γ(S, ⊤)) :
    S.basicOpen (restrictFunction V x) = V ⊓ S.basicOpen x :=
  Scheme.basicOpen_res _ _ _

theorem isUnit_restrictFunction {V : S.Opens} {x : Γ(S, ⊤)} (h : V ≤ S.basicOpen x) :
    IsUnit (restrictFunction V x) := by
  rw [← map_restrictFunction h]
  exact (S.toRingedSpace.isUnit_res_basicOpen x).map (S.presheaf.map (homOfLE h).op).hom

/-- Maps into an affine open set agree if they pull back its functions to the same ones. -/
theorem ι_comp_eq_of_appLE_eq {g g' : S ⟶ X} {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
    (h : V ≤ g ⁻¹ᵁ U) (h' : V ≤ g' ⁻¹ᵁ U) (e : g.appLE U V h = g'.appLE U V h') :
    V.ι ≫ g = V.ι ≫ g' := by
  have : IsAffine U := hU
  rw [← Scheme.Hom.resLE_comp_ι g h, ← Scheme.Hom.resLE_comp_ι g' h']
  congr 1
  refine ext_of_isAffine ?_
  rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, e]

end Functions

variable {A : Type u} [CommRing A] {X S T : Scheme.{u}} {t : X ⟶ Spec (.of A)}
  (D : ProjectiveChartData t)

/-- The map `g` is given by the homogeneous coordinates `a`. -/
structure HasCoordinates (g : S ⟶ X) (a : D.index → Γ(S, ⊤)) : Prop where
  /-- A coordinate is invertible on the inverse image of its chart. -/
  preimage_chart (i : D.index) : g ⁻¹ᵁ D.chart i = S.basicOpen (a i)
  /-- The inverse images of the ratios are the ratios of the coordinates. -/
  app_ratio (i l : D.index) :
    g.app (D.chart i) (D.ratio i l) * restrictFunction _ (a i) = restrictFunction _ (a l)

variable {D} {g g' : S ⟶ X} {a b : D.index → Γ(S, ⊤)}

/-- The inverse image of a ratio on a smaller open set. -/
theorem HasCoordinates.appLE_ratio (h : HasCoordinates D g a) {V : S.Opens} {i : D.index}
    (hV : V ≤ g ⁻¹ᵁ D.chart i) (l : D.index) :
    g.appLE (D.chart i) V hV (D.ratio i l) * restrictFunction _ (a i) =
      restrictFunction _ (a l) := by
  have h1 := congrArg (S.presheaf.map (homOfLE hV).op) (h.app_ratio i l)
  rwa [map_mul, map_restrictFunction, map_restrictFunction] at h1

/-- The coordinates determine the map. -/
theorem HasCoordinates.eq (h : HasCoordinates D g a) (h' : HasCoordinates D g' a)
    (hb : g ≫ t = g' ≫ t) : g = g' := by
  have hcov : IsOpenCover fun i => g ⁻¹ᵁ D.chart i :=
    IsOpenCover.mk ((g.preimage_iSup _).symm.trans ((congrArg _ D.iSup_chart).trans g.preimage_top))
  refine (S.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (i : D.index) => ?_
  have hi : g ⁻¹ᵁ D.chart i ≤ g' ⁻¹ᵁ D.chart i :=
    ((h.preimage_chart i).trans (h'.preimage_chart i).symm).le
  refine ι_comp_eq_of_appLE_eq (D.isAffineOpen_chart i) le_rfl hi (CommRingCat.hom_ext ?_)
  refine RingHom.eq_of_eqOn_set_dense (D.closure_eq_top i) ?_
  rintro _ (⟨r, rfl⟩ | ⟨l, rfl⟩)
  · exact (baseHom_comp g t _ r).trans (hb ▸ (baseHom_comp g' t hi r).symm)
  · exact (isUnit_restrictFunction (h.preimage_chart i).le).mul_right_cancel
      ((h.appLE_ratio le_rfl l).trans (h'.appLE_ratio hi l).symm)

/-- Coordinates may be pulled back and multiplied by a unit. -/
theorem HasCoordinates.comp (h : HasCoordinates D g a) (f : T ⟶ S) {b : D.index → Γ(T, ⊤)}
    {u : Γ(T, ⊤)} (hu : IsUnit u) (hb : ∀ i, f.appTop (a i) = u * b i) :
    HasCoordinates D (f ≫ g) b where
  preimage_chart i := by
    rw [Scheme.Hom.comp_preimage, h.preimage_chart, Scheme.preimage_basicOpen_top, hb,
      Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu, inf_eq_right.2 (T.basicOpen_le _)]
  app_ratio i l := by
    have h1 := congrArg (f.app (g ⁻¹ᵁ D.chart i)) (h.app_ratio i l)
    rw [map_mul, app_restrictFunction, app_restrictFunction, hb, hb, map_mul, map_mul,
      mul_left_comm] at h1
    exact (hu.map (restrictFunction _)).mul_left_cancel h1

/-- Two families of coordinates of a map differ by a unit, if one of them is invertible. -/
theorem HasCoordinates.exists_unit (h : HasCoordinates D g a) (h' : HasCoordinates D g b)
    {i : D.index} (hi : IsUnit (b i)) : ∃ u : Γ(S, ⊤)ˣ, ∀ l, a l = u * b l := by
  have hV : ⊤ ≤ g ⁻¹ᵁ D.chart i :=
    ((h'.preimage_chart i).trans (Scheme.basicOpen_of_isUnit _ hi)).ge
  have h1 := isUnit_restrictFunction (hV.trans (h.preimage_chart i).le)
  rw [restrictFunction_top] at h1
  refine ⟨h1.unit * hi.unit⁻¹, fun l => ?_⟩
  have h2 := h.appLE_ratio hV l
  have h3 := h'.appLE_ratio hV l
  rw [restrictFunction_top, restrictFunction_top] at h2 h3
  rw [← h2, ← h3, Units.val_mul, IsUnit.unit_spec, mul_comm (g.appLE _ _ _ _) (b i), ← mul_assoc,
    mul_assoc (a i), hi.val_inv_mul, mul_one, mul_comm]

/-- A map into a chart is given by the inverse images of the ratios there. -/
theorem hasCoordinates_of_le {i : D.index} (h : ⊤ ≤ g ⁻¹ᵁ D.chart i) :
    HasCoordinates D g fun l => g.appLE (D.chart i) ⊤ h (D.ratio i l) where
  preimage_chart j := by
    rw [Scheme.basicOpen_appLE, D.basicOpen_ratio, Scheme.Hom.preimage_inf, top_le_iff.1 h,
      top_inf_eq, top_inf_eq]
  app_ratio j l := by
    have hj : g ⁻¹ᵁ D.chart j ≤ g ⁻¹ᵁ (D.chart i ⊓ D.chart j) := le_inf (le_top.trans h) le_rfl
    have h1 := congrArg (g.appLE _ _ hj) (D.ratio_mul i j l)
    have h2 {U : X.Opens} (hU : D.chart i ⊓ D.chart j ≤ U) (x : Γ(X, U)) :
      g.appLE _ _ hj (X.presheaf.map (homOfLE hU).op x) =
        g.appLE _ _ (hj.trans (g.preimage_mono hU)) x :=
      ConcreteCategory.congr_hom (g.map_appLE hj (homOfLE hU).op) x
    rw [map_mul, h2, h2, h2, mul_comm] at h1
    simpa only [restrictFunction, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
      Scheme.Hom.app_eq_appLE, CommRingCat.hom_comp]

variable {n : ℕ} {a : Fin (n + 1) → Γ(S, ⊤)}

variable (a) in
/-- The ratio of two functions where the second is invertible. -/
def functionRatio (i l : Fin (n + 1)) : Γ(S, S.basicOpen (a i)) :=
  restrictFunction (S.basicOpen (a i)) (a l) * ↑(isUnit_restrictFunction (x := a i) le_rfl).unit⁻¹

theorem functionRatio_mul (i l : Fin (n + 1)) :
    functionRatio a i l * restrictFunction _ (a i) = restrictFunction _ (a l) := by
  rw [functionRatio, mul_assoc, (isUnit_restrictFunction le_rfl).val_inv_mul, mul_one]

theorem map_functionRatio_mul {V : S.Opens} {i : Fin (n + 1)} (h : V ≤ S.basicOpen (a i))
    (l : Fin (n + 1)) : S.presheaf.map (homOfLE h).op (functionRatio a i l) *
      restrictFunction _ (a i) = restrictFunction _ (a l) := by
  rw [← map_restrictFunction h, ← map_restrictFunction h, ← map_mul, functionRatio_mul]

/-- The ratios of functions without common zeros. -/
def functionCoordinates (s : S ⟶ Spec (.of A)) (h : ⨆ i, S.basicOpen (a i) = ⊤) :
    ProjectiveCoordinates s n where
  index := Fin (n + 1)
  pivot i := i
  chart i := S.basicOpen (a i)
  iSup_chart := h
  ratio := functionRatio a
  ratio_pivot i := (isUnit_restrictFunction le_rfl).mul_val_inv
  basicOpen_ratio i j := by
    rw [functionRatio, Scheme.basicOpen_mul, basicOpen_restrictFunction,
      Scheme.basicOpen_of_isUnit _ (Units.isUnit _)]
    exact inf_eq_left.2 inf_le_left
  ratio_mul i j l := by
    refine (isUnit_restrictFunction inf_le_left).mul_right_cancel (b := restrictFunction _ (a i)) ?_
    rw [map_functionRatio_mul inf_le_left, mul_right_comm, map_functionRatio_mul inf_le_left,
      mul_comm, map_functionRatio_mul inf_le_right]

/-- Functions without common zeros give a map to projective space. -/
theorem exists_hasCoordinates (s : S ⟶ Spec (.of A)) (h : ⨆ i, S.basicOpen (a i) = ⊤) :
    ∃ g : S ⟶ projectiveSpaceRing n A, g ≫ projectiveSpaceToBase n A = s ∧
      HasCoordinates (projectiveSpaceChartData n A) g a := by
  let D := functionCoordinates s h
  refine ⟨D.toProjectiveSpace, D.toProjectiveSpace_toBase,
    fun i => D.preimage_basicOpen i, fun (i l : Fin (n + 1)) => ?_⟩
  have h1 := congrArg (S.presheaf.map (homOfLE (D.preimage_basicOpen i).le).op)
    ((congrArg (· * restrictFunction _ (a i)) (D.appLE_coordinateRatio i l)).trans
      (functionRatio_mul i l))
  rw [map_mul] at h1
  refine Eq.trans ?_ ((congrArg (_ * ·) (map_restrictFunction _ _)).symm.trans
    (h1.trans (map_restrictFunction _ _)))
  refine congrArg (· * _) ?_
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, ← Scheme.Hom.app_eq_appLE]
  rfl

/-- Coordinates have no common zeros. -/
theorem HasCoordinates.iSup_basicOpen {b : D.index → Γ(S, ⊤)} (h : HasCoordinates D g b) :
    ⨆ i, S.basicOpen (b i) = ⊤ := by
  simp only [← h.preimage_chart, ← g.preimage_iSup, D.iSup_chart, g.preimage_top]

end StatementNotions
