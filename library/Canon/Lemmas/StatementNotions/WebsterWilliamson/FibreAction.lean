import Canon.Lemmas.StatementNotions.WebsterWilliamson.ContractibleCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulTower

/-!
# Powers on the Koszul tower of a torus bundle

Let a map of the base of a torus bundle have a fixed point and a lift to the total space that is the
square map on the fibre. Then the lift acts on a Koszul tower that begins with the direct image of
the constant sheaf, and the action multiplies the `j`-th term by `2 ^ j`.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated TopCat.Sheaf.Microlocal Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

section Truncation

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) {E : C} (n j : ℕ)

theorem isLE_koszulObj (h : t.IsLE E 0) : t.IsLE (koszulObj E n j) (2 * j) := by
  rw [t.isLE_iff_orthogonal _ _ rfl]
  intro Y f hY
  have h1 := t.isLE_shift E 0 (-2 * j) (2 * j) (by ring)
  rw [← Category.id_comp f, ← sum_koszulπ_koszulι, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun J _ => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (t.zero_of_isLE_of_isGE (koszulι J ≫ f) _ _ (lt_add_one _) h1 hY)).trans comp_zero)

theorem isGE_koszulObj (h : t.IsGE E 0) : t.IsGE (koszulObj E n j) (2 * j) := by
  rw [t.isGE_iff_orthogonal (2 * j - 1) _ (sub_add_cancel _ _)]
  intro Y f hY
  have h1 := t.isGE_shift E 0 (-2 * j) (2 * j) (by ring)
  exact koszul_hom_ext fun J => (t.zero_of_isLE_of_isGE (f ≫ koszulπ J) _ _ (sub_one_lt _) hY
    h1).trans zero_comp.symm

end Truncation

variable {k : Type} [Field k] {P X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

variable (k) in
/-- The morphisms from the constant sheaf on the point. -/
abbrev pointHom : DPlus k (TopCat.of PUnit.{1}) ⥤ ModuleCat.{w} k :=
  (linearCoyoneda k _).obj (op (constantPlus k _))

local instance : (pointHom.{w} k).ShiftSequence ℤ := Functor.ShiftSequence.tautological _ _

variable {q : P ⟶ X} {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q) {x : X}

variable (x) in
/-- The fibre of the constant sheaf has no cohomology in degrees other than zero. -/
theorem comp_fibre_eq_zero {m : ℤ} (hm : m ≠ 0)
    (a : constantPlus k (TopCat.of PUnit.{1}) ⟶
      ((inverseImagePlus k (pointMap x)).obj (constantPlus k X))⟦m⟧) : a = 0 := by
  let c := (shiftFunctor _ m).mapIso (pullConstantIso (k := k) (pointMap x))
  exact (cancel_mono c.hom).1 ((cohomologyClass_eq_zero_of_ne isIso_unit_toPoint hm _).trans
    zero_comp.symm)

variable (x) in
/-- A scalar that is zero on the fibre of the constant sheaf is zero. -/
theorem eq_zero_of_fibre {r : k} (hr : ∀ a : constantPlus k (TopCat.of PUnit.{1}) ⟶
    ((inverseImagePlus k (pointMap x)).obj (constantPlus k X))⟦(0 : ℤ)⟧, r • a = 0) : r = 0 := by
  let c := (pullConstantIso (k := k) (pointMap x)).symm ≪≫ (shiftFunctorZero _ ℤ).symm.app _
  have h1 : r • 𝟙 (constantPlus k (TopCat.of PUnit.{1})) = 0 := (cancel_mono c.hom).1
    ((Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (r • ·) (Category.id_comp _)).trans
      ((hr c.hom).trans zero_comp.symm)))
  have h2 := congrArg (fun f => DirectSum.of (CohomologyClass k _) 0 (ShiftedHom.mk₀ 0 rfl f)) h1
  refine (bijective_algebraMap_cohomologyRing (X := TopCat.of PUnit.{1}) isIso_unit_toPoint).1
    (h2.trans ?_)
  rw [map_zero, ShiftedHom.mk₀_zero, map_zero]

variable (hx : pointMap x ≫ φ = pointMap x)

/-- The fibre of the constant sheaf at a fixed point. -/
theorem fibreIso_comp_pullConstantIso : (fibreIso k hx).hom.app (constantPlus k X) ≫
    (inverseImagePlus k (pointMap x)).map (pullConstantIso φ).hom = 𝟙 _ := by
  have h1 := inverseImageTriangleIso_assoc hx (rfl : φ ≫ toPoint X = toPoint X)
    (rfl : pointMap x ≫ toPoint X = _) rfl (pointPlus k)
  exact (Iso.inv_comp_eq ((inverseImageTriangleIso k hx).app _)).2
    (((cancel_mono _).1 h1).trans (Category.comp_id _).symm)

variable (k) in
/-- The classes of the fibre at a fixed point, before and after the inverse image. -/
abbrev fibreTrans : inverseImagePlus k (pointMap x) ⋙ pointHom k ⟶
    inverseImagePlus k φ ⋙ inverseImagePlus k (pointMap x) ⋙ pointHom k :=
  Functor.whiskerRight (fibreIso k hx).hom (pointHom k)

theorem pullOperator_fibreTrans {Y : DPlus k X} (b : (inverseImagePlus k φ).obj Y ⟶ Y) (a : ℤ) :
    pullOperator (fibreTrans k hx) b a = ((pointHom k).shift a).map
      ((fibreIso k hx).hom.app Y ≫ (inverseImagePlus k (pointMap x)).map b) :=
  have : NatTrans.CommShift (fibreIso k hx).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (inverseImageTriangleIso k hx).inv ℤ)
  (congrArg (· ≫ _) (pullTrans_whiskerRight (pointHom k) (fibreIso k hx).hom a Y)).trans
    (Functor.map_comp _ _ _).symm

theorem pullOperator_fibreTrans_constant (a : ℤ) :
    pullOperator (fibreTrans k hx) (pullConstantIso φ).hom a = 𝟙 _ := by
  rw [pullOperator_fibreTrans, fibreIso_comp_pullConstantIso]
  exact CategoryTheory.Functor.map_id _ _

theorem eq_zero_of_map_pointHom
    (hX : ∀ f : constantPlus k X ⟶ constantPlus k X, ∃ r : k, f = r • 𝟙 _)
    (f : constantPlus k X ⟶ constantPlus k X)
    (hf : ((inverseImagePlus k (pointMap x) ⋙ pointHom k).shift (0 : ℤ)).map f = 0) : f = 0 := by
  obtain ⟨r, rfl⟩ := hX f
  rw [eq_zero_of_fibre (r := r) x fun a => ?_, zero_smul]
  have h1 : (shiftFunctor _ (0 : ℤ)).map ((inverseImagePlus k (pointMap x)).map
      (r • 𝟙 (constantPlus k X))) = r • 𝟙 _ := by simp
  have h2 : a ≫ (shiftFunctor _ (0 : ℤ)).map ((inverseImagePlus k (pointMap x)).map
      (r • 𝟙 (constantPlus k X))) = 0 := ConcreteCategory.congr_hom hf a
  rwa [h1, Linear.comp_smul, Category.comp_id] at h2

include h hx

theorem pullOperator_fibreTrans_pullDirect {N : ℕ} {t : TopCat.of (Fin N → Circle) ⟶ P}
    (ht : toPoint _ ≫ pointMap x = t ≫ q) (hb : IsIso ((baseChange k ht).app (constantPlus k P)))
    (hs : t ≫ s = powMap 2 (Fin N → Circle) ≫ t) (m : ℕ) (y) :
    pullOperator (fibreTrans k hx) (pullDirect k h) m y = (2 : ℤ) ^ m • y := by
  rw [pullOperator_fibreTrans]
  refine (comp_fibreMap h hx ht hs m y).trans ?_
  refine Eq.trans ?_ (Int.cast_smul_eq_zsmul k ((2 : ℤ) ^ m) y)
  norm_num
  rfl

theorem pullOperator_fibreTrans_of_iso {N : ℕ} {t : TopCat.of (Fin N → Circle) ⟶ P}
    (ht : toPoint _ ≫ pointMap x = t ≫ q) (hb : IsIso ((baseChange k ht).app (constantPlus k P)))
    (hs : t ≫ s = powMap 2 (Fin N → Circle) ≫ t) {A : DPlus k X}
    (e : A ≅ (directImagePlus k q).obj (constantPlus k P)) {b : (inverseImagePlus k φ).obj A ⟶ A}
    (hb' : (inverseImagePlus k φ).map e.hom ≫ pullDirect k h = b ≫ e.hom) (m : ℕ) (y) :
    pullOperator (fibreTrans k hx) b m y = (2 : ℤ) ^ m • y := by
  let F := (inverseImagePlus k (pointMap x) ⋙ pointHom k).shift (m : ℤ)
  have h1 := ConcreteCategory.congr_hom
    (map_pullOperator (F := inverseImagePlus k (pointMap x) ⋙ pointHom k) (θ := fibreTrans k hx)
      hb' m) y
  refine (F.mapIso e).toLinearEquiv.injective (h1.symm.trans ?_)
  exact (pullOperator_fibreTrans_pullDirect h hx ht hb hs m _).trans
    (map_zsmul (F.mapIso e).toLinearEquiv _ y).symm

/-- **Powers on a Koszul tower.** -/
theorem exists_selfMap_koszulπ {N : ℕ} {t : TopCat.of (Fin N → Circle) ⟶ P}
    (ht : toPoint _ ≫ pointMap x = t ≫ q) (hb : IsIso ((baseChange k ht).app (constantPlus k P)))
    (hs : t ≫ s = powMap 2 (Fin N → Circle) ≫ t)
    (hX : ∀ f : constantPlus k X ⟶ constantPlus k X, ∃ r : k, f = r • 𝟙 _) {n : ℕ}
    {d : ∀ j, koszulObj (constantPlus k X) n (j + 1) ⟶ koszulObj (constantPlus k X) n j}
    (T : TriangleTower d) (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j))
    (e : T.N 0 ≅ (directImagePlus k q).obj (constantPlus k P)) :
    ∃ S : T.SelfMap (inverseImagePlus k φ),
      S.N 0 = (inverseImagePlus k φ).map e.hom ≫ pullDirect k h ≫ e.inv ∧
        ∀ j J, S.P j ≫ koszulπ J = (2 : ℤ) ^ j •
          (ShiftedHom.map (koszulπ J : ShiftedHom _ (constantPlus k X) ((-2 : ℤ) * j))
            (inverseImagePlus k φ) ≫ (shiftFunctor _ _).map (pullConstantIso φ).hom) := by
  let τ := DerivedCategory.Plus.TStructure.t (C := TopCat.Sheaf (ModuleCat.{0} k) X)
  have h0 : τ.IsLE (constantPlus k X) 0 := isLE_inverseImagePlus _ _ 0
  have h1 : τ.IsGE (constantPlus k X) 0 := isGE_inverseImagePlus _ _ 0
  obtain ⟨S, hS⟩ := T.exists_selfMap (inverseImagePlus k φ) τ
    (fun j => have := isLE_koszulObj τ n j h0; isLE_inverseImagePlus _ _ _)
    (TriangleTower.isGE_N τ hT fun j => isGE_koszulObj τ n j h1)
    ((inverseImagePlus k φ).map e.hom ≫ pullDirect k h ≫ e.inv)
  exact ⟨S, hS, selfMap_koszulπ (θ := fibreTrans k hx)
    (fun m hm => ⟨fun a b => (comp_fibre_eq_zero x hm a).trans (comp_fibre_eq_zero x hm b).symm⟩)
    hT S (pullOperator_fibreTrans_of_iso h hx ht hb hs e (by rw [hS]; simp)) (pullConstantIso φ)
    (pullOperator_fibreTrans_constant hx 0) (eq_zero_of_map_pointHom hX)⟩

end StatementNotions.WebsterWilliamson
