import Canon.Lemmas.PointedMorita.Stratification
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The open cube

An increasing bijection of the extended line with the unit interval carries `ℝⁿ` to the open cube
`(0, 1)ⁿ`, and monotone surjections of the extended line to those of the unit interval.  So open
subsets of copies of `ℝⁿ` and their preimages under collapse maps are the same as open subsets of
copies of the open cube and their preimages.

## Main definitions

* `PointedMorita.unitLine`: the extended line is the unit interval.
* `PointedMorita.cubeHomeo`: copies of `ℝⁿ` are copies of the open cube.
* `PointedMorita.cubeOpens`: the operads of open subsets of copies of the open cube.
* `PointedMorita.cubeOpensIso`: they are those of open subsets of copies of `ℝⁿ`.
-/

universe u

open CategoryTheory HigherCat Opposite TopologicalSpace SSet InfinityCat FactorizationHomology
open FactorizationHomology.Stratification

noncomputable section

namespace PointedMorita

/-- An increasing bijection of the extended line with the unit interval. -/
def unitLine : EReal ≃o Set.Icc (0 : ℝ) 1 :=
  ENNReal.logOrderIso.symm.trans ENNReal.orderIsoUnitIntervalBirational

theorem unitLine_bot : (unitLine ⊥ : ℝ) = 0 :=
  le_antisymm (unitLine.le_symm_apply.1 (bot_le (a := unitLine.symm ⟨0, by simp⟩)))
    (unitLine ⊥).2.1

theorem unitLine_top : (unitLine ⊤ : ℝ) = 1 :=
  le_antisymm (unitLine ⊤).2.2
    (unitLine.symm_apply_le.1 (le_top (a := unitLine.symm ⟨1, by simp⟩)))

/-- The real numbers go to the open interval. -/
theorem unitLine_mem_Ioo (x : ℝ) : (unitLine x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨unitLine_bot.ge.trans_lt (unitLine.strictMono (EReal.bot_lt_coe x)),
    lt_of_lt_of_eq (Subtype.coe_lt_coe.2 (unitLine.strictMono (EReal.coe_lt_top x))) unitLine_top⟩

/-- The line is an open interval. -/
def openLine : ℝ ≃o Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨unitLine x, unitLine_mem_Ioo x⟩
  invFun y := (unitLine.symm ⟨y, Set.Ioo_subset_Icc_self y.2⟩).toReal
  left_inv x := by
    change (unitLine.symm (unitLine x)).toReal = x
    rw [OrderIso.symm_apply_apply, EReal.toReal_coe]
  right_inv y := by
    refine Subtype.ext ?_
    change (unitLine ((unitLine.symm ⟨y, Set.Ioo_subset_Icc_self y.2⟩).toReal : ℝ) : ℝ) = y
    rw [EReal.coe_toReal, OrderIso.apply_symm_apply]
    · intro h
      rw [unitLine.symm_apply_eq] at h
      exact y.2.2.ne ((congrArg Subtype.val h).trans unitLine_top)
    · intro h
      rw [unitLine.symm_apply_eq] at h
      exact y.2.1.ne' ((congrArg Subtype.val h).trans unitLine_bot)
  map_rel_iff' {x y} := (unitLine.le_iff_le).trans EReal.coe_le_coe_iff

/-- Several copies of the open cube `(0, 1)ⁿ`. -/
abbrev CubeCopies (n : ℕ) (r : SegalGamma) : Type u :=
  Fin r × ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1)

variable {n m : ℕ} {X Y Z : Stratification n m} {r r' r'' : SegalGamma}

variable (n) in
/-- Euclidean space is the open cube. -/
def spaceHomeo : ULift.{u} (Fin n → ℝ) ≃ₜ ULift.{u} (Fin n → Set.Ioo (0 : ℝ) 1) :=
  Homeomorph.ulift.trans ((Homeomorph.piCongrRight fun _ => openLine.toHomeomorph).trans
    Homeomorph.ulift.symm)

variable (n r) in
/-- Copies of `ℝⁿ` are copies of the open cube. -/
def cubeHomeo : Copies.{u} n r ≃ₜ CubeCopies.{u} n r :=
  (Homeomorph.refl _).prodCongr (spaceHomeo n)

/-- The monotone surjection of the unit interval that belongs to a collapse map. -/
def unitCollapse (f : X ⟶ Y) (d : Fin n) : Set.Icc (0 : ℝ) 1 →o Set.Icc (0 : ℝ) 1 :=
  (OrderHomClass.toOrderHom unitLine).comp
    ((f.collapse d).comp (OrderHomClass.toOrderHom unitLine.symm))

theorem unitCollapse_openLine {f : X ⟶ Y} {d : Fin n} {x y : ℝ} :
    (unitCollapse f d ⟨openLine x, Set.Ioo_subset_Icc_self (openLine x).2⟩ : ℝ) = openLine y ↔
      f.collapse d x = y := by
  change (unitLine (f.collapse d (unitLine.symm (unitLine x))) : ℝ) = unitLine y ↔ _
  rw [OrderIso.symm_apply_apply, Subtype.coe_inj, unitLine.injective.eq_iff]

/-- A pointed map between sets of copies and a collapse map send a point of a copy of the open cube
to another one. -/
def CubeSends (φ : r ⟶ r') (f : X ⟶ Y) (p : CubeCopies.{u} n r) (q : CubeCopies.{u} n r') : Prop :=
  (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) p.1 = some q.1 ∧
    ∀ d, (unitCollapse f d ⟨p.2.down d, Set.Ioo_subset_Icc_self (p.2.down d).2⟩ : ℝ) = q.2.down d

theorem cubeSends_cubeHomeo {φ : r ⟶ r'} {f : X ⟶ Y} {p : Copies.{u} n r} {q : Copies.{u} n r'} :
    CubeSends φ f (cubeHomeo n r p) (cubeHomeo n r' q) ↔
      (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) p.1 = some q.1 ∧ Sends f p.2 q.2 :=
  and_congr Iff.rfl (forall_congr' fun _ => unitCollapse_openLine)

variable (n r) in
/-- Open subsets of copies of the open cube, as open subsets of copies of `ℝⁿ`. -/
def cubeComap : Opens (CubeCopies.{u} n r) →o Opens (Copies.{u} n r) :=
  OrderHomClass.toOrderHom (Opens.comap (cubeHomeo n r : C(_, _)))

variable (n r) in
theorem cubeComap_injective : Function.Injective (cubeComap.{u} n r) := fun _ _ h =>
  Opens.ext ((cubeHomeo n r).surjective.preimage_injective (congrArg SetLike.coe h))

theorem preimage_setOf_cubeSends (φ : r ⟶ r') (f : X ⟶ Y) (U : Opens (CubeCopies.{u} n r')) :
    cubeHomeo n r ⁻¹' {p | ∃ q ∈ U, CubeSends φ f p q} = preimage φ f (cubeComap n r' U) := by
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => ⟨(cubeHomeo n r').symm q,
    show cubeHomeo n r' ((cubeHomeo n r').symm q) ∈ U by simpa using hq, by
      rw [← cubeSends_cubeHomeo]
      simpa using h⟩, fun ⟨q, hq, h⟩ => ⟨cubeHomeo n r' q, hq, cubeSends_cubeHomeo.2 h⟩⟩

/-- The preimage of an open subset of `r'` copies of the open cube under a pointed map from `r`
copies to `r'` copies and a collapse map. -/
def cubePreimage (φ : r ⟶ r') (f : X ⟶ Y) :
    Opens (CubeCopies.{u} n r') →o Opens (CubeCopies.{u} n r) where
  toFun U := ⟨{p | ∃ q ∈ U, CubeSends φ f p q}, by
    rw [← (cubeHomeo n r).isOpen_preimage, preimage_setOf_cubeSends]
    exact (preimage φ f (cubeComap n r' U)).isOpen⟩
  monotone' U V h p := fun ⟨q, hq, h'⟩ => ⟨q, h hq, h'⟩

theorem cubeComap_cubePreimage (φ : r ⟶ r') (f : X ⟶ Y) (U : Opens (CubeCopies.{u} n r')) :
    cubeComap n r (cubePreimage φ f U) = preimage φ f (cubeComap n r' U) :=
  Opens.ext (preimage_setOf_cubeSends φ f U)

theorem disjoint_cubePreimage (φ : r ⟶ r') (f : X ⟶ Y) (U V : Opens (CubeCopies.{u} n r'))
    (h : Disjoint (U : Set (CubeCopies.{u} n r')) V) :
    Disjoint (cubePreimage φ f U : Set (CubeCopies.{u} n r)) (cubePreimage φ f V) := by
  rw [← Set.disjoint_preimage_iff (cubeHomeo n r).surjective]
  refine (preimage_setOf_cubeSends φ f U).symm ▸ (preimage_setOf_cubeSends φ f V).symm ▸
    disjoint_preimage φ f _ _ ((Set.disjoint_preimage_iff (cubeHomeo n r').surjective).2 h)

/-- The operads of open subsets of several copies of the open cube.  Pointed maps between sets of
copies and collapse maps act by preimages. -/
def cubeOpens (n m : ℕ) : (SegalGamma × Stratification n m)ᵒᵖ ⥤ SSet.{u} where
  obj x := nerve (OpenFam (CubeCopies.{u} n x.unop.1))
  map f := nerveMap (OpenFam.mapOpens (cubePreimage f.unop.1 f.unop.2)
    (disjoint_cubePreimage f.unop.1 f.unop.2))
  map_id x := by
    have h : cubePreimage.{u} (𝟙 x.unop.1) (𝟙 x.unop.2) = OrderHom.id :=
      OrderHom.ext _ _ (funext fun U => cubeComap_injective n _
        ((cubeComap_cubePreimage _ _ U).trans (preimage_id _)))
    exact (nerveMap_mapOpens_congr h _ fun _ _ h => h).trans rfl
  map_comp f g := by
    have h : cubePreimage.{u} (g.unop.1 ≫ f.unop.1) (g.unop.2 ≫ f.unop.2) =
        (cubePreimage g.unop.1 g.unop.2).comp (cubePreimage f.unop.1 f.unop.2) :=
      OrderHom.ext _ _ (funext fun U => cubeComap_injective n _
        ((cubeComap_cubePreimage _ _ U).trans ((preimage_comp _ _ _ _ _).trans (by
          rw [← cubeComap_cubePreimage, ← cubeComap_cubePreimage]
          rfl))))
    exact (nerveMap_mapOpens_congr h _ fun _ _ h => disjoint_cubePreimage _ _ _ _
      (disjoint_cubePreimage _ _ _ _ h)).trans rfl

variable (n m) in
/-- The operads of open subsets of copies of the open cube are those of open subsets of copies of
`ℝⁿ`. -/
def cubeOpensIso : cubeOpens.{u} n m ≅ opens.{u} n m :=
  NatIso.ofComponents (fun x =>
    { hom := nerveMap (OpenFam.mapOpens (cubeComap n x.unop.1) fun _ _ h => h.preimage _)
      inv := nerveMap (OpenFam.mapOpens (OrderHomClass.toOrderHom
        (Opens.comap ((cubeHomeo n x.unop.1).symm : C(_, _)))) fun _ _ h => h.preimage _)
      hom_inv_id := by
        have h : (OrderHomClass.toOrderHom (Opens.comap ((cubeHomeo.{u} n x.unop.1).symm :
            C(_, _)))).comp (cubeComap n x.unop.1) = OrderHom.id :=
          OrderHom.ext _ _ (funext fun U => Opens.ext
            ((cubeHomeo n x.unop.1).toEquiv.symm_preimage_preimage _))
        exact (nerveMap_mapOpens_congr h (fun _ _ h => (h.preimage _).preimage _)
          fun _ _ h => h).trans rfl
      inv_hom_id := by
        have h : (cubeComap n x.unop.1).comp (OrderHomClass.toOrderHom (Opens.comap
            ((cubeHomeo.{u} n x.unop.1).symm : C(_, _)))) = OrderHom.id :=
          OrderHom.ext _ _ (funext fun U => Opens.ext
            ((cubeHomeo n x.unop.1).toEquiv.preimage_symm_preimage _))
        exact (nerveMap_mapOpens_congr h (fun _ _ h => (h.preimage _).preimage _)
          fun _ _ h => h).trans rfl })
    fun {x y} f => by
      have h : (cubeComap n y.unop.1).comp (cubePreimage.{u} f.unop.1 f.unop.2) =
          (preimage f.unop.1 f.unop.2).comp (cubeComap n x.unop.1) :=
        OrderHom.ext _ _ (funext fun U => cubeComap_cubePreimage _ _ U)
      exact nerveMap_mapOpens_congr h
        (fun _ _ h => (disjoint_cubePreimage _ _ _ _ h).preimage _)
        fun _ _ h => disjoint_preimage _ _ _ _ (h.preimage _)

end PointedMorita
