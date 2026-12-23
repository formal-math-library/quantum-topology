/-
The sheaves of singular cochains resolve the constant sheaf.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Complex
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# The resolution of the constant sheaf by singular cochains

On a locally contractible Hausdorff space all of whose open sets are paracompact, the augmentation
of the constant sheaf into the complex of sheaves of singular cochains is a quasi-isomorphism.

## Main definitions

* `FarTopology.CochainSheaf.augmentation`: the augmentation.

## Main results

* `FarTopology.CochainSheaf.quasiIso_augmentation`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Set
  TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.CochainSheaf

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The constant sheaf with fibre `k`. -/
abbrev unitSheaf : TopCat.Sheaf (ModuleCat.{u} k) X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
    ((Functor.const _).obj (ModuleCat.of k k))

/-- A scalar as a constant cochain of degree zero. -/
def constantCochain (U : (Opens X)ᵒᵖ) : k →ₗ[k] singularCochain U.unop k 0 where
  toFun c := fun _ => c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constants as cochains of degree zero, on presheaves. -/
def constantPresheafHom :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k) ⟶ cochainPresheaf k X 0 where
  app U := ModuleCat.ofHom (constantCochain k X U)
  naturality _ _ _ := rfl

/-- The constants as cochains of degree zero, on sheaves. -/
def constantSheafHom : unitSheaf k X ⟶ cochainSheaf k X 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map (constantPresheafHom k X)

/-- Constants are cocycles. -/
theorem constantSheafHom_comp : constantSheafHom k X ≫ cochainSheafD k X 0 = 0 := by
  have h : constantPresheafHom k X ≫ cochainPresheafD k X 0 = 0 :=
    NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun c => funext fun σ =>
      (singularCoboundary_zero_apply k U.unop k _ σ).trans (sub_self c)))
  exact ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_comp
    (constantPresheafHom k X) (cochainPresheafD k X 0)).symm.trans
      ((congrArg _ h).trans (Functor.map_zero _ _ _))

/-- The augmentation of the constant sheaf into the complex of singular cochains. -/
def augmentation : (CochainComplex.singleFunctor _ 0).obj (unitSheaf k X) ⟶ cochainComplex k X :=
  HomologicalComplex.mkHomFromSingle (K := cochainComplex k X) (constantSheafHom k X)
    fun j hj => by
      obtain rfl : j = ((0 + 1 : ℕ) : ℤ) := hj.symm
      rw [show (cochainComplex k X).d 0 ((0 + 1 : ℕ) : ℤ) = cochainSheafD k X 0 from
        cochainComplex_d k X 0]
      exact constantSheafHom_comp k X

variable {k X}

/-- The stalk of a zero sheaf is zero. -/
theorem stalk_eq_zero {F : TopCat.Sheaf (ModuleCat.{u} k) X} (hF : IsZero F) {x : X}
    (z : (moduleStalk k x).obj F) : z = 0 := by
  have := ModuleCat.subsingleton_of_isZero ((moduleStalk k x).map_isZero hF)
  exact Subsingleton.elim _ _

/-- A stalk element of the constant sheaf is the germ of a constant. -/
theorem exists_germ_constant_eq {x : X} (z : (moduleStalk k x).obj (unitSheaf k X)) :
    ∃ (W : Opens X) (hW : x ∈ W) (c : k), (unitSheaf k X).presheaf.germ W x hW
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Functor.const _).obj (ModuleCat.of k k))).app (op W) c) = z := by
  obtain ⟨W, hW, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (unitSheaf k X).presheaf z
  obtain ⟨V, i, ⟨c, hc⟩, hxV⟩ := (Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      ((Functor.const _).obj (ModuleCat.of k k))) a) x hW
  exact ⟨V, hxV, c, (congrArg _ hc).trans
    (TopCat.Presheaf.germ_res_apply (unitSheaf k X).presheaf i x hxV a)⟩

/-- The augmentation on the germ of a constant. -/
theorem stalk_constantSheafHom_germ {x : X} {W : Opens X} (hW : x ∈ W) (c : k) :
    (moduleStalk k x).map (constantSheafHom k X)
        ((unitSheaf k X).presheaf.germ W x hW
          ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
            ((Functor.const _).obj (ModuleCat.of k k))).app (op W) c)) =
      (cochainSheaf k X 0).presheaf.germ W x hW
        (toSection k W (constantCochain k X (op W) c)) := by
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW (constantSheafHom k X).hom _).trans ?_
  refine congrArg _ ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun a => a.app (op W))
    (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X)
      (constantPresheafHom k X))) c).symm

/-- A cycle in a stalk is the germ of a singular cocycle of a contractible open set. -/
theorem exists_cocycle_germ [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)
    (hc : ∀ (x : X) (U : Opens X), x ∈ U → ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W)
    {n : ℕ} {x : X} (w : (moduleStalk k x).obj ((cochainComplex k X).X (n : ℤ)))
    (hw : (moduleStalk k x).map ((cochainComplex k X).d (n : ℤ) ((n + 1 : ℕ) : ℤ)) w = 0) :
    ∃ (W : Opens X) (hx : x ∈ W) (φ : singularCocyclesB k W k n),
      ContractibleSpace W ∧ (cochainSheaf k X n).presheaf.germ W x hx (toSection k W φ.1) = w := by
  obtain ⟨V, hxV, a, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq ((cochainComplex k X).X (n : ℤ)).presheaf w
  have hd := (stalk_d_germ (C := cochainComplex k X) (i := (n : ℤ)) (j := ((n + 1 : ℕ) : ℤ))
    hxV a).symm.trans hw
  obtain ⟨U, hxU, i₁, i₂, he⟩ := exists_res_eq (C := cochainComplex k X)
    (a := TopCat.SheafComplex.diff _ (n : ℤ) ((n + 1 : ℕ) : ℤ) V a) (b := 0) (hW := hxV)
    (hd.trans (map_zero _).symm)
  obtain ⟨W, hWU, hxW, hW⟩ := hc x U hxU
  have := hX W
  obtain ⟨φ, hφ⟩ := exists_cocycle_of_diff_eq_zero (U := W) (n := n)
    (TopCat.SheafComplex.res (cochainComplex k X) (hWU.trans i₁) a) (by
      rw [← TopCat.SheafComplex.res_diff, ← TopCat.SheafComplex.res_res hWU i₁, he, map_zero,
        map_zero])
  refine ⟨W, hxW, φ, hW, ?_⟩
  rw [hφ]
  exact germ_res_sec (C := cochainComplex k X) (hWU.trans i₁) hxW a

/-- A stalk element of the constant sheaf killed by the augmentation is zero. -/
theorem eq_zero_of_stalk_constantSheafHom_eq_zero {x : X}
    (z : (moduleStalk k x).obj (unitSheaf k X))
    (hz : (moduleStalk k x).map (constantSheafHom k X) z = 0) : z = 0 := by
  obtain ⟨W, hW, c, rfl⟩ := exists_germ_constant_eq z
  have hz := (stalk_constantSheafHom_germ hW c).symm.trans
    (hz.trans (map_zero ((cochainSheaf k X 0).presheaf.germ W x hW).hom).symm)
  obtain ⟨U, hxU, i₁, i₂, he⟩ :=
    TopCat.Presheaf.germ_eq (cochainSheaf k X 0).presheaf x hW hW _ _ hz
  have h0 :
      toSection k U (cochainRes k i₁.le (constantCochain k X (op W) c)) = toSection k U 0 := by
    rw [toSection_cochainRes, map_zero]
    exact he.trans (map_zero _)
  obtain ⟨N, hNU, hxN, hN⟩ := exists_cochainRes_eq h0 hxU
  have hc0 : c = 0 := congrFun hN (SingularSimplex.vertexAt (⟨x, hxN⟩ : N))
  rw [hc0, map_zero, map_zero]
  rfl

variable [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)
  (hc : ∀ (x : X) (U : Opens X), x ∈ U → ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W)
include hX hc

/-- A cycle of degree zero in a stalk comes from the constant sheaf. -/
theorem exists_stalk_constant_eq {x : X} (w : (moduleStalk k x).obj ((cochainComplex k X).X 0))
    (hw : (moduleStalk k x).map ((cochainComplex k X).d 0 1) w = 0) :
    ∃ z, (moduleStalk k x).map (constantSheafHom k X) z = w := by
  obtain ⟨W, hxW, φ, hW, rfl⟩ := exists_cocycle_germ hX hc (n := 0) w hw
  have he : (Submodule.Quotient.mk φ : singularCohomologyB k W k 0) = Submodule.Quotient.mk
      (constantCocycle k W (φ.1 (SingularSimplex.vertexAt (⟨x, hxW⟩ : W)))) := by
    apply (singularCohomologyZeroEquivOfPathConnected k W k).injective
    exact (singularCohomologyZeroEquivOfPathConnected_mk φ (⟨x, hxW⟩ : W)).trans
      (singularCohomologyZeroEquivOfPathConnected_mk
        (constantCocycle k W (φ.1 (SingularSimplex.vertexAt (⟨x, hxW⟩ : W)))) (⟨x, hxW⟩ : W)).symm
  have he' : φ.1 = (constantCocycle k W (φ.1 (SingularSimplex.vertexAt (⟨x, hxW⟩ : W)))).1 :=
    sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 he))
  exact ⟨_, (stalk_constantSheafHom_germ hxW _).trans
    (congrArg _ (congrArg (toSection k W) he'.symm))⟩

/-- A cycle of positive degree in a stalk is a boundary. -/
theorem exists_stalk_d_eq (m : ℕ) {x : X}
    (w : (moduleStalk k x).obj ((cochainComplex k X).X ((m + 1 : ℕ) : ℤ)))
    (hw : (moduleStalk k x).map
      ((cochainComplex k X).d ((m + 1 : ℕ) : ℤ) ((m + 1 + 1 : ℕ) : ℤ)) w = 0) :
    ∃ y, (moduleStalk k x).map
      ((cochainComplex k X).d (((m + 1 : ℕ) : ℤ) - 1) ((m + 1 : ℕ) : ℤ)) y = w := by
  obtain ⟨W, hxW, φ, hW, rfl⟩ := exists_cocycle_germ hX hc w hw
  have h0 : Subsingleton (singularCohomologyB k W k (m + 1)) :=
    subsingleton_singularCohomology_of_contractibleSpace k W k (n := m + 1) (by omega)
  have hφ : φ.1 ∈ singularCoboundariesB k W k (m + 1) :=
    singularCohomologyB.mk_eq_zero_iff.1
      (@Subsingleton.elim (singularCohomologyB k W k (m + 1)) h0 _ 0)
  have := hX W
  obtain ⟨b, hb⟩ := (exists_diff_eq_toSection_iff φ).2 hφ
  exact ⟨_, (stalk_d_germ (C := cochainComplex k X) hxW b).trans (congrArg _ hb)⟩

omit [T2Space X] hX hc in
/-- The single complex of the constant sheaf is zero outside degree zero. -/
theorem isZero_single_X {i : ℤ} (hi : i ≠ 0) :
    IsZero (((CochainComplex.singleFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) 0).obj
      (unitSheaf k X)).X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (unitSheaf k X) i hi

/-- **The cochain sheaves resolve the constant sheaf**, on a locally contractible Hausdorff space
with paracompact open sets. -/
theorem quasiIso_augmentation : QuasiIso (augmentation k X) := by
  refine ⟨fun i => (quasiIsoAt_iff_stalk _ i).2 fun x => ?_⟩
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff_forall_cycle]
  rcases lt_or_ge i 0 with hi | hi
  · exact ⟨fun w _ => ⟨0, 0, map_zero _,
      (stalk_eq_zero (x := x) (isZero_cochainComplex_X k X hi) _).trans
        (stalk_eq_zero (x := x) (isZero_cochainComplex_X k X hi) _).symm⟩,
      fun z _ _ _ =>
        ⟨0, (map_zero _).trans (stalk_eq_zero (x := x) (isZero_single_X hi.ne) z).symm⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  cases n with
  | zero =>
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (unitSheaf k X)
    have hf : (augmentation k X).f 0 = e.hom ≫ constantSheafHom k X :=
      HomologicalComplex.mkHomFromSingle_f _ _
    have hmap : ∀ u, (moduleStalk k x).map ((augmentation k X).f 0) u =
        (moduleStalk k x).map (constantSheafHom k X) ((moduleStalk k x).map e.hom u) := fun u => by
      refine Eq.trans (congrArg (fun g => (moduleStalk k x).map g u) hf) ?_
      exact ConcreteCategory.congr_hom ((moduleStalk k x).map_comp e.hom (constantSheafHom k X)) u
    refine ⟨fun w hw => ?_, fun z y _ hy => ⟨0, ?_⟩⟩
    · obtain ⟨z₀, hz₀⟩ := exists_stalk_constant_eq hX hc w hw
      refine ⟨(moduleStalk k x).map e.inv z₀, 0,
        stalk_eq_zero (x := x) (isZero_single_X (by simp)) _,
        (map_zero _).trans (sub_eq_zero.2 ((hmap _).trans ?_)).symm⟩
      refine Eq.trans (congrArg _ ?_) hz₀
      exact (ConcreteCategory.congr_hom ((moduleStalk k x).mapIso e).inv_hom_id z₀)
    · have hy0 : y = 0 := stalk_eq_zero (x := x) (isZero_cochainComplex_X k X (by simp)) y
      have h0 := (hmap z).symm.trans (hy.symm.trans ((congrArg _ hy0).trans (map_zero _)))
      have hz := congrArg ((moduleStalk k x).map e.inv)
        (eq_zero_of_stalk_constantSheafHom_eq_zero _ h0)
      exact (map_zero _).trans ((map_zero _).symm.trans (hz.symm.trans
        (ConcreteCategory.congr_hom ((moduleStalk k x).mapIso e).hom_inv_id z)))
  | succ m =>
    refine ⟨fun w hw => ?_, fun z _ _ _ => ⟨0, (map_zero _).trans
      (stalk_eq_zero (x := x) (isZero_single_X (by omega)) z).symm⟩⟩
    obtain ⟨y, hy⟩ := exists_stalk_d_eq hX hc m w hw
    exact ⟨0, -y, map_zero _, (map_neg _ y).trans ((congrArg Neg.neg hy).trans
      ((zero_sub w).symm.trans (congrArg (· - w) (map_zero _).symm)))⟩

end FarTopology.CochainSheaf
