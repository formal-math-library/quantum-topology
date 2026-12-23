import Canon.Lemmas.StatementNotions.Supercohomology.Copies
import Canon.Lemmas.StatementNotions.Supercohomology.Homotopy
import Canon.Lemmas.StatementNotions.Supercohomology.SuperWittTheory
import Canon.Lemmas.StatementNotions.Supercohomology.WittSmall
import Mathlib.Algebra.Group.Shrink

/-!
# An example of a theory with the properties of `sW`

The disjoint union of copies of `Σ⁴SH`, one for each element of the fermionic Witt group, has the
properties that `StatementNotions.SuperWittTheory` asks of the superspace of degree four of `sW`.  A
class of a superspace `X` is a function from the components of `X` to the fermionic Witt group
together with a supercohomology class.  The sum is taken in both entries here.  That of `sW` is
another extension of the same groups: there the classes of the point form the Witt group of
non-degenerate braided fusion categories.

## Main results

* `StatementNotions.nonempty_superWittTheory`: there is such a theory.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat TensorCat
open AdditionalLemmas (borel)

namespace StatementNotions

namespace copies

noncomputable local instance (X : Superspace.{0}) : ModObj BZTwo.{0}.X (borel X) :=
  tensorModObj BZTwo.X _ X.X

/-- The component in which a simplex lies. -/
def component {Z : SSet.{0}} {n : SimplexCategoryᵒᵖ} (x : Z.obj n) : SSet.π₀ Z :=
  SSet.π₀.mk (Z.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)

theorem component_map {Z : SSet.{0}} {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : Z.obj m) :
    component (Z.map θ x) = component x := by
  unfold component
  rw [← Functor.map_comp_apply]
  exact mk_map_eq x _ _

private theorem eq_id (θ : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) : θ = 𝟙 _ :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem component_vertex {Z : SSet.{0}} (x : Z _⦋0⦌) : component x = SSet.π₀.mk x := by
  refine congrArg SSet.π₀.mk (Eq.trans ?_ (Functor.map_id_apply Z _ x))
  exact congrArg (fun θ => Z.map θ x) (eq_id _)

private theorem vertex_bZTwo_eq (x y : BZTwo.{0}.X _⦋0⦌) : x = y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  obtain rfl : f = 𝟙 i := Subsingleton.elim f _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (x.map_id i).trans (y.map_id i).symm

/-- Fermion parity keeps the components. -/
theorem component_smul {Z : SSet.{0}} [ModObj BZTwo.{0}.X Z] {n : SimplexCategoryᵒᵖ}
    (z : BZTwo.{0}.X.obj n) (x : Z.obj n) : component (smulApp BZTwo.X Z z x) = component x := by
  unfold component
  rw [map_smulApp, vertex_bZTwo_eq (BZTwo.{0}.X.map _ z) (oneApp BZTwo.X _), oneApp_smulApp]

variable {D : Type} {Y : Superspace.{0}} [SSet.KanComplex Y.X] {X X' : Superspace.{0}}

/-- The maps to the copies of `Y` given by maps to `Y` and a choice of a copy for each component. -/
noncomputable def lift (s : SSet.π₀ (borel X) → D) :
    Superspace.mapSpace X Y ⟶ Superspace.mapSpace X (copies D Y) where
  app n := ↾fun u => ⟨{
      app := fun c b => ↾fun p => ((s (component p), u.1.app c b p) : D × Y.X.obj c)
      naturality := fun {c d} θ b => by
        ext p
        exact Prod.ext (congrArg s (component_map θ p))
          (congrArg (fun m => m p) (u.1.naturality θ b)) },
    fun c b z p => Prod.ext (congrArg s (component_smul z p)) (u.2 c b z p)⟩

/-- The copy in which the values of a map on a component lie. -/
noncomputable def sheets (u : (Superspace.mapSpace X (copies D Y)) _⦋0⦌) : SSet.π₀ (borel X) → D :=
  SSet.π₀.lift (fun p => sheet u (𝟙 _) p) fun p q e => by
    have h (θ : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) : sheet u (𝟙 _) ((borel X).map θ e.edge) =
        sheet u (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e.edge := by
      rw [← sheet_map u _ θ, eq_id (_ ≫ θ)]
    exact (congrArg (sheet u (𝟙 _)) e.src_eq.symm).trans ((h (SimplexCategory.δ 1).op).trans
      ((h (SimplexCategory.δ 0).op).symm.trans (congrArg (sheet u (𝟙 _)) e.tgt_eq)))

theorem sheets_component {c : SimplexCategoryᵒᵖ} (u : (Superspace.mapSpace X (copies D Y)) _⦋0⦌)
    (b : op ⦋0⦌ ⟶ c) (p : (borel X).obj c) : sheets u (component p) = sheet u b p := by
  refine Eq.trans ?_ (sheet_map u b (SimplexCategory.const ⦋0⦌ c.unop 0).op p)
  rw [eq_id (b ≫ _)]
  rfl

/-- Homotopic maps have their values in the same copies. -/
theorem sheets_eq_of_edge {u v : (Superspace.mapSpace X (copies D Y)) _⦋0⦌} (e : SSet.Edge u v) :
    sheets u = sheets v := by
  funext x
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective x
  let q : (borel X) _⦋1⦌ := (borel X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p
  have h (θ : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) :
      sheet e.edge θ p = sheet e.edge (𝟙 _) q := by
    rw [← sheet_map e.edge (𝟙 _) θ, Category.id_comp, ← Functor.map_comp_apply, eq_id (_ ≫ θ),
      Functor.map_id_apply]
  have hu : sheet u (𝟙 _) p = sheet e.edge (SimplexCategory.δ 1).op p :=
    (congrArg (fun u => sheet u (𝟙 _) p) e.src_eq).symm
  have hv : sheet v (𝟙 _) p = sheet e.edge (SimplexCategory.δ 0).op p :=
    (congrArg (fun u => sheet u (𝟙 _) p) e.tgt_eq).symm
  exact hu.trans ((h _).trans ((h _).symm.trans hv.symm))

/-- A class of maps to the copies of `Y` is a class of maps to `Y` with a choice of a copy for each
component. -/
noncomputable def equiv (D : Type) (X Y : Superspace.{0}) [SSet.KanComplex Y.X] :
    SSet.π₀ (Superspace.mapSpace X (copies D Y)) ≃
      (SSet.π₀ (borel X) → D) × SSet.π₀ (Superspace.mapSpace X Y) where
  toFun a := (SSet.π₀.lift sheets (fun _ _ => sheets_eq_of_edge) a,
    SSet.mapπ₀ (Superspace.mapSpacePost X (forget Y)) a)
  invFun a := SSet.mapπ₀ (lift a.1) a.2
  left_inv a := by
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a
    refine congrArg SSet.π₀.mk
      (Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_)))
    ext p
    exact Prod.ext (sheets_component u b p) rfl
  right_inv := by
    rintro ⟨s, a⟩
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a
    refine Prod.ext (funext fun x => ?_) rfl
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective x
    exact congrArg s (component_vertex p)

/-- The components of the copies of `Σ⁴SH`. -/
noncomputable def components (D : Type) : SSet.π₀ (copies D supercohomologySpace).X ≃ D where
  toFun := SSet.π₀.lift (fun x => x.1) fun x y e => by
    have h : Prod.fst (α := D) (β := supercohomologySpace.X _⦋1⦌) e.edge = x.1 :=
      congrArg Prod.fst e.src_eq
    exact h.symm.trans (congrArg Prod.fst e.tgt_eq)
  invFun d := SSet.mapπ₀ (inclusion supercohomologySpace d).hom (SSet.π₀.mk base)
  left_inv a := by
    obtain ⟨⟨d, x⟩, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨e, h₁, h₀⟩ := exists_edge_supercohomologySpace base x
    have h : SSet.π₀.mk base = SSet.π₀.mk x := h₁ ▸ h₀ ▸ SSet.π₀.sound (SSet.Edge.mk' e)
    exact congrArg (SSet.mapπ₀ (inclusion supercohomologySpace d).hom) h
  right_inv _ := rfl

variable [CommGroup D]

/-- The sum of classes of maps to the copies of `Σ⁴SH`. -/
noncomputable abbrev addCommGroup (D : Type) [CommGroup D] (X : Superspace.{0}) :
    AddCommGroup (SSet.π₀ (Superspace.mapSpace X (copies D supercohomologySpace))) :=
  Equiv.addCommGroup (β := (SSet.π₀ (borel X) → Additive D) ×
    SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) (equiv D X supercohomologySpace)

attribute [local instance] addCommGroup

theorem equiv_add (a b : SSet.π₀ (Superspace.mapSpace X (copies D supercohomologySpace))) :
    equiv D X _ (a + b) = ((equiv D X _ a).1 * (equiv D X _ b).1,
      (equiv D X _ a).2 + (equiv D X _ b).2) :=
  (equiv D X supercohomologySpace).apply_symm_apply _

theorem pullback_add (f : X ⟶ X')
    (a b : SSet.π₀ (Superspace.mapSpace X' (copies D supercohomologySpace))) :
    SSet.mapπ₀ (Superspace.mapSpacePre f _) (a + b) =
      SSet.mapπ₀ (Superspace.mapSpacePre f _) a + SSet.mapπ₀ (Superspace.mapSpacePre f _) b := by
  have h (a : SSet.π₀ (Superspace.mapSpace X' (copies D supercohomologySpace))) :
      equiv D X _ (SSet.mapπ₀ (Superspace.mapSpacePre f _) a) =
        ((equiv D X' _ a).1 ∘ SSet.mapπ₀ (_ ◁ f.hom),
          SSet.mapπ₀ (Superspace.mapSpacePre f _) (equiv D X' _ a).2) := by
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a
    refine Prod.ext (funext fun x => ?_) rfl
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  refine (equiv D X supercohomologySpace).injective ?_
  rw [equiv_add, h, h, h, equiv_add]
  exact Prod.ext rfl ((supercohomologyFour.map f.op).hom.map_add _ _)

theorem inclusion_add (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    SSet.mapπ₀ (Superspace.mapSpacePost X (inclusion _ (1 : D))) (a + b) =
      SSet.mapπ₀ (Superspace.mapSpacePost X (inclusion _ (1 : D))) a +
        SSet.mapπ₀ (Superspace.mapSpacePost X (inclusion _ (1 : D))) b := by
  have h (a : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
      equiv D X _ (SSet.mapπ₀ (Superspace.mapSpacePost X (inclusion _ (1 : D))) a) = (1, a) := by
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a
    refine Prod.ext (funext fun x => ?_) rfl
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  refine (equiv D X supercohomologySpace).injective ?_
  rw [equiv_add, h, h, h, mul_one]

end copies

open copies

/-- The copies of `Σ⁴SH` indexed by the fermionic Witt group form a theory with the properties of
`sW`. -/
theorem nonempty_superWittTheory_of_mulEquiv {D : Type} [CommGroup D]
    (φ : D ≃* SuperWittGroup.{0, 0} ℂ) : Nonempty SuperWittTheory := ⟨{
  space := copies D supercohomologySpace
  witt := (components D).trans φ.toEquiv
  incl := inclusion supercohomologySpace 1
  incl_injective := fun _ _ _ h => congrArg Prod.snd h
  mem_range_iff := fun {n} x => by
    have h (θ : n ⟶ op ⦋0⦌) : ((components D).trans φ.toEquiv)
        (SSet.π₀.mk ((copies D supercohomologySpace).X.map θ x)) = φ x.1 := rfl
    simp only [h]
    constructor
    · rintro ⟨y, rfl⟩ θ
      exact map_one φ
    · intro H
      exact ⟨x.2, Prod.ext ((map_eq_one_iff φ φ.injective).1
        (H (SimplexCategory.const ⦋0⦌ n.unop 0).op)).symm rfl⟩
  group := addCommGroup D
  pullback_add := pullback_add
  incl_add := inclusion_add
  witt_add := fun {X f g h} p H => by
    have h₁ := congrFun (congrArg Prod.fst ((equiv_add _ _).symm.trans
      (congrArg (equiv D X supercohomologySpace) H))) (SSet.π₀.mk p)
    exact (map_mul φ _ _).symm.trans (congrArg φ h₁)
  exists_point := fun C P _ => by
    obtain ⟨w, -⟩ := SSet.π₀.mk_surjective (0 : SSet.π₀ (Superspace.mapSpace
      (classifyingSuperspace .point) supercohomologySpace))
    exact ⟨(copies.lift fun _ => φ.symm (PresentedGroup.of P)).app _ w,
      fun p => φ.apply_symm_apply _⟩ }⟩

/-- **There is a theory with the properties of `sW`.** -/
theorem nonempty_superWittTheory : Nonempty SuperWittTheory := by
  have comm (a b : SuperWittGroup.{0, 0} ℂ) : a * b = b * a := by
    obtain ⟨C, rfl⟩ := SuperBraidedFusionCat.of_surjective a
    obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.of_surjective b
    obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct C D
    rw [← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct hP,
      ← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct
        (SuperBraidedFusionCat.isSuperTensorProduct_comm hP)]
  let e : Shrink.{0} (SuperWittGroup.{0, 0} ℂ) ≃* SuperWittGroup.{0, 0} ℂ := Shrink.mulEquiv
  let _ : CommGroup (Shrink.{0} (SuperWittGroup.{0, 0} ℂ)) :=
    { (inferInstance : Group (Shrink.{0} (SuperWittGroup.{0, 0} ℂ))) with
      mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, comm]) }
  exact nonempty_superWittTheory_of_mulEquiv e

end StatementNotions
