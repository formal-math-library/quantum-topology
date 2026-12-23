import Canon.Lemmas.StringNet.Coend
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cut nets on the annulus over a split semisimple category

A net on the annulus with boundary values `V` and `W`, cut along a radius, is a morphism
`X ⊗ V ⟶ W ⊗ X`, where `X` is the strand across the radius; two cut nets give the same net on
the annulus when they differ by sliding a morphism `φ : X ⟶ Y` across the radius. This file is
about the direct sum over `X` of the spaces `X ⊗ V ⟶ W ⊗ X` modulo the span of the slides
(`TensorCat.CutNets.slide`, `TensorCat.CutNets.Hom`, `TensorCat.CutNets.mk`), written out here so
that the results apply to every construction that unfolds to this quotient.

Let `S : J → C` be a family of objects of a linear monoidal category that is Hom-orthogonal,
has scalar endomorphisms and of which every object is a finite direct sum. Then a net on the
annulus from `V` to `W` is a unique sum of nets whose strand across the radius is a member of
the family: the space `TensorCat.CutNets.Hom k V W` is the direct sum over `j` of the spaces of
morphisms `S j ⊗ V ⟶ W ⊗ S j` (`TensorCat.CutNets.simplesEquiv`).

For a fusion category over an algebraically closed field the family of chosen representatives
of the classes of simple objects is such a family (`TensorCat.CutNets.fusionEquiv`). Hence the
space of nets from `V` to `W` has dimension `∑ a, dim Hom(a ⊗ V, W ⊗ a)`
(`TensorCat.CutNets.finrank_hom`), and the nets on the annulus without boundary points form a
space whose dimension is the number of classes of simple objects
(`TensorCat.CutNets.finrank_hom_unit`).

The spaces `X ⊗ V ⟶ W ⊗ Y` form a family bimodule over the one-element index set
(`TensorCat.CutNets.bimodule`) of which the classes of the cut nets are a cowedge
(`TensorCat.CutNets.cowedge`); the proof applies to it the comparison maps of
`Canon.Lemmas.StringNet.Coend` (`StringNet.FamilyBimodule.toSimples_dinatural`,
`toSimples_self` and `Cowedge.desc_toSimples`).
-/

universe w v u

noncomputable section

namespace TensorCat.CutNets

open CategoryTheory MonoidalCategory StringNet DirectSum

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open scoped Classical in
/-- The slides: the span, in the direct sum over all objects `X` of the spaces of morphisms
`X ⊗ V ⟶ W ⊗ X`, of the differences of `φ ▷ V ≫ f` in the summand of `X` and `f ≫ W ◁ φ` in
the summand of `Y`, for all morphisms `φ : X ⟶ Y` and `f : Y ⊗ V ⟶ W ⊗ X`. -/
def slide (V W : C) : Submodule k (⨁ X : C, (X ⊗ V ⟶ W ⊗ X)) :=
  Submodule.span k {x | ∃ (X Y : C) (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X),
    x = lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) X (φ ▷ V ≫ f) -
      lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) Y (f ≫ W ◁ φ)}

/-- The space of cut nets on the annulus from `V` to `W`: the direct sum over all objects `X`
of the spaces of morphisms `X ⊗ V ⟶ W ⊗ X`, modulo the slides. -/
abbrev Hom (V W : C) : Type (max u v) :=
  (⨁ X : C, (X ⊗ V ⟶ W ⊗ X)) ⧸ slide k V W

open scoped Classical in
/-- The class of the cut net with the strand `X` across the radius and `f` in the rectangle,
as a linear map. -/
def mk {V W : C} (X : C) : (X ⊗ V ⟶ W ⊗ X) →ₗ[k] Hom k V W :=
  (slide k V W).mkQ ∘ₗ lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) X

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Sliding `φ` across the radius does not change the class of a cut net. -/
theorem mk_slide {V W : C} {X Y : C} (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X) :
    mk k X (φ ▷ V ≫ f) = mk k Y (f ≫ W ◁ φ) := by
  classical
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, φ, f, ?_⟩)
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The strand across the radius may be replaced by an isomorphic one. -/
theorem mk_conj {V W : C} {X Y : C} (e : X ≅ Y) (f : X ⊗ V ⟶ W ⊗ X) :
    mk k Y (e.inv ▷ V ≫ f ≫ W ◁ e.hom) = mk k X f := by
  rw [mk_slide, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The loops around the annulus coloured by two isomorphic objects are the same cut net. -/
theorem mk_loop_of_iso {X Y : C} (e : X ≅ Y) :
    mk k X ((ρ_ X).hom ≫ (λ_ X).inv) = mk k Y ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
  rw [← mk_conj k e ((ρ_ X).hom ≫ (λ_ X).inv), ← Category.assoc, ← Category.assoc,
    rightUnitor_naturality, Category.assoc, Category.assoc, ← leftUnitor_inv_naturality,
    Iso.inv_hom_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Every element of the space of cut nets is a sum of classes of cut nets. -/
theorem Hom.induction_on {V W : C} {p : Hom k V W → Prop} (a : Hom k V W) (zero : p 0)
    (mk : ∀ X f, p (mk k X f)) (add : ∀ a b, p a → p b → p (a + b)) : p a := by
  classical
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction x using DirectSum.induction_on with
    | zero => exact zero
    | of X f => exact mk X f
    | add x y hx hy => exact add _ _ hx hy

/-- Composition with `g ▷ V` on the left, as a linear map in `g`. -/
def preWhisker (V W : C) {X X' : C} (Y : C) :
    (X' ⟶ X) →ₗ[k] (X ⊗ V ⟶ W ⊗ Y) →ₗ[k] (X' ⊗ V ⟶ W ⊗ Y) :=
  LinearMap.mk₂ k (fun g x => g ▷ V ≫ x)
    (by intro g g' x; simp [MonoidalPreadditive.add_whiskerRight])
    (by intro c g x; simp [MonoidalLinear.smul_whiskerRight])
    (by intro g x x'; simp)
    (by intro c g x; simp)

/-- Composition with `W ◁ h` on the right, as a linear map in `h`. -/
def postWhisker (V W : C) (X : C) {Y Y' : C} :
    (Y ⟶ Y') →ₗ[k] (X ⊗ V ⟶ W ⊗ Y) →ₗ[k] (X ⊗ V ⟶ W ⊗ Y') :=
  LinearMap.mk₂ k (fun h x => x ≫ W ◁ h)
    (by intro h h' x; simp [MonoidalPreadditive.whiskerLeft_add])
    (by intro c h x; simp [MonoidalLinear.whiskerLeft_smul])
    (by intro h x x'; simp)
    (by intro c h x; simp)

/-- The family bimodule, over the one-element index set, of the spaces of morphisms
`X ⊗ V ⟶ W ⊗ Y`: contravariant in `X` through `g ▷ V`, covariant in `Y` through `W ◁ h`. -/
abbrev bimodule (V W : C) : FamilyBimodule.{v} k C PUnit.{1} where
  T a b := (a PUnit.unit ⊗ V ⟶ W ⊗ b PUnit.unit)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  lmap {a a'} b :=
    (MultilinearMap.ofSubsingleton k (a' PUnit.unit ⟶ a PUnit.unit)
      ((a PUnit.unit ⊗ V ⟶ W ⊗ b PUnit.unit) →ₗ[k] (a' PUnit.unit ⊗ V ⟶ W ⊗ b PUnit.unit))
      PUnit.unit) (preWhisker k V W (b PUnit.unit))
  rmap a {b b'} :=
    (MultilinearMap.ofSubsingleton k (b PUnit.unit ⟶ b' PUnit.unit)
      ((a PUnit.unit ⊗ V ⟶ W ⊗ b PUnit.unit) →ₗ[k] (a PUnit.unit ⊗ V ⟶ W ⊗ b' PUnit.unit))
      PUnit.unit) (postWhisker k V W (a PUnit.unit))
  lmap_id a b := by
    ext x
    simp [preWhisker]
  lmap_comp b g g' := by
    ext x
    simp [preWhisker]
  rmap_id a b := by
    ext x
    simp [postWhisker]
  rmap_comp := by
    intro a b b' b'' h h'
    ext x
    simp [postWhisker]
  lmap_rmap g h := by
    ext x
    simp [preWhisker, postWhisker]

/-- The classes of the cut nets form a cowedge of the bimodule: this is the invariance of a
net under slides across the radius. -/
def cowedge (V W : C) : (bimodule k V W).Cowedge (Hom k V W) where
  ι a := mk k (a PUnit.unit)
  condition _ _ g x := mk_slide k (g PUnit.unit) x

section Simples

variable {J : Type*} [DecidableEq J] (S : J → C)

/-- The map from the direct sum over `j` of the spaces of morphisms `S j ⊗ V ⟶ W ⊗ S j` to the
space of nets on the annulus from `V` to `W`: an element of the summand of `j` goes to the net
with the strand `S j` across the radius. -/
def ofSimples (V W : C) : (⨁ j, (S j ⊗ V ⟶ W ⊗ S j)) →ₗ[k] Hom k V W :=
  toModule k J _ fun j => mk k (S j)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The map `ofSimples` sends a morphism `f : S j ⊗ V ⟶ W ⊗ S j` in the summand of `j` to the class
of the cut net with the strand `S j` across the radius and `f` in the rectangle. -/
theorem ofSimples_lof (V W : C) (j : J) (f : S j ⊗ V ⟶ W ⊗ S j) :
    ofSimples k S V W (lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) j f) = mk k (S j) f := by
  simp [ofSimples]

/-- The restriction of morphisms `X ⊗ V ⟶ W ⊗ X` to the summands of a decomposition of `X`
into members of the family `S`: the restriction of `f` to the summand `S j` of `X` lies in the
summand of `j`, and the restrictions to the several summands are added up. -/
def restrict {X : C} (D : Semisimple.Decomposition S X) (V W : C) :
    (X ⊗ V ⟶ W ⊗ X) →ₗ[k] ⨁ j, (S j ⊗ V ⟶ W ⊗ S j) :=
  ∑ t : Fin D.n, lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) (D.idx t) ∘ₗ
    postWhisker k V W _ (D.π t) ∘ₗ preWhisker k V W _ (D.ι t)

/-- The restriction of `f : X ⊗ V ⟶ W ⊗ X` to the summands of a decomposition `D` of `X` is the sum
over the summands `t` of `D` of the morphism `D.ι t ▷ V ≫ f ≫ W ◁ D.π t`, in the summand of `D.idx
t`. -/
theorem restrict_apply {X : C} (D : Semisimple.Decomposition S X) (V W : C)
    (f : X ⊗ V ⟶ W ⊗ X) :
    restrict k S D V W f = ∑ t : Fin D.n,
      lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) (D.idx t) (D.ι t ▷ V ≫ f ≫ W ◁ D.π t) := by
  simp [restrict, preWhisker, postWhisker]

/-- The direct sum over the labellings of the one-element set by `J` is the direct sum over
`J`. -/
def unitSum (V W : C) :
    DirectSum (PUnit.{1} → J) ((bimodule k V W).simpleSummand S) →ₗ[k]
      ⨁ j, (S j ⊗ V ⟶ W ⊗ S j) :=
  toModule k (PUnit.{1} → J) _ fun l =>
    lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) (l PUnit.unit)

/-- Under `unitSum`, the comparison map of the family bimodule of the cut nets at a decomposition
`D` of `X` is the restriction to the summands of `D`. -/
theorem unitSum_toSimples {X : C} (D : Semisimple.Decomposition S X) (V W : C)
    (f : X ⊗ V ⟶ W ⊗ X) :
    unitSum k S V W ((bimodule k V W).toSimples S (a := fun _ => X) (fun _ => D) f) =
      restrict k S D V W f := by
  rw [FamilyBimodule.toSimples_apply, map_sum, restrict_apply]
  refine (Fintype.sum_equiv (Equiv.funUnique PUnit.{1} (Fin D.n)) _ _ fun t => ?_)
  simp only [unitSum, toModule_lof, MultilinearMap.ofSubsingleton_apply_apply, preWhisker,
    postWhisker, LinearMap.mk₂_apply, Category.assoc]
  rfl

omit [DecidableEq J] in
/-- The map to the vertex of the cowedge of the cut nets is `ofSimples` on the direct sum over
`J`. -/
theorem ofSimples_unitSum [DecidableEq J] (V W : C)
    (z : DirectSum (PUnit.{1} → J) ((bimodule k V W).simpleSummand S)) :
    ofSimples k S V W (unitSum k S V W z) = (cowedge k V W).desc S z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of l x =>
    rw [← lof_eq_of k, FamilyBimodule.Cowedge.desc_lof]
    simp only [unitSum, toModule_lof]
    exact ofSimples_lof k S V W (l PUnit.unit) x
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']

variable (hS : HomOrthogonal S) (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))

include hS hend in
/-- The restrictions to the summands of decompositions of `X` and `Y` do not distinguish the
two sides of a slide of `φ : X ⟶ Y` across the radius. -/
theorem restrict_slide {X Y : C} (D : Semisimple.Decomposition S X)
    (D' : Semisimple.Decomposition S Y) (V W : C) (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X) :
    restrict k S D V W (φ ▷ V ≫ f) = restrict k S D' V W (f ≫ W ◁ φ) := by
  rw [← unitSum_toSimples, ← unitSum_toSimples]
  exact congrArg (unitSum k S V W) ((bimodule k V W).toSimples_dinatural S hS hend
    (a := fun _ => X) (b := fun _ => Y) (fun _ => D) (fun _ => D') (fun _ => φ) f)

include hS hend in
/-- The restriction of a morphism `S j ⊗ V ⟶ W ⊗ S j` to the summands of a decomposition of
the member `S j` of the family is the morphism itself, in the summand of `j`. -/
theorem restrict_self (j : J) (D : Semisimple.Decomposition S (S j)) (V W : C)
    (f : S j ⊗ V ⟶ W ⊗ S j) :
    restrict k S D V W f = lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) j f := by
  rw [← unitSum_toSimples,
    (bimodule k V W).toSimples_self S hS hend (fun _ => j) (fun _ => D) f]
  simp [unitSum]

variable (dec : ∀ X : C, Semisimple.Decomposition S X)

open scoped Classical in
/-- The restriction of a net on the annulus to the members of the family `S`: the class of
`f : X ⊗ V ⟶ W ⊗ X` goes to the sum, over the summands `S j` of the chosen decomposition of
`X`, of the restriction of `f` to that summand, in the summand of `j`. -/
def toSimples (V W : C) : Hom k V W →ₗ[k] ⨁ j, (S j ⊗ V ⟶ W ⊗ S j) :=
  (slide k V W).liftQ (toModule k C _ fun X => restrict k S (dec X) V W) (by
    rw [slide, Submodule.span_le]
    rintro _ ⟨X, Y, φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
    exact restrict_slide k S hS hend (dec X) (dec Y) V W φ f)

/-- The map `toSimples` sends the class of the cut net `f : X ⊗ V ⟶ W ⊗ X` to the restriction of `f`
to the summands of the chosen decomposition of `X`. -/
theorem toSimples_mk (V W : C) (X : C) (f : X ⊗ V ⟶ W ⊗ X) :
    toSimples k S hS hend dec V W (mk k X f) = restrict k S (dec X) V W f := by
  classical
  change (slide k V W).liftQ _ _ ((slide k V W).mkQ (lof k C (fun X => (X ⊗ V ⟶ W ⊗ X)) X f)) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, toModule_lof]

/-- The map `toSimples` is a left inverse of the map `ofSimples`. -/
theorem toSimples_ofSimples (V W : C) (x : ⨁ j, (S j ⊗ V ⟶ W ⊗ S j)) :
    toSimples k S hS hend dec V W (ofSimples k S V W x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j f =>
    rw [← lof_eq_of k, ofSimples_lof, toSimples_mk, restrict_self k S hS hend]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The map `ofSimples` is a left inverse of the map `toSimples`: a net on the annulus is the sum of
its restrictions to the members of the family `S`. -/
theorem ofSimples_toSimples (V W : C) (y : Hom k V W) :
    ofSimples k S V W (toSimples k S hS hend dec V W y) = y := by
  induction y using Hom.induction_on with
  | zero => simp
  | mk X f =>
    rw [toSimples_mk, ← unitSum_toSimples, ofSimples_unitSum]
    exact (cowedge k V W).desc_toSimples S (a := fun _ => X) (fun _ => dec X) f
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **Nets on the annulus over a split semisimple category.** If every object is a finite direct
sum of members of the family `S`, which is Hom-orthogonal with scalar endomorphisms, then the
space of nets on the annulus from `V` to `W` is the direct sum over `j` of the spaces of
morphisms `S j ⊗ V ⟶ W ⊗ S j`: every net is a unique sum of nets whose strand across the
radius is a member of the family. -/
def simplesEquiv (V W : C) : (⨁ j, (S j ⊗ V ⟶ W ⊗ S j)) ≃ₗ[k] Hom k V W :=
  LinearEquiv.ofLinearMap (ofSimples k S V W) (toSimples k S hS hend dec V W)
    (LinearMap.ext (ofSimples_toSimples k S hS hend dec V W))
    (LinearMap.ext (toSimples_ofSimples k S hS hend dec V W))

end Simples

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

open scoped Classical in
/-- **Nets on the annulus over a fusion category**: the space of nets from `V` to `W` is the
direct sum, over the classes `a` of simple objects, of the spaces of morphisms
`a ⊗ V ⟶ W ⊗ a`. -/
def fusionEquiv (V W : C) : (⨁ a : SimpleClass C, (a.out ⊗ V ⟶ W ⊗ a.out)) ≃ₗ[k] Hom k V W :=
  have := IsLocallyFinite.hasKernels k C
  simplesEquiv k (fun a : SimpleClass C => a.out) SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun X => (nonempty_decomposition_out k X).some) V W

open scoped Classical in
/-- The equivalence `fusionEquiv` sends a morphism `f : a.out ⊗ V ⟶ W ⊗ a.out` in the summand of the
class `a` to the class of the cut net with the strand `a.out` across the radius and `f` in the
rectangle. -/
theorem fusionEquiv_lof (V W : C) (a : SimpleClass C) (f : a.out ⊗ V ⟶ W ⊗ a.out) :
    fusionEquiv k V W (lof k (SimpleClass C) (fun a => (a.out ⊗ V ⟶ W ⊗ a.out)) a f) =
      mk k a.out f :=
  ofSimples_lof k (fun a : SimpleClass C => a.out) V W a f

/-- Over a fusion category two cut nets whose strands across the radius represent different
classes of simple objects are different, unless both are zero. -/
theorem mk_out_ne_mk_out {V W : C} {a b : SimpleClass C} (hab : a ≠ b)
    {f : a.out ⊗ V ⟶ W ⊗ a.out} (hf : f ≠ 0) (g : b.out ⊗ V ⟶ W ⊗ b.out) :
    mk k a.out f ≠ mk k b.out g := by
  classical
  intro h
  rw [← fusionEquiv_lof, ← fusionEquiv_lof] at h
  have h' := DFunLike.congr_fun ((fusionEquiv k V W).injective h) a
  rw [lof_eq_of k, lof_eq_of k, of_eq_same, of_eq_of_ne _ _ _ hab] at h'
  exact hf h'

/-- The dimension of the space of nets on the annulus from `V` to `W` over a fusion category:
the sum over the classes `a` of simple objects of the dimensions of the spaces of morphisms
`a ⊗ V ⟶ W ⊗ a`. -/
theorem finrank_hom [Fintype (SimpleClass C)] (V W : C) :
    Module.finrank k (Hom k V W) =
      ∑ a : SimpleClass C, Module.finrank k (a.out ⊗ V ⟶ W ⊗ a.out) := by
  classical
  have : ∀ a : SimpleClass C, Module.Finite k (a.out ⊗ V ⟶ W ⊗ a.out) :=
    fun a => IsLocallyFinite.finite_hom _ _
  rw [← (fusionEquiv k V W).finrank_eq, Module.finrank_directSum]

/-- Over a fusion category, the nets on the annulus without boundary points form a space whose
dimension is the number of classes of simple objects: one net for each simple object, the
circle around the annulus coloured by it. -/
theorem finrank_hom_unit : Module.finrank k (Hom k (𝟙_ C) (𝟙_ C)) = Nat.card (SimpleClass C) := by
  have := IsLocallyFinite.hasKernels k C
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [finrank_hom, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Module.Finite k (a.out ⟶ a.out) := IsLocallyFinite.finite_hom _ _
  rw [(Linear.homCongr k (ρ_ a.out) (λ_ a.out)).finrank_eq,
    finrank_endomorphism_simple_eq_one k a.out]

end Fusion

end TensorCat.CutNets
