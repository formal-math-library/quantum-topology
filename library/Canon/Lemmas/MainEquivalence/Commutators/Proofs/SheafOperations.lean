import Canon.Lemmas.MainEquivalence.Commutators.TensorOperations
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.FusedDiagonals

/-!
# Operations to sheaves

Let objects over colours with labels be read as tuples of sheaves.  The maps from an object to the
colour of a sheaf are the operations from its reading to the sheaf.  These operations can be pulled
back along maps of labels, and this keeps their tensor products.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SheafOp`: the operations from the reading of an object to a sheaf.
* `SatakeTheory.MainEquivalence.SheafOp.relabel`: their pullbacks along maps of labels, with
  `SatakeTheory.MainEquivalence.SheafOp.relabel_tensor`.
* `SatakeTheory.MainEquivalence.SheafOp.existsUnique_ofHom`: the maps to the colour of a sheaf.
* `SatakeTheory.MainEquivalence.SheafOp.ofPart`: the sheaf at one position of a tuple.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)
  {m n : ℕ}

/-- The sheaves as readings. -/
abbrev sheafReadings (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤
    Colours (R.isOperatorCategory n) :=
  colourFunctor (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory n) (R.sheaf n)

/-- The operations from the reading of an object to a sheaf. -/
abbrev SheafOp (x : BaseChange (CommonLabels.forget (Fin (n + 1))) P)
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :=
  OpTo (sheafReadings R n) ((R.read n).obj x) A

/-- Readings of sheaves at other labels are those of the pullbacks. -/
def pullReadings (φ : Fin (m + 1) → Fin (n + 1)) :
    sheafReadings R m ⋙ colourFunctor (R.isOperatorCategory m) (R.isOperatorCategory n) (R.pull φ) ⟶
      sheafRelabel φ ⋙ sheafReadings R n :=
  (colourFunctorComp _ _ _ (R.sheaf m) (R.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (R.sheaf_pull φ) : (R.sheaf m).comp (R.pull φ) =
      (sheafTuples.relabel hm X W φ).comp (R.sheaf n))).hom ≫
      (colourFunctorComp _ _ _ (sheafTuples.relabel hm X W φ) (R.sheaf n)).hom

instance (φ : Fin (m + 1) → Fin (n + 1)) : NatTrans.IsMonoidal (pullReadings R φ) :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp (isOperatorCategory_homotopyIndex _)
    (R.isOperatorCategory m) (R.isOperatorCategory n) (R.sheaf m) (R.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (R.sheaf_pull φ) : (R.sheaf m).comp (R.pull φ) =
      (sheafTuples.relabel hm X W φ).comp (R.sheaf n))).hom ≫
      (colourFunctorComp (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (R.isOperatorCategory n) (sheafTuples.relabel hm X W φ) (R.sheaf n)).hom))

/-- Their components are identifications. -/
theorem pullReadings_app (φ : Fin (m + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))) :
    ((pullReadings R φ).app A).1 = eqToHom (Functor.congr_obj (R.sheaf_pull φ) A.1) := by
  have h := congrArg Subtype.val (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (R.isOperatorCategory n) (OperatorMap.ext' (R.sheaf_pull φ) : (R.sheaf m).comp (R.pull φ) =
      (sheafTuples.relabel hm X W φ).comp (R.sheaf n)) A)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  exact eqToHom_map Functor.Fiber.fiberInclusion _

namespace SheafOp

variable {x y : BaseChange (CommonLabels.forget (Fin (m + 1))) P}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))}

section

variable (φ : Fin (m + 1) → Fin (n + 1))

/-- An operation, at other labels. -/
def relabel (u : SheafOp R x A) :
    SheafOp R ((relabelObjects φ).obj x) ((sheafRelabel φ).obj A) :=
  (OpTo.push (R.pull φ) (pullReadings R φ) u).comp
    (eqToHom (Functor.congr_obj (R.relabel_read φ) x))

theorem relabel_map (u : SheafOp R x A) (s : A ⟶ B) :
    relabel R φ (OpTo.map u s) = (relabel R φ u).map ((sheafRelabel φ).map s) :=
  (congrArg (_ ≫ ·) (OpTo.push_map _ _ u s)).trans (OpTo.comp_map _ _ _).symm

theorem relabel_comp (p : y ⟶ x) (u : SheafOp R x A) :
    relabel R φ (OpTo.comp ((R.read m).map p) u) =
      (relabel R φ u).comp ((R.read n).map ((relabelObjects φ).map p)) := by
  have h : (R.read n).map ((relabelObjects φ).map p) ≫
      eqToHom (Functor.congr_obj (R.relabel_read φ) x) =
        eqToHom (Functor.congr_obj (R.relabel_read φ) y) ≫
          (R.pull φ).functor.map ((R.read m).map p) := by
    have h := Functor.congr_hom (R.relabel_read φ) p
    rw [Functor.comp_map] at h
    rw [h]
    simp
  refine (congrArg (_ ≫ ·) (OpTo.push_comp _ _ _ u)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

theorem obj_read_relabel (x : BaseChange (CommonLabels.forget (Fin (m + 1))) P) :
    (O n).obj ((R.read n).obj ((relabelObjects φ).obj x)) = (O m).obj ((R.read m).obj x) :=
  (Functor.congr_obj (R.read_comp n) ((relabelObjects φ).obj x)).trans
    (Functor.congr_obj (R.read_comp m) x).symm

theorem positions_relabel (u : SheafOp R x A) :
    (relabel R φ u).positions = eqToHom (obj_read_relabel R φ x) ≫ u.positions := by
  refine (OpTo.positions_comp _ _).trans ((congrArg (_ ≫ ·) (OpTo.positions_push _ _ u)).trans ?_)
  rw [eqToHom_map, ← Category.assoc, eqToHom_trans]

theorem disjoint_relabel {u : SheafOp R x A} {v : SheafOp R x B}
    (H : Operators.Disjoint u.positions v.positions) :
    Operators.Disjoint (relabel R φ u).positions (relabel R φ v).positions := by
  rw [positions_relabel, positions_relabel]
  exact H.comp _

theorem relabel_tensor {u : SheafOp R x A} {v : SheafOp R x B}
    (H : Operators.Disjoint u.positions v.positions) :
    relabel R φ (OpTo.tensor u v H) =
      ((relabel R φ u).tensor (relabel R φ v) (disjoint_relabel R φ H)).map
        (μ (sheafRelabel φ) A B) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_tensor _ _ H)).trans ?_
  exact (OpTo.comp_map _ _ _).symm.trans (congrArg (OpTo.map · _) (OpTo.comp_tensor _ _))

end

/-- The reading of a map to the colour of a sheaf. -/
def ofHom (f : x ⟶ (R.point m).obj A) : SheafOp R x A :=
  (R.read m).map f ≫ eqToHom (R.read_point A)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_conj_eqToHom {C : Type*} [Category* C] {a b c d e : C} (p : a ⟶ b) (h : b = c)
    (f : c ⟶ d) (h' : e = d) :
    (p ≫ eqToHom h ≫ f ≫ eqToHom h'.symm) ≫ eqToHom h' = (p ≫ eqToHom h) ≫ f := by
  subst h h'
  simp

theorem ofHom_map (f : x ⟶ (R.point m).obj A) (s : A ⟶ B) :
    ofHom R (f ≫ (R.point m).map s) = (ofHom R f).map s :=
  (congrArg (· ≫ eqToHom _) (((R.read m).map_comp _ _).trans
    (congrArg (_ ≫ ·) (R.read_map_point s)))).trans (comp_conj_eqToHom _ _ _ _)

theorem ofHom_comp (p : y ⟶ x) (f : x ⟶ (R.point m).obj A) :
    ofHom R (p ≫ f) = (ofHom R f).comp ((R.read m).map p) :=
  (congrArg (· ≫ _) ((R.read m).map_comp p f)).trans (Category.assoc _ _ _)

variable {x' : BaseChange (CommonLabels.forget (Fin (n + 1))) P}

/-- The reading of a map to the colour of a sheaf at other labels. -/
def ofPart (φ : Fin (m + 1) → Fin (n + 1))
    (f : x' ⟶ (relabelObjects φ).obj ((R.point m).obj A)) : SheafOp R x' ((sheafRelabel φ).obj A) :=
  (R.read n).map f ≫ eqToHom (R.read_relabel_point φ A)

/-- The sheaf at one position is natural in the sheaf. -/
theorem ofPart_map (φ : Fin (m + 1) → Fin (n + 1))
    (f : x' ⟶ (relabelObjects φ).obj ((R.point m).obj A)) (s : A ⟶ B) :
    ofPart R φ (f ≫ (relabelObjects φ).map ((R.point m).map s)) =
      (ofPart R φ f).map ((sheafRelabel φ).map s) :=
  (congrArg (· ≫ eqToHom _) (((R.read n).map_comp _ _).trans
    (congrArg (_ ≫ ·) (R.read_relabel_map φ s)))).trans (comp_conj_eqToHom _ _ _ _)

/-- The sheaf at one position, after a map. -/
theorem ofPart_comp (φ : Fin (m + 1) → Fin (n + 1))
    {y' : BaseChange (CommonLabels.forget (Fin (n + 1))) P} (p : y' ⟶ x')
    (f : x' ⟶ (relabelObjects φ).obj ((R.point m).obj A)) :
    ofPart R φ (p ≫ f) = (ofPart R φ f).comp ((R.read n).map p) :=
  (congrArg (· ≫ _) ((R.read n).map_comp p f)).trans (Category.assoc _ _ _)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eqToHom_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c : C}
    {r s t : D} {q : r ⟶ s} (f : a ⟶ b) (h : b = c) (h₁ : r = F.obj a) (h₂ : F.obj c = t)
    (h₃ : s = F.obj b) (h₄ : s = t) (e : q = eqToHom h₁ ≫ F.map f ≫ eqToHom h₃.symm) :
    eqToHom h₁ ≫ F.map (f ≫ eqToHom h) ≫ eqToHom h₂ = q ≫ eqToHom h₄ := by
  subst h e h₂ h₁
  simp

theorem relabel_ofHom (φ : Fin (m + 1) → Fin (n + 1)) (f : x ⟶ (R.point m).obj A) :
    relabel R φ (ofHom R f) = ofPart R φ ((relabelObjects φ).map f) := by
  refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (pullReadings_app R φ A))).trans ?_
  exact eqToHom_map_comp (R.pull φ).functor ((R.read m).map f) (R.read_point A) _ _
    (Functor.congr_obj (R.relabel_read φ) _) _ (Functor.congr_hom (R.relabel_read φ) f)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_eqToHom_eqToHom {C : Type*} [Category* C] {a b c d : C} (f : a ⟶ b)
    (h : b = c) (h' : c = d) (h'' : b = d) : (f ≫ eqToHom h) ≫ eqToHom h' = f ≫ eqToHom h'' := by
  subst h h'
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
variable (X W) in
/-- Maps of labels compose. -/
theorem spreadDiagonal_relabel {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)}
    {χ : Fin (m + 1) → Fin (n + 1)} {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i) :
    (spreadDiagonal X W fun i : Labels.{u} m => (⟨χ i.down⟩ : Labels.{u} n)) ≫
        (spreadDiagonal X W fun i : Labels.{u} l => (⟨φ i.down⟩ : Labels.{u} m)) =
      spreadDiagonal X W fun i : Labels.{u} l => (⟨ω i.down⟩ : Labels.{u} n) :=
  (spreadDiagonal_comp X W (fun i : Labels.{u} l => (⟨φ i.down⟩ : Labels.{u} m))
    fun i : Labels.{u} m => (⟨χ i.down⟩ : Labels.{u} n)).symm.trans
      (congrArg (spreadDiagonal X W) (funext fun i => congrArg ULift.up (h i.down)))

/-- The pullback of a pullback along maps of labels. -/
theorem sheafRelabel_comp {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i) :
    sheafRelabel (hm := hm) (X := X) (W := W) φ ⋙ sheafRelabel χ = sheafRelabel ω :=
  pullbackColourMap_comp hm (spreadDiagonal_relabel X W h)

theorem obj_sheafRelabel_comp {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)}
    {χ : Fin (m + 1) → Fin (n + 1)} {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i)
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))) :
    (sheafRelabel ω).obj A = (sheafRelabel χ).obj ((sheafRelabel φ).obj A) :=
  (Functor.congr_obj (sheafRelabel_comp h) A).symm

/-- The pullback of a pullback of a sheaf. -/
def relabelIso {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i)
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))) :
    (sheafRelabel ω).obj A ≅ (sheafRelabel χ).obj ((sheafRelabel φ).obj A) :=
  eqToIso (obj_sheafRelabel_comp h A)

theorem relabelIso_hom {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i)
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))) :
    (relabelIso h A).hom = eqToHom (obj_sheafRelabel_comp h A) := by
  rw [relabelIso, eqToIso.hom]

theorem relabel_ofPart {l : ℕ} {φ : Fin (l + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i)
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))}
    (f : x ⟶ (relabelObjects φ).obj ((R.point l).obj A)) :
    relabel R χ (ofPart R φ f) =
      (ofPart R ω ((relabelObjects χ).map f ≫ eqToHom (relabelObjects_comp h _))).map
        (relabelIso h A).hom := by
  obtain rfl : χ ∘ φ = ω := funext h
  have e : (R.read n).obj ((relabelObjects χ).obj ((relabelObjects φ).obj ((R.point l).obj A))) =
      (R.sheaf n).functor.obj ((sheafRelabel χ).obj ((sheafRelabel φ).obj A)).1 :=
    (Functor.congr_obj (R.relabel_read χ) _).trans ((congrArg (R.pull χ).functor.obj
      (R.read_relabel_point φ A)).trans (Functor.congr_obj (R.sheaf_pull χ) _))
  have e₁ : relabel R χ (ofPart R φ f) = (R.read n).map ((relabelObjects χ).map f) ≫ eqToHom e := by
    refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (pullReadings_app R χ _))).trans ?_
    exact eqToHom_map_comp (R.pull χ).functor ((R.read m).map f) (R.read_relabel_point φ A) _ _
      (Functor.congr_obj (R.relabel_read χ) _) e (Functor.congr_hom (R.relabel_read χ) f)
  have e₂ : (relabelObjects χ).map f ≫ eqToHom (relabelObjects_comp h _) =
      (relabelObjects χ).map f := Category.comp_id _
  rw [relabelIso_hom]
  refine e₁.trans (Eq.trans ?_ (OpTo.map_eqToHom _ (obj_sheafRelabel_comp h A)).symm)
  rw [e₂]
  exact (comp_eqToHom_eqToHom _ _ _ _).symm

theorem positions_ofPart {φ : Fin (m + 1) → Fin (n + 1)}
    (f : x' ⟶ (relabelObjects φ).obj ((R.point m).obj A)) : (ofPart R φ f).positions =
      eqToHom (Functor.congr_obj (R.read_comp n) x') ≫ FactorisationOperad.toFinPtd.map f.base.1 :=
  (R.selection_read f (c := (sheafReadings R n).obj _) (R.read_relabel_point φ A) rfl).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem isUniversalArrow_eqToHom {C : Type*} [Category* C] (p : C ⥤ FinPtd.{u + 1})
    {a b : C} (h : a = b) : IsUniversalArrow p (eqToHom h) :=
  isUniversalArrow_of_isIso _

theorem isUniversalArrow_ofPart {φ : Fin (m + 1) → Fin (n + 1)}
    {f : x' ⟶ (relabelObjects φ).obj ((R.point m).obj A)}
    (hf : P.IsStronglyCocartesian f.base.1 f.total) : IsUniversalArrow (O n) (ofPart R φ f) :=
  (R.isUniversalArrow_read f hf).comp (isUniversalArrow_eqToHom _ _)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (h : p.IsHomLift f g) (e : b = c) :
    p.IsHomLift f (g ≫ eqToHom e) := by
  subst e
  simpa using h

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eq_comp_eqToHom_iff {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : a ⟶ c}
    (e : b = c) : f = g ≫ eqToHom e.symm ↔ f ≫ eqToHom e = g := by
  subst e
  simp

/-- **Maps to the colour of a sheaf** are the operations to the sheaf. -/
theorem existsUnique_ofHom (f : x.base ⟶ CommonLabels.whole m) {u : SheafOp R x A}
    (hu : u.positions =
      eqToHom (Functor.congr_obj (R.read_comp m) x) ≫ FactorisationOperad.toFinPtd.map f.1) :
    ∃! φ : x ⟶ (R.point m).obj A, φ.base = f ∧ ofHom R φ = u :=
  (existsUnique_congr fun _ => and_congr_right' (eq_comp_eqToHom_iff _)).1
    (R.existsUnique_hom f (isHomLift_comp_eqToHom (isHomLift_of_selection
      (x := (sheafReadings R m).obj A) u (Functor.congr_obj (R.read_comp m) x) hu)
        (R.read_point A).symm))

/-- Maps to the colour of a sheaf are equal if their bases and readings are. -/
theorem hom_ext {f g : x ⟶ (R.point m).obj A} (h : f.base = g.base)
    (h' : ofHom R f = ofHom R g) : f = g :=
  R.hom_ext h ((cancel_mono (eqToHom (R.read_point A))).1 h')

/-- A map to the colour of a sheaf is cocartesian if its reading is universal. -/
theorem isStronglyCocartesian_of_ofHom {f : x ⟶ (R.point m).obj A}
    (h : IsUniversalArrow (O m) (ofHom R f)) : P.IsStronglyCocartesian f.base.1 f.total :=
  R.isStronglyCocartesian_of_read (((congrArg (IsUniversalArrow (O m))
    ((eq_comp_eqToHom_iff (R.read_point A)).2 rfl))).mpr
      (h.comp (isUniversalArrow_eqToHom (O m) (R.read_point A).symm)))

end SheafOp

end SatakeTheory.MainEquivalence
