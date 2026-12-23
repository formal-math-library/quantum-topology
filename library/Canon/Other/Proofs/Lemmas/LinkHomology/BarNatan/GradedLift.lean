import Canon.Other.Proofs.Lemmas.Category.Mat.Additive
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedDegree
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy

/-!
# From complexes of dotted cobordisms to graded complexes

The part of the right degree of each entry sends chain maps and homotopies between graded
complexes without their shifts back to the graded category. So a homotopy equivalence whose two
maps have the degree of the shifts is one of graded complexes.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory

variable {k : Type*} [CommRing k] {n : ℕ}

namespace DottedCob

variable {X Y Z : DottedCob k n}

/-- Every morphism is a combination of cobordisms. -/
theorem induction_ofCobordism {p : (X ⟶ Y) → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (cob : ∀ (c : k) (f : Cobordism X.smoothing Y.smoothing), p (c • ofCobordism f))
    (x : X ⟶ Y) : p x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => rw [Submodule.Quotient.mk_add]; exact add _ _ ha hb
  | single f c => rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]; exact cob c f

/-- A part of one degree has that degree. -/
theorem degreePart_mem (d : ℤ) (x : X ⟶ Y) :
    degreePart d X.smoothing Y.smoothing x ∈ homogeneous k d X Y := by
  refine induction_ofCobordism (p := fun z => degreePart d X.smoothing Y.smoothing z ∈
    homogeneous k d X Y) ?_ (fun a b ha hb => ?_) (fun c f => ?_) x
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem ha hb
  · rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    erw [degreePart_localClass]
    split_ifs with h
    · exact h ▸ ofCobordism_mem_homogeneous f
    · exact zero_mem _

/-- Composing first with a morphism of degree `a` moves the parts up by `a`. -/
theorem degreePart_comp_left {a e : ℤ} {x : X ⟶ Y} (hx : x ∈ homogeneous k a X Y) (d : ℤ)
    (he : a + d = e) (y : Y ⟶ Z) :
    degreePart e X.smoothing Z.smoothing (x ≫ y) = x ≫ degreePart d Y.smoothing Z.smoothing y := by
  refine induction_ofCobordism (p := fun z => degreePart e X.smoothing Z.smoothing (x ≫ z) =
    x ≫ degreePart d Y.smoothing Z.smoothing z) ?_ (fun u v hu hv => ?_) (fun c g => ?_) y
  · rw [map_zero, Limits.comp_zero]
    exact map_zero _
  · rw [map_add, Preadditive.comp_add, Preadditive.comp_add, ← hu, ← hv]
    exact map_add _ _ _
  · have hg := ofCobordism_mem_homogeneous (k := k) g
    rw [map_smul, Linear.comp_smul, Linear.comp_smul]
    refine (map_smul _ c _).trans (congrArg (c • ·) ?_)
    rw [degreePart_of_mem (comp_mem_homogeneous hx hg), degreePart_of_mem hg]
    by_cases h : g.degree = d
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, Limits.comp_zero]

/-- Composing last with a morphism of degree `a` moves the parts up by `a`. -/
theorem degreePart_comp_right {a e : ℤ} {y : Y ⟶ Z} (hy : y ∈ homogeneous k a Y Z) (d : ℤ)
    (he : d + a = e) (x : X ⟶ Y) :
    degreePart e X.smoothing Z.smoothing (x ≫ y) = degreePart d X.smoothing Y.smoothing x ≫ y := by
  refine induction_ofCobordism (p := fun z => degreePart e X.smoothing Z.smoothing (z ≫ y) =
    degreePart d X.smoothing Y.smoothing z ≫ y) ?_ (fun u v hu hv => ?_) (fun c g => ?_) x
  · rw [map_zero, Limits.zero_comp]
    exact map_zero _
  · rw [map_add, Preadditive.add_comp, Preadditive.add_comp, ← hu, ← hv]
    exact map_add _ _ _
  · have hg := ofCobordism_mem_homogeneous (k := k) g
    rw [map_smul, Linear.smul_comp, Linear.smul_comp]
    refine (map_smul _ c _).trans (congrArg (c • ·) ?_)
    rw [degreePart_of_mem (comp_mem_homogeneous hg hy), degreePart_of_mem hg]
    by_cases h : g.degree = d
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, Limits.zero_comp]

end DottedCob

namespace GradedDottedCob

variable (k n) in
/-- Forgetting shifts and degrees, entry by entry. -/
abbrev forgetMat : Mat_ (GradedDottedCob k n) ⥤ Mat_ (DottedCob k n) :=
  (forget k n).mapMat_

variable (k n) in
/-- Forgetting shifts and degrees in complexes. -/
abbrev forgetComplex :
    CochainComplex (Mat_ (GradedDottedCob k n)) ℤ ⥤ CochainComplex (Mat_ (DottedCob k n)) ℤ :=
  (forgetMat k n).mapHomologicalComplex (ComplexShape.up ℤ)

variable {M N P : Mat_ (GradedDottedCob k n)}

/-- The parts of the degree of the shifts of the entries of a matrix. -/
def gradedPart : ((forgetMat k n).obj M ⟶ (forgetMat k n).obj N) →+ (M ⟶ N) :=
  AddMonoidHom.mk' (fun h i j => ⟨degreePart ((M.X i).shift - (N.X j).shift) _ _ (h i j),
    DottedCob.degreePart_mem _ _⟩) fun h h' => Mat_.hom_ext _ _ fun i j => Subtype.ext
    (map_add (degreePart ((M.X i).shift - (N.X j).shift) _ _) (h i j) (h' i j))

/-- A matrix of the graded category is its own graded part. -/
theorem gradedPart_map (f : M ⟶ N) : gradedPart ((forgetMat k n).map f) = f :=
  Mat_.hom_ext _ _ fun i j =>
    Subtype.ext ((DottedCob.degreePart_of_mem (f i j).2).trans (if_pos rfl))

/-- A matrix with entries of the degree of the shifts is its graded part. -/
theorem map_gradedPart {h : (forgetMat k n).obj M ⟶ (forgetMat k n).obj N}
    (hh : ∀ i j, h i j ∈ DottedCob.homogeneous k ((M.X i).shift - (N.X j).shift) _ _) :
    (forgetMat k n).map (gradedPart h) = h :=
  Mat_.hom_ext _ _ fun i j => (DottedCob.degreePart_of_mem (hh i j)).trans (if_pos rfl)

/-- The graded part commutes with a graded matrix before it. -/
theorem gradedPart_map_comp (f : M ⟶ N) (h : (forgetMat k n).obj N ⟶ (forgetMat k n).obj P) :
    gradedPart ((forgetMat k n).map f ≫ h) = f ≫ gradedPart h := by
  refine Mat_.hom_ext _ _ fun i l => Subtype.ext ?_
  refine Eq.trans ?_ ((congrArg Subtype.val (Mat_.comp_apply f (gradedPart h) i l)).trans
    ((forget k n).map_sum (fun j => f i j ≫ gradedPart h j l) _)).symm
  show degreePart _ _ _ (((forgetMat k n).map f ≫ h) i l) = _
  refine (congrArg (degreePart ((M.X i).shift - (P.X l).shift) _ _)
    (Mat_.comp_apply ((forgetMat k n).map f) h i l)).trans ?_
  refine (map_sum (degreePart ((M.X i).shift - (P.X l).shift) _ _) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact DottedCob.degreePart_comp_left (f i j).2 _ (sub_add_sub_cancel _ _ _) _

/-- The graded part commutes with a graded matrix after it. -/
theorem gradedPart_comp_map (h : (forgetMat k n).obj M ⟶ (forgetMat k n).obj N) (f : N ⟶ P) :
    gradedPart (h ≫ (forgetMat k n).map f) = gradedPart h ≫ f := by
  refine Mat_.hom_ext _ _ fun i l => Subtype.ext ?_
  refine Eq.trans ?_ ((congrArg Subtype.val (Mat_.comp_apply (gradedPart h) f i l)).trans
    ((forget k n).map_sum (fun j => gradedPart h i j ≫ f j l) _)).symm
  show degreePart _ _ _ ((h ≫ (forgetMat k n).map f) i l) = _
  refine (congrArg (degreePart ((M.X i).shift - (P.X l).shift) _ _)
    (Mat_.comp_apply h ((forgetMat k n).map f) i l)).trans ?_
  refine (map_sum (degreePart ((M.X i).shift - (P.X l).shift) _ _) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact DottedCob.degreePart_comp_right (f j l).2 _ (sub_add_sub_cancel _ _ _) _

variable {K L : CochainComplex (Mat_ (GradedDottedCob k n)) ℤ}

/-- The entries of a map have the degree of the shifts. -/
def IsShiftHomogeneous (f : (forgetComplex k n).obj K ⟶ (forgetComplex k n).obj L) : Prop :=
  ∀ r i j, f.f r i j ∈
    DottedCob.homogeneous k (((K.X r).X i).shift - ((L.X r).X j).shift) _ _

/-- A chain map between graded complexes, from one between the ungraded ones: the graded parts. -/
def liftHom (f : (forgetComplex k n).obj K ⟶ (forgetComplex k n).obj L) : K ⟶ L where
  f r := gradedPart (f.f r)
  comm' i j _ := (gradedPart_comp_map (f.f i) (L.d i j)).symm.trans
    ((congrArg gradedPart (f.comm i j)).trans (gradedPart_map_comp (K.d i j) (f.f j)))

/-- A graded map lifts to itself. -/
theorem liftHom_map (g : K ⟶ L) : liftHom ((forgetComplex k n).map g) = g :=
  HomologicalComplex.hom_ext _ _ fun r => gradedPart_map (g.f r)

/-- The image of the lift of a map with entries of the degree of the shifts is the map. -/
theorem map_liftHom {f : (forgetComplex k n).obj K ⟶ (forgetComplex k n).obj L}
    (hf : IsShiftHomogeneous f) : (forgetComplex k n).map (liftHom f) = f :=
  HomologicalComplex.hom_ext _ _ fun r => map_gradedPart (hf r)

/-- Homotopic maps have homotopic lifts. -/
def liftHomotopy {f g : (forgetComplex k n).obj K ⟶ (forgetComplex k n).obj L} (h : Homotopy f g) :
    Homotopy (liftHom f) (liftHom g) where
  hom i j := gradedPart (h.hom i j)
  zero i j hij := (congrArg gradedPart (h.zero i j hij)).trans (map_zero _)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    have e := h.comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at e
    refine (congrArg gradedPart e).trans ?_
    refine (map_add _ _ _).trans (congrArg (· + _) ?_)
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      (gradedPart_map_comp (K.d i (i + 1)) (h.hom (i + 1) i))
      (gradedPart_comp_map (h.hom i (i - 1)) (L.d (i - 1) i)))

/-- A homotopy between the images of graded maps gives one between the maps. -/
def homotopyOfForget {f g : K ⟶ L}
    (h : Homotopy ((forgetComplex k n).map f) ((forgetComplex k n).map g)) : Homotopy f g :=
  (Homotopy.ofEq (liftHom_map f).symm).trans ((liftHomotopy h).trans
    (Homotopy.ofEq (liftHom_map g)))

/-- A homotopy equivalence whose maps have the degree of the shifts is one of graded complexes. -/
def homotopyEquivOfForget (e : HomotopyEquiv ((forgetComplex k n).obj K)
    ((forgetComplex k n).obj L))
    (h : IsShiftHomogeneous e.hom) (h' : IsShiftHomogeneous e.inv) : HomotopyEquiv K L where
  hom := liftHom e.hom
  inv := liftHom e.inv
  homotopyHomInvId := homotopyOfForget ((Homotopy.ofEq (by
    rw [Functor.map_comp, map_liftHom h, map_liftHom h'])).trans
      (e.homotopyHomInvId.trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ K).symm)))
  homotopyInvHomId := homotopyOfForget ((Homotopy.ofEq (by
    rw [Functor.map_comp, map_liftHom h, map_liftHom h'])).trans
      (e.homotopyInvHomId.trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ L).symm)))

end GradedDottedCob

end Canon.BarNatan

end
