import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Complexes with a decomposition of their terms

A cube of resolutions is a complex whose terms are finite sums of objects indexed by states, with a
matrix of differentials between them. Maps into and out of a term are determined on the states, and
additive functors carry decompositions to decompositions.
-/

noncomputable section

open CategoryTheory

namespace Canon.Lemmas.LinkHomology

universe v v' w w'

variable {C : Type w} [Category.{v} C] [Preadditive C] {D : Type w'} [Category.{v'} D]
  [Preadditive D] {S : Type} [Fintype S]

/-- A decomposition of the term in degree `l` of a complex as a finite sum of the objects
`obj s` of the states of height `l`, with the matrix of the differential. -/
structure StateDecomposition (X : CochainComplex C ℤ) (height : S → ℤ) (obj : S → C) where
  /-- The inclusion of a state. -/
  incl : ∀ (s : S) (l : ℤ), height s = l → (obj s ⟶ X.X l)
  /-- The projection to a state. -/
  proj : ∀ (s : S) (l : ℤ), height s = l → (X.X l ⟶ obj s)
  incl_proj_self : ∀ (s : S) (l : ℤ) (h : height s = l), incl s l h ≫ proj s l h = 𝟙 _
  incl_proj_ne : ∀ (s t : S) (l : ℤ) (h : height s = l) (h' : height t = l), s ≠ t →
    incl s l h ≫ proj t l h' = 0
  total : ∀ l : ℤ, ∑ s : {s : S // height s = l}, proj s.1 l s.2 ≫ incl s.1 l s.2 = 𝟙 (X.X l)

namespace StateDecomposition

variable {X Y : CochainComplex C ℤ} {height : S → ℤ} {obj obj' : S → C}

/-- The entry of the differential between two states. -/
def entry (P : StateDecomposition X height obj) (s t : S) (l : ℤ) (h : height s = l)
    (h' : height t = l + 1) : obj s ⟶ obj t :=
  P.incl s l h ≫ X.d l (l + 1) ≫ P.proj t (l + 1) h'

/-- Maps into a term agree if their projections to all states do. -/
theorem hom_ext (P : StateDecomposition X height obj) {A : C} {l : ℤ} {f g : A ⟶ X.X l}
    (h : ∀ (t : S) (ht : height t = l), f ≫ P.proj t l ht = g ≫ P.proj t l ht) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← P.total l, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Category.assoc, ← Category.assoc, h t.1 t.2]

/-- Maps out of a term agree if their restrictions to all states do. -/
theorem hom_ext' (P : StateDecomposition X height obj) {A : C} {l : ℤ} {f g : X.X l ⟶ A}
    (h : ∀ (s : S) (hs : height s = l), P.incl s l hs ≫ f = P.incl s l hs ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← P.total l, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Category.assoc, Category.assoc, h s.1 s.2]

/-- An inclusion followed by a projection, in degrees that are equal but written differently. -/
theorem incl_XIsoOfEq_proj (P : StateDecomposition X height obj) [DecidableEq S] (s t : S)
    {l l' : ℤ} (e : l = l') (h : height s = l) (h' : height t = l') :
    P.incl s l h ≫ (X.XIsoOfEq e).hom ≫ P.proj t l' h' =
      if hst : s = t then eqToHom (congrArg obj hst) else 0 := by
  subst e
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  split
  · next hst =>
    subst hst
    rw [P.incl_proj_self, eqToHom_refl]
  · next hst => exact P.incl_proj_ne s t l h h' hst

variable (P : StateDecomposition X height obj)

/-- An additive functor carries decompositions to decompositions. -/
def map (F : C ⥤ D) [F.Additive] :
    StateDecomposition ((F.mapHomologicalComplex _).obj X) height fun s ↦ F.obj (obj s) where
  incl s l h := F.map (P.incl s l h)
  proj s l h := F.map (P.proj s l h)
  incl_proj_self s l h :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (P.incl_proj_self s l h)).trans (F.map_id _))
  incl_proj_ne s t l h h' hst :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (P.incl_proj_ne s t l h h' hst)).trans
        (F.map_zero _ _))
  total l := by
    refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ (F.map_comp _ _).symm) ?_
    exact ((F.map_sum _ _).symm.trans (congrArg F.map (P.total l))).trans (F.map_id _)

theorem map_entry (F : C ⥤ D) [F.Additive] (s t : S) (l : ℤ) (h : height s = l)
    (h' : height t = l + 1) : (P.map F).entry s t l h h' = F.map (P.entry s t l h h') := by
  simp only [entry, F.map_comp]
  rfl

/-- A decomposition by states renamed along an equivalence. -/
def reindex {T : Type} [Fintype T] (e : T ≃ S) :
    StateDecomposition X (fun t ↦ height (e t)) fun t ↦ obj (e t) where
  incl t l h := P.incl (e t) l h
  proj t l h := P.proj (e t) l h
  incl_proj_self t l h := P.incl_proj_self (e t) l h
  incl_proj_ne t t' l h h' ht := P.incl_proj_ne (e t) (e t') l h h' fun he ↦ ht (e.injective he)
  total l := (Fintype.sum_equiv (e.subtypeEquiv fun _ ↦ Iff.rfl) _
    (fun s : {s : S // height s = l} ↦ P.proj s.1 l s.2 ≫ P.incl s.1 l s.2) fun _ ↦ rfl).trans
      (P.total l)

/-- A decomposition with a sign at each state. -/
def twist (ε : S → ℤˣ) : StateDecomposition X height obj where
  incl s l h := (ε s : ℤ) • P.incl s l h
  proj s l h := (ε s : ℤ) • P.proj s l h
  incl_proj_self s l h := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, P.incl_proj_self, smul_smul,
      Int.units_coe_mul_self, one_smul]
  incl_proj_ne s t l h h' hst := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, P.incl_proj_ne s t l h h' hst, smul_zero,
      smul_zero]
  total l := by
    refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) (P.total l)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Int.units_coe_mul_self,
      one_smul]

/-- A sign at each state multiplies an entry by the signs at its two ends. -/
theorem twist_entry (ε : S → ℤˣ) (s t : S) (l : ℤ) (h : height s = l) (h' : height t = l + 1) :
    (P.twist ε).entry s t l h h' = ((ε s * ε t : ℤˣ) : ℤ) • P.entry s t l h h' := by
  simp only [entry, twist, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    Units.val_mul]
  rw [mul_comm]

/-- A decomposition with its heights written differently. -/
def congrHeight {height' : S → ℤ} (e : height = height') :
    StateDecomposition X height' obj where
  incl s l h := P.incl s l ((congrFun e s).trans h)
  proj s l h := P.proj s l ((congrFun e s).trans h)
  incl_proj_self s l _ := P.incl_proj_self s l _
  incl_proj_ne s t l _ _ hst := P.incl_proj_ne s t l _ _ hst
  total l := by
    subst e
    exact P.total l

/-- The decomposition of a shifted complex. -/
def shiftDegree (a : ℤ) :
    StateDecomposition ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) a).obj X)
      (fun s ↦ height s - a) obj where
  incl s l h := P.incl s (l + a) (sub_eq_iff_eq_add.1 h)
  proj s l h := P.proj s (l + a) (sub_eq_iff_eq_add.1 h)
  incl_proj_self s l _ := P.incl_proj_self s (l + a) _
  incl_proj_ne s t l _ _ hst := P.incl_proj_ne s t (l + a) _ _ hst
  total l := (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ sub_eq_iff_eq_add) _
    (fun s : {s : S // height s = l + a} ↦ P.proj s.1 (l + a) s.2 ≫ P.incl s.1 (l + a) s.2)
      fun _ ↦ rfl).trans (P.total (l + a))

/-- A shift by `a` multiplies the entries by `(-1)^a`. -/
theorem shiftDegree_entry (a : ℤ) (s t : S) (l : ℤ) (h : height s - a = l)
    (h' : height t - a = l + 1) :
    (P.shiftDegree a).entry s t l h h' =
      a.negOnePow • P.entry s t (l + a) (by omega) (by omega) := by
  have key : ∀ (m : ℤ) (hm : m = l + a + 1) (hs : height s = l + a) (ht : height t = m),
      P.incl s (l + a) hs ≫ (a.negOnePow • X.d (l + a) m) ≫ P.proj t m ht =
        a.negOnePow • P.entry s t (l + a) hs (ht.trans hm) := by
    rintro m rfl hs ht
    simp only [entry, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact key (l + 1 + a) (by omega) _ _

end StateDecomposition

end Canon.Lemmas.LinkHomology
