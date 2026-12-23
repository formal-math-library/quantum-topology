import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Homotopy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products with a unit see homotopy classes

Fix chain maps in all variables but the first and a cocycle of degree zero in the tensor product
of the sources, with one component for each summand of the first complex. Bending an entry in the
first variable along the cocycle gives an entry out of the unit. If bending is injective on
entries of degree zero and surjective on those of degree minus one, a chain map in the first
variable whose tensor product with the others is null-homotopic is null-homotopic.

## Main definitions

* `CategoryTheory.Functor.TensorUnit`: the cocycle, with the summands that it meets;
* `CategoryTheory.Functor.TensorUnit.bend`: an entry bent along it.

## Main results

* `CategoryTheory.Functor.TensorUnit.nonempty_homotopy_zero`.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace HomologicalComplex

theorem homEntry_zero {C₀ : Type*} [Category C₀] [Preadditive C₀]
    {K L : CochainComplex (Mat_ C₀) ℤ} (a : Σ r, (K.X r).ι) (b : Σ r, (L.X r).ι) :
    homEntry (0 : K ⟶ L) a b = 0 := by
  by_cases h : a.1 = b.1
  · obtain ⟨r, i⟩ := a
    obtain ⟨t, j⟩ := b
    obtain rfl : r = t := h
    rw [homEntry, degreeMatrix_self]
    rfl
  · exact homEntry_of_ne _ h

end HomologicalComplex

namespace CategoryTheory.Functor

universe v v' u u'

variable {n : ℕ} {C : Fin (n + 1) → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
  {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ}

/-- A cocycle of degree zero in a tensor product out of an object `O`, supported on one family of
summands for each summand of the first complex. The fixed maps in the other variables tell these
families apart, and every family of summands of the other targets belongs to one of them. -/
structure TensorUnit [Fintype (Σ r, ((K 0).X r).ι)] (s : ∀ j : Fin n, K j.succ ⟶ L j.succ)
    (O : E) where
  /-- The summands of the other sources. -/
  source : (Σ r, ((K 0).X r).ι) → ∀ j : Fin n, Σ r, ((K j.succ).X r).ι
  /-- The summands of the other targets. -/
  target : (Σ r, ((K 0).X r).ι) → ∀ j : Fin n, Σ r, ((L j.succ).X r).ι
  degree_source : ∀ a, a.1 + ∑ j, (source a j).1 = 0
  degree_target : ∀ a j, (target a j).1 = (source a j).1
  eq_zero_of_ne : ∀ a a', a' ≠ a → ∃ j, homEntry (s j) (source a' j) (target a j) = 0
  exists_target : ∀ o, ∃ a, target a = o
  /-- The components. -/
  unit : ∀ a, O ⟶ F.obj (tensorSummand K (Fin.cases a (source a)))
  cocycle : ∀ z, ∑ a, unit a ≫ F.tensorEntry K (Fin.cases a (source a)) z = 0

namespace TensorUnit

variable {F} [Fintype (Σ r, ((K 0).X r).ι)] {s : ∀ j : Fin n, K j.succ ⟶ L j.succ} {O : E}
  (U : F.TensorUnit s O)

/-- The summands with given first source. -/
abbrev sources (a : Σ r, ((K 0).X r).ι) : ∀ i, Σ r, ((K i).X r).ι :=
  Fin.cases a (U.source a)

/-- The summands with given first source and target. -/
abbrev targets (a : Σ r, ((K 0).X r).ι) (b : Σ r, ((L 0).X r).ι) : ∀ i, Σ r, ((L i).X r).ι :=
  Fin.cases b (U.target a)

/-- An entry in the first variable, bent along the cocycle. -/
def bend (a : Σ r, ((K 0).X r).ι) (b : Σ r, ((L 0).X r).ι)
    (u : ((K 0).X a.1).X a.2 ⟶ ((L 0).X b.1).X b.2) :
    O ⟶ F.obj (tensorSummand L (U.targets a b)) :=
  U.unit a ≫ F.map ((Fin.cases (motive := fun i =>
      tensorSummand K (U.sources a) i ⟶ tensorSummand L (U.targets a b) i)
    u fun j => homEntry (s j) (U.source a j) (U.target a j)) :
      tensorSummand K (U.sources a) ⟶ tensorSummand L (U.targets a b))

/-- Against a matrix that is the fixed one in the other variables only one component counts. -/
theorem sum_unit_comp_map
    (M : ∀ i (x : Σ r, ((K i).X r).ι) (y : Σ r, ((L i).X r).ι),
      ((K i).X x.1).X x.2 ⟶ ((L i).X y.1).X y.2)
    (hM : ∀ j, M j.succ = homEntry (s j)) (a : Σ r, ((K 0).X r).ι) (b : Σ r, ((L 0).X r).ι) :
    ∑ a', U.unit a' ≫ F.map ((fun i => M i (U.sources a' i) (U.targets a b i)) :
      tensorSummand K (U.sources a') ⟶ tensorSummand L (U.targets a b)) =
      U.bend a b (M 0 a b) := by
  rw [Fintype.sum_eq_single a fun a' ha => ?_]
  · refine congrArg (fun t => U.unit a ≫ F.map t) (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (congrFun (hM j) _) _
  · obtain ⟨j, hj⟩ := U.eq_zero_of_ne a a' ha
    exact (congrArg (U.unit a' ≫ ·) (F.map_eq_zero_of_coord j.succ
      ((congrFun (congrFun (hM j) _) _).trans hj))).trans comp_zero

omit [F.IsMultiadditive] in
/-- The degree of a family of targets. -/
theorem degree_targets (a : Σ r, ((K 0).X r).ι) (b : Σ r, ((L 0).X r).ι) :
    ∑ i, (U.targets a b i).1 = b.1 - a.1 := by
  have h := U.degree_source a
  rw [Fin.sum_univ_succ]
  show b.1 + ∑ j, (U.target a j).1 = _
  rw [Finset.sum_congr rfl fun j _ => U.degree_target a j]
  omega

/-- The first variable with the fixed maps in the others. -/
abbrev family (s : ∀ j : Fin n, K j.succ ⟶ L j.succ) (φ : K 0 ⟶ L 0) : ∀ i, K i ⟶ L i :=
  Fin.cases φ s

variable [∀ i, Finite (Σ r, ((K i).X r).ι)] [∀ i, Finite (Σ r, ((L i).X r).ι)]

omit [Fintype (Σ r, ((K 0).X r).ι)] in
/-- A tensor product of chain maps is zero if one of them is. -/
theorem tensorMap_eq_zero_of_coord {f : ∀ i, K i ⟶ L i} {i : Fin (n + 1)} (h : f i = 0) :
    F.tensorMap f = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => Mat_.hom_ext _ _ fun x y =>
    F.map_eq_zero_of_coord i ((congrArg (fun g => homEntry g (x.1 i) (y.1 i)) h).trans
      (homEntry_zero _ _))

/-- A null-homotopy of the tensor product of the map in degree zero, seen from the cocycle. -/
theorem bend_eq_sum {φ : K 0 ⟶ L 0}
    (H : Homotopy (F.tensorMap (family s φ)) 0) (a : Σ r, ((K 0).X r).ι)
    (b : Σ r, ((L 0).X r).ι) (hab : a.1 = b.1) :
    U.bend a b (homEntry φ a b) = ∑ y : ((F.tensorComplex L).X (-1)).ι,
      (∑ a', U.unit a' ≫ H.hom 0 (-1)
          ⟨U.sources a', by rw [Fin.sum_univ_succ]; exact U.degree_source a'⟩ y) ≫
        F.tensorEntry L y.1 (U.targets a b) := by
  let z : ((F.tensorComplex L).X 0).ι :=
    ⟨U.targets a b, by rw [U.degree_targets, hab, sub_self]⟩
  let x : ∀ _ : Σ r, ((K 0).X r).ι, ((F.tensorComplex K).X 0).ι := fun a' =>
    ⟨U.sources a', by rw [Fin.sum_univ_succ]; exact U.degree_source a'⟩
  refine (U.sum_unit_comp_map (fun i => homEntry (family s φ i)) (fun j => rfl) a b).symm.trans ?_
  have hentry : ∀ a', F.mapEntry K L (family s φ) (U.sources a') (U.targets a b) =
      (∑ y : ((F.tensorComplex K).X 1).ι, F.tensorEntry K (x a').1 y.1 ≫ H.hom 1 0 y z :
        F.obj (tensorSummand K (x a').1) ⟶ F.obj (tensorSummand L z.1)) +
      (∑ y : ((F.tensorComplex L).X (-1)).ι, H.hom 0 (-1) (x a') y ≫ F.tensorEntry L y.1 z.1 :
        F.obj (tensorSummand K (x a').1) ⟶ F.obj (tensorSummand L z.1)) := by
    intro a'
    have h := congrFun (congrFun (H.comm 0) (x a')) z
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 from rfl), zero_f, add_zero] at h
    refine h.trans ((Mat_.add_apply _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
      exact congrArg (· ≫ _) (F.tensorComplex_d_apply K 0 (x a') y)
    · refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
      exact congrArg (_ ≫ ·) (F.tensorComplex_d_apply L (-1) y z)
  refine (Finset.sum_congr rfl fun a' _ => congrArg (U.unit a' ≫ ·) (hentry a')).trans ?_
  simp only [Preadditive.comp_add, Preadditive.comp_sum, Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm).trans ?_
  refine Eq.trans (congrArg (· + _) (Finset.sum_eq_zero fun y _ => ?_)) ((zero_add _).trans
    (Finset.sum_congr rfl fun y _ => ?_))
  · refine (Finset.sum_congr rfl fun a' _ => (Category.assoc _ _ _).symm).trans ?_
    exact (Preadditive.sum_comp _ _ _).symm.trans
      ((congrArg (· ≫ _) (U.cocycle y.1)).trans zero_comp)
  · exact (Finset.sum_congr rfl fun a' _ => (Category.assoc _ _ _).symm).trans
      (Preadditive.sum_comp _ _ _).symm

/-- If bending is injective on entries of degree zero and surjective on those of degree minus one,
a chain map whose tensor product with the fixed ones is null-homotopic is null-homotopic. -/
theorem nonempty_homotopy_zero
    (hinj : ∀ a b, a.1 = b.1 → Function.Injective (U.bend a b))
    (hsurj : ∀ a b, b.1 + 1 = a.1 → Function.Surjective (U.bend a b))
    {φ : K 0 ⟶ L 0} (H : Homotopy (F.tensorMap (family s φ)) 0) :
    Nonempty (Homotopy φ 0) := by
  let w : ∀ y : ((F.tensorComplex L).X (-1)).ι, O ⟶ F.obj (tensorSummand L y.1) := fun y =>
    ∑ a', U.unit a' ≫ H.hom 0 (-1)
      ⟨U.sources a', by rw [Fin.sum_univ_succ]; exact U.degree_source a'⟩ y
  choose η hη using fun (r r' : ℤ) (hrel : (ComplexShape.up ℤ).Rel r' r) (i : ((K 0).X r).ι)
      (j : ((L 0).X r').ι) =>
    hsurj ⟨r, i⟩ ⟨r', j⟩ hrel (w ⟨U.targets ⟨r, i⟩ ⟨r', j⟩, by
      rw [U.degree_targets]
      show r' - r = -1
      have : r' + 1 = r := hrel
      omega⟩)
  let η' : ∀ r r', (ComplexShape.up ℤ).Rel r' r → ((K 0).X r ⟶ (L 0).X r') := η
  let ψ := Homotopy.nullHomotopicMap' η'
  let h := Homotopy.nullHomotopy' η'
  let H' : Homotopy (F.tensorMap (family s ψ)) 0 :=
    (F.tensorHomotopy (family s ψ) 0 h).trans
      (Homotopy.ofEq (tensorMap_eq_zero_of_coord (Function.update_self ..)))
  suffices φ = ψ from ⟨(Homotopy.ofEq this).trans h⟩
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun i j => ?_
  suffices homEntry φ ⟨r, i⟩ ⟨r, j⟩ = homEntry ψ ⟨r, i⟩ ⟨r, j⟩ by
    simpa [homEntry, degreeMatrix_self] using this
  refine hinj ⟨r, i⟩ ⟨r, j⟩ rfl ?_
  rw [U.bend_eq_sum H _ _ rfl, U.bend_eq_sum H' _ _ rfl]
  refine Finset.sum_congr rfl fun y _ => congrArg (· ≫ _) ?_
  obtain ⟨a, ha⟩ := U.exists_target fun j => y.1 j.succ
  have hy : y.1 = U.targets a (y.1 0) := funext fun i => by
    refine Fin.cases rfl (fun j => ?_) i
    exact (congrFun ha j).symm
  obtain ⟨yv, hyv⟩ := y
  dsimp only at hy
  generalize yv 0 = b at hy
  subst hy
  have hab : b.1 + 1 = a.1 := by
    have := U.degree_targets a b
    omega
  refine (hη a.1 b.1 hab a.2 b.2).symm.trans ?_
  refine Eq.trans (congrArg (U.bend a b) ?_)
    ((U.sum_unit_comp_map (homotopyMatrix (family s ψ) 0 h)
      (fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _) a b).symm.trans ?_)
  · simp [h, homotopyMatrix, Homotopy.nullHomotopy', hab]
    rfl
  · refine Finset.sum_congr rfl fun a' _ => congrArg (U.unit a' ≫ ·) ?_
    refine Eq.trans ?_ (add_zero _).symm
    show _ = F.homotopyEntry (family s ψ) 0 h (U.sources a') (U.targets a b)
    refine ((congrArg (fun t : Finset (Fin (n + 1)) =>
      (∑ j ∈ t, (U.sources a' j).1).negOnePow • F.map _) ((by ext; simp :
        Finset.Iio (0 : Fin (n + 1)) = ∅))).trans ?_).symm
    rw [Finset.sum_empty, Int.negOnePow_zero, one_smul]
    rfl

end TensorUnit

end CategoryTheory.Functor

end
