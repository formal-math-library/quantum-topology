import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Koszul resolutions in a triangulated category

Let `E` be an object of a triangulated category and `z i : E ⟶ E⟦2⟧` a family of endomorphisms of
degree two whose Koszul complex on the endomorphisms of `E` of all degrees resolves the morphisms
of all degrees from `E` to an object `U`. Then the Koszul complex of `E` comes from a tower of
distinguished triangles that begins with `U`.
-/

open CategoryTheory Limits Pretriangulated Opposite

namespace StatementNotions.WebsterWilliamson

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- The endomorphisms of `T` that are sums of morphisms through shifts of `E`. -/
def throughShifts (E T : C) : AddSubgroup (T ⟶ T) :=
  AddSubgroup.closure {f | ∃ (m : ℤ) (a : T ⟶ E⟦m⟧) (b : E⟦m⟧ ⟶ T), a ≫ b = f}

/-- The direct summands of finite sums of shifts of `E`. -/
def summands (E : C) : ObjectProperty C := fun T => 𝟙 T ∈ throughShifts E T

variable {E : C}

theorem summands_self : summands E E :=
  AddSubgroup.subset_closure ⟨0, (shiftFunctorZero C ℤ).inv.app E, (shiftFunctorZero C ℤ).hom.app E,
    by simp⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

instance : (summands E).IsStableUnderShift ℤ where
  isStableUnderShiftBy r :=
    { le_shift := fun T hT => by
        have h : throughShifts E T ≤
            (throughShifts E (T⟦r⟧)).comap (shiftFunctor C r).mapAddHom := by
          rw [throughShifts, AddSubgroup.closure_le]
          rintro _ ⟨m, a, b, rfl⟩
          refine AddSubgroup.subset_closure ⟨m + r, a⟦r⟧' ≫ (shiftFunctorAdd C m r).inv.app E,
            (shiftFunctorAdd C m r).hom.app E ≫ (shiftFunctor C r).map b, ?_⟩
          simp
        have h1 := h hT
        rw [AddSubgroup.mem_comap] at h1
        exact (congrArg (· ∈ throughShifts E (T⟦r⟧)) (CategoryTheory.Functor.map_id _ T)).mp h1 }

/-- A sequence that is exact for the morphisms from `E` of all degrees is exact for the morphisms
from the summands of sums of shifts of `E`. -/
theorem exists_comp_eq_of_summands {T X Y Z : C} (hT : summands E T) (p : X ⟶ Y) (q : Y ⟶ Z)
    (h : ∀ (s : ℤ) (y : E ⟶ Y⟦s⟧), y ≫ q⟦s⟧' = 0 → ∃ x, x ≫ p⟦s⟧' = y) (y : T ⟶ Y)
    (hy : y ≫ q = 0) : ∃ x, x ≫ p = y := by
  have h1 : throughShifts E T ≤
      (Preadditive.rightComp T p).range.comap (Preadditive.rightComp T y) := by
    rw [throughShifts, AddSubgroup.closure_le]
    rintro _ ⟨m, a, b, rfl⟩
    let e := (shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).app E
    obtain ⟨x, hx⟩ := h (-m) (e.inv ≫ (shiftFunctor C (-m)).map (b ≫ y)) (by
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, hy, comp_zero, Functor.map_zero,
        comp_zero])
    obtain ⟨x, rfl⟩ : ∃ x', e.inv ≫ x'⟦-m⟧' = x :=
      ⟨(shiftFunctor C (-m)).preimage (e.hom ≫ x), by simp⟩
    refine ⟨a ≫ x, ?_⟩
    have h2 : x ≫ p = b ≫ y := (shiftFunctor C (-m)).map_injective (by
      rw [← cancel_epi e.inv, ← hx, Functor.map_comp, Category.assoc])
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h2).trans (Category.assoc _ _ _).symm)
  obtain ⟨x, hx⟩ := h1 hT
  exact ⟨x, hx.trans (Category.id_comp y)⟩

/-- A morphism from a summand of a sum of shifts of `E` is zero if it is zero on the morphisms from
`E` of all degrees. -/
theorem eq_zero_of_summands {T Y : C} (hT : summands E T) (y : T ⟶ Y)
    (h : ∀ (s : ℤ) (x : E ⟶ T⟦s⟧), x ≫ y⟦s⟧' = 0) : y = 0 := by
  have h1 : throughShifts E T ≤ (Preadditive.rightComp T y).ker := by
    rw [throughShifts, AddSubgroup.closure_le]
    rintro _ ⟨m, a, b, rfl⟩
    let e := (shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).app E
    have h2 : b ≫ y = 0 := (shiftFunctor C (-m)).map_injective (by
      rw [← cancel_epi e.inv, Functor.map_comp, ← Category.assoc, h, Functor.map_zero, comp_zero])
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h2).trans comp_zero)
  exact (Category.id_comp y).symm.trans (h1 hT)

variable [HasZeroObject C] [Pretriangulated C]

theorem summands_koszulObj (n j : ℕ) : summands E (koszulObj E n j) := by
  rw [summands, ← sum_koszulπ_koszulι]
  exact AddSubgroup.sum_mem _ fun J _ => AddSubgroup.subset_closure ⟨_, _, _, rfl⟩

instance (k : Type*) [Ring k] [Linear k C] (A : Cᵒᵖ) :
    ((linearCoyoneda k C).obj A).IsHomological where
  exact T hT := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => by
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ T hT x hx
    exact ⟨y, hy.symm⟩

noncomputable local instance (k : Type*) [Ring k] [Linear k C] (A : Cᵒᵖ) :
    ((linearCoyoneda k C).obj A).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

variable {n : ℕ} (z : Fin n → ShiftedHom E E (2 : ℤ))

/-- The Koszul differential on the endomorphisms of all degrees. -/
noncomputable def classD {j : ℕ} {s s' : ℤ} (h : 2 + s = s') (f : Sets n (j + 1) → ShiftedHom E E s)
    (J : Sets n j) : ShiftedHom E E s' :=
  ∑ b, J.sign b • (f (J.insert b)).comp (z b.1) h

/-- The families of endomorphisms that describe a morphism to an object of the Koszul complex. -/
noncomputable def classes (j : ℕ) {a s : ℤ} (h : (-2 : ℤ) * j + a = s) :
    (E ⟶ (koszulObj E n j)⟦a⟧) ≃ (Sets n j → ShiftedHom E E s) :=
  (koszulGroupEquiv ((linearCoyoneda ℤ C).obj (op E)) j h).toEquiv

theorem classes_zero (j : ℕ) {a s : ℤ} (h : (-2 : ℤ) * j + a = s) :
    classes j h (0 : E ⟶ (koszulObj E n j)⟦a⟧) = 0 :=
  map_zero (koszulGroupEquiv ((linearCoyoneda ℤ C).obj (op E)) j h)

theorem classes_koszulD (j : ℕ) {a s s' : ℤ} (h : (-2 : ℤ) * (j + 1 : ℕ) + a = s)
    (h' : (-2 : ℤ) * j + a = s') (hs : 2 + s = s') (x : E ⟶ (koszulObj E n (j + 1))⟦a⟧) :
    classes j h' (x ≫ (shiftFunctor C a).map (koszulD z j)) =
      classD z hs (classes (j + 1) h x) := by
  funext J
  refine (koszulGroupEquiv_koszulD ((linearCoyoneda ℤ C).obj (op E)) z j h h' hs x J).trans ?_
  refine Finset.sum_congr rfl fun b _ => congrArg (J.sign b • ·) ?_
  exact Category.assoc _ _ _

variable (E n) in
/-- The projection from the beginning of the Koszul complex to `E`. -/
noncomputable def koszulZero : koszulObj E n 0 ⟶ E :=
  koszulπ ⟨∅, rfl⟩ ≫ (shiftFunctorZero' C _ (mul_zero _)).hom.app E

theorem comp_koszulZero {a : ℤ} (h : (-2 : ℤ) * (0 : ℕ) + a = a) (x : E ⟶ (koszulObj E n 0)⟦a⟧) :
    x ≫ (koszulZero E n)⟦a⟧' = classes 0 h x ⟨∅, rfl⟩ := by
  have h1 : ∀ (m : ℤ) (hm : m = 0) (h : m + a = a),
      ((shiftFunctorZero' C m hm).hom.app E)⟦a⟧' = (shiftFunctorAdd' C m a a h).inv.app E := by
    rintro _ rfl h
    simp [shiftFunctorZero', shiftFunctorAdd'_zero_add_inv_app]
  rw [koszulZero, Functor.map_comp, h1 _ _ h]
  exact (Category.assoc _ _ _).symm

variable {z}

/-- If the Koszul complex of endomorphisms of all degrees resolves the morphisms of all degrees to
an object, then it comes from a tower of triangles. -/
theorem exists_koszulTower {U : C} (u : E ⟶ U)
    (hdd : ∀ (j : ℕ) {s s' s'' : ℤ} (h : 2 + s = s') (h' : 2 + s' = s'')
      (f : Sets n (j + 1 + 1) → ShiftedHom E E s), classD z h' (classD z h f) = 0)
    (hex : ∀ (j : ℕ) {s s' s'' : ℤ} (h : 2 + s = s') (h' : 2 + s' = s'')
      (f : Sets n (j + 1) → ShiftedHom E E s'), classD z h' f = 0 → ∃ g, classD z h g = f)
    (hu : ∀ (s : ℤ) (y : E ⟶ U⟦s⟧), ∃ x, x ≫ u⟦s⟧' = y)
    (hzu : ∀ i, z i ≫ u⟦(2 : ℤ)⟧' = 0)
    (hex₀ : ∀ {s s' : ℤ} (h : 2 + s = s') (x : E ⟶ E⟦s'⟧), x ≫ u⟦s'⟧' = 0 →
      ∃ g : Sets n 1 → ShiftedHom E E s, classD z h g ⟨∅, rfl⟩ = x)
    (hU : (summands E).rightOrthogonal.leftOrthogonal U) :
    ∃ (T : TriangleTower (koszulD z)) (e : T.N 0 ≅ U), T.proj 0 ≫ e.hom = koszulZero E n ≫ u ∧
      ∀ j, n < j → IsZero (T.N j) := by
  have hd (j : ℕ) : koszulD z (j + 1) ≫ koszulD z j = 0 :=
    eq_zero_of_summands (summands_koszulObj n (j + 2)) _ fun s x => by
      apply (classes j (a := s) rfl).injective
      rw [Functor.map_comp, ← Category.assoc,
        classes_koszulD z j (s := -2 * (j + 1 : ℕ) + s) rfl rfl (by push_cast; ring),
        classes_koszulD z (j + 1) (s := -2 * (j + 2 : ℕ) + s) rfl rfl (by push_cast; ring), hdd,
        classes_zero]
  have hx (j : ℕ) {s : ℤ} (y : E ⟶ (koszulObj E n (j + 1))⟦s⟧) (hy : y ≫ (koszulD z j)⟦s⟧' = 0) :
      ∃ x, x ≫ (koszulD z (j + 1))⟦s⟧' = y := by
    have hs : 2 + (-2 * (j + 2 : ℕ) + s) = -2 * (j + 1 : ℕ) + s := by push_cast; ring
    obtain ⟨g, hg⟩ := hex j hs (by push_cast; ring) (classes (j + 1) rfl y)
      ((classes_koszulD z j rfl rfl _ y).symm.trans (by rw [hy, classes_zero]))
    refine ⟨(classes (j + 2) rfl).symm g, (classes (j + 1) rfl).injective ?_⟩
    rw [classes_koszulD z (j + 1) rfl rfl hs, Equiv.apply_symm_apply, hg]
  have h0 (s : ℤ) : (-2 : ℤ) * (0 : ℕ) + s = s := by simp
  have hu₀ (s : ℤ) (y : E ⟶ U⟦s⟧) : ∃ x, x ≫ (koszulZero E n ≫ u)⟦s⟧' = y := by
    obtain ⟨x, rfl⟩ := hu s y
    refine ⟨(classes 0 (h0 s)).symm fun _ => x, ?_⟩
    rw [Functor.map_comp, ← Category.assoc, comp_koszulZero (h0 s), Equiv.apply_symm_apply]
  have hdu : koszulD z 0 ≫ koszulZero E n ≫ u = 0 :=
    eq_zero_of_summands (summands_koszulObj n 1) _ fun s x => by
      have hs : 2 + (-2 * (1 : ℕ) + s) = s := by push_cast; ring
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
        comp_koszulZero (h0 s), classes_koszulD z 0 rfl (h0 s) hs, classD, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Preadditive.zsmul_comp, ← ShiftedHom.comp_mk₀ _ 0 rfl u,
        ShiftedHom.comp_assoc _ _ _ hs (zero_add 2) (by simp), ShiftedHom.comp_mk₀, hzu,
        ShiftedHom.comp_zero, smul_zero]
  have hx₀ {s : ℤ} (y : E ⟶ (koszulObj E n 0)⟦s⟧) (hy : y ≫ (koszulZero E n ≫ u)⟦s⟧' = 0) :
      ∃ x, x ≫ (koszulD z 0)⟦s⟧' = y := by
    have hs : 2 + (-2 * (1 : ℕ) + s) = s := by push_cast; ring
    rw [Functor.map_comp, ← Category.assoc, comp_koszulZero (h0 s)] at hy
    obtain ⟨g, hg⟩ := hex₀ hs _ hy
    refine ⟨(classes 1 rfl).symm g, (classes 0 (h0 s)).injective (funext fun J => ?_)⟩
    obtain rfl : J = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.1 J.2)
    rw [classes_koszulD z 0 rfl (h0 s) hs, Equiv.apply_symm_apply, hg]
  obtain ⟨T, e, he, hT⟩ := TriangleTower.exists_of_resolution (d := koszulD z) (Q := summands E)
    (summands_koszulObj n) hd
    (fun j T hT => exists_comp_eq_of_summands hT _ _ fun s y hy => hx j y hy) (koszulZero E n ≫ u)
    (fun T hT y => exists_comp_eq_of_summands hT _ (0 : U ⟶ U) (fun s y _ => hu₀ s y) y comp_zero)
    hdu (fun T hT => exists_comp_eq_of_summands hT _ _ fun s y hy => hx₀ y hy) hU
  refine ⟨T, e, he, fun j hj => hT j ((IsZero.iff_id_eq_zero _).2 (koszul_hom_ext fun J => ?_))⟩
  exact absurd (J.2 ▸ Finset.card_le_univ J.1) (by simpa using hj)

end StatementNotions.WebsterWilliamson
