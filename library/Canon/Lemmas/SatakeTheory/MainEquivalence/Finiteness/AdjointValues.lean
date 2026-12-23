import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.KilledMaps

/-!
# Objects built from the values of adjoint functors

Let a class of objects of a triangulated category be closed under extensions and suspensions, and
let the composites of sufficiently many maps that a finite family of functors kills be zero.  Then a
suspension of each object of the class is built from the values of the functors followed by their
right adjoints, and the number of suspensions does not depend on the object.

## Main definitions and results

* `SatakeTheory.CoversClass`: maps to the suspensions of the objects of a class.
* `SatakeTheory.exists_forall_prop_shift`: the objects are built from the values.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory

/-- A functor that kills a map kills its shifts. -/
theorem map_shift_eq_zero {T C : Type*} [Category* T] [HasShift T ℤ] [Category* C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {I : T ⥤ C} [I.CommShift ℤ] {X Y : T}
    {f : X ⟶ Y} (hf : I.map f = 0) (n : ℤ) : I.map ((shiftFunctor T n).map f) = 0 := by
  have h : I.map ((shiftFunctor T n).map f) ≫ (I.commShiftIso n).hom.app Y =
      (I.commShiftIso n).hom.app X ≫ (I.map f)⟦n⟧' := (I.commShiftIso n).hom.naturality f
  rw [← cancel_mono ((I.commShiftIso n).hom.app Y), h, hf, Functor.map_zero, comp_zero, zero_comp]

variable {T : Type*} [Category* T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- Every object of the class `P` receives a map of degree `m` and of a given kind from an object of
the class, with a cone in the class `Φ`. -/
def CoversClass (P Φ : ObjectProperty T) (m : ℕ) (W : MorphismProperty T) : Prop :=
  ∀ X, P X → ∃ (Y : T) (f : Y ⟶ X⟦(m : ℤ)⟧), P Y ∧ W f ∧ Φ.trW f

variable {P Φ : ObjectProperty T}

/-- The objects are covered by themselves. -/
theorem coversClass_zero [Φ.ContainsZero] {W : MorphismProperty T}
    (hW : ∀ X, W ((shiftFunctorZero T ℤ).inv.app X)) : CoversClass P Φ 0 W := fun X hX =>
  ⟨X, (shiftFunctorZero T ℤ).inv.app X, hX, hW X, Φ.trW_of_isIso _⟩

/-- Composites cover the class. -/
theorem CoversClass.comp [IsTriangulated T] [Φ.IsTriangulatedClosed₂] [Φ.IsClosedUnderIsomorphisms]
    (hΦ : ∀ X, Φ X → Φ (X⟦(1 : ℤ)⟧)) {m n : ℕ} {V W W' : MorphismProperty T}
    (h : CoversClass P Φ m V) (h' : CoversClass P Φ n W)
    (hW : ∀ {X Y Z : T} {f : Y ⟶ X⟦(m : ℤ)⟧} {g : Z ⟶ Y⟦(n : ℤ)⟧}, V f → W g →
      W' (g ≫ f⟦(n : ℤ)⟧' ≫ (shiftFunctorAdd' T (m : ℤ) n (m + n : ℕ) (by simp)).inv.app X)) :
    CoversClass P Φ (m + n) W' := fun X hX => by
  obtain ⟨Y, f, hY, hf, A, a, a', hA, hA'⟩ := h X hX
  obtain ⟨Z, g, hZ, hg, B, b, b', hB, hB'⟩ := h' Y hY
  refine ⟨Z, _, hZ, hW hf hg, ?_⟩
  have h₁ (n : ℕ) : Φ (A⟦(n : ℤ)⟧) := by
    induction n with
    | zero => exact Φ.prop_of_iso ((shiftFunctorZero T ℤ).symm.app A) hA'
    | succ n ih => exact Φ.prop_of_iso ((shiftFunctorAdd' T (n : ℤ) 1 _ rfl).symm.app A) (hΦ _ ih)
  have h₂ : Φ.trW (f⟦(n : ℤ)⟧' ) := (Φ.smul_mem_trW_iff _ (n : ℤ).negOnePow).1
    ⟨_, _, _, Triangle.shift_distinguished _ hA n, h₁ n⟩
  have h₃ : Φ.trW (g ≫ f⟦(n : ℤ)⟧' ) := by
    obtain ⟨D, d, d', hD, hD'⟩ := h₂
    obtain ⟨E, e, e', hE⟩ := distinguished_cocone_triangle (g ≫ f⟦(n : ℤ)⟧' )
    exact ⟨E, e, e', hE, Φ.ext_of_isTriangulatedClosed₂ _ (someOctahedron rfl hB hD hE).mem hB' hD'⟩
  rw [← Category.assoc]
  exact MorphismProperty.RespectsIso.postcomp Φ.trW _ _ h₃

variable {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] [∀ i, Preadditive (C i)]
  [∀ i, HasShift (C i) ℤ] {I : ∀ i, T ⥤ C i} [∀ i, (I i).CommShift ℤ] [∀ i, (I i).Additive]
  {S : ∀ i, C i ⥤ T} (adj : ∀ i, I i ⊣ S i) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
  (hP : ∀ X, P X → P (X⟦(1 : ℤ)⟧)) (hS : ∀ i X, P X → P ((S i).obj ((I i).obj X)))
  (hΦ : ∀ X, Φ X → Φ (X⟦(1 : ℤ)⟧)) (hΦS : ∀ i X, P X → Φ ((S i).obj ((I i).obj X)))

include adj hP hS hΦ hΦS in
/-- The class is covered by maps that one functor kills. -/
theorem coversClass_killed (i : ι) : CoversClass P Φ 1 fun _ _ f => (I i).map f = 0 := by
  intro X hX
  obtain ⟨Y, g, f, hT⟩ := distinguished_cocone_triangle ((adj i).unit.app X)
  refine ⟨Y, f, P.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ hT) (hS i X hX) (hP X hX), ?_,
    .mk Φ (rot_of_distTriang _ (rot_of_distTriang _ hT)) (hΦ _ (hΦS i X hX))⟩
  let a := (I i).map ((adj i).unit.app X)
  have h : (I i).map f ≫ ((I i).commShiftIso (1 : ℤ)).hom.app X ≫ a⟦(1 : ℤ)⟧' = 0 := by
    have h₁ := congrArg (I i).map (comp_distTriang_mor_zero₃₁ _ hT)
    have h₂ : (I i).map ((shiftFunctor T (1 : ℤ)).map ((adj i).unit.app X)) ≫
        ((I i).commShiftIso 1).hom.app _ = ((I i).commShiftIso 1).hom.app X ≫ a⟦(1 : ℤ)⟧' :=
      ((I i).commShiftIso 1).hom.naturality _
    rw [← h₂, ← Category.assoc, ← (I i).map_comp]
    exact (congrArg (· ≫ _) (h₁.trans ((I i).map_zero _ _))).trans zero_comp
  have ha : Mono ((shiftFunctor (C i) (1 : ℤ)).map a) :=
    have : IsSplitMono a := .mk' ⟨(adj i).counit.app _, (adj i).left_triangle_components X⟩
    inferInstance
  change (I i).map f = 0
  rw [← cancel_mono (((I i).commShiftIso (1 : ℤ)).hom.app X),
    ← cancel_mono ((shiftFunctor (C i) (1 : ℤ)).map a), Category.assoc, h, zero_comp, zero_comp]

variable [IsTriangulated T] [Φ.IsTriangulatedClosed₂] [Φ.IsClosedUnderIsomorphisms]
  [Φ.ContainsZero] [∀ i (n : ℤ), (shiftFunctor (C i) n).Additive]

include adj hP hS hΦ hΦS

/-- The class is covered by maps that all functors of a list kill. -/
theorem coversClass_list (l : List ι) :
    CoversClass P Φ l.length fun _ _ f => ∀ i ∈ l, (I i).map f = 0 := by
  induction l with
  | nil => exact coversClass_zero (by simp)
  | cons i l ih =>
    rw [List.length_cons, add_comm]
    refine (coversClass_killed adj hP hS hΦ hΦS i).comp hΦ ih fun {X Y Z f g} hf hg j hj => ?_
    rw [(I j).map_comp, (I j).map_comp]
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [map_shift_eq_zero hf, zero_comp, comp_zero]
    · rw [hg j hj, zero_comp]

/-- The class is covered by composites of maps that all functors kill. -/
theorem coversClass_killedComposites [Fintype ι] (n : ℕ) :
    CoversClass P Φ (Fintype.card ι * n) (killedComposites I n) := by
  induction n with
  | zero => exact coversClass_zero fun _ => trivial
  | succ n ih =>
    have h := coversClass_list adj hP hS hΦ hΦS Finset.univ.toList
    rw [Finset.length_toList, Finset.card_univ] at h
    rw [mul_add_one, add_comm]
    refine h.comp hΦ ih fun {X Y Z f g} hf hg => ⟨_, g, _, hg, fun i => ?_, rfl⟩
    rw [(I i).map_comp, map_shift_eq_zero (hf i (by simp)), zero_comp]

omit [Φ.IsTriangulatedClosed₂] [Φ.IsClosedUnderIsomorphisms] [Φ.ContainsZero] hΦ hΦS in
/-- **Objects are built from the values of adjoint functors** after finitely many suspensions. -/
theorem exists_forall_prop_shift [Finite ι] {n : ℕ}
    (hn : ∀ {X Y : T} (f : X ⟶ Y), killedComposites I n f → f = 0) :
    ∃ m : ℕ, ∀ (Φ : ObjectProperty T) [Φ.ContainsZero] [Φ.IsTriangulatedClosed₂]
      [Φ.IsStableUnderRetracts],
      (∀ X, Φ X → Φ (X⟦(1 : ℤ)⟧)) → (∀ i X, P X → Φ ((S i).obj ((I i).obj X))) →
        ∀ X, P X → Φ (X⟦(m : ℤ)⟧) := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι * n, fun Φ _ _ _ hΦ hΦS X hX => ?_⟩
  obtain ⟨Y, f, -, hf, Z, g, h, hT, hZ⟩ := coversClass_killedComposites adj hP hS hΦ hΦS n X hX
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 _) ((Category.comp_id f).trans (hn f hf))
  exact Φ.prop_of_retract ⟨g, r, hr.symm⟩ hZ

end SatakeTheory
