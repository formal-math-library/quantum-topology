import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushSteps

/-!
# Vectors in fibres and change of fibres

Objects for the bounds for the poles, and for the representations, have vectors in their values
under a monoidal functor.  This file applies further monoidal functors to the objects and to the
values.  It also finds the maps from the product of a bundle with the universal object of a point.

## Main definitions

* `SatakeTheory.CoarseFunctor.mapVector`, `SatakeTheory.CoarseFunctor.squareVector`: the vectors.
* `SatakeTheory.CoarseFunctor.PoleVectors.comp`, `SatakeTheory.CoarseFunctor.PoleVectors.square` and
  the same for `SatakeTheory.CoarseFunctor.RepresentationVectors`: change of fibres.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_mapVector_comp`: coordinates after change of fibres.
* `SatakeTheory.CoarseFunctor.bijective_vectorMul_comp`: maps from a bundle at a point.
-/

universe u

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [MonoidalCategory B]
  [MonoidalCategory C] [MonoidalCategory D] {G : B ⥤ C} [G.LaxMonoidal] (T : C ⥤ D) [T.LaxMonoidal]

/-- The value of a vector under a monoidal functor. -/
def mapVector {a : C} (x : 𝟙_ C ⟶ a) : 𝟙_ D ⟶ T.obj a :=
  ε T ≫ T.map x

theorem mapVector_comp {a b : C} (x : 𝟙_ C ⟶ a) (f : a ⟶ b) :
    mapVector T x ≫ T.map f = mapVector T (x ≫ f) := by
  simp [mapVector]

/-- The value of a product of vectors. -/
theorem vectorMul_mapVector {a b : B} (x : 𝟙_ C ⟶ G.obj a) (y : 𝟙_ C ⟶ G.obj b) :
    vectorMul (G ⋙ T) (mapVector T x) (mapVector T y) = mapVector T (vectorMul G x y) := by
  have h : (λ_ (𝟙_ D)).inv ≫ (ε T ⊗ₘ ε T) ≫ μ T _ _ = ε T ≫ T.map (λ_ (𝟙_ C)).inv := by
    rw [← left_unitality_inv, leftUnitor_inv_naturality_assoc, tensorHom_def'_assoc]
  simp only [vectorMul, mapVector, comp_μ, ← tensorHom_comp_tensorHom, Category.assoc,
    μ_natural_assoc, reassoc_of% h, Functor.map_comp]

section Poles

variable [Preadditive C] [Preadditive D] [T.Additive]

theorem mapVector_zero {a : C} : mapVector T (0 : 𝟙_ C ⟶ a) = 0 := by
  simp [mapVector]

theorem mapVector_sum {a : C} {ι : Type*} (s : Finset ι) (x : ι → (𝟙_ C ⟶ a)) :
    mapVector T (∑ i ∈ s, x i) = ∑ i ∈ s, mapVector T (x i) := by
  simp [mapVector, Functor.map_sum, Preadditive.comp_sum]

/-- **Change of fibres** for objects for the bounds for the poles. -/
def PoleVectors.comp (P : PoleVectors G) : PoleVectors (G ⋙ T) where
  obj := P.obj
  coef n i := mapVector T (P.coef n i)
  coef_eq_zero hi := by rw [P.coef_eq_zero hi, mapVector_zero]
  incl := P.incl
  incl_self := P.incl_self
  incl_comp := P.incl_comp
  coef_incl h i := (mapVector_comp T _ _).trans (congrArg _ (P.coef_incl h i))
  exists_mul h := (P.exists_mul h).imp fun _ hs l => (mapVector_comp T _ _).trans
    ((congrArg _ (hs l)).trans ((mapVector_sum T _ _).trans
      (Finset.sum_congr rfl fun _ _ => (vectorMul_mapVector T _ _).symm)))

theorem PoleVectors.HasSteps.comp [Limits.HasZeroObject B] [Preadditive B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {P : PoleVectors G} {s : B}
    {u : 𝟙_ C ⟶ G.obj s} (h : P.HasSteps u) : (P.comp T).HasSteps (mapVector T u) := fun h' => by
  obtain ⟨f, r, hf, hT⟩ := h h'
  exact ⟨f, r, (mapVector_comp T _ _).trans (congrArg _ hf), hT⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Linear k C] [Linear k D]
  [T.Linear k]

omit [T.Additive] in
theorem mapVector_smul {a : C} (t : k) (x : 𝟙_ C ⟶ a) :
    mapVector T (t • x) = t • mapVector T x := by
  simp [mapVector, Functor.map_smul]

theorem PoleVectors.HasOperator.comp {P : PoleVectors G} {m : ℤ → ℤ → k} {e : ℤ}
    (h : P.HasOperator m e) : (P.comp T).HasOperator m e := fun h' =>
  (h h').imp fun _ hs i => (mapVector_comp T _ _).trans ((congrArg _ (hs i)).trans
    ((mapVector_sum T _ _).trans (Finset.sum_congr rfl fun _ _ => mapVector_smul T _ _)))

/-- **Change of fibres** for objects for the representations. -/
def RepresentationVectors.comp (R : RepresentationVectors G k H) :
    RepresentationVectors (G ⋙ T) k H where
  obj := R.obj
  vector V := Linear.leftComp k _ (ε T) ∘ₗ Functor.mapLinearMap k T ∘ₗ R.vector V
  exists_map f := (R.exists_map f).imp fun _ hs η =>
    (mapVector_comp T _ _).trans (congrArg _ (hs η))
  exists_mul V W := (R.exists_mul V W).imp fun _ hs ξ η =>
    (mapVector_comp T _ _).trans ((congrArg _ (hs ξ η)).trans (vectorMul_mapVector T _ _).symm)

end Poles

section Square

variable {A : Type*} [Category* A] [MonoidalCategory A] {Q : B ⥤ A} {G' : A ⥤ D}
  (τ : G ⋙ T ⟶ Q ⋙ G')

/-- A vector in a fibre along a square of functors. -/
def squareVector {s : B} (u : 𝟙_ C ⟶ G.obj s) : 𝟙_ D ⟶ G'.obj (Q.obj s) :=
  mapVector T u ≫ τ.app s

variable [Q.Monoidal] [G'.LaxMonoidal] [NatTrans.IsMonoidal τ] [Preadditive C] [Preadditive D]
  [T.Additive]

/-- Objects for the bounds for the poles along a square of functors. -/
def PoleVectors.square (P : PoleVectors G) : PoleVectors G' :=
  { (P.comp T).map τ with coef n i := squareVector T τ (P.coef n i) }

theorem PoleVectors.HasSteps.square [Preadditive A] [Limits.HasZeroObject A] [HasShift A ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [Preadditive B]
    [Limits.HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] [Q.CommShift ℤ] [Q.IsTriangulated] {P : PoleVectors G} {s : B}
    {u : 𝟙_ C ⟶ G.obj s} (h : P.HasSteps u) : (P.square T τ).HasSteps (squareVector T τ u) :=
  HasSteps.map τ (h.comp T)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Linear k C] [Linear k D]
  [T.Linear k]

theorem PoleVectors.HasOperator.square {P : PoleVectors G} {m : ℤ → ℤ → k} {e : ℤ}
    (h : P.HasOperator m e) : (P.square T τ).HasOperator m e :=
  HasOperator.map τ (h.comp T)

/-- Objects for the representations along a square of functors. -/
def RepresentationVectors.square (R : RepresentationVectors G k H) :
    RepresentationVectors G' k H :=
  { (R.comp T).map τ with
    vector V :=
      { toFun ξ := squareVector T τ (R.vector V ξ)
        map_add' := (((R.comp T).map τ).vector V).map_add
        map_smul' := (((R.comp T).map τ).vector V).map_smul } }

end Square

section Basis

/-- Vectors with a dual family give coordinates of maps. -/
theorem bijective_vector_comp [Preadditive C] {ι : Type*} [Fintype ι] [DecidableEq ι] {a : C}
    {v : ι → (𝟙_ C ⟶ a)} {π : ι → (a ⟶ 𝟙_ C)}
    (h : ∀ i j, v i ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0) (h' : ∑ i, π i ≫ v i = 𝟙 a) (N : C) :
    Function.Bijective fun (g : a ⟶ N) i => v i ≫ g := by
  refine ⟨fun g g' e => ?_, fun f => ⟨∑ j, π j ≫ f j, funext fun i => ?_⟩⟩
  · rw [← Category.id_comp g, ← Category.id_comp g', ← h', Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Category.assoc, Category.assoc, show v i ≫ g = v i ≫ g' from congrFun e i]
  · simp [Preadditive.comp_sum, reassoc_of% h, ite_comp]

/-- **Coordinates after a monoidal functor.** -/
theorem bijective_mapVector_comp [BraidedCategory C] [BraidedCategory D] [Preadditive C]
    [Preadditive D] (T : C ⥤ D) [T.Braided] [T.Additive] {ι : Type*} [Finite ι] {a : C}
    {v : ι → (𝟙_ C ⟶ a)}
    (hv : ∀ N, Function.Bijective fun (g : a ⟶ N) i => v i ≫ g) (N : D) :
    Function.Bijective fun (g : T.obj a ⟶ N) i => mapVector T (v i) ≫ g := by
  classical
  have := Fintype.ofFinite ι
  choose π hπ using fun j => (hv (𝟙_ C)).2 fun i => if i = j then 𝟙 _ else 0
  have h (i j) : v i ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0 := congrFun (hπ j) i
  have h' : ∑ i, π i ≫ v i = 𝟙 a := (hv a).1 (funext fun i => by
    simp [Preadditive.comp_sum, reassoc_of% h, ite_comp])
  refine bijective_vector_comp (π := fun j => T.map (π j) ≫ Functor.OplaxMonoidal.η T)
    (fun i j => ?_) ?_ N
  · rw [← Category.assoc, mapVector_comp, h, mapVector]
    split_ifs <;> simp
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((T.map_sum _ _).symm.trans
      ((congrArg T.map h').trans (T.map_id a)))
    simp [mapVector]

omit [MonoidalCategory B] [G.LaxMonoidal] in
/-- Coordinates along a square of functors. -/
theorem bijective_squareVector_comp [BraidedCategory C] [BraidedCategory D] [Preadditive C]
    [Preadditive D] {A : Type*} [Category* A] [MonoidalCategory A] {Q : B ⥤ A} {G' : A ⥤ D}
    (T : C ⥤ D) [T.Braided] [T.Additive] (τ : G ⋙ T ⟶ Q ⋙ G') {a : B} [IsIso (τ.app a)]
    {ι : Type*} [Finite ι] {v : ι → (𝟙_ C ⟶ G.obj a)}
    (hv : ∀ N, Function.Bijective fun (g : G.obj a ⟶ N) i => v i ≫ g) (N : D) :
    Function.Bijective fun (g : G'.obj (Q.obj a) ⟶ N) i => squareVector T τ (v i) ≫ g := by
  refine (congrArg Function.Bijective (funext fun g => funext fun i => ?_)).mp
    ((bijective_mapVector_comp T hv N).comp (asIso (τ.app a)).symm.homFromEquiv.bijective)
  exact (Category.assoc _ _ _).symm

end Basis

section Universal

variable [BraidedCategory B] [BraidedCategory C] {G : B ⥤ C} [G.LaxBraided] {s K : B}
  {u : 𝟙_ C ⟶ G.obj s}

/-- **Maps from a bundle at a point** are given by their values on vectors that span the fibre. -/
theorem bijective_vectorMul_comp (hu : G.IsUniversalArrowTo (u ▷ G.obj K ≫ μ G s K)) {ι : Type*}
    {v : ι → (𝟙_ C ⟶ G.obj K)} (hv : ∀ M, Function.Bijective fun (ψ : G.obj K ⟶ M) i => v i ≫ ψ)
    (c : B) : Function.Bijective fun (φ : K ⊗ s ⟶ c) i => vectorMul G (v i) u ≫ G.map φ := by
  convert! (hv _).comp ((λ_ (G.obj K)).homFromEquiv.bijective.comp
    ((hu c).comp (β_ K s).homFromEquiv.bijective)) using 1
  funext φ i
  have h : v i ≫ (λ_ (G.obj K)).inv ≫ u ▷ G.obj K ≫ μ G s K = vectorMul G u (v i) := by
    rw [vectorMul, leftUnitor_inv_naturality_assoc, tensorHom_def'_assoc]
  have h' : vectorMul G u (v i) ≫ G.map (β_ K s).inv = vectorMul G (v i) u := by
    rw [← vectorMul_braiding, Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id,
      Category.comp_id]
  simp only [Function.comp_apply, Iso.homFromEquiv_apply, Functor.map_comp, Category.assoc]
  rw [← h', ← h]
  simp only [Category.assoc]

/-- Maps from a bundle at a point, for objects for the representations along a square. -/
theorem RepresentationVectors.bijective_square {A D : Type*} [Category* A] [Category* D]
    [MonoidalCategory A] [MonoidalCategory D] [BraidedCategory A] [BraidedCategory D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Braided] [T.Additive] {Q : B ⥤ A} [Q.Monoidal]
    {G' : A ⥤ D} [G'.LaxBraided] (τ : G ⋙ T ⟶ Q ⋙ G') [NatTrans.IsMonoidal τ] {k H : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] [Linear k C] [Linear k D] [T.Linear k]
    {R : RepresentationVectors G k H} {V : FDComod.{u, u} k H} [IsIso (τ.app (R.obj V))] {r : ℕ}
    {b : Module.Basis (Fin r) k V} (hR : ∀ N, Function.Bijective
      fun (g : G.obj (R.obj V) ⟶ N) i => R.vector V (b.coord i) ≫ g) {s : A}
    {u : 𝟙_ D ⟶ G'.obj s} (hu : ∀ K, G'.IsUniversalArrowTo (u ▷ G'.obj K ≫ μ G' s K)) (M : A) :
    Function.Bijective fun (φ : (R.square T τ).obj V ⊗ s ⟶ M) i =>
      vectorMul G' ((R.square T τ).vector V (b.coord i)) u ≫ G'.map φ :=
  bijective_vectorMul_comp (hu _) (bijective_squareVector_comp T τ hR) M

end Universal

end SatakeTheory.CoarseFunctor

end
