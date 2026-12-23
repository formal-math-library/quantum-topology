import Canon.Lemmas.CategoryTheory.Monoidal.PushFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarColours

/-!
# Colours with poles at a point from vectors in fibres

Colours with poles at a point are pushforwards of sheaves on the space of one further point.  Their
coefficients come from vectors in the fibres of these sheaves where the further point is the fixed
one.  This file builds the colours from sheaves for the representations, sheaves for the bounds for
the poles and their vectors.

## Main definitions

* `SatakeTheory.CoarseFunctor.RepresentationVectors`: objects for the representations.
* `SatakeTheory.CoarseFunctor.PoleVectors`: objects for the bounds for the poles.
* `SatakeTheory.CoarseFunctor.PolarColours.ofVectors`: the colours, for a functor that carries vectors
  to maps from the unit.
* `SatakeTheory.CoarseFunctor.PolarColours.ofPush`: the colours, for pushforwards.

## Main results

* `SatakeTheory.CoarseFunctor.PolarColours.hasOperator_ofVectors`: operators on the colours.
-/

universe v₁ v₂ w v u u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

section Linear

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive D] [MonoidalPreadditive D] {G : C ⥤ D} [G.LaxMonoidal] {a b : C}

theorem vectorMul_sum (x : 𝟙_ D ⟶ G.obj a) {ι : Type*} (s : Finset ι) (y : ι → (𝟙_ D ⟶ G.obj b)) :
    vectorMul G x (∑ i ∈ s, y i) = ∑ i ∈ s, vectorMul G x (y i) := by
  simp only [vectorMul, tensor_sum, Preadditive.comp_sum, Preadditive.sum_comp]

variable {k : Type*} [Semiring k] [Linear k D] [MonoidalLinear k D]

theorem vectorMul_smul (x : 𝟙_ D ⟶ G.obj a) (t : k) (y : 𝟙_ D ⟶ G.obj b) :
    vectorMul G x (t • y) = t • vectorMul G x y := by
  simp [vectorMul, tensorHom_def]

variable (a k) in
/-- Multiplication of vectors with a fixed vector is linear. -/
def vectorMulHom (y : 𝟙_ D ⟶ G.obj b) : (𝟙_ D ⟶ G.obj a) →ₗ[k] (𝟙_ D ⟶ G.obj (a ⊗ b)) where
  toFun x := vectorMul G x y
  map_add' _ _ := by simp [vectorMul, MonoidalPreadditive.add_tensor]
  map_smul' _ _ := by simp [vectorMul, tensorHom_def]

end Linear

section Vectors

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Preadditive D] (G : C ⥤ D) [G.LaxMonoidal]

/-- **Objects for the bounds for the poles** at a point, whose values under a monoidal functor have
the coefficients as vectors. -/
structure PoleVectors where
  /-- The object of the sections with poles of order at most `n`. -/
  obj (n : ℤ) : C
  /-- The coefficient of degree `i`. -/
  coef (n i : ℤ) : 𝟙_ D ⟶ G.obj (obj n)
  coef_eq_zero {n i : ℤ} (hi : i < -n) : coef n i = 0
  /-- Lowering the bound. -/
  incl {n m : ℤ} (h : n ≤ m) : obj m ⟶ obj n
  incl_self (n : ℤ) : incl (le_refl n) = 𝟙 (obj n)
  incl_comp {n m l : ℤ} (h : n ≤ m) (h' : m ≤ l) : incl h' ≫ incl h = incl (h.trans h')
  coef_incl {n m : ℤ} (h : n ≤ m) (i : ℤ) : coef m i ≫ G.map (incl h) = coef n i
  exists_mul {n m e : ℤ} (h : n + m = e) : ∃ s : obj e ⟶ obj n ⊗ obj m, ∀ l,
    coef e l ≫ G.map s = ∑ i ∈ Finset.Icc (-n) (l + m), vectorMul G (coef n i) (coef m (l - i))

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Linear k D]

/-- **Objects for the representations** of a group, whose values under a monoidal functor have the
covectors as vectors. -/
structure RepresentationVectors where
  /-- The object of a representation. -/
  obj (V : FDComod.{u, u} k H) : C
  /-- The vector of a covector. -/
  vector (V : FDComod.{u, u} k H) : Module.Dual k V →ₗ[k] (𝟙_ D ⟶ G.obj (obj V))
  exists_map {V W : FDComod.{u, u} k H} (f : V ⟶ W) : ∃ s : obj W ⟶ obj V, ∀ η,
    vector W η ≫ G.map s = vector V (η ∘ₗ FDComod.Hom.toLinearMap f)
  exists_mul (V W : FDComod.{u, u} k H) : ∃ s : obj (V ⊗ W) ⟶ obj V ⊗ obj W, ∀ ξ η,
    vector (V ⊗ W) (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)) ≫ G.map s =
      vectorMul G (vector V ξ) (vector W η)

variable {k G}

/-- **An operator** that raises the order of the poles by at most `e` and changes the coefficients
by a matrix. -/
def PoleVectors.HasOperator (P : PoleVectors G) (m : ℤ → ℤ → k) (e : ℤ) : Prop :=
  ∀ {n l : ℤ} (_ : n + e = l), ∃ s : P.obj l ⟶ P.obj n, ∀ i,
    P.coef l i ≫ G.map s = ∑ j ∈ Finset.Icc (-n) (i + e), m i j • P.coef n j

variable {B : Type*} [Category* B] [MonoidalCategory B] {Q : B ⥤ C} [Q.Monoidal] {G' : B ⥤ D}
  [G'.LaxMonoidal] (τ : G' ⟶ Q ⋙ G) [NatTrans.IsMonoidal τ]

omit [Preadditive D] in
theorem vectorMul_comp_app {a b : B} (x : 𝟙_ D ⟶ G'.obj a) (y : 𝟙_ D ⟶ G'.obj b) :
    vectorMul G' x y ≫ τ.app (a ⊗ b) ≫ G.map (δ Q a b) =
      vectorMul G (x ≫ τ.app a) (y ≫ τ.app b) := by
  have h : (μ G (Q.obj a) (Q.obj b) ≫ G.map (μ Q a b)) ≫ G.map (δ Q a b) = μ G _ _ := by
    rw [Category.assoc, ← G.map_comp, Functor.Monoidal.μ_δ, G.map_id, Category.comp_id]
  simp only [vectorMul, Category.assoc, NatTrans.IsMonoidal.tensor_assoc,
    ← tensorHom_comp_tensorHom, comp_μ]
  rw [← Category.assoc (μ G _ _), h]

/-- Pullback of objects for the bounds for the poles. -/
def PoleVectors.map (P : PoleVectors G') : PoleVectors G where
  obj n := Q.obj (P.obj n)
  coef n i := P.coef n i ≫ τ.app _
  coef_eq_zero hi := by rw [P.coef_eq_zero hi, Limits.zero_comp]
  incl h := Q.map (P.incl h)
  incl_self n := by rw [P.incl_self, Q.map_id]
  incl_comp h h' := by rw [← Q.map_comp, P.incl_comp]
  coef_incl h i := by
    rw [Category.assoc, ← P.coef_incl h, Category.assoc]
    exact congrArg (_ ≫ ·) (τ.naturality (P.incl h)).symm
  exists_mul {_ _ e} h := by
    obtain ⟨s, hs⟩ := P.exists_mul h
    refine ⟨Q.map s ≫ δ Q _ _, fun l => ?_⟩
    have h : (P.coef e l ≫ τ.app _) ≫ G.map (Q.map s ≫ δ Q _ _) =
        (P.coef e l ≫ G'.map s) ≫ τ.app _ ≫ G.map (δ Q _ _) := by
      rw [G.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (τ.naturality_assoc s _).symm
    rw [h, hs, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => vectorMul_comp_app τ _ _

/-- Operators are kept by pullback. -/
theorem PoleVectors.HasOperator.map {P : PoleVectors G'} {m : ℤ → ℤ → k} {e : ℤ}
    (h : P.HasOperator m e) : (P.map τ).HasOperator m e := fun h' => by
  obtain ⟨s, hs⟩ := h h'
  refine ⟨Q.map s, fun i => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (τ.naturality s).symm).trans ((Category.assoc _ _ _).symm.trans ?_))⟩
  rw [hs, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => Linear.smul_comp _ _ _ _ _ _

variable {H} in
/-- Pullback of objects for the representations. -/
def RepresentationVectors.map (R : RepresentationVectors G' k H) : RepresentationVectors G k H where
  obj V := Q.obj (R.obj V)
  vector V := Linear.rightComp k _ (τ.app _) ∘ₗ R.vector V
  exists_map f := by
    obtain ⟨s, hs⟩ := R.exists_map f
    refine ⟨Q.map s, fun η => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (τ.naturality s).symm).trans ((Category.assoc _ _ _).symm.trans ?_))⟩
    rw [hs]
    rfl
  exists_mul V W := by
    obtain ⟨s, hs⟩ := R.exists_mul V W
    refine ⟨Q.map s ≫ δ Q _ _, fun ξ η => ?_⟩
    have h (x : 𝟙_ D ⟶ G'.obj (R.obj (V ⊗ W))) : (x ≫ τ.app _) ≫ G.map (Q.map s ≫ δ Q _ _) =
        (x ≫ G'.map s) ≫ τ.app _ ≫ G.map (δ Q _ _) := by
      rw [G.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (τ.naturality_assoc s _).symm
    exact (h _).trans ((congrArg (· ≫ _) (hs ξ η)).trans (vectorMul_comp_app τ _ _))

end Vectors

namespace PolarColours

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : Type*} [Category* C]
  [MonoidalCategory C] [BraidedCategory C] {B : Type*} [Category* B] [MonoidalCategory B]
  [BraidedCategory B] [Preadditive B] [Linear k B] [MonoidalPreadditive B] {G : C ⥤ B}
  [G.LaxBraided] {D : Type v} [Category.{w} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {L : C ⥤ D} (κ : ∀ c, (𝟙_ B ⟶ G.obj c) →ₗ[k] (𝟙_ D ⟶ L.obj c))
  (hκ : ∀ {c c' : C} (f : c ⟶ c') (x : 𝟙_ B ⟶ G.obj c), κ c x ≫ L.map f = κ c' (x ≫ G.map f))
  (hm : ∀ c c', ∃ s : L.obj (c ⊗ c') ⟶ L.obj c ⊗ L.obj c', ∀ x y,
    κ _ (vectorMul G x y) ≫ s = (λ_ _).inv ≫ (κ c x ⊗ₘ κ c' y))
  (R : RepresentationVectors G k H) (P : PoleVectors G)

include hκ hm in
theorem exists_mul_vectors (V W : FDComod.{u, u} k H) (n m : ℕ) :
    ∃ s : L.obj (R.obj (V ⊗ W) ⊗ P.obj (n + m : ℕ)) ⟶
      L.obj (R.obj V ⊗ P.obj n) ⊗ L.obj (R.obj W ⊗ P.obj m), ∀ l ξ η,
      κ _ (vectorMul G (R.vector (V ⊗ W) (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)))
        (P.coef (n + m : ℕ) l)) ≫ s =
      ∑ i ∈ Finset.Icc (-n : ℤ) (l + m), (λ_ _).inv ≫
        (κ _ (vectorMul G (R.vector V ξ) (P.coef n i)) ⊗ₘ
          κ _ (vectorMul G (R.vector W η) (P.coef m (l - i)))) := by
  obtain ⟨s, hs⟩ := R.exists_mul V W
  obtain ⟨t, ht⟩ := P.exists_mul (Nat.cast_add n m).symm
  obtain ⟨r, hr⟩ := hm (R.obj V ⊗ P.obj n) (R.obj W ⊗ P.obj m)
  refine ⟨L.map ((s ⊗ₘ t) ≫ tensorμ _ _ _ _) ≫ r, fun l ξ η => ?_⟩
  have h : vectorMul G (R.vector (V ⊗ W) (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)))
      (P.coef (n + m : ℕ) l) ≫ G.map ((s ⊗ₘ t) ≫ tensorμ _ _ _ _) =
        ∑ i ∈ Finset.Icc (-n : ℤ) (l + m), vectorMul G (vectorMul G (R.vector V ξ) (P.coef n i))
          (vectorMul G (R.vector W η) (P.coef m (l - i))) := by
    rw [Functor.map_comp, ← Category.assoc, vectorMul_map, hs, ht, vectorMul_sum,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => vectorMul_tensorμ _ _ _ _
  rw [← Category.assoc, hκ, h, map_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => hr _ _

variable [MonoidalLinear k B]

/-- **Colours with poles at a point** from objects for the representations and for the bounds for
the poles.  The functor `L` carries objects with vectors to objects with maps from the unit. -/
def ofVectors : PolarColours k H D where
  obj V n := L.obj (R.obj V ⊗ P.obj n)
  coef V n i := κ _ ∘ₗ vectorMulHom _ k (P.coef n i) ∘ₗ R.vector V
  coef_eq_zero V n i hi := by
    have h : vectorMulHom (R.obj V) k (P.coef n i) = 0 := by
      ext
      simp [vectorMulHom, vectorMul, P.coef_eq_zero hi]
    rw [h, LinearMap.zero_comp, LinearMap.comp_zero]
  exists_incl V n m h := ⟨L.map (_ ◁ P.incl (Int.ofNat_le.2 h)), fun i ξ => (hκ _ _).trans
    (congrArg (κ _) ((vectorMul_whiskerLeft _ _ _).trans
      (congrArg (vectorMul G _) (P.coef_incl _ i))))⟩
  exists_map f n := by
    obtain ⟨s, hs⟩ := R.exists_map f
    refine ⟨L.map (s ▷ _), fun i ξ => (hκ _ _).trans (congrArg (κ _) ?_)⟩
    exact (vectorMul_whiskerRight _ _ _).trans (congrArg (vectorMul G · _) (hs ξ))
  exists_mul := exists_mul_vectors κ hκ hm R P

variable {P} in
/-- Operators on the objects for the bounds for the poles are operators on the colours. -/
theorem hasOperator_ofVectors {m : ℤ → ℤ → k} {e : ℕ} (h : P.HasOperator m e) :
    (ofVectors κ hκ hm R P).HasOperator m e := fun V n => by
  obtain ⟨s, hs⟩ := h (Nat.cast_add n e).symm
  refine ⟨L.map (_ ◁ s), fun i ξ => (hκ _ _).trans ((congrArg (κ _)
    ((vectorMul_whiskerLeft _ _ _).trans ((congrArg (vectorMul G _) (hs i)).trans
      (vectorMul_sum _ _ _)))).trans ((map_sum (κ _) _ _).trans
        (Finset.sum_congr rfl fun j _ => ?_)))⟩
  exact (congrArg (κ _) (vectorMul_smul _ _ _)).trans (map_smul (κ _) _ _)

end PolarColours

section Push

open GradedSystem CartesianMonoidalCategory

variable {k : Type u} [Field k] {S : Type u₁} [Category.{v₁} S]
  {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] [∀ A, Preadditive (𝒜 A)] [∀ A, Linear k (𝒜 A)]
  {F : TensorPullback 𝒜} [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive]
  [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear k] [CartesianMonoidalCategory S] [BraidedCategory S]
  {U E : S} [MonObj U] [IsCommMonObj U] {d : E ⟶ U} {D : Type v} [Category.{w} D] [Preadditive D]
  [Linear k D] {E' : D ⥤ 𝒜 U} [E'.IsEquivalence] [E'.Additive] [E'.Linear k] [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

variable (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)

variable (k) in
/-- The maps from the unit to a pushforward are linear in the vector of the fibre. -/
def coeffHom (c : 𝒜 E) :
    letI := convolution F E'
    (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c) →ₗ[k] (𝟙_ D ⟶ (pushFunctor hE).obj c) :=
  letI := convolution F E'
  { toFun u := (hE c).coeff w u
    map_add' u v := (hE c).coeff_add w u v
    map_smul' t u := (hE c).coeff_smul w u t }

/-- The coefficients of a product. -/
theorem exists_coeffHom_mul (hd : d * d = d) (c c' : 𝒜 E) :
    letI := convolution F E'
    ∃ s : (pushFunctor hE).obj (c ⊗ c') ⟶ (pushFunctor hE).obj c ⊗ (pushFunctor hE).obj c',
      ∀ x y, coeffHom k hE w _ (vectorMul (F.map p) x y) ≫ s =
        (λ_ _).inv ≫ (coeffHom k hE w c x ⊗ₘ coeffHom k hE w c' y) := by
  let := convolution F E'
  refine ⟨pushToProd hE hd (𝟙 _), fun x y => ?_⟩
  refine (coeff_comp_pushToProd hE w (vectorMul (F.map p) x y) hd (𝟙 _) (Finset.univ : Finset Unit)
    (fun _ => x) (fun _ => y) ?_).trans ?_
  · simp [vectorMul]
  · exact Finset.sum_singleton _ _

variable [∀ A, MonoidalPreadditive (𝒜 A)] [∀ A, MonoidalLinear k (𝒜 A)] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- **Colours with poles at a point** from sheaves on the space of one further point. -/
def PolarColours.ofPush (hd : d * d = d) (R : RepresentationVectors (F.map p) k H)
    (P : PoleVectors (F.map p)) :
    letI := convolution F E'
    PolarColours k H D :=
  letI := convolution F E'
  ofVectors (coeffHom k hE w) (fun f x => coeff_comp_pushFunctor_map hE w x f)
    (exists_coeffHom_mul hE w hd) R P

end Push

end SatakeTheory.CoarseFunctor

end
