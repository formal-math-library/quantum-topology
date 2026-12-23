import Canon.Lemmas.FurtherTheory.DefectTQFT.StateValues

/-!
# The point labels of the orbifold datum without bases

On the vectors of morphisms of a spherical category the two point labels of its orbifold datum are
the maps `α` and `ᾱ`.

## Main definitions

* `FurtherTheory.PointValues.pointValue`: the number that a point label makes of covectors and
  vectors at the lines.

## Main results

* `FurtherTheory.PointValues.pointValue_one_homVec`: the map `α`.
* `FurtherTheory.PointValues.pointValue_neg_one_homVec`: the map `ᾱ`.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.PointValues

variable {k : Type u} [Field k]

open Classical in
/-- The number that the element of the point label `x` for the sign `ε` makes of the vectors `v` and
`v'` of the line label `T` at the two lines that arrive and the covectors `w` and `w'` at the two
that leave, each pair in the order of the vertices opposite to their faces. -/
def pointValue (T : LineMultimodule k) (x : PointLabel k) (ε : ℤˣ) (v v' : T.carrier)
    (w w' : Module.Dual k T.carrier) : k :=
  ∑ᶠ y, x.element ε y * ∏ᶠ q : {q : Fin 4 × LineCell x.sphere // q.2.cell = {oppositeFace q.1}},
    if IsEmitting ε q.1.2 then ![w, w, w', w'] q.1.1 (T.vec (y q.1.2 : ℕ))
    else T.coord (y q.1.2 : ℕ) (![v, v, v', v'] q.1.1)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {ψ : Fin N → kˣ} {φ : kˣ}

open Classical in
/-- The value is a sum over the colours of the faces. -/
theorem pointValue_eq {ε : ℤˣ} {x : PointLabel k} (h : IsSphericalPointLabel S hS ψ φ ε x)
    (P : Fin 4 ≃ LineCell x.sphere) (hP : ∀ i, (P i).cell = {oppositeFace i} ∧
      (P i).label = sphericalLine S ψ φ)
    (v v' : (sphericalLine S ψ φ).carrier) (w w' : Module.Dual k (sphericalLine S ψ φ).carrier) :
    pointValue (sphericalLine S ψ φ) x ε v v' w w' =
      ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS ε s * ∏ i,
        if IsEmitting ε (P i) then
          ![w, w, w', w'] i (Pi.single (s i) 1 : TriangleColour k S → k)
        else (![v, v, v', v'] i : TriangleColour k S → k) (s i) := by
  have := Fintype.ofFinite (LineCell x.sphere)
  have : Fintype {q : Fin 4 × LineCell x.sphere // q.2.cell = {oppositeFace q.1}} :=
    Fintype.ofFinite _
  let T := sphericalLine S ψ φ
  let g : Fin 4 ≃ {q : Fin 4 × LineCell x.sphere // q.2.cell = {oppositeFace q.1}} :=
    { toFun := fun i => ⟨(i, P i), (hP i).1⟩
      invFun := fun q => q.1.1
      left_inv := fun i => rfl
      right_inv := fun ⟨⟨i, p⟩, hp⟩ =>
        Subtype.ext (Prod.ext rfl (LineCell.ext_cell ((hP i).1.trans hp.symm))) }
  have key (G : Fin 4 → ℕ → k) : ∑ y : PointColouring x.sphere, ∏ i, G i (y (P i)) =
      ∏ i, ∑ j : Fin T.rank, G i j := by
    have h1 (y : PointColouring x.sphere) : ∏ i, G i (y (P i)) = ∏ p, G (P.symm p) (y p) := by
      rw [← P.prod_comp]
      simp
    have h2 (i : Fin 4) : ∑ j : Fin T.rank, G i j = ∑ j : Fin (P i).label.rank, G i j := by
      rw [(hP i).2]
    have h3 : ∏ i, ∑ j : Fin (P i).label.rank, G i j =
        ∏ p : LineCell x.sphere, ∑ j : Fin p.label.rank, G (P.symm p) j := by
      rw [← P.prod_comp]
      simp
    simp only [h1, h2, h3]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [pointValue, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype, ← g.prod_comp, h.2.2.2, Finset.sum_mul, mul_assoc,
    ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg _ ?_
  refine (key fun i j => (if IsEmitting ε (P i) then
      T.coord j (Pi.single (s i) 1 : TriangleColour k S → k)
    else (T.vec j : TriangleColour k S → k) (s i)) * (if IsEmitting ε (P i) then
      ![w, w, w', w'] i (T.vec j) else T.coord j (![v, v, v', v'] i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · conv_rhs => rw [← DatumSphere.sum_coord_smul_vec T (Pi.single (s i) 1 : TriangleColour k S → k),
      map_sum]
    simp only [map_smul, smul_eq_mul]
  · let e : T.carrier →ₗ[k] k := (LinearMap.proj (s i) : (TriangleColour k S → k) →ₗ[k] k)
    have he := congrArg e (DatumSphere.sum_coord_smul_vec T (![v, v, v', v'] i))
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans he

/-- With the unit object alone the element of a point label does not vanish for its sign. -/
theorem exists_element_ne_zero {ψ : Fin 1 → kˣ} {φ : kˣ} {ε : ℤˣ} {x : PointLabel k}
    (h : IsSphericalPointLabel (fun _ : Fin 1 => 𝟙_ C) (fun _ => isSimpleObject_unit k) ψ φ ε x) :
    ∃ y, x.element ε y ≠ 0 := by
  by_contra! h0
  have hz (v w) : pointValue (sphericalLine (fun _ : Fin 1 => 𝟙_ C) ψ φ) x ε v v w w = 0 := by
    simp [pointValue, h0]
  have := subsingleton_colour k C
  let t : TriangleColour k fun _ : Fin 1 => 𝟙_ C :=
    ⟨(0, 0, 0), ⟨0, Nat.one_pos.trans_eq (UnitModel.finrank_unitSpace k (C := C)).symm⟩⟩
  have : Unique (TriangleColour k fun _ : Fin 1 => 𝟙_ C) := uniqueOfSubsingleton t
  obtain ⟨P, hP⟩ := DualCells.exists_pointEquiv x.sphere h.1
  refine zero_ne_one (α := k) ((hz (Pi.single t 1 : _ → k)
    (LinearMap.proj t : (_ → k) →ₗ[k] k)).symm.trans ((pointValue_eq h P hP _ _ _ _).trans ?_))
  simp only [Fintype.sum_unique, weight_unit, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  have hs (s s' : TriangleColour k fun _ : Fin 1 => 𝟙_ C) :
      (Pi.single s 1 : (TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k) s' = 1 := by
    rw [Subsingleton.elim s s', Pi.single_eq_same]
  fin_cases i <;> split_ifs <;> exact hs _ _

/-- The value of a positive point: the lines at the faces opposite to `0` and `2` leave it. -/
theorem pointValue_one {x : PointLabel k} (h : IsSphericalPointLabel S hS ψ φ 1 x)
    (v v' : TriangleColour k S → k) (w w' : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x 1 v v' w w' =
      ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS 1 s *
        (w (Pi.single (s 0) 1) * v (s 1) * (w' (Pi.single (s 2) 1) * v' (s 3))) := by
  classical
  obtain ⟨P, hP⟩ := DualCells.exists_pointEquiv x.sphere h.1
  have he (i : Fin 4) : IsEmitting 1 (P i) ↔ i = 0 ∨ i = 2 := by
    have h1 : x.sphere.orient (P i).cell = if i = 0 ∨ i = 2 then 1 else -1 := by
      rw [(hP i).1, h.1]
      exact StateValues.orient_oppositeFace i
    rw [IsEmitting, one_mul, h1]
    split_ifs with h2
    · simp [h2]
    · simp [h2]
  refine (pointValue_eq h P hP v v' w w').trans (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  simp only [he, Fin.prod_univ_four]
  rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  exact mul_assoc _ _ _

/-- The value of a negative point: the lines at the faces opposite to `1` and `3` leave it. -/
theorem pointValue_neg_one {x : PointLabel k} (h : IsSphericalPointLabel S hS ψ φ (-1) x)
    (v v' : TriangleColour k S → k) (w w' : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x (-1) v v' w w' =
      ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS (-1) s *
        (v (s 0) * w (Pi.single (s 1) 1) * (v' (s 2) * w' (Pi.single (s 3) 1))) := by
  classical
  obtain ⟨P, hP⟩ := DualCells.exists_pointEquiv x.sphere h.1
  have he (i : Fin 4) : IsEmitting (-1) (P i) ↔ ¬ (i = 0 ∨ i = 2) := by
    have h1 : x.sphere.orient (P i).cell = if i = 0 ∨ i = 2 then 1 else -1 := by
      rw [(hP i).1, h.1]
      exact StateValues.orient_oppositeFace i
    rw [IsEmitting, h1]
    split_ifs with h2
    · simp [h2]
    · simp [h2]
  refine (pointValue_eq h P hP v v' w w').trans (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  simp only [he, Fin.prod_univ_four]
  rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)]
  exact mul_assoc _ _ _

section Apply

variable (hC : IsNonDegenerate C)

include hC

/-- **The map `α`.** -/
theorem pointValue_one_homVec (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) {x : PointLabel k}
    (hx : IsSphericalPointLabel S hS ψ φ 1 x) {a b c d f : Fin N} (l : S d ⊗ S b ⟶ S f)
    (m : S c ⊗ S a ⟶ S b) {ι : Type*} [Fintype ι] (e : ι → Fin N) (m' : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i)
    (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x 1 (homVec l) (homVec m) w₀ w₂ =
      ∑ i, (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ *
        (w₀ (homVec (m' i)) * w₂ (homVec (l' i))) :=
  (pointValue_one hx _ _ _ _).trans (sum_weight_one_homVec hC hne l m e m' l' h w₀ w₂)

/-- **The map `ᾱ`.** -/
theorem pointValue_neg_one_homVec (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) {x : PointLabel k}
    (hx : IsSphericalPointLabel S hS ψ φ (-1) x) {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f)
    (m : S d ⊗ S c ⟶ S e) {ι : Type*} [Fintype ι] (b : ι → Fin N) (m' : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i)
    (w₁ w₃ : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x (-1) (homVec m) (homVec l) w₁ w₃ =
      ∑ i, (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ *
        (w₁ (homVec (l' i)) * w₃ (homVec (m' i))) :=
  (pointValue_neg_one hx _ _ _ _).trans (sum_weight_neg_one_homVec hC hne l m b m' l' h w₁ w₃)

/-- The map `α` is zero where the two morphisms have no common edge. -/
theorem pointValue_one_eq_zero {x : PointLabel k} (hx : IsSphericalPointLabel S hS ψ φ 1 x)
    {a b b' c d f : Fin N} (hb : b ≠ b') (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b')
    (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x 1 (homVec l) (homVec m) w₀ w₂ = 0 :=
  (pointValue_one hx _ _ _ _).trans (sum_weight_one_eq_zero hC hb l m w₀ w₂)

/-- The map `ᾱ` is zero where the two morphisms have no common edge. -/
theorem pointValue_neg_one_eq_zero {x : PointLabel k}
    (hx : IsSphericalPointLabel S hS ψ φ (-1) x) {a c d e e' f : Fin N} (he : e ≠ e')
    (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e') (w₁ w₃ : Module.Dual k (TriangleColour k S → k)) :
    pointValue (sphericalLine S ψ φ) x (-1) (homVec m) (homVec l) w₁ w₃ = 0 :=
  (pointValue_neg_one hx _ _ _ _).trans (sum_weight_neg_one_eq_zero hC he l m w₁ w₃)

end Apply

end FurtherTheory.PointValues

end
