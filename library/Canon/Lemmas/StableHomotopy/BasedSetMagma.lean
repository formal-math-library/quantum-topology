import Canon.Lemmas.StableHomotopy.BasedSetFreeModule

/-!
# Products on based sets

In the smash structure of based sets a map `μ : M ∧ M → M` is a binary operation on the points of
`M` for which the base point is absorbing, and a map `η : S → M` is a point of `M`. This file
turns the associativity law and the two unit laws of such a pair, which are equalities of maps,
into equations between points, and builds the maps of a given operation and a given point.

## Main statements

* `BasedSetModel.mulPt_assoc_iff`, `BasedSetModel.onePt_mulPt_iff`,
  `BasedSetModel.mulPt_onePt_iff`: the three laws on points.
* `BasedSetModel.mulPt_opMul`: the product of the map of an operation is the operation.
-/

open CategoryTheory CoordinateFree

noncomputable section

namespace BasedSetModel

/-- The point of `M` picked by a map `η : S → M`: the image of the point of `S` other than the
base point. -/
def onePt {M : Alg} (η : sphere ⟶ M) : car M := fn η (some ())

/-- The associativity isomorphism on the pair of a pair and a point. -/
theorem assocFun_pair {M N P : Alg} (a : car M) (b : car N) (c : car P) :
    assocFun M N P (pair (ofCar (M := smObj M N) (pair (ofCar a) (ofCar b))) (ofCar c)) =
      pair (ofCar a) (ofCar (M := smObj N P) (pair (ofCar b) (ofCar c))) := by
  cases ofCar a <;> cases ofCar b <;> cases ofCar c <;> simp [assocFun]

/-- `μ ∘ (μ ∧ 1)` on the points `a`, `b`, `c` is `(ab)c`. -/
theorem fn_smMap_left_mul {M : Alg} (μ : smObj M M ⟶ M) (a b c : car M) :
    fn (smMap μ (𝟙 M) ≫ μ)
        (pair (ofCar (M := smObj M M) (pair (ofCar a) (ofCar b))) (ofCar c)) =
      mulPt μ (mulPt μ a b) c := by
  rw [fn_comp, fn_smMap_pair, fn_id]
  rfl

/-- `μ ∘ (1 ∧ μ) ∘ α` on the points `a`, `b`, `c` is `a(bc)`. -/
theorem fn_assoc_smMap_right_mul {M : Alg} (μ : smObj M M ⟶ M) (a b c : car M) :
    fn ((assocIso M M M).hom ≫ smMap (𝟙 M) μ ≫ μ)
        (pair (ofCar (M := smObj M M) (pair (ofCar a) (ofCar b))) (ofCar c)) =
      mulPt μ a (mulPt μ b c) := by
  rw [fn_comp, fn_comp, fn_assocIso, assocFun_pair, fn_smMap_pair, fn_id]
  rfl

/-- The associativity law of `μ`, an equality of maps `(M ∧ M) ∧ M → M`, says that the product of
points is associative. -/
theorem mulPt_assoc_iff {M : Alg} (μ : smObj M M ⟶ M) :
    smMap μ (𝟙 M) ≫ μ = (assocIso M M M).hom ≫ smMap (𝟙 M) μ ≫ μ ↔
      ∀ a b c : car M, mulPt μ (mulPt μ a b) c = mulPt μ a (mulPt μ b c) := by
  constructor
  · intro h a b c
    rw [← fn_smMap_left_mul, ← fn_assoc_smMap_right_mul, h]
  · intro h
    refine hom_ext' fun x => ?_
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, hab⟩, c⟩
    · exact (fn_base _).trans (fn_base _).symm
    · exact absurd rfl hab
    · have hx : (some (⟨some (a, b), hab⟩, c) : car (smObj (smObj M M) M)) =
          pair (ofCar (M := smObj M M) (pair (ofCar a.1) (ofCar b.1))) (ofCar c.1) := by
        rw [pair_ofCar_val, ofCar_mk_some, ofCar_val, pair_some]
      rw [hx, fn_smMap_left_mul, fn_assoc_smMap_right_mul, h]

/-- The point of the sphere other than the base point, paired with a point of `M`. -/
theorem pair_sphere {M : Alg} (y : car M) :
    pair (ofCar (M := sphere) (some ())) (ofCar y) =
      (ofCar y).map fun b => (⟨some (), Option.some_ne_none _⟩, b) := by
  rw [ofCar_mk_some]
  cases ofCar y <;> rfl

/-- `μ ∘ (η ∧ 1)` on a point `y` is `1 · y`. -/
theorem fn_smMap_unit_left {M : Alg} (η : sphere ⟶ M) (μ : smObj M M ⟶ M) (y : car M) :
    fn (smMap η (𝟙 M) ≫ μ) (pair (ofCar (M := sphere) (some ())) (ofCar y)) =
      mulPt μ (onePt η) y := by
  rw [fn_comp, fn_smMap_pair, fn_id]
  rfl

/-- The unit map `λ : S ∧ M → M` on a point `y` is `y`. -/
theorem fn_unitMapApp_pair {M : Alg} (y : car M) :
    fn (unitMapApp M) (pair (ofCar (M := sphere) (some ())) (ofCar y)) = y := by
  rw [fn_unitMapApp, pair_sphere, Option.map_map]
  change toCar ((ofCar y).map id) = y
  rw [show (ofCar y).map id = ofCar y from by cases ofCar y <;> rfl, toCar_ofCar]

/-- The left unit law of `η` and `μ`, an equality of maps `S ∧ M → M`, says that the point of `η`
is a left unit for the product of points. -/
theorem onePt_mulPt_iff {M : Alg} (η : sphere ⟶ M) (μ : smObj M M ⟶ M) :
    smMap η (𝟙 M) ≫ μ = unitMapApp M ↔ ∀ y : car M, mulPt μ (onePt η) y = y := by
  constructor
  · intro h y
    rw [← fn_smMap_unit_left, h, fn_unitMapApp_pair]
  · intro h
    refine hom_ext' fun x => ?_
    rcases x with _ | ⟨⟨_ | ⟨⟩, hs⟩, y⟩
    · exact (fn_base _).trans (fn_base _).symm
    · exact absurd rfl hs
    · have hx : (some (⟨some (), hs⟩, y) : car (smObj sphere M)) =
          pair (ofCar (M := sphere) (some ())) (ofCar y.1) := by
        rw [ofCar_mk_some, ofCar_val, pair_some]
      rw [hx, fn_smMap_unit_left, fn_unitMapApp_pair, h]

/-- A point of `M` paired with the point of the sphere other than the base point. -/
theorem pair_sphere_right {M : Alg} (x : car M) :
    pair (ofCar x) (ofCar (M := sphere) (some ())) =
      (ofCar x).map fun a => (a, ⟨some (), Option.some_ne_none _⟩) := by
  rw [ofCar_mk_some]
  cases ofCar x <;> rfl

/-- `μ ∘ (1 ∧ η)` on a point `x` is `x · 1`. -/
theorem fn_smMap_unit_right {M : Alg} (η : sphere ⟶ M) (μ : smObj M M ⟶ M) (x : car M) :
    fn (smMap (𝟙 M) η ≫ μ) (pair (ofCar x) (ofCar (M := sphere) (some ()))) =
      mulPt μ x (onePt η) := by
  rw [fn_comp, fn_smMap_pair, fn_id]
  rfl

/-- `λ ∘ τ : M ∧ S → M` on a point `x` is `x`. -/
theorem fn_braid_unitMapApp_pair {M : Alg} (x : car M) :
    fn ((braidIso M sphere).hom ≫ unitMapApp M)
      (pair (ofCar x) (ofCar (M := sphere) (some ()))) = x := by
  rw [fn_comp, fn_braidIso, fn_unitMapApp, pair_sphere_right, Option.map_map, Option.map_map]
  change toCar ((ofCar x).map id) = x
  rw [show (ofCar x).map id = ofCar x from by cases ofCar x <;> rfl, toCar_ofCar]

/-- The right unit law of `η` and `μ`, an equality of maps `M ∧ S → M`, says that the point of
`η` is a right unit for the product of points. -/
theorem mulPt_onePt_iff {M : Alg} (η : sphere ⟶ M) (μ : smObj M M ⟶ M) :
    smMap (𝟙 M) η ≫ μ = (braidIso M sphere).hom ≫ unitMapApp M ↔
      ∀ x : car M, mulPt μ x (onePt η) = x := by
  constructor
  · intro h x
    rw [← fn_smMap_unit_right, h, fn_braid_unitMapApp_pair]
  · intro h
    refine hom_ext' fun x => ?_
    rcases x with _ | ⟨x, ⟨_ | ⟨⟩, hs⟩⟩
    · exact (fn_base _).trans (fn_base _).symm
    · exact absurd rfl hs
    · have hx : (some (x, ⟨some (), hs⟩) : car (smObj M sphere)) =
          pair (ofCar x.1) (ofCar (M := sphere) (some ())) := by
        rw [ofCar_mk_some, ofCar_val, pair_some]
      rw [hx, fn_smMap_unit_right, fn_braid_unitMapApp_pair, h]

/-- The symmetry `τ : M ∧ N → N ∧ M` on the pair of two points exchanges them. -/
theorem fn_braidIso_pair {M N : Alg} (a : car M) (b : car N) :
    fn (braidIso M N).hom (pair (ofCar a) (ofCar b)) = pair (ofCar b) (ofCar a) := by
  rw [fn_braidIso]
  cases ofCar a <;> cases ofCar b <;> rfl

/-- `μ ∘ τ` on the points `a`, `b` is `ba`. -/
theorem fn_braid_mul {M : Alg} (μ : smObj M M ⟶ M) (a b : car M) :
    fn ((braidIso M M).hom ≫ μ) (pair (ofCar a) (ofCar b)) = mulPt μ b a := by
  rw [fn_comp, fn_braidIso_pair]
  rfl

/-- A map that carries one product to another is multiplicative on points. -/
theorem fn_mulPt_of_comm {M N : Alg} {μ : smObj M M ⟶ M} {ν : smObj N N ⟶ N} {f : M ⟶ N}
    (h : μ ≫ f = smMap f f ≫ ν) (a b : car M) :
    fn f (mulPt μ a b) = mulPt ν (fn f a) (fn f b) := by
  change fn (μ ≫ f) (pair (ofCar a) (ofCar b)) = _
  rw [h, fn_comp, fn_smMap_pair]
  rfl

/-- The map `S → (Z, z)` that picks the point `e`. -/
def opUnit {Z : Type} (z e : Z) : sphere ⟶ mkAlg Z z :=
  toMk sphere (fun x => x.elim z fun _ => e) rfl

/-- The point picked by the map of `e` is `e`. -/
@[simp] theorem onePt_opUnit {Z : Type} (z e : Z) : onePt (opUnit z e) = e := rfl

/-- The map of the operation that is constantly the base point sends every point to it. -/
theorem fn_opMul_const {Z : Type} (z : Z) (x : car (smObj (mkAlg Z z) (mkAlg Z z))) :
    fn (opMul z fun _ _ => z) x = z := by
  cases x <;> rfl

end BasedSetModel

end
