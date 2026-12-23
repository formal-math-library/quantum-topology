/-
The transfer of a labelled state between two surfaces embedded in a complex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Pushout
import Canon.Lemmas.TuraevViro.Extended.Composition.Composite

/-!
# Coordinates at labelled states of a surface

The coordinates of a vector of the state space at all labelled states of a surface determine it.
When two closed surfaces are embedded in one complex and their discs have the same sides there, a
labelled state of the complex moves the discs from its restriction to the first surface to its
restriction to the second.

## Main definitions

* `TuraevViro.Excision.insertAt`, `TuraevViro.Excision.extractAt`: vector and coordinate at a
  labelled state.
* `TuraevViro.Excision.transfer`: the map of one labelled state.

## Main results

* `TuraevViro.Excision.eq_of_extractAt_eq`: the coordinates determine a vector.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open StringNet (boundaryWord)
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Surface

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C)

/-- The vector at a labelled state. -/
abbrev insertAt (x : LabelledState k C K) : S.discsSpace k Y x.1 →ₗ[k] S.space k Y :=
  S.stateInsert k Y x.1 x.2

/-- The coordinate at a labelled state. -/
abbrev extractAt (x : LabelledState k C K) : S.space k Y →ₗ[k] S.discsSpace k Y x.1 :=
  S.stateExtract k Y x.1 x.2

/-- The coordinate at the labelled state of a vector of it. -/
theorem extractAt_comp_insertAt {x y : LabelledState k C K} (h : x = y) :
    extractAt k S Y y ∘ₗ insertAt k S Y x =
      discTransport k (S.discSides_congr Y (congrArg Sigma.fst h)) := by
  subst h
  exact (S.stateExtract_comp_stateInsert_self k Y x.1 x.2 x.2).trans
    ((if_pos rfl).trans (discTransport_refl k _).symm)

/-- The coordinate at a labelled state of a vector of another one is zero. -/
theorem extractAt_comp_insertAt_of_ne {x y : LabelledState k C K} (h : x ≠ y) :
    extractAt k S Y y ∘ₗ insertAt k S Y x = 0 :=
  S.stateExtract_comp_stateInsert_eq_zero k Y fun ⟨h₁, h₂⟩ => h (LabelledState.ext' k h₁ h₂)

open Classical in
/-- The vectors of the states of one labelling applied to the coordinates add up to the vector. -/
theorem sum_labelledInsert_labelledExtract (l : K.OrdEdge → SimpleClass C)
    [Fintype (∀ t : K.OrdTriangle, DiscClosure.State k l t)] :
    ∑ σ, S.labelledInsert k Y l σ ∘ₗ S.labelledExtract k Y l σ = LinearMap.id := by
  let hfin : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  let e := PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (l e).out) f))
  let c : (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t) → (⨂[k] t : K.OrdTriangle,
      (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)))
        →ₗ[k] k := fun σ =>
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
      fun t => LinearMap.proj (σ t) ∘ₗ S.triangleCoordinates k l t)
  let w := fun σ : (∀ t : K.OrdTriangle, DiscClosure.State k l t) =>
    PiTensorProduct.tprod k fun t => S.triangleStateVector k l t (σ t)
  have hc : ∑ σ, LinearMap.toSpanSingleton k _ (w σ) ∘ₗ c σ = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.toSpanSingleton_apply, c, w, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply]
    have ha : a = fun t => ∑ i, S.triangleCoordinates k l t (a t) i •
        S.triangleStateVector k l t i := funext fun t => by
      have hb := S.bijective_linearCombination_triangleStateVector k l t
      refine Eq.trans ?_ (Fintype.linearCombination_apply k _ _)
      rw [DiscClosure.triangleCoordinates, StateSum.inverseOrZero, dif_pos hb,
        LinearEquiv.coe_toLinearMap]
      exact ((LinearEquiv.ofBijective _ hb).apply_symm_apply _).symm
    conv_rhs => rw [ha]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr (Finset.ext fun σ => by simp) fun σ _ => ?_
    rw [MultilinearMap.map_smul_univ]
  have key : ∀ σ x, S.labelledInsert k Y l σ (S.labelledExtract k Y l σ x) =
      e (TensorProduct.map (LinearMap.toSpanSingleton k _ (w σ) ∘ₗ c σ) LinearMap.id
        (e.symm x)) := fun σ x => by
    exact congrArg e (LinearMap.congr_fun
      (map_toSpanSingleton_comp k (c σ) (w σ) LinearMap.id) (e.symm x)).symm
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun σ _ => key σ x).trans ?_
  refine (map_sum e _ _).symm.trans ((congrArg e ?_).trans (e.apply_symm_apply x))
  have hsum : ∀ y, (∑ σ, TensorProduct.map (LinearMap.toSpanSingleton k _ (w σ) ∘ₗ c σ)
      (LinearMap.id (R := k) (M := S.discsSpace k Y l))) y = y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.sum_apply, TensorProduct.map_tmul, ← TensorProduct.sum_tmul]
      exact congrArg (fun f => f ⊗ₜ[k] b) ((LinearMap.sum_apply _ _ _).symm.trans
        (LinearMap.congr_fun hc a))
    | add a b ha hb => rw [map_add, ha, hb]
  exact (LinearMap.sum_apply _ _ _).symm.trans (hsum _)

/-- **The coordinates at all labelled states determine a vector of the state space.** -/
theorem eq_of_extractAt_eq {z z' : S.space k Y}
    (h : ∀ x : LabelledState k C K, extractAt k S Y x z = extractAt k S Y x z') : z = z' := by
  classical
  refine DFinsupp.ext fun l => ?_
  have : Finite (∀ t : K.OrdTriangle, DiscClosure.State k l t) :=
    have : Finite K.OrdTriangle := Subtype.finite
    inferInstance
  let _ : Fintype (∀ t : K.OrdTriangle, DiscClosure.State k l t) := Fintype.ofFinite _
  show S.labelComponent k Y l z = S.labelComponent k Y l z'
  refine Eq.trans (LinearMap.congr_fun (sum_labelledInsert_labelledExtract k S Y l) _).symm
    (Eq.trans ?_ (LinearMap.congr_fun (sum_labelledInsert_labelledExtract k S Y l) _))
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  exact Finset.sum_congr rfl fun σ _ => congrArg (S.labelledInsert k Y l σ) (h ⟨l, σ⟩)

/-- Maps into a state space with the same coordinates at all labelled states are equal. -/
theorem ext_extractAt {M : Type*} [AddCommGroup M] [Module k M] {F G : M →ₗ[k] S.space k Y}
    (h : ∀ x : LabelledState k C K, extractAt k S Y x ∘ₗ F = extractAt k S Y x ∘ₗ G) : F = G :=
  LinearMap.ext fun a => eq_of_extractAt_eq k S Y fun x => LinearMap.congr_fun (h x) a

end Surface

section Transfer

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  (S : DiscClosure K P v) (S' : DiscClosure K' P' v')
  {M : PreAbstractSimplicialComplex (Fin m)} {q : Fin n → Fin m} {q' : Fin n' → Fin m}
  (hq : StrictMono q) (hq' : StrictMono q') (hK : ∀ s ∈ K.faces, s.image q ∈ M.faces)
  (hK' : ∀ s ∈ K'.faces, s.image q' ∈ M.faces) (Y : ι → Center C)

/-- The composite of a vector, a change of discs and a coordinate depends only on the two
labelled states. -/
theorem insertAt_comp_extractAt_congr {x x₁ : LabelledState k C K} {y y₁ : LabelledState k C K'}
    (hx : x = x₁) (hy : y = y₁) (h : ∀ j, S.discSides Y x.1 j = S'.discSides Y y.1 j)
    (h₁ : ∀ j, S.discSides Y x₁.1 j = S'.discSides Y y₁.1 j) :
    insertAt k S' Y y ∘ₗ discTransport k h ∘ₗ extractAt k S Y x =
      insertAt k S' Y y₁ ∘ₗ discTransport k h₁ ∘ₗ extractAt k S Y x₁ := by
  subst hx hy
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] in
/-- Discs with the same sides in the complex have the same words. -/
theorem discSides_mapEdge_eq (hsides : ∀ j : ι,
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
        (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map fun d => (q' d.1.1, q' d.1.2))
    (ℓ : M.OrdEdge → SimpleClass C) (j : ι) :
    S.discSides Y (ℓ ∘ mapEdge q hq hK) j = S'.discSides Y (ℓ ∘ mapEdge q' hq' hK') j := by
  let X : M.OrdEdge → C := fun e => (ℓ e).out
  refine congrArg (StringNet.discWord (some (Y j))) ?_
  show listObj (StringNet.leg S.toMap S.orientation (X ∘ mapEdge q hq hK))
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))) =
    listObj (StringNet.leg S'.toMap S'.orientation (X ∘ mapEdge q' hq' hK'))
      (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j)))
  rw [funext (leg_eq_pairColour S q hq hK X), funext (leg_eq_pairColour S' q' hq' hK' X)]
  exact (listObj_map (pairColour X) (fun d : K.Dart => (q d.1.1, q d.1.2)) _).trans
    ((congrArg _ (hsides j)).trans
      (listObj_map (pairColour X) (fun d : K'.Dart => (q' d.1.1, q' d.1.2)) _).symm)

variable (hd : ∀ (ℓ : M.OrdEdge → SimpleClass C) (j : ι),
  S.discSides Y (ℓ ∘ mapEdge q hq hK) j = S'.discSides Y (ℓ ∘ mapEdge q' hq' hK') j)

/-- The map of a labelled state of a complex between the state spaces of two surfaces in it. -/
def transfer (z : LabelledState k C M) : S.space k Y →ₗ[k] S'.space k Y :=
  insertAt k S' Y (z.restrict q' hq' hK' k) ∘ₗ
    discTransport k (a := S.discSides Y (z.restrict q hq hK k).1)
      (b := S'.discSides Y (z.restrict q' hq' hK' k).1) (hd z.1) ∘ₗ
    extractAt k S Y (z.restrict q hq hK k)

/-- The map of a labelled state on the vector of its restriction to the first surface. -/
theorem transfer_comp_insertAt (z : LabelledState k C M) {x : LabelledState k C K}
    (hx : x = z.restrict q hq hK k) :
    transfer k S S' hq hq' hK hK' Y hd z ∘ₗ insertAt k S Y x =
      insertAt k S' Y (z.restrict q' hq' hK' k) ∘ₗ discTransport k (a := S.discSides Y x.1)
        (b := S'.discSides Y (z.restrict q' hq' hK' k).1)
        (fun j => (S.discSides_congr Y (congrArg Sigma.fst hx) j).trans (hd z.1 j)) := by
  subst hx
  rw [transfer, LinearMap.comp_assoc, LinearMap.comp_assoc, extractAt_comp_insertAt k S Y rfl]
  exact congrArg (insertAt k S' Y (z.restrict q' hq' hK' k) ∘ₗ ·) (discTransport_comp k _ _)

/-- The map of a labelled state kills the vectors of other labelled states. -/
theorem transfer_comp_insertAt_of_ne (z : LabelledState k C M) {x : LabelledState k C K}
    (hx : x ≠ z.restrict q hq hK k) :
    transfer k S S' hq hq' hK hK' Y hd z ∘ₗ insertAt k S Y x = 0 := by
  rw [transfer, LinearMap.comp_assoc, LinearMap.comp_assoc,
    extractAt_comp_insertAt_of_ne k S Y hx]
  simp

end Transfer

end TuraevViro.Excision
