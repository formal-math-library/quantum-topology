/-
Products with the fundamental class of the interval in ordinary cohomology.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Mathlib.Topology.UnitInterval

/-!
# The cylinder and its products

For a space `X` the pair `(X × [0, 1], X × {0, 1})` is the cylinder with its two ends.  In a
cohomology theory the classes of degree `n` on `X`, put on the upper end, are carried isomorphically
to the classes of degree `n + 1` of this pair by the connecting homomorphism.  In an ordinary theory
with cup products this isomorphism is, up to the sign of the degree, the product with one class of
degree `1`, the fundamental class of the interval.

## Main results

* `OrdinaryCohomologyWithCup.Cylinder.pair X`: the cylinder with its two ends.
* `OrdinaryCohomologyWithCup.Cylinder.bijective_step`: the isomorphism.
* `OrdinaryCohomologyWithCup.Cylinder.relCup_step`: it is the product with a class.
-/

open CategoryTheory Opposite TopPair Topology

namespace OrdinaryCohomologyWithCup.Cylinder

/-! ### The spaces -/

section Spaces

variable (X : TopCat.{0})

/-- Two copies of `X`, as the product with the two truth values. -/
def twoCopies : (Σ _ : Bool, X) ≃ₜ X × Bool where
  toFun p := (p.2, p.1)
  invFun q := ⟨q.2, q.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_sigma fun b => ?_
    change Continuous fun x : X => (x, b)
    fun_prop
  continuous_invFun := continuous_prod_of_discrete_right.2 fun b => by
    change Continuous fun x : X => (⟨b, x⟩ : Σ _ : Bool, X)
    exact continuous_sigmaMk (σ := fun _ : Bool => X) (i := b)

/-- The lower end `0` and the upper end `1` of the interval. -/
def endPoint (b : Bool) : unitInterval := if b then 1 else 0

/-- The two ends form a discrete closed part of the interval. -/
theorem isEmbedding_endPoint : IsEmbedding endPoint :=
  IsClosedEmbedding.isEmbedding <| IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology (fun b c h => by cases b <;> cases c <;> simp_all [endPoint])
    fun s _ => (Set.toFinite _).isClosed

/-- The inclusion of the two ends into the cylinder `X × [0, 1]`. -/
def ends : TopCat.of (Σ _ : Bool, X) ⟶ TopCat.of (X × unitInterval) :=
  TopCat.ofHom ⟨fun p => (p.2, endPoint p.1), by
    refine continuous_sigma fun b => ?_
    change Continuous fun x : X => (x, endPoint b)
    fun_prop⟩

/-- The two ends are embedded. -/
theorem isEmbedding_ends : IsEmbedding (ends X) := by
  have h := (IsEmbedding.id.prodMap isEmbedding_endPoint).comp (twoCopies X).isEmbedding
  exact h

/-- The cylinder `X × [0, 1]` with its two ends. -/
def pair : TopPair.{0} :=
  TopPair.of (ends X) (isEmbedding_ends X)

/-- The projection of the cylinder onto `X`. -/
def proj : TopCat.of (X × unitInterval) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The inclusion of one end. -/
def endIncl (b : Bool) : X ⟶ TopCat.of (X × unitInterval) :=
  TopCat.ofHom ⟨fun x => (x, endPoint b), by fun_prop⟩

/-- The inclusion of the two ends is that of one end on each copy. -/
theorem sigmaι_ends (b : Bool) :
    TopCat.sigmaι.{0, 0} (fun _ : Bool => X) b ≫ ends X = endIncl X b := by
  ext x <;> rfl

/-- The projection is the identity on each end. -/
theorem endIncl_proj (b : Bool) : endIncl X b ≫ proj X = 𝟙 X := by
  ext x; rfl

/-- The contraction of the cylinder to one of its ends. -/
def contraction : ∀ b : Bool, ContinuousMap.Homotopy (ContinuousMap.id (X × unitInterval))
    (⟨fun p => (p.1, endPoint b), by fun_prop⟩ : C(X × unitInterval, X × unitInterval))
  | false =>
    { toFun := fun q => (q.2.1, unitInterval.symm q.1 * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [endPoint] }
  | true =>
    { toFun := fun q =>
        (q.2.1, unitInterval.symm (unitInterval.symm q.1 * unitInterval.symm q.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [endPoint] }

end Spaces

/-! ### The connecting homomorphism -/

variable {X : TopCat.{0}} (E : CohomologyTheory.{0})

/-- The map of absolute groups induced by a map of spaces. -/
def absMap (n : ℤ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (E.A n).obj (op (incl.obj Y)) →+ (E.A n).obj (op (incl.obj X)) :=
  ((E.A n).map (incl.map f).op).hom

/-- Induced maps of composites. -/
theorem absMap_comp (n : ℤ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : (E.A n).obj (op (incl.obj Z))) :
    absMap E n (f ≫ g) a = absMap E n f (absMap E n g a) := by
  unfold absMap
  rw [Functor.map_comp, op_comp, Functor.map_comp]
  rfl

/-- Induced maps of identities. -/
theorem absMap_id (n : ℤ) {X : TopCat.{0}} (a : (E.A n).obj (op (incl.obj X))) :
    absMap E n (𝟙 X) a = a := by
  unfold absMap
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A class of the cylinder is determined by its restriction to one end. -/
theorem absMap_proj_endIncl (n : ℤ) (b : Bool)
    (a : (E.A n).obj (op (incl.obj (TopCat.of (X × unitInterval))))) :
    absMap E n (proj X) (absMap E n (endIncl X b) a) = a := by
  rw [← absMap_comp]
  have hom : TopPair.Homotopic (incl.map (𝟙 (TopCat.of (X × unitInterval))))
      (incl.map (proj X ≫ endIncl X b)) :=
    ⟨{ fst := contraction X b
       snd := ContinuousMap.Homotopy.refl _
       w := by ext q; exact PEmpty.elim q.1 }⟩
  have e := E.homotopy n hom
  calc _ = absMap E n (𝟙 _) a := by unfold absMap; rw [e]
    _ = a := absMap_id E n a

/-- The restriction to an end of a class that comes from `X`. -/
theorem absMap_endIncl_proj (n : ℤ) (b : Bool) (a : (E.A n).obj (op (incl.obj X))) :
    absMap E n (endIncl X b) (absMap E n (proj X) a) = a := by
  rw [← absMap_comp, endIncl_proj, absMap_id]

/-- The class on two copies of `X` with given restrictions to them. -/
noncomputable def pairClass (n : ℤ) (a : Bool → (E.A n).obj (op (incl.obj X))) :
    (E.A n).obj (op (incl.obj (TopCat.of (Σ _ : Bool, X)))) :=
  (Equiv.ofBijective _ (E.additive n Bool fun _ => X)).symm a

/-- A class on two copies of `X` is given by its two restrictions. -/
theorem eq_pairClass (n : ℤ) (c : (E.A n).obj (op (incl.obj (TopCat.of (Σ _ : Bool, X))))) :
    c = pairClass E n fun b => absMap E n (TopCat.sigmaι.{0, 0} (fun _ : Bool => X) b) c :=
  ((Equiv.ofBijective _ (E.additive n Bool fun _ => X)).symm_apply_apply c).symm

/-- The restrictions of the class with given restrictions. -/
theorem absMap_pairClass (n : ℤ) (a : Bool → (E.A n).obj (op (incl.obj X))) (b : Bool) :
    absMap E n (TopCat.sigmaι.{0, 0} (fun _ : Bool => X) b) (pairClass E n a) = a b :=
  congrFun ((Equiv.ofBijective _ (E.additive n Bool fun _ => X)).apply_symm_apply a) b

/-- The class with given restrictions is additive in them. -/
theorem pairClass_sub (n : ℤ) (a a' : Bool → (E.A n).obj (op (incl.obj X))) :
    pairClass E n (a - a') = pairClass E n a - pairClass E n a' := by
  rw [eq_pairClass E n (pairClass E n a - pairClass E n a')]
  congr 1
  funext b
  rw [map_sub, absMap_pairClass, absMap_pairClass]
  rfl

/-- A class that comes from `X` has equal restrictions to the two ends. -/
theorem absMap_ends_proj (n : ℤ) (a : (E.A n).obj (op (incl.obj X))) :
    absMap E n (ends X) (absMap E n (proj X) a) = pairClass E n fun _ => a := by
  rw [eq_pairClass E n (absMap E n (ends X) (absMap E n (proj X) a))]
  congr 1
  funext b
  rw [← absMap_comp, sigmaι_ends, absMap_endIncl_proj]

/-- The connecting homomorphism of the cylinder on the class that is `a` on the upper end and `0` on
the lower one. -/
noncomputable def step (n : ℤ) (a : (E.A n).obj (op (incl.obj X))) :
    (E.A (n + 1)).obj (op (pair X)) :=
  ((E.δ n).app (op (pair X))).hom (pairClass E n fun b => if b then a else 0)

/-- The class `0` goes to `0`. -/
theorem step_zero (n : ℤ) : step (X := X) E n 0 = 0 := by
  have h := pairClass_sub (X := X) E n 0 0
  rw [sub_self, sub_self] at h
  unfold step
  simp only [ite_self]
  exact (congrArg _ h).trans (map_zero _)

/-- The classes of degree `n` on `X` correspond to those of degree `n + 1` on the cylinder relative
to its ends. -/
theorem bijective_step (n : ℤ) : Function.Bijective (step (X := X) E n) := by
  constructor
  · intro a a' h
    have h0 : ((E.δ n).app (op (pair X))).hom
        (pairClass E n ((fun b => if b then a else 0) - fun b => if b then a' else 0)) = 0 := by
      rw [pairClass_sub]
      exact (map_sub _ _ _).trans (sub_eq_zero.2 h)
    obtain ⟨z, hz⟩ := (E.exact_mid n (pair X) _).1 h0
    have hz' : absMap E n (ends X) z = pairClass E n
        ((fun b => if b then a else 0) - fun b => if b then a' else 0) := hz
    rw [← absMap_proj_endIncl E n false z, absMap_ends_proj] at hz'
    have e := (Equiv.ofBijective _ (E.additive n Bool fun _ => X)).symm.injective hz'
    have e₀ := congrFun e false
    have e₁ := congrFun e true
    simp only [Pi.sub_apply, if_true, Bool.false_eq_true, if_false, sub_self] at e₀ e₁
    exact sub_eq_zero.1 (e₁.symm.trans e₀)
  · intro c
    let w : (E.A (n + 1)).obj (op (incl.obj (TopCat.of (X × unitInterval)))) :=
      ((E.A (n + 1)).map (j (pair X)).op).hom c
    have h1 : absMap E (n + 1) (ends X) w = 0 := (E.exact_left (n + 1) (pair X) w).2 ⟨c, rfl⟩
    have h2 : w = 0 := by
      have h := congrArg (absMap E (n + 1) (TopCat.sigmaι.{0, 0} (fun _ : Bool => X) false)) h1
      rw [← absMap_comp, sigmaι_ends, map_zero] at h
      rw [← absMap_proj_endIncl E (n + 1) false w, h, map_zero]
    obtain ⟨d, hd⟩ := (E.exact_right n (pair X) c).1 h2
    let f : Bool → (E.A n).obj (op (incl.obj X)) := fun b =>
      absMap E n (TopCat.sigmaι.{0, 0} (fun _ : Bool => X) b) d
    have hd' : d = pairClass E n f := eq_pairClass E n d
    refine ⟨f true - f false, ?_⟩
    have e : (fun b : Bool => if b then f true - f false else 0) = f - fun _ => f false := by
      funext b
      cases b <;> simp
    have h4 : ((E.δ n).app (op (pair X))).hom (pairClass E n fun _ => f false) = 0 := by
      rw [← absMap_ends_proj]
      exact (E.exact_mid n (pair X) _).2 ⟨_, rfl⟩
    unfold step
    rw [e, pairClass_sub]
    refine (map_sub _ _ _).trans ?_
    rw [h4, ← hd']
    exact (sub_zero _).trans hd

/-! ### The product with the fundamental class of the interval -/

variable {M : Type} [AddCommGroup M] (T : OrdinaryCohomologyWithCup.{0} M)

/-- On two copies of `X` the product with the class that is `0` on the first copy and `1` on the
second kills the first component. -/
theorem mul_pairClass_one (k : ℤ) (h : k + 0 = k) (x : (incl.op ⋙ T.A k).obj (op X)) :
    T.mul (TopCat.of (Σ _ : Bool, X)) h (pairClass T.toCohomologyTheory k fun _ => x)
        (pairClass T.toCohomologyTheory 0 fun b => if b then T.one X else 0) =
      pairClass T.toCohomologyTheory k fun b => if b then x else 0 := by
  rw [eq_pairClass T.toCohomologyTheory k (T.mul _ h _ _)]
  congr 1
  funext b
  refine (T.map_mul (TopCat.sigmaι.{0, 0} (fun _ : Bool => X) b) h _ _).trans ?_
  have e₁ := absMap_pairClass T.toCohomologyTheory k (fun _ => x) b
  have e₂ := absMap_pairClass T.toCohomologyTheory 0 (fun b => if b then T.one X else 0) b
  refine (congrArg₂ (fun u v => T.mul X h u v) e₁ e₂).trans ?_
  cases b
  · exact map_zero _
  · exact T.mul_one X h x

/-- The product with the fundamental class of the interval is, up to the sign of the degree, the
connecting homomorphism of the cylinder. -/
theorem relCup_step (k : ℤ) (x : (incl.op ⋙ T.A k).obj (op X)) :
    T.relCup (pair X) (by omega) (((incl.op ⋙ T.A k).map (proj X).op).hom x)
        (step T.toCohomologyTheory 0 (T.one X)) =
      (k.negOnePow : ℤ) • step T.toCohomologyTheory k x := by
  refine (T.relCup_δ (pair X) (add_zero k) (by omega) _ _).trans ?_
  congr 1
  unfold step
  congr 1
  refine Eq.trans ?_ (mul_pairClass_one T k (add_zero k) x)
  refine congrArg (fun u => T.mul (TopCat.of (Σ _ : Bool, X)) (add_zero k) u
    (pairClass T.toCohomologyTheory 0 fun b => if b then T.one X else 0)) ?_
  exact absMap_ends_proj T.toCohomologyTheory k x

end OrdinaryCohomologyWithCup.Cylinder
