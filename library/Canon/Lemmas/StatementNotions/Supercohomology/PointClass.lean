import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# A supercohomology class of the point

The value of the Majorana layer on a sphere in the homotopy quotient of the point by fermion parity
tells the class whose Majorana layer is the twist from the zero class.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- Morphisms of the simplex category with the same values are equal. -/
theorem hom_eq {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌} (h : ∀ i, f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- The map of a simplex to an interval that sends the first `k` vertices to the first end. -/
def step (n k : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun i => if i < k then 0 else 1, fun i j h => by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · exact Fin.zero_le _
    · exact (h1 (lt_of_le_of_lt h ‹_›)).elim
    · rfl⟩

/-- The string of elements of `ℤ/2` with given values at the vertices. -/
def word {n : ℕ} (v : Fin (n + 1) → ZMod 2) : BZTwo.{0}.X _⦋n⦌ where
  obj _ := SingleObj.star _
  map {i j} _ := (ULift.up (Multiplicative.ofAdd (v j - v i)) : Parity.{0})
  map_id i := ULift.ext _ _ (sub_self (v i))
  map_comp {i j k} _ _ := ULift.ext _ _ (sub_add_sub_cancel (v k) (v j) (v i)).symm

theorem word_eq {n : ℕ} {v w : Fin (n + 1) → ZMod 2} (h : ∀ i j, v j - v i = w j - w i) :
    word v = word w := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun k => (ULift.up (Multiplicative.ofAdd k) : Parity.{0})) (h i j)

theorem mulApp_word {n : ℕ} (v w : Fin (n + 1) → ZMod 2) :
    mulApp BZTwo.X (word v) (word w) = word (v + w) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun k => (ULift.up (Multiplicative.ofAdd k) : Parity.{0}))
    (sub_add_sub_comm (v j) (v i) (w j) (w i))

variable {X : Superspace.{0}} [SSet.KanComplex supercohomologySpace.X]

/-- The Majorana layer of an edge of the space of maps on a triangle of a prism. -/
def prism (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) (φ : ⦋2⦌ ⟶ ⦋2⦌)
    (b : ⦋2⦌ ⟶ ⦋1⦌) : ZMod 2 :=
  (id (u.1.app (op ⦋2⦌) b.op ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).map φ.op p)) :
    Supersimplex (Fin 3)).majorana 0 1 2

theorem prism_coboundary (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) (φ : ⦋3⦌ ⟶ ⦋2⦌)
    (b : ⦋3⦌ ⟶ ⦋1⦌) :
    prism u p (SimplexCategory.δ 0 ≫ φ) (SimplexCategory.δ 0 ≫ b) +
      prism u p (SimplexCategory.δ 1 ≫ φ) (SimplexCategory.δ 1 ≫ b) +
      prism u p (SimplexCategory.δ 2 ≫ φ) (SimplexCategory.δ 2 ≫ b) +
      prism u p (SimplexCategory.δ 3 ≫ φ) (SimplexCategory.δ 3 ≫ b) = 0 := by
  let x : Supersimplex (Fin 4) := u.1.app (op ⦋3⦌) b.op
    ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).map φ.op p)
  have h (i : Fin 4) : prism u p (SimplexCategory.δ i ≫ φ) (SimplexCategory.δ i ≫ b) =
      x.majorana (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) := by
    refine congrArg (fun y : Supersimplex (Fin 3) => y.majorana 0 1 2)
      (a₂ := pullback i.succAbove x) ?_
    refine Eq.trans ?_ (ihom_app_map u.1 b.op (SimplexCategory.δ i).op _)
    exact congrArg (u.1.app _ _) (Functor.map_comp_apply
      (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) φ.op (SimplexCategory.δ i).op p)
  rw [h, h, h, h]
  exact x.majorana_coboundary 0 1 2 3

/-- The Majorana layer of an edge of the space of maps on a side of a prism. -/
def side (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌)
    (q : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋1⦌) (k : Fin 2) : ZMod 2 :=
  (id (u.1.app (op ⦋2⦌) (step 2 (k + 1)).op
    ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).σ k q)) :
      Supersimplex (Fin 3)).majorana 0 1 2

theorem prism_side (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) (i : Fin 3) (k : Fin 2) :
    prism u p (SimplexCategory.σ k ≫ SimplexCategory.δ i) (step 2 (k + 1)) =
      side u ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).δ i p) k :=
  congrArg (fun q => (id (u.1.app (op ⦋2⦌) (step 2 (k + 1)).op q) :
    Supersimplex (Fin 3)).majorana 0 1 2)
    (Functor.map_comp_apply (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X)
      (SimplexCategory.δ i).op (SimplexCategory.σ k).op p)

/-- The sum of the Majorana layers on the boundary of a prism vanishes. -/
theorem prism_sum (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) :
    prism u p (𝟙 _) (step 2 3) + prism u p (𝟙 _) (step 2 0) + ∑ i : Fin 3, ∑ k : Fin 2,
      side u ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).δ i p) k = 0 := by
  have h0 := prism_coboundary u p (SimplexCategory.σ 2) (step 3 3)
  have h1 := prism_coboundary u p (SimplexCategory.σ 1) (step 3 2)
  have h2 := prism_coboundary u p (SimplexCategory.σ 0) (step 3 1)
  have e (i : Fin 4) (j : Fin 3) (k : ℕ) (φ : ⦋2⦌ ⟶ ⦋2⦌) (l : ℕ)
      (hφ : ∀ a, (SimplexCategory.δ i ≫ SimplexCategory.σ j).toOrderHom a = φ.toOrderHom a)
      (hb : ∀ a, (SimplexCategory.δ i ≫ step 3 k).toOrderHom a = (step 2 l).toOrderHom a) :
      prism u p (SimplexCategory.δ i ≫ SimplexCategory.σ j) (SimplexCategory.δ i ≫ step 3 k) =
        prism u p φ (step 2 l) := by
    rw [hom_eq hφ, hom_eq hb]
  rw [e 0 2 3 (SimplexCategory.σ 1 ≫ SimplexCategory.δ 0) 2 (by decide) (by decide),
    e 1 2 3 (SimplexCategory.σ 1 ≫ SimplexCategory.δ 1) 2 (by decide) (by decide),
    e 2 2 3 (𝟙 _) 2 (by decide) (by decide), e 3 2 3 (𝟙 _) 3 (by decide) (by decide)] at h0
  rw [e 0 1 2 (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) 1 (by decide) (by decide),
    e 1 1 2 (𝟙 _) 1 (by decide) (by decide), e 2 1 2 (𝟙 _) 2 (by decide) (by decide),
    e 3 1 2 (SimplexCategory.σ 1 ≫ SimplexCategory.δ 2) 2 (by decide) (by decide)] at h1
  rw [e 0 0 1 (𝟙 _) 0 (by decide) (by decide), e 1 0 1 (𝟙 _) 1 (by decide) (by decide),
    e 2 0 1 (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) 1 (by decide) (by decide),
    e 3 0 1 (SimplexCategory.σ 0 ≫ SimplexCategory.δ 2) 1 (by decide) (by decide)] at h2
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, ← prism_side, Fin.val_zero, Fin.val_one,
    zero_add, Nat.reduceAdd]
  have h3 : (2 : ZMod 2) = 0 := rfl
  linear_combination h0 + h1 + h2 -
    (prism u p (𝟙 _) (step 2 1) + prism u p (𝟙 _) (step 2 2)) * h3

/-- The sides over edges that fermion parity carries to one another agree. -/
theorem side_smul (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌) (z : BZTwo.{0}.X _⦋1⦌)
    (q : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋1⦌) (k : Fin 2) :
    side u (fun i => mulApp BZTwo.X z (q.1 i), smulApp BZTwo.X X.X z q.2) k = side u q k := by
  let _ := tensorModObj BZTwo.{0}.X (homotopyFixedPoints.universalSpace BZTwo.{0}.X) X.X
  have h := map_smulApp BZTwo.{0}.X (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X)
    (SimplexCategory.σ k).op z q
  exact (congrArg (fun y : Supersimplex (Fin 3) => y.majorana 0 1 2)
    ((congrArg (u.1.app _ (step 2 (k + 1)).op) h).trans (u.2 _ _ _ _))).trans rfl

/-- The Majorana layers of homotopic maps on a triangle differ by the sides over its edges. -/
theorem majorana_edge {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌} (e : SSet.Edge f g)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) :
    (value f p).majorana 0 1 2 + (value g p).majorana 0 1 2 + ∑ i : Fin 3, ∑ k : Fin 2,
      side e.edge ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).δ i p) k = 0 := by
  have h {f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌} (i : Fin 2) (k : ℕ)
      (hf : (Superspace.mapSpace X supercohomologySpace).δ i e.edge = f)
      (hk : ∀ a, (⦋2⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ i).toOrderHom a = (step 2 k).toOrderHom a) :
      (value f p).majorana 0 1 2 = prism e.edge p (𝟙 _) (step 2 k) := by
    subst hf
    refine congrArg (fun y : Supersimplex (Fin 3) => y.majorana 0 1 2) ?_
    exact congrArg₂ (fun b q => e.edge.1.app (op ⦋2⦌) b q) (congrArg Quiver.Hom.op (hom_eq hk))
      (Functor.map_id_apply (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _ p).symm
  rw [h 1 3 e.src_eq (by decide), h 0 0 e.tgt_eq (by decide)]
  exact prism_sum e.edge p

/-- A triangle of the product of a superspace with the universal space. -/
def triangleOver (x : X.X _⦋2⦌) (v : Fin 3 → Fin 3 → ZMod 2) :
    (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌ :=
  (fun i => word (v i), x)

/-- The Majorana layer of a map on a sphere that consists of two triangles. -/
def sphereValue (x : X.X _⦋2⦌) (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) : ZMod 2 :=
  (value f (triangleOver x ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]])).majorana 0 1 2 +
    (value f (triangleOver x 0)).majorana 0 1 2

/-- The value on the sphere does not change under homotopies if there is only one edge. -/
theorem sphereValue_eq (hX : Subsingleton (X.X _⦋1⦌)) (x : X.X _⦋2⦌)
    {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌} (e : SSet.Edge f g) :
    sphereValue x f = sphereValue x g := by
  have h1 := majorana_edge e (triangleOver x ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]])
  have h2 := majorana_edge e (triangleOver x 0)
  let q : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋1⦌ :=
    (fun _ => word 0, X.X.δ 0 x)
  have h3 (v : Fin 3 → Fin 3 → ZMod 2) (i : Fin 3) (z : Fin 2 → ZMod 2)
      (h : ∀ j k l, v (i.succAbove j) (i.succAbove l) - v (i.succAbove j) (i.succAbove k) =
        z l - z k) (k : Fin 2) :
      side e.edge ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).δ i
        (triangleOver x v)) k = side e.edge q k := by
    refine Eq.trans ?_ (side_smul e.edge (word z) q k)
    refine congrArg (side e.edge · k) (Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _))
    refine Eq.trans ?_ (mulApp_word z 0).symm
    exact word_eq (v := v (i.succAbove j) ∘ i.succAbove) fun a b => (h j a b).trans (by simp)
  simp only [Fin.sum_univ_three] at h1 h2
  simp only [h3 ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]] 0 0 (by decide),
    h3 ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]] 1 ![0, 1] (by decide),
    h3 ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]] 2 0 (by decide)] at h1
  simp only [h3 0 _ 0 (by simp)] at h2
  have h4 : (2 : ZMod 2) = 0 := rfl
  refine CharTwo.add_eq_zero.1 ?_
  unfold sphereValue
  linear_combination h1 + h2 - 3 * (∑ k, side e.edge q k) * h4

/-- The value on the sphere of a stack is the sum of the values. -/
theorem sphereValue_stack (x : X.X _⦋2⦌) {f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (H : ∀ c b p, IsStack (f.1.app c b p) (g.1.app c b p) (h.1.app c b p)) :
    sphereValue x h = sphereValue x f + sphereValue x g := by
  have h1 (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋2⦌) :
      (value h p).majorana 0 1 2 = (value f p).majorana 0 1 2 + (value g p).majorana 0 1 2 :=
    (H _ _ p).2.2.1 0 1 2
  rw [sphereValue, h1, h1, add_add_add_comm]
  rfl

/-- The class whose Majorana layer is the twist has the value one on the sphere. -/
theorem sphereValue_twistMap (x : X.X _⦋2⦌) : sphereValue x (twistMap X) = 1 := by
  have h (v : Fin 3 → Fin 3 → ZMod 2) :
      (value (twistMap X) (triangleOver x v)).majorana 0 1 2 = v 0 1 + v 0 2 + v 1 1 + v 1 2 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    change (v 1 1 - v 1 0 + (v 1 2 - v 1 0)) + (v 0 0 - v 0 0 + (v 0 2 - v 0 0)) +
      (v 0 0 - v 0 0 + (v 0 1 - v 0 0)) = _
    linear_combination -(v 1 0 + v 0 0) * h2
  rw [sphereValue, h, h]
  decide

/-- The class whose Majorana layer is the twist is not the zero class if there is only one edge. -/
theorem mk_twistMap_ne (hX : Subsingleton (X.X _⦋1⦌)) (x : X.X _⦋2⦌) :
    SSet.π₀.mk (twistMap X) ≠ SSet.π₀.mk (zeroMap X) := fun h => by
  have h1 := congrArg (SSet.π₀.lift (sphereValue x) fun _ _ e => sphereValue_eq hX x e) h
  exact one_ne_zero ((sphereValue_twistMap x).symm.trans h1)

end StatementNotions
