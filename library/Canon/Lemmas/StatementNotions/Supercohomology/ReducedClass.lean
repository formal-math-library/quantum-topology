import Canon.Lemmas.StatementNotions.Supercohomology.Anomaly
import Canon.StatementNotions.Supercohomology

/-!
# Reduced classes of equivariant supercohomology

A reduced class of a superspace `X` is given by a pair `(α, β)`.  The anomaly `α` is a cocycle of
degree five of the point, and `β` is a cochain of degree four on `X` whose coboundary is the
pullback of `α`.  The pairs whose anomaly consists of phases form an abelian group up to homotopy,
with the sum given by stacks.  Those without an anomaly are the supercohomology classes of `X`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat StatementNotions
open StatementNotions.Supercocycle StatementNotions.Supersimplex StatementNotions.BitExpr

namespace AdditionalLemmas

namespace Supercochain

variable {ι : Type} {γ γ' : ι → ι → ZMod 2} (h : twist γ = twist γ')

include h

theorem stack_congr (x y : Supercochain ι) : stack γ x y = stack γ' x y := by
  rw [stack, h, stack]

theorem inverse_congr (x : Supercochain ι) : inverse γ x = inverse γ' x := by
  rw [inverse, h, inverse]

theorem gauge_congr (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8) (x : Supercochain ι) :
    gauge γ k F x = gauge γ' k F x := by
  rw [gauge, h, gauge]

end Supercochain

/-- The product of a superspace with the universal space, on which `Bℤ/2` acts freely. -/
abbrev borel (X : Superspace.{0}) : SSet.{0} :=
  homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X

/-- The diagonal action of `Bℤ/2` on the simplices of the product. -/
def borelSmul {X : Superspace.{0}} {c : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj c)
    (p : (borel X).obj c) : (borel X).obj c :=
  (fun i => mulApp BZTwo.X z (p.1 i), smulApp BZTwo.X X.X z p.2)

/-- The tautological trivialisation of the twist is natural. -/
theorem universalParity_map {X : Superspace.{0}} {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (p : (borel X).obj c) : universalParity ((borel X).map θ p).1 = fun i j =>
      universalParity p.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) := by
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  exact funext fun i => funext fun j =>
    (congrArg₂ (· + ·) (potential_map θ _ i) (potential_map θ _ j)).trans (h _ _ _)

/-- Fermion parity translates the tautological trivialisation of the twist. -/
theorem universalParity_smul {X : Superspace.{0}} {c : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj c)
    (p : (borel X).obj c) : universalParity (borelSmul z p).1 = fun i j =>
      universalParity p.1 i j + (potential z i + potential z j) := by
  have h (u v w k : ZMod 2) : u + v + (w + k) = v + k + (u + w) := by ring
  exact funext fun i => funext fun j =>
    (congrArg₂ (· + ·) (potential_mulApp z _ i) (potential_mulApp z _ j)).trans (h _ _ _ _)

/-- Fermion parity keeps the twist. -/
theorem twist_universalParity_smul {X : Superspace.{0}} {c : SimplexCategoryᵒᵖ}
    (z : BZTwo.{0}.X.obj c) (p : (borel X).obj c) :
    twist (universalParity (borelSmul z p).1) = twist (universalParity p.1) := by
  rw [universalParity_smul, twist_add]

/-- The cochains of degree five on the point that consist of phases: functions on the simplices of
the universal space. -/
abbrev PointPhase : Type := ∀ c : SimplexCategoryᵒᵖ,
  (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj c → (Fin 6 → Fin (c.unop.len + 1)) → ℂˣ

/-- A pair of an anomaly `α` and a cochain `β` on a superspace `X` whose coboundary is the pullback
of `α`.  The cochain depends on a simplex of dimension `n`.  A cochain on `X` is an invariant cochain
on the product of `X` with the universal space.  Unless `X` is empty, the anomaly is natural and
invariant as well, as the coboundary of `β`. -/
@[ext]
structure ReducedPair (X : Superspace.{0}) (n : SimplexCategoryᵒᵖ) where
  /-- The anomaly `α`, a cochain on the point. -/
  anomaly : PointPhase
  /-- The cochain `β` on `X`. -/
  cochain (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : (borel X).obj c) :
    Supercochain (Fin (c.unop.len + 1))
  /-- The cochain is natural. -/
  cochain_map {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (b : n ⟶ c) (p : (borel X).obj c) :
    cochain d (b ≫ θ) ((borel X).map θ p) = (cochain c b p).pullback θ.unop.toOrderHom
  /-- The cochain is invariant. -/
  cochain_smul {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (z : BZTwo.{0}.X.obj c) (p : (borel X).obj c) :
    cochain c b (borelSmul z p) = cochain c b p
  /-- The lower layers satisfy the laws of a cocycle. -/
  isLawful {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (p : (borel X).obj c) :
    (cochain c b p).IsLawful (universalParity p.1)
  /-- The coboundary is the anomaly. -/
  coboundary {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (p : (borel X).obj c) (v) :
    (cochain c b p).coboundary (universalParity p.1) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) =
      anomaly c p.1 v

/-- The space of pairs of an anomaly and a cochain on a superspace.  The anomaly is constant on its
simplices. -/
def reducedSpace (X : Superspace.{0}) : SSet.{0} where
  obj := ReducedPair X
  map τ := ↾fun x =>
    { anomaly := x.anomaly
      cochain := fun c b p => x.cochain c (τ ≫ b) p
      cochain_map := fun θ b p =>
        (congrArg (fun b => x.cochain _ b _) (Category.assoc τ b θ).symm).trans
          (x.cochain_map θ _ p)
      cochain_smul := fun b z p => x.cochain_smul _ z p
      isLawful := fun b p => x.isLawful _ p
      coboundary := fun b p v => x.coboundary _ p v }
  map_id n := by
    ext x : 3
    exact ReducedPair.ext rfl (funext fun c => funext fun b => funext fun p =>
      congrArg (fun b => x.cochain c b p) (Category.id_comp b))
  map_comp τ τ' := by
    ext x : 3
    exact ReducedPair.ext rfl (funext fun c => funext fun b => funext fun p =>
      congrArg (fun b => x.cochain c b p) (Category.assoc τ τ' b))

variable {X : Superspace.{0}}

open Supercochain

namespace ReducedPair

/-- The cochain of a pair on a simplex. -/
def value (x : ReducedPair X (op ⦋0⦌)) {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c) :
    Supercochain (Fin (c.unop.len + 1)) :=
  x.cochain c (c.unop.const ⦋0⦌ 0).op p

variable (x y z : ReducedPair X (op ⦋0⦌))

theorem cochain_eq_value {c : SimplexCategoryᵒᵖ} (b : op ⦋0⦌ ⟶ c) (p : (borel X).obj c) :
    x.cochain c b p = x.value p :=
  congrArg (fun b => x.cochain c b p) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

variable {x y} in
theorem ext_value (h : x.anomaly = y.anomaly)
    (h' : ∀ {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c), x.value p = y.value p) : x = y :=
  ReducedPair.ext h (funext fun _ => funext fun b => funext fun p =>
    (x.cochain_eq_value b p).trans ((h' p).trans (y.cochain_eq_value b p).symm))

theorem value_map {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (p : (borel X).obj c) :
    x.value ((borel X).map θ p) = (x.value p).pullback θ.unop.toOrderHom :=
  (x.cochain_eq_value _ _).symm.trans (x.cochain_map θ _ p)

theorem value_smul {c : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj c) (p : (borel X).obj c) :
    x.value (borelSmul z p) = x.value p :=
  x.cochain_smul _ z p

theorem isLawful_value {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c) :
    (x.value p).IsLawful (universalParity p.1) :=
  x.isLawful _ p

/-- The sum of two pairs, by stacks. -/
noncomputable def add {n : SimplexCategoryᵒᵖ} (x y : ReducedPair X n) : ReducedPair X n where
  anomaly := x.anomaly * y.anomaly
  cochain c b p := stack (universalParity p.1) (x.cochain c b p) (y.cochain c b p)
  cochain_map θ b p := by
    rw [x.cochain_map, y.cochain_map, universalParity_map]
    rfl
  cochain_smul b z p := by
    rw [x.cochain_smul, y.cochain_smul]
    exact stack_congr (twist_universalParity_smul z p) _ _
  isLawful b p := (x.isLawful b p).stack (y.isLawful b p)
  coboundary b p v := by
    rw [coboundary_stack (x.isLawful b p) (y.isLawful b p), x.coboundary, y.coboundary]
    rfl

/-- The zero pair. -/
def zero (X : Superspace.{0}) : ReducedPair X (op ⦋0⦌) where
  anomaly := 1
  cochain _ _ _ := Supercochain.zero _
  cochain_map _ _ _ := rfl
  cochain_smul _ _ _ := rfl
  isLawful _ p := isLawful_ofCocycle (zeroWith (universalParity p.1))
  coboundary _ p _ := coboundary_ofCocycle (zeroWith (universalParity p.1)) _ _ _ _ _ _

/-- The inverse of a pair. -/
noncomputable def neg : ReducedPair X (op ⦋0⦌) where
  anomaly := x.anomaly⁻¹
  cochain c b p := inverse (universalParity p.1) (x.cochain c b p)
  cochain_map θ b p := by
    rw [x.cochain_map, universalParity_map]
    rfl
  cochain_smul b z p := by
    rw [x.cochain_smul]
    exact inverse_congr (twist_universalParity_smul z p) _
  isLawful b p := (x.isLawful b p).inverse
  coboundary b p v := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← x.coboundary b p, ← coboundary_stack (x.isLawful b p) (x.isLawful b p).inverse,
      stack_inverse (x.isLawful b p)]
    exact coboundary_ofCocycle (zeroWith (universalParity p.1)) _ _ _ _ _ _

variable {x y} in
/-- A homotopy of pairs with the same anomaly. -/
theorem mk_eq_mk (hxy : x.anomaly = y.anomaly)
    (H : ∀ {c : SimplexCategoryᵒᵖ}, (Fin (c.unop.len + 1) → ZMod 2) → (borel X).obj c →
      Supercochain (Fin (c.unop.len + 1)))
    (map : ∀ {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (w : Fin (c.unop.len + 1) → ZMod 2)
      (p : (borel X).obj c),
      H (w ∘ θ.unop.toOrderHom) ((borel X).map θ p) = (H w p).pullback θ.unop.toOrderHom)
    (smul : ∀ {c : SimplexCategoryᵒᵖ} (w : Fin (c.unop.len + 1) → ZMod 2) (z : BZTwo.{0}.X.obj c)
      (p : (borel X).obj c), H w (borelSmul z p) = H w p)
    (isLawful : ∀ {c : SimplexCategoryᵒᵖ} (w : Fin (c.unop.len + 1) → ZMod 2)
      (p : (borel X).obj c), (H w p).IsLawful (universalParity p.1))
    (hH : ∀ {c : SimplexCategoryᵒᵖ} (w : Fin (c.unop.len + 1) → ZMod 2) (p : (borel X).obj c),
      (H w p).coboundary (universalParity p.1) = (x.value p).coboundary (universalParity p.1))
    (hx : ∀ {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c), H 0 p = x.value p)
    (hy : ∀ {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c), H 1 p = y.value p) :
    SSet.π₀.mk (X := reducedSpace X) x = SSet.π₀.mk (X := reducedSpace X) y := by
  let e : ReducedPair X (op ⦋1⦌) :=
    { anomaly := x.anomaly
      cochain := fun c b p => H (cut b) p
      cochain_map := fun θ b p => map θ (cut b) p
      cochain_smul := fun b z p => smul _ z p
      isLawful := fun b p => isLawful _ p
      coboundary := fun b p v => by rw [hH, ← x.coboundary _ p v, value] }
  refine SSet.π₀.sound (X := reducedSpace X) ⟨e, ?_, ?_⟩
  · refine ReducedPair.ext rfl (funext fun c => funext fun b => funext fun p => ?_)
    refine Eq.trans ?_ ((hx p).trans (x.cochain_eq_value b p).symm)
    exact congrArg (H · p) (funext fun i => congrArg (fun k : Fin 1 =>
      ((Fin.succAbove (1 : Fin 2) k : ℕ) : ZMod 2)) (Subsingleton.elim (α := Fin 1) _ 0))
  · refine ReducedPair.ext hxy (funext fun c => funext fun b => funext fun p => ?_)
    refine Eq.trans ?_ ((hy p).trans (y.cochain_eq_value b p).symm)
    exact congrArg (H · p) (funext fun i => congrArg (fun k : Fin 1 =>
      ((Fin.succAbove (0 : Fin 2) k : ℕ) : ZMod 2)) (Subsingleton.elim (α := Fin 1) _ 0))

theorem mk_add_comm : SSet.π₀.mk (X := reducedSpace X) (x.add y) =
    SSet.π₀.mk (X := reducedSpace X) (y.add x) := by
  have hs {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c) :=
    (x.isLawful_value p).stack (y.isLawful_value p)
  refine mk_eq_mk (mul_comm x.anomaly y.anomaly) (fun w p => gauge (universalParity p.1)
      (fun i j k => w i * ((x.value p).majorana i j k * (y.value p).majorana i j k))
      (fun i j k l => lift (w i) * commutatorRoot (x.value p).majorana (y.value p).majorana
        (x.value p).fermion (y.value p).fermion i j k l)
      (stack (universalParity p.1) (x.value p) (y.value p)))
    (fun θ w p => ?_) (fun w z p => ?_) (fun w p => (hs p).gauge _ _)
    (fun w p => coboundary_gauge (hs p) _ _) (fun p => ?_) fun p => ?_
  · rw [x.value_map, y.value_map, universalParity_map]
    rfl
  · rw [x.value_smul, y.value_smul, stack_congr (twist_universalParity_smul z p),
      gauge_congr (twist_universalParity_smul z p)]
  · refine Eq.trans (congrArg₂ (gauge _ · · _) ?_ ?_) (gauge_zero (hs p))
    · exact funext fun i => funext fun j => funext fun k => zero_mul _
    · exact funext fun i => funext fun j => funext fun k => funext fun l => zero_mul _
  · refine Eq.trans (congrArg₂ (gauge _ · · _) ?_ ?_)
      (stack_comm (x.isLawful_value p) (y.isLawful_value p)).symm
    · exact funext fun i => funext fun j => funext fun k => one_mul _
    · exact funext fun i => funext fun j => funext fun k => funext fun l => one_mul _

theorem mk_add_assoc : SSet.π₀.mk (X := reducedSpace X) ((x.add y).add z) =
    SSet.π₀.mk (X := reducedSpace X) (x.add (y.add z)) := by
  have hs {c : SimplexCategoryᵒᵖ} (p : (borel X).obj c) :=
    (x.isLawful_value p).stack ((y.isLawful_value p).stack (z.isLawful_value p))
  refine (mk_eq_mk (x := x.add (y.add z)) (y := (x.add y).add z)
    (mul_assoc x.anomaly y.anomaly z.anomaly).symm (fun w p => gauge (universalParity p.1) 0
      (fun i j k l => lift (w i) * associatorRoot (x.value p).majorana (y.value p).majorana
        (z.value p).majorana (x.value p).fermion i j k l)
      (stack (universalParity p.1) (x.value p)
        (stack (universalParity p.1) (y.value p) (z.value p))))
    (fun θ w p => ?_) (fun w s p => ?_) (fun w p => (hs p).gauge _ _)
    (fun w p => coboundary_gauge (hs p) _ _) (fun p => ?_) fun p => ?_).symm
  · rw [x.value_map, y.value_map, z.value_map, universalParity_map]
    rfl
  · rw [x.value_smul, y.value_smul, z.value_smul, stack_congr (twist_universalParity_smul s p),
      stack_congr (twist_universalParity_smul s p), gauge_congr (twist_universalParity_smul s p)]
  · refine Eq.trans (congrArg (gauge _ 0 · _) ?_) (gauge_zero (hs p))
    exact funext fun i => funext fun j => funext fun k => funext fun l => zero_mul _
  · refine Eq.trans (congrArg (gauge _ 0 · _) ?_) (stack_assoc (x.isLawful_value p)
      (y.isLawful_value p) (z.isLawful_value p)).symm
    exact funext fun i => funext fun j => funext fun k => funext fun l => one_mul _

theorem add_zero : x.add (zero X) = x :=
  ext_value (mul_one x.anomaly) fun p => stack_zero (x.isLawful_value p)

theorem add_neg : x.add x.neg = zero X :=
  ext_value (mul_inv_cancel x.anomaly) fun p => stack_inverse (x.isLawful_value p)

end ReducedPair

theorem map_reducedAdd {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x y : (reducedSpace X).obj m) :
    (reducedSpace X).map θ (ReducedPair.add x y) =
      ReducedPair.add ((reducedSpace X).map θ x) ((reducedSpace X).map θ y) := rfl

/-- The sum of two edges of the space of pairs. -/
noncomputable def reducedEdgeAdd {x x' y y' : (reducedSpace X) _⦋0⦌} (u : SSet.Edge x x')
    (v : SSet.Edge y y') :
    SSet.Edge (X := reducedSpace X) (ReducedPair.add x y) (ReducedPair.add x' y') where
  edge := ReducedPair.add u.edge v.edge
  src_eq := (map_reducedAdd _ _ _).trans (congrArg₂ ReducedPair.add u.src_eq v.src_eq)
  tgt_eq := (map_reducedAdd _ _ _).trans (congrArg₂ ReducedPair.add u.tgt_eq v.tgt_eq)

/-- The sum of two homotopy classes of pairs. -/
noncomputable def reducedSum (a b : SSet.π₀ (reducedSpace X)) : SSet.π₀ (reducedSpace X) :=
  SSet.π₀.lift (fun x => SSet.π₀.lift (fun y => SSet.π₀.mk (ReducedPair.add x y)) fun _ _ e =>
    SSet.π₀.sound (reducedEdgeAdd (.id x) e)) (fun x x' e => by
      funext b
      induction b with | mk y => exact SSet.π₀.sound (reducedEdgeAdd e (.id y))) a b

/-- The homotopy classes of pairs form a group. -/
noncomputable instance : AddCommGroup (SSet.π₀ (reducedSpace X)) :=
  have hc (a b : SSet.π₀ (reducedSpace X)) : reducedSum a b = reducedSum b a := by
    induction a with | mk x
    induction b with | mk y
    exact ReducedPair.mk_add_comm x y
  have h1 (a : SSet.π₀ (reducedSpace X)) :
      ∃ b, reducedSum b a = SSet.π₀.mk (ReducedPair.zero X) := by
    induction a with | mk x
    exact ⟨SSet.π₀.mk (ReducedPair.neg x), (hc _ _).trans (congrArg SSet.π₀.mk x.add_neg)⟩
  let : Add (SSet.π₀ (reducedSpace X)) := ⟨reducedSum⟩
  let : Zero (SSet.π₀ (reducedSpace X)) := ⟨SSet.π₀.mk (ReducedPair.zero X)⟩
  let : Neg (SSet.π₀ (reducedSpace X)) := ⟨fun a => (h1 a).choose⟩
  { AddGroup.ofLeftAxioms (fun a b c => by
        induction a with | mk x
        induction b with | mk y
        induction c with | mk z
        exact ReducedPair.mk_add_assoc x y z) (fun a => (hc _ _).trans (by
        induction a with | mk x
        exact congrArg SSet.π₀.mk x.add_zero)) (fun a => (h1 a).choose_spec) with
    add_comm := hc }

end AdditionalLemmas
