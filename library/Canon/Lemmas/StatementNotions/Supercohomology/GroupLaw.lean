import Canon.Lemmas.StatementNotions.Supercohomology.Laws
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group law of supercohomology
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

namespace Supersimplex

open Supercocycle

variable {ι κ : Type}

/-- The cocycle with another trivialisation of its twist. -/
noncomputable def withParity (γ : ι → ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  retwist (fun a b => x.parity a b + γ a b) x

theorem parity_withParity (γ : ι → ι → ZMod 2) (x : Supersimplex ι) :
    (withParity γ x).parity = γ := by
  have h (u v : ZMod 2) : u + (u + v) = v := by
    revert u v
    decide
  exact funext fun a => funext fun b => h _ _

theorem retwist_zero (x : Supersimplex ι) : retwist 0 x = x := by
  ext a b c : 4
  · exact add_zero _
  · rfl
  · exact funext fun d => (congrArg (_ + ·) (zero_mul _)).trans (add_zero _)
  · simp [retwist, change, retwistRoot, cross, lift, root]

theorem withParity_parity (x : Supersimplex ι) : withParity x.parity x = x := by
  have h : (fun a b => x.parity a b + x.parity a b) = 0 :=
    funext fun a => funext fun b => CharTwo.add_self_eq_zero _
  rw [withParity, h, retwist_zero]

theorem retwist_translate (r : ι → ι → ZMod 2) (p : ι → ZMod 2) (x : Supersimplex ι) :
    retwist r (translate p x) = translate p (retwist r x) := by
  ext a b c : 4
  · exact add_right_comm _ _ _
  · rfl
  · rfl
  · simp only [retwist, change, translate, twist_add]

theorem withParity_translate (γ : ι → ι → ZMod 2) (p : ι → ZMod 2) (x : Supersimplex ι) :
    withParity (fun a b => γ a b + (p a + p b)) (translate p x) = translate p (withParity γ x) := by
  have h (u v w : ZMod 2) : u + w + (v + w) = u + v := by
    revert u v w
    decide
  rw [withParity, withParity, ← retwist_translate]
  exact congrArg (retwist · _) (funext fun a => funext fun b => h _ _ _)

/-- The sum of two cocycles. -/
noncomputable def sum (x y : Supersimplex ι) : Supersimplex ι :=
  stack x (withParity x.parity y) (parity_withParity _ _)

theorem stack_congr {x y z : Supersimplex ι} (h : y = z) (hz : z.parity = x.parity) :
    stack x y ((congrArg _ h).trans hz) = stack x z hz := by
  subst h
  rfl

theorem sum_translate (p : ι → ZMod 2) (x y : Supersimplex ι) :
    sum (translate p x) (translate p y) = translate p (sum x y) := by
  refine (stack_congr (withParity_translate x.parity p y)
    (congrArg (fun γ a b => γ a b + (p a + p b)) (parity_withParity _ _))).trans ?_
  ext a b c : 4
  · rfl
  · rfl
  · rfl
  · simp only [sum, stack, translate, twist_add]

theorem sum_eq_stack (x y : Supersimplex ι) (h : y.parity = x.parity) : sum x y = stack x y h :=
  stack_congr (by rw [← h, withParity_parity]) h

theorem sum_comm (x y : Supersimplex ι) (h : y.parity = x.parity) :
    sum y x = gauge (fun a b c => x.majorana a b c * y.majorana a b c)
      (commutatorRoot x.majorana y.majorana x.fermion y.fermion) (sum x y) := by
  rw [sum_eq_stack x y h, sum_eq_stack y x h.symm, stack_comm]

theorem sum_assoc (x y z : Supersimplex ι) (h : y.parity = x.parity) (h' : z.parity = x.parity) :
    sum (sum x y) z = gauge 0 (associatorRoot x.majorana y.majorana z.majorana x.fermion)
      (sum x (sum y z)) := by
  rw [sum_eq_stack x y h, sum_eq_stack y z (h'.trans h.symm)]
  exact (sum_eq_stack (stack x y h) z h').trans ((stack_assoc x y z h h').trans
    (congrArg _ (sum_eq_stack x (stack y z _) h).symm))

theorem withParity_zeroWith (γ p : ι → ι → ZMod 2) : withParity γ (zeroWith p) = zeroWith γ := by
  ext a b c : 4
  · exact congrFun (congrFun (parity_withParity γ (zeroWith p)) a) b
  · rfl
  · exact funext fun d => by simp [withParity, retwist, change, zeroWith, zero]
  · simp [withParity, retwist, change, retwistRoot, cross, zeroWith, zero, lift, root]

theorem inverse_translate (p : ι → ZMod 2) (x : Supersimplex ι) :
    inverse (translate p x) = translate p (inverse x) := by
  ext a b c : 4
  · rfl
  · rfl
  · rfl
  · simp only [inverse, translate, twist_add]

theorem isStack_iff {x y z : Supersimplex ι} :
    IsStack x y z ↔ ∃ h : y.parity = x.parity, z = stack x y h := by
  have h (t n m : ι → ι → ι → ZMod 2) (β γ : ι → ι → ι → ι → ZMod 2) (u : ℂˣ) (a b c d e : ι) :
      u * (-1) ^ (stackSign t n m β γ a b c d e).val * eighthRoot ^ stackExponent t n m a b c d e =
        u * root (stackRoot t n m β γ a b c d e) := by
    rw [neg_one_pow_val, eighthRoot_zpow, mul_assoc, ← root_add, add_comm, stackRoot]
  constructor
  · rintro ⟨hx, hy, hn, hβ, hν⟩
    have hy' := hy.trans hx.symm
    refine ⟨hy', ?_⟩
    ext a b c : 4
    · exact congrFun (congrFun hx.symm a) b
    · exact hn a b c
    · exact funext (hβ a b c)
    · exact funext fun d => funext fun e => (hν a b c d e).trans
        ((h _ _ _ _ _ _ _ _ _ _ _).trans (by rw [← hx]; rfl))
  · rintro ⟨hy, rfl⟩
    exact ⟨rfl, hy, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun a b c d e =>
      (h _ _ _ _ _ _ _ _ _ _ _).symm⟩

theorem gauge_zero (x : Supersimplex ι) : gauge 0 0 x = x := by
  ext a b c : 4
  · rfl
  · rfl
  · exact funext fun d => by simp [gauge, change, coboundaryTwo]
  · simp [gauge, change, gaugeSign_zero, lift, root]

theorem gauge_translate (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8) (p : ι → ZMod 2)
    (x : Supersimplex ι) : gauge k F (translate p x) = translate p (gauge k F x) := by
  ext a b c : 4
  · rfl
  · rfl
  · rfl
  · simp only [gauge, change, translate, twist_add]

end Supersimplex

open Supercocycle Supersimplex

variable {X : Superspace.{0}} [SSet.KanComplex supercohomologySpace.X]

/-- The sum of two simplices of the space of maps. -/
noncomputable def mapSum {n : SimplexCategoryᵒᵖ}
    (u v : (Superspace.mapSpace X supercohomologySpace).obj n) :
    (Superspace.mapSpace X supercohomologySpace).obj n :=
  ⟨{ app := fun c b => ↾fun p => sum (u.1.app c b p) (v.1.app c b p)
     naturality := fun {c d} θ b => by
      ext p
      exact congrArg₂ sum (congrArg (fun m => m p) (u.1.naturality θ b))
        (congrArg (fun m => m p) (v.1.naturality θ b)) },
    fun c b z p => (congrArg₂ sum (u.2 c b z p) (v.2 c b z p)).trans (sum_translate _ _ _)⟩

theorem map_mapSum {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (u v : (Superspace.mapSpace X supercohomologySpace).obj m) :
    (Superspace.mapSpace X supercohomologySpace).map θ (mapSum u v) =
      mapSum ((Superspace.mapSpace X supercohomologySpace).map θ u)
        ((Superspace.mapSpace X supercohomologySpace).map θ v) := rfl

/-- The sum of two edges of the space of maps. -/
noncomputable def edgeSum {f f' g g' : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (u : SSet.Edge f f') (v : SSet.Edge g g') : SSet.Edge (mapSum f g) (mapSum f' g') where
  edge := mapSum u.edge v.edge
  src_eq := (map_mapSum _ _ _).trans (congrArg₂ mapSum u.src_eq v.src_eq)
  tgt_eq := (map_mapSum _ _ _).trans (congrArg₂ mapSum u.tgt_eq v.tgt_eq)

/-- The sum of two homotopy classes of maps. -/
noncomputable def classSum (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    SSet.π₀ (Superspace.mapSpace X supercohomologySpace) :=
  SSet.π₀.lift (fun f => SSet.π₀.lift (fun g => SSet.π₀.mk (mapSum f g)) fun _ _ e =>
    SSet.π₀.sound (edgeSum (.id f) e)) (fun f f' e => by
      funext b
      induction b with | mk g => exact SSet.π₀.sound (edgeSum e (.id g))) a b

/-- The cocycle of a map on a simplex. -/
def value (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    Supersimplex (Fin (c.unop.len + 1)) :=
  f.1.app c (c.unop.const ⦋0⦌ 0).op p

theorem app_eq_value (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (b : op ⦋0⦌ ⟶ c) (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    f.1.app c b p = value f p := by
  have h : b = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [h, value]

theorem value_map (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) {c d : SimplexCategoryᵒᵖ}
    (θ : c ⟶ d) (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    value f ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).map θ p) =
      pullback θ.unop.toOrderHom (value f p) := by
  rw [← app_eq_value f ((c.unop.const ⦋0⦌ 0).op ≫ θ)]
  exact congrArg (fun m => m p) (f.1.naturality θ _)

/-- The end of the edge to which a vertex is sent. -/
def cut {c : SimplexCategoryᵒᵖ} (b : op ⦋1⦌ ⟶ c) (i : Fin (c.unop.len + 1)) : ZMod 2 :=
  ((b.unop.toOrderHom i : Fin 2) : ℕ)

/-- A natural family of operations on cocycles gives homotopies. -/
theorem mk_eq_mk {J : Type} (t : J → (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)
    (Ψ : ∀ {n : ℕ}, (Fin (n + 1) → ZMod 2) → (J → Supersimplex (Fin (n + 1))) →
      Supersimplex (Fin (n + 1)))
    (hΨ : ∀ {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (w : Fin (n + 1) → ZMod 2)
      (x : J → Supersimplex (Fin (n + 1))),
      Ψ (w ∘ φ) (fun j => pullback φ (x j)) = pullback φ (Ψ w x))
    (hΨ' : ∀ {n : ℕ} (p w : Fin (n + 1) → ZMod 2) (x : J → Supersimplex (Fin (n + 1))),
      Ψ w (fun j => translate p (x j)) = translate p (Ψ w x))
    {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (hf : ∀ {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      value f p = Ψ 0 fun j => value (t j) p)
    (hg : ∀ {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      value g p = Ψ 1 fun j => value (t j) p) : SSet.π₀.mk f = SSet.π₀.mk g := by
  let e : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => Ψ (cut b) fun j => value (t j) p
       naturality := fun {c d} θ b => by
        ext p
        refine Eq.trans ?_ (hΨ θ.unop.toOrderHom (cut b) fun j => value (t j) p)
        exact congrArg (Ψ _) (funext fun j => value_map (t j) θ p) },
      fun c b z p => by
        refine Eq.trans ?_ (hΨ' (potential z) (cut b) fun j => value (t j) p)
        exact congrArg (Ψ _) (funext fun j => (t j).2 c _ z p)⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ ((hf p).symm.trans (app_eq_value f b p).symm)
    exact congrArg (Ψ · _) (funext fun i => congrArg (fun k : Fin 1 =>
      ((Fin.succAbove (1 : Fin 2) k : ℕ) : ZMod 2)) (Subsingleton.elim (α := Fin 1) _ 0))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ ((hg p).symm.trans (app_eq_value g b p).symm)
    exact congrArg (Ψ · _) (funext fun i => congrArg (fun k : Fin 1 =>
      ((Fin.succAbove (0 : Fin 2) k : ℕ) : ZMod 2)) (Subsingleton.elim (α := Fin 1) _ 0))

/-- The simplex of the space of maps with the same trivialisations of the twist as another one. -/
noncomputable def matched {n : SimplexCategoryᵒᵖ}
    (f g : (Superspace.mapSpace X supercohomologySpace).obj n) :
    (Superspace.mapSpace X supercohomologySpace).obj n :=
  ⟨{ app := fun c b => ↾fun p => withParity (f.1.app c b p).parity (g.1.app c b p)
     naturality := fun {c d} θ b => by
      ext p
      have h := congrArg₂ (fun x => withParity x.parity) (congrArg (fun m => m p)
        (f.1.naturality θ b)) (congrArg (fun m => m p) (g.1.naturality θ b))
      exact h },
    fun c b z p => by
      have h := congrArg₂ (fun x => withParity x.parity) (f.2 c b z p) (g.2 c b z p)
      exact h.trans (withParity_translate _ _ _)⟩

theorem mk_matched (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    SSet.π₀.mk (matched f g) = SSet.π₀.mk g := by
  have h (u v w : ZMod 2) : u + w + (v + w) = u + v := by
    revert u v w
    decide
  refine (mk_eq_mk ![f, g]
    (fun w x => retwist (fun i j => w i * ((x 1).parity i j + (x 0).parity i j)) (x 1))
    (fun φ w x => rfl) (fun p w x => ?_) (fun p => ?_) fun p => ?_).symm
  · refine Eq.trans ?_ (retwist_translate _ _ _)
    exact congrArg (retwist · _) (funext fun i => funext fun j => congrArg (w i * ·) (h _ _ _))
  · refine (retwist_zero _).symm.trans ?_
    exact congrArg (retwist · _) (funext fun i => funext fun j => (zero_mul _).symm)
  · exact congrArg (retwist · _) (funext fun i => funext fun j => (one_mul _).symm)

/-- The sum of homotopy classes is commutative. -/
theorem classSum_comm (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    classSum a b = classSum b a := by
  induction a with | mk f
  induction b with | mk g
  rw [← mk_matched f g]
  refine mk_eq_mk ![f, matched f g] (fun w x => gauge
    (fun i j k => w i * ((x 0).majorana i j k * (x 1).majorana i j k))
    (fun i j k l => lift (w i) * commutatorRoot (x 0).majorana (x 1).majorana (x 0).fermion
      (x 1).fermion i j k l) (sum (x 0) (x 1))) (fun φ w x => rfl)
    (fun p w x => ?_) (fun p => ?_) fun p => ?_
  · exact (congrArg (gauge _ _) (sum_translate _ _ _)).trans (gauge_translate _ _ _ _)
  · refine (gauge_zero _).symm.trans (congrArg₂ (gauge · · _) ?_ ?_)
    · exact funext fun i => funext fun j => funext fun k => (zero_mul _).symm
    · exact funext fun i => funext fun j => funext fun k => funext fun l => (zero_mul _).symm
  · refine (sum_comm _ _ (parity_withParity _ _)).trans (congrArg₂ (gauge · · _) ?_ ?_)
    · exact funext fun i => funext fun j => funext fun k => (one_mul _).symm
    · exact funext fun i => funext fun j => funext fun k => funext fun l => (one_mul _).symm

/-- The sum of homotopy classes is associative. -/
theorem classSum_assoc (a b c : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    classSum (classSum a b) c = classSum a (classSum b c) := by
  induction a with | mk f
  induction b with | mk g
  induction c with | mk h
  rw [← mk_matched f g, ← mk_matched f h]
  refine (mk_eq_mk ![f, matched f g, matched f h] (fun w x => gauge 0
    (fun i j k l => lift (w i) * associatorRoot (x 0).majorana (x 1).majorana (x 2).majorana
      (x 0).fermion i j k l) (sum (x 0) (sum (x 1) (x 2)))) (fun φ w x => rfl)
    (fun p w x => ?_) (fun p => ?_) fun p => ?_).symm
  · refine (congrArg (gauge _ _) ?_).trans (gauge_translate _ _ _ _)
    exact (congrArg (sum _) (sum_translate _ _ _)).trans (sum_translate _ _ _)
  · refine (gauge_zero _).symm.trans (congrArg (gauge _ · _) ?_)
    exact funext fun i => funext fun j => funext fun k => funext fun l => (zero_mul _).symm
  · refine (sum_assoc _ _ _ (parity_withParity _ _) (parity_withParity _ _)).trans
      (congrArg (gauge 0 · _) ?_)
    exact funext fun i => funext fun j => funext fun k => funext fun l => (one_mul _).symm

/-- Maps whose values agree are equal. -/
theorem map_ext {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (h : ∀ {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c), value f p = value g p) :
    f = g := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact (app_eq_value f b p).trans ((h p).trans (app_eq_value g b p).symm)

/-- The zero class is neutral. -/
theorem classSum_zero (a : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    classSum a (SSet.π₀.mk (zeroMap X)) = a := by
  induction a with | mk f
  refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
  exact (stack_congr (x := value f p) (withParity_zeroWith _ _) rfl).trans (stack_zero _)

/-- The inverse of a map. -/
noncomputable def mapInverse (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun c b => ↾fun p => inverse (f.1.app c b p)
     naturality := fun {c d} θ b => by
      ext p
      exact congrArg inverse (congrArg (fun m => m p) (f.1.naturality θ b)) },
    fun c b z p => (congrArg inverse (f.2 c b z p)).trans (inverse_translate _ _)⟩

/-- The class of the inverse is the negative. -/
theorem classSum_inverse (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    classSum (SSet.π₀.mk f) (SSet.π₀.mk (mapInverse f)) = SSet.π₀.mk (zeroMap X) := by
  rw [← mk_matched f (zeroMap X)]
  refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
  exact ((sum_eq_stack (value f p) (inverse (value f p)) rfl).trans (stack_inverse _)).trans
    (withParity_zeroWith _ _).symm

/-- Any two classes have representatives with a stack. -/
theorem exists_isStack (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    ∃ f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌, SSet.π₀.mk f = a ∧
      SSet.π₀.mk g = b ∧ ∀ c b p, IsStack (f.1.app c b p) (g.1.app c b p) (h.1.app c b p) := by
  induction a with | mk f
  induction b with | mk g
  exact ⟨f, matched f g, mapSum f (matched f g), rfl, mk_matched f g, fun c b p =>
    isStack_iff.2 ⟨parity_withParity _ _, sum_eq_stack _ _ (parity_withParity _ _)⟩⟩

variable (X) in
/-- There is exactly one group law on the homotopy classes of maps into the superspace of
supercohomology that adds the classes of cocycles by stacking. -/
theorem existsUnique_addCommGroup :
    ∃! _ : AddCommGroup (SSet.π₀ (Superspace.mapSpace X supercohomologySpace)),
      ∀ f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌,
        (∀ c b p, IsStack (f.1.app c b p) (g.1.app c b p) (h.1.app c b p)) →
          SSet.π₀.mk f + SSet.π₀.mk g = SSet.π₀.mk h := by
  have hneg (a : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
      ∃ b, classSum b a = SSet.π₀.mk (zeroMap X) := by
    induction a with | mk f
    exact ⟨_, (classSum_comm _ _).trans (classSum_inverse f)⟩
  choose neg hneg using hneg
  have hadd (f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)
      (H : ∀ c b p, IsStack (f.1.app c b p) (g.1.app c b p) (h.1.app c b p)) :
      classSum (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk h := by
    refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
    obtain ⟨h1, h2⟩ := isStack_iff.1 (H _ _ p)
    exact (sum_eq_stack _ _ h1).trans h2.symm
  let : Add (SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) := ⟨classSum⟩
  let : Zero (SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) := ⟨SSet.π₀.mk (zeroMap X)⟩
  let : Neg (SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) := ⟨neg⟩
  refine ⟨{ AddGroup.ofLeftAxioms classSum_assoc
      (fun a => (classSum_comm _ _).trans (classSum_zero a)) hneg with
    add_comm := classSum_comm }, hadd, fun G hG => ?_⟩
  refine AddCommGroup.ext (funext fun a => funext fun b => ?_)
  obtain ⟨f, g, h, rfl, rfl, H⟩ := exists_isStack a b
  exact (hG f g h H).trans (hadd f g h H).symm

end StatementNotions
