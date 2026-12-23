import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Gamma
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Duals in the diagrams of commutative monoids

The delooping of a commutative monoid admits adjoints for 1-morphisms exactly when the monoid is
a group, and maps from a diagram with duals land in invertible elements. A second diagram has
one object, a monoid of 1-morphisms and only identity 2-morphisms.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

open MultiSimplicialSpace

/-- The map of deloopings induced by a map of diagrams. -/
def GammaSpace.deloopMap {n : ℕ} {A B : GammaSpace n} (F : A ⟶ B) : A.deloop ⟶ B.deloop :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (Functor.whiskerLeft _ F))

variable {n : ℕ}

lemma ofSimplexHom_to_zero {a b : SimplexCategory} (θ θ' : a ⟶ b) (ha : a.len = 0) :
    SegalGamma.ofSimplexHom θ = SegalGamma.ofSimplexHom θ' :=
  SegalGamma.Hom.ext (funext fun j ↦ Option.ext fun i ↦
    absurd (show i.val < a.len from i.isLt) (by omega))

/-- The two ends of a vertex of the delooping at `[1]` agree. -/
lemma face_one_eq_face_zero (A : GammaSpace (n + 1)) (σ : A.deloop.Simplices 1) :
    face 1 σ = face 0 σ := by
  refine congrArg (fun h ↦ (A.map h).app (op ⦋0⦌) σ) ?_
  exact Prod.ext (ofSimplexHom_to_zero _ _ rfl) rfl

/-- The object of the delooping under a point of level `⟨1⟩`. -/
def deloopEnd (A : GammaSpace (n + 1)) (σ : A.deloop.Simplices 1) : A.deloop.Object :=
  face 1 σ

lemma objectSimplex_deloop (A : GammaSpace (n + 1)) (x : A.deloop.Object) :
    objectSimplex x (MultiSimplex.zero (n + 1)) = x := by
  refine Eq.trans (b := (A.map (𝟙 (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌))).app (op ⦋0⦌) x)
    (congrArg (fun h ↦ (A.map h).app (op ⦋0⦌) x) (Prod.ext ?_ ?_)) (by rw [A.map_id]; rfl)
  · exact SegalGamma.Hom.ext (funext fun j ↦ j.elim0)
  · exact Quiver.Hom.unop_inj (funext fun i ↦
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)

/-- A point of level `⟨1⟩` as a 1-morphism of the delooping. -/
def deloopArrow (A : GammaSpace (n + 1)) (σ : A.deloop.Simplices 1) :
    (MultiSimplicialSpace.Hom (deloopEnd A σ) (deloopEnd A σ)).Object :=
  Hom.mkObject σ (objectSimplex_deloop A _).symm
    ((face_one_eq_face_zero A σ).symm.trans (objectSimplex_deloop A _).symm)

namespace MonoidDuals

variable {M : Type} [AddCommMonoid M]

/-- The element of a simplex of the delooping of a monoid on an edge. -/
def value {a : ℕ} (σ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices a)
    (j : Fin a) : M :=
  (show Fin a → PUnit → M from σ) j PUnit.unit

/-- The simplex with the given elements on its edges. -/
def simplex {a : ℕ} (v : Fin a → M) :
    (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices a :=
  show Fin a → PUnit → M from fun j _ ↦ v j

lemma ext_value {a : ℕ} {σ τ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices a}
    (h : ∀ j, value σ j = value τ j) : σ = τ :=
  funext (f := (show Fin a → PUnit → M from σ)) fun j ↦ funext fun _ ↦ h j

lemma value_face {a : ℕ} (i : Fin (a + 2))
    (σ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices (a + 1)) (j : Fin a) :
    value (face i σ) j = ∑ l : Fin (a + 1),
      if SegalGamma.Covers (SimplexCategory.δ i) j l then value σ l else 0 := by
  change (∑ l : Fin (a + 1), if (SegalGamma.ofSimplexHom (SimplexCategory.δ i)).toFun l = some j
    then value σ l else 0) = _
  exact Finset.sum_congr rfl fun l _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.δ i) l j) rfl rfl

lemma value_degeneracy {a : ℕ} (i : Fin (a + 1))
    (σ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices a) (j : Fin (a + 1)) :
    value (degeneracy i σ) j = ∑ l : Fin a,
      if SegalGamma.Covers (SimplexCategory.σ i) j l then value σ l else 0 := by
  change (∑ l : Fin a, if (SegalGamma.ofSimplexHom (SimplexCategory.σ i)).toFun l = some j
    then value σ l else 0) = _
  exact Finset.sum_congr rfl fun l _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.σ i) l j) rfl rfl

lemma value_simplex {a : ℕ} (v : Fin a → M) (j : Fin a) :
    value (simplex (n := n) v) j = v j :=
  rfl

lemma value_identity (x : (monoidGammaSpace M (onePoint (n + 1))).deloop.Object) (j : Fin 1) :
    value (identity x).1 j = 0 := by
  have key : ∀ (φ : SegalGamma.mk 0 ⟶ SegalGamma.mk 1) (v : Fin 0 → M),
      fibreSum φ v j = 0 := fun _ _ ↦ Finset.sum_eq_zero fun (i : Fin 0) _ ↦ i.elim0
  exact key (SegalGamma.ofSimplexHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    fun i ↦ (show Fin 0 → PUnit → M from x) i PUnit.unit

lemma map_eq_of_fst {p q : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ} (φ ψ : p ⟶ q)
    (h : φ.1 = ψ.1) :
    (monoidGammaSpace M (onePoint (n + 1))).map φ = (monoidGammaSpace M (onePoint (n + 1))).map ψ :=
  congrArg (fun f : p.1 ⟶ q.1 ↦ (Functor.const SimplexCategoryᵒᵖ).map
    (↾fun (g : Fin p.1.card → PUnit → M) (j : Fin q.1.card) (pt : PUnit) ↦
      fibreSum f (fun i ↦ g i pt) j)) h

lemma face_zero_eq_face_one_monoid
    (U : Simplices ((monoidGammaSpace M (onePoint (n + 1))).deloop.slice.obj (op ⦋1⦌)) 1) :
    face 1 U = face 0 U := by
  change ((monoidGammaSpace M (onePoint (n + 1))).map (_, _)).app (op ⦋0⦌) U =
    ((monoidGammaSpace M (onePoint (n + 1))).map (_, _)).app (op ⦋0⦌) U
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_eq_of_fst _ _ rfl) (op ⦋0⦌)) U

lemma degeneracy_zero_eq (σ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices 1) :
    degeneracy 0 σ = simplex ![0, value σ 0] :=
  ext_value fun j ↦ (value_degeneracy 0 σ j).trans (by
    fin_cases j <;> simp [value_simplex, SegalGamma.Covers, SimplexCategory.σ, Fin.predAbove])

lemma degeneracy_one_eq (σ : (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices 1) :
    degeneracy 1 σ = simplex ![value σ 0, 0] :=
  ext_value fun j ↦ (value_degeneracy 1 σ j).trans (by
    fin_cases j <;> simp [value_simplex, SegalGamma.Covers, SimplexCategory.σ, Fin.predAbove])

/-- An element with an inverse is a 1-morphism of the delooping with both adjoints. -/
theorem isAdjointPair_deloop {x : (monoidGammaSpace M (onePoint (n + 1))).deloop.Object}
    (f g : (MultiSimplicialSpace.Hom x x).Object) (hfg : value f.1 0 + value g.1 0 = 0) :
    IsAdjointPair f g := by
  have hgf : value g.1 0 + value f.1 0 = 0 := (add_comm _ _).trans hfg
  refine isAdjointPair_of_inverse f g
    (simplex ![value f.1 0, value g.1 0]) (simplex ![value g.1 0, value f.1 0])
    (simplex ![value f.1 0, value g.1 0, value f.1 0])
    (simplex ![value g.1 0, value f.1 0, value g.1 0])
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals try rw [degeneracy_zero_eq f.1]
  all_goals try rw [degeneracy_one_eq f.1]
  all_goals try rw [degeneracy_zero_eq g.1]
  all_goals try rw [degeneracy_one_eq g.1]
  all_goals refine ext_value fun j ↦ ?_
  all_goals fin_cases j
  all_goals
    simp [value_face, value_identity, Fin.sum_univ_two, Fin.sum_univ_three,
      SegalGamma.Covers, value_simplex, SimplexCategory.δ, Fin.succAbove] at hfg hgf ⊢
  all_goals first | exact hfg | exact hgf

/-- The delooping of a group admits adjoints for 1-morphisms. -/
theorem hasAdjointsForOneMorphisms_of_inverse (h : ∀ a : M, ∃ c, a + c = 0) :
    HasAdjointsForOneMorphisms (monoidGammaSpace M (onePoint (n + 1))).deloop := by
  intro x y f
  obtain rfl : x = y := funext (f := (show Fin 0 → PUnit → M from x)) fun j ↦ j.elim0
  obtain ⟨c, hc⟩ := h (value f.1 0)
  let g : (MultiSimplicialSpace.Hom x x).Object := Hom.mkObject (simplex fun _ ↦ c)
    (funext (α := Fin 0) fun j ↦ j.elim0) (funext (α := Fin 0) fun j ↦ j.elim0)
  exact ⟨⟨g, isAdjointPair_deloop f g hc⟩,
    ⟨g, isAdjointPair_deloop g f ((add_comm _ _).trans hc)⟩⟩

/-- A map to a monoid from a diagram whose delooping admits adjoints for 1-morphisms takes
invertible values on objects. -/
theorem exists_add_eq_zero {D : GammaSpace (n + 1)} (hD : HasAdjointsForOneMorphisms D.deloop)
    (R : D ⟶ monoidGammaSpace M (onePoint (n + 1))) (σ : D.deloop.Simplices 1) :
    ∃ c, value (Object.map (sliceMap (GammaSpace.deloopMap R) _) σ) 0 + c = 0 := by
  obtain ⟨g, hg⟩ := (hD _ _ (deloopArrow D σ)).1
  obtain ⟨τ, h₂, h₀, h₁⟩ := exists_composite_of_isAdjointPair (GammaSpace.deloopMap R)
    face_zero_eq_face_one_monoid hg
  refine ⟨value (Object.map (sliceMap (GammaSpace.deloopMap R) _) g.1) 0, ?_⟩
  have e₂ := congrArg (value · 0) h₂
  have e₀ := congrArg (value · 0) h₀
  have e₁ := congrArg (value · 0) h₁
  simp only [value_face] at e₂ e₀ e₁
  simp [SegalGamma.Covers, SimplexCategory.δ, Fin.succAbove] at e₂ e₀ e₁
  rw [show (deloopArrow D σ).1 = σ from rfl] at e₂
  rw [← e₂, ← e₀, e₁]
  have e : Object.map (sliceMap (GammaSpace.deloopMap R) _) (identity (deloopEnd D σ)).1 =
      (identity (Object.map (GammaSpace.deloopMap R) (deloopEnd D σ))).1 :=
    map_degenerate (GammaSpace.deloopMap R) (deloopEnd D σ)
      ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1)))
  rw [e, value_identity]

/-- Maps to a monoid from a diagram which has a replacement with duals for objects take
invertible values on objects. -/
theorem exists_add_eq_zero_of_replacement {D D' : GammaSpace (n + 1)} {k : D ⟶ D'}
    (hk : IsLevelwiseWeakEquivalence k) (hD : HasAdjointsForOneMorphisms D'.deloop)
    (F : D ⟶ monoidGammaSpace M (onePoint (n + 1))) (y : (D.level 1).Object) :
    ∃ c, value (show (monoidGammaSpace M (onePoint (n + 1))).deloop.Simplices 1 from
      (F.app (SegalGamma.mk 1, op (MultiSimplex.zero (n + 1)))).app (op ⦋0⦌) y) 0 + c = 0 := by
  obtain ⟨G, rfl⟩ := exists_extension_of_discrete (fun _ ↦ ⟨_, rfl⟩) hk F
  exact exists_add_eq_zero hD G
    ((k.app (SegalGamma.mk 1, op (MultiSimplex.zero (n + 1)))).app (op ⦋0⦌) y)

/-- Level `⟨1⟩` of a monoid has adjoints. -/
theorem hasAdjoints_level_one :
    HasAdjoints ((monoidGammaSpace M (onePoint n)).level 1) :=
  hasAdjoints_of_surjective_degenerate _ fun _ y ↦
    ⟨y, funext (α := Fin 1) fun j ↦ funext fun pt ↦
      (congrFun (fibreSum_id (m := SegalGamma.mk 1)
        (fun i ↦ (show Fin 1 → PUnit → M from y) i pt)) j)⟩

/-- Summing over the fibres of maps in two directions may be done in either order. -/
lemma fibreSum_comm {m m' a a' : SegalGamma} (f : m ⟶ m') (h : a ⟶ a')
    (g : Fin m.card → Fin a.card → M) (k : Fin m'.card) :
    fibreSum h (fibreSum f g k) = fibreSum f (fun i ↦ fibreSum h (g i)) k := by
  funext l
  simp only [fibreSum, Finset.sum_apply]
  have e : ∀ (x : Fin a.card), (if h.toFun x = some l then
      (∑ i : Fin m.card, (if f.toFun i = some k then g i else 0) x) else 0) =
      ∑ i : Fin m.card, if h.toFun x = some l then
        (if f.toFun i = some k then g i else 0) x else 0 := fun x ↦ by split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : f.toFun i = some k <;> simp [hi, fibreSum]

/-- The diagram whose level at `(⟨m⟩, k)` consists of the `m`-tuples of chains of elements
indexed by the edges in the first of two directions. -/
def twoMonoidGammaSpace (M : Type) [AddCommMonoid M] : GammaSpace 2 where
  obj p := discreteSSet (Fin p.1.card → Fin (p.2.unop 0).len → M)
  map {p q} φ := (Functor.const SimplexCategoryᵒᵖ).map
    (↾fun g ↦ fibreSum φ.1 fun i ↦ fibreSum (SegalGamma.ofSimplexHom (φ.2.unop 0)) (g i))
  map_id p := by
    refine Eq.trans (congrArg _ ?_) ((Functor.const SimplexCategoryᵒᵖ).map_id _)
    refine ConcreteCategory.hom_ext _ _ fun g ↦ funext fun j ↦ ?_
    have h : SegalGamma.ofSimplexHom (𝟙 (p.2.unop 0)) = 𝟙 _ :=
      SegalGamma.ofSimplex.map_id (op (p.2.unop 0))
    change fibreSum (𝟙 p.1) (fun i ↦ fibreSum (SegalGamma.ofSimplexHom (𝟙 (p.2.unop 0))) (g i)) j =
      g j
    simp [h, fibreSum_id]
  map_comp {p q r} φ ψ := by
    refine Eq.trans (congrArg _ ?_) ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _)
    refine ConcreteCategory.hom_ext _ _ fun g ↦ funext fun j ↦ ?_
    have h : SegalGamma.ofSimplexHom (ψ.2.unop 0 ≫ φ.2.unop 0) =
        SegalGamma.ofSimplexHom (φ.2.unop 0) ≫ SegalGamma.ofSimplexHom (ψ.2.unop 0) :=
      SegalGamma.ofSimplex.map_comp (φ.2.unop 0).op (ψ.2.unop 0).op
    change fibreSum (φ.1 ≫ ψ.1)
        (fun i ↦ fibreSum (SegalGamma.ofSimplexHom (ψ.2.unop 0 ≫ φ.2.unop 0)) (g i)) j =
      fibreSum ψ.1 (fun i ↦ fibreSum (SegalGamma.ofSimplexHom (ψ.2.unop 0))
        (fibreSum φ.1 (fun i ↦ fibreSum (SegalGamma.ofSimplexHom (φ.2.unop 0)) (g i)) i)) j
    rw [h, fibreSum_comp]
    refine congrFun (congrArg (fibreSum ψ.1) (funext fun k ↦ ?_)) j
    simp only [fibreSum_comp]
    exact (fibreSum_comm φ.1 (SegalGamma.ofSimplexHom (ψ.2.unop 0))
      (fun i ↦ fibreSum (SegalGamma.ofSimplexHom (φ.2.unop 0)) (g i)) k).symm

/-- In the second diagram objects have duals: its delooping has one 1-morphism. -/
theorem two_hasAdjointsForOneMorphisms :
    HasAdjointsForOneMorphisms (twoMonoidGammaSpace M).deloop := by
  intro x y f
  obtain rfl : x = y := funext (f := (show Fin 0 → Fin 0 → M from x)) fun j ↦ j.elim0
  obtain rfl : f = identity x :=
    Subtype.ext (funext (α := Fin 1) fun _ ↦ funext (α := Fin 0) fun j ↦ j.elim0)
  exact ⟨⟨_, isAdjointPair_identity x⟩, ⟨_, isAdjointPair_identity x⟩⟩

/-- The element of a 1-morphism in the level `⟨1⟩` of the second diagram. -/
def twoValue {a : ℕ} (σ : ((twoMonoidGammaSpace M).level 1).Simplices a) (j : Fin a) : M :=
  (show Fin 1 → Fin a → M from σ) 0 j

lemma twoValue_face {a : ℕ} (i : Fin (a + 2))
    (σ : ((twoMonoidGammaSpace M).level 1).Simplices (a + 1)) (j : Fin a) :
    twoValue (face i σ) j = ∑ l : Fin (a + 1),
      if SegalGamma.Covers (SimplexCategory.δ i) j l then twoValue σ l else 0 := by
  refine Eq.trans (congrFun (congrFun (fibreSum_id (m := SegalGamma.mk 1)
    fun r : Fin 1 ↦ fibreSum (SegalGamma.ofSimplexHom (SimplexCategory.δ i))
      ((show Fin 1 → Fin (a + 1) → M from σ) r)) (0 : Fin 1)) j) ?_
  exact Finset.sum_congr rfl fun l _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.δ i) l j) rfl rfl

/-- The element `a` as a 1-morphism of level `⟨1⟩` of the second diagram. -/
def twoArrow (a : M) (x : ((twoMonoidGammaSpace M).level 1).Object) :
    (MultiSimplicialSpace.Hom x x).Object :=
  Hom.mkObject (show Fin 1 → Fin 1 → M from fun _ _ ↦ a)
    (funext (α := Fin 1) fun _ ↦ funext (α := Fin 0) fun j ↦ j.elim0)
    (funext (α := Fin 1) fun _ ↦ funext (α := Fin 0) fun j ↦ j.elim0)

/-- A map to level `⟨1⟩` of the second diagram from a space with adjoints takes invertible values
on 1-morphisms. -/
theorem two_exists_add_eq_zero {X : MultiSimplicialSpace 2} (hX : HasAdjointsForOneMorphisms X)
    (R : X ⟶ (twoMonoidGammaSpace M).level 1) {x y : X.Object}
    (f : (MultiSimplicialSpace.Hom x y).Object) :
    ∃ c, twoValue (Object.map (sliceMap R _) f.1) 0 + c = 0 := by
  obtain ⟨g, hg⟩ := (hX x y f).1
  obtain ⟨τ, h₂, h₀, h₁⟩ := exists_composite_of_isAdjointPair R (fun _ ↦ rfl) hg
  refine ⟨twoValue (Object.map (sliceMap R _) g.1) 0, ?_⟩
  have e₂ := congrArg (twoValue · 0) h₂
  have e₀ := congrArg (twoValue · 0) h₀
  have e₁ := congrArg (twoValue · 0) h₁
  simp only [twoValue_face] at e₂ e₀ e₁
  simp [SegalGamma.Covers, SimplexCategory.δ, Fin.succAbove] at e₂ e₀ e₁
  rw [← e₂, ← e₀, e₁]
  have e : Object.map (sliceMap R _) (identity x).1 = (identity (Object.map R x)).1 :=
    map_degenerate R x ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))
  rw [e]
  exact congrFun (congrFun (fibreSum_id (m := SegalGamma.mk 1)
    fun _ : Fin 1 ↦ fun _ : Fin 1 ↦ (0 : M)) (0 : Fin 1)) (0 : Fin 1)

end MonoidDuals

end Canon
