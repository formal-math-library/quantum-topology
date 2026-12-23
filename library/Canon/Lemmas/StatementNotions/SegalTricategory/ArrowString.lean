/-
Strings of arrows in a tricategory.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.StatementNotions.SegalTricategory.UnitTriangles

/-!
# Strings of arrows in a tricategory

A string of arrows comes with all the composites of its arrows and with the comparisons of these
with the constraints of the tricategory. The two sides of each cell of the tricategory lie over the
string, and the cell itself may do so.

* `StatementNotions.SegalTricategory.ArrowString`: strings of arrows.
* `StatementNotions.SegalTricategory.ArrowString.PentagonatorOver`,
  `StatementNotions.SegalTricategory.ArrowString.MiddleUnitOver`,
  `StatementNotions.SegalTricategory.ArrowString.LeftUnitOver`,
  `StatementNotions.SegalTricategory.ArrowString.RightUnitOver`: the cells of a tricategory lie over a
  string.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  (associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  (leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
  (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))

/-- A string of arrows in a tricategory with all their composites. -/
structure ArrowString {n : ℕ} (v : Fin (n + 1) → Obj) where
  /-- The arrows. -/
  arr (i j : Fin (n + 1)) (ij : i ≤ j) : Hom (v i) (v j)
  /-- The comparisons of composites. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    compObj comp (arr i j ij) (arr j k jk) ⟶ arr i k (ij.trans jk)
  /-- They are equivalences. -/
  isEquivalence_χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.IsEquivalence (χ ij jk)
  /-- The comparisons of identities. -/
  ι (i : Fin (n + 1)) : idObj id (v i) ⟶ arr i i le_rfl
  /-- They are equivalences. -/
  isEquivalence_ι (i : Fin (n + 1)) : Bicategory.IsEquivalence (ι i)
  /-- The comparisons with the associator. -/
  ω {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    assocApp associator (arr i j ij) (arr j k jk) (arr k l kl) ≫
        compHom comp (𝟙 (arr i j ij)) (χ jk kl) ≫ χ ij (jk.trans kl) ≅
      compHom comp (χ ij jk) (𝟙 (arr k l kl)) ≫ χ (ij.trans jk) kl
  /-- The comparisons with the left unitor. -/
  γ {i j : Fin (n + 1)} (ij : i ≤ j) :
    compHom comp (ι i) (𝟙 (arr i j ij)) ≫ χ le_rfl ij ≅ lApp leftUnitor (arr i j ij)
  /-- The comparisons with the right unitor. -/
  δ {i j : Fin (n + 1)} (ij : i ≤ j) :
    compHom comp (𝟙 (arr i j ij)) (ι j) ≫ χ ij le_rfl ≅ rApp rightUnitor (arr i j ij)

variable {associator leftUnitor rightUnitor}

namespace ArrowString

/-- Strings with the same arrows and comparisons are equal. -/
theorem ext_heq {n : ℕ} {v : Fin (n + 1) → Obj}
    {S S' : ArrowString associator leftUnitor rightUnitor v}
    (arr : ∀ i j ij, S.arr i j ij = S'.arr i j ij)
    (χ : ∀ {i j k} (ij : i ≤ j) (jk : j ≤ k), S.χ ij jk ≍ S'.χ ij jk) (ι : ∀ i, S.ι i ≍ S'.ι i)
    (ω : ∀ {i j k l} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l), S.ω ij jk kl ≍ S'.ω ij jk kl)
    (γ : ∀ {i j} (ij : i ≤ j), S.γ ij ≍ S'.γ ij) (δ : ∀ {i j} (ij : i ≤ j), S.δ ij ≍ S'.δ ij) :
    S = S' := by
  obtain ⟨a, c, _, i, _, o, g, d⟩ := S
  obtain ⟨a', c', _, i', _, o', g', d'⟩ := S'
  obtain rfl : a = a' := by funext i j ij; exact arr i j ij
  obtain rfl : @c = @c' := by funext i j k ij jk; exact eq_of_heq (χ ij jk)
  obtain rfl : i = i' := by funext i; exact eq_of_heq (ι i)
  obtain rfl : @o = @o' := by funext i j k l ij jk kl; exact eq_of_heq (ω ij jk kl)
  obtain rfl : @g = @g' := by funext i j ij; exact eq_of_heq (γ ij)
  obtain rfl : @d = @d' := by funext i j ij; exact eq_of_heq (δ ij)
  rfl

variable {n : ℕ} {v : Fin (n + 1) → Obj} (S : ArrowString associator leftUnitor rightUnitor v)
  {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
  {A : Hom (v i) (v j)} {B : Hom (v j) (v k)} {C : Hom (v k) (v l)} {D : Hom (v l) (v m)}
  (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk) (z : C ⟶ S.arr k l kl) (w : D ⟶ S.arr l m lm)

/-- The end of a composite. -/
abbrev fold : compObj comp A B ⟶ S.arr i k (ij.trans jk) :=
  compHom comp x y ≫ S.χ ij jk

variable {x y} in
/-- The end of a composite of equivalences is an equivalence. -/
theorem isEquivalence_fold (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y) :
    Bicategory.IsEquivalence (S.fold ij jk x y) := by
  obtain ⟨x', ⟨u⟩, ⟨c⟩⟩ := hx
  obtain ⟨y', ⟨u'⟩, ⟨c'⟩⟩ := hy
  let P := comp (v i) (v j) (v k)
  refine IsEquivalence.comp ⟨compHom comp x' y', ⟨?_⟩, ⟨?_⟩⟩ (S.isEquivalence_χ ij jk)
  · exact (P.mapId _).symm ≪≫ P.map₂Iso (Iso.prod u u') ≪≫ P.mapComp (x ×ₘ y) (x' ×ₘ y')
  · exact (P.mapComp (x' ×ₘ y') (x ×ₘ y)).symm ≪≫ P.map₂Iso (Iso.prod c c') ≪≫ P.mapId _

/-- The string on some of the vertices. -/
def comap {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    ArrowString associator leftUnitor rightUnitor (v ∘ θ) where
  arr i j ij := S.arr (θ i) (θ j) (θ.monotone ij)
  χ ij jk := S.χ (θ.monotone ij) (θ.monotone jk)
  isEquivalence_χ ij jk := S.isEquivalence_χ (θ.monotone ij) (θ.monotone jk)
  ι i := S.ι (θ i)
  isEquivalence_ι i := S.isEquivalence_ι (θ i)
  ω ij jk kl := S.ω (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)
  γ ij := S.γ (θ.monotone ij)
  δ ij := S.δ (θ.monotone ij)

/-- The triangle of the associator. -/
abbrev assoc :=
  assocTri associator (S.ω ij jk kl) x y z

/-- The triangle of the three-step reassociation. -/
abbrev leftPath :=
  compTri (tensorTri (S.χ (ij.trans (jk.trans kl)) lm) (S.assoc ij jk kl x y z) (λ_ w))
    (compTri (S.assoc ij (jk.trans kl) lm x (S.fold jk kl y z) w)
      (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (λ_ x) (S.assoc jk kl lm y z w)))

/-- The triangle of the two-step reassociation. -/
abbrev rightPath :=
  compTri (S.assoc (ij.trans jk) kl lm (S.fold ij jk x y) z w)
    (S.assoc ij jk (kl.trans lm) x y (S.fold kl lm z w))

/-- The triangle of the source of a middle unit cell. -/
abbrev middleSource :=
  compTri (S.assoc ij le_rfl jk x (S.ι j) y)
    (tensorTri (S.χ ij jk) (λ_ x) (leftTri leftUnitor (S.γ jk) y))

/-- The triangle of the target of a middle unit cell. -/
abbrev middleTarget :=
  tensorTri (S.χ ij jk) (rightTri rightUnitor (S.δ ij) x) (λ_ y)

/-- The triangle of the source of a left unit cell. -/
abbrev leftSource :=
  compTri (S.assoc le_rfl ij jk (S.ι i) x y)
    (leftTri leftUnitor (S.γ (ij.trans jk)) (S.fold ij jk x y))

/-- The triangle of the target of a left unit cell. -/
abbrev leftTarget :=
  tensorTri (S.χ ij jk) (leftTri leftUnitor (S.γ ij) x) (λ_ y)

/-- The triangle of the source of a right unit cell. -/
abbrev rightSource :=
  compTri (S.assoc ij jk le_rfl x y (S.ι k))
    (tensorTri (S.χ ij jk) (λ_ x) (rightTri rightUnitor (S.δ jk) y))

/-- The triangle of the target of a right unit cell. -/
abbrev rightTarget :=
  rightTri rightUnitor (S.δ (ij.trans jk)) (S.fold ij jk x y)

variable
  (π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
    compHom comp (assocApp associator A B C) (𝟙 D) ≫ assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D))
  (μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B))
  (ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B))
  (ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
      rApp rightUnitor (compObj comp A B))

/-- The pentagonator lies over a string. -/
def PentagonatorOver : Prop :=
  ∀ {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    {A : Hom (v i) (v j)} {B : Hom (v j) (v k)} {C : Hom (v k) (v l)} {D : Hom (v l) (v m)}
    (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk) (z : C ⟶ S.arr k l kl) (w : D ⟶ S.arr l m lm),
    TriangleComm (S.leftPath ij jk kl lm x y z w) (S.rightPath ij jk kl lm x y z w) (π A B C D).hom

/-- The middle unit cells lie over a string. -/
def MiddleUnitOver : Prop :=
  ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) {A : Hom (v i) (v j)} {B : Hom (v j) (v k)}
    (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk),
    TriangleComm (S.middleSource ij jk x y) (S.middleTarget ij jk x y) (μ A B).hom

/-- The left unit cells lie over a string. -/
def LeftUnitOver : Prop :=
  ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) {A : Hom (v i) (v j)} {B : Hom (v j) (v k)}
    (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk),
    TriangleComm (S.leftSource ij jk x y) (S.leftTarget ij jk x y) (ℓ A B).hom

/-- The right unit cells lie over a string. -/
def RightUnitOver : Prop :=
  ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) {A : Hom (v i) (v j)} {B : Hom (v j) (v k)}
    (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk),
    TriangleComm (S.rightSource ij jk x y) (S.rightTarget ij jk x y) (ρ A B).hom

end ArrowString

end StatementNotions.SegalTricategory
