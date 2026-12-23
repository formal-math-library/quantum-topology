/-
Prefactorization algebras cut out of a single module by submodules.
-/
import Canon.FieldTheory.Prefactorization

/-!
# Prefactorization algebras of submodules

A family of submodules `S U p` of one module, growing with `U`, together with a differential of
degree one and a bilinear product that behave on it as a prefactorization algebra does, gives
one. Examples are built in this way.

## Main definitions

* `PrefactorizationAlgebra.SubmoduleData`: the module, the submodules and the operations.
* `PrefactorizationAlgebra.SubmoduleData.algebra`: the prefactorization algebra.
-/

universe u w

open CategoryTheory TopologicalSpace

namespace PrefactorizationAlgebra

/-- A module with a differential, a product and, for each open and each degree, a submodule, such
that the submodules form a prefactorization algebra with inclusions as extension maps. -/
structure SubmoduleData (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X] where
  /-- The ambient module. -/
  E : Type u
  [addCommGroup : AddCommGroup E]
  [module : Module R E]
  /-- The elements of an open in a degree. -/
  S : Opens X → ℤ → Submodule R E
  /-- The differential. -/
  δ : E →ₗ[R] E
  /-- The product. -/
  m : E →ₗ[R] E →ₗ[R] E
  /-- The unit. -/
  one : E
  mono : ∀ {U V : Opens X}, U ≤ V → ∀ p, S U p ≤ S V p
  δ_mem : ∀ {U : Opens X} {p q : ℤ}, p + 1 = q → ∀ {x}, x ∈ S U p → δ x ∈ S U q
  δ_δ : ∀ {U : Opens X} {p : ℤ} {x}, x ∈ S U p → δ (δ x) = 0
  m_mem : ∀ {U V W : Opens X}, U ≤ W → V ≤ W → Disjoint U V → ∀ {p q r : ℤ}, p + q = r →
    ∀ {x y}, x ∈ S U p → y ∈ S V q → m x y ∈ S W r
  one_mem : one ∈ S ⊥ 0
  leibniz : ∀ {U V : Opens X}, Disjoint U V → ∀ {p q : ℤ} {x y}, x ∈ S U p → y ∈ S V q →
    δ (m x y) = m (δ x) y + p.negOnePow • m x (δ y)
  comm : ∀ {U V : Opens X}, Disjoint U V → ∀ {p q : ℤ} {x y}, x ∈ S U p → y ∈ S V q →
    m x y = (p * q).negOnePow • m y x
  assoc : ∀ {U V W : Opens X}, Disjoint U V → Disjoint V W → Disjoint U W →
    ∀ {p q r : ℤ} {x y z}, x ∈ S U p → y ∈ S V q → z ∈ S W r → m (m x y) z = m x (m y z)
  one_m : ∀ {U : Opens X} {p : ℤ} {x}, x ∈ S U p → m one x = x

namespace SubmoduleData

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X] (D : SubmoduleData R X)

instance : AddCommGroup D.E := D.addCommGroup

instance : Module R D.E := D.module

/-- The complex of an open. -/
def complex (U : Opens X) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of R (D.S U p))
    (fun _ => ModuleCat.ofHom (D.δ.restrict fun _ hx => D.δ_mem rfl hx))
    (fun p => by ext x; exact D.δ_δ x.2)

/-- The differential of `complex` is the restriction of that of the ambient module. -/
theorem complex_d (U : Opens X) (p : ℤ) (x : D.S U p) :
    Subtype.val (show D.S U (p + 1) from (D.complex U).d p (p + 1) x) = D.δ x.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

/-- The inclusion of the complex of an open in that of a larger one. -/
def extendHom {U V : Opens X} (h : U ≤ V) : D.complex U ⟶ D.complex V where
  f p := ModuleCat.ofHom (Submodule.inclusion (D.mono h p))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext x
    exact Subtype.ext
      ((D.complex_d V i (Submodule.inclusion (D.mono h i) x)).trans (D.complex_d U i x).symm)

/-- The product of two disjoint opens inside a third. -/
def product {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) : D.S U p →ₗ[R] D.S V q →ₗ[R] D.S W r :=
  LinearMap.mk₂ R (fun x y => ⟨D.m x y, D.m_mem hU hV h hr x.2 y.2⟩)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)

/-- The prefactorization algebra of the data. -/
def algebra : PrefactorizationAlgebra.{u} R X where
  obj := D.complex
  extend := D.extendHom
  extend_refl U := by ext p x; rfl
  extend_trans h h' := by ext p x; rfl
  mul := D.product
  one := ⟨D.one, D.one_mem⟩
  d_mul := by
    intro U V W hU hV h p q r hr a b
    refine Subtype.ext ((D.complex_d W r _).trans ?_)
    refine (D.leibniz h a.2 b.2).trans ?_
    rw [← D.complex_d U p a, ← D.complex_d V q b]
    rfl
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm := by
    intro U V W hU hV h p q r hr a b
    exact Subtype.ext (D.comm h a.2 b.2)
  mul_assoc := by
    intro U V W S S' T hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' p q r pq qr t hpq hqr ht a b c
    exact Subtype.ext (D.assoc hUV hVW (hSW.mono_left hU) a.2 b.2 c.2)
  one_mul := by
    intro U W hU p a
    exact Subtype.ext (D.one_m a.2)

/-- The iterated product of finitely many elements of the ambient module, bracketed to the
right, starting from the unit. -/
def iteratedProduct : ∀ {k : ℕ}, (Fin k → D.E) → D.E
  | 0, _ => D.one
  | _ + 1, a => D.m (a 0) (iteratedProduct fun i => a i.succ)

/-- The product of a finite family in the algebra is the iterated product. -/
theorem algebra_prod_val {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, D.S (U i) (p i)) :
    Subtype.val (show D.S W r from D.algebra.prod U hU h hr a) =
      D.iteratedProduct fun i => (a i : D.E) := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    simp only [prod, iteratedProduct]
    rfl
  | succ k ih =>
    simp only [prod, iteratedProduct]
    exact congrArg (D.m (a 0 : D.E)) (ih _ _ _ _ fun i => a i.succ)

end SubmoduleData

end PrefactorizationAlgebra
