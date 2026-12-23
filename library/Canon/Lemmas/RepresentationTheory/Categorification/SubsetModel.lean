import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Pi

/-!
# Families of modules on the subsets of a two-element set

The fixed-point model of the equivariant cohomology of the Grassmannians `Gr(i, 2)`.  A subset of
a two-element set is given by its indicator pair; a subset with `i` elements has weight
`2 i - 2`.  `SubsetModel.FamB k` is the 2-category with one object for every integer `l`: the
category of families of `k`-modules indexed by the subsets of weight `l` (the zero category
unless `l` is `-2`, `0` or `2`).  Its 1-arrows are functors and its 2-arrows are natural
transformations.

The 1-arrow `spreadHom a b` sends a family on the subsets of weight `a` to the constant family on
the subsets of weight `b` whose value is the product of the given modules.  The 2-arrows between
composites of such 1-arrows used here are given by integer kernels: `scale`, `kern`, `unitK` and
`counitK`.  The file computes their composites and whiskerings.
-/

namespace TwoKacMoody.SubsetModel

open CategoryTheory Bicategory Limits

/-- The weight of a subset of a two-element set, given by its indicator pair. -/
def wt (p : Bool × Bool) : ℤ := 2 * ((p.1.toNat : ℤ) + p.2.toNat) - 2

/-- The subsets of weight `l`. -/
abbrev Idx (l : ℤ) : Type := {p : Bool × Bool // wt p = l}

section LinearMaps

variable {k : Type} [CommRing k] {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
  [Fintype B'] {P : A → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
  {Q : B → Type} [∀ j, AddCommGroup (Q j)] [∀ j, Module k (Q j)]

/-- Multiplication of the `i`-th coordinate by the integer `w i`. -/
def scaleMap (w : A → ℤ) : (∀ i, P i) →ₗ[k] (∀ i, P i) where
  toFun v i := w i • v i
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

/-- The map of functions with integer kernel `w`: `v ↦ ((t, i) ↦ ∑ s, w t s i • v s i)`. -/
def kernMap (w : B' → B → A → ℤ) : (B → ∀ i, P i) →ₗ[k] (B' → ∀ i, P i) where
  toFun v t i := ∑ s, w t s i • v s i
  map_add' _ _ := funext fun _ => funext fun _ => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := funext fun _ => funext fun _ => by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- The map `m ↦ (s ↦ w s • m` in the `i`-th coordinate, `0` elsewhere`)`. -/
def unitMap (w : B → ℤ) (i : A) : P i →ₗ[k] (B → ∀ i', P i') where
  toFun m s := Pi.single i (w s • m)
  map_add' _ _ := funext fun _ => by rw [smul_add, Pi.single_add]; rfl
  map_smul' r _ := funext fun _ => by
    rw [smul_comm, RingHom.id_apply, Pi.smul_apply, ← Pi.single_smul]

/-- The map `v ↦ ∑ i, w i • v i j`. -/
def counitMap (w : A → ℤ) (j : B) : (A → ∀ j', Q j') →ₗ[k] Q j where
  toFun v := ∑ i, w i • v i j
  map_add' _ _ := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [Fintype A] [DecidableEq A] in
@[simp] theorem scaleMap_apply (w : A → ℤ) (v : ∀ i, P i) (i : A) :
    scaleMap (k := k) w v i = w i • v i := rfl

omit [Fintype A] [DecidableEq A] [Fintype B'] in
@[simp] theorem kernMap_apply (w : B' → B → A → ℤ) (v : B → ∀ i, P i) (t : B') (i : A) :
    kernMap (k := k) w v t i = ∑ s, w t s i • v s i := rfl

omit [Fintype A] [Fintype B] in
@[simp] theorem unitMap_apply (w : B → ℤ) (i : A) (m : P i) (s : B) :
    unitMap (k := k) (P := P) w i m s = Pi.single i (w s • m) := rfl

omit [DecidableEq A] [Fintype B] in
@[simp] theorem counitMap_apply (w : A → ℤ) (j : B) (v : A → ∀ j', Q j') :
    counitMap (k := k) w j v = ∑ i, w i • v i j := rfl

omit [Fintype A] [DecidableEq A] in
theorem scaleMap_comp (w w' : A → ℤ) :
    scaleMap (k := k) (P := P) w' ∘ₗ scaleMap w = scaleMap fun i => w' i * w i :=
  LinearMap.ext fun v => funext fun i => by simp [mul_smul]

omit [Fintype A] [DecidableEq A] in
theorem scaleMap_one : scaleMap (k := k) (P := P) (fun _ => 1) = LinearMap.id :=
  LinearMap.ext fun v => funext fun i => by simp

omit [Fintype A] [DecidableEq A] in
theorem kernMap_comp {B'' : Type} (w : B' → B → A → ℤ) (w' : B'' → B' → A → ℤ) :
    kernMap (k := k) (P := P) w' ∘ₗ kernMap w = kernMap fun t s i => ∑ r, w' t r i * w r s i :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp only [LinearMap.comp_apply, kernMap_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem kernMap_sub (w w' : B' → B → A → ℤ) :
    kernMap (k := k) (P := P) w - kernMap w' = kernMap fun t s i => w t s i - w' t s i :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp only [LinearMap.sub_apply, Pi.sub_apply, kernMap_apply, sub_smul,
      Finset.sum_sub_distrib]

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem kernMap_zero : kernMap (k := k) (P := P) (fun (_ : B') (_ : B) _ => 0) = 0 :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp only [kernMap_apply, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply,
      Pi.zero_apply]

omit [Fintype A] [DecidableEq A] in
theorem kernMap_delta [DecidableEq B] :
    kernMap (k := k) (P := P) (fun (t s : B) _ => if t = s then 1 else 0) = LinearMap.id :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp only [kernMap_apply, LinearMap.id_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem kernMap_comp_scaleMap (w : B' → B → A → ℤ) (c : B → ℤ) :
    kernMap (k := k) (P := P) w ∘ₗ scaleMap (P := fun _ : B => ∀ i, P i) c =
      kernMap fun t s i => w t s i * c s :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp [mul_smul]

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem pi_scaleMap_comp_kernMap (w : B' → B → A → ℤ) (c : B' → A → ℤ) :
    (LinearMap.pi fun t => scaleMap (k := k) (P := P) (c t) ∘ₗ LinearMap.proj t) ∘ₗ kernMap w =
      kernMap fun t s i => c t i * w t s i :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp [mul_smul, Finset.smul_sum]

omit [Fintype A] [Fintype B] in
theorem pi_scaleMap_comp_unitMap (w : B → ℤ) (c : B → A → ℤ) (i : A) :
    (LinearMap.pi fun s => scaleMap (k := k) (P := P) (c s) ∘ₗ LinearMap.proj s) ∘ₗ
      unitMap w i = unitMap (fun s => c s i * w s) i :=
  LinearMap.ext fun m => funext fun s => funext fun i' => by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, unitMap_apply,
      scaleMap_apply, mul_smul]
    by_cases h : i' = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

omit [DecidableEq A] [Fintype B] in
theorem counitMap_comp_scaleMap (w : A → ℤ) (c : A → ℤ) (j : B) :
    counitMap (k := k) (Q := Q) w j ∘ₗ scaleMap (P := fun _ : A => ∀ j', Q j') c =
      counitMap (fun i => w i * c i) j :=
  LinearMap.ext fun v => by simp [mul_smul]

omit [Fintype A] in
theorem counitMap_comp_unitMap (w w' : B → ℤ) (i : A) :
    counitMap (k := k) (Q := P) w' i ∘ₗ unitMap w i = (∑ s, w' s * w s) • LinearMap.id :=
  LinearMap.ext fun m => by
    rw [LinearMap.comp_apply, counitMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [unitMap_apply, Pi.single_eq_same, mul_smul]

omit [Fintype A] in
theorem unitMap_comp_counitMap (w w' : B → ℤ) (i : A) :
    unitMap (k := k) (P := P) w' i ∘ₗ counitMap w i =
      kernMap fun t s i' => if i' = i then w' t * w s else 0 :=
  LinearMap.ext fun v => funext fun t => funext fun i' => by
    simp only [LinearMap.comp_apply, counitMap_apply, unitMap_apply, kernMap_apply]
    by_cases h : i' = i
    · subst h; simp [Finset.smul_sum, mul_smul]
    · simp [h]

omit [Fintype B] in
theorem counitMap_comp_pi_unitMap (j : B) :
    counitMap (k := k) (Q := fun _ : B => ∀ i, P i) (fun _ : A => 1) j ∘ₗ
      (LinearMap.pi fun i => unitMap (P := P) (fun _ : B => 1) i ∘ₗ LinearMap.proj i) =
        LinearMap.id :=
  LinearMap.ext fun v => funext fun i' => by
    simp only [LinearMap.comp_apply, counitMap_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      unitMap_apply, one_smul, Finset.sum_apply, LinearMap.id_apply]
    exact (Finset.sum_pi_single i' v Finset.univ).trans (if_pos (Finset.mem_univ i'))

omit [Fintype B] in
theorem pi_counitMap_comp_unitMap (i : A) :
    (LinearMap.pi fun j => counitMap (k := k) (Q := Q) (fun _ : A => 1) j ∘ₗ LinearMap.proj j) ∘ₗ
      unitMap (P := fun _ : A => ∀ j, Q j) (fun _ : B => 1) i = LinearMap.id :=
  LinearMap.ext fun v => funext fun j => by
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, counitMap_apply,
      unitMap_apply, one_smul, LinearMap.id_apply]
    rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h]; rfl)
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem kernMap_comp_pi_scaleMap (w : B' → B → A → ℤ) (c : B → A → ℤ) :
    kernMap (k := k) (P := P) w ∘ₗ (LinearMap.pi fun s => scaleMap (c s) ∘ₗ LinearMap.proj s) =
      kernMap fun t s i => w t s i * c s i :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp [mul_smul]

omit [Fintype A] [DecidableEq A] [Fintype B'] in
theorem scaleMap_comp_kernMap (w : B' → B → A → ℤ) (c : B' → ℤ) :
    scaleMap (k := k) (P := fun _ : B' => ∀ i, P i) c ∘ₗ kernMap w =
      kernMap fun t s i => c t * w t s i :=
  LinearMap.ext fun v => funext fun t => funext fun i => by
    simp [mul_smul, Finset.smul_sum]

end LinearMaps

variable (k : Type) [CommRing k]

/-- Families of `k`-modules indexed by the subsets of weight `l`. -/
abbrev Fam (l : ℤ) : Type 1 := Discrete (Idx l) ⥤ ModuleCat.{0} k

/-- The 2-category of the categories of families, one for every weight. -/
abbrev FamB : Type := InducedBicategory Cat.{0, 1} fun l : ℤ => Cat.of (Fam k l)

/-- A weight as an object of `FamB k`. -/
abbrev ob (l : ℤ) : FamB k := l

variable {k}

/-- The functor underlying a 1-arrow. -/
abbrev functor {a b : ℤ} (f : ob k a ⟶ ob k b) : Fam k a ⥤ Fam k b := f.hom.toFunctor

/-- A 2-arrow is a natural transformation. -/
def homEquiv {a b : ℤ} (f g : ob k a ⟶ ob k b) : (f ⟶ g) ≃ (functor f ⟶ functor g) where
  toFun η := η.hom.toNatTrans
  invFun η := ⟨⟨η⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (a b : FamB k) : Preadditive (a ⟶ b) where
  homGroup f g := (homEquiv (a := a) (b := b) f g).addCommGroup
  add_comp f g h η θ ζ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Preadditive.add_comp (functor (a := a) (b := b) f) (functor (a := a) (b := b) g)
      (functor (a := a) (b := b) h) (homEquiv f g η) (homEquiv f g θ) (homEquiv g h ζ)))
  comp_add f g h η θ ζ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Preadditive.comp_add (functor (a := a) (b := b) f) (functor (a := a) (b := b) g)
      (functor (a := a) (b := b) h) (homEquiv f g η) (homEquiv g h θ) (homEquiv g h ζ)))

instance (a b : FamB k) : Linear k (a ⟶ b) where
  homModule f g := (homEquiv (a := a) (b := b) f g).module k
  smul_comp f g h r η θ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Linear.smul_comp (functor (a := a) (b := b) f) (functor (a := a) (b := b) g)
      (functor (a := a) (b := b) h) r (homEquiv f g η) (homEquiv g h θ)))
  comp_smul f g h η r θ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Linear.comp_smul (functor (a := a) (b := b) f) (functor (a := a) (b := b) g)
      (functor (a := a) (b := b) h) (homEquiv f g η) r (homEquiv g h θ)))

/-- The component of a 2-arrow at a family `M` and a subset `j`, as a linear map. -/
def app {a b : ℤ} {f g : ob k a ⟶ ob k b} (η : f ⟶ g) (M : Fam k a) (j : Idx b) :
    ((functor f).obj M).obj ⟨j⟩ →ₗ[k] ((functor g).obj M).obj ⟨j⟩ :=
  (((homEquiv f g η).app M).app ⟨j⟩).hom

theorem hom_ext {a b : ℤ} {f g : ob k a ⟶ ob k b} {η θ : f ⟶ g}
    (h : ∀ M j, app η M j = app θ M j) : η = θ := by
  apply (homEquiv f g).injective
  ext M ⟨j⟩ : 5
  exact h M j

section App

variable {a b c d : ℤ}

@[simp] theorem app_id (f : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (𝟙 f) M j = LinearMap.id := rfl

@[simp] theorem app_comp {f g h : ob k a ⟶ ob k b} (η : f ⟶ g) (θ : g ⟶ h) (M : Fam k a)
    (j : Idx b) : app (η ≫ θ) M j = app θ M j ∘ₗ app η M j := rfl

@[simp] theorem app_zero (f g : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (0 : f ⟶ g) M j = 0 := rfl

@[simp] theorem app_add {f g : ob k a ⟶ ob k b} (η θ : f ⟶ g) (M : Fam k a) (j : Idx b) :
    app (η + θ) M j = app η M j + app θ M j := rfl

@[simp] theorem app_sub {f g : ob k a ⟶ ob k b} (η θ : f ⟶ g) (M : Fam k a) (j : Idx b) :
    app (η - θ) M j = app η M j - app θ M j := rfl

@[simp] theorem app_neg {f g : ob k a ⟶ ob k b} (η : f ⟶ g) (M : Fam k a) (j : Idx b) :
    app (-η) M j = -app η M j := rfl

@[simp] theorem app_smul {f g : ob k a ⟶ ob k b} (r : k) (η : f ⟶ g) (M : Fam k a) (j : Idx b) :
    app (r • η) M j = r • app η M j := rfl

@[simp] theorem app_whiskerLeft (f : ob k a ⟶ ob k b) {g h : ob k b ⟶ ob k c} (η : g ⟶ h)
    (M : Fam k a) (j : Idx c) : app (f ◁ η) M j = app η ((functor f).obj M) j := rfl

@[simp] theorem app_associator_hom (f : ob k a ⟶ ob k b) (g : ob k b ⟶ ob k c)
    (h : ob k c ⟶ ob k d) (M : Fam k a) (j : Idx d) : app (α_ f g h).hom M j = LinearMap.id :=
  rfl

@[simp] theorem app_associator_inv (f : ob k a ⟶ ob k b) (g : ob k b ⟶ ob k c)
    (h : ob k c ⟶ ob k d) (M : Fam k a) (j : Idx d) : app (α_ f g h).inv M j = LinearMap.id :=
  rfl

@[simp] theorem app_leftUnitor_hom (f : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (λ_ f).hom M j = LinearMap.id := rfl

@[simp] theorem app_leftUnitor_inv (f : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (λ_ f).inv M j = LinearMap.id := rfl

@[simp] theorem app_rightUnitor_hom (f : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (ρ_ f).hom M j = LinearMap.id := rfl

@[simp] theorem app_rightUnitor_inv (f : ob k a ⟶ ob k b) (M : Fam k a) (j : Idx b) :
    app (ρ_ f).inv M j = LinearMap.id := rfl

end App

/-- The 2-arrow with given components. -/
def mkCell {a b : ℤ} {f g : ob k a ⟶ ob k b}
    (φ : ∀ (M : Fam k a) (j : Idx b),
      ((functor f).obj M).obj ⟨j⟩ →ₗ[k] ((functor g).obj M).obj ⟨j⟩)
    (hφ : ∀ {M N : Fam k a} (u : M ⟶ N) (j : Idx b),
      φ N j ∘ₗ (((functor f).map u).app ⟨j⟩).hom = (((functor g).map u).app ⟨j⟩).hom ∘ₗ φ M j) :
    f ⟶ g :=
  (homEquiv f g).symm
    { app := fun M => Discrete.natTrans fun j => ModuleCat.ofHom (φ M j.as)
      naturality := fun M N u => by
        ext ⟨j⟩ : 2
        exact ModuleCat.hom_ext (hφ u j) }

@[simp] theorem app_mkCell {a b : ℤ} {f g : ob k a ⟶ ob k b} (φ hφ) (M : Fam k a) (j : Idx b) :
    app (mkCell (f := f) (g := g) φ hφ) M j = φ M j := rfl

/-- The functor sending a family `M` on the subsets of weight `a` to the constant family on the
subsets of weight `b` with value the product of the `M i`. -/
def spread (a b : ℤ) : Fam k a ⥤ Fam k b where
  obj M := Discrete.functor fun _ : Idx b => ModuleCat.of k (∀ i : Idx a, M.obj ⟨i⟩)
  map f := Discrete.natTrans fun _ => ModuleCat.ofHom
    (LinearMap.pi fun i => (f.app ⟨i⟩).hom ∘ₗ LinearMap.proj i)

/-- The 1-arrow of `spread`. -/
def spreadHom (a b : ℤ) : ob k a ⟶ ob k b := InducedBicategory.mkHom (spread a b).toCatHom

section Kernels

variable (a b b' c : ℤ)

/-- The endomorphism of `spreadHom a b` that multiplies the `i`-th coordinate over `j` by
`w i j`. -/
def scale (w : Bool × Bool → Bool × Bool → ℤ) : spreadHom (k := k) a b ⟶ spreadHom a b :=
  mkCell (fun M j => scaleMap (P := fun i : Idx a => M.obj ⟨i⟩) fun i => w i.1 j.1)
    fun u _ => LinearMap.ext fun v => funext fun i => (map_zsmul (u.app ⟨i⟩).hom _ (v i)).symm

/-- The 2-arrow between two double spreads with kernel `w`: over `l` it sends `v` to the
function `(t, i) ↦ ∑ s, w l t s i • v s i`. -/
def kern (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    spreadHom (k := k) a b ≫ spreadHom b c ⟶ spreadHom a b' ≫ spreadHom b' c :=
  mkCell (fun M l => kernMap (P := fun i : Idx a => M.obj ⟨i⟩)
      fun (t : Idx b') (s : Idx b) i => w l.1 t.1 s.1 i.1)
    fun u _ => LinearMap.ext fun v => funext fun t => funext fun i => by
      change ∑ s : Idx b, _ • (u.app ⟨i⟩).hom (v s i) = (u.app ⟨i⟩).hom (∑ s : Idx b, _ • v s i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_zsmul (u.app ⟨i⟩).hom _ (v s i)).symm

/-- The 2-arrow from the identity to a spread there and back: over `i` it sends `m` to the
function `s ↦ w s i • m` in the `i`-th coordinate. -/
def unitK (w : Bool × Bool → Bool × Bool → ℤ) :
    𝟙 (ob k a) ⟶ spreadHom a b ≫ spreadHom b a :=
  mkCell (fun M i => unitMap (P := fun i : Idx a => M.obj ⟨i⟩) (fun s : Idx b => w s.1 i.1) i)
    fun {M N} u i => LinearMap.ext fun m => funext fun s => funext fun i' => by
      change Pi.single (M := fun i : Idx a => N.obj ⟨i⟩) i
          (w s.1 i.1 • (u.app ⟨i⟩).hom (show M.obj ⟨i⟩ from m)) i' =
        (u.app ⟨i'⟩).hom (Pi.single (M := fun i : Idx a => M.obj ⟨i⟩) i
          (w s.1 i.1 • (show M.obj ⟨i⟩ from m)) i')
      rw [Pi.apply_single (fun i' => (u.app ⟨i'⟩).hom) (fun _ => map_zero _) i _ i', map_zsmul]

/-- The 2-arrow from a spread there and back to the identity: over `j` it sends `v` to
`∑ i, w i j • v i j`. -/
def counitK (w : Bool × Bool → Bool × Bool → ℤ) :
    spreadHom b a ≫ spreadHom a b ⟶ 𝟙 (ob k b) :=
  mkCell (fun M j => counitMap (Q := fun j : Idx b => M.obj ⟨j⟩) (fun i : Idx a => w i.1 j.1) j)
    fun u j => LinearMap.ext fun v => by
      change ∑ i : Idx a, _ • (u.app ⟨j⟩).hom (v i j) = (u.app ⟨j⟩).hom (∑ i : Idx a, _ • v i j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul (u.app ⟨j⟩).hom _ (v i j)).symm

variable {a b b' c}

@[simp] theorem app_scale (w : Bool × Bool → Bool × Bool → ℤ) (M : Fam k a) (j : Idx b) :
    app (scale a b w) M j = scaleMap (P := fun i : Idx a => M.obj ⟨i⟩) fun i => w i.1 j.1 := rfl

@[simp] theorem app_kern (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ)
    (M : Fam k a) (l : Idx c) :
    app (kern a b b' c w) M l = kernMap (P := fun i : Idx a => M.obj ⟨i⟩)
      fun (t : Idx b') (s : Idx b) i => w l.1 t.1 s.1 i.1 := rfl

@[simp] theorem app_unitK (w : Bool × Bool → Bool × Bool → ℤ) (M : Fam k a) (i : Idx a) :
    app (unitK a b w) M i =
      unitMap (P := fun i : Idx a => M.obj ⟨i⟩) (fun s : Idx b => w s.1 i.1) i := rfl

@[simp] theorem app_counitK (w : Bool × Bool → Bool × Bool → ℤ) (M : Fam k b) (j : Idx b) :
    app (counitK a b w) M j =
      counitMap (Q := fun j : Idx b => M.obj ⟨j⟩) (fun i : Idx a => w i.1 j.1) j := rfl

theorem app_whiskerRight_spreadHom {f g : ob k a ⟶ ob k b} (η : f ⟶ g) (M : Fam k a)
    (l : Idx c) : app (η ▷ spreadHom b c) M l =
      LinearMap.pi fun s : Idx b => app η M s ∘ₗ LinearMap.proj s := rfl

theorem scale_comp (w w' : Bool × Bool → Bool × Bool → ℤ) :
    scale (k := k) a b w ≫ scale a b w' = scale a b fun i j => w' i j * w i j :=
  hom_ext fun _ _ => scaleMap_comp _ _

theorem scale_one : scale (k := k) a b (fun _ _ => 1) = 𝟙 _ :=
  hom_ext fun _ _ => scaleMap_one

theorem iterate_scale (w : Bool × Bool → Bool × Bool → ℤ) (n : ℕ) :
    (· ≫ scale (k := k) a b w)^[n] (𝟙 _) = scale a b fun i j => w i j ^ n := by
  induction n with
  | zero => simpa using scale_one.symm
  | succ n ih => rw [Function.iterate_succ_apply', ih, scale_comp]; simp only [pow_succ']

/-- Two kernels that agree on the subsets of the right weights give the same 2-arrow. -/
theorem kern_congr {w w' : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ}
    (h : ∀ (l : Idx c) (t : Idx b') (s : Idx b) (i : Idx a),
      w l.1 t.1 s.1 i.1 = w' l.1 t.1 s.1 i.1) :
    kern (k := k) a b b' c w = kern a b b' c w' :=
  hom_ext fun _ l => by
    rw [app_kern, app_kern]
    exact congrArg kernMap (funext fun t => funext fun s => funext fun i => h l t s i)

theorem kern_comp {b'' : ℤ}
    (w w' : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    kern (k := k) a b b' c w ≫ kern a b' b'' c w' =
      kern a b b'' c fun l t s i => ∑ r : Idx b', w' l t r.1 i * w l r.1 s i :=
  hom_ext fun _ _ => kernMap_comp _ _

theorem kern_sub (w w' : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    kern (k := k) a b b' c w - kern a b b' c w' = kern a b b' c fun l t s i =>
      w l t s i - w' l t s i :=
  hom_ext fun _ _ => kernMap_sub _ _

theorem kern_zero : kern (k := k) a b b' c (fun _ _ _ _ => 0) = 0 :=
  hom_ext fun _ _ => kernMap_zero

theorem kern_delta :
    kern (k := k) a b b c (fun _ t s _ => if t = s then 1 else 0) = 𝟙 _ :=
  hom_ext fun M l => by
    rw [app_kern, app_id]
    exact (congrArg (kernMap (k := k) (P := fun i : Idx a => M.obj ⟨i⟩))
      (funext fun t => funext fun s => funext fun i => by
        simp only [Subtype.ext_iff])).trans kernMap_delta

theorem whiskerLeft_scale_comp_kern (w₀ : Bool × Bool → Bool × Bool → ℤ)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    (spreadHom a b ◁ scale (k := k) b c w₀) ≫ kern a b b' c w =
      kern a b b' c fun l t s i => w l t s i * w₀ s l :=
  hom_ext fun _ _ => kernMap_comp_scaleMap _ _

theorem kern_comp_scale_whiskerRight (w₀ : Bool × Bool → Bool × Bool → ℤ)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    kern (k := k) a b b' c w ≫ (scale a b' w₀ ▷ spreadHom b' c) =
      kern a b b' c fun l t s i => w₀ i t * w l t s i :=
  hom_ext fun _ _ => pi_scaleMap_comp_kernMap _ _

theorem kern_add (w w' : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    kern (k := k) a b b' c w + kern a b b' c w' = kern a b b' c fun l t s i =>
      w l t s i + w' l t s i := by
  have h := kern_sub (k := k) (a := a) (b := b) (b' := b') (c := c)
    (fun l t s i => w l t s i + w' l t s i) w'
  simp only [add_sub_cancel_right] at h
  rw [← h, sub_add_cancel]

theorem sum_kern {ι : Type} (S : Finset ι)
    (w : ι → Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    ∑ n ∈ S, kern (k := k) a b b' c (w n) = kern a b b' c fun l t s i => ∑ n ∈ S, w n l t s i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using kern_zero.symm
  | insert n S hn ih => rw [Finset.sum_insert hn, ih, kern_add]; simp only [Finset.sum_insert hn]

theorem unitK_comp_scale_whiskerRight (w w₀ : Bool × Bool → Bool × Bool → ℤ) :
    unitK (k := k) a b w ≫ (scale a b w₀ ▷ spreadHom b a) = unitK a b fun s i => w₀ i s * w s i :=
  hom_ext fun _ _ => by
    simp only [app_comp, app_whiskerRight_spreadHom, app_unitK, app_scale]
    exact pi_scaleMap_comp_unitMap _ _ _

theorem whiskerLeft_scale_comp_counitK (w w₀ : Bool × Bool → Bool × Bool → ℤ) :
    (spreadHom b a ◁ scale (k := k) a b w₀) ≫ counitK a b w =
      counitK a b fun i j => w i j * w₀ i j :=
  hom_ext fun _ _ => counitMap_comp_scaleMap _ _ _

theorem unitK_comp_counitK_eq_id {w w' : Bool × Bool → Bool × Bool → ℤ}
    (h : ∀ j : Idx b, ∑ s : Idx a, w' s.1 j.1 * w s.1 j.1 = 1) :
    unitK (k := k) b a w ≫ counitK a b w' = 𝟙 _ :=
  hom_ext fun _ j => by
    rw [app_comp, app_unitK, app_counitK, app_id]
    exact (counitMap_comp_unitMap _ _ _).trans (by rw [h j, one_smul])

theorem unitK_comp_counitK_eq_zero {w w' : Bool × Bool → Bool × Bool → ℤ}
    (h : ∀ j : Idx b, ∑ s : Idx a, w' s.1 j.1 * w s.1 j.1 = 0) :
    unitK (k := k) b a w ≫ counitK a b w' = 0 :=
  hom_ext fun _ j => by
    rw [app_comp, app_unitK, app_counitK, app_zero]
    exact (counitMap_comp_unitMap _ _ _).trans (by rw [h j, zero_smul])

theorem counitK_comp_unitK (w w' : Bool × Bool → Bool × Bool → ℤ) :
    counitK (k := k) a b w ≫ unitK b a w' =
      kern b a a b fun l t s i => if i = l then w' t l * w s l else 0 :=
  hom_ext fun M l => by
    rw [app_comp, app_counitK, app_unitK, app_kern]
    exact (unitMap_comp_counitMap _ _ _).trans (congrArg kernMap
      (funext fun t => funext fun s => funext fun i => by simp only [Subtype.ext_iff]))

theorem scale_whiskerRight_comp_kern (w₀ : Bool × Bool → Bool × Bool → ℤ)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    (scale (k := k) a b w₀ ▷ spreadHom b c) ≫ kern a b b' c w =
      kern a b b' c fun l t s i => w l t s i * w₀ i s :=
  hom_ext fun _ _ => kernMap_comp_pi_scaleMap _ _

theorem kern_comp_whiskerLeft_scale (w₀ : Bool × Bool → Bool × Bool → ℤ)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    kern (k := k) a b b' c w ≫ (spreadHom a b' ◁ scale b' c w₀) =
      kern a b b' c fun l t s i => w₀ t l * w l t s i :=
  hom_ext fun _ _ => scaleMap_comp_kernMap _ _

/-- The family with value `k` on every subset. -/
def unitFam (a : ℤ) : Fam k a := Discrete.functor fun _ => ModuleCat.of k k

theorem scale_ne_zero {w : Bool × Bool → Bool × Bool → ℤ} (i : Idx a) (j : Idx b)
    (h : (w i.1 j.1 : k) ≠ 0) : scale (k := k) a b w ≠ 0 := fun h0 => by
  have h1 : scaleMap (k := k) (P := fun _ : Idx a => k) (fun i => w i.1 j.1) (fun _ => 1) i = 0 :=
    congrArg (fun v : Idx a → k => v i)
      (LinearMap.congr_fun (congrArg (fun η => app η (unitFam a) j) h0) _)
  exact h ((zsmul_one _).symm.trans h1)

theorem kern_ne_zero {w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ}
    (l : Idx c) (t : Idx b') (s : Idx b) (i : Idx a) (h : (w l.1 t.1 s.1 i.1 : k) ≠ 0) :
    kern (k := k) a b b' c w ≠ 0 := fun h0 => by
  classical
  have h1 : kernMap (k := k) (P := fun _ : Idx a => k)
      (fun (t : Idx b') (s : Idx b) (i : Idx a) => w l.1 t.1 s.1 i.1)
      (fun s' _ => if s' = s then 1 else 0) t i = 0 :=
    congrArg (fun v : Idx b' → Idx a → k => v t i)
      (LinearMap.congr_fun (congrArg (fun η => app η (unitFam a) l) h0) _)
  refine h ((zsmul_one _).symm.trans (Eq.trans ?_ h1))
  simp only [kernMap_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem id_spreadHom_comp_ne_zero [Nontrivial k] (l : Idx c) (s : Idx b) (i : Idx a) :
    𝟙 (spreadHom (k := k) a b ≫ spreadHom b c) ≠ 0 := by
  rw [← kern_delta]
  exact kern_ne_zero l s s i (by simp)

theorem id_spreadHom_comp_ne_neg (h2 : (2 : k) ≠ 0) (l : Idx c) (s : Idx b) (i : Idx a) :
    𝟙 (spreadHom (k := k) a b ≫ spreadHom b c) ≠ -𝟙 _ := fun h => by
  have h0 : 𝟙 (spreadHom (k := k) a b ≫ spreadHom b c) + 𝟙 _ = 0 := by
    nth_rw 2 [h]
    exact add_neg_cancel _
  rw [← kern_delta, kern_add] at h0
  exact kern_ne_zero l s s i (by simpa [← two_mul] using h2) h0

theorem id_id_ne_zero [Nontrivial k] (j : Idx a) : 𝟙 (𝟙 (ob k a)) ≠ 0 := fun h => by
  have h1 : (LinearMap.id : k →ₗ[k] k) 1 = (0 : k →ₗ[k] k) 1 :=
    LinearMap.congr_fun (congrArg (fun η => app η (unitFam a) j) h) (1 : k)
  exact one_ne_zero h1

theorem scale_const_whiskerRight (n : ℤ) :
    scale (k := k) a b (fun _ _ => n) ▷ spreadHom b c = (n : k) • 𝟙 _ :=
  hom_ext fun M l => LinearMap.ext fun v => funext fun s => funext fun i => by
    rw [app_whiskerRight_spreadHom, app_smul, app_id]
    exact (Int.cast_smul_eq_zsmul k n _).symm

theorem whiskerLeft_scale_const (n : ℤ) :
    spreadHom a b ◁ scale (k := k) b c (fun _ _ => n) = (n : k) • 𝟙 _ :=
  hom_ext fun M l => LinearMap.ext fun v => funext fun s => funext fun i => by
    rw [app_whiskerLeft, app_smul, app_id]
    exact (Int.cast_smul_eq_zsmul k n _).symm

end Kernels

section Adjunction

variable (a b : ℤ)

/-- `spreadHom a b` is left adjoint to `spreadHom b a`: the unit sends `m` over `i` to the
function with value `m` in the `i`-th coordinate, the counit adds the diagonal values. -/
def adjK : Bicategory.Adjunction (spreadHom (k := k) a b) (spreadHom b a) where
  unit := unitK a b fun _ _ => 1
  counit := counitK a b fun _ _ => 1
  left_triangle := hom_ext fun M j => by
    simp only [leftZigzag, bicategoricalComp, app_comp, app_whiskerLeft, app_counitK,
      app_whiskerRight_spreadHom, app_unitK, app_leftUnitor_hom, app_rightUnitor_inv,
      BicategoricalCoherence.assoc_iso, Iso.trans_hom, app_associator_hom, LinearMap.comp_id]
    exact counitMap_comp_pi_unitMap j
  right_triangle := hom_ext fun M j => by
    simp only [rightZigzag, bicategoricalComp, app_comp, app_whiskerLeft, app_counitK,
      app_whiskerRight_spreadHom, app_unitK, app_rightUnitor_hom, app_leftUnitor_inv,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, app_associator_inv,
      LinearMap.comp_id, LinearMap.id_comp]
    exact pi_counitMap_comp_unitMap j

@[simp] theorem adjK_unit : (adjK (k := k) a b).unit = unitK a b fun _ _ => 1 := rfl

@[simp] theorem adjK_counit : (adjK (k := k) a b).counit = counitK a b fun _ _ => 1 := rfl

theorem counit_iterate (w : Bool × Bool → Bool × Bool → ℤ) (n : ℕ) :
    (spreadHom b a ◁ ((· ≫ scale (k := k) a b w)^[n] (𝟙 _))) ≫ (adjK a b).counit =
      counitK a b fun i j => w i j ^ n := by
  rw [iterate_scale, adjK_counit, whiskerLeft_scale_comp_counitK]
  simp only [one_mul]

theorem unit_iterate (w : Bool × Bool → Bool × Bool → ℤ) (n : ℕ) :
    (adjK a b).unit ≫ ((· ≫ scale (k := k) a b w)^[n] (𝟙 _) ▷ spreadHom b a) =
      unitK a b fun s i => w i s ^ n := by
  rw [iterate_scale, adjK_unit, unitK_comp_scale_whiskerRight]
  simp only [mul_one]

end Adjunction

section Singleton

variable {a b : ℤ}

/-- Between two weights with one subset each, unit and counit are mutually inverse. -/
theorem unitK_comp_counitK_one [Unique (Idx a)] :
    unitK (k := k) b a (fun _ _ => 1) ≫ counitK a b (fun _ _ => 1) = 𝟙 _ :=
  unitK_comp_counitK_eq_id fun _ => by rw [Fintype.sum_unique, mul_one]

theorem counitK_comp_unitK_one [Subsingleton (Idx a)] [Subsingleton (Idx b)] :
    counitK (k := k) a b (fun _ _ => 1) ≫ unitK b a (fun _ _ => 1) = 𝟙 _ := by
  rw [counitK_comp_unitK, ← kern_delta]
  exact kern_congr fun l t s i => by
    rw [if_pos (congrArg Subtype.val (Subsingleton.elim i l)),
      if_pos (congrArg Subtype.val (Subsingleton.elim t s)), mul_one]

/-- The weight `2` has one subset, the whole set. -/
instance uniqueIdxTwo : Unique (Idx 2) where
  default := ⟨(true, true), by decide⟩
  uniq p := Subtype.ext ((by decide : ∀ q : Bool × Bool, wt q = 2 → q = (true, true)) p.1 p.2)

/-- The weight `-2` has one subset, the empty set. -/
instance uniqueIdxNegTwo : Unique (Idx (-2)) where
  default := ⟨(false, false), by decide⟩
  uniq p := Subtype.ext ((by decide : ∀ q : Bool × Bool, wt q = -2 → q = (false, false)) p.1 p.2)

end Singleton

section Sigma

variable (μ l ρ ρ' : ℤ)

theorem sigma_eq (w : Bool × Bool → Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    (ρ_ _).inv ≫ ((spreadHom l μ ≫ spreadHom μ ρ) ◁ (adjK ρ ρ').unit) ⊗≫
      (spreadHom l μ ◁ (kern μ ρ l ρ' w ▷ spreadHom ρ' ρ)) ⊗≫
      ((adjK μ l).counit ▷ (spreadHom l ρ' ≫ spreadHom ρ' ρ)) ⊗≫ (λ_ _).hom =
    kern (k := k) l μ ρ' ρ fun r q s t => w q t r s :=
  hom_ext fun M r => by
    simp only [bicategoricalComp, app_comp, app_whiskerLeft, adjK_unit, adjK_counit,
      app_rightUnitor_inv, app_leftUnitor_hom, app_unitK, app_counitK, app_kern,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.id_whiskerRight, Bicategory.whiskerRight_comp, app_whiskerRight_spreadHom,
      app_associator_hom, app_associator_inv, app_id, LinearMap.comp_id, LinearMap.id_comp]
    refine LinearMap.ext fun (v : Idx μ → ∀ i : Idx l, M.obj ⟨i⟩) =>
      funext fun s => funext fun t => ?_
    change ∑ q : Idx μ, (1 : ℤ) • (∑ r' : Idx ρ, w s.1 t.1 r'.1 q.1 •
      (Pi.single (M := fun _ : Idx ρ => Idx μ → ∀ i : Idx l, M.obj ⟨i⟩) r ((1 : ℤ) • v) r') q) t =
        ∑ q : Idx μ, w s.1 t.1 r.1 q.1 • v q t
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [one_smul, one_smul, Finset.sum_eq_single r (fun r' _ h => by
      rw [Pi.single_eq_of_ne h]; exact smul_zero _) (fun h => absurd (Finset.mem_univ r) h),
      Pi.single_eq_same]
    rfl

end Sigma

section Zero

theorem wt_mem (p : Bool × Bool) : wt p = -2 ∨ wt p = 0 ∨ wt p = 2 := by
  revert p; decide

theorem isEmpty_idx {l : ℤ} (h₁ : l ≠ -2) (h₂ : l ≠ 0) (h₃ : l ≠ 2) : IsEmpty (Idx l) :=
  ⟨fun p => by
    rcases wt_mem p.1 with h | h | h
    · exact h₁ (p.2.symm.trans h)
    · exact h₂ (p.2.symm.trans h)
    · exact h₃ (p.2.symm.trans h)⟩

theorem isEmpty_idx_one : IsEmpty (Idx 1) := isEmpty_idx (by decide) (by decide) (by decide)

theorem isEmpty_idx_or {μ c : ℤ} (h : 4 < c - μ) : IsEmpty (Idx μ) ∨ IsEmpty (Idx c) := by
  by_contra hne
  rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hne
  obtain ⟨⟨p⟩, ⟨q⟩⟩ := hne
  have hp := wt_mem p.1
  have hq := wt_mem q.1
  have hp' := p.2
  have hq' := q.2
  omega

/-- A 1-arrow whose values are zero modules is a zero object. -/
theorem isZero_of_subsingleton {a b : ℤ} (f : ob k a ⟶ ob k b)
    (h : ∀ (M : Fam k a) (j : Idx b), Subsingleton (((functor f).obj M).obj ⟨j⟩)) : IsZero f where
  unique_to g := ⟨⟨⟨0⟩, fun η => hom_ext fun M j => LinearMap.ext fun v => by
    have := h M j
    rw [Subsingleton.elim v 0, map_zero, map_zero]⟩⟩
  unique_from g := ⟨⟨⟨0⟩, fun η => hom_ext fun M j => LinearMap.ext fun v =>
    (h M j).elim _ _⟩⟩

theorem isZero_of_isEmpty {a b : ℤ} [IsEmpty (Idx b)] (f : ob k a ⟶ ob k b) : IsZero f :=
  isZero_of_subsingleton f fun _ j => isEmptyElim j

theorem isZero_spreadHom_comp_of_or (a b c : ℤ)
    (h : IsEmpty (Idx a) ∨ IsEmpty (Idx b) ∨ IsEmpty (Idx c)) :
    IsZero (spreadHom (k := k) a b ≫ spreadHom b c) :=
  isZero_of_subsingleton _ fun M j => by
    rcases h with h | h | h
    · exact inferInstanceAs (Subsingleton (Idx b → ∀ i : Idx a, M.obj ⟨i⟩))
    · exact inferInstanceAs (Subsingleton (Idx b → ∀ i : Idx a, M.obj ⟨i⟩))
    · exact isEmptyElim j

theorem isZero_spreadHom_comp (a b c : ℤ) [h : IsEmpty (Idx b)] :
    IsZero (spreadHom (k := k) a b ≫ spreadHom b c) :=
  isZero_spreadHom_comp_of_or a b c (Or.inr (Or.inl h))

theorem isZero_spreadHom_comp_comp_of_or (μ a b c : ℤ)
    (h : IsEmpty (Idx μ) ∨ IsEmpty (Idx a) ∨ IsEmpty (Idx b) ∨ IsEmpty (Idx c)) :
    IsZero (spreadHom (k := k) μ a ≫ spreadHom a b ≫ spreadHom b c) :=
  isZero_of_subsingleton _ fun M j => by
    rcases h with h | h | h | h
    · exact inferInstanceAs (Subsingleton (Idx b → Idx a → ∀ i : Idx μ, M.obj ⟨i⟩))
    · exact inferInstanceAs (Subsingleton (Idx b → Idx a → ∀ i : Idx μ, M.obj ⟨i⟩))
    · exact inferInstanceAs (Subsingleton (Idx b → Idx a → ∀ i : Idx μ, M.obj ⟨i⟩))
    · exact isEmptyElim j

theorem isZero_spreadHom_comp_comp (μ a b c : ℤ) (h : IsEmpty (Idx μ) ∨ IsEmpty (Idx c)) :
    IsZero (spreadHom (k := k) μ a ≫ spreadHom a b ≫ spreadHom b c) :=
  isZero_spreadHom_comp_comp_of_or μ a b c
    (h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr h)))

end Zero

section Model

/-- The equivariant parameter of the element added in passing from the subset `p` to the subset
`q`, for the parameters `(1, 0)`: it is `1` when the first element lies in `q` and not in `p`,
and `0` otherwise. -/
def chi (p q : Bool × Bool) : ℤ := if q.1 && !p.1 then 1 else 0

/-- The coefficients of the dual basis of `1, c` for the two values `c = 0, 1`. -/
def dualK (j : ℕ) (c : ℤ) : ℤ := if j = 0 then 1 - c else 2 * c - 1

theorem sum_idx (m : ℤ) (f : Bool × Bool → ℤ) :
    ∑ r : Idx m, f r.1 = ∑ p : Bool × Bool, if wt p = m then f p else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem chi_quadratic : ∀ i l s : Bool × Bool, wt l = wt i + 4 →
    ∑ r : Bool × Bool,
      (if wt r = wt i + 2 then (chi r l - chi i r) * (chi s l - chi i s) else 0) = 0 := by
  decide

theorem chi_dot_left : ∀ i l s t : Bool × Bool, wt s = wt i + 2 → wt t = wt i + 2 →
    wt l = wt i + 4 →
    (chi s l - chi i s) * chi s l - chi i t * (chi s l - chi i s) = if t = s then 1 else 0 := by
  decide

theorem chi_dot_right : ∀ i l s t : Bool × Bool, wt s = wt i + 2 → wt t = wt i + 2 →
    wt l = wt i + 4 →
    chi t l * (chi s l - chi i s) - (chi s l - chi i s) * chi i s = if t = s then 1 else 0 := by
  decide

variable {μ ν ν' ρ : ℤ}

/-- The dot: multiplication by the parameter of the added element. -/
abbrev dotK (a b : ℤ) : spreadHom (k := k) a b ⟶ spreadHom a b := scale a b chi

/-- The crossing: the divided difference. -/
abbrev crossK (a b b' c : ℤ) :
    spreadHom (k := k) a b ≫ spreadHom b c ⟶ spreadHom a b' ≫ spreadHom b' c :=
  kern a b b' c fun l _ s i => chi s l - chi i s

theorem crossK_comp_crossK (h₁ : μ + 2 = ν) (h₂ : ν + 2 = ρ) :
    crossK (k := k) μ ν' ν ρ ≫ crossK μ ν ν' ρ = 0 := by
  rw [kern_comp, ← kern_zero]
  refine kern_congr fun l t s i => ?_
  rw [sum_idx ν fun r => (chi r l.1 - chi i.1 r) * (chi s.1 l.1 - chi i.1 s.1)]
  have h := chi_quadratic i.1 l.1 s.1 (by rw [l.2, i.2]; omega)
  rw [i.2, h₁] at h
  exact h

theorem dotK_crossK_left (h₁ : μ + 2 = ν) (h₂ : ν + 2 = ρ) :
    (spreadHom μ ν ◁ dotK ν ρ) ≫ crossK (k := k) μ ν ν ρ -
      crossK μ ν ν ρ ≫ (dotK μ ν ▷ spreadHom ν ρ) = 𝟙 _ := by
  rw [whiskerLeft_scale_comp_kern, kern_comp_scale_whiskerRight, kern_sub, ← kern_delta]
  exact kern_congr fun l t s i => chi_dot_left i.1 l.1 s.1 t.1 (by rw [s.2, i.2]; omega)
    (by rw [t.2, i.2]; omega) (by rw [l.2, i.2]; omega)

theorem dotK_crossK_right (h₁ : μ + 2 = ν) (h₂ : ν + 2 = ρ) :
    (dotK μ ν ▷ spreadHom ν ρ) ≫ crossK (k := k) μ ν ν ρ -
      crossK μ ν ν ρ ≫ (spreadHom μ ν ◁ dotK ν ρ) = -𝟙 _ := by
  rw [← neg_sub, scale_whiskerRight_comp_kern, kern_comp_whiskerLeft_scale, kern_sub,
    ← kern_delta]
  exact congrArg Neg.neg (kern_congr fun l t s i => chi_dot_right i.1 l.1 s.1 t.1
    (by rw [s.2, i.2]; omega) (by rw [t.2, i.2]; omega) (by rw [l.2, i.2]; omega))

theorem dualK_row : ∀ i < 2, ∀ j < 2, ∀ q : Bool × Bool, wt q = 2 →
    ∑ s : Bool × Bool, (if wt s = 0 then chi s q ^ j * dualK i (chi s q) else 0) =
      if i = j then 1 else 0 := by
  decide

theorem dualK_row_sum : ∀ l i t s : Bool × Bool, wt l = 2 → wt i = 2 → wt t = 0 → wt s = 0 →
    ∑ j ∈ Finset.range 2, (if i = l then dualK j (chi t l) * chi s l ^ j else 0) =
      if t = s then 1 else 0 := by
  decide

theorem dualK_col : ∀ i < 2, ∀ j < 2, ∀ q : Bool × Bool, wt q = -2 →
    ∑ s : Bool × Bool, (if wt s = 0 then dualK j (chi q s) * chi q s ^ i else 0) =
      if i = j then 1 else 0 := by
  decide

theorem dualK_col_sum : ∀ l i t s : Bool × Bool, wt l = -2 → wt i = -2 → wt t = 0 → wt s = 0 →
    ∑ j ∈ Finset.range 2, (if i = l then chi l t ^ j * dualK j (chi l s) else 0) =
      if t = s then 1 else 0 := by
  decide

theorem chi_sigma : ∀ l t s : Bool × Bool, wt l = 0 → wt t = -2 → wt s = -2 →
    ∑ r : Bool × Bool, (if wt r = 2 then (chi l r - chi t l) * (chi l r - chi s l) else 0) =
      if t = s then 1 else 0 := by
  decide

theorem chi_sigma' : ∀ l t s : Bool × Bool, wt l = 0 → wt t = 2 → wt s = 2 →
    ∑ r : Bool × Bool, (if wt r = -2 then (chi l t - chi r l) * (chi l s - chi r l) else 0) =
      if t = s then 1 else 0 := by
  decide

section Rho

variable {a b b' : ℤ}

/-- In weight `2` the powers of the dot composed with the counit have a dual family. -/
theorem unitK_comp_counitK_row (ha : a = 0) (hb : b = 2) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    unitK (k := k) b a (fun s q => dualK i (chi s q)) ≫ counitK a b (fun p q => chi p q ^ j) =
      if i = j then 𝟙 _ else 0 := by
  split_ifs with h
  · exact unitK_comp_counitK_eq_id fun q => by
      rw [sum_idx a fun s => chi s q.1 ^ j * dualK i (chi s q.1), ha]
      exact (dualK_row i hi j hj q.1 (q.2.trans hb)).trans (if_pos h)
  · exact unitK_comp_counitK_eq_zero fun q => by
      rw [sum_idx a fun s => chi s q.1 ^ j * dualK i (chi s q.1), ha]
      exact (dualK_row i hi j hj q.1 (q.2.trans hb)).trans (if_neg h)

theorem sum_counitK_comp_unitK_row (ha : a = 0) (hb : b = 2) :
    ∑ j ∈ Finset.range 2, counitK (k := k) a b (fun p q => chi p q ^ j) ≫
      unitK b a (fun s q => dualK j (chi s q)) = 𝟙 _ := by
  simp only [counitK_comp_unitK]
  rw [sum_kern, ← kern_delta]
  exact kern_congr fun l t s i => dualK_row_sum l.1 i.1 t.1 s.1 (l.2.trans hb) (i.2.trans hb)
    (t.2.trans ha) (s.2.trans ha)

/-- In weight `-2` the unit composed with the powers of the dot has a dual family. -/
theorem unitK_comp_counitK_col (ha : a = -2) (hb : b = 0) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    unitK (k := k) a b (fun s q => chi q s ^ i) ≫ counitK b a (fun p q => dualK j (chi q p)) =
      if i = j then 𝟙 _ else 0 := by
  split_ifs with h
  · exact unitK_comp_counitK_eq_id fun q => by
      rw [sum_idx b fun s => dualK j (chi q.1 s) * chi q.1 s ^ i, hb]
      exact (dualK_col i hi j hj q.1 (q.2.trans ha)).trans (if_pos h)
  · exact unitK_comp_counitK_eq_zero fun q => by
      rw [sum_idx b fun s => dualK j (chi q.1 s) * chi q.1 s ^ i, hb]
      exact (dualK_col i hi j hj q.1 (q.2.trans ha)).trans (if_neg h)

theorem sum_counitK_comp_unitK_col (ha : a = -2) (hb : b = 0) :
    ∑ j ∈ Finset.range 2, counitK (k := k) b a (fun p q => dualK j (chi q p)) ≫
      unitK a b (fun s q => chi q s ^ j) = 𝟙 _ := by
  simp only [counitK_comp_unitK]
  rw [sum_kern, ← kern_delta]
  exact kern_congr fun l t s i => dualK_col_sum l.1 i.1 t.1 s.1 (l.2.trans ha) (i.2.trans ha)
    (t.2.trans hb) (s.2.trans hb)

/-- In weight `0` the 2-arrow `σ` built from the crossing is invertible. -/
theorem isIso_kern_sigma (ha : a = 0) (hb : b = -2) (hb' : b' = 2) :
    IsIso (kern (k := k) a b b' a fun l t s _ => chi l t - chi s l) :=
  ⟨kern a b' b a fun l t s _ => chi l s - chi t l, by
    rw [kern_comp, ← kern_delta]
    exact kern_congr fun l t s i => by
      rw [sum_idx b' fun r => (chi l.1 r - chi t.1 l.1) * (chi l.1 r - chi s.1 l.1), hb']
      exact chi_sigma l.1 t.1 s.1 (l.2.trans ha) (t.2.trans hb) (s.2.trans hb), by
    rw [kern_comp, ← kern_delta]
    exact kern_congr fun l t s i => by
      rw [sum_idx b fun r => (chi l.1 t.1 - chi r l.1) * (chi l.1 s.1 - chi r l.1), hb]
      exact chi_sigma' l.1 t.1 s.1 (l.2.trans ha) (t.2.trans hb') (s.2.trans hb')⟩

end Rho

theorem dotK_comp_dotK (a b : ℤ) : dotK (k := k) a b ≫ dotK a b = dotK a b :=
  (scale_comp _ _).trans (congrArg (scale a b) (funext fun p => funext fun q => by
    unfold chi; split_ifs <;> rfl))

theorem chi_pow_succ (p q : Bool × Bool) (n : ℕ) : chi p q ^ (n + 1) = chi p q := by
  unfold chi; split_ifs <;> simp

end Model

end TwoKacMoody.SubsetModel
