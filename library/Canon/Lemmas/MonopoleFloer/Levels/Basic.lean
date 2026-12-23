/-
Complexes with a basis that has levels, and maps that raise the levels by a bounded amount.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Complexes with levels

The generators of a Floer complex have degrees modulo an integer `N`.  The functional has a value at
a generator after the choice of an integer with the class of its degree; this value is its level in
this integer.  Chain maps between the complexes of two data raise the levels by an amount that
depends on the distance of the data.  The complexes have an action of degree minus two, which may be
zero.

## Main definitions

* `MonopoleFloer.LevelComplex N R`: complexes over `R` with degrees modulo `N` and real levels.
* `MonopoleFloer.LevelComplex.IsClose S c η K K'`: homotopy equivalences in the degrees of `S` which
  raise levels by at most `η`.
* `MonopoleFloer.LevelComplex.IsCorrespondence C K S a J`: the map `J` identifies the parts of
  levels at most `a`.
* `MonopoleFloer.LevelComplex.IsHomologyEquiv C K S a₁ a T`: the map `T` is an isomorphism of the
  homologies in the inner degrees of `S`.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

/-- A complex with a basis, whose members have degrees modulo `N`, and levels in the integers of the
class of the degree.  The differential lowers the degree by one, and an action lowers it by two. -/
structure LevelComplex (N : ℕ) (R : Type*) [CommRing R] where
  /-- The basis. -/
  Generator : Type
  /-- The degrees. -/
  degree : Generator → ZMod N
  /-- The level of a generator in an integer with the class of its degree. -/
  level : Generator → ℤ → ℝ
  /-- The differential. -/
  differential : Module.End R (Generator →₀ R)
  /-- The action. -/
  action : Module.End R (Generator →₀ R)
  differential_mem (x : Generator) :
    differential (single x 1) ∈ supported R R {y | degree y = degree x - 1}
  action_mem (x : Generator) : action (single x 1) ∈ supported R R {y | degree y = degree x - 2}
  differential_differential (x : Generator →₀ R) : differential (differential x) = 0
  action_differential (x : Generator →₀ R) : action (differential x) = differential (action x)

namespace LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

section Homology

variable (K : LevelComplex N R)

/-- The chains of degree `k`. -/
def chains (k : ℤ) : Submodule R (K.Generator →₀ R) := supported R R {x | K.degree x = k}

/-- The chains of degree `k` and of levels at most `a`. -/
def chainsBelow (k : ℤ) (a : ℝ) : Submodule R (K.Generator →₀ R) :=
  supported R R {x | K.degree x = k ∧ K.level x k ≤ a}

/-- The cycles of degree `k`. -/
def cycles (k : ℤ) : Submodule R (K.Generator →₀ R) := LinearMap.ker K.differential ⊓ K.chains k

/-- The homology in degree `k`. -/
def homology (k : ℤ) : ModuleCat R :=
  letI : AddCommGroup ↥(K.cycles k) := Submodule.addCommGroup _
  ModuleCat.of R (↥(K.cycles k) ⧸ (LinearMap.range K.differential).submoduleOf (K.cycles k))

/-- The homology in all degrees. -/
def totalHomology : ModuleCat R :=
  letI : AddCommGroup ↥(LinearMap.ker K.differential) := Submodule.addCommGroup _
  ModuleCat.of R (↥(LinearMap.ker K.differential) ⧸
    (LinearMap.range K.differential).submoduleOf (LinearMap.ker K.differential))

end Homology

/-- The map `F` is a chain map in the degrees of `S`, it commutes with the action on the homology,
and it raises levels by at most `η`, up to the level `c`. -/
structure IsChainMap (K K' : LevelComplex N R) (S : Set ℤ) (c η : ℝ)
    (F : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)) : Prop where
  mem_chains {k} (hk : k ∈ S) {x} (hx : x ∈ K.chains k) : F x ∈ K'.chains k
  map_differential {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) {x} (hx : x ∈ K.chains k) :
    F (K.differential x) = K'.differential (F x)
  map_action {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k - 2 ∈ S) {x} (hx : x ∈ K.cycles k) :
    ∃ y ∈ K'.chains (k - 1), F (K.action x) - K'.action (F x) = K'.differential y
  mem_chainsBelow {k} (hk : k ∈ S) {a} (ha : a + η ≤ c) {x} (hx : x ∈ K.chainsBelow k a) :
    F x ∈ K'.chainsBelow k (a + η)

/-- The map `H` is a homotopy between `T` and the identity in the degrees of `S`, and it raises
levels by at most `η`, up to the level `c`. -/
structure IsHomotopy (K : LevelComplex N R) (S : Set ℤ) (c η : ℝ)
    (T H : Module.End R (K.Generator →₀ R)) : Prop where
  mem_chains {k} (hk : k ∈ S) (hk' : k + 1 ∈ S) {x} (hx : x ∈ K.chains k) : H x ∈ K.chains (k + 1)
  sub_eq {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {x} (hx : x ∈ K.chains k) :
    T x - x = K.differential (H x) + H (K.differential x)
  mem_chainsBelow {k} (hk : k ∈ S) (hk' : k + 1 ∈ S) {a} (ha : a + η ≤ c) {x}
    (hx : x ∈ K.chainsBelow k a) : H x ∈ K.chainsBelow (k + 1) (a + η)

/-- Two complexes are *close* in the degrees of `S` and up to the level `c`: there are homotopy
equivalences which raise levels by at most `η`, and their homotopies by at most `2 * η`. -/
def IsClose (S : Set ℤ) (c η : ℝ) (K K' : LevelComplex N R) : Prop :=
  ∃ F G H H', IsChainMap K K' S c η F ∧ IsChainMap K' K S c η G ∧
    IsHomotopy K S c (2 * η) (G ∘ₗ F) H ∧ IsHomotopy K' S c (2 * η) (F ∘ₗ G) H'

/-- The map `J` identifies the parts of levels at most `a` of two complexes in the degrees of `S`,
up to an error of one in the levels. -/
structure IsCorrespondence (C K : LevelComplex N R) (S : Set ℤ) (a : ℝ)
    (J : (C.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)) : Prop where
  mem_chainsBelow {k} (hk : k ∈ S) {b} (hb : b ≤ a) {x} (hx : x ∈ C.chainsBelow k b) :
    J x ∈ K.chainsBelow k (b + 1)
  map_differential {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) {x} (hx : x ∈ C.chainsBelow k a) :
    J (C.differential x) = K.differential (J x)
  map_action {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k - 2 ∈ S) {x} (hx : x ∈ C.chainsBelow k a)
    (h : C.differential x = 0) :
    ∃ y ∈ K.chains (k - 1), J (C.action x) - K.action (J x) = K.differential y
  injOn {k} (hk : k ∈ S) : Set.InjOn J (C.chainsBelow k a)
  exists_eq {k} (hk : k ∈ S) {b} (hb : b ≤ a - 1) {y} (hy : y ∈ K.chainsBelow k b) :
    ∃ x ∈ C.chainsBelow k (b + 1), J x = y

/-- The map `T` is an isomorphism of the homologies in the inner degrees of `S`, and it commutes
there with the actions.  It is a chain map on the chains of levels at most `a`, and the cycles of
levels at most `a₁` represent all classes. -/
structure IsHomologyEquiv (C K : LevelComplex N R) (S : Set ℤ) (a₁ a : ℝ)
    (T : (C.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)) : Prop where
  mem_chains {k} (hk : k ∈ S) {x} (hx : x ∈ C.chainsBelow k a) : T x ∈ K.chains k
  map_differential {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) {x} (hx : x ∈ C.chainsBelow k a) :
    T (C.differential x) = K.differential (T x)
  map_action {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k - 2 ∈ S) {x} (hx : x ∈ C.chainsBelow k a)
    (h : C.differential x = 0) :
    ∃ y ∈ K.chains (k - 1), T (C.action x) - K.action (T x) = K.differential y
  exists_below {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {x} (hx : x ∈ C.cycles k) :
    ∃ y ∈ C.chains (k + 1), x - C.differential y ∈ C.chainsBelow k a₁
  range_iff {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {x}
    (hx : x ∈ C.chainsBelow k a₁) (h : C.differential x = 0) :
    T x ∈ LinearMap.range K.differential ↔ x ∈ LinearMap.range C.differential
  exists_sub_eq {k} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {y} (hy : y ∈ K.cycles k) :
    ∃ x ∈ C.chainsBelow k a₁, C.differential x = 0 ∧ T x - y ∈ LinearMap.range K.differential

variable {K K' : LevelComplex N R} {S T : Set ℤ} {c c' η η' : ℝ}

theorem chainsBelow_mono (K : LevelComplex N R) (k : ℤ) {a b : ℝ} (h : a ≤ b) :
    K.chainsBelow k a ≤ K.chainsBelow k b :=
  supported_mono fun _ hx => ⟨hx.1, hx.2.trans h⟩

theorem chainsBelow_le (K : LevelComplex N R) (k : ℤ) (a : ℝ) : K.chainsBelow k a ≤ K.chains k :=
  supported_mono fun _ hx => hx.1

theorem IsChainMap.mono {F} (h : IsChainMap K K' S c η F) (hS : T ⊆ S) (hc : c' ≤ c) (hη : η ≤ η') :
    IsChainMap K K' T c' η' F where
  mem_chains hk _ hx := h.mem_chains (hS hk) hx
  map_differential hk hk' _ hx := h.map_differential (hS hk) (hS hk') hx
  map_action hk hk' hk'' _ hx := h.map_action (hS hk) (hS hk') (hS hk'') hx
  mem_chainsBelow hk _ ha _ hx :=
    K'.chainsBelow_mono _ (by linarith) (h.mem_chainsBelow (hS hk) (by linarith) hx)

theorem IsHomotopy.mono {F H} (h : IsHomotopy K S c η F H) (hS : T ⊆ S) (hc : c' ≤ c)
    (hη : η ≤ η') : IsHomotopy K T c' η' F H where
  mem_chains hk hk' _ hx := h.mem_chains (hS hk) (hS hk') hx
  sub_eq hk hk' hk'' _ hx := h.sub_eq (hS hk) (hS hk') (hS hk'') hx
  mem_chainsBelow hk hk' _ ha _ hx :=
    K.chainsBelow_mono _ (by linarith) (h.mem_chainsBelow (hS hk) (hS hk') (by linarith) hx)

theorem IsClose.mono (h : IsClose S c η K K') (hS : T ⊆ S) (hc : c' ≤ c) (hη : η ≤ η') :
    IsClose T c' η' K K' := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  exact ⟨F, G, H, H', hF.mono hS hc hη, hG.mono hS hc hη, hH.mono hS hc (by linarith),
    hH'.mono hS hc (by linarith)⟩

theorem IsClose.symm (h : IsClose S c η K K') : IsClose S c η K' K := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  exact ⟨G, F, H', H, hG, hF, hH', hH⟩

end LevelComplex

end MonopoleFloer
