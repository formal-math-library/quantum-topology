/-
Twisting homomorphisms to wreath products by additive cocycles.
-/
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.Rat
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Twisting homomorphisms to wreath products

A homomorphism into a wreath product `N ≀ᵣ P` is changed by a cocycle with values in the functions
from `P` to a central subgroup of `N`.  This is the elementary step of the tower in which the
group of the band side of a split manifold is detected.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.IsCocycle`: additive cocycles over a homomorphism to `P`.
* `Manifold3.CyclicSurgery.Tower.fibre`: the functions with values in the central subgroup.
* `Manifold3.CyclicSurgery.Tower.twist`: the changed homomorphism.
* `Manifold3.CyclicSurgery.Tower.strandWord`, `strandSum`: the value along alternating strands.

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

variable {N N' P I V : Type*} [Group N] [Group N'] [Group P] [Group I] [AddCommGroup V]

/-- The map of wreath products given by a map of their bases. -/
def mapBase (q : N →* N') : N ≀ᵣ P →* N' ≀ᵣ P where
  toFun a := ⟨fun x => q (a.left x), a.right⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp

@[simp] theorem mapBase_left (q : N →* N') (a : N ≀ᵣ P) (x : P) :
    (mapBase q a).left x = q (a.left x) := rfl

@[simp] theorem mapBase_right (q : N →* N') (a : N ≀ᵣ P) : (mapBase q a).right = a.right := rfl

/-- An additive cocycle over `p` with values in the functions on `P`. -/
def IsCocycle (p : I →* P) (d : I → P → V) : Prop :=
  ∀ g h x, d (g * h) x = d g x + d h ((p g)⁻¹ * x)

namespace IsCocycle

variable {p : I →* P} {d : I → P → V}

theorem map_one (hd : IsCocycle p d) (x : P) : d 1 x = 0 := by
  simpa using hd 1 1 x

theorem map_inv (hd : IsCocycle p d) (g : I) (x : P) : d g⁻¹ x = -d g (p g * x) := by
  have h := hd g g⁻¹ (p g * x)
  rw [mul_inv_cancel, hd.map_one, inv_mul_cancel_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- On a conjugate of an element over `1` a cocycle is shifted. -/
theorem map_conj (hd : IsCocycle p d) (g h : I) (hh : p h = 1) (x : P) :
    d (g * h * g⁻¹) x = d h ((p g)⁻¹ * x) := by
  rw [hd (g * h) g⁻¹ x, hd g h x, hd.map_inv, map_mul, hh, mul_one, mul_inv_cancel_left]
  abel

/-- The elements over `1` on which a cocycle vanishes form a subgroup. -/
theorem eq_zero_of_mem_normalClosure (hd : IsCocycle p d) {s : Set I} (hs : ∀ h ∈ s, p h = 1)
    (h0 : ∀ h ∈ s, ∀ x, d h x = 0) {g : I} (hg : g ∈ Subgroup.normalClosure s) :
    p g = 1 ∧ ∀ x, d g x = 0 := by
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨h, hh, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hc
    exact ⟨by simp [hs h hh], fun x => by rw [hd.map_conj c h (hs h hh), h0 h hh]⟩
  | one => exact ⟨_root_.map_one p, hd.map_one⟩
  | mul a b _ _ iha ihb =>
    exact ⟨by simp [iha.1, ihb.1], fun x => by rw [hd, iha.2, ihb.2, add_zero]⟩
  | inv a _ iha => exact ⟨by simp [iha.1], fun x => by rw [hd.map_inv, iha.2, neg_zero]⟩

/-- A coboundary is a cocycle. -/
theorem coboundary (p : I →* P) (γ : P → V) :
    IsCocycle p fun g x => γ x - γ ((p g)⁻¹ * x) := fun g h x => by
  simp [mul_assoc]

theorem zero (p : I →* P) : IsCocycle p fun _ _ => (0 : V) := fun g h x => by simp

theorem add (hd : IsCocycle p d) {d' : I → P → V} (hd' : IsCocycle p d') :
    IsCocycle p fun g x => d g x + d' g x := fun g h x => by
  show d (g * h) x + d' (g * h) x = _
  rw [hd, hd', add_add_add_comm]

theorem neg (hd : IsCocycle p d) : IsCocycle p fun g x => -d g x := fun g h x => by
  show -d (g * h) x = _
  rw [hd, neg_add]

theorem comp (hd : IsCocycle p d) {J : Type*} [Group J] (i : J →* I) :
    IsCocycle (p.comp i) fun g => d (i g) := fun g h x => by
  show d (i (g * h)) x = _
  rw [map_mul, hd]; rfl

end IsCocycle

variable (κ : Multiplicative V →* N)

/-- The element of the wreath product given by a function with central values. -/
def fibre (f : P → V) : N ≀ᵣ P := ⟨fun x => κ (.ofAdd (f x)), 1⟩

@[simp] theorem fibre_left (f : P → V) (x : P) : (fibre κ f).left x = κ (.ofAdd (f x)) := rfl

@[simp] theorem fibre_right (f : P → V) : (fibre κ f).right = 1 := rfl

theorem fibre_add (f g : P → V) : fibre κ (fun x => f x + g x) = fibre κ f * fibre κ g := by
  ext <;> simp [fibre]

theorem fibre_zero : fibre κ (fun _ : P => 0) = 1 := by
  ext <;> simp [fibre]

theorem fibre_injective (hκ : Function.Injective κ) :
    Function.Injective (fibre κ : (P → V) → N ≀ᵣ P) := fun _ _ h => funext fun x =>
  Multiplicative.ofAdd.injective (hκ (congrFun (congrArg RegularWreathProduct.left h) x))

variable {κ} (hκ : ∀ v n, Commute (κ v) n)
include hκ

/-- Moving a central function past an element shifts it. -/
theorem mul_fibre (a : N ≀ᵣ P) (f : P → V) :
    a * fibre κ f = fibre κ (fun x => f (a.right⁻¹ * x)) * a := by
  ext x
  · simpa using (hκ _ _).symm.eq
  · simp

/-- A central function commutes with the elements over `1`. -/
theorem commute_fibre {a : N ≀ᵣ P} (ha : a.right = 1) (f : P → V) : Commute (fibre κ f) a := by
  have h := mul_fibre hκ a f
  simp only [ha, inv_one, one_mul] at h
  exact h.symm

/-- A homomorphism changed by a cocycle. -/
def twist (φ : I →* N ≀ᵣ P) {p : I →* P} (hφ : ∀ g, (φ g).right = p g) {d : I → P → V}
    (hd : IsCocycle p d) : I →* N ≀ᵣ P :=
  MonoidHom.mk' (fun g => fibre κ (d g) * φ g) fun g h => by
    show fibre κ (d (g * h)) * φ (g * h) = fibre κ (d g) * φ g * (fibre κ (d h) * φ h)
    rw [mul_assoc (fibre κ (d g)), ← mul_assoc (φ g), mul_fibre hκ, map_mul, hφ]
    simp only [← mul_assoc, ← fibre_add]
    congr 3
    funext x
    exact hd g h x

@[simp] theorem twist_apply (φ : I →* N ≀ᵣ P) {p : I →* P} (hφ : ∀ g, (φ g).right = p g)
    {d : I → P → V} (hd : IsCocycle p d) (g : I) :
    twist hκ φ hφ hd g = fibre κ (d g) * φ g := rfl

theorem twist_right (φ : I →* N ≀ᵣ P) {p : I →* P} (hφ : ∀ g, (φ g).right = p g)
    {d : I → P → V} (hd : IsCocycle p d) (g : I) : (twist hκ φ hφ hd g).right = p g := by
  simp [hφ]

omit hκ

/-- The product along `n` pairs of strands. -/
def strandWord {W : Type*} [Monoid W] (f g : ℕ → W) : ℕ → W
  | 0 => 1
  | n + 1 => g n * f n * strandWord f g n

/-- The sum of central changes along `n` pairs of strands. -/
def strandSum (a b : ℕ → P) (f g : ℕ → P → V) : ℕ → P → V
  | 0 => 0
  | n + 1 => fun x => g n x + f n ((b n)⁻¹ * x) + strandSum a b f g n ((b n * a n)⁻¹ * x)

theorem strandWord_right (f g : ℕ → N ≀ᵣ P) :
    ∀ n, (strandWord f g n).right =
      strandWord (fun j => (f j).right) (fun j => (g j).right) n
  | 0 => rfl
  | n + 1 => by simp [strandWord, strandWord_right f g n]

include hκ in
/-- The product along changed strands is the changed product. -/
theorem strandWord_fibre_mul (φ ψ : ℕ → N ≀ᵣ P) (f g : ℕ → P → V) :
    ∀ n, strandWord (fun j => fibre κ (f j) * φ j) (fun j => fibre κ (g j) * ψ j) n =
      fibre κ (strandSum (fun j => (φ j).right) (fun j => (ψ j).right) f g n) * strandWord φ ψ n
  | 0 => by simp [strandWord, strandSum, show (0 : P → V) = fun _ => 0 from rfl, fibre_zero]
  | n + 1 => by
    simp only [strandWord, strandSum, strandWord_fibre_mul φ ψ f g n]
    rw [fibre_add, fibre_add]
    simp only [mul_assoc]
    rw [← mul_assoc (ψ n) (fibre κ (f n)), mul_fibre hκ (ψ n) (f n)]
    simp only [mul_assoc]
    rw [← mul_assoc (φ n) (fibre κ _), mul_fibre hκ (φ n)]
    simp only [mul_assoc]
    rw [← mul_assoc (ψ n) (fibre κ _), mul_fibre hκ (ψ n)]
    simp only [mul_assoc, mul_inv_rev]

end Manifold3.CyclicSurgery.Tower
