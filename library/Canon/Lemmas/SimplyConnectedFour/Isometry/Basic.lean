/-
Groups of isometries containing Eichler transvections.
-/
import Canon.Lemmas.HandleCalculus.Forms.CharacteristicTransvection
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Isometries of an integral form which fix an orthogonal complement

For a symmetric integral form this file fixes the vocabulary of Wall's theorem on stable
realisation of isometries: hyperbolic pairs, the isometries fixing the orthogonal of a submodule,
and groups containing the Eichler transvections of a vector inside a submodule.

## Main definitions

* `IntegralForm.isometries`: the group of isometries.
* `IntegralForm.IsPair`: a hyperbolic pair.
* `IntegralForm.perp`: the vectors orthogonal to a set.
* `IntegralForm.Fixes`: fixing the orthogonal of a submodule pointwise.
* `IntegralForm.Reach`: being carried to a vector by such an element of a group.
* `IntegralForm.HasTransvections`: containing the transvections of a vector inside a submodule.
-/

namespace IntegralForm

open HandleCalculus (eichler eichlerMap eichlerMap_apply eichler_apply)

variable {V : Type*} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V)

/-- The isometries of an integral form. -/
def isometries : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by
    have h := hg (g.symm x) (g.symm y)
    rw [g.apply_symm_apply, g.apply_symm_apply] at h
    exact h.symm

/-- A hyperbolic pair. -/
structure IsPair (u w : V) : Prop where
  left : B u u = 0
  right : B w w = 0
  pairing : B u w = 1

/-- The vectors orthogonal to a set. -/
def perp (S : Set V) : Submodule ℤ V where
  carrier := {x | ∀ y ∈ S, B x y = 0}
  add_mem' {x y} hx hy z hz := by simp [hx z hz, hy z hz]
  zero_mem' z _ := by simp
  smul_mem' c x hx z hz := by simp [hx z hz]

/-- The map fixes every vector orthogonal to the submodule and moves each vector along it. -/
def Fixes (L : Submodule ℤ V) (g : V ≃ₗ[ℤ] V) : Prop :=
  (∀ z ∈ perp B (L : Set V), g z = z) ∧ ∀ y, g y - y ∈ L

/-- Some element of `G` fixing the orthogonal of `L` carries `v` to `v'`. -/
def Reach (G : Subgroup (V ≃ₗ[ℤ] V)) (L : Submodule ℤ V) (v v' : V) : Prop :=
  ∃ g ∈ G, Fixes B L g ∧ g v = v'

/-- `G` contains the transvections along `u` by vectors of `L` of even square orthogonal to
`u`. -/
def HasTransvections (G : Subgroup (V ≃ₗ[ℤ] V)) (L : Submodule ℤ V) (u : V) : Prop :=
  ∀ x ∈ L, B x u = 0 → ∀ k, B x x = 2 * k → ∀ g : V ≃ₗ[ℤ] V,
    (∀ y, g y = eichlerMap B u x k y) → g ∈ G

variable {B} {G : Subgroup (V ≃ₗ[ℤ] V)} {L M : Submodule ℤ V} {g h : V ≃ₗ[ℤ] V} {u w v v' v'' : V}

/-- Membership in the orthogonal. -/
theorem mem_perp {S : Set V} {x : V} : x ∈ perp B S ↔ ∀ y ∈ S, B x y = 0 :=
  Iff.rfl

/-- The reversed pair. -/
theorem IsPair.symm (h : IsPair B u w) (hB : B.IsSymm) : IsPair B w u :=
  ⟨h.right, h.left, (hB.eq w u).trans h.pairing⟩

/-- An isometry carries pairs to pairs. -/
theorem IsPair.map (h : IsPair B u w) (hg : g ∈ isometries B) : IsPair B (g u) (g w) :=
  ⟨(hg u u).trans h.left, (hg w w).trans h.right, (hg u w).trans h.pairing⟩

/-- The identity fixes everything. -/
theorem fixes_one : Fixes B L (1 : V ≃ₗ[ℤ] V) :=
  ⟨fun _ _ => rfl, fun y => by simp⟩

/-- Composites fix what both fix. -/
theorem Fixes.mul (hg : Fixes B L g) (hh : Fixes B L h) : Fixes B L (g * h) := by
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · show g (h z) = z
    rw [hh.1 z hz, hg.1 z hz]
  · show g (h y) - y ∈ L
    simpa using L.add_mem (hg.2 (h y)) (hh.2 y)

/-- Inverses fix the same vectors. -/
theorem Fixes.inv (hg : Fixes B L g) : Fixes B L g⁻¹ := by
  refine ⟨fun z hz => g.symm_apply_eq.2 (hg.1 z hz).symm, fun y => ?_⟩
  have h := L.neg_mem (hg.2 (g.symm y))
  rw [g.apply_symm_apply, neg_sub] at h
  exact h

/-- Fixing the orthogonal of a smaller submodule is stronger. -/
theorem Fixes.mono (hg : Fixes B L g) (hLM : L ≤ M) : Fixes B M g :=
  ⟨fun z hz => hg.1 z fun y hy => hz y (hLM hy), fun y => hLM (hg.2 y)⟩

/-- Such a map keeps the submodule. -/
theorem Fixes.apply_mem (hg : Fixes B L g) {x : V} (hx : x ∈ L) : g x ∈ L := by
  simpa using L.add_mem (hg.2 x) hx

/-- Transvections inside a smaller submodule. -/
theorem HasTransvections.mono (hu : HasTransvections B G M u) (hLM : L ≤ M) :
    HasTransvections B G L u :=
  fun x hx => hu x (hLM hx)

/-- Every vector is carried to itself. -/
theorem Reach.refl (v : V) : Reach B G L v v :=
  ⟨1, G.one_mem, fixes_one, rfl⟩

/-- Carrying composes. -/
theorem Reach.trans (h₁ : Reach B G L v v') (h₂ : Reach B G L v' v'') : Reach B G L v v'' := by
  obtain ⟨g, hg, hgf, rfl⟩ := h₁
  obtain ⟨g', hg', hgf', rfl⟩ := h₂
  exact ⟨g' * g, G.mul_mem hg' hg, hgf'.mul hgf, rfl⟩

/-- Carrying is symmetric. -/
theorem Reach.symm (h : Reach B G L v v') : Reach B G L v' v := by
  obtain ⟨g, hg, hgf, rfl⟩ := h
  exact ⟨g⁻¹, G.inv_mem hg, hgf.inv, g.symm_apply_apply v⟩

/-- Carrying keeps the square. -/
theorem Reach.sq_eq (h : Reach B G L v v') (hG : G ≤ isometries B) : B v' v' = B v v := by
  obtain ⟨g, hg, -, rfl⟩ := h
  exact hG hg v v

/-- A transvection is an isometry. -/
theorem eichler_mem_isometries (hB : B.IsSymm) {x : V} {k : ℤ} (hu : B u u = 0)
    (hxu : B x u = 0) (hx : B x x = 2 * k) : eichler B hB hu hxu hx ∈ isometries B := by
  intro y z
  have hux : B u x = 0 := (hB.eq u x).trans hxu
  simp only [eichler_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hxu, hux, hx, hB.eq u z, hB.eq x z]
  ring

/-- A transvection in `L` moves a vector inside `L` and fixes the orthogonal. -/
theorem exists_eichler_mem (hB : B.IsSymm) (hu : HasTransvections B G L u) (huL : u ∈ L)
    (huu : B u u = 0) {x : V} (hx : x ∈ L) (hxu : B x u = 0) {k : ℤ} (hk : B x x = 2 * k) :
    ∃ g ∈ G, Fixes B L g ∧ ∀ y, g y = y + B y u • x - B y x • u - (k * B y u) • u := by
  refine ⟨eichler B hB huu hxu hk, hu x hx hxu k hk _ fun y => ?_,
    ⟨fun z hz => ?_, fun y => ?_⟩, eichler_apply hB huu hxu hk⟩
  · rw [eichler_apply, eichlerMap_apply]
  · simp [hz u huL, hz x hx]
  · rw [eichler_apply, show y + B y u • x - B y x • u - (k * B y u) • u - y =
      B y u • x - B y x • u - (k * B y u) • u by abel]
    exact L.sub_mem (L.sub_mem (L.smul_mem _ hx) (L.smul_mem _ huL)) (L.smul_mem _ huL)

/-- A transvection carries a vector to its value. -/
theorem reach_eichler (hB : B.IsSymm) (hu : HasTransvections B G L u) (huL : u ∈ L)
    (huu : B u u = 0) {x : V} (hx : x ∈ L) (hxu : B x u = 0) {k : ℤ} (hk : B x x = 2 * k) (v : V) :
    Reach B G L v (v + B v u • x - B v x • u - (k * B v u) • u) :=
  let ⟨g, hg, hgf, hgv⟩ := exists_eichler_mem hB hu huL huu hx hxu hk
  ⟨g, hg, hgf, hgv v⟩

/-- A conjugate of a transvection is a transvection. -/
theorem hasTransvections_of_map (hG : G ≤ isometries B) (hg : g ∈ G)
    (hL : ∀ x ∈ L, g x ∈ L) (hu : HasTransvections B G L (g u)) : HasTransvections B G L u := by
  have hgi := hG hg
  intro x hx hxu k hk f hf
  have hmem : g * f * g⁻¹ ∈ G := hu (g x) (hL x hx) ((hgi x u).trans hxu) k ((hgi x x).trans hk)
    _ fun y => by
      obtain ⟨y, rfl⟩ := g.surjective y
      show g (f (g.symm (g y))) = _
      rw [g.symm_apply_apply, hf, eichlerMap_apply, eichlerMap_apply, hgi y u, hgi y x]
      simp
  simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hg) hmem) hg

end IntegralForm
