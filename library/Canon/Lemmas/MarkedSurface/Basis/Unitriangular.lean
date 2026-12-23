/-
Unitriangular change of a basis that is indexed up to an equivalence.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Unitriangular change of a basis

Let the vectors `F μ`, for `μ` in a set `L` of indices, be a basis of an abelian group `V` as a
set, two indices giving the same vector exactly when they are related by `r`, and let each index
have a degree `w μ`, a natural number.  If a second family `G` is constant on the classes of `r`
and `G μ - F μ` is a combination of vectors `F ν` of smaller degree, then the vectors `G μ` are a basis as well, and two indices give the same vector exactly
when they are related by `r` (`MarkedSurface.unitriangular_transfer`).

The proof goes through the endomorphism of `V` that sends `F μ` to `G μ`.  It is the identity
plus a map that lowers the degree, and such a map is bijective: both facts are proved by
induction on the degree, along the submodules spanned by the vectors of bounded degree.
-/

namespace MarkedSurface

open Submodule

/-- **Unitriangular change of a basis.**  Let `F` and `G` be two families of vectors of an
abelian group `V`, indexed by a type `ι`, let `L` be a set of indices, `r` a relation on the
indices and `w` a degree with values in the natural numbers.  Suppose that the set of the vectors
`F μ` with `μ` in `L` is linearly independent over the integers and spans `V`, that two indices
of `L` give the same vector `F μ` exactly when they are related by `r`, that `G` takes equal
values on related indices of `L`, and that for every `μ` in `L` the difference `G μ - F μ` is in
the span of the vectors `F ν` with `ν` in `L` of degree smaller than the degree of `μ`.  Then the set of the vectors `G μ` with `μ` in `L` is linearly independent and spans
`V`, and two indices of `L` give the same vector `G μ` exactly when they are related by `r`. -/
theorem unitriangular_transfer {ι V : Type*} [AddCommGroup V] (F G : ι → V) (L : Set ι)
    (r : ι → ι → Prop) (w : ι → ℕ)
    (hind : LinearIndepOn ℤ id (F '' L)) (hspan : Submodule.span ℤ (F '' L) = ⊤)
    (hF : ∀ μ ∈ L, ∀ ν ∈ L, (F μ = F ν ↔ r μ ν))
    (hG : ∀ μ ∈ L, ∀ ν ∈ L, r μ ν → G μ = G ν)
    (hGF : ∀ μ ∈ L, G μ - F μ ∈ Submodule.span ℤ (F '' {ν | ν ∈ L ∧ w ν < w μ})) :
    LinearIndepOn ℤ id (G '' L) ∧ Submodule.span ℤ (G '' L) = ⊤ ∧
      ∀ μ ∈ L, ∀ ν ∈ L, (G μ = G ν ↔ r μ ν) := by
  classical
  -- a representative in `L` of every basis vector
  have hchoose : ∀ x : ↥(F '' L), ∃ μ, μ ∈ L ∧ F μ = (x : V) := fun x => x.2
  choose c hc hcx using hchoose
  -- the basis, and the endomorphism `T` with `T (F μ) = G μ`
  let b : Module.Basis ↥(F '' L) ℤ V :=
    Module.Basis.mk (v := fun x : ↥(F '' L) => (x : V)) hind
      (by rw [Subtype.range_coe_subtype]; exact hspan.ge)
  let T : V →ₗ[ℤ] V := b.constr ℤ fun x => G (c x)
  have hT : ∀ μ ∈ L, T (F μ) = G μ := by
    intro μ hμ
    have h1 : T (b ⟨F μ, μ, hμ, rfl⟩) = G (c ⟨F μ, μ, hμ, rfl⟩) := b.constr_basis ℤ _ _
    have h2 : b ⟨F μ, μ, hμ, rfl⟩ = F μ := Module.Basis.mk_apply _ _ _
    rw [h2] at h1
    rw [h1]
    exact hG _ (hc _) μ hμ ((hF _ (hc _) μ hμ).mp (hcx _))
  -- the submodules spanned by the basis vectors of degree smaller than `n`
  let W : ℕ → Submodule ℤ V := fun n => span ℤ (F '' {ν | ν ∈ L ∧ w ν < n})
  have hW0 : W 0 = ⊥ := by
    have : {ν | ν ∈ L ∧ w ν < 0} = (∅ : Set ι) := by
      ext ν
      simp
    show span ℤ (F '' {ν | ν ∈ L ∧ w ν < 0}) = ⊥
    rw [this, Set.image_empty, span_empty]
  have hWmono : ∀ {m n : ℕ}, m ≤ n → W m ≤ W n := fun {m n} hmn =>
    span_mono (Set.image_mono fun ν hν => ⟨hν.1, lt_of_lt_of_le hν.2 hmn⟩)
  have hWall : ∀ v : V, ∃ n, v ∈ W n := by
    intro v
    have hv : v ∈ span ℤ (F '' L) := hspan ▸ mem_top
    induction hv using span_induction with
    | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      exact ⟨w μ + 1, subset_span ⟨μ, ⟨hμ, Nat.lt_succ_self _⟩, rfl⟩⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, add_mem (hWmono (le_max_left m n) hm) (hWmono (le_max_right m n) hn)⟩
    | smul a x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, smul_mem _ a hm⟩
  -- `T - 1` lowers the degree
  have hlower : ∀ n, ∀ v ∈ W (n + 1), T v - v ∈ W n := by
    intro n v hv
    have hle : W (n + 1) ≤ (W n).comap (T - LinearMap.id) := by
      refine span_le.mpr ?_
      rintro _ ⟨ν, ⟨hν, hνn⟩, rfl⟩
      show T (F ν) - F ν ∈ W n
      rw [hT ν hν]
      have hsub : {ν' | ν' ∈ L ∧ w ν' < w ν} ⊆ {ν' | ν' ∈ L ∧ w ν' < n} := fun ν' hν' =>
        ⟨hν'.1, lt_of_lt_of_le hν'.2 (Nat.lt_succ_iff.mp hνn)⟩
      exact span_mono (Set.image_mono hsub) (hGF ν hν)
    exact hle hv
  -- `T` is injective
  have hinj : ∀ n, ∀ v ∈ W n, T v = 0 → v = 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv _
      rw [hW0] at hv
      exact (mem_bot ℤ).mp hv
    | succ n ih =>
      intro v hv hTv
      have h1 := hlower n v hv
      rw [hTv, zero_sub] at h1
      exact ih v ((W n).neg_mem_iff.mp h1) hTv
  have hker : LinearMap.ker T = ⊥ := by
    refine (eq_bot_iff).mpr fun v hv => ?_
    obtain ⟨n, hn⟩ := hWall v
    exact (mem_bot ℤ).mpr (hinj n v hn (LinearMap.mem_ker.mp hv))
  -- `T` is surjective
  have hsurj : ∀ n, W n ≤ LinearMap.range T := by
    intro n
    induction n with
    | zero => rw [hW0]; exact bot_le
    | succ n ih =>
      refine span_le.mpr ?_
      rintro _ ⟨ν, ⟨hν, hνn⟩, rfl⟩
      have h1 : T (F ν) - F ν ∈ LinearMap.range T :=
        ih (hlower n (F ν) (subset_span ⟨ν, ⟨hν, hνn⟩, rfl⟩))
      show F ν ∈ LinearMap.range T
      rw [← sub_sub_cancel (T (F ν)) (F ν)]
      exact sub_mem (LinearMap.mem_range_self T _) h1
  have hrange : LinearMap.range T = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨n, hn⟩ := hWall v
    exact hsurj n hn
  -- the vectors `G μ` are the images of the basis vectors
  have himage : G '' L = T '' (F '' L) := by
    rw [Set.image_image]
    exact Set.image_congr fun μ hμ => (hT μ hμ).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [himage]
    exact hind.image (by rw [hker]; exact disjoint_bot_right)
  · rw [himage, span_image, hspan, Submodule.map_top, hrange]
  · intro μ hμ ν hν
    refine ⟨fun h => ?_, hG μ hμ ν hν⟩
    rw [← hT μ hμ, ← hT ν hν] at h
    exact (hF μ hμ ν hν).mp (LinearMap.ker_eq_bot.mp hker h)

end MarkedSurface
