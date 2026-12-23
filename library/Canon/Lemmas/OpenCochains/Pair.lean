/-
Singular cochains of a pair over the open subsets of a base.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.OpenCochains.System
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Singular cochains of a pair over the open subsets of a base

Let `f : W → B` be a continuous map and `D` a subset of `W`.  The cochains of `W` that vanish on
`D`, a cochain vanishing over `U ⊆ B` when it vanishes on the simplices in `f⁻¹(U)`, form a
cochain system over `B` (`OpenCochains.pair`).  Small simplices for the three sets `f⁻¹(U)`,
`f⁻¹(V)` and `D` give the gluing axioms, and the compactness of a simplex gives the axioms of
increasing unions.

## Main definitions

* `OpenCochains.pair R f D`: the system.

## Main results

* `OpenCochains.mem_pairVanish_iff`: vanishing over a subset, simplex by simplex.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  (f : C(W, B)) (D : Set W)

/-- The coboundary on the cochains vanishing on `D`. -/
noncomputable def pairD (n : ℕ) :
    relativeCochains R W R D n →ₗ[R] relativeCochains R W R D (n + 1) :=
  (singularCoboundary R W R n).restrict fun _ h =>
    singularCoboundary_mem_relativeCochains_of_mem h

/-- The cochains vanishing on `D` and on the simplices over `U`. -/
noncomputable def pairVanish (U : Set B) (n : ℕ) : Submodule R (relativeCochains R W R D n) :=
  (relativeCochains R W R (f ⁻¹' U) n).comap (relativeCochains R W R D n).subtype

variable {R f D}

/-- Membership in `pairVanish`. -/
theorem mem_pairVanish_iff {U : Set B} {n : ℕ} {x : relativeCochains R W R D n} :
    x ∈ pairVanish R f D U n ↔ IsVanishingOn (x : singularCochain W R n) (f ⁻¹' U) :=
  mem_relativeCochains_iff_forall

/-- A cochain vanishing over `U ∩ V` is a sum of cochains vanishing over `U` and over `V`. -/
theorem exists_add_pairVanish (U V : Set B) (n : ℕ) (x : relativeCochains R W R D n)
    (hx : x ∈ pairVanish R f D (U ∩ V) n) :
    ∃ a ∈ pairVanish R f D U n, ∃ b ∈ pairVanish R f D V n, a + b = x := by
  classical
  have hD : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ D) → (x : singularCochain W R n) σ = 0 :=
    mem_relativeCochains_iff_forall.1 x.2
  let a : singularCochain W R n := fun σ =>
    if ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' U then 0 else (x : singularCochain W R n) σ
  have ha : a ∈ relativeCochains R W R D n := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    dsimp only [a]
    split_ifs
    · rfl
    · exact hD σ hσ
  refine ⟨⟨a, ha⟩, mem_pairVanish_iff.2 fun σ hσ => if_pos hσ, x - ⟨a, ha⟩,
    mem_pairVanish_iff.2 fun σ hσ => ?_, add_sub_cancel _ _⟩
  change (x : singularCochain W R n) σ - a σ = 0
  dsimp only [a]
  split_ifs with h
  · rw [sub_zero]
    exact mem_pairVanish_iff.1 hx σ fun s => ⟨h s, hσ s⟩
  · exact sub_self _

section Small

variable (f D) (U V : Set B)

/-- On the part over `U ∪ V`: the traces of the parts over `U` and over `V`, and of `D`. -/
def smallFamily : Set (Set ↥(f ⁻¹' (U ∪ V))) :=
  {Subtype.val ⁻¹' (f ⁻¹' U), Subtype.val ⁻¹' (f ⁻¹' V), Subtype.val ⁻¹' D}

variable {f D U V}

/-- The interiors of the family cover. -/
theorem iUnion_interior_smallFamily (hU : IsOpen U) (hV : IsOpen V) :
    ⋃ S ∈ smallFamily f D U V, interior S = univ := by
  refine eq_univ_of_forall fun x => ?_
  have ho : ∀ {T : Set B}, IsOpen T →
      interior (Subtype.val ⁻¹' (f ⁻¹' T) : Set ↥(f ⁻¹' (U ∪ V))) = Subtype.val ⁻¹' (f ⁻¹' T) :=
    fun hT => ((hT.preimage f.continuous).preimage continuous_subtype_val).interior_eq
  rcases x.2 with hx | hx
  · refine mem_biUnion (x := Subtype.val ⁻¹' (f ⁻¹' U)) (Or.inl rfl) ?_
    rw [ho hU]
    exact hx
  · refine mem_biUnion (x := Subtype.val ⁻¹' (f ⁻¹' V)) (Or.inr (Or.inl rfl)) ?_
    rw [ho hV]
    exact hx

/-- The restriction of a cochain vanishing on the three sets vanishes on the small simplices. -/
theorem isVanishingOnSmall_restrict_smallFamily {n : ℕ} {x : relativeCochains R W R D n}
    (hU : x ∈ pairVanish R f D U n) (hV : x ∈ pairVanish R f D V n) :
    IsVanishingOnSmall (smallFamily f D U V)
      (singularCochainMap R R n (subsetInclusion (f ⁻¹' (U ∪ V))) x) := by
  rintro τ ⟨S, hS, hτ⟩
  rcases hS with rfl | rfl | rfl
  · exact mem_pairVanish_iff.1 hU _ fun t => hτ ⟨t, rfl⟩
  · exact mem_pairVanish_iff.1 hV _ fun t => hτ ⟨t, rfl⟩
  · exact mem_relativeCochains_iff_forall.1 x.2 _ fun t => hτ ⟨t, rfl⟩

/-- The extension by zero of a cochain vanishing on the small simplices vanishes on the three
sets. -/
theorem exists_extend_smallFamily {n : ℕ} {χ : singularCochain ↥(f ⁻¹' (U ∪ V)) R n}
    (hχ : IsVanishingOnSmall (smallFamily f D U V) χ) :
    ∃ y : relativeCochains R W R D n, y ∈ pairVanish R f D U n ∧ y ∈ pairVanish R f D V n ∧
      singularCochainMap R R n (subsetInclusion (f ⁻¹' (U ∪ V))) y = χ := by
  have key : ∀ S : Set W, Subtype.val ⁻¹' S ∈ smallFamily f D U V →
      ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) → extendByZero (f ⁻¹' (U ∪ V)) χ σ = 0 := by
    intro S hS σ hσ
    unfold extendByZero
    split_ifs with h
    · refine hχ _ ⟨_, hS, ?_⟩
      rintro _ ⟨t, rfl⟩
      change (SingularSimplex.toMap (restrictSimplex σ h) t : W) ∈ S
      rw [toMap_restrictSimplex]
      exact hσ t
    · rfl
  exact ⟨⟨extendByZero _ χ, mem_relativeCochains_iff_forall.2 (key D (Or.inr (Or.inr rfl)))⟩,
    mem_pairVanish_iff.2 (key _ (Or.inl rfl)),
    mem_pairVanish_iff.2 (key _ (Or.inr (Or.inl rfl))),
    funext fun τ => extendByZero_singularSimplexMap χ τ⟩

/-- A cochain vanishes over `T` when its restriction to the part over `T` is zero. -/
theorem mem_pairVanish_of_restrict_eq_zero {T : Set B} {n : ℕ}
    {x : relativeCochains R W R D n}
    (h : singularCochainMap R R n (subsetInclusion (f ⁻¹' T)) x = 0) :
    x ∈ pairVanish R f D T n :=
  mem_pairVanish_iff.2 ((isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => congrFun h τ)

/-- The restriction of a cochain vanishing over `T` is zero. -/
theorem restrict_eq_zero_of_mem_pairVanish {T : Set B} {n : ℕ}
    {x : relativeCochains R W R D n} (h : x ∈ pairVanish R f D T n) :
    singularCochainMap R R n (subsetInclusion (f ⁻¹' T)) x = 0 :=
  funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 (mem_pairVanish_iff.1 h) τ

/-- Small simplices in degree zero. -/
theorem small_zero_pairVanish (hU : IsOpen U) (hV : IsOpen V) (x : relativeCochains R W R D 0)
    (h₁ : x ∈ pairVanish R f D U 0) (h₂ : x ∈ pairVanish R f D V 0)
    (h₃ : pairD R D 0 x ∈ pairVanish R f D (U ∪ V) 1) : x ∈ pairVanish R f D (U ∪ V) 0 := by
  obtain ⟨-, h, -⟩ := exists_small_cochain_operators (R := R) (A := R)
    (iUnion_interior_smallFamily (D := D) hU hV)
  refine mem_pairVanish_of_restrict_eq_zero
    (h _ (isVanishingOnSmall_restrict_smallFamily h₁ h₂) ?_)
  rw [← singularCochainMap_singularCoboundary]
  exact restrict_eq_zero_of_mem_pairVanish h₃

/-- Small simplices in positive degree. -/
theorem small_succ_pairVanish (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (x : relativeCochains R W R D (n + 1)) (h₁ : x ∈ pairVanish R f D U (n + 1))
    (h₂ : x ∈ pairVanish R f D V (n + 1))
    (h₃ : pairD R D (n + 1) x ∈ pairVanish R f D (U ∪ V) (n + 2)) :
    ∃ y, y ∈ pairVanish R f D U n ∧ y ∈ pairVanish R f D V n ∧
      x - pairD R D n y ∈ pairVanish R f D (U ∪ V) (n + 1) := by
  obtain ⟨-, -, h⟩ := exists_small_cochain_operators (R := R) (A := R)
    (iUnion_interior_smallFamily (D := D) hU hV)
  obtain ⟨ζ, hζ, hdζ⟩ := h n _ (isVanishingOnSmall_restrict_smallFamily h₁ h₂) (by
    rw [← singularCochainMap_singularCoboundary]
    exact restrict_eq_zero_of_mem_pairVanish h₃)
  obtain ⟨y, hyU, hyV, hy⟩ := exists_extend_smallFamily hζ
  refine ⟨y, hyU, hyV, mem_pairVanish_of_restrict_eq_zero ?_⟩
  change singularCochainMap R R (n + 1) _
    ((x : singularCochain W R (n + 1)) - singularCoboundary R W R n y) = 0
  rw [map_sub, singularCochainMap_singularCoboundary, hy, hdζ, sub_self]

end Small

/-- A simplex over an increasing union of open sets lies over one of them. -/
theorem exists_forall_mem_of_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k))
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌)
    (h : ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' ⋃ k, V k) :
    ∃ k, ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' V k := by
  have hc : IsCompact (range fun s => f (SingularSimplex.toMap σ s)) :=
    isCompact_range (f.continuous.comp (SingularSimplex.toMap σ).continuous)
  obtain ⟨k, hk⟩ := hc.elim_directed_cover V hV (range_subset_iff.2 h) hm.directed_le
  exact ⟨k, fun s => hk ⟨s, rfl⟩⟩

/-- A compatible sequence over an increasing sequence is given by one cochain. -/
theorem exists_limit_pairVanish (V : ℕ → Set B) (hm : Monotone V) (n : ℕ)
    (x : ℕ → relativeCochains R W R D n)
    (hx : ∀ k, x (k + 1) - x k ∈ pairVanish R f D (V k) n) :
    ∃ y, ∀ k, y - x k ∈ pairVanish R f D (V k) n := by
  classical
  let y : singularCochain W R n := fun σ =>
    if h : ∃ k, ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' V k then
      (x (Nat.find h) : singularCochain W R n) σ else 0
  have hy : y ∈ relativeCochains R W R D n := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    dsimp only [y]
    split_ifs
    · exact mem_relativeCochains_iff_forall.1 (x _).2 σ hσ
    · rfl
  refine ⟨⟨y, hy⟩, fun k => mem_pairVanish_iff.2 fun σ hσ => ?_⟩
  change y σ - (x k : singularCochain W R n) σ = 0
  have h : ∃ k, ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' V k := ⟨k, hσ⟩
  dsimp only [y]
  rw [dif_pos h, sub_eq_zero]
  have step : ∀ j, Nat.find h ≤ j →
      (x j : singularCochain W R n) σ = (x (Nat.find h) : singularCochain W R n) σ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact (sub_eq_zero.1 (mem_pairVanish_iff.1 (hx j) σ fun s =>
        hm hj (Nat.find_spec h s))).trans ih
  exact (step k (Nat.find_le hσ)).symm

variable (R f D)

/-- The cochains of `W` vanishing on `D`, as a system over `B` along `f : W → B`. -/
noncomputable abbrev pair : CochainSystem.{0, 0} R B where
  M n := relativeCochains R W R D n
  d := pairD R D
  d_d n x := Subtype.ext (singularCoboundary_sq_apply R W R n x)
  vanish := pairVanish R f D
  d_mem U n _ hx := singularCoboundary_mem_relativeCochains_of_mem hx
  mono U V h n _ hx := relativeCochains_le_of_subset (preimage_mono h) n hx
  exists_add := exists_add_pairVanish
  small_zero _ _ hU hV := small_zero_pairVanish hU hV
  small_succ _ _ hU hV := small_succ_pairVanish hU hV
  exists_limit V hm _ := exists_limit_pairVanish V hm
  mem_iUnion V hm hV n x hx := mem_pairVanish_iff.2 fun σ hσ => by
    obtain ⟨k, hk⟩ := exists_forall_mem_of_iUnion hm hV σ hσ
    exact mem_pairVanish_iff.1 (hx k) σ hk

end OpenCochains
