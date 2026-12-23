/-
Cochains vanishing on two subsets: cup products of relative cochains, and small simplices.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.AlgebraicTopology.RelativeCohomology

/-!
# Cochains vanishing on two subsets

Let `S` and `T` be subsets of a space `X`.  The cup product of a cochain vanishing on `S` and a
cochain vanishing on `T` vanishes on `S` and on `T`, but need not vanish on `S ∪ T`.  When `S`
and `T` are open in `S ∪ T`, the cochains vanishing on `S` and on `T` and the cochains vanishing
on `S ∪ T` have the same cohomology, by the theorem on small simplices.  This file states these
facts for cochains, in the form used for the relative cup product.

* `AlgebraicTopology.cochainCup_mem_relativeCochains_inf`: the cup product of relative cochains
  of `(X, S)` and `(X, T)` vanishes on `S` and on `T`.
* `AlgebraicTopology.exists_coboundaryTo_eq_cochainCup_left`, `…_right`: the cup product of a
  relative coboundary and a relative cocycle is the coboundary of a cochain vanishing on `S` and
  on `T`.
* `AlgebraicTopology.mem_relativeCoboundaries_union_of_coboundaryTo`: a cochain vanishing on
  `S ∪ T` that is the coboundary of a cochain vanishing on `S` and on `T` is the coboundary of a
  cochain vanishing on `S ∪ T`.
* `AlgebraicTopology.exists_relativeCocycles_union_sub_eq_coboundaryTo`: a cocycle vanishing on
  `S` and on `T` differs from a cocycle vanishing on `S ∪ T` by the coboundary of a cochain
  vanishing on `S` and on `T`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v} [AddCommGroup B] [Module R B]
  {C : Type v} [AddCommGroup C] [Module R C]

/-! ### Relative cochains and the coboundary into a given degree -/

/-- A cochain is a relative cochain of `(X, S)` exactly when it vanishes on every singular
simplex of `X` lying in `S`. -/
private theorem mem_relativeCochains_iff_forall {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
        (∀ s, SingularSimplex.toMap σ s ∈ S) → φ σ = 0 := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]

variable (R X A) in
/-- The coboundary into degree `n`; in degree `0` it is zero. -/
private noncomputable def singularCoboundaryTo (n : ℕ) :
    singularCochain X A (n - 1) →ₗ[R] singularCochain X A n :=
  match n with
  | 0 => 0
  | m + 1 => singularCoboundary R X A m

private theorem singularCoboundaryTo_zero (φ : singularCochain X A (0 - 1)) :
    singularCoboundaryTo R X A 0 φ = 0 :=
  rfl

private theorem singularCoboundaryTo_succ (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundaryTo R X A (n + 1) φ = singularCoboundary R X A n φ :=
  rfl

private theorem mem_relativeCoboundaries_zero_iff {S : Set X} {φ : singularCochain X A 0} :
    φ ∈ relativeCoboundaries R X A S 0 ↔ φ = 0 :=
  Submodule.mem_bot R

private theorem mem_relativeCoboundaries_succ_iff {S : Set X} {n : ℕ}
    {φ : singularCochain X A (n + 1)} :
    φ ∈ relativeCoboundaries R X A S (n + 1) ↔
      ∃ η ∈ relativeCochains R X A S n, singularCoboundary R X A n η = φ :=
  Submodule.mem_map

/-! ### Subsets open in their union -/

/-- A subset is open in its union with the empty set. -/
theorem isOpen_preimage_val_union_empty_left (S : Set X) {T : Set X} (hT : T = ∅) :
    IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) := by
  have h : (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2.elim id fun hx =>
      absurd hx (Set.eq_empty_iff_forall_notMem.1 hT _)
  rw [h]
  exact isOpen_univ

/-- The empty set is open in its union with any subset. -/
theorem isOpen_preimage_val_union_empty_right (S : Set X) {T : Set X} (hT : T = ∅) :
    IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T)) := by
  rw [hT, Set.preimage_empty]
  exact isOpen_empty

/-- The identity maps the union of `S` and an empty set into `S`. -/
theorem mapsTo_id_union_of_eq_empty_right (S : Set X) {T : Set X} (hT : T = ∅) :
    Set.MapsTo (ContinuousMap.id X) (S ∪ T) S := fun x hx => by
  rw [hT, Set.union_empty] at hx
  exact hx

/-- The identity maps the union of an empty set and `T` into `T`. -/
theorem mapsTo_id_union_of_eq_empty_left {S : Set X} (hS : S = ∅) (T : Set X) :
    Set.MapsTo (ContinuousMap.id X) (S ∪ T) T := fun x hx => by
  rw [hS, Set.empty_union] at hx
  exact hx

/-- An open subset is open in its union with any subset. -/
theorem isOpen_preimage_val_of_isOpen {S : Set X} (hS : IsOpen S) (U : Set X) :
    IsOpen (Subtype.val ⁻¹' S : Set ↥U) :=
  hS.preimage continuous_subtype_val

/-- The pull-back of singular cochains commutes with the cup product. -/
theorem singularCochainMap_cochainCup {Y : Type u} [TopologicalSpace Y] (f : C(Y, X))
    (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) (φ : singularCochain X A p) (ψ : singularCochain X B q) :
    singularCochainMap R C (p + q) f (cochainCup m p q φ ψ) =
      cochainCup m p q (singularCochainMap R A p f φ) (singularCochainMap R B q f ψ) :=
  funext fun s => (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) m p q φ ψ s).symm

/-! ### Cup products of relative cochains -/

/-- A cochain is a relative cochain of `(X, S)` exactly when it vanishes on `S`. -/
theorem mem_relativeCochains_iff_isVanishingOn {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔ IsVanishingOn φ S :=
  mem_relativeCochains_iff_forall

/-- The cup product of a relative cochain of `(X, S)` with any cochain is a relative cochain of
`(X, S)`. -/
theorem cochainCup_mem_relativeCochains_left (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p : ℕ}
    (q : ℕ) {φ : singularCochain X A p} (hφ : φ ∈ relativeCochains R X A S p)
    (ψ : singularCochain X B q) :
    cochainCup m p q φ ψ ∈ relativeCochains R X C S (p + q) :=
  mem_relativeCochains_iff_isVanishingOn.2
    ((mem_relativeCochains_iff_isVanishingOn.1 hφ).cochainCupAux_left m q (p + q) ψ)

/-- The cup product of any cochain with a relative cochain of `(X, T)` is a relative cochain of
`(X, T)`. -/
theorem cochainCup_mem_relativeCochains_right (m : A →ₗ[R] B →ₗ[R] C) {T : Set X} (p : ℕ)
    {q : ℕ} (φ : singularCochain X A p) {ψ : singularCochain X B q}
    (hψ : ψ ∈ relativeCochains R X B T q) :
    cochainCup m p q φ ψ ∈ relativeCochains R X C T (p + q) :=
  mem_relativeCochains_iff_isVanishingOn.2
    ((mem_relativeCochains_iff_isVanishingOn.1 hψ).cochainCupAux_right m p (p + q) φ)

/-- The cup product of a relative cochain of `(X, S)` and a relative cochain of `(X, T)`
vanishes on `S` and on `T`. -/
theorem cochainCup_mem_relativeCochains_inf (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCochains R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCochains R X B T q) :
    cochainCup m p q φ ψ ∈ relativeCochains R X C S (p + q) ⊓ relativeCochains R X C T (p + q) :=
  ⟨cochainCup_mem_relativeCochains_left m q hφ ψ, cochainCup_mem_relativeCochains_right m p φ hψ⟩

/-- The cup product of a relative cocycle of `(X, S)` and a relative cocycle of `(X, T)` is a
cocycle. -/
theorem cochainCup_mem_singularCocycles_of_mem_relativeCocycles (m : A →ₗ[R] B →ₗ[R] C)
    {S T : Set X} {p q : ℕ} {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q) :
    cochainCup m p q φ ψ ∈ singularCocyclesB R X C (p + q) :=
  cochainCup_mem_singularCocycles m hφ.2 hψ.2

/-- The cup product of a relative cocycle of `(X, S)` and a relative cocycle of `(X, T)` that
vanishes on `S ∪ T` is a relative cocycle of `(X, S ∪ T)`. -/
theorem cochainCup_mem_relativeCocycles_union (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q)
    (h : cochainCup m p q φ ψ ∈ relativeCochains R X C (S ∪ T) (p + q)) :
    cochainCup m p q φ ψ ∈ relativeCocycles R X C (S ∪ T) (p + q) :=
  ⟨h, cochainCup_mem_singularCocycles m hφ.2 hψ.2⟩

/-- The auxiliary form of the next statement, with the degree of the product a variable. -/
theorem exists_coboundary_eq_cochainCupAux_left (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}
    {η : singularCochain X A p} (hη : η ∈ relativeCochains R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q) (N : ℕ)
    (hN : N = p + q + 1) :
    ∃ θ ∈ relativeCochains R X C S (N - 1) ⊓ relativeCochains R X C T (N - 1),
      singularCoboundaryTo R X C N θ =
        cochainCupAux m (p + 1) q N (singularCoboundary R X A p η) ψ := by
  subst hN
  refine ⟨cochainCup m p q η ψ, cochainCup_mem_relativeCochains_inf m hη hψ.1, ?_⟩
  change singularCoboundary R X C (p + q) (cochainCupAux m p q (p + q) η ψ) = _
  rw [singularCoboundary_cochainCupAux, show singularCoboundary R X B q ψ = 0 from hψ.2]
  simp

/-- The cup product of a relative coboundary of `(X, S)` and a relative cocycle of `(X, T)` is
the coboundary of a cochain vanishing on `S` and on `T`. -/
theorem exists_coboundaryTo_eq_cochainCup_left (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCoboundaries R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q) :
    ∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
      singularCoboundaryTo R X C (p + q) θ = cochainCup m p q φ ψ := by
  cases p with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff.1 hφ]
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ p =>
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hφ
    exact exists_coboundary_eq_cochainCupAux_left m hη hψ _ (Nat.add_right_comm _ _ _)

/-- The cup product of a relative cocycle of `(X, S)` and a relative coboundary of `(X, T)` is
the coboundary of a cochain vanishing on `S` and on `T`. -/
theorem exists_coboundaryTo_eq_cochainCup_right (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
    {p q : ℕ} {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCoboundaries R X B T q) :
    ∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
      singularCoboundaryTo R X C (p + q) θ = cochainCup m p q φ ψ := by
  cases q with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff.1 hψ]
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ q =>
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hψ
    refine ⟨(-1 : ℤ) ^ p • cochainCup m p q φ η,
      Submodule.smul_of_tower_mem _ _ (cochainCup_mem_relativeCochains_inf m hφ.1 hη), ?_⟩
    change singularCoboundary R X C (p + q) ((-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ η) =
      cochainCupAux m p (q + 1) (p + q + 1) φ (singularCoboundary R X B q η)
    rw [map_zsmul, singularCoboundary_cochainCupAux,
      show singularCoboundary R X A p φ = 0 from hφ.2, smul_add, smul_smul, ← pow_add,
      ← two_mul, pow_mul]
    simp

variable {S T : Set X}

/-- **Small simplices, injectivity.**  Let `S` and `T` be open in the subspace `S ∪ T`.  A
cochain vanishing on `S ∪ T` that is the coboundary of a cochain vanishing on `S` and on `T` is
the coboundary of a cochain vanishing on `S ∪ T`: it is a relative coboundary of
`(X, S ∪ T)`. -/
theorem mem_relativeCoboundaries_union_of_coboundaryTo
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {n : ℕ} {χ : singularCochain X A n}
    (hχ : χ ∈ relativeCochains R X A (S ∪ T) n) {θ : singularCochain X A (n - 1)}
    (hθ : θ ∈ relativeCochains R X A S (n - 1) ⊓ relativeCochains R X A T (n - 1))
    (h : singularCoboundaryTo R X A n θ = χ) :
    χ ∈ relativeCoboundaries R X A (S ∪ T) n := by
  have hθS : IsVanishingOn θ S := mem_relativeCochains_iff_isVanishingOn.1 hθ.1
  have hθT : IsVanishingOn θ T := mem_relativeCochains_iff_isVanishingOn.1 hθ.2
  match n, χ, hχ, θ, hθ, h, hθS, hθT with
  | 0, χ, _, θ, _, h, _, _ =>
    rw [singularCoboundaryTo_zero] at h
    rw [← h]
    exact Submodule.zero_mem _
  | 1, χ, hχ, θ, _, h, hθS, hθT =>
    rw [singularCoboundaryTo_succ] at h
    refine mem_relativeCoboundaries_succ_iff.2 ⟨θ, mem_relativeCochains_iff_isVanishingOn.2 ?_, h⟩
    exact isVanishingOn_union_of_isVanishingOn_zero_of_isOpen_preimage (R := R) hS hT θ hθS hθT
      (h ▸ mem_relativeCochains_iff_isVanishingOn.1 hχ)
  | k + 2, χ, hχ, θ, _, h, hθS, hθT =>
    have key : ∀ θ' : singularCochain X A (k + 1), IsVanishingOn θ' S → IsVanishingOn θ' T →
        singularCoboundary R X A (k + 1) θ' = χ →
        χ ∈ relativeCoboundaries R X A (S ∪ T) (k + 2) := by
      intro θ' hθ'S hθ'T h'
      obtain ⟨ζ, -, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union_of_isOpen_preimage
        (R := R) hS hT θ' hθ'S hθ'T (h' ▸ mem_relativeCochains_iff_isVanishingOn.1 hχ)
      refine mem_relativeCoboundaries_succ_iff.2
        ⟨θ' - singularCoboundary R X A k ζ, mem_relativeCochains_iff_isVanishingOn.2 hζ, ?_⟩
      rw [map_sub, singularCoboundary_singularCoboundary, sub_zero, h']
    exact key θ hθS hθT h

/-- **Small simplices, surjectivity.**  Let `S` and `T` be open in the subspace `S ∪ T`.  A
cocycle vanishing on `S` and on `T` differs from a relative cocycle of `(X, S ∪ T)` by the
coboundary of a cochain vanishing on `S` and on `T`. -/
theorem exists_relativeCocycles_union_sub_eq_coboundaryTo
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {n : ℕ} {ξ : singularCochain X A n}
    (hξ : ξ ∈ relativeCochains R X A S n ⊓ relativeCochains R X A T n)
    (hd : singularCoboundary R X A n ξ = 0) :
    ∃ χ ∈ relativeCocycles R X A (S ∪ T) n,
      ∃ θ ∈ relativeCochains R X A S (n - 1) ⊓ relativeCochains R X A T (n - 1),
        singularCoboundaryTo R X A n θ = χ - ξ := by
  have hξS : IsVanishingOn ξ S := mem_relativeCochains_iff_isVanishingOn.1 hξ.1
  have hξT : IsVanishingOn ξ T := mem_relativeCochains_iff_isVanishingOn.1 hξ.2
  have hd' : IsVanishingOn (singularCoboundary R X A n ξ) (S ∪ T) := by
    rw [hd]
    exact isVanishingOn_zero _ _
  match n, ξ, hξ, hd, hξS, hξT, hd' with
  | 0, ξ, _, hd, hξS, hξT, hd' =>
    refine ⟨ξ, ⟨mem_relativeCochains_iff_isVanishingOn.2 ?_, hd⟩, 0, Submodule.zero_mem _, ?_⟩
    · exact isVanishingOn_union_of_isVanishingOn_zero_of_isOpen_preimage (R := R) hS hT ξ hξS hξT
        hd'
    · rw [sub_self, map_zero]
  | k + 1, ξ, _, hd, hξS, hξT, hd' =>
    obtain ⟨ζ, hζS, hζT, hζ⟩ := exists_isVanishingOn_sub_coboundary_union_of_isOpen_preimage
      (R := R) hS hT ξ hξS hξT hd'
    refine ⟨ξ - singularCoboundary R X A k ζ,
      ⟨mem_relativeCochains_iff_isVanishingOn.2 hζ, ?_⟩, -ζ,
      Submodule.neg_mem _ ⟨mem_relativeCochains_iff_isVanishingOn.2 hζS,
        mem_relativeCochains_iff_isVanishingOn.2 hζT⟩, ?_⟩
    · change singularCoboundary R X A (k + 1) (ξ - singularCoboundary R X A k ζ) = 0
      rw [map_sub, hd, singularCoboundary_singularCoboundary, sub_zero]
    · rw [singularCoboundaryTo_succ, map_neg]
      abel

end AlgebraicTopology
