import Canon.Models.SingularCupComm

/-!
# Graded commutativity of the cup product of relative cocycles, for families

The cup product of singular cochains is graded commutative up to the coboundary of a cochain that
is built from the factors by the prism operator of `Canon.Models.SingularCupComm`. This file redoes
the one-set argument for cochains vanishing on the simplices that lie in a member of a family of
subsets: for cocycles `a`, `b` relative to the families `𝒜`, `ℬ`, the cochain
`a ⌣ b - (-1)^(pq) b ⌣ a` is the coboundary of a cochain relative to `𝒜 ∪ ℬ`.
-/

universe u

open CategoryTheory Opposite AlgebraicTopology Simplicial

namespace SingularCup

open Reversal

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- A cochain is relative to the family `𝒜` exactly when it vanishes on every simplex whose image
lies in a member of `𝒜`. -/
theorem mem_familyCochains_iff (𝒜 : Set (Set X)) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    c ∈ relativeSingularCochains R R X 𝒜 n ↔
      ∀ σ, (∃ A ∈ 𝒜, Set.range (X.toSSetObjEquiv _ σ) ⊆ A) → c σ = 0 := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply]

/-- The cup product of a cochain relative to `𝒜` and a cochain relative to `ℬ` is relative to
`𝒜 ∪ ℬ`: a simplex in a member of `𝒜` has its front face there, one in a member of `ℬ` its back
face. -/
theorem cupAt_mem_familyCochains (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (h : p + q = n)
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) (ha : a ∈ relativeSingularCochains R R X 𝒜 p)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hb : b ∈ relativeSingularCochains R R X ℬ q) :
    cupAt X n h a b ∈ relativeSingularCochains R R X (𝒜 ∪ ℬ) n := by
  rw [mem_familyCochains_iff] at ha hb ⊢
  rintro σ ⟨A, hA | hA, hσ⟩
  · simp only [cupAt]
    rw [ha _ ⟨A, hA, (range_map_subset X _ σ).trans hσ⟩, zero_mul]
  · simp only [cupAt]
    rw [hb _ ⟨A, hA, (range_map_subset X _ σ).trans hσ⟩, mul_zero]

/-- The cup product of the coboundary of a cochain relative to `𝒜` with a cocycle relative to
`ℬ` is a coboundary relative to `𝒜 ∪ ℬ`. -/
theorem cupAt_coboundary_left_mem (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (h : p + 1 + q = n)
    (u : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hu : u ∈ relativeSingularCochains R R X 𝒜 p)
    (w : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hw : w ∈ relativeSingularCocycles R R X ℬ q) :
    cupAt X n h (singularCochainCoboundary R R X p u) w ∈
      relativeSingularCoboundaries R R X (𝒜 ∪ ℬ) n := by
  obtain rfl : n = p + q + 1 := by omega
  refine ⟨(-1 : R) ^ q • singularCupProduct X u w,
    Submodule.smul_mem _ _ (cupAt_mem_familyCochains R X 𝒜 ℬ (p + q) rfl u hu w hw.1), ?_⟩
  funext σ
  have hδ : singularCochainCoboundary R R X q w = 0 := hw.2
  rw [LinearMap.map_smul, Pi.smul_apply, coboundary_cup R X p q u w σ, hδ, smul_eq_mul, mul_add,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [singularCupProduct, Pi.zero_apply, mul_zero, add_zero]
  rfl

/-- The cup product of a cocycle relative to `𝒜` with the coboundary of a cochain relative to
`ℬ` is a coboundary relative to `𝒜 ∪ ℬ`. -/
theorem cupAt_coboundary_right_mem (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (h : p + (q + 1) = n)
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hz : z ∈ relativeSingularCocycles R R X 𝒜 p)
    (v : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hv : v ∈ relativeSingularCochains R R X ℬ q) :
    cupAt X n h z (singularCochainCoboundary R R X q v) ∈
      relativeSingularCoboundaries R R X (𝒜 ∪ ℬ) n := by
  subst h
  refine ⟨singularCupProduct X z v,
    cupAt_mem_familyCochains R X 𝒜 ℬ (p + q) rfl z hz.1 v hv, ?_⟩
  funext σ
  have hδ : singularCochainCoboundary R R X p z = 0 := hz.2
  refine (coboundary_cup R X p q z v σ).trans ?_
  rw [hδ]
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add]
  rfl

/-- The cup product of a coboundary relative to `𝒜` with a cocycle relative to `ℬ` is a
coboundary relative to `𝒜 ∪ ℬ`. -/
theorem cupAt_mem_coboundaries_of_left (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (h : p + q = n)
    (x : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hx : x ∈ relativeSingularCoboundaries R R X 𝒜 p)
    (w : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hw : w ∈ relativeSingularCocycles R R X ℬ q) :
    cupAt X n h x w ∈ relativeSingularCoboundaries R R X (𝒜 ∪ ℬ) n := by
  cases p with
  | zero =>
    have hx0 : x = 0 := (Submodule.mem_bot R).1 hx
    subst hx0
    have h0 : cupAt X n h (0 : (TopCat.toSSet.obj X) _⦋0⦌ → R) w = 0 := by
      funext σ
      simp only [cupAt, Pi.zero_apply, zero_mul]
    rw [h0]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact cupAt_coboundary_left_mem R X 𝒜 ℬ n h u hu w hw

/-- The cup product of a cocycle relative to `𝒜` with a coboundary relative to `ℬ` is a
coboundary relative to `𝒜 ∪ ℬ`. -/
theorem cupAt_mem_coboundaries_of_right (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (h : p + q = n)
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hz : z ∈ relativeSingularCocycles R R X 𝒜 p)
    (y : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hy : y ∈ relativeSingularCoboundaries R R X ℬ q) :
    cupAt X n h z y ∈ relativeSingularCoboundaries R R X (𝒜 ∪ ℬ) n := by
  cases q with
  | zero =>
    have hy0 : y = 0 := (Submodule.mem_bot R).1 hy
    subst hy0
    have h0 : cupAt X n h z (0 : (TopCat.toSSet.obj X) _⦋0⦌ → R) = 0 := by
      funext σ
      simp only [cupAt, Pi.zero_apply, mul_zero]
    rw [h0]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact cupAt_coboundary_right_mem R X 𝒜 ℬ n h z hz v hv

/-- The reversal of a cocycle relative to a family is a cocycle relative to that family. -/
theorem revCochain_mem_family (𝒜 : Set (Set X)) (n : ℕ) (z : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hz : z ∈ relativeSingularCocycles R R X 𝒜 n) :
    revCochain R X n z ∈ relativeSingularCocycles R R X 𝒜 n := by
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [mem_familyCochains_iff] at hz1 ⊢
    rintro σ ⟨A, hA, hσ⟩
    show eps R n * z (revSimplex X σ) = 0
    rw [hz1 _ ⟨A, hA, (range_revSimplex X σ).trans hσ⟩, mul_zero]
  · have h : singularCochainCoboundary R R X n z = 0 := hz2
    show singularCochainCoboundary R R X n (revCochain R X n z) = 0
    rw [← revCochain_coboundary, h]
    funext σ
    simp only [revCochain, Pi.zero_apply, mul_zero]

/-- The prism operator sends cochains relative to a family to cochains relative to it. -/
theorem hom_mem_family (𝒜 : Set (Set X)) (k : ℕ) (c : (TopCat.toSSet.obj X) _⦋k + 1⦌ → R)
    (hc : c ∈ relativeSingularCochains R R X 𝒜 (k + 1)) :
    Prism.hom R X k c ∈ relativeSingularCochains R R X 𝒜 k := by
  rw [mem_familyCochains_iff] at hc ⊢
  rintro τ ⟨A, hA, hτ⟩
  simp only [Prism.hom]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hc _ ⟨A, hA, (range_act X τ _).trans hτ⟩, mul_zero]

/-- A cocycle relative to a family differs from its reversal by a coboundary relative to the
family. -/
theorem revCochain_sub_mem_family (𝒜 : Set (Set X)) (n : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) (hz : z ∈ relativeSingularCocycles R R X 𝒜 n) :
    revCochain R X n z - z ∈ relativeSingularCoboundaries R R X 𝒜 n := by
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  cases n with
  | zero =>
    have h0 : revCochain R X 0 z - z = 0 := by
      funext σ
      have hr : (Fin.rev : Fin (0 + 1) → Fin (0 + 1)) = id :=
        funext fun k => Subsingleton.elim (α := Fin 1) _ _
      simp only [Pi.sub_apply, Pi.zero_apply, revCochain, revSimplex_eq_act, hr, act_id,
        eps_zero, one_mul, sub_self]
    rw [h0]
    exact zero_mem _
  | succ m =>
    show _ ∈ (relativeSingularCochains R R X 𝒜 m).map (singularCochainCoboundary R R X m)
    exact Submodule.mem_map.2 ⟨(-1 : R) ^ m • Prism.hom R X m z,
      Submodule.smul_mem _ _ (hom_mem_family R X 𝒜 m z hz1), Prism.cob_hom R X m z hz2⟩

/-- Graded commutativity of the cup product of relative cocycles, for families:
`a ⌣ b - (-1)^(pq) b ⌣ a` is the coboundary of a cochain vanishing on the simplices that lie in a
member of `𝒜` or of `ℬ`. -/
theorem cupAt_sub_swap_mem (𝒜 ℬ : Set (Set X)) {p q : ℕ} (n : ℕ) (hn : p + q = n)
    (hn' : q + p = n) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (ha : a ∈ relativeSingularCocycles R R X 𝒜 p) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R)
    (hb : b ∈ relativeSingularCocycles R R X ℬ q) :
    cupAt X n hn a b - (-1 : R) ^ (p * q) • cupAt X n hn' b a ∈
      relativeSingularCoboundaries R R X (𝒜 ∪ ℬ) n := by
  subst hn
  have hc : singularCupProduct X a b ∈ relativeSingularCocycles R R X (𝒜 ∪ ℬ) (p + q) := by
    refine ⟨cupAt_mem_familyCochains R X 𝒜 ℬ (p + q) rfl a ha.1 b hb.1, ?_⟩
    show singularCochainCoboundary R R X (p + q) (singularCupProduct X a b) = 0
    have ha' : singularCochainCoboundary R R X p a = 0 := ha.2
    have hb' : singularCochainCoboundary R R X q b = 0 := hb.2
    funext σ
    rw [coboundary_cup R X p q a b σ, ha', hb']
    simp only [singularCupProduct, Pi.zero_apply, zero_mul, mul_zero, add_zero]
  have h1 := revCochain_sub_mem_family R X (𝒜 ∪ ℬ) (p + q) _ hc
  have hA := cupAt_mem_coboundaries_of_left R X ℬ 𝒜 (p + q) hn' _
    (revCochain_sub_mem_family R X ℬ q b hb) _ (revCochain_mem_family R X 𝒜 p a ha)
  have hB := cupAt_mem_coboundaries_of_right R X ℬ 𝒜 (p + q) hn' _ hb _
    (revCochain_sub_mem_family R X 𝒜 p a ha)
  rw [Set.union_comm ℬ 𝒜] at hA hB
  have hrev : revCochain R X (p + q) (singularCupProduct X a b) =
      (-1 : R) ^ (p * q) • cupAt X (p + q) hn' (revCochain R X q b) (revCochain R X p a) :=
    revCochain_cup R X p q a b
  have hsplit : cupAt X (p + q) rfl a b - (-1 : R) ^ (p * q) • cupAt X (p + q) hn' b a =
      -(revCochain R X (p + q) (singularCupProduct X a b) - singularCupProduct X a b) +
        (-1 : R) ^ (p * q) •
          (cupAt X (p + q) hn' (revCochain R X q b - b) (revCochain R X p a) +
            cupAt X (p + q) hn' b (revCochain R X p a - a)) := by
    rw [hrev]
    funext σ
    simp only [cupAt, singularCupProduct, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  exact add_mem (neg_mem h1) (Submodule.smul_mem _ _ (add_mem hA hB))

end SingularCup
