/-
The Gysin sequence of a Thom cocycle.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.OpenCochains.CupHom
import Canon.Lemmas.OpenCochains.Shift
import Canon.Lemmas.OpenCochains.Transfer
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# The Gysin sequence

Let `q : W → B` have a section `z` with `z ∘ q` homotopic to the identity, and let `η` be a
relative cocycle of degree `k + 1` of `(W, D)` whose product is an isomorphism
`H^n(B) ≅ H^(n + k + 1)(W, D)`, the groups of `(W, D)` of degree at most `k` being zero.
With `e` the pull-back of `η` to `B` along `z` (the Euler class of `η`) the sequence

`H^n(B) → H^(n + k + 1)(B) → H^(n + k + 1)(D) → H^(n + 1)(B) → H^(n + k + 2)(B)`

of the product with `e` and the pull-back to `D` is exact, here in the forms used to compute the
cohomology of `B` from that of `D`.

## Main definitions

* `OpenCochains.eulerClass z η`: the pull-back of `η` to the base.
* `OpenCochains.pullToComplement q D n`: the pull-back to `D`.
* `OpenCochains.HasThomIso q η`: the product with `η` is an isomorphism.

## Main results

* `OpenCochains.hasThomIso_of_thomHom`, `OpenCochains.hasThomIso_of_quadHom`: exactness of the
  cones of the products with cocycles of degree `2` and `4` gives the isomorphism.
* `OpenCochains.HasThomIso.pullToComplement_eq_zero_iff`,
  `OpenCochains.HasThomIso.injective_pullToComplement`:
  exactness at `H^(n + k + 1)(B)` and the start of the sequence.
* `OpenCochains.HasThomIso.injective_cup_eulerClass`: the product with `e` is injective in
  degree `n` when the pull-back to `D` is surjective in degree `n + k`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  (q : C(W, B)) (z : C(B, W)) {D : Set W} {k : ℕ} (η : relativeCocycles R W R D k)

variable (R D) in
/-- The pull-back of a class of the base to `D`. -/
noncomputable def pullToComplement (n : ℕ) :
    singularCohomologyB R B R n →ₗ[R] singularCohomologyB R ↥D R n :=
  singularCohomologyB.map R R n (q.comp ((ContinuousMap.id W).restrict D))

/-- The absolute class of a relative cocycle. -/
noncomputable def absoluteClass : singularCohomologyB R W R k :=
  Submodule.Quotient.mk (⟨η.1, η.2.2⟩ : singularCocyclesB R W R k)

/-- The pull-back of a relative cocycle of `(W, D)` to the base along a section. -/
noncomputable def eulerClass : singularCohomologyB R B R k :=
  singularCohomologyB.map R R k z (absoluteClass η)

/-- An absolute class restricts to zero on `D` when it comes from the pair. -/
theorem map_restrict_absoluteClass :
    singularCohomologyB.map R R k ((ContinuousMap.id W).restrict D) (absoluteClass η) = 0 := by
  rw [absoluteClass, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    coe_singularCocycleMap, mem_relativeCochains_iff_restrict_eq_zero.1 η.2.1]
  exact Submodule.zero_mem _

variable {q z}

/-- The projection undoes the section in cohomology. -/
theorem map_section_map (hz : q.comp z = ContinuousMap.id B) {n : ℕ}
    (β : singularCohomologyB R B R n) :
    singularCohomologyB.map R R n z (singularCohomologyB.map R R n q β) = β := by
  rw [singularCohomologyB.map_map, hz, singularCohomologyB.map_id]
  rfl

/-- The section undoes the projection in cohomology. -/
theorem map_map_section (hzq : (z.comp q).Homotopic (ContinuousMap.id W)) {n : ℕ}
    (β : singularCohomologyB R W R n) :
    singularCohomologyB.map R R n q (singularCohomologyB.map R R n z β) = β := by
  rw [singularCohomologyB.map_map, singularCohomologyB.map_apply_eq_of_homotopic n hzq,
    singularCohomologyB.map_id]
  rfl

/-- The product with the Euler class pulls back to the product with `η`. -/
theorem map_cup_eulerClass (hzq : (z.comp q).Homotopic (ContinuousMap.id W)) {n : ℕ}
    (α : singularCohomologyB R B R n) :
    singularCohomologyB.map R R (n + k) q
        (cupProductB (LinearMap.mul R R) α (eulerClass z η)) =
      cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R n q α) (absoluteClass η) := by
  rw [singularCohomologyB.map_cupProductB, eulerClass, map_map_section hzq]

/-- A product with the Euler class pulls back to zero on `D`. -/
theorem pullToComplement_cup_eulerClass (hzq : (z.comp q).Homotopic (ContinuousMap.id W)) {n : ℕ}
    (α : singularCohomologyB R B R n) :
    pullToComplement R q D (n + k) (cupProductB (LinearMap.mul R R) α (eulerClass z η)) = 0 := by
  rw [pullToComplement, ← singularCohomologyB.map_map, map_cup_eulerClass η hzq,
    singularCohomologyB.map_cupProductB, map_restrict_absoluteClass, map_zero]

/-- A class of the base that is zero on `D` pulls back to the class of a cocycle of the pair. -/
theorem exists_relative_of_pullToComplement_eq_zero {n : ℕ}
    (φ : singularCocyclesB R B R (n + 1))
    (hφ : pullToComplement R q D (n + 1) (Submodule.Quotient.mk φ) = 0) :
    ∃ ψ : singularCochain W R n, singularCochainMap R R (n + 1) q φ.1 -
      singularCoboundary R W R n ψ ∈ relativeCochains R W R D (n + 1) := by
  rw [pullToComplement, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    coe_singularCocycleMap] at hφ
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 hφ
  refine ⟨singularCochainExtend R R n ((ContinuousMap.id W).restrict D) ψ, ?_⟩
  rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend n _ (restrict_id_injective D), hψ,
    singularCochainMap_comp, LinearMap.comp_apply, sub_self]

/-- A coboundary on `D` is the restriction of a cocycle of `W`. -/
theorem exists_cocycle_restrict_eq {n : ℕ} {χ : singularCochain ↥D R n}
    (hχ : χ ∈ singularCoboundariesB R ↥D R n) :
    ∃ v : singularCochain W R n, singularCoboundary R W R n v = 0 ∧
      singularCochainMap R R n ((ContinuousMap.id W).restrict D) v = χ := by
  cases n with
  | zero => exact ⟨0, map_zero _, by rw [map_zero, mem_singularCoboundaries_zero_iff.1 hχ]⟩
  | succ j =>
    obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 hχ
    exact ⟨singularCoboundary R W R j
      (singularCochainExtend R R j ((ContinuousMap.id W).restrict D) ζ),
      singularCoboundary_sq_apply _ _ _ _ _, by
        rw [singularCochainMap_singularCoboundary,
          singularCochainMap_singularCochainExtend j _ (restrict_id_injective D), hζ]⟩

variable (q) in
/-- The product with `η` is an isomorphism `H^n(B) ≅ H^(n + k + 1)(W, D)` and the pair has no
cohomology in degrees up to `k`, in the forms used for the Gysin sequence. -/
structure HasThomIso {k : ℕ} (η : relativeCocycles R W R D (k + 1)) : Prop where
  /-- A relative cocycle of degree `0` is zero. -/
  zero : ∀ c : relativeCochains R W R D 0, singularCoboundary R W R 0 c.1 = 0 → c.1 = 0
  /-- A relative cocycle of degree `1, …, k` is a relative coboundary. -/
  primitive : ∀ n < k, ∀ c : relativeCochains R W R D (n + 1),
    singularCoboundary R W R (n + 1) c.1 = 0 →
      ∃ e : relativeCochains R W R D n, c.1 = singularCoboundary R W R n e.1
  /-- A relative cocycle of degree `n + k + 1` is a product with `η` up to a relative
  coboundary. -/
  cup_add : ∀ n (c : relativeCochains R W R D (n + (k + 1))),
    singularCoboundary R W R (n + (k + 1)) c.1 = 0 →
      ∃ (a : singularCocyclesB R B R n) (e : relativeCochains R W R D (n + k)),
        c.1 = cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
            (singularCochainMap R R n q a.1) η.1 +
          singularCoboundary R W R (n + k) e.1
  /-- A cocycle of the base whose product with `η` is a relative coboundary is a coboundary. -/
  injective : ∀ n (φ : singularCocyclesB R B R n) (b : relativeCochains R W R D (n + k)),
    singularCoboundary R W R (n + k) b.1 =
        cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
          (singularCochainMap R R n q φ.1) η.1 →
      φ.1 ∈ singularCoboundariesB R B R n

/-- Exactness of the cone of the product with a cocycle of degree `2` gives the isomorphism. -/
theorem hasThomIso_of_thomHom {η : relativeCocycles R W R D 2}
    (hη : ∀ n, (CochainSystem.cone (thomHom q η)).IsExactAt univ n) :
    HasThomIso q (k := 1) η where
  zero c hc := mem_pairVanish_univ_iff.1
    (CochainSystem.isExactAt_zero_of_isExactAt_cone _ (hη 0) c (mem_pairVanish_univ_iff.2 hc))
  primitive n hn c hc := by
    obtain rfl : n = 0 := by omega
    obtain ⟨a, e, -, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (hη 1) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    have h : c.1 - 0 - singularCoboundary R W R 0 e.1 = 0 := mem_pairVanish_univ_iff.1 he
    exact ⟨e, by rwa [sub_zero, sub_eq_zero] at h⟩
  cup_add n c hc := by
    obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (hη (n + 2)) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    refine ⟨⟨a.1, LinearMap.mem_ker.2 (mem_pairVanish_univ_iff.1 ha)⟩, e, ?_⟩
    have h : c.1 - cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
        (singularCochainMap R R n q a.1) η.1 - singularCoboundary R W R (n + 1) e.1 = 0 :=
      mem_pairVanish_univ_iff.1 he
    rw [sub_sub, sub_eq_zero] at h
    exact h
  injective n φ b hb := by
    obtain ⟨y, hy⟩ := CochainSystem.injective_of_isExactAt_cone _ (hη (n + 1))
      (a := (⟨φ.1, mem_relativeCochains_empty _⟩ : relativeCochains R B R (∅ : Set B) n))
      (b := b) (mem_pairVanish_univ_iff.2 (LinearMap.mem_ker.1 φ.2))
      (mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hb.symm))
    cases n with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff]
      have h0 : φ.1 - (0 : singularCochain B R 0) = 0 := mem_pairVanish_univ_iff.1 hy
      rwa [sub_zero] at h0
    | succ m =>
      have h0 : φ.1 - singularCoboundary R B R m y.1 = 0 := mem_pairVanish_univ_iff.1 hy
      exact mem_singularCoboundaries_succ_iff.2 ⟨y.1, (sub_eq_zero.1 h0).symm⟩

/-- Exactness of the cone of the product with a cocycle of degree `4` gives the isomorphism. -/
theorem hasThomIso_of_quadHom {η : relativeCocycles R W R D 4}
    (hη : ∀ n, (CochainSystem.cone (quadHom q η)).IsExactAt univ n) :
    HasThomIso q (k := 3) η where
  zero c hc := mem_pairVanish_univ_iff.1
    (CochainSystem.isExactAt_zero_of_isExactAt_cone _ (hη 0) c (mem_pairVanish_univ_iff.2 hc))
  primitive n hn c hc := by
    obtain ⟨a, e, -, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (hη (n + 1)) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    have h0 : (quadHom q η).app n a = 0 := by
      match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    rw [h0, sub_zero] at he
    exact ⟨e, sub_eq_zero.1 (mem_pairVanish_univ_iff.1 he)⟩
  cup_add n c hc := by
    obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (hη (n + 4)) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    refine ⟨⟨a.1, LinearMap.mem_ker.2 (mem_pairVanish_univ_iff.1 ha)⟩, e, ?_⟩
    have h : c.1 - cochainCupAux (LinearMap.mul R R) n 4 (n + 4)
        (singularCochainMap R R n q a.1) η.1 - singularCoboundary R W R (n + 3) e.1 = 0 :=
      mem_pairVanish_univ_iff.1 he
    rw [sub_sub, sub_eq_zero] at h
    exact h
  injective n φ b hb := by
    obtain ⟨y, hy⟩ := CochainSystem.injective_of_isExactAt_cone _ (hη (n + 3))
      (a := (⟨φ.1, mem_relativeCochains_empty _⟩ : relativeCochains R B R (∅ : Set B) n))
      (b := b) (mem_pairVanish_univ_iff.2 (LinearMap.mem_ker.1 φ.2))
      (mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hb.symm))
    cases n with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff]
      have h0 : φ.1 - (0 : singularCochain B R 0) = 0 := mem_pairVanish_univ_iff.1 hy
      rwa [sub_zero] at h0
    | succ m =>
      have h0 : φ.1 - singularCoboundary R B R m y.1 = 0 := mem_pairVanish_univ_iff.1 hy
      exact mem_singularCoboundaries_succ_iff.2 ⟨y.1, (sub_eq_zero.1 h0).symm⟩

namespace HasThomIso

variable {k : ℕ} {η : relativeCocycles R W R D (k + 1)}
  (hz : q.comp z = ContinuousMap.id B) (hzq : (z.comp q).Homotopic (ContinuousMap.id W))
  (h : HasThomIso q η)

include h

include hz

/-- The pull-back to `D` is injective in degrees up to `k`. -/
theorem injective_pullToComplement {n : ℕ} (hn : n ≤ k) :
    Function.Injective (pullToComplement R q D n) := by
  refine (injective_iff_map_eq_zero _).2 fun β hβ => ?_
  rw [← map_section_map hz β]
  suffices hq : singularCohomologyB.map R R n q β = 0 by rw [hq, map_zero]
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq β
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff, coe_singularCocycleMap]
  have hd : singularCoboundary R W R n (singularCochainMap R R n q φ.1) = 0 := by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 φ.2, map_zero]
  cases n with
  | zero =>
    rw [pullToComplement, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      coe_singularCocycleMap, mem_singularCoboundaries_zero_iff, singularCochainMap_comp,
      LinearMap.comp_apply] at hβ
    rw [mem_singularCoboundaries_zero_iff]
    exact h.zero ⟨_, mem_relativeCochains_iff_restrict_eq_zero.2 hβ⟩ hd
  | succ j =>
    obtain ⟨ψ, hψ⟩ := exists_relative_of_pullToComplement_eq_zero φ hβ
    obtain ⟨e, he⟩ := h.primitive j (by omega) ⟨_, hψ⟩ (by
      rw [map_sub, hd, singularCoboundary_sq_apply, sub_zero])
    refine mem_singularCoboundaries_succ_iff.2 ⟨ψ + e.1, ?_⟩
    rw [map_add, ← he, add_sub_cancel]

include hzq

/-- **Exactness at `H^(n + k + 1)(B)`.** -/
theorem pullToComplement_eq_zero_iff {n : ℕ} (β : singularCohomologyB R B R (n + (k + 1))) :
    pullToComplement R q D (n + (k + 1)) β = 0 ↔
      ∃ α, cupProductB (LinearMap.mul R R) α (eulerClass z η) = β := by
  refine ⟨fun hβ => ?_, fun ⟨α, hα⟩ => hα ▸ pullToComplement_cup_eulerClass η hzq α⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq β
  obtain ⟨ψ, hψ⟩ := exists_relative_of_pullToComplement_eq_zero (n := n + k) φ hβ
  obtain ⟨a, e, he⟩ := h.cup_add n ⟨_, hψ⟩ (by
    change singularCoboundary R W R (n + k + 1)
      (singularCochainMap R R (n + k + 1) q φ.1 - singularCoboundary R W R (n + k) ψ) = 0
    rw [map_sub, singularCoboundary_sq_apply, sub_zero]
    exact (singularCochainMap_singularCoboundary R R _ q φ.1).symm.trans
      ((congrArg (singularCochainMap R R _ q) (LinearMap.mem_ker.1 φ.2)).trans (map_zero _)))
  refine ⟨Submodule.Quotient.mk a, ?_⟩
  refine Function.LeftInverse.injective (fun β => map_section_map hz β) ?_
  refine (map_cup_eulerClass η hzq _).trans ?_
  refine singularCohomologyB.mk_eq_mk_iff.2 ((mem_singularCoboundaries_succ_iff (n := n + k)).2
    ⟨-ψ - e.1, ?_⟩)
  change singularCoboundary R W R (n + k) (-ψ - e.1) =
    cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
        (singularCochainMap R R n q a.1) η.1 -
      singularCochainMap R R (n + (k + 1)) q φ.1
  rw [eq_sub_of_add_eq he.symm, map_sub, map_neg]
  have aux : ∀ A B C : singularCochain W R (n + k + 1), -B - C = A - B - C - A := fun A B C => by
    abel
  exact aux (singularCochainMap R R (n + k + 1) q φ.1) _ _

omit hz

/-- The product with the Euler class is injective in degree `n` when the pull-back to `D` is
surjective in degree `n + k`. -/
theorem injective_cup_eulerClass {n : ℕ}
    (hsurj : Function.Surjective (pullToComplement R q D (n + k))) :
    Function.Injective fun α : singularCohomologyB R B R n =>
      cupProductB (LinearMap.mul R R) α (eulerClass z η) := by
  intro α α' hα
  rw [← sub_eq_zero]
  replace hα : cupProductB (LinearMap.mul R R) (α - α') (eulerClass z η) = 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact hα
  generalize α - α' = α at hα ⊢
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq α
  have hq := (map_cup_eulerClass η hzq _).symm.trans
    ((congrArg (singularCohomologyB.map R R (n + (k + 1)) q) hα).trans (map_zero _))
  replace hq := singularCohomologyB.mk_eq_zero_iff.1 hq
  obtain ⟨w, hw⟩ := (mem_singularCoboundaries_succ_iff (n := n + k)).1 hq
  change singularCoboundary R W R (n + k) w = cochainCupAux (LinearMap.mul R R) n (k + 1)
    (n + (k + 1)) (singularCochainMap R R n q φ.1) η.1 at hw
  have hD : cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
      (singularCochainMap R R n q φ.1) η.1 ∈ relativeCochains R W R D (n + (k + 1)) :=
    cochainCupAux_mem_relativeCochains_right _ η.2.1 _ _ _
  obtain ⟨γ, hγ⟩ := hsurj (Submodule.Quotient.mk ⟨singularCochainMap R R (n + k)
    ((ContinuousMap.id W).restrict D) w, LinearMap.mem_ker.2 (by
      rw [← singularCochainMap_singularCoboundary, hw]
      exact mem_relativeCochains_iff_restrict_eq_zero.1 hD)⟩)
  obtain ⟨θ, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  rw [pullToComplement, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff,
    coe_singularCocycleMap] at hγ
  obtain ⟨v, hv, hvD⟩ := exists_cocycle_restrict_eq (W := W) hγ
  change _ = singularCochainMap R R (n + k) (q.comp ((ContinuousMap.id W).restrict D)) θ.1 -
    singularCochainMap R R (n + k) ((ContinuousMap.id W).restrict D) w at hvD
  rw [singularCochainMap_comp, LinearMap.comp_apply] at hvD
  have hw' : w - singularCochainMap R R (n + k) q θ.1 + v ∈
      relativeCochains R W R D (n + k) := by
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_add, map_sub, hvD, sub_add_sub_cancel,
      sub_self]
  refine singularCohomologyB.mk_eq_zero_iff.2 (h.injective n φ ⟨_, hw'⟩ ?_)
  rw [map_add, map_sub, hw, hv, ← singularCochainMap_singularCoboundary,
    LinearMap.mem_ker.1 θ.2, map_zero, sub_zero, add_zero]

include hz

end HasThomIso

end OpenCochains
