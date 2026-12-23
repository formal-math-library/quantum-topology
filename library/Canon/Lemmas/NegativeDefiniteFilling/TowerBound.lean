/-
How deep the kernel of a map with finite cokernel part reaches into a tower.
-/
import Canon.Lemmas.NegativeDefiniteFilling.DegreeComponents
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The kernel of the total map on a tower

In an exact triangle whose map `h` into the source has finite rank, `h` kills the divisible part
of the third group: the image of that part is divisible and finite dimensional.  So the rank of
`h`, the dimension of the kernel of the total map `u` of a two-handle, is at most that of the
third group over its divisible part, a number `N` that depends on no diagram.  The classes of the
lowest `N + 1` degrees of a tower are independent, so `u` keeps one of them, and then some
component of `u` of shift `t` is onto on `HF^∞` with the bottom of its target at most `2 N` above
the bottom of the source moved by `t`.

## Main results

* `FloerAnalysis.IndexAdditivity.map_eq_zero_of_divisible`,
  `FloerAnalysis.IndexAdditivity.finrank_range_le_quotient`: the kernel of the total map is small.
* `FloerAnalysis.GradedTower.exists_notMem_ker`: a low class of the tower outside it.
* `FloerAnalysis.GradedTower.exists_member_bottom_le`: the component that keeps it.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology Module

noncomputable section

namespace FloerAnalysis

namespace IndexAdditivity

variable {K : Type*} [Field K] {A C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup C]
  [Module K C] {u : Module.End K A} {w : Module.End K C} {h : C →ₗ[K] A}

/-- A map of finite rank into a space with a locally nilpotent endomorphism kills what is
divisible. -/
theorem map_eq_zero_of_divisible (hh : h ∘ₗ w = u ∘ₗ h) (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0)
    [FiniteDimensional K (LinearMap.range h)] {D : Submodule K C}
    (hdiv : ∀ x ∈ D, ∃ y ∈ D, w y = x) {x : C} (hx : x ∈ D) : h x = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite K (LinearMap.range h))
  choose n hn using fun a => hnil a
  have hkill : ∀ a ∈ LinearMap.range h, (u ^ s.sup n) a = 0 := by
    rw [← hs]
    refine fun a ha => LinearMap.mem_ker.1 ((Submodule.span_le.2 fun b hb => ?_) ha)
    rw [SetLike.mem_coe, LinearMap.mem_ker,
      ← Nat.sub_add_cancel (Finset.le_sup (f := n) hb), pow_add, Module.End.mul_apply, hn,
      map_zero]
  have hpow : ∀ (m : ℕ) (z : C), h ((w ^ m) z) = (u ^ m) (h z) := by
    intro m
    induction m with
    | zero => exact fun z => rfl
    | succ m ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      exact LinearMap.congr_fun hh _
  obtain ⟨y, -, rfl⟩ : ∃ y ∈ D, (w ^ s.sup n) y = x := by
    induction s.sup n generalizing x with
    | zero => exact ⟨x, hx, rfl⟩
    | succ m ih =>
      obtain ⟨y, hy, rfl⟩ := hdiv x hx
      obtain ⟨z, hz, rfl⟩ := ih hy
      exact ⟨z, hz, by rw [pow_succ', Module.End.mul_apply]⟩
  rw [hpow]
  exact hkill _ (LinearMap.mem_range_self h y)

/-- A map of finite rank into a space with a locally nilpotent endomorphism has rank at most the
dimension of the quotient by a divisible part. -/
theorem finrank_range_le_quotient (hh : h ∘ₗ w = u ∘ₗ h) (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0)
    [FiniteDimensional K (LinearMap.range h)] (D : Submodule K C) [FiniteDimensional K (C ⧸ D)]
    (hdiv : ∀ x ∈ D, ∃ y ∈ D, w y = x) :
    finrank K (LinearMap.range h) ≤ finrank K (C ⧸ D) := by
  rw [← Submodule.range_liftQ D h fun x hx =>
    LinearMap.mem_ker.2 (map_eq_zero_of_divisible hh hnil hdiv hx)]
  exact LinearMap.finrank_range_le _

end IndexAdditivity

namespace GradedTower

open FlavourLevels

variable {K : Type*} [Field K] {G G' : Type*} [Finite G] [Finite G']
  {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} {M : G → ℤ} {M' : G' → ℤ} {a a' d d' : ℚ}

omit [Finite G] in
/-- A non-zero homogeneous class in the image of `π` is at or above the bottom. -/
theorem bottom_le_of_mem_image (hd : IsLevelTowerBottom c M a d) {k : ℤ}
    {g : levelHomology c Flavour.plus.levels} (hg : g ∈ levelPlusPiece c M k)
    (hi : g ∈ levelInfinityImage c) (hne : g ≠ 0) : d ≤ k + a := by
  refine hd.2 ⟨k, g, hg, hi, fun r hr h0 => hne ?_, rfl⟩
  have e := congrArg (fun z => C r⁻¹ • z) h0
  simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hr] using e

/-- **A low class of the tower is kept.**  A linear map on `HF⁺` with kernel of dimension at most
`N` is non-zero on a class in the image of `π` of degree at most the bottom plus `2 N`. -/
theorem exists_notMem_ker [Module K (levelHomology c Flavour.plus.levels)]
    [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)] (H : IsGradedBy c M)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹])
    (hd : IsLevelTowerBottom c M a d) {P : Type*} [AddCommGroup P] [Module K P]
    (u : levelHomology c Flavour.plus.levels →ₗ[K] P) [FiniteDimensional K (LinearMap.ker u)]
    {N : ℕ} (hN : finrank K (LinearMap.ker u) ≤ N) :
    ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels), g ∈ levelPlusPiece c M k ∧
      g ∈ levelInfinityImage c ∧ u g ≠ 0 ∧ (k : ℚ) + a ≤ d + 2 * N := by
  classical
  obtain ⟨k, g₀, hg₀, hi₀, hne₀, hk⟩ := hd.1
  obtain ⟨h₀, hh₀, hπ₀⟩ := exists_mem_infinityPiece H hg₀ hi₀
  obtain ⟨p, hp, hpdeg⟩ := exists_piLinear H
  have hg₀p : g₀ = p h₀ := (hp h₀ g₀).1 hπ₀
  have hg₀ne : p h₀ ≠ 0 := fun h => hne₀ 1 one_ne_zero (by rw [hg₀p, h, smul_zero])
  have hh₀ne : ∀ r : K, r ≠ 0 → C r • h₀ ≠ 0 := fun r hr h => hne₀ r hr
    (by rw [hg₀p, ← map_smul, h, map_zero])
  choose f hf hfne using fun j : ℕ => exists_mem_infinityPiece_add H hh₀ hh₀ne j
  have himage : ∀ h, p h ∈ levelInfinityImage c := fun h =>
    Submodule.subset_span ⟨h, (hp h _).2 rfl⟩
  have hzero : ∀ {l : ℤ} {h}, h ∈ levelInfinityPiece c M l → l < k → p h = 0 := by
    intro l h hh hl
    by_contra hne
    have := bottom_le_of_mem_image hd (hpdeg _ _ hh) (himage h) hne
    have : (l : ℚ) < k := by exact_mod_cast hl
    linarith
  have htop : ∀ j : ℕ, (X : K[X]) ^ j • p (f j) ≠ 0 := by
    intro j h
    have hfj : f j ≠ 0 := fun h' => hfne j 1 one_ne_zero (by rw [h', smul_zero])
    obtain ⟨i, l, b, he⟩ := exists_pow_smul_eq H e (hf j) hh₀ hfj
    have hX : Function.Injective fun v : levelHomology c Flavour.infinity.levels =>
        (X : K[X]) • v := (X_smul_bijective_infinity (c := c) H.finite H.eq_zero_of_neg).1
    have hXn : ∀ i : ℕ, Function.Injective fun v : levelHomology c Flavour.infinity.levels =>
        (X : K[X]) ^ i • v := by
      intro i
      induction i with
      | zero => exact fun v w hvw => by simpa using hvw
      | succ i ih => exact fun v w hvw => hX (ih (by simpa [pow_succ, mul_smul] using hvw))
    have hne : (X : K[X]) ^ i • h₀ ≠ 0 := fun h' => hg₀ne
      (by rw [hXn i (h'.trans (smul_zero _).symm), map_zero])
    have hdeg : k - 2 * (i : ℤ) = k + 2 * j - 2 * l := by
      by_contra hl
      refine hne ?_
      have h1 := pow_smul_mem_infinityPiece H hh₀ i
      have h2 : (X : K[X]) ^ i • h₀ ∈ levelInfinityPiece c M (k + 2 * j - 2 * l) := he ▸
        C_smul_mem_piece (H.commute Flavour.infinity) b (pow_smul_mem_infinityPiece H (hf j) l)
      have hint : DirectSum.IsInternal (levelInfinityPiece c M) :=
        isInternal_piece H Flavour.infinity
      let dec := hint.chooseDecomposition
      exact (DirectSum.decompose_of_mem_same _ h1).symm.trans
        (DirectSum.decompose_of_mem_ne _ h2 fun h => hl h.symm)
    have he' : h₀ = C b • (X : K[X]) ^ j • f j := by
      refine hXn i ?_
      change (X : K[X]) ^ i • h₀ = (X : K[X]) ^ i • C b • (X : K[X]) ^ j • f j
      rw [he, smul_comm ((X : K[X]) ^ i) (C b), smul_smul ((X : K[X]) ^ i), ← pow_add,
        show i + j = l by omega]
    refine hg₀ne ?_
    rw [he', map_smul, map_smul, h, smul_zero]
  have hlow : ∀ {i j : ℕ}, i < j → (X : K[X]) ^ j • p (f i) = 0 := by
    intro i j hij
    rw [← map_smul]
    exact hzero (pow_smul_mem_infinityPiece H (hf i) j) (by omega)
  let g : Fin (N + 1) → levelHomology c Flavour.plus.levels := fun j => p (f j)
  have hind : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    by_contra hne
    have hs : (Finset.univ.filter fun j => b j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.1 hne
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun j : Fin (N + 1) => (j : ℕ)) hs
    have hbj : b j ≠ 0 := (Finset.mem_filter.1 hj).2
    have e1 := congrArg (fun z => (X : K[X]) ^ (j : ℕ) • z) hb
    simp only [Finset.smul_sum, smul_zero] at e1
    rw [Finset.sum_eq_single j] at e1
    · rw [smul_comm] at e1
      exact htop j ((smul_eq_zero.1 e1).resolve_left hbj)
    · intro i _ hi
      by_cases hbi : b i = 0
      · simp [hbi]
      · rw [smul_comm, hlow (lt_of_le_of_ne
          (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbi⟩)) (Fin.val_ne_of_ne hi)),
          smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  obtain ⟨j, hj⟩ : ∃ j, u (g j) ≠ 0 := by
    by_contra hall
    let gk : Fin (N + 1) → LinearMap.ker u := fun j => ⟨g j, not_exists_not.1 hall j⟩
    have : LinearIndependent K gk := LinearIndependent.of_comp (LinearMap.ker u).subtype hind
    have := this.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  refine ⟨k + 2 * (j : ℕ), g j, hpdeg _ _ (hf j), himage _, hj, ?_⟩
  have : ((j : ℕ) : ℚ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  push_cast
  linarith

/-- **The component that keeps a class.**  If the total map of a family of maps of towers does not
send the projection of a cycle of degree `k` of `CF^∞` to a boundary, some member of shift `t` is
onto on `HF^∞` and the bottom of the target is at most `k + t`. -/
theorem exists_member_bottom_le {Γ : Type*} {φ : Γ → G → G' → ℤ → K} {f : G → G' → ℤ → K}
    {t : Γ → ℤ} (hφ : ∀ γ, IsTowerMap c c' M M' (t γ) (φ γ))
    (hfin : ∀ x y n, (Function.support fun γ => φ γ x y n).Finite)
    (hf : ∀ x y n, ∑ᶠ γ, φ γ x y n = f x y n) (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (e : levelHomology c' Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹])
    (hd' : IsLevelTowerBottom c' M' a' d') {k : ℤ} {v : G × Flavour.infinity.levels →₀ K}
    (hv : levelDifferential c Flavour.infinity.levels v = 0)
    (hs : v ∈ Finsupp.supported K K {p | levelDegree M p = k})
    (hne : levelMap f Flavour.plus.levels (plusProjection K G v) ∉
      LinearMap.range (levelDifferential c' Flavour.plus.levels)) :
    ∃ γ, d' ≤ k + t γ + a' ∧ ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ u, levelDifferential c Flavour.infinity.levels u = 0 ∧
        levelMap (φ γ) Flavour.infinity.levels u - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_levelMap_eq (fun γ => (hφ γ).eq_zero_of_neg) hfin hf
    (plusProjection K G v)
  obtain ⟨γ, hγ⟩ : ∃ γ, levelMap (φ γ) Flavour.plus.levels (plusProjection K G v) ∉
      LinearMap.range (levelDifferential c' Flavour.plus.levels) := by
    by_contra hc
    exact hne (hF ▸ Submodule.sum_mem _ fun γ _ => not_exists_not.1 hc γ)
  refine ⟨γ, ?_, fun v' hv' => (hφ γ).onto_of_ne_zero H H' e hv (fun ⟨u, hu⟩ => hγ
    ⟨plusProjection K G' u,
      by rw [← projection_differential H', hu, (hφ γ).projection_levelMap]⟩) v' hv'⟩
  have hv₁ : levelDifferential c' Flavour.infinity.levels
      (levelMap (φ γ) Flavour.infinity.levels v) = 0 := by
    rw [(hφ γ).comm, hv, map_zero]
  have hs₁ : levelMap (φ γ) Flavour.infinity.levels v ∈
      Finsupp.supported K K {p | levelDegree M' p = k + t γ} := by
    rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) v).2 fun p hp =>
      by_contra fun h => hp ((Finsupp.mem_supported' K _).1 hs p h), (hφ γ).map_filter]
    exact filter_mem_supported _ _
  have hp₁ : plusProjection K G' (levelMap (φ γ) Flavour.infinity.levels v) ∈
      Finsupp.supported K K {p | levelDegree M' p = k + t γ} := by
    rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M' p = k + t γ) _).2 fun p hp =>
      by_contra fun h => hp ((Finsupp.mem_supported' K _).1 hs₁ p h), projection_filter H']
    exact filter_mem_supported _ _
  have hw : levelDifferential c' Flavour.plus.levels
      (plusProjection K G' (levelMap (φ γ) Flavour.infinity.levels v)) = 0 := by
    rw [← projection_differential H', hv₁, map_zero]
  have := bottom_le_of_mem_image hd' (cycleClass_mem_piece (H'.commute Flavour.plus) (hv := hw)
    hp₁) (Submodule.subset_span ⟨_, (mapsToPlus_iff H' _ hv₁ _).2 rfl⟩) fun h0 => hγ <| by
      rw [← (hφ γ).projection_levelMap]
      exact (cycleClass_eq_zero (H'.commute Flavour.plus)).1 h0
  push_cast at this
  linarith

end GradedTower

end FloerAnalysis

end
