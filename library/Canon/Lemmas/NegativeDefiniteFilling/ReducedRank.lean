/-
The rank of plus homology over a divisible part.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.BlockProduct
import Canon.Lemmas.NegativeDefiniteFilling.StepOnto
import Canon.Lemmas.NegativeDefiniteFilling.TowerIndex

/-!
# The rank over a divisible part

For counts of finitely many generators over a field whose differential of `+` squares to zero, the
triangle of hat, `+` and `U` shows that `U` has finite kernel and cokernel on `HF⁺`.  As it is
locally nilpotent, a part on which it is onto has finite codimension.  The codimension is bounded
by one number for every module isomorphic to `HF⁺`, so by an invariant of what it is computed from.
When the complex splits over labels into single towers, the index is the number of labels.

## Main results

* `FloerAnalysis.GradedTower.hasFiniteIndex_plusVariable`: `U` has a finite index.
* `FloerAnalysis.GradedTower.exists_divisible_finrank_le`: one bound for all isomorphic modules.
* `FloerAnalysis.GradedTower.index_eq_card`: the index is the number of towers.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology Module Function

noncomputable section

namespace FloerAnalysis.GradedTower

open IndexAdditivity FlavourLevels

variable {K : Type*} [Field K] {G : Type*} [Finite G] {c : G → G → ℤ → K}

/-- A generator has no other coordinates. -/
private theorem single_coord_of_ne {α : Type*} {a b : α} (h : a ≠ b) (r : K) :
    Finsupp.single a r b = 0 := by
  classical
  rw [Finsupp.single_apply, if_neg h]

omit [Finite G] in
open scoped Classical in
/-- A coordinate of `U`. -/
private theorem lowerLevel_coord (L : Set ℤ) (v : G × L →₀ K) (y : G) (k : L) :
    lowerLevel K G L v (y, k) =
      if h : (k : ℤ) + 1 ∈ L then v (y, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  refine Finsupp.induction_linear v ?_ (fun v w hv hw => ?_) fun p r => ?_
  · rw [map_zero]
    split_ifs <;> rfl
  · rw [map_add, Finsupp.add_apply, hv, hw]
    split_ifs <;> simp
  · obtain ⟨x, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases hx : x = y ∧ (i : ℤ) = k + 1
    · obtain ⟨rfl, hi⟩ := hx
      have h1 : (i : ℤ) - 1 = k := by omega
      have m1 : (i : ℤ) - 1 ∈ L := by rw [h1]; exact k.2
      have m2 : (k : ℤ) + 1 ∈ L := by rw [← hi]; exact i.2
      rw [dif_pos m1, dif_pos m2, show (⟨(i : ℤ) - 1, m1⟩ : L) = k from Subtype.ext h1,
        show (⟨(k : ℤ) + 1, m2⟩ : L) = i from Subtype.ext hi.symm, Finsupp.smul_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · have hl : ∀ h : (i : ℤ) - 1 ∈ L, (x, (⟨(i : ℤ) - 1, h⟩ : L)) ≠ (y, k) := fun h e => by
        have e' := congrArg Subtype.val (Prod.ext_iff.1 e).2
        change (i : ℤ) - 1 = k at e'
        exact hx ⟨(Prod.ext_iff.1 e).1, by omega⟩
      have hr : ∀ h : (k : ℤ) + 1 ∈ L, (x, i) ≠ (y, (⟨(k : ℤ) + 1, h⟩ : L)) := fun h e => by
        have e' := congrArg Subtype.val (Prod.ext_iff.1 e).2
        change (i : ℤ) = k + 1 at e'
        exact hx ⟨(Prod.ext_iff.1 e).1, e'⟩
      by_cases h1 : (i : ℤ) - 1 ∈ L
      · by_cases h2 : (k : ℤ) + 1 ∈ L
        · rw [dif_pos h1, dif_pos h2, Finsupp.smul_apply, single_coord_of_ne (hl h1),
            single_coord_of_ne (hr h2), smul_zero]
        · rw [dif_pos h1, dif_neg h2, Finsupp.smul_apply, single_coord_of_ne (hl h1), smul_zero]
      · by_cases h2 : (k : ℤ) + 1 ∈ L
        · rw [dif_neg h1, dif_pos h2, smul_zero, Finsupp.zero_apply, single_coord_of_ne (hr h2)]
        · rw [dif_neg h1, dif_neg h2, smul_zero, Finsupp.zero_apply]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_coord {L : Set ℤ}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : K)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp => ?_
    · exact fun p _ q _ h => Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
    · exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun h => Function.mem_support.1 hp
        ((congrArg (Finsupp.single p) h).trans (Finsupp.single_zero p))⟩⟩
  have hsum : levelDifferential c L (Finsupp.single (x, i) r) =
      r • finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    exact Finsupp.linearCombination_single K r (x, i)
  have hev : (finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      ∑ p ∈ hs.toFinset, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) := by
    rw [finsum_eq_sum_of_support_subset _ hs.coe_toFinset.symm.subset]
    exact map_sum (Finsupp.applyAddHom (y, k) : (G × L →₀ K) →+ K) _ _
  rw [hsum, Finsupp.smul_apply, smul_eq_mul, hev, Finset.sum_eq_single (y, k)]
  · rw [Finsupp.single_eq_same]
  · exact fun p _ hp => single_coord_of_ne hp _
  · intro h
    by_contra h'
    exact h (hs.mem_toFinset.2 (Function.mem_support.2 fun e =>
      h' (DFunLike.congr_fun e (y, k))))

/-- On levels that are not negative, and that `U` leaves only at the end, `U` commutes with the
differential. -/
private theorem commute_lowerLevel {L : Set ℤ} (hL : ∀ k ∈ L, (0 : ℤ) ≤ k)
    (key : ∀ i k : ℤ, i ∈ L → k ∈ L → ¬(i - 1 ∈ L ↔ k + 1 ∈ L) → i - 1 - k < 0)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    _root_.Commute (lowerLevel K G L) (levelDifferential c L) := by
  have hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := fun x y i _ =>
    (Set.finite_Icc (0 : ℤ) i).subset fun k hk =>
      ⟨hL k hk.1, not_lt.1 fun h => hk.2 (hneg x y (i - k) (by omega))⟩
  change lowerLevel K G L ∘ₗ levelDifferential c L = levelDifferential c L ∘ₗ lowerLevel K G L
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lowerLevel_coord]
  by_cases h1 : (i : ℤ) - 1 ∈ L
  · have e : lowerLevel K G L (Finsupp.single (x, i) r) =
        Finsupp.single (x, ⟨(i : ℤ) - 1, h1⟩) r := by
      simp only [lowerLevel, Finsupp.linearCombination_single]
      rw [dif_pos h1, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h2 : (k : ℤ) + 1 ∈ L
    · rw [dif_pos h2, e, levelDifferential_single_coord hfin, levelDifferential_single_coord hfin]
      have h : (i : ℤ) - (k + 1) = i - 1 - k := by ring
      exact congrArg (fun n => r * c x y n) h
    · rw [dif_neg h2, e, levelDifferential_single_coord hfin]
      have z : c x y ((i : ℤ) - 1 - k) = 0 :=
        hneg _ _ _ (key i k i.2 k.2 fun h => h2 (h.1 h1))
      change (0 : K) = r * c x y ((i : ℤ) - 1 - k)
      rw [z, mul_zero]
  · have e : lowerLevel K G L (Finsupp.single (x, i) r) = 0 := by
      simp only [lowerLevel, Finsupp.linearCombination_single]
      rw [dif_neg h1, smul_zero]
    by_cases h2 : (k : ℤ) + 1 ∈ L
    · rw [dif_pos h2, e, map_zero, levelDifferential_single_coord hfin]
      have hlt := key i k i.2 k.2 fun h => h1 (h.2 h2)
      have z : c x y ((i : ℤ) - (k + 1)) = 0 := hneg _ _ _ (by omega)
      change r * c x y ((i : ℤ) - (k + 1)) = 0
      rw [z, mul_zero]
    · rw [dif_neg h2, e, map_zero, Finsupp.zero_apply]

/-- On the levels of hat and of `+` the variable `U` commutes with the differential. -/
private theorem commute_hat_and_plus (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    _root_.Commute (lowerLevel K G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      _root_.Commute (lowerLevel K G Flavour.plus.levels)
        (levelDifferential c Flavour.plus.levels) := by
  constructor
  · refine commute_lowerLevel (L := Flavour.hat.levels) (fun k hk => ?_)
      (fun i k hi hk _ => ?_) hneg
    · have h : k = 0 := hk
      omega
    · have h1 : i = 0 := hi
      have h2 : k = 0 := hk
      omega
  · refine commute_lowerLevel (L := Flavour.plus.levels) (fun _ h => h)
      (fun i k _ hk hn => ?_) hneg
    have h1 : (0 : ℤ) ≤ k := hk
    by_contra h
    have h2 : (0 : ℤ) ≤ k + 1 := by omega
    have h3 : (0 : ℤ) ≤ i - 1 := by omega
    exact hn ⟨fun _ => h2, fun _ => h3⟩

/-- Over a field the hat homology of finitely many generators is finite dimensional. -/
theorem finiteDimensional_hat (hc : ∀ x y n, n < 0 → c x y n = 0)
    [Module K (levelHomology c Flavour.hat.levels)]
    [IsScalarTower K K[X] (levelHomology c Flavour.hat.levels)] :
    FiniteDimensional K (levelHomology c Flavour.hat.levels) := by
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  have hH := (commute_hat_and_plus (c := c) hc).1
  let Z := LinearMap.ker (levelDifferential c Flavour.hat.levels)
  let cl : ∀ v, levelDifferential c Flavour.hat.levels v = 0 →
      levelHomology c Flavour.hat.levels := fun v hv => cycleClass hH v hv
  let ψ : Z →ₗ[K] levelHomology c Flavour.hat.levels :=
    { toFun := fun z => cl z.1 z.2
      map_add' := fun z z' => PolynomialHomology.cycleClass_add hH z.1 z'.1 z.2 z'.2
      map_smul' := fun r z => (PolynomialHomology.C_smul_cycleClass hH r z.1 z.2).symm.trans
        (algebraMap_smul K[X] r (cl z.1 z.2)) }
  refine Module.Finite.of_surjective ψ fun g => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hH g
  exact ⟨⟨v, hv⟩, rfl⟩

variable [Module K (levelHomology c Flavour.plus.levels)]
  [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)]

/-- **The variable has a finite index on `HF⁺`**, by the triangle with the hat homology. -/
theorem hasFiniteIndex_plusVariable (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ
      levelDifferential c Flavour.plus.levels = 0) :
    HasFiniteIndex (plusVariable c) := by
  obtain ⟨i, k, hi, hk, -⟩ := exists_exact_hat_plus hc hsq
  let : Module K (levelHomology c Flavour.hat.levels) := Module.compHom _ (C : K →+* K[X])
  have : IsScalarTower K K[X] (levelHomology c Flavour.hat.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  have := finiteDimensional_hat hc
  constructor
  · have hker : LinearMap.range (i.restrictScalars K) = LinearMap.ker (plusVariable c) :=
      (LinearMap.exact_iff.1 (show Exact (i.restrictScalars K) (plusVariable c) from hi)).symm
    exact hker ▸ inferInstance
  · have hrange : LinearMap.ker (k.restrictScalars K) = LinearMap.range (plusVariable c) :=
      LinearMap.exact_iff.1 (show Exact (plusVariable c) (k.restrictScalars K) from hk)
    exact hrange ▸ (k.restrictScalars K).quotKerEquivRange.symm.finiteDimensional

/-- **One bound for all isomorphic modules.**  There is a number `N` such that on every module
isomorphic to this `HF⁺` the variable has a finite index and some part on which it is onto has
codimension at most `N`. -/
theorem exists_divisible_finrank_le (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ
      levelDifferential c Flavour.plus.levels = 0) :
    ∃ N : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V],
      Nonempty (V ≃ₗ[K[X]] levelHomology c Flavour.plus.levels) →
        HasFiniteIndex ((LinearMap.lsmul K[X] V X).restrictScalars K) ∧
        ∃ D : Submodule K V, FiniteDimensional K (V ⧸ D) ∧ finrank K (V ⧸ D) ≤ N ∧
          ∀ x ∈ D, ∃ y ∈ D, (X : K[X]) • y = x := by
  have hfin := hasFiniteIndex_plusVariable hc hsq
  obtain ⟨P, hP, -, hdiv⟩ := exists_divisible hfin exists_pow_plusVariable_eq_zero
  refine ⟨finrank K (levelHomology c Flavour.plus.levels ⧸ P), fun V _ _ _ _ ⟨e⟩ => ?_⟩
  let e₀ : V ≃ₗ[K] levelHomology c Flavour.plus.levels := e.restrictScalars K
  set u := (LinearMap.lsmul K[X] V X).restrictScalars K
  have he : ∀ x, e₀ (u x) = plusVariable c (e₀ x) := fun x => map_smul e (X : K[X]) x
  obtain ⟨hk, hq⟩ := hfin
  refine ⟨⟨?_, ?_⟩, P.comap e₀.toLinearMap, ?_⟩
  · refine FiniteDimensional.of_injective (V₂ := LinearMap.ker (plusVariable c))
      (e₀.toLinearMap.restrict (p := LinearMap.ker u) fun x hx => ?_) fun x y h =>
        Subtype.ext (e₀.injective (congrArg Subtype.val h :))
    exact LinearMap.mem_ker.2 ((he x).symm.trans (by rw [LinearMap.mem_ker.1 hx, map_zero]))
  · have hr : (LinearMap.range u).map e₀.toLinearMap = LinearMap.range (plusVariable c) := by
      rw [← LinearMap.range_comp, show e₀.toLinearMap ∘ₗ u = plusVariable c ∘ₗ e₀.toLinearMap from
        LinearMap.ext he, LinearMap.range_comp_of_range_eq_top _ e₀.range]
    exact (Submodule.Quotient.equiv _ _ e₀ hr).symm.finiteDimensional
  · have hmap : (P.comap e₀.toLinearMap).map e₀.toLinearMap = P :=
      Submodule.map_comap_eq_of_surjective e₀.surjective P
    let q := Submodule.Quotient.equiv _ P e₀ hmap
    refine ⟨q.symm.finiteDimensional, q.finrank_eq.le, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hdiv (e₀ x) hx
    refine ⟨e₀.symm y, ?_, e₀.injective ?_⟩
    · rwa [Submodule.mem_comap, LinearEquiv.coe_coe, e₀.apply_symm_apply]
    · exact (he (e₀.symm y)).trans (by rw [e₀.apply_symm_apply, hyx])

omit [Module K (levelHomology c Flavour.plus.levels)]
  [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)] in
open scoped Classical in
/-- **The index is the number of towers**: when the generators carry labels that the differential
keeps and each label has a single tower, the variable has this index on every module isomorphic to
`HF⁺`. -/
theorem index_eq_card {S : Type*} [Fintype S] {σ : G → S} {M : G → ℤ}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (H : ∀ a, IsGradedBy (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) fun x => M x.1)
    (e : ∀ a, levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.infinity.levels
      ≃ₗ[K[X]] LaurentPolynomial K)
    {V : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V]
    (f : V ≃ₗ[K[X]] levelHomology c Flavour.plus.levels) :
    ((LinearMap.lsmul K[X] V X).restrictScalars K).index = Fintype.card S := by
  let : ∀ a, Module K
      (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels) :=
    fun a => Module.compHom _ (C : K →+* K[X])
  have : ∀ a, IsScalarTower K K[X]
      (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels) :=
    fun a => .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨E, -⟩ := exists_piEquiv σ (isSummable_hat_plus hc).2 hσ
    (commute_hat_and_plus hc).2
    fun a => (H a).commute Flavour.plus
  have hA := fun a => hasFiniteIndex_and_index_plusVariable (H a) (e a)
  obtain ⟨-, hidx⟩ := hasFiniteIndex_and_index_piMap fun a => (hA a).1
  let F := (f.trans E).restrictScalars K
  set u := (LinearMap.lsmul K[X] V X).restrictScalars K with hu
  set v := piMap fun a => plusVariable (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) with hv
  have hF : ∀ x, F (u x) = v (F x) := fun x => map_smul (f.trans E) (X : K[X]) x
  have hk : (LinearMap.ker u).map F.toLinearMap = LinearMap.ker v := by
    ext y
    obtain ⟨x, rfl⟩ := F.surjective y
    rw [LinearMap.mem_ker, ← hF, F.map_eq_zero_iff]
    exact ⟨fun ⟨x', hx', h⟩ => F.injective h ▸ hx', fun h => ⟨x, h, rfl⟩⟩
  have hr : (LinearMap.range u).map F.toLinearMap = LinearMap.range v := by
    rw [← LinearMap.range_comp, show F.toLinearMap ∘ₗ u = v ∘ₗ F.toLinearMap from LinearMap.ext hF,
      LinearMap.range_comp_of_range_eq_top _ F.range]
  calc u.index = v.index := by
        rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
          ((F.submoduleMap _).trans (LinearEquiv.ofEq _ _ hk)).finrank_eq,
          (Submodule.Quotient.equiv _ _ F hr).finrank_eq]
    _ = Fintype.card S := by rw [hv, hidx]; simp [(hA _).2]

end FloerAnalysis.GradedTower

end
