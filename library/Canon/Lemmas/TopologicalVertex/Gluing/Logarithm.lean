/-
The connected invariants from the exponential of their series.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Canon.AlgebraicGeometry.GromovWitten.VertexGluing
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.GraphNumber
import Canon.Lemmas.GopakumarVafa.MultipleCover
import Canon.Lemmas.Homfly.TorusKnot.ShiftParts
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams

/-!
# The logarithm of the glued vertices

Suppose that the exponential of the connected series, in the variable `x = log q`, is the expansion
of the glued vertices.  These are rational functions over `ℚ`, so, by induction on the degree of
a class, the sums over the connected graphs are rational numbers, and the rotation `x = -i u` turns
the identity into the one with `q = e ^ (i u)`.

## Main definitions

* `GromovWitten.ToricTriangulation.connectedSeries`: the genus series of a class in `x`.
* `GromovWitten.ToricTriangulation.decompositions`: the decompositions of a class.

## Main results

* `GromovWitten.ToricTriangulation.graphNumber_eq_zero`: no graphs off the effective classes.
* `GromovWitten.ToricTriangulation.graphNumber_mem_range`: the sums over the graphs are rational.
* `GromovWitten.ToricTriangulation.exists_exponentialCoeff_eq`: the form with `q = e ^ (i u)`.
-/

noncomputable section

open Finset Homfly.TorusKnot TopologicalVertex

namespace TopologicalVertex

/-- Ring maps on `ℚ(q^(1/2))` are given by the image of `q^(1/2)`. -/
theorem ratFunc_ringHom_ext {L : Type*} [CommRing L] {φ ψ : RatFunc ℚ →+* L}
    (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_)
  simpa using h

/-- The expansion in the coupling commutes with maps of the coefficients. -/
theorem laurentMap_couplingExpansion {K K' : Type*} [Field K] [Algebra ℚ K] [Field K']
    [Algebra ℚ K'] (φ : K →+* K') (R : RatFunc ℚ) :
    laurentMap φ (couplingExpansion R) = couplingExpansion (K := K') R := by
  refine RingHom.congr_fun (ratFunc_ringHom_ext (φ := (laurentMap φ).comp couplingExpansion) ?_) R
  rw [RingHom.comp_apply, couplingExpansion_X, couplingExpansion_X, halfPow, halfPow, expPow,
    expPow]
  ext n
  change φ (_) = _
  simp only [PowerSeries.coeff_coe]
  split
  · exact map_zero φ
  · have hq : ∀ q : ℚ, φ (algebraMap ℚ K q) = algebraMap ℚ K' q := fun q =>
      RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ K)) (algebraMap ℚ K')) q
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def, mul_one,
      map_mul, map_pow, hq]

end TopologicalVertex

namespace GromovWitten

/-- The rotation `-i` of the coupling. -/
def couplingRotation : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ :=
  LaurentSeries.rescale ⟨-Complex.I, Complex.I, by simp, by simp⟩

/-- **The substitution `q = e^{iu}`** is the expansion of the inverted variable at `x = -i u`. -/
theorem phaseExpansion_eq (R : RatFunc ℚ) :
    phaseExpansion R = couplingRotation (couplingExpansion (invertVariable R)) := by
  refine RingHom.congr_fun (TopologicalVertex.ratFunc_ringHom_ext (φ := phaseExpansion)
    (ψ := ((couplingRotation.toRingEquiv.toRingHom).comp couplingExpansion).comp invertVariable)
    ?_) R
  simp only [RingHom.comp_apply]
  rw [invertVariable_X, ← zpow_neg_one, couplingExpansion_X_zpow, phaseExpansion,
    ← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
  ext n
  change _ = ((_ : ℂˣ) : ℂ) * (halfPow ((-1 : ℤ) : ℂ)).coeff n
  simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, halfPow, expPow,
    halfPhase, PowerSeries.coeff_coe]
  split
  · simp
  · rename_i hn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    simp only [Int.natAbs_natCast, PowerSeries.coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val,
      Algebra.smul_def, map_inv₀, map_ofNat, Int.cast_neg, Int.cast_one]
    rw [← mul_assoc, ← mul_pow]
    ring_nf

namespace ToricTriangulation

variable (X : ToricTriangulation)

/-- The genus series of a class at `λ = -i x`; that of the zero class is left out. -/
def connectedSeries (β : ℤ × ℤ →₀ ℤ) : LaurentSeries EquivariantField :=
  HahnSeries.single (-2) 1 * HahnSeries.ofPowerSeries ℤ EquivariantField
    (PowerSeries.mk fun m =>
      if Even m ∧ β ≠ 0 then (-1) ^ (m / 2 + 1) * X.graphNumber (m / 2) β else 0)

/-- A coefficient of the connected series is a sum over graphs up to sign. -/
theorem coeff_connectedSeries {β : ℤ × ℤ →₀ ℤ} (hβ : β ≠ 0) (g : ℕ) :
    (X.connectedSeries β).coeff (2 * (g : ℤ) - 2) = (-1) ^ (g + 1) * X.graphNumber g β := by
  rw [connectedSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    if_neg (by omega), show (2 * (g : ℤ) - 2 - -2).natAbs = 2 * g by omega]
  simp [hβ]

/-- The decompositions of a class into effective classes other than `0`. -/
def decompositions (β : ℤ × ℤ →₀ ℤ) : Finset (List (ℤ × ℤ →₀ ℤ)) :=
  (X.finite_setOf_list_sum_eq β).toFinset

/-- Membership. -/
@[simp]
theorem mem_decompositions {β : ℤ × ℤ →₀ ℤ} {l : List (ℤ × ℤ →₀ ℤ)} :
    l ∈ X.decompositions β ↔
      (∀ c ∈ l, c ∈ X.invariantCurveMonoid) ∧ (0 : ℤ × ℤ →₀ ℤ) ∉ l ∧ l.sum = β :=
  Set.Finite.mem_toFinset _

/-- A choice of sources. -/
theorem nonempty_sourceChoice : Nonempty X.SourceChoice := by
  refine ⟨⟨{e | e.source.1 < e.target.1}, fun e => ?_⟩⟩
  have h : e.source.1 ≠ e.target.1 := X.source_ne_target e
  change e.source.1 < e.target.1 ↔ ¬e.target.1 < e.source.1
  omega

/-- **There are no graphs off the effective classes.** -/
theorem graphNumber_eq_zero (g : ℕ) {β : ℤ × ℤ →₀ ℤ}
    (h : β ∉ X.invariantCurveMonoid) : X.graphNumber g β = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  obtain ⟨Γ, -, hΓ⟩ := x
  exfalso
  have hmem : Γ.curveClass ∈ X.invariantCurveMonoid := sum_mem fun e _ =>
    nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self (Γ.side e))) _
  exact h (hΓ ▸ hmem)

variable {X}

/-- The sum over the decompositions in the exponential. -/
def decompositionSum (β : ℤ × ℤ →₀ ℤ) : LaurentSeries EquivariantField :=
  ∑ l ∈ X.decompositions β,
    HahnSeries.C ((l.length.factorial : EquivariantField)⁻¹) * (l.map X.connectedSeries).prod

/-- **The connected series have rational coefficients** if their exponential is the expansion of
the glued vertices. -/
theorem connectedSeries_mem_range
    (hexp : ∀ (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ),
      decompositionSum (X := X) β = couplingExpansion (invertVariable (X.gluingCoeff S β)))
    (β : ℤ × ℤ →₀ ℤ) :
    X.connectedSeries β ∈ (laurentMap (algebraMap ℚ EquivariantField)).range := by
  classical
  obtain ⟨S⟩ := X.nonempty_sourceChoice
  suffices ∀ n : ℕ, ∀ γ, (X.curveDegree γ).toNat = n →
      X.connectedSeries γ ∈ (laurentMap (algebraMap ℚ EquivariantField)).range from this _ β rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hn
    by_cases hγ : γ ∈ X.invariantCurveMonoid ∧ γ ≠ 0
    · have hmem : [γ] ∈ X.decompositions γ := by simp [hγ.1, Ne.symm hγ.2]
      have h := hexp S γ
      rw [decompositionSum, ← add_sum_erase _ _ hmem] at h
      simp only [List.length_singleton, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
        List.map_cons, List.map_nil, List.prod_singleton] at h
      rw [eq_sub_of_add_eq h]
      refine sub_mem ⟨_, laurentMap_couplingExpansion _ _⟩ (sum_mem fun l hl => ?_)
      obtain ⟨hne, hl⟩ := mem_erase.1 hl
      obtain ⟨heff, h0, hsum⟩ := X.mem_decompositions.1 hl
      refine mul_mem ⟨HahnSeries.C ((l.length.factorial : ℚ)⁻¹), ?_⟩
        (list_prod_mem fun x hx => ?_)
      · change (HahnSeries.single 0 _).map _ = HahnSeries.single 0 _
        ext m
        simp [HahnSeries.coeff_single, apply_ite (algebraMap ℚ EquivariantField), map_inv₀]
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      refine ih _ ?_ c rfl
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      have hcγ : c + (l₁ ++ l₂).sum = γ := by
        rw [← hsum]; simp only [List.sum_append, List.sum_cons]; abel
      have hrest : ∀ d ∈ l₁ ++ l₂, d ∈ X.invariantCurveMonoid := fun d hd => heff d (by
        rcases List.mem_append.1 hd with h | h <;> simp [h])
      have hlen := X.length_le_curveDegree hrest (fun h => h0 (by
        rcases List.mem_append.1 h with h | h <;> simp [h]))
      have hne' : l₁ ++ l₂ ≠ [] := fun h => hne (by
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
        simpa using hsum)
      have := List.length_pos_of_ne_nil hne'
      have := X.curveDegree_pos_of_mem (heff c hc) (fun h => h0 (h ▸ hc))
      rw [← hn, ← hcγ, map_add]
      omega
    · refine ⟨0, ?_⟩
      rw [map_zero, connectedSeries]
      have : ∀ m : ℕ, (if Even m ∧ γ ≠ 0 then (-1) ^ (m / 2 + 1) * X.graphNumber (m / 2) γ
          else 0) = 0 := fun m => by
        split_ifs with h
        · rw [X.graphNumber_eq_zero _ (fun hmem => hγ ⟨hmem, h.2⟩), mul_zero]
        · rfl
      simp only [this]
      rw [show (PowerSeries.mk fun _ => (0 : EquivariantField)) = 0 from rfl, map_zero, mul_zero]

/-- **The sums over the graphs are rational** under the same hypothesis. -/
theorem graphNumber_mem_range
    (hexp : ∀ (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ),
      decompositionSum (X := X) β = couplingExpansion (invertVariable (X.gluingCoeff S β)))
    (g : ℕ) {β : ℤ × ℤ →₀ ℤ} (hβ : β ≠ 0) :
    ∃ q : ℚ, X.graphNumber g β = algebraMap ℚ EquivariantField q := by
  obtain ⟨f, hf⟩ := connectedSeries_mem_range hexp β
  refine ⟨(-1) ^ (g + 1) * f.coeff (2 * (g : ℤ) - 2), ?_⟩
  have h : algebraMap ℚ EquivariantField (f.coeff (2 * (g : ℤ) - 2)) = _ :=
    (congrArg (fun s : LaurentSeries EquivariantField => s.coeff (2 * (g : ℤ) - 2)) hf).trans
      (X.coeff_connectedSeries hβ g)
  rw [map_mul, h, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- **The gluing formula at `q = e ^ (i u)`** from the exponential identity in `x`. -/
theorem exists_exponentialCoeff_eq
    (hexp : ∀ (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ),
      decompositionSum (X := X) β = couplingExpansion (invertVariable (X.gluingCoeff S β))) :
    ∃ N : ℕ → X.secondHomology → ℚ,
      (∀ (g : ℕ) (β : X.secondHomology), β ≠ 0 →
        X.graphNumber g β = algebraMap ℚ EquivariantField (N g β)) ∧
      (∀ (g : ℕ) (β : X.secondHomology),
        (β : ℤ × ℤ →₀ ℤ) ∉ X.invariantCurveMonoid → N g β = 0) ∧
      ∀ (S : X.SourceChoice) (β : X.secondHomology),
        HahnSeries.map (exponentialCoeff N β) (algebraMap ℚ ℂ) =
          phaseExpansion (X.gluingCoeff S β) := by
  classical
  have hex : ∀ (g : ℕ) (β : ℤ × ℤ →₀ ℤ), ∃ r : ℚ,
      (if β = 0 then 0 else X.graphNumber g β) = algebraMap ℚ EquivariantField r := fun g β => by
    split_ifs with h
    · exact ⟨0, (map_zero _).symm⟩
    · exact graphNumber_mem_range hexp g h
  choose q hq' using hex
  have hq : ∀ g (β : ℤ × ℤ →₀ ℤ), β ≠ 0 →
      X.graphNumber g β = algebraMap ℚ EquivariantField (q g β) := fun g β h => by
    rw [← hq', if_neg h]
  have hzero : ∀ g (β : ℤ × ℤ →₀ ℤ), β ∉ X.invariantCurveMonoid ∨ β = 0 → q g β = 0 := fun g β h =>
    (algebraMap ℚ EquivariantField).injective (by
      rw [← hq', map_zero]
      split_ifs with h0
      · rfl
      · exact X.graphNumber_eq_zero g (h.resolve_right h0))
  refine ⟨fun g β => q g β, fun g β h => hq g β (by simpa using h),
    fun g β h => hzero g β (Or.inl h), fun S β => ?_⟩
  set toU : LaurentSeries ℚ →+* LaurentSeries ℂ := laurentMap (algebraMap ℚ ℂ)
  set u : (ℤ × ℤ →₀ ℤ) → LaurentSeries ℚ := fun γ => genusSeries (fun g => q g γ) with hu
  set x : (ℤ × ℤ →₀ ℤ) → LaurentSeries ℚ := fun γ =>
    genusSeries (fun g => (-1) ^ (g + 1) * q g γ) with hx
  have hxK : ∀ γ, laurentMap (algebraMap ℚ EquivariantField) (x γ) = X.connectedSeries γ := by
    intro γ
    ext m
    change algebraMap ℚ EquivariantField ((x γ).coeff m) = _
    rw [hx, connectedSeries]
    simp only [genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    split
    · exact map_zero _
    · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases eq_or_ne γ 0 with rfl | hγ
      · simp [hzero _ 0 (Or.inr rfl)]
      · simp only [ne_eq, hγ, not_false_eq_true, and_true]
        split
        · rw [map_mul, map_pow, map_neg, map_one, hq _ _ hγ]
        · exact map_zero _
  have hxu : ∀ γ, couplingRotation (toU (x γ)) = toU (u γ) := by
    intro γ
    ext m
    change ((_ : ℂˣ) : ℂ) * algebraMap ℚ ℂ ((x γ).coeff m) = algebraMap ℚ ℂ ((u γ).coeff m)
    by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
    · obtain ⟨g, rfl⟩ := hm
      rw [hx, hu, coeff_genusSeries, coeff_genusSeries, map_mul, map_pow, map_neg, map_one,
        ← mul_assoc, Units.val_zpow_eq_zpow_val]
      change (-Complex.I) ^ (2 * (g : ℤ) - 2) * _ * _ = _
      rw [show 2 * (g : ℤ) - 2 = 2 * ((g : ℤ) - 1) by ring, zpow_mul,
        show (-Complex.I) ^ (2 : ℤ) = -1 by simp, zpow_sub₀ (by norm_num),
        zpow_natCast, zpow_one, pow_succ, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]
      norm_num
    · push Not at hm
      rw [hx, hu, coeff_genusSeries_of_ne _ hm, coeff_genusSeries_of_ne _ hm, map_zero, mul_zero]
  set E : ((ℤ × ℤ →₀ ℤ) → LaurentSeries ℚ) → LaurentSeries ℚ := fun f =>
    ∑ l ∈ X.decompositions β, HahnSeries.C ((l.length.factorial : ℚ)⁻¹) * (l.map f).prod with hE
  have hC : ∀ {K : Type} [Field K] [Algebra ℚ K] (c : ℕ),
      laurentMap (algebraMap ℚ K) (HahnSeries.C ((c : ℚ)⁻¹)) = HahnSeries.C ((c : K)⁻¹) := by
    intro K _ _ c
    change (HahnSeries.single 0 _).map _ = HahnSeries.single 0 _
    ext m
    simp [HahnSeries.coeff_single, apply_ite (algebraMap ℚ K), map_inv₀]
  have hrat : E x = couplingExpansion (invertVariable (X.gluingCoeff S β)) := by
    refine (laurentMap (algebraMap ℚ EquivariantField)).injective ?_
    rw [laurentMap_couplingExpansion, ← hexp S β, hE, decompositionSum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, hC, map_list_prod, List.map_map]
    exact congrArg _ (congrArg _ (List.map_congr_left fun c _ => hxK c))
  have hrot : couplingRotation (toU (E x)) = toU (E u) := by
    rw [hE]
    simp only [map_sum, map_mul, map_list_prod, List.map_map]
    refine sum_congr rfl fun l _ => ?_
    congr 1
    · simp [toU]
    · exact congrArg _ (List.map_congr_left fun c _ => hxu c)
  have hexpC : exponentialCoeff (fun g (γ : X.secondHomology) => q g γ) β = E u := by
    set t : Finset (List X.secondHomology) := (X.decompositions β).preimage
      (List.map Subtype.val) (List.map_injective_iff.2 Subtype.val_injective).injOn
    rw [exponentialCoeff, finsum_mem_eq_sum_of_subset _ (t := t) ?_ ?_]
    · refine sum_nbij (List.map Subtype.val) (fun l hl => mem_preimage.1 hl)
        (List.map_injective_iff.2 Subtype.val_injective).injOn (fun l hl => ?_) fun l _ => ?_
      · obtain ⟨heff, h0, hsum⟩ := X.mem_decompositions.1 (Finset.mem_coe.1 hl)
        refine ⟨l.pmap Subtype.mk fun c hc => X.invariantCurveMonoid_le (heff c hc), ?_, ?_⟩
        · rw [Finset.mem_coe, mem_preimage, List.map_pmap, List.pmap_eq_map, List.map_id']
          exact X.mem_decompositions.2 ⟨heff, h0, hsum⟩
        · rw [List.map_pmap, List.pmap_eq_map, List.map_id']
      · rw [List.length_map, List.map_map, hu]
        rfl
    · rintro l ⟨⟨h0, hsum⟩, hne⟩
      rw [Finset.mem_coe, mem_preimage, mem_decompositions]
      refine ⟨fun c hc => ?_, fun h => ?_, ?_⟩
      · obtain ⟨⟨c, hc'⟩, hcl, rfl⟩ := List.mem_map.1 hc
        by_contra hneff
        refine hne ?_
        dsimp only
        rw [List.prod_eq_zero, mul_zero]
        refine List.mem_map.2 ⟨⟨c, hc'⟩, hcl, ?_⟩
        ext m
        simp [genusSeries, hzero _ c (Or.inl hneff),
          show (PowerSeries.mk fun _ : ℕ => (0 : ℚ)) = 0 from rfl]
      · obtain ⟨c, hc, hc0⟩ := List.mem_map.1 h
        exact h0 ((Subtype.ext hc0 : c = 0) ▸ hc)
      · rw [← hsum]
        exact (map_list_sum X.secondHomology.subtype l).symm
    · intro l hl
      obtain ⟨-, h0, hsum⟩ := X.mem_decompositions.1 (mem_preimage.1 (Finset.mem_coe.1 hl))
      refine ⟨fun h => h0 (List.mem_map.2 ⟨0, h, rfl⟩), Subtype.ext ?_⟩
      rw [← hsum]
      exact map_list_sum X.secondHomology.subtype l
  rw [hexpC, show HahnSeries.map (E u) (algebraMap ℚ ℂ) = toU (E u) from rfl, ← hrot, hrat,
    phaseExpansion_eq, laurentMap_couplingExpansion]

end ToricTriangulation

end GromovWitten
