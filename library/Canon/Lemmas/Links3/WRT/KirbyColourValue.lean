import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Level
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Published3.WRT.KirbyColour

/-!
# Kirby colours on closed braids

The value of a framed link with one colour on all components is a state sum on a braid word whose
closure is the link.  So strong Kirby colours are Kirby colours.  At the twelfth root of unity
`exp (π i / 6)` the algebra `sl₂` has a Kirby colour with different values on the unknots with the
framings `1` and `-1`.

## Main results

* `Published3.WRT.Lie.IsColouredValue.unique`
* `Published3.WRT.Lie.isColouredValue_of_isFramedClosure`
* `Published3.WRT.Lie.IsColour.exists_isHighestWeightSum`
* `Published3.WRT.Lie.isKirbyColour_of_isStrongKirbyColor`
* `Published3.WRT.Lie.inertia_linkingMatrix_unknot`
* `Published3.WRT.Lie.exists_isKirbyColour_sl2`
-/

open scoped Manifold
open Metric QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue
open _root_.WRT.Lie (ratParam IsStrongKirbyColor IsStrongKirbyLevel)

noncomputable section

namespace Published3.WRT.Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}
  {Ω : (I → ℤ) → RatFunc ℂ} {m n N : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {w : List (Fin (n - 1) × Bool)}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- A framed link has at most one value for given colours. -/
theorem IsColouredValue.unique {κ : Fin m → (I → ℤ) → RatFunc ℂ} {z z' : ℂ}
    (h : IsColouredValue C ζ L κ z) (h' : IsColouredValue C ζ L κ z') : z = z' := by
  obtain ⟨-, -, J, hJ, rfl⟩ := h
  obtain ⟨-, -, J', hJ', rfl⟩ := h'
  refine congrArg _ (finsum_congr fun μ => ?_)
  by_cases hμ : ∀ a, κ a (μ a) ≠ 0
  · rw [(hJ μ hμ).unique (hJ' μ hμ)]
  · obtain ⟨a, ha⟩ := not_forall.1 hμ
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (not_not.1 ha), zero_mul, zero_mul]

/-- The value of the closure of a braid word with one colour on all components is the state sum of
the word. -/
theorem isColouredValue_of_isFramedClosure (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hcol : Function.support Ω ⊆ Set.range col) (hζ : ζ ≠ 0)
    (hΩ : IsColour C Ω) (hw : Braid.IsFramedClosure w L e) :
    IsColouredValue C ζ L (fun _ => Ω)
      (IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w) := by
  classical
  refine ⟨hζ, fun _ => hΩ, _, fun μ hμ => ⟨not_isOfFinOrder_ratFuncX, n, w, e, hw, N, ρ, col, hρ,
    fun a => hcol (hμ a), w₀, hw₀, rfl⟩, congrArg (RatFunc.eval (RingHom.id ℂ) ζ) ?_⟩
  have hmem : ∀ a, col a ∈ Finset.univ.image col := fun a =>
    Finset.mem_image_of_mem col (Finset.mem_univ a)
  rw [FurtherTheory.Sl2LevelThree.braidValue_eq_sum_colours ρ _ hmem,
    finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun _ => Finset.univ.image col) _
      fun μ hμ => ?_]
  · refine Finset.sum_bij (fun g _ a => (g (e a) : I → ℤ))
      (fun g _ => Fintype.mem_piFinset.2 fun a => (g (e a)).2) (fun g _ g' _ h => ?_)
      (fun μ hμ => ?_) fun g _ => ?_
    · funext k
      obtain ⟨a, rfl⟩ := hw.bijective.2 k
      exact Subtype.ext (congrFun h a)
    · refine ⟨fun k => ⟨μ ((Equiv.ofBijective e hw.bijective).symm k),
        Fintype.mem_piFinset.1 hμ _⟩, Finset.mem_univ _, funext fun a => ?_⟩
      exact congrArg μ ((Equiv.ofBijective e hw.bijective).symm_apply_apply a)
    · congr 1
      · exact (hw.bijective.prod_comp fun k => Ω (g k : I → ℤ)).symm
      · refine congrArg _ (funext fun k => funext fun ν => if_congr ?_ rfl rfl)
        obtain ⟨a, rfl⟩ := hw.bijective.2 k
        exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun a => ?_)
    obtain ⟨b, hb⟩ := hcol (show Ω (μ a) ≠ 0 from fun h =>
      hμ (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a) h) _))
    exact hb ▸ hmem b

/-- The modules of a colour are contained in a sum of highest weight modules. -/
theorem IsColour.exists_isHighestWeightSum (hΩ : IsColour C Ω) (hC : C.IsFiniteType) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsHighestWeightSum C ratParam ρ col ∧
        C.IsLongestWord w₀ ∧ Function.support Ω ⊆ Set.range col := by
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨N, ρ, col, hρ, hcol⟩ := QuantumInvariant.exists_isHighestWeightSum C ratParam hC
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) hΩ.1.toFinset
    fun μ hμ => hΩ.2.1 μ (hΩ.1.mem_toFinset.1 hμ)
  exact ⟨N, ρ, col, w₀, hρ, hw₀, fun μ hμ => (hcol μ).1 (hΩ.1.mem_toFinset.2 hμ)⟩

/-- **Strong Kirby colours are Kirby colours.** -/
theorem isKirbyColour_of_isStrongKirbyColor (h : IsStrongKirbyColor C ζ Ω) :
    IsKirbyColour C ζ Ω := by
  obtain ⟨hC, hζ, hΩ, h⟩ := h
  have hζ0 : ζ ≠ 0 := hζ.isUnit.ne_zero
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := IsColour.exists_isHighestWeightSum hΩ hC.1
  obtain ⟨hpos, hneg, hinv⟩ := h N ρ col w₀ hρ hw₀ hcol
  refine ⟨⟨hC, hζ, hΩ, fun m m' L L' z z' hL hz hz' => ?_⟩, fun ε hz => ?_⟩
  · obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    obtain ⟨n', w', e', hw'⟩ := L'.exists_isFramedClosure
    rw [hz.unique (isColouredValue_of_isFramedClosure hρ hw₀ hcol hζ0 hΩ hw),
      hz'.unique (isColouredValue_of_isFramedClosure hρ hw₀ hcol hζ0 hΩ hw')]
    obtain ⟨h1, h2, -⟩ := hinv n n' m m' w w' L L' e e' hw hw'
    exact hL.elim h1 h2
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hpos (hz.unique (isColouredValue_of_isFramedClosure hρ hw₀ hcol hζ0 hΩ
        (Braid.isFramedClosure_singleton_unknot true))).symm
    · exact hneg (hz.unique (isColouredValue_of_isFramedClosure hρ hw₀ hcol hζ0 hΩ
        (Braid.isFramedClosure_singleton_unknot false))).symm

/-- The linking matrix of the unknot with the framing `f` has one positive eigenvalue if `f` is
positive, and one negative eigenvalue if `f` is negative. -/
theorem inertia_linkingMatrix_unknot (f : ℤ) :
    ((Knot.unknot.toSphere.linkingMatrix fun _ : Fin 1 => f).map
        (Int.cast : ℤ → ℝ)).posInertia = (if 0 < f then 1 else 0) ∧
      ((Knot.unknot.toSphere.linkingMatrix fun _ : Fin 1 => f).map
        (Int.cast : ℤ → ℝ)).negInertia = if f < 0 then 1 else 0 := by
  rw [Matrix.posInertia_of_subsingleton _ 0, Matrix.negInertia_of_subsingleton _ 0]
  exact ⟨if_congr Int.cast_pos rfl rfl, if_congr Int.cast_lt_zero rfl rfl⟩

/-- **A Kirby colour of `sl₂` at `exp (π i / 6)`**, where the unknot with the framing `f` has the
value `4 (1 + i ^ f)`. -/
theorem exists_isKirbyColour_sl2 : ∃ (ζ : ℂ) (Ω : (Fin 1 → ℤ) → RatFunc ℂ),
    IsKirbyColour (typeA 1) ζ Ω ∧ ∀ f : ℤ, IsColouredValue (typeA 1) ζ
      ⟨Knot.unknot.toSphere, fun _ : Fin 1 => f⟩ (fun _ => Ω) (4 * (1 + Complex.I ^ f)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℂˣ, (t : ℂ) = Complex.exp (Real.pi * Complex.I / 6) :=
    ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl⟩
  have h3 : (t : ℂ) ^ 3 = Complex.I := by
    rw [ht, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    ring
  have hp : IsPrimitiveRoot (t : ℂ) 12 := by
    rw [ht]
    convert Complex.isPrimitiveRoot_exp 12 (by norm_num) using 2
    push_cast
    ring
  obtain ⟨N, ρ, col, w₀, hρ, hΩ⟩ :=
    FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_exp_pi_div_six
  rw [← ht] at hρ hΩ
  have hcol : Function.support (IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col) ⊆
      Set.range col := fun μ hμ => hρ.2.2 (by
    by_contra h
    exact hμ (if_neg h))
  refine ⟨t, _, isKirbyColour_of_isStrongKirbyColor hΩ, fun f => ?_⟩
  obtain ⟨n, w, e, hw⟩ := Knot.IntFramedLink.exists_isFramedClosure
    ⟨Knot.unknot.toSphere, fun _ : Fin 1 => f⟩
  have h := isColouredValue_of_isFramedClosure hρ.1 hρ.2.1 hcol t.ne_zero hΩ.2.2.1 hw
  have h5 := FurtherTheory.Sl2LevelThree.kirbyValue_eq hp.pow_eq_one
    (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)) hρ w
  rw [← Fintype.card_of_bijective hw.bijective, Fintype.card_fin, pow_one, h3,
    FurtherTheory.Sl2LevelThree.gaussSum_linkingMatrix_eq hw,
    FurtherTheory.Sl2LevelThree.gaussSum_of_unique] at h5
  exact h5 ▸ h

end Published3.WRT.Lie

end
