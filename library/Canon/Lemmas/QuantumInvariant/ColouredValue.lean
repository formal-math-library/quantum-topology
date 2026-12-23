/-
Values of the coloured invariant of framed links at a number: linearity, and sl₂ at minus one.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Export.Invariant.LinkValueLaurent
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.Sl2BlockCard
import Canon.Lemmas.QuantumInvariant.Sl2SignLimit
import Canon.QuantumInvariant.WRT

/-!
# Values of the coloured invariant

`WRT.Lie.colouredValue C ζ ρ col w₀ w e κ` is the invariant of the closure of the braid word `w`,
coloured by `κ`, at `v ^ (1 / D) = ζ`, computed in the sum of modules `ρ`.

## Main results

* `WRT.Lie.colouredValue_eq_of_isHighestWeightSum`: it does not depend on `ρ`.
* `WRT.Lie.colouredValue_smul_add`: it is linear in the colour of each component.
* `WRT.Lie.colouredValue_neg_one_of_isFramedClosure`: for `sl₂` at `ζ = -1` it is the product over
  the components of `∑ (-1) ^ (n f) (n + 1) a_n`, for the framing `f` and the colour `∑ a_n V_n`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue

noncomputable section

namespace WRT.Lie

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ} {n m N : ℕ}
  {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The coloured invariant is the same in every sum of modules that contains those of the
colours. -/
theorem colouredValue_eq_of_isHighestWeightSum {N' : ℕ}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)}
    {col' : Fin N' → I → ℤ} (hρ : IsHighestWeightSum C ratParam ρ col)
    (hρ' : IsHighestWeightSum C ratParam ρ' col') (hw₀ : C.IsLongestWord w₀)
    (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hκ : ∀ a, Function.support (κ a) ⊆ Set.range col ∩ Set.range col') :
    colouredValue C ζ ρ col w₀ w e κ = colouredValue C ζ ρ' col' w₀ w e κ := by
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  refine congrArg (RatFunc.eval (RingHom.id ℂ) ζ) ?_
  refine braidValue_eq_of_isHighestWeightSum C ratParam ρ ρ'
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) hρ hρ' hw₀ hw₀ w _
    fun k μ h => ?_
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hκ a fun h0 => ha (by rw [h0, ite_self])

/-- The coloured invariant is linear in the colour of the component `j`. -/
theorem colouredValue_smul_add (hζ : ζ ≠ 0) (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (he : Function.Injective e) (j : Fin m)
    {κ : Fin m → (I → ℤ) → RatFunc ℂ} (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ)
    {x y : (I → ℤ) → RatFunc ℂ} (hx : ∀ μ, x μ ∈ laurentRing ℂ) (hy : ∀ μ, y μ ∈ laurentRing ℂ)
    {t : RatFunc ℂ} (ht : t ∈ laurentRing ℂ) :
    colouredValue C ζ ρ col w₀ w e (fun a => if a = j then t • x + y else κ a) =
      RatFunc.eval (RingHom.id ℂ) ζ t *
          colouredValue C ζ ρ col w₀ w e (fun a => if a = j then x else κ a) +
        colouredValue C ζ ρ col w₀ w e (fun a => if a = j then y else κ a) := by
  have hup : ∀ z : (I → ℤ) → RatFunc ℂ,
      (fun a => if a = j then z else κ a) = Function.update κ j z := fun z => by
    funext a
    by_cases h : a = j
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg h, Function.update_of_ne h]
  have hmem : ∀ z : (I → ℤ) → RatFunc ℂ, (∀ μ, z μ ∈ laurentRing ℂ) →
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        (fun k μ => ∑ a, if e a = k then Function.update κ j z a μ else 0) ∈ laurentRing ℂ :=
    fun z hz => Export.LinkValueLaurent.braidValue_mem_laurentRing hρ hw₀ w _ fun k μ =>
      Subring.sum_mem _ fun a _ => by
        split_ifs
        · by_cases h : a = j
          · subst h
            rw [Function.update_self]
            exact hz μ
          · rw [Function.update_of_ne h]
            exact hκ a μ
        · exact Subring.zero_mem _
  have hne : ∀ {z : RatFunc ℂ}, z ∈ laurentRing ℂ →
      Polynomial.eval₂ (RingHom.id ℂ) ζ (RatFunc.denom z) ≠ 0 :=
    fun hz => eval₂_denom_ne_zero_of_mem_laurentRing hz hζ
  simp only [hup]
  unfold colouredValue
  rw [braidValue_sum_update_add_smul C ratParam ρ col _ w he κ j t x y,
    RatFunc.eval_add _ _ (hne (Subring.mul_mem _ ht (hmem x hx))) (hne (hmem y hy)),
    RatFunc.eval_mul _ _ (hne ht) (hne (hmem x hx))]

end General

section Sl2

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- A sum over the basis of a sum of modules of quantum `sl₂` is a sum over the modules `V_n` of
their dimensions `n + 1`. -/
theorem sum_col_sl2 (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col) {g : (Fin 1 → ℤ) → ℂ}
    (hg : Function.support g ⊆ Set.range col) :
    ∑ b, g (col b) = ∑ᶠ n : ℕ, (n + 1) * g fun _ => n := by
  classical
  have hs := not_isOfFinOrder_ratFuncX (F := ℂ)
  have hq := pow_index_pow_ne_one (typeA 1) ratParam isSimple_typeA_one.1 hs
  have h0 : ∀ a, (fun _ => ((col a 0).toNat : ℤ)) = col a := fun a => by
    funext i
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg (hρ.nonneg hq a 0)
  rw [finsum_eq_finsetSum_of_support_subset (s := (Finset.univ.image col).image fun μ =>
      (μ 0).toNat) _ ?_, Finset.sum_image ?_, Finset.sum_comp g col]
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hμ
    rw [h0, nsmul_eq_mul, ← Fintype.card_subtype, hρ.card_sl2 hs a]
    push_cast
    rfl
  · intro μ hμ ν hν h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hμ
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hν
    rw [← h0 a, ← h0 b]
    exact funext fun _ => congrArg Nat.cast h
  · intro n hn
    obtain ⟨a, ha⟩ := hg (right_ne_zero_of_mul hn)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨col a, Finset.mem_image_of_mem _
      (Finset.mem_univ a), ?_⟩)
    rw [ha, Int.toNat_natCast]

/-- **The coloured invariant of `sl₂` at `ζ = -1`.**  A framed link whose components `a` have the
framings `f a` and carry the colours `∑ κ a n • V_n` has the invariant
`∏ a, ∑ n, (-1) ^ (n f a) (n + 1) κ a n`. -/
theorem colouredValue_neg_one_of_isFramedClosure
    (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col) (hw₀ : (typeA 1).IsLongestWord w₀)
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L e)
    {κ : Fin m → (Fin 1 → ℤ) → RatFunc ℂ} (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ)
    (hsupp : ∀ a, Function.support (κ a) ⊆ Set.range col) :
    colouredValue (typeA 1) (-1) ρ col w₀ w e κ =
      ∏ a, ∑ᶠ n : ℕ, (-1) ^ (n * L.framing a) * (n + 1) *
        RatFunc.eval (RingHom.id ℂ) (-1) (κ a fun _ => n) := by
  refine (hρ.eval_neg_one_braidValue_sl2_of_bijective hw₀ w hw.bijective κ hκ).trans
    (Finset.prod_congr rfl fun a _ => ?_)
  have hfr : ReshetikhinTuraev.linkingMatrix w (e a) (e a) = L.framing a := by
    have h2 := hw.linkingMatrix_apply a a
    rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at h2
    exact h2.symm
  have hg : Function.support (fun μ : Fin 1 → ℤ => RatFunc.eval (RingHom.id ℂ) (-1) (κ a μ) *
      (if Odd (μ 0) then (-1 : ℂ) ^ L.framing a else 1)) ⊆ Set.range col :=
    fun μ hμ => hsupp a fun h0 => hμ (by
      change RatFunc.eval _ _ (κ a μ) * _ = 0
      rw [h0, RatFunc.eval_zero, zero_mul])
  rw [hfr]
  refine (sum_col_sl2 hρ hg).trans (finsum_congr fun n => ?_)
  rw [zpow_mul, zpow_natCast]
  rcases Nat.even_or_odd n with h | h
  · rw [if_neg (by simpa using h), h.neg_one_pow, one_zpow]
    ring
  · rw [if_pos (by simpa using h), h.neg_one_pow]
    ring

end Sl2

end WRT.Lie

end
