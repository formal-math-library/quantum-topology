/-
The strong handle slide property for root colours.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.Braid.ClosureInertia

/-!
# The strong handle slide property for root colours

A root colour is a combination of modules `V_λ` whose highest weights `λ` lie in the root
lattice.  `WRT.Lie.IsStrongKirbyColor` asks the strong handle slide property of the modules
themselves.  As the quantum invariant is linear in the colour of each component, and evaluation
at `ζ` is additive and multiplicative away from poles, the property holds for all root colours
with coefficients that have no pole at `ζ`, such as Laurent polynomials in the variable: this is
equation (181) of Habiro and Lê.

## Main results

* `WRT.Lie.IsColourModule.kirbyColor_mem_laurentRing`: the coefficients of `Ω(ζ)` are Laurent
  polynomials.
* `WRT.Lie.IsStrongKirbyLevel.colouredValue_eq_of_rootColours`: the property for root colours.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

variable {ζ : ℂ}

/-- A sum of rational functions without pole at `ζ` has none. -/
private theorem regular_add {x y : RatFunc ℂ}
    (hx : Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0)
    (hy : Polynomial.eval₂ (RingHom.id ℂ) ζ y.denom ≠ 0) :
    Polynomial.eval₂ (RingHom.id ℂ) ζ (x + y).denom ≠ 0 := fun h => by
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ ζ (RatFunc.denom_add_dvd x y) h
  rw [Polynomial.eval₂_mul] at this
  exact mul_ne_zero hx hy this

/-- A product of rational functions without pole at `ζ` has none. -/
private theorem regular_mul {x y : RatFunc ℂ}
    (hx : Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0)
    (hy : Polynomial.eval₂ (RingHom.id ℂ) ζ y.denom ≠ 0) :
    Polynomial.eval₂ (RingHom.id ℂ) ζ (x * y).denom ≠ 0 := fun h => by
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ ζ (RatFunc.denom_mul_dvd x y) h
  rw [Polynomial.eval₂_mul] at this
  exact mul_ne_zero hx hy this

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The coefficients of the Kirby colour in a colour module are Laurent polynomials. -/
theorem IsColourModule.kirbyColor_mem_laurentRing (h : IsColourModule C ζ ρ col w₀) (μ : I → ℤ) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ col μ ∈ laurentRing ℂ := by
  unfold IsStrongKirbyLevel.kirbyColor
  split_ifs
  · exact sum_K_neg_twoRho_mem_laurentRing (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1 μ
  · exact Subring.zero_mem _

open Classical in
/-- **The strong handle slide property for root colours.**  At a strong Kirby level, let the
component `i` slide over the component `j`, which carries `Ω(ζ)`, and let the other components
carry root colours, with coefficients without pole at `ζ`, on modules of the colour module.
Then the invariant at `ζ` does not change. -/
theorem IsStrongKirbyLevel.colouredValue_eq_of_rootColours (h : IsStrongKirbyLevel C ζ)
    (hρ : IsColourModule C ζ ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    {f : Fin m ≃ Fin m'} {i j : Fin m} (hs : Kirby.IsHandleSlideAt f i j L L')
    (hcod : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hreg : ∀ a μ, a ≠ j → Polynomial.eval₂ (RingHom.id ℂ) ζ (κ a μ).denom ≠ 0)
    (hsupp : ∀ a μ, a ≠ j → κ a μ ≠ 0 → μ ∈ Set.range col ∧ ∃ β, C.toWeight β = μ) :
    colouredValue C ζ ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a) =
      colouredValue C ζ ρ col w₀ w' e'
        (fun b => if f.symm b = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
          else κ (f.symm b)) := by
  have hζ : ζ ≠ 0 := fun h0 => by
    obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isStrongKirbyLevel_iff.1 h).2.1
    rw [h0, zero_pow hk.ne'] at h1
    exact zero_ne_one h1
  -- the two state sums as functions of the colours of the components
  let A : (Fin m → (I → ℤ) → RatFunc ℂ) → RatFunc ℂ := fun ψ =>
    braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
      fun k μ => ∑ a, if e a = k then ψ a μ else 0
  let B : (Fin m → (I → ℤ) → RatFunc ℂ) → RatFunc ℂ := fun ψ =>
    braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w'
      fun k μ => ∑ b, if e' b = k then ψ (f.symm b) μ else 0
  let R : RatFunc ℂ → Prop := fun x => Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0
  let G : (Fin m → (I → ℤ) → RatFunc ℂ) → Prop := fun ψ =>
    R (A ψ) ∧ R (B ψ) ∧ RatFunc.eval (RingHom.id ℂ) ζ (A ψ) = RatFunc.eval (RingHom.id ℂ) ζ (B ψ)
  have hA : ∀ ψ a t x y, A (Function.update ψ a (t • x + y)) =
      t * A (Function.update ψ a x) + A (Function.update ψ a y) := fun ψ a t x y =>
    braidValue_sum_update_add_smul C ratParam ρ col _ w hw.bijective.injective ψ a t x y
  have hB : ∀ ψ a t x y, B (Function.update ψ a (t • x + y)) =
      t * B (Function.update ψ a x) + B (Function.update ψ a y) := by
    intro ψ a t x y
    have hupd : ∀ z : (I → ℤ) → RatFunc ℂ, (fun b => Function.update ψ a z (f.symm b)) =
        Function.update (fun b => ψ (f.symm b)) (f a) z := by
      intro z
      funext b
      by_cases hb : b = f a
      · subst hb; simp
      · rw [Function.update_of_ne hb, Function.update_of_ne]
        exact fun h' => hb (f.symm_apply_eq.1 h')
    have key : ∀ z, B (Function.update ψ a z) =
        braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w' fun k μ =>
          ∑ b, if e' b = k then Function.update (fun b => ψ (f.symm b)) (f a) z b μ else 0 := by
      intro z
      simp only [B, ← hupd z]
    rw [key, key, key]
    exact braidValue_sum_update_add_smul C ratParam ρ col _ w' hw'.bijective.injective _ _ t x y
  have hadd : ∀ ψ a t x y, R t → G (Function.update ψ a x) → G (Function.update ψ a y) →
      G (Function.update ψ a (t • x + y)) := by
    intro ψ a t x y ht hx hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hA]; exact regular_add (regular_mul ht hx.1) hy.1
    · rw [hB]; exact regular_add (regular_mul ht hx.2.1) hy.2.1
    · rw [hA, hB, RatFunc.eval_add _ _ (regular_mul ht hx.1) hy.1,
        RatFunc.eval_add _ _ (regular_mul ht hx.2.1) hy.2.1, RatFunc.eval_mul _ _ ht hx.1,
        RatFunc.eval_mul _ _ ht hx.2.1, hx.2.2, hy.2.2]
  have hzero : ∀ ψ a, G (Function.update ψ a 0) := by
    intro ψ a
    have ha : A (Function.update ψ a 0) = 0 := by
      have := hA ψ a (-1) 0 0
      rwa [smul_zero, add_zero, neg_one_mul, neg_add_cancel] at this
    have hb : B (Function.update ψ a 0) = 0 := by
      have := hB ψ a (-1) 0 0
      rwa [smul_zero, add_zero, neg_one_mul, neg_add_cancel] at this
    refine ⟨?_, ?_, by rw [ha, hb]⟩ <;> simp [R, ha, hb]
  -- single modules of the root lattice on all the components other than `j`
  have hbase : ∀ ψ : Fin m → (I → ℤ) → RatFunc ℂ,
      ψ j = IsStrongKirbyLevel.kirbyColor C ζ ρ col →
      (∀ a, a ≠ j → ∃ β, C.toWeight β ∈ Set.range col ∧ ψ a = Pi.single (C.toWeight β) 1) →
      G ψ := by
    intro ψ hj hrest
    choose β hβ hψ using hrest
    let β' : Fin m → I → ℤ := fun a => if ha : a ≠ j then β a ha else 0
    have hψ' : ψ = fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
        else Pi.single (C.toWeight (β' a)) 1 := by
      funext a
      by_cases ha : a = j
      · rw [if_pos ha, ha, hj]
      · rw [if_neg ha, hψ a ha]
        simp [β', ha]
    have hmem : ∀ a μ, ψ a μ ∈ laurentRing ℂ := by
      intro a μ
      by_cases ha : a = j
      · rw [ha, hj]; exact hρ.kirbyColor_mem_laurentRing μ
      · rw [hψ a ha, Pi.single_apply]
        split_ifs
        · exact Subring.one_mem _
        · exact Subring.zero_mem _
    refine ⟨?_, ?_, ?_⟩
    · refine eval₂_denom_ne_zero_of_mem_laurentRing
        (braidValue_mem_laurentRing hρ.1 hρ.2.1 w _ fun k μ => Subring.sum_mem _ fun a _ => ?_) hζ
      split_ifs
      exacts [hmem a μ, Subring.zero_mem _]
    · refine eval₂_denom_ne_zero_of_mem_laurentRing
        (braidValue_mem_laurentRing hρ.1 hρ.2.1 w' _ fun k μ => Subring.sum_mem _ fun b _ => ?_) hζ
      split_ifs
      exacts [hmem _ μ, Subring.zero_mem _]
    · have hsingle :=
        (((isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ).2.2 n n' m m' w w' L L' e e' hw hw').2.2
          f i j β'
        hs hcod fun a ha => by simpa [β', ha] using hβ a ha
      subst hψ'
      exact hsingle
  -- the components that carry combinations are added one at a time
  have hind : ∀ (S : Finset (Fin m)) (ψ : Fin m → (I → ℤ) → RatFunc ℂ),
      ψ j = IsStrongKirbyLevel.kirbyColor C ζ ρ col → j ∉ S →
      (∀ a, a ≠ j → a ∉ S →
        ∃ β, C.toWeight β ∈ Set.range col ∧ ψ a = Pi.single (C.toWeight β) 1) →
      (∀ a, a ∈ S → ∀ μ, R (ψ a μ) ∧ (ψ a μ ≠ 0 → μ ∈ Set.range col ∧ ∃ β, C.toWeight β = μ)) →
      G ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun ψ hj _ hrest _ => hbase ψ hj fun a ha => hrest a ha (by simp)
    | insert a₀ S ha₀ ih =>
      intro ψ hj hjS hrest hS
      have ha₀j : a₀ ≠ j := fun h' => hjS (h' ▸ Finset.mem_insert_self a₀ S)
      have hT : ∀ T : Finset (I → ℤ), (∀ μ ∈ T, μ ∈ Set.range col ∧ ∃ β, C.toWeight β = μ) →
          G (Function.update ψ a₀ (∑ μ ∈ T, ψ a₀ μ • Pi.single μ 1)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty]; exact hzero ψ a₀
        | insert μ T hμ ihT =>
          intro hμT
          rw [Finset.sum_insert hμ]
          refine hadd ψ a₀ _ _ _ ((hS a₀ (Finset.mem_insert_self a₀ S) μ).1) ?_
            (ihT fun ν hν => hμT ν (Finset.mem_insert_of_mem hν))
          obtain ⟨hμc, β, rfl⟩ := hμT μ (Finset.mem_insert_self _ T)
          refine ih _ (by rw [Function.update_of_ne ha₀j.symm, hj])
            (fun h' => hjS (Finset.mem_insert_of_mem h')) (fun a ha haS => ?_) fun a haS ν => ?_
          · by_cases haa : a = a₀
            · exact ⟨β, hμc, by rw [haa, Function.update_self]⟩
            · rw [Function.update_of_ne haa]
              exact hrest a ha fun h' => (Finset.mem_insert.1 h').elim haa haS
          · rw [Function.update_of_ne fun h' : a = a₀ => ha₀ (h' ▸ haS)]
            exact hS a (Finset.mem_insert_of_mem haS) ν
      have hsum : (∑ μ ∈ (Finset.univ.image col).filter (fun μ => ψ a₀ μ ≠ 0),
          ψ a₀ μ • Pi.single μ (1 : RatFunc ℂ)) = ψ a₀ := by
        funext ν
        rw [Finset.sum_apply, Finset.sum_eq_single ν]
        · simp
        · intro μ _ hμ; simp [hμ.symm]
        · intro hν
          have h0 : ψ a₀ ν = 0 := by
            by_contra h0
            exact hν (Finset.mem_filter.2 ⟨by simpa using
              ((hS a₀ (Finset.mem_insert_self a₀ S) ν).2 h0).1, h0⟩)
          simp [h0]
      have := hT ((Finset.univ.image col).filter fun μ => ψ a₀ μ ≠ 0) fun μ hμ =>
        (hS a₀ (Finset.mem_insert_self a₀ S) μ).2 (Finset.mem_filter.1 hμ).2
      rwa [hsum, Function.update_eq_self] at this
  exact (hind (Finset.univ.erase j)
    (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a) (if_pos rfl)
    (by simp) (fun a ha haS => absurd (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩) haS)
    fun a haS μ => by
      rw [if_neg (Finset.ne_of_mem_erase haS)]
      exact ⟨hreg a μ (Finset.ne_of_mem_erase haS), hsupp a μ (Finset.ne_of_mem_erase haS)⟩).2.2

end Lie

end WRT
