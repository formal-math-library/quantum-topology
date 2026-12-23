/-
Products of states with functions of the residual fields alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.States
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence

/-!
# Functions of the residual fields times states

On residual variables followed by composite fields a product with a function of the residual
fields alone is a finite combination of the values of the other factor on fewer residual variables
followed by the same fields.  So such a product of degree zero with a state is a state.

## Main results

* `QuantisationTheory.BVBFV.mul_residual_append`: the values of such a product.
* `QuantisationTheory.BVBFV.mul_residualOnly_mem_stateSpace`: the product is a state.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P} {R : Type} [CommRing R]

/-- **A product with a function of the residual fields alone** leaves the composite fields to the
other factor. -/
theorem mul_residual_append {res comps : List (W.gaugeData.variables ι).Point}
    (hc : ∀ x ∈ comps, CompositeIndex.block? x.1 ≠ none)
    (E F : List (W.gaugeData.variables ι).Point → R)
    (hE : ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0) :
    mul E F (res ++ comps) = mul E (fun k => F (k ++ comps)) res := by
  induction res generalizing E F with
  | nil =>
    induction comps generalizing E F with
    | nil => simp
    | cons x comps ih =>
      have hx := hc x List.mem_cons_self
      rw [List.nil_append, mul_cons, show insertion x E = 0 from
          funext fun k => hE _ ⟨x, List.mem_cons_self, hx⟩, zero_mul', Pi.zero_apply, zero_add]
      refine (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) _ _ fun l hl => ?_).trans ?_
      · rw [twist, hE l hl, mul_zero]
      · simp [mul_nil, twist, GradedSpace.listDegree, insertion]
  | cons x res ih =>
    rw [List.cons_append, mul_cons, mul_cons, ih _ _ fun l hl => ?_, ih _ _ fun l hl => ?_]
    · rfl
    · rw [twist, hE l hl, mul_zero]
    · obtain ⟨y, hy, hy'⟩ := hl
      exact hE _ ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

variable {E F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}

/-- **A state times a function of degree zero of the residual fields alone is a state.** -/
theorem mul_residualOnly_mem_stateSpace {oN : Manifold.Orientation (𝓡 n) P.N}
    (hEm : E ∈ formalFunctionals (W.gaugeData.variables ι) (LaurentSeries ℂ))
    (hE : ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0) (hd : HasDegree 0 E)
    (hF : F ∈ stateSpace ι P.aPart W.Res W.deg oN) :
    mul E F ∈ stateSpace ι P.aPart W.Res W.deg oN := by
  refine ⟨mul_mem hEm hF.1, isLetterSymmetric_mul hEm hF.1
    (fun pre post inA u v a b q α => ?_) hF.2.1, (isRegularState_iff P.isClopen_aPart).2 fun r k c => ?_⟩
  · rw [hE _ ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [CompositeIndex.block?]⟩,
      hE _ ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [CompositeIndex.block?]⟩,
      mul_zero]
  have hder : fieldDerivation (mul E F) = mul E (fieldDerivation F) := by
    have hDE : derivation (boundaryMap (ι := ι) W.gaugeData P.isClopen_aPart) E = 0 := by
      refine funext (derivation_eq_zero_of_marked _ (fun x hx y hy => ?_) (fun x hx => ?_) hE)
      · obtain ⟨⟨b, i, t⟩ | ⟨inA, I, q⟩, v⟩ := x
        · exact absurd rfl hx
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          obtain rfl := List.mem_singleton.1 he
          exact Option.some_ne_none _
      · obtain ⟨⟨b, i, t⟩ | ⟨inA, I, q⟩, v⟩ := x
        · rfl
        · exact absurd (Option.some_ne_none _) hx
    rw [fieldDerivation_eq_derivation_boundaryMap, fieldDerivation_eq_derivation_boundaryMap,
      derivation_mul, hDE, zero_mul', zero_add, twist_eq_self_of_hasDegree hd]
  let res : List (W.gaugeData.variables ι).Point := r.map residualVariable
  have hres : ∀ s ∈ splits (LaurentSeries ℂ) res, ∀ x ∈ s.2.1,
      CompositeIndex.block? x.1 = none := fun s hs x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (mem_of_mem_splits_snd hs x hx)
    rfl
  choose g hg using fun s (hs : s ∈ splits (LaurentSeries ℂ) res) =>
    exists_eq_map_inl (hres s hs)
  let S := (splits (LaurentSeries ℂ) res).attach
  let Φ := fun s : {s // s ∈ splits (LaurentSeries ℂ) res} => (s.1.2.2 * E s.1.1) • F
  have hΦ : ∀ s, IsLogRegular oN (Φ s) := fun s =>
    (isRegularState_iff P.isClopen_aPart).1 (Submodule.smul_mem (stateSpace ι P.aPart W.Res W.deg oN) _ hF).2.2
  have hkey : ∀ (X : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) (e : ℤ),
      orderCoefficient (mul E X) r c e = fun q β =>
        (S.map fun s => orderCoefficient ((s.1.2.2 * E s.1.1) • X) (g s.1 s.2) c e q β).sum := by
    intro X e
    funext q β
    let comps : List (W.gaugeData.variables ι).Point :=
      List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩
    have hc : ∀ x ∈ comps, CompositeIndex.block? x.1 ≠ none := fun x hx => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
      exact Option.some_ne_none _
    show (mul E X (res ++ comps)).coeff e = _
    rw [mul_residual_append hc E X hE, mul]
    refine (map_list_sum (HahnSeries.coeff.addMonoidHom e) _).trans ?_
    rw [List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (splits (LaurentSeries ℂ) res), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    show (s.1.2.2 * (E s.1.1 * X (s.1.2.1 ++ comps))).coeff e =
      ((s.1.2.2 * E s.1.1) *
        X (variableList (g s.1 s.2) (fun a => (c a).inDegree (q a)) β)).coeff e
    rw [mul_assoc, variableList]
    exact congrArg (fun t => (s.1.2.2 * (E s.1.1 * X (t ++ comps))).coeff e) (hg s.1 s.2).2
  obtain ⟨e₀, he⟩ : ∃ e₀ : ℤ, ∀ s ∈ S, ∀ e < e₀, ∀ q β,
      orderCoefficient (Φ s) (g s.1 s.2) c e q β = 0 ∧
        orderCoefficient (fieldDerivation (Φ s)) (g s.1 s.2) c e q β = 0 := by
    generalize S = L
    induction L with
    | nil => exact ⟨0, fun s h => absurd h List.not_mem_nil⟩
    | cons s L ih =>
      obtain ⟨e₁, he₁⟩ := ih
      obtain ⟨e₂, he₂⟩ := hΦ s (g s.1 s.2) k c
      refine ⟨min e₁ e₂, fun t ht e hlt q β => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact (he₂ e).1 (hlt.trans_le (min_le_right _ _)) q β
      · exact he₁ t ht e (hlt.trans_le (min_le_left _ _)) q β
  refine ⟨e₀, fun e => ⟨fun hlt q β => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hkey]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (he s hs e hlt q β).1
  · rw [hder, hkey]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      simp only [← fieldDerivation_smul]
      exact (he s hs e hlt q β).2
  · rw [hkey]
    exact isLogSum_list_sum _ fun s _ => ((hΦ s _ k c).choose_spec e).2.1
  · rw [hder, hkey]
    exact isLogSum_list_sum _ fun s _ => by
      simp only [← fieldDerivation_smul]
      exact ((hΦ s _ k c).choose_spec e).2.2

end QuantisationTheory.BVBFV
