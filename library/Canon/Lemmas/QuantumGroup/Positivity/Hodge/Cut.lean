/-
Products of closed forms that are exact on the sets of a cover.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Cutoff
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus

/-!
# Products of closed two-forms that are exact on the sets of a cover

If closed two-forms `c b` have primitives on the sets where functions `g b` with sum one are
positive, then their product is exact: every point lies in some set where `g b > 1 / (n + 1)`, so
subtracting from each `c b` the derivative of a cutoff of its primitive leaves forms with product
zero, and the product changes by an exact form when a factor does.

## Main results

* `HodgeRiemann.ChartAtlas.exists_isGlobal_extD_eq_prod_sub`: the change of a product.
* `HodgeRiemann.ChartAtlas.exists_isGlobal_extD_eq_prod`: the product is exact.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

omit [Fintype ι] in
theorem extD_zero : extD (0 : ι → (Fin d → ℂ) → Form d) = 0 :=
  funext fun _ => funext fun _ => Form.extD_const 0

omit [Fintype ι] in
theorem extD_one : extD (1 : ι → (Fin d → ℂ) → Form d) = 0 :=
  funext fun _ => funext fun _ => Form.extD_const 1

theorem extD_sub {f g : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) (hg : X.IsGlobal g) :
    extD (f - g) = extD f - extD g := by
  rw [eq_sub_iff_add_eq, ← X.extD_add (X.globalForms.sub_mem hf hg) hg, sub_add_cancel]

/-- A closed global form of degree two. -/
structure IsClosedTwoForm (c : ι → (Fin d → ℂ) → Form d) : Prop where
  isGlobal : X.IsGlobal c
  mem_gr : c ∈ gr 2
  closed : extD c = 0

variable {X}

theorem IsClosedTwoForm.sub_extD {c β : ι → (Fin d → ℂ) → Form d} (hc : X.IsClosedTwoForm c)
    (hβ : X.IsGlobal β) (hβ1 : β ∈ gr 1) : X.IsClosedTwoForm (c - extD β) where
  isGlobal := X.globalForms.sub_mem hc.isGlobal (X.isGlobal_extD hβ)
  mem_gr := sub_mem hc.mem_gr (extD_mem_gr hβ1)
  closed := by
    rw [X.extD_sub hc.isGlobal (X.isGlobal_extD hβ), hc.closed, X.extD_extD hβ, sub_zero]

theorem isGlobal_list_prod {l : List (ι → (Fin d → ℂ) → Form d)}
    (hl : ∀ c ∈ l, X.IsClosedTwoForm c) : X.IsGlobal l.prod :=
  X.globalForms.list_prod_mem fun c hc => (hl c hc).isGlobal

theorem extD_list_prod_eq_zero : ∀ {l : List (ι → (Fin d → ℂ) → Form d)},
    (∀ c ∈ l, X.IsClosedTwoForm c) → extD l.prod = 0
  | [], _ => extD_one
  | c :: l, hl => by
    obtain ⟨hc, hl⟩ := List.forall_mem_cons.1 hl
    rw [List.prod_cons, X.extD_mul hc.isGlobal (isGlobal_list_prod hl) hc.mem_gr, hc.closed,
      extD_list_prod_eq_zero hl, zero_mul, mul_zero, smul_zero, add_zero]

/-- The product of closed two-forms changes by an exact form when the factors do. -/
theorem exists_isGlobal_extD_eq_prod_sub : ∀ {n : ℕ} {c c' : Fin n → ι → (Fin d → ℂ) → Form d},
    (∀ b, X.IsClosedTwoForm (c b)) → (∀ b, X.IsClosedTwoForm (c' b)) →
    (∀ b, ∃ β, X.IsGlobal β ∧ β ∈ gr 1 ∧ extD β = c b - c' b) →
    ∃ η, X.IsGlobal η ∧ extD η = (List.ofFn c).prod - (List.ofFn c').prod
  | 0, c, c', _, _, _ => ⟨0, X.globalForms.zero_mem, by simp [extD_zero]⟩
  | n + 1, c, c', hc, hc', h => by
    obtain ⟨β, hβ, hβ1, hd⟩ := h 0
    obtain ⟨η, hη, hηd⟩ := exists_isGlobal_extD_eq_prod_sub (c := fun b => c b.succ)
      (c' := fun b => c' b.succ) (fun b => hc _) (fun b => hc' _) fun b => h b.succ
    have hl : ∀ a ∈ List.ofFn fun b : Fin n => c b.succ, X.IsClosedTwoForm a :=
      List.forall_mem_ofFn_iff.2 fun b => hc _
    have hp := isGlobal_list_prod hl
    have h1 : X.IsGlobal (β * (List.ofFn fun b : Fin n => c b.succ).prod) :=
      X.globalForms.mul_mem hβ hp
    have h2 : X.IsGlobal (c' 0 * η) := X.globalForms.mul_mem (hc' 0).isGlobal hη
    refine ⟨β * (List.ofFn fun b : Fin n => c b.succ).prod + c' 0 * η,
      X.globalForms.add_mem h1 h2, ?_⟩
    rw [X.extD_add h1 h2, X.extD_mul hβ hp hβ1, X.extD_mul (hc' 0).isGlobal hη (hc' 0).mem_gr,
      hd, hηd, (hc' 0).closed, extD_list_prod_eq_zero hl, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons, List.prod_cons]
    simp [sub_mul, mul_sub]

/-- **A product of closed two-forms is exact if the sets where they have primitives cover.** -/
theorem exists_isGlobal_extD_eq_prod {n : ℕ} {c : Fin n → ι → (Fin d → ℂ) → Form d}
    (hc : ∀ b, X.IsClosedTwoForm (c b)) {g : Fin n → ι → (Fin d → ℂ) → ℝ}
    (hg : ∀ b σ, ContDiff ℝ ∞ (g b σ))
    (hgt : ∀ b σ τ, ∀ z ∈ X.dom σ τ, g b τ (X.trans σ τ z) = g b σ z)
    (hsum : ∀ σ z, ∑ b, g b σ z = 1) {α : Fin n → ι → (Fin d → ℂ) → Form d}
    (hα : ∀ b σ, ContDiffOn ℝ ∞ (α b σ) {z | 0 < g b σ z})
    (hαt : ∀ b σ τ, ∀ z ∈ X.dom σ τ, 0 < g b σ z →
      Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (α b τ (X.trans σ τ z)) = α b σ z)
    (hα1 : ∀ b σ z, 0 < g b σ z → α b σ z ∈ Form.gr d 1)
    (hαd : ∀ b σ z, 0 < g b σ z → extD (α b) σ z = c b σ z) :
    ∃ η, X.IsGlobal η ∧ extD η = (List.ofFn c).prod := by
  have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose β hβ hβ1 hβd using fun b =>
    X.exists_isGlobal_extD_eq (hg b) (hgt b) (hα b) (hαt b) (hα1 b) hε
  obtain ⟨η, hη, hηd⟩ := exists_isGlobal_extD_eq_prod_sub hc
    (fun b => (hc b).sub_extD (hβ b) (hβ1 b)) fun b => ⟨β b, hβ b, hβ1 b, by abel⟩
  refine ⟨η, hη, hηd.trans ?_⟩
  suffices h : (List.ofFn fun b => c b - extD (β b)).prod = 0 by rw [h, sub_zero]
  funext σ z
  obtain ⟨b, hb⟩ : ∃ b, 1 / (n + 1 : ℝ) < g b σ z := by
    by_contra! h
    have := (hsum σ z).symm.le.trans (Finset.sum_le_sum fun b _ => h b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [mul_one_div, one_le_div (by positivity)] at this
    linarith
  rw [Pi.zero_apply, Pi.zero_apply,
    show (List.ofFn fun b => c b - extD (β b)).prod σ z =
      ((List.ofFn fun b => c b - extD (β b)).map fun f => f σ z).prod from
        map_list_prod ((Pi.evalRingHom (fun _ : Fin d → ℂ => Form d) z).comp
          (Pi.evalRingHom (fun _ : ι => (Fin d → ℂ) → Form d) σ)) _]
  refine List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨b, rfl⟩, ?_⟩)
  rw [Pi.sub_apply, Pi.sub_apply, hβd b σ z hb, hαd b σ z (hε.trans hb), sub_self]

end HodgeRiemann.ChartAtlas
