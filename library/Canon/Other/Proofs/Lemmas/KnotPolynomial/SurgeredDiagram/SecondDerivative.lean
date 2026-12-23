import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.EvalOne
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Module
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Normalization
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Switch

/-!
# The second derivative of the Alexander polynomial under a switch in the surgered link

For a knot `K` in a surgered diagram whose surgered components have framings `±1` and no two
components link, switching a crossing of a surgered component with itself moves the second
derivative at one of the normalised Alexander polynomial by `-2 ε f k ^ 2`, where `ε` is the sign
of the crossing, `f` the framing of the component and `k` the number of passages of the loop at
the crossing under `K`.

## Main results

* `Canon.LinkDiagram.IsSurgeredGroup.isUnit_eval₂_one`
* `Canon.LinkDiagram.secondDerivAtOne_sub_switchCrossing`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T eval₂ invert)
open PowerSeries (coeff)
open Canon.KnotPolynomial (qSubOneExpansion)
open Function Finset

namespace Canon.LinkDiagram

/-- The expansion at one of the factor by which a switch moves the determinant. -/
theorem coeff_qSubOneExpansion_switchFactor (k : ℤ) :
    coeff 0 (qSubOneExpansion (T k + T (-k) - 2 : ℤ[T;T⁻¹])) = 0 ∧
      coeff 1 (qSubOneExpansion (T k + T (-k) - 2 : ℤ[T;T⁻¹])) = 0 ∧
        coeff 2 (qSubOneExpansion (T k + T (-k) - 2 : ℤ[T;T⁻¹])) = k ^ 2 := by
  obtain ⟨a0, a1, a2⟩ := coeff_qSubOneExpansion_T k
  obtain ⟨b0, b1, b2⟩ := coeff_qSubOneExpansion_T (-k)
  rw [show (2 : ℤ[T;T⁻¹]) = 1 + 1 by norm_num]
  simp only [map_sub, map_add, map_one, PowerSeries.coeff_one, a0, a1, b0, b1, one_ne_zero,
    OfNat.ofNat_ne_zero, if_true, if_false]
  refine ⟨by norm_num, by ring, ?_⟩
  linarith

variable {D : LinkDiagram} {x : Fin D.numCrossings} {v₀ : Fin D.numCrossings × Bool}
  {G G' : Type} [Group G] [Group G'] {f : D.Component → ℤ}
  {g : Fin D.numCrossings × Fin 4 → G}

/-- A visit on each component, with a given one on its component. -/
theorem exists_baseVisit (i : Fin D.numCrossings × Bool) :
    ∃ b : D.Component → Fin D.numCrossings × Bool,
      (∀ v, D.componentAt (b (D.componentAt v)) = D.componentAt v) ∧ b (D.componentAt i) = i := by
  classical
  refine ⟨fun d => if d = D.componentAt i then i
    else if h : ∃ v, D.componentAt v = d then h.choose else i, fun v => ?_, if_pos rfl⟩
  dsimp only
  split_ifs with h₁ h₂
  · exact h₁.symm
  · exact h₂.choose_spec
  · exact absurd ⟨v, rfl⟩ h₂

/-- An Alexander polynomial of the surgered group has value `±1` at one. -/
theorem IsSurgeredGroup.isUnit_eval₂_one (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0)
    (hG : D.IsSurgeredGroup (D.componentAt v₀) f g)
    (hf : ∀ v, D.componentAt v ≠ D.componentAt v₀ → IsUnit (f (D.componentAt v))) {p : ℤ[T;T⁻¹]}
    (hp : IsGroupAlexanderPolynomial (g (v₀.1, D.outSlot v₀.1 v₀.2)) p) :
    IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) p) := by
  obtain ⟨b, hb, hbK⟩ := exists_baseVisit v₀
  have hord := IsSurgeredGroup.isGroupAlexanderPolynomial_det hD hlk hG hf hb (by rw [hbK])
  rw [hbK] at hord
  have h := (Ideal.span_singleton_eq_span_singleton.1 (IsModuleOrder.span_eq hord hp)).map
    (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  refine h.isUnit ?_
  rw [eval₂_det_surgeredMatrix hb f (fun i j e => underMatrix_eq_zero hD (hlk i j e))
    (mem_singleton_self _)]
  exact IsUnit.prod_iff.2 fun w hw => hf w (by simpa using (mem_filter.1 hw).2.2)

/-- A switch of a crossing of a surgered component with itself moves the second derivative at one
of the normalised Alexander polynomial of the knot by the square of the passages of the loop. -/
theorem secondDerivAtOne_sub_switchCrossing (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0)
    (hf : ∀ v, D.componentAt v ≠ D.componentAt v₀ → IsUnit (f (D.componentAt v)))
    (hx : D.componentAt (x, false) = D.componentAt (x, true))
    (hxK : D.componentAt (x, true) ≠ D.componentAt v₀)
    (hG : D.IsSurgeredGroup (D.componentAt v₀) f g)
    {f' : (D.switchCrossing x).Component → ℤ}
    (hf' : ∀ v, f' ((D.switchCrossing x).componentAt (switchVisit x v)) = f (D.componentAt v))
    {g' : Fin (D.switchCrossing x).numCrossings × Fin 4 → G'}
    (hG' : (D.switchCrossing x).IsSurgeredGroup
      ((D.switchCrossing x).componentAt (switchVisit x v₀)) f' g')
    {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : IsGroupAlexanderPolynomial (g (v₀.1, D.outSlot v₀.1 v₀.2)) Δ)
    (hΔ' : IsGroupAlexanderPolynomial (g' ((switchVisit x v₀).1,
      (D.switchCrossing x).outSlot (switchVisit x v₀).1 (switchVisit x v₀).2)) Δ')
    (hsym : invert Δ = Δ) (hone : eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1)
    (hsym' : invert Δ' = Δ') (hone' : eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ' = 1)
    {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) :
    secondDerivAtOne Δ' - secondDerivAtOne Δ =
      -2 * D.sign x * f (D.componentAt (x, true)) *
        D.knotLevel (D.componentAt v₀) (x, true) n ^ 2 := by
  classical
  obtain ⟨b₀, hb₀, hbK₀⟩ := exists_baseVisit v₀
  set b := update b₀ (D.componentAt (x, true)) (x, true) with hbdef
  have hb : ∀ v, D.componentAt (b (D.componentAt v)) = D.componentAt v := fun v => by
    rcases eq_or_ne (D.componentAt v) (D.componentAt (x, true)) with h | h
    · rw [h, hbdef, update_self]
    · rw [hbdef, update_of_ne h]; exact hb₀ v
  have hbx : b (D.componentAt (x, true)) = (x, true) := update_self ..
  have hbK : b (D.componentAt v₀) = v₀ := (update_of_ne hxK.symm ..).trans hbK₀
  let b' : (D.switchCrossing x).Component → Fin D.numCrossings × Bool := fun d =>
    if h : ∃ v, (D.switchCrossing x).componentAt (switchVisit x v) = d then
      switchVisit x (b (D.componentAt h.choose)) else switchVisit x v₀
  have hb' : ∀ v, b' ((D.switchCrossing x).componentAt (switchVisit x v)) =
      switchVisit x (b (D.componentAt v)) := fun v => by
    have h : ∃ u, (D.switchCrossing x).componentAt (switchVisit x u) =
        (D.switchCrossing x).componentAt (switchVisit x v) := ⟨v, rfl⟩
    exact (dif_pos h).trans (congrArg (fun c => switchVisit x (b c))
      ((componentAt_switchCrossing_eq_iff x h.choose v).1 h.choose_spec))
  have hbb : ∀ v, (D.switchCrossing x).componentAt (b' ((D.switchCrossing x).componentAt v)) =
      (D.switchCrossing x).componentAt v := fun v => by
    obtain ⟨u, rfl⟩ : ∃ u, switchVisit x u = v := ⟨_, switchVisit_involutive x v⟩
    exact (congrArg _ (hb' u)).trans ((componentAt_switchCrossing_eq_iff x _ u).2 (hb u))
  have hbK' : b' ((D.switchCrossing x).componentAt (switchVisit x v₀)) = switchVisit x v₀ :=
    (hb' v₀).trans (congrArg _ hbK)
  have hf'' : ∀ v, (D.switchCrossing x).componentAt v ≠
      (D.switchCrossing x).componentAt (switchVisit x v₀) →
      IsUnit (f' ((D.switchCrossing x).componentAt v)) := fun v hv => by
    obtain ⟨u, rfl⟩ : ∃ u, switchVisit x u = v := ⟨_, switchVisit_involutive x v⟩
    exact (hf' u).symm ▸ hf u fun e => hv ((componentAt_switchCrossing_eq_iff x u v₀).2 e)
  have hu := IsSurgeredGroup.isGroupAlexanderPolynomial_det hD hlk hG hf hb (by rw [hbK])
  rw [hbK] at hu
  have hu' := IsSurgeredGroup.isGroupAlexanderPolynomial_det (IsPlanar.switchCrossing x hD)
    (fun i j => doubledLinkingMatrix_switchCrossing_eq_zero x hD hlk hx) hG' hf''
    (b := b') hbb (congrArg _ hbK')
  rw [hbK'] at hu'
  have hlk' : ∀ i j, i ≠ j → D.underMatrix i j = 0 := fun i j e =>
    underMatrix_eq_zero hD (hlk i j e)
  have hdet := det_surgeredMatrix_switchCrossing hx hxK hlk' f (f' := f') hf' hb' hbx hn hnN
  set u := (D.surgeredMatrix (D.componentAt v₀) f b {D.componentAt v₀}).det
  set M := (D.surgeredMatrix (D.componentAt v₀) f b
    {D.componentAt v₀, D.componentAt (x, true)}).det
  set k := D.knotLevel (D.componentAt v₀) (x, true) n
  have hassoc := Ideal.span_singleton_eq_span_singleton.1 (IsModuleOrder.span_eq hu hΔ)
  have hassoc' := Ideal.span_singleton_eq_span_singleton.1 (IsModuleOrder.span_eq hu' hΔ')
  rw [secondDerivAtOne_of_associated hassoc' hsym' hone',
    secondDerivAtOne_of_associated hassoc hsym hone]
  have huM : coeff 0 (qSubOneExpansion u) * coeff 0 (qSubOneExpansion M) =
      f (D.componentAt (x, true)) := by
    rw [coeff_zero_qSubOneExpansion, coeff_zero_qSubOneExpansion,
      eval₂_det_surgeredMatrix hb f hlk' (mem_singleton_self _),
      eval₂_det_surgeredMatrix hb f hlk' (mem_insert_self _ _)]
    set s := univ.filter fun w =>
      b (D.componentAt w) = w ∧ D.componentAt w ∉ ({D.componentAt v₀, D.componentAt (x, true)} :
        Finset D.Component)
    have hins : univ.filter (fun w =>
        b (D.componentAt w) = w ∧ D.componentAt w ∉ ({D.componentAt v₀} : Finset D.Component)) =
          insert (x, true) s := by
      ext w
      simp only [s, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨hw, hwK⟩
        by_cases hc : D.componentAt w = D.componentAt (x, true)
        · exact Or.inl (by rw [← hw, hc, hbx])
        · exact Or.inr ⟨hw, hwK, hc⟩
      · rintro (rfl | ⟨hw, hwK, -⟩)
        exacts [⟨hbx, hxK⟩, ⟨hw, hwK⟩]
    have hu1 : IsUnit (∏ w ∈ s, f (D.componentAt w)) :=
      IsUnit.prod_iff.2 fun w hw => hf w fun e => (mem_filter.1 hw).2.2 (by simp [e])
    rw [hins, prod_insert (by simp [s]), mul_assoc, Int.isUnit_mul_self hu1, mul_one]
  obtain ⟨p0, p1, p2⟩ := coeff_qSubOneExpansion_switchFactor k
  have hs : ∀ m, coeff m (qSubOneExpansion ((D.sign x : ℤ[T;T⁻¹]) * (T k + T (-k) - 2) * M)) =
      D.sign x * coeff m (qSubOneExpansion (T k + T (-k) - 2) * qSubOneExpansion M) := fun m => by
    rw [mul_assoc, map_mul, map_intCast, ← zsmul_eq_mul, map_zsmul, map_mul, smul_eq_mul]
  have hc : ∀ m, coeff m (qSubOneExpansion
      ((D.switchCrossing x).surgeredMatrix ((D.switchCrossing x).componentAt (switchVisit x v₀))
        f' b' {(D.switchCrossing x).componentAt (switchVisit x v₀)}).det) =
      coeff m (qSubOneExpansion u) -
        D.sign x * coeff m (qSubOneExpansion (T k + T (-k) - 2) * qSubOneExpansion M) :=
    fun m => (congrArg (fun q => coeff m (qSubOneExpansion q)) hdet).trans
      (by rw [map_sub, map_sub, hs])
  rw [hc 0, hc 1, hc 2]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, p0, p1, p2, zero_add]
  linear_combination (-2 * D.sign x * k ^ 2) * huM

end Canon.LinkDiagram
