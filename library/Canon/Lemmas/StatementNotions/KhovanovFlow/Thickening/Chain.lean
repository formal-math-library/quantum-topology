/-
From a framed embedding to a framed immersion with further coordinates.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Ends
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Stabilization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Exists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Extend

/-!
# From a framed embedding to a framed immersion with further coordinates

Let a family of framed immersions lead from an immersion `I 0` to an embedding `I 1`.  The
realisation of `I 1` is stably equivalent to that of `I 0` with the coordinates of `I 1` as further
coordinates: the further coordinates are turned on, and then the old ones are moved.

## Main definitions

* `StatementNotions.KhovanovFlow.coordinateShift I`: the coordinates of an immersion.

## Main results

* `StatementNotions.KhovanovFlow.exists_thickening_extend`: the equivalence.
-/

universe v u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

section Shift

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d e : Fin N → ℕ}

/-- The family of the numbers zero. -/
instance : Zero (Shift C g e) :=
  ⟨⟨fun _ _ _ => 0, fun _ _ => continuous_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ =>
    (add_zero 0).symm⟩⟩

/-- A multiple of an additive family of numbers. -/
instance : SMul ℝ (Shift C g e) :=
  ⟨fun s κ => ⟨fun _ _ f => s • κ.shift f, fun x y => (κ.continuous_shift x y).const_smul s,
    fun x y f k hk => by rw [Pi.smul_apply, κ.shift_eq_zero f k hk, smul_zero],
    fun x y z f h => by rw [κ.shift_comp, smul_add]⟩⟩

/-- An additive family is determined by its numbers. -/
theorem shift_injective {κ κ' : Shift C g e} (h : ∀ ⦃x y : C⦄ (f : x ⟶ y), κ.shift f = κ'.shift f) :
    κ = κ' := by
  obtain ⟨s, _, _, _⟩ := κ
  obtain ⟨s', _, _, _⟩ := κ'
  obtain rfl : s = s' := funext fun x => funext fun y => funext fun f => h f
  rfl

/-- The multiple by zero. -/
theorem zero_smul_shift (κ : Shift C g e) : (0 : ℝ) • κ = 0 :=
  shift_injective fun _ _ f => zero_smul ℝ (κ.shift f)

/-- The multiple by one. -/
theorem one_smul_shift (κ : Shift C g e) : (1 : ℝ) • κ = κ :=
  shift_injective fun _ _ f => one_smul ℝ (κ.shift f)

/-- All coordinates of an immersion as further coordinates: one more for every level `i` than there
are coordinates of `ℝ^{dᵢ}`. -/
noncomputable def coordinateShift (I : FlowFraming C g d) : Shift C g fun i => d i + 1 where
  shift _ _ f k := Fin.cons (α := fun _ => ℝ) (I.immersion f (.inl k.1))
    (fun j => I.immersion f (.inr ⟨k.1, j⟩)) k.2
  continuous_shift x y := by
    refine continuous_pi ?_
    rintro ⟨i, j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (EuclideanSpace.proj _ : FlowSpace d →L[ℝ] ℝ).continuous.comp
        (I.continuous_immersion x y)
    · exact (EuclideanSpace.proj _ : FlowSpace d →L[ℝ] ℝ).continuous.comp
        (I.continuous_immersion x y)
  shift_eq_zero x y f k hk := by
    obtain ⟨i, j⟩ := k
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (I.isBetween_immersion f).1 i fun h => hk ⟨h.1.le, h.2⟩
    · exact (I.isBetween_immersion f).2 ⟨i, j⟩ hk
  shift_comp x y z f h := by
    funext ⟨i, j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change I.immersion (f ≫ h) (.inl i) = I.immersion f (.inl i) + I.immersion h (.inl i)
      rw [I.immersion_comp, PiLp.add_apply]
    · change I.immersion (f ≫ h) (.inr ⟨i, j⟩) =
        I.immersion f (.inr ⟨i, j⟩) + I.immersion h (.inr ⟨i, j⟩)
      rw [I.immersion_comp, PiLp.add_apply]

/-- Morphisms with the same coordinates have the same point. -/
theorem immersion_eq_of_coordinateShift_eq (I : FlowFraming C g d) {x y x' y' : C} {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : (coordinateShift I).shift f = (coordinateShift I).shift f') :
    I.immersion f = I.immersion f' := by
  ext κ
  rcases κ with i | ⟨i, j⟩
  · exact congrFun h ⟨i, 0⟩
  · exact congrFun h ⟨i, j.succ⟩

/-- A thickening is determined by its two numbers. -/
theorem thickening_ext {I : FlowFraming C g d} {T T' : I.Thickening} (h : T.radius = T'.radius)
    (h' : T.bound = T'.bound) : T = T' := by
  obtain ⟨ε, R, _, _, _, _, _, _⟩ := T
  obtain ⟨ε', R', _, _, _, _, _, _⟩ := T'
  obtain rfl : ε = ε' := h
  obtain rfl : R = R' := h'
  rfl

/-- A tubular family remains tubular when it is run through in another way. -/
theorem IsTubular.comp {I : unitInterval → FlowFraming C g d} (hI : IsTubular I)
    {φ : unitInterval → unitInterval} (hφ : Continuous φ) : IsTubular fun t => I (φ t) where
  continuous_immersion x y := (hI.continuous_immersion x y).comp (hφ.prodMap continuous_id)
  continuous_frame x y k := (hI.continuous_frame x y k).comp (hφ.prodMap continuous_id)
  injective_near x y t f := by
    obtain ⟨U, hU, hU'⟩ := hI.injective_near x y (φ t) f
    have hc : Continuous fun w : unitInterval × (x ⟶ y) × (FrameIndex d (g y) (g x) → ℝ) =>
        (φ w.1, w.2) := by fun_prop
    exact ⟨_, (hc.tendsto (t, f, 0)).eventually hU, fun s f₁ b₁ f₂ b₂ h₁ h₂ h =>
      hU' (φ s) f₁ b₁ f₂ b₂ h₁ h₂ h⟩
  nonneg_near x y i t f := by
    have hc : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval × (x ⟶ y) =>
        (w.1, φ w.2.1, w.2.2) := by fun_prop
    exact (hc.tendsto (0, t, f)).eventually (hI.nonneg_near x y i (φ t) f)

end Shift

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {g : FlowCategory F → ℕ}

open Topology.FormalSuspension in
/-- **From an embedding to an immersion with further coordinates.**  Let a tubular family lead from
a framed immersion `I 0` to a framed embedding `I 1`.  For all small `ε` and large `R` the
realisation of `I 0` with all coordinates of `I 1` as further coordinates is stably equivalent to a
suspension of the realisation of `I 1`. -/
theorem exists_thickening_extend {I : unitInterval → FlowFraming (FlowCategory F) g d}
    (hI : IsTubular I)
    (hg : ∀ x y : FlowCategory F, (x ⟶ y) → g x = g y + (dropped x.vertex y.vertex).card)
    (hemb : ∀ (x y x' y' : FlowCategory F) (f : x ⟶ y) (f' : x' ⟶ y'), g x = g x' → g y = g y' →
      g y < g x → (I 1).immersion f = (I 1).immersion f' →
        (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩) (T : (I 1).Thickening) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop,
      ∃ T' : ((I 0).extend (coordinateShift (I 1))).Thickening, T'.radius = ε ∧ T'.bound = R ∧
        ∀ m : ℤ, StablyEquivalent ⟨T'.realization, m⟩
          ⟨T.realization, m + ∑ i, ((d i + 1 : ℕ) : ℤ)⟩ := by
  set κ := coordinateShift (I 1) with hκ
  have h1 : IsTubular fun _ => I 1 := hI.comp continuous_const
  -- the new coordinates are turned on
  have hA : IsTubular fun t : unitInterval => (I 1).extend ((t : ℝ) • κ) := by
    refine h1.extend fun x y => ?_
    exact (continuous_subtype_val.comp continuous_fst).smul
      ((κ.continuous_shift x y).comp continuous_snd)
  -- the old coordinates are run through
  have hB : IsTubular fun t => (I t).extend κ :=
    hI.extend fun x y => (κ.continuous_shift x y).comp continuous_snd
  have hA' := hA.eventually_exists_thickening hg fun t x y x' y' f f' hx hy hxy h =>
    hemb x y x' y' f f' hx hy hxy (join_eq_join.1 h).1
  have hB' := hB.eventually_exists_thickening hg fun t x y x' y' f f' hx hy hxy h =>
    hemb x y x' y' f f' hx hy hxy (immersion_eq_of_coordinateShift_eq _ (join_eq_join.1 h).2)
  filter_upwards [hA', hB', Ioc_mem_nhdsGT T.radius_pos] with ε hA' hB' hε
  filter_upwards [hA', hB', eventually_ge_atTop T.bound] with R hA' hB' hR
  choose A hAr hAb using hA'
  choose B hBr hBb using hB'
  -- the numbers of the thickening are changed
  have hC : ∀ t : unitInterval, ∃ T' : (I 1).Thickening,
      T'.radius = (1 - (t : ℝ)) * T.radius + t * ε ∧
        T'.bound = (1 - (t : ℝ)) * T.bound + t * R := by
    intro t
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine exists_thickening_of_le hg T ?_ ?_ ?_
    · have h2 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hε.2)
      linarith [hε.1]
    · nlinarith [hε.2]
    · nlinarith
  choose D hDr hDb using hC
  have e1 : ∀ m : ℤ, StablyEquivalent ⟨(D 1).realization, m⟩ ⟨T.realization, m⟩ := fun m => by
    have h2 := IsContinuousFamily.stablyEquivalent (T := D) ⟨h1.continuous_immersion,
      h1.continuous_frame, by simp only [hDr]; fun_prop, by simp only [hDb]; fun_prop⟩ 0 1 m
    have h3 : D 0 = T := thickening_ext (by simp [hDr]) (by simp [hDb])
    rw [h3] at h2
    exact h2.symm
  have e2 : ∀ m : ℤ, StablyEquivalent ⟨(A 0).realization, m⟩
      ⟨(D 1).realization, m + ∑ i, ((d i + 1 : ℕ) : ℤ)⟩ := by
    have h2 : ∀ (κ₀ : Shift (FlowCategory F) g fun i => d i + 1), κ₀ = 0 →
        ∀ T' : ((I 1).extend κ₀).Thickening, T'.radius = (D 1).radius → T'.bound = (D 1).bound →
          ∀ m : ℤ, StablyEquivalent ⟨T'.realization, m⟩
            ⟨(D 1).realization, m + ∑ i, ((d i + 1 : ℕ) : ℤ)⟩ := by
      rintro _ rfl T' hr hb m
      exact stablyEquivalent_extend (fun _ _ _ => rfl) hr hb m
    refine h2 _ ?_ (A 0) ?_ ?_
    · exact zero_smul_shift κ
    · rw [hAr, hDr]
      simp
    · rw [hAb, hDb]
      simp
  have e3 : ∀ m : ℤ, StablyEquivalent ⟨(A 1).realization, m⟩ ⟨(A 0).realization, m⟩ := fun m =>
    IsContinuousFamily.stablyEquivalent (T := A) ⟨hA.continuous_immersion, hA.continuous_frame,
      by simp only [hAr]; fun_prop, by simp only [hAb]; fun_prop⟩ 1 0 m
  have e4 : ∀ m : ℤ, StablyEquivalent ⟨(B 0).realization, m⟩ ⟨(B 1).realization, m⟩ := fun m =>
    IsContinuousFamily.stablyEquivalent (T := B) ⟨hB.continuous_immersion, hB.continuous_frame,
      by simp only [hBr]; fun_prop, by simp only [hBb]; fun_prop⟩ 0 1 m
  have e5 : (B 1).realization = (A 1).realization := by
    have h2 : ∀ (κ₁ : Shift (FlowCategory F) g fun i => d i + 1), κ₁ = κ →
        ∀ T' : ((I 1).extend κ₁).Thickening, T'.radius = (B 1).radius → T'.bound = (B 1).bound →
          (B 1).realization = T'.realization := by
      rintro _ rfl T' hr hb
      rw [thickening_ext hr hb]
    exact h2 _ (one_smul_shift κ) (A 1) (by rw [hAr, hBr]) (by rw [hAb, hBb])
  refine ⟨B 0, hBr 0, hBb 0, fun m => ?_⟩
  have e6 := e4 m
  rw [e5] at e6
  exact (e6.trans (e3 m)).trans ((e2 m).trans (e1 _))

end StatementNotions.KhovanovFlow
