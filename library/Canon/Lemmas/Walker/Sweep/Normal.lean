/-
The normal vectors of curves of slopes at abelian representations.
-/
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Sweep.Moebius
import Canon.Lemmas.Walker.Sweep.Side
import Canon.Lemmas.Walker.Turning.SweepArgument

/-!
# Normal vectors of curves of slopes

Let the representations of the group `Γ` of a closed surface have the values `P (y i)`, `Q (y i)` on
one handle `i` and `y k`, `1` on the others, where `P A` and `Q A` are real combinations of `1` and
`A`.  At an abelian representation the normal vectors are the product of one line for each handle.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.HasCoefficient P X`: the matrix `P A` is the sum of `X A` times `A` and
  of a real multiple of `1`.

## Main results

* `ComparisonTheorems.Walker.Sweep.exists_normalMap_sideRep`: the normal vectors are the image of an
  injective linear map that depends continuously on everything.
* `ComparisonTheorems.Walker.Sweep.normalVectors_sideRep_comp`: the lines.
-/

open Matrix SU2Rep Set Function
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

/-- The function `P` on `SU(2)` sends `A` to a real combination of `1` and `A`, in which `A` has the
coefficient `X A`, and `X` is continuous. -/
structure HasCoefficient (P : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ)
    (X : specialUnitaryGroup (Fin 2) ℂ → ℝ) : Prop where
  /-- The coefficient is continuous. -/
  continuous : Continuous X
  /-- The values are combinations of `1` and `A`. -/
  exists_eq : ∀ A, ∃ r : ℝ, (P A).1 = (r : ℂ) • 1 + (X A : ℂ) • A.1

section Coefficient

variable {P : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
  {X : specialUnitaryGroup (Fin 2) ℂ → ℝ}

/-- The upper right entry. -/
theorem HasCoefficient.apply_zero_one (h : HasCoefficient P X)
    (A : specialUnitaryGroup (Fin 2) ℂ) : (P A).1 0 1 = X A * A.1 0 1 := by
  obtain ⟨r, hr⟩ := h.exists_eq A
  simp [hr]

/-- The coefficient of the inverse. -/
theorem HasCoefficient.inv (h : HasCoefficient P X) :
    HasCoefficient (fun A => (P A)⁻¹) fun A => -X A where
  continuous := h.continuous.neg
  exists_eq A := by
    obtain ⟨r, hr⟩ := h.exists_eq A
    obtain ⟨h1, h2, -⟩ := su2_normal_form A
    refine ⟨r + 2 * X A * halfTrace A, ?_⟩
    rw [coe_inv, hr]
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [halfTrace, star_apply, h1, h2, Complex.ext_iff] <;> ring

end Coefficient

/-- The product with a continuous function of a function that vanishes at `0` has a derivative. -/
theorem hasDerivAt_mul_of_continuousAt {u v : ℝ → ℂ} {d : ℂ} (hu : ContinuousAt u 0)
    (hv : HasDerivAt v d 0) (h0 : v 0 = 0) : HasDerivAt (fun s => u s * v s) (u 0 * d) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv ⊢
  simp only [zero_add, h0, sub_zero, mul_zero] at hv ⊢
  refine ((hu.tendsto.mono_left nhdsWithin_le_nhds).mul hv).congr fun s => ?_
  rw [mul_smul_comm]

variable {Γ G : Type*} [Group Γ] [Group G]

/-- The derivative of the upper right entry of a curve of representations that starts at an abelian
one. -/
theorem hasDerivAt_apply_zero_one {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} {χ : Γ →* Circle} (h : HasVelocity ρ X)
    (h0 : ρ 0 = abelianRep χ) (γ : Γ) :
    HasDerivAt (fun s => (ρ s γ).1 0 1) (X γ 0 1 * (χ γ : ℂ)⁻¹) 0 := by
  have h1 := h.hasDerivAt γ 0 1
  have h2 : (ρ 0 γ).1 = diagonal ![(χ γ : ℂ), ((χ γ)⁻¹ : Circle)] := by
    rw [h0]
    exact Gauge.coe_torusSU2 (χ γ)
  rw [h2] at h1
  simpa using h1

/-- If a curve of representations is on `γ` a real combination of `1` and of the value of another
curve on `δ`, then so are the upper right entries of the velocities, up to phases. -/
theorem HasCoefficient.velocity_apply {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {Z : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    {W : G → Matrix (Fin 2) (Fin 2) ℂ} {χ : Γ →* Circle} {η : G →* Circle}
    {P : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
    {X : specialUnitaryGroup (Fin 2) ℂ → ℝ} (h : HasCoefficient P X) (hρ : HasVelocity ρ Z)
    (hσ : HasVelocity σ W) (h0 : ρ 0 = abelianRep χ) (h1 : σ 0 = abelianRep η) {γ : Γ} {δ : G}
    (hP : ∀ s, ρ s γ = P (σ s δ)) :
    Z γ 0 1 = (η δ : ℂ)⁻¹ * W δ 0 1 * (X (abelianRep η δ) * χ γ) := by
  have hc : ContinuousAt (fun s => σ s δ) 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 <|
    continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hσ.hasDerivAt δ p q).continuousAt
  have h2 := hasDerivAt_mul_of_continuousAt (u := fun s => (X (σ s δ) : ℂ))
    (Complex.continuous_ofReal.continuousAt.comp (h.continuous.continuousAt.comp hc))
    (hasDerivAt_apply_zero_one hσ h1 δ) (by simp [h1, abelianRep, Gauge.coe_torusSU2])
  have h3 := hasDerivAt_apply_zero_one hρ h0 γ
  simp only [hP, h.apply_zero_one] at h3
  have h4 := h3.unique h2
  rw [h1, ← div_eq_mul_inv, div_eq_iff (Circle.coe_ne_zero _)] at h4
  rw [h4]
  ring

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {g : ℕ} {a b : Fin g → Γ}
  {P Q : T → specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
  {X Y : T → specialUnitaryGroup (Fin 2) ℂ → ℝ}

/-- **Normal vectors of a curve of slopes.**  At the abelian representation of a character `η` of
the free group `G` they are the image of an injective complex linear map `N t η`, continuous in the
parameter `t` of the curve and in `η`. -/
theorem exists_normalMap_sideRep (hab : IsStandardGenerators a b) (i : Fin g)
    (x : FreeGroupBasis (Fin g) G) (hPQ : ∀ t, IsCommutingPair (P t) (Q t))
    (hP : ∀ t, HasCoefficient (P t) (X t)) (hQ : ∀ t, HasCoefficient (Q t) (Y t))
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
      ∀ t (σ : G →* specialUnitaryGroup (Fin 2) ℂ), F (t, fun i p q => (σ (δ i)).1 p q) =
        fun p q => (sideRep hab i (P t) (Q t) (σ ∘ x) γ).1 p q)
    (hl : ∀ t k, ∃ (m : ℕ) (δ : Fin m → Γ)
      (L : (Fin m → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
        L (fun l p q => (sideRep hab i (P t) (Q t) (σ ∘ x) (δ l)).1 p q) =
          fun p q => (σ (x k)).1 p q) :
    ∃ N : T → (G →* Circle) → (Fin g → ℂ) →ₗ[ℂ] Γ → ℂ, (∀ t η, Injective (N t η)) ∧
      (∀ z γ, Continuous fun s : T × (Fin g → Circle) => N s.1 (x.lift s.2) z γ) ∧
      ∀ t η χ, sideRep hab i (P t) (Q t) (abelianRep η ∘ x) = abelianRep χ →
        normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
          sideRep hab i (P t) (Q t) (σ ∘ x)) χ = range (N t η) ∧
        ∀ z, (∀ k, N t η z (commutatorProd a b k) = 0) ∧
          (∀ k ≠ i, N t η z (a k) = z k ∧ N t η z (b k) = 0) ∧
          N t η z (a i) = (η (x i) : ℂ)⁻¹ * z i * (X t (abelianRep η (x i)) * χ (a i)) ∧
          N t η z (b i) = (η (x i) : ℂ)⁻¹ * z i * (Y t (abelianRep η (x i)) * χ (b i)) := by
  obtain ⟨N, hN, hNc, hNi⟩ := exists_normalMap_of_family (f := fun t σ =>
    sideRep hab i (P t) (Q t) (σ ∘ x)) hf (fun t k σ => sideRep_conj hab (hPQ t) k (σ ∘ x)) x
  refine ⟨N, fun t η => (hNi t (hl t) η).1, hNc, fun t η χ hχ => ⟨(hNi t (hl t) η).2 χ hχ,
    fun z => ?_⟩⟩
  obtain ⟨σ, W, h0, hW, hWz⟩ := exists_hasVelocity_basis x (abelianRep η)
    (Z := normalVelocity z) fun i => su2Mat_mem _ _ _
  have hz : (fun k => W (x k) 0 1) = z := funext fun k => by
    rw [hWz]
    simp [normalVelocity, su2Mat, Complex.re_add_im]
  obtain ⟨M, hM, -⟩ := exists_velocityMap_basis hf x
  have hZ := hM t η σ W h0 hW
  have hχ0 : sideRep hab i (P t) (Q t) (σ 0 ∘ x) = abelianRep χ := by rw [h0, hχ]
  have hfst := fun s k => sideRep_fst hab ((hPQ t).commute ((σ s ∘ x) i)) k
  have hsnd := fun s k => sideRep_snd hab ((hPQ t).commute ((σ s ∘ x) i)) k
  have hval := hN t η σ W _ h0 hW hZ
  rw [hz] at hval
  have hone : ∀ γ, (∀ s, sideRep hab i (P t) (Q t) (σ s ∘ x) γ = 1) → N t η z γ = 0 := by
    intro γ h
    rw [← hval]
    refine (hZ γ 0 1).unique ?_
    simpa only [h] using hasDerivAt_const _ _
  refine ⟨fun k => hone _ fun s => ?_, fun k hk => ⟨?_, hone _ fun s => ?_⟩, ?_, ?_⟩
  · rw [map_commutatorProd]
    have h1 := relator_sideTuple ((hPQ t).commute ((σ s ∘ x) i)) k
    rw [← sideRep_comp hab ((hPQ t).commute _)] at h1
    exact h1
  · rw [← hval, ← congrFun hz k]
    refine (hZ (a k) 0 1).unique ?_
    have h1 : ∀ s, sideRep hab i (P t) (Q t) (σ s ∘ x) (a k) = σ s (x k) := fun s => by
      rw [hfst, update_of_ne hk]
      rfl
    simpa only [h1] using hW (x k) 0 1
  · rw [hsnd, update_of_ne hk]
    rfl
  · rw [← hval, ← congrFun hz i]
    exact (hP t).velocity_apply hZ hW hχ0 h0 fun s => (hfst s i).trans (update_self ..)
  · rw [← hval, ← congrFun hz i]
    exact (hQ t).velocity_apply hZ hW hχ0 h0 fun s => (hsnd s i).trans (update_self ..)

/-- **The normal vectors are a product of lines**, one for each handle. -/
theorem normalVectors_sideRep_comp (hab : IsStandardGenerators a b) (i : Fin g)
    (x : FreeGroupBasis (Fin g) G) (hPQ : ∀ t, IsCommutingPair (P t) (Q t))
    (hP : ∀ t, HasCoefficient (P t) (X t)) (hQ : ∀ t, HasCoefficient (Q t) (Y t))
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
      ∀ t (σ : G →* specialUnitaryGroup (Fin 2) ℂ), F (t, fun i p q => (σ (δ i)).1 p q) =
        fun p q => (sideRep hab i (P t) (Q t) (σ ∘ x) γ).1 p q)
    (hl : ∀ t k, ∃ (m : ℕ) (δ : Fin m → Γ)
      (L : (Fin m → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
        L (fun l p q => (sideRep hab i (P t) (Q t) (σ ∘ x) (δ l)).1 p q) =
          fun p q => (σ (x k)).1 p q)
    {F : Type*} [Group F] (B : FreeGroupBasis (Fin g ⊕ Fin g) F) {p : F →* Γ} (hp : Surjective p)
    (ha : ∀ k, p (B (.inl k)) = a k) (hb : ∀ k, p (B (.inr k)) = b k) {t : T} {η : G →* Circle}
    {χ : Γ →* Circle} (hχ : sideRep hab i (P t) (Q t) (abelianRep η ∘ x) = abelianRep χ)
    {v : Additive F →+ ℝ} (hχv : χ.comp p = character v) :
    normalVectors ((fun ρ => ρ.comp p) '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (P t) (Q t) (σ ∘ x)) (character v) =
      angleSide (fun k => B (.inl k)) (fun k => B (.inr k)) v
        (update 1 i (X t (abelianRep η (x i)))) (update 0 i (Y t (abelianRep η (x i)))) := by
  obtain ⟨N, -, -, hN⟩ := exists_normalMap_sideRep hab i x hPQ hP hQ hf hl
  obtain ⟨hN1, hN2⟩ := hN t η χ hχ
  have hvec : ∀ k X' Y', angleVector (v (.ofMul (B (.inl k)))) (v (.ofMul (B (.inr k)))) X' Y' =
      ((X' : ℂ) * χ (a k), (Y' : ℂ) * χ (b k)) := fun k X' Y' => by
    have h1 : ∀ γ, (χ (p γ) : ℂ) = Complex.exp (2 * Real.pi * v (.ofMul γ) * Complex.I) :=
      fun γ => by
        have h2 : χ (p γ) = character v γ := DFunLike.congr_fun hχv γ
        rw [h2, character, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_exp]
        push_cast
        rfl
    rw [angleVector, ← ha, ← hb, h1, h1]
  have hv : ∀ z k, handleValue (fun k => B (.inl k)) (fun k => B (.inr k)) (χ.comp p)
      (N t η z ∘ p) k = (N t η z (a k), N t η z (b k)) := fun z k => by
    have h2 : p (commutatorProd (fun k => B (.inl k)) (fun k => B (.inr k)) k) =
        commutatorProd a b k := by
      rw [map_commutatorProd]
      simp only [ha, hb]
    simp only [handleValue, Function.comp_apply, h2, (hN2 z).1, zero_div, zero_mul, sub_zero, ha,
      hb]
  have hc : ∀ z, IsCrossed (χ.comp p) (N t η z ∘ p) := fun z => by
    have h2 : IsCrossed χ (N t η z) := isCrossed_of_mem_normalVectors (hN1 ▸ mem_range_self z)
    intro γ δ
    simpa using h2 (p γ) (p δ)
  rw [← hχv, normalVectors_image_comp hp, hN1, ← range_comp, angleSide, ← hχv]
  simp only [hvec]
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨hc y, fun k => ?_⟩
    obtain ⟨-, h3, h4, h5⟩ := hN2 y
    change ∃ c : ℂ, handleValue _ _ _ (N t η y ∘ p) k = _
    rw [hv]
    rcases eq_or_ne k i with rfl | hk
    · exact ⟨(η (x k) : ℂ)⁻¹ * y k, by simp [h4, h5]⟩
    · refine ⟨(χ (a k) : ℂ)⁻¹ * y k, ?_⟩
      have h6 := Circle.coe_ne_zero (χ (a k))
      rw [(h3 k hk).1, (h3 k hk).2]
      simp [hk, h6, mul_comm]
  · rintro ⟨hz, h⟩
    choose c hc' using h
    refine ⟨fun k => if k = i then η (x i) * c i else χ (a k) * c k, ?_⟩
    refine (ofHandleValue_handleValue B (hc _)).symm.trans (Eq.trans ?_
      (ofHandleValue_handleValue B hz))
    congr 1
    funext k
    rw [hv, hc']
    obtain ⟨-, h3, h4, h5⟩ := hN2 fun k => if k = i then η (x i) * c i else χ (a k) * c k
    rcases eq_or_ne k i with rfl | hk
    · have h6 := Circle.coe_ne_zero (η (x k))
      rw [h4, h5]
      simp [h6]
    · rw [(h3 k hk).1, (h3 k hk).2]
      simp [hk, mul_comm]

end ComparisonTheorems.Walker.Sweep
