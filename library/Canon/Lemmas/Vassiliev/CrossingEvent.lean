/-
Crossing events: the value of an invariant of order at most `k` on `k`-singular curves does not
change when two branches of the curve pass through each other.
-/
import Canon.Lemmas.Vassiliev.SingularValue

/-!
# Crossing events

Let `Γ τ` be a smooth family of closed curves in `ℝ³` that are singular with `k` double points at
fixed parameters, except at one time, when one more transversal double point appears, the two
branches passing through each other at nonzero speed.  If `w` is an isotopy invariant whose
alternating sums over unfoldings with `k + 1` double points vanish, then the value of `w` on the
singular curves is the same before and after that time: `Vassiliev.singVal_eq_of_event`.
-/

open scoped ContDiff Topology
open Filter

namespace Vassiliev

variable {k : ℕ} {A : Type*}

/-- The corner of a cube in `ℝ ^ (k + 1)` is a corner of the cube in `ℝ ^ k` followed by the last
coordinate. -/
theorem cubeCorner_snoc (η : ℝ) (ε : Fin k → Bool) (c : Bool) :
    cubeCorner η (Fin.snoc ε c : Fin (k + 1) → Bool) =
      Fin.snoc (cubeCorner η ε) (if c then η else -η) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cubeCorner]
  · simp [cubeCorner]

/-- The number of false entries of a sequence of truth values with one more entry. -/
theorem card_filter_snoc_false (ε : Fin k → Bool) (c : Bool) :
    (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc ε c : Fin (k + 1) → Bool) j = false).card =
      (Finset.univ.filter fun j : Fin k => ε j = false).card + if c then 0 else 1 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  cases c <;> simp

/-- The alternating sum over the corners of a cube in `ℝ ^ (k + 1)` is the difference of the
alternating sums over its two faces where the last coordinate is constant. -/
theorem cornerSum_snoc [AddCommGroup A] (w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A)
    (Z : (Fin (k + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    cornerSum w Z η = cornerSum w (fun u : Fin k → ℝ => Z (Fin.snoc u η)) η -
      cornerSum w (fun u : Fin k → ℝ => Z (Fin.snoc u (-η))) η := by
  unfold cornerSum
  rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    have e : (Fin.snocEquiv fun _ : Fin (k + 1) => Bool) (true, ε) =
        (Fin.snoc ε true : Fin (k + 1) → Bool) := rfl
    rw [e, cubeCorner_snoc, card_filter_snoc_false]
    simp
  · refine Finset.sum_congr rfl fun ε _ => ?_
    have e : (Fin.snocEquiv fun _ : Fin (k + 1) => Bool) (false, ε) =
        (Fin.snoc ε false : Fin (k + 1) → Bool) := rfl
    rw [e, cubeCorner_snoc, card_filter_snoc_false]
    simp [pow_succ]

/-- A face of a positive unfolding on which the last coordinate is a nonzero constant is a
positive unfolding with one double point less. -/
theorem IsPosUnfOn.face_snoc {a b : Fin k → ℝ} {s₀ t₀ δ c : ℝ}
    {Z : (Fin (k + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsPosUnfOn δ Z (Fin.snoc a s₀ : Fin (k + 1) → ℝ) (Fin.snoc b t₀)) (hc : c ≠ 0)
    (hcδ : |c| < δ) : IsPosUnfOn δ (fun u : Fin k → ℝ => Z (Fin.snoc u c)) a b := by
  refine ⟨?_, fun u t => h.2.1 _ t, fun u hu => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ =>
        ((Fin.snoc p.1 c : Fin (k + 1) → ℝ), p.2) := by
      refine ContDiff.prodMk ?_ contDiff_snd
      rw [contDiff_pi]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using contDiff_const
      · simp only [Fin.snoc_castSucc]
        exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
    exact h.1.comp h1
  · have hu' : ∀ i, |(Fin.snoc u c : Fin (k + 1) → ℝ) i| < δ := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hcδ
      · simpa using hu j
    obtain ⟨g1, g2, g3⟩ := h.2.2 _ hu'
    refine ⟨g1, fun s t => ?_, fun j hj => ?_⟩
    · rw [g2]
      constructor
      · rintro (h | ⟨i, hi, hp⟩)
        · exact Or.inl h
        · revert hi hp
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro hi
            simp only [Fin.snoc_last] at hi
            exact absurd hi hc
          · intro hi hp
            refine Or.inr ⟨j, by simpa using hi, ?_⟩
            simpa [IsChordPair] using hp
      · rintro (h | ⟨j, hj, hp⟩)
        · exact Or.inl h
        · refine Or.inr ⟨Fin.castSucc j, by simpa using hj, ?_⟩
          simpa [IsChordPair] using hp
    · have h3 := g3 (Fin.castSucc j) (by simpa using hj)
      have e : sepVel Z (Fin.snoc a s₀) (Fin.snoc b t₀) (Fin.snoc u c) (Fin.castSucc j) =
          sepVel (fun u : Fin k → ℝ => Z (Fin.snoc u c)) a b u j := by
        unfold sepVel
        simp only [Fin.snoc_castSucc, Fin.snoc_update]
      rw [e] at h3
      simpa using h3

/-- The point of parameter `x` of the curves of a smooth family is a differentiable function of
the parameter of the family. -/
theorem differentiableAt_family_left {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) (x τ : ℝ) :
    DifferentiableAt ℝ (fun τ => Γ τ x) τ := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => Γ τ x := hΓ.comp (contDiff_id.prodMk contDiff_const)
  exact (h1.differentiable (by simp)) τ

/-- **Crossing events.**  Let `Γ τ`, `τ ∈ [τ₀, τ₁]`, be a smooth family of closed curves that are
singular with double points at the parameters `a j`, `b j`, except at the time `τ'`, when the
points of parameters `s₀` and `t₀` also coincide and the curve is singular with this one more
double point, through which the two branches pass at nonzero speed as `τ` varies.  Then an isotopy
invariant of order at most `k` takes the same value on the singular curves `Γ τ₀` and `Γ τ₁`. -/
theorem singVal_eq_of_event [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) (hord : HasOrderLE k w) {a b : Fin k → ℝ} {s₀ t₀ : ℝ}
    (hab : IsChordParams (Fin.snoc a s₀ : Fin (k + 1) → ℝ) (Fin.snoc b t₀))
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2)
    (hper : ∀ τ t, Γ τ (t + 2 * Real.pi) = Γ τ t) {τ₀ τ₁ τ' : ℝ} (h0 : τ₀ < τ') (h1 : τ' < τ₁)
    (hsing : ∀ τ ∈ Set.Icc τ₀ τ₁, τ ≠ τ' → IsSingCurve (Γ τ) a b)
    (hev : IsSingCurve (Γ τ') (Fin.snoc a s₀ : Fin (k + 1) → ℝ) (Fin.snoc b t₀))
    (htr : Knot.tripleProduct (deriv (Γ τ') s₀) (deriv (Γ τ') t₀)
      (deriv (fun τ => Γ τ s₀ - Γ τ t₀) τ') ≠ 0) :
    singVal w (Γ τ₀) a b = singVal w (Γ τ₁) a b := by
  -- the chord parameters without the new double point
  have hab' : IsChordParams a b := by
    refine ⟨fun j j' h => ?_, fun j j' h => ?_, fun j j' h => ?_⟩
    · exact Fin.castSucc_injective _ (hab.1 (Fin.castSucc j) (Fin.castSucc j') (by simpa using h))
    · exact Fin.castSucc_injective _
        (hab.2.1 (Fin.castSucc j) (Fin.castSucc j') (by simpa using h))
    · exact hab.2.2 (Fin.castSucc j) (Fin.castSucc j') (by simpa using h)
  -- bump functions that vanish at the new double point
  obtain ⟨β', hβ', hβper', hβ1', hβ0', hβb'⟩ := hab.exists_bumps
  set β : Fin k → ℝ → ℝ := fun j => β' (Fin.castSucc j) with hβdef
  have hβ : ∀ j, ContDiff ℝ ∞ (β j) := fun j => hβ' _
  have hβper : ∀ j t, β j (t + 2 * Real.pi) = β j t := fun j => hβper' _
  have hβ1 : ∀ j, β j (a j) = 1 := fun j => by simpa using hβ1' (Fin.castSucc j)
  have hβ0 : ∀ j l, l ≠ j → β j (a l) = 0 := fun j l hl => by
    simpa using hβ0' (Fin.castSucc j) (Fin.castSucc l) fun h => hl (Fin.castSucc_injective _ h)
  have hβb : ∀ j l, β j (b l) = 0 := fun j l => by
    simpa using hβb' (Fin.castSucc j) (Fin.castSucc l)
  have hβs : ∀ j, β j s₀ = 0 := fun j => by
    simpa using hβ0' (Fin.castSucc j) (Fin.last k) (Fin.castSucc_lt_last j).ne'
  have hβt : ∀ j, β j t₀ = 0 := fun j => by simpa using hβb' (Fin.castSucc j) (Fin.last k)
  -- the direction of time in which the new crossing becomes positive
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * Knot.tripleProduct
      (deriv (Γ τ') s₀) (deriv (Γ τ') t₀) (deriv (fun τ => Γ τ s₀ - Γ τ t₀) τ') := by
    rcases lt_or_gt_of_ne htr with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσabs : |σ| = 1 := by
    rcases hσ with h | h <;> simp [h]
  have hXsm := contDiff_pushFamily hΓ a b hβ
  -- the unfolding with `k + 1` parameters, the last one being time
  set Z : (Fin (k + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u t => pushFamily Γ a b β (τ' + σ * u (Fin.last k)) (Fin.init u) t with hZ
  have hZ0 : Z 0 = Γ τ' := by
    funext t
    have e : Fin.init (0 : Fin (k + 1) → ℝ) = 0 := rfl
    simp only [hZ, e, Pi.zero_apply, mul_zero, add_zero, pushFamily_zero]
  have hZsm : ContDiff ℝ ∞ fun q : ℝ × (Fin (k + 1) → ℝ) × ℝ => Z q.2.1 q.2.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin (k + 1) → ℝ) × ℝ =>
        ((τ' + σ * q.2.1 (Fin.last k), Fin.init q.2.1, q.2.2) : ℝ × (Fin k → ℝ) × ℝ) := by
      refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd))
      · exact contDiff_const.add (contDiff_const.mul
          ((contDiff_apply ℝ ℝ (Fin.last k)).comp (contDiff_fst.comp contDiff_snd)))
      · rw [contDiff_pi]
        intro j
        exact (contDiff_apply ℝ ℝ (Fin.castSucc j)).comp (contDiff_fst.comp contDiff_snd)
    exact hXsm.comp h2
  set δ₀ : ℝ := min (τ' - τ₀) (τ₁ - τ') with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hmem : ∀ x : ℝ, |x| < δ₀ → τ' + σ * x ∈ Set.Icc τ₀ τ₁ := by
    intro x hx
    have h3 : |σ * x| < δ₀ := by rwa [abs_mul, hσabs, one_mul]
    have h4 := abs_lt.1 h3
    have h5 : δ₀ ≤ τ' - τ₀ := min_le_left _ _
    have h6 : δ₀ ≤ τ₁ - τ' := min_le_right _ _
    constructor <;> linarith [h4.1, h4.2]
  have hdbl : ∀ τ ∈ Set.Icc τ₀ τ₁, ∀ j, Γ τ (a j) = Γ τ (b j) := by
    intro τ hτ j
    by_cases h : τ = τ'
    · subst h
      have := hev.apply_eq (Fin.castSucc j)
      simpa using this
    · exact (hsing τ hτ h).apply_eq j
  obtain ⟨δ, hδ, H⟩ := exists_isPosUnfOn_of_isCompact (T := ({0} : Set ℝ)) isCompact_singleton
    (X := fun _ => Z) (a := (Fin.snoc a s₀ : Fin (k + 1) → ℝ)) (b := Fin.snoc b t₀) hZsm
    (fun _ u t => pushFamily_periodic hper a b hβper _ _ t)
    (fun _ _ => by rw [hZ0]; exact hev) hδ₀pos
    (fun _ _ u hu i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        simp only [Fin.snoc_last, hZ, hi, mul_zero, add_zero]
        rw [pushFamily_apply_of_eq_zero Γ a b τ' _ hβs, pushFamily_apply_of_eq_zero Γ a b τ' _ hβt]
        have := hev.apply_eq (Fin.last k)
        simpa using this
      · intro hi
        simp only [Fin.snoc_castSucc, hZ]
        rw [pushFamily_apply_left Γ a b hβ1 hβ0, pushFamily_apply_of_eq_zero Γ a b _ _
          (fun l => hβb l j)]
        have e : Fin.init u j = 0 := hi
        rw [e, zero_smul, add_zero]
        exact hdbl _ (hmem _ (hu (Fin.last k))) j)
    (fun _ _ i => by
      rw [hZ0]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have e : sepVel Z (Fin.snoc a s₀) (Fin.snoc b t₀) 0 (Fin.last k) =
            σ • deriv (fun τ => Γ τ s₀ - Γ τ t₀) τ' := by
          unfold sepVel
          simp only [Fin.snoc_last]
          have e1 : ∀ x : ℝ, (fun s : ℝ => Z (Function.update 0 (Fin.last k) s) x) =
              fun s => Γ (τ' + σ * s) x := by
            intro x
            funext s
            have e2 : Fin.init (Function.update (0 : Fin (k + 1) → ℝ) (Fin.last k) s) = 0 := by
              funext j
              simp [Fin.init]
            simp only [hZ, e2, Function.update_self, pushFamily_zero]
          have d0 : HasDerivAt (fun s : ℝ => τ' + σ * s) σ 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add τ'
            simpa using this
          have e3 : ∀ x : ℝ, deriv (fun s : ℝ => Γ (τ' + σ * s) x) 0 =
              σ • deriv (fun τ => Γ τ x) τ' := by
            intro x
            have d1 : HasDerivAt (fun τ => Γ τ x) (deriv (fun τ => Γ τ x) τ') (τ' + σ * 0) := by
              rw [mul_zero, add_zero]
              exact (differentiableAt_family_left hΓ x τ').hasDerivAt
            exact (d1.scomp 0 d0).deriv
          rw [e1 s₀, e1 t₀, e3 s₀, e3 t₀, ← smul_sub]
          congr 1
          exact (deriv_sub (differentiableAt_family_left hΓ s₀ τ')
            (differentiableAt_family_left hΓ t₀ τ')).symm
        rw [e, tripleProduct_smul_right]
        simpa using hσpos
      · have e : sepVel Z (Fin.snoc a s₀) (Fin.snoc b t₀) 0 (Fin.castSucc j) =
            cross (deriv (Γ τ') (a j)) (deriv (Γ τ') (b j)) := by
          rw [← sepVel_pushFamily Γ a b hβ1 hβ0 hβb τ' j]
          unfold sepVel
          simp only [Fin.snoc_castSucc]
          have e1 : ∀ x : ℝ, (fun s : ℝ => Z (Function.update 0 (Fin.castSucc j) s) x) =
              fun s => pushFamily Γ a b β τ' (Function.update 0 j s) x := by
            intro x
            funext s
            have e2 : Fin.init (Function.update (0 : Fin (k + 1) → ℝ) (Fin.castSucc j) s) =
                Function.update (0 : Fin k → ℝ) j s := by
              funext i
              by_cases hi : i = j
              · subst hi
                simp [Fin.init]
              · simp [Fin.init, Function.update_of_ne hi,
                  Function.update_of_ne fun h => hi (Fin.castSucc_injective _ h)]
            have e4 :
                Function.update (0 : Fin (k + 1) → ℝ) (Fin.castSucc j) s (Fin.last k) = 0 := by
              simp [Function.update_of_ne (Fin.castSucc_lt_last j).ne']
            simp only [hZ, e2, e4, mul_zero, add_zero]
          rw [e1, e1]
        rw [e]
        simp only [Fin.snoc_castSucc]
        have := hev.2.2.2 (Fin.castSucc j)
        simp only [Fin.snoc_castSucc] at this
        exact tripleProduct_cross_pos this)
  have hZ' := H 0 rfl
  -- the alternating sum over the cube with `k + 1` parameters vanishes
  set η : ℝ := min (δ / 2) (δ₀ / 2) with hη
  have hηpos : 0 < η := lt_min (half_pos hδ) (half_pos hδ₀pos)
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηδ₀ : η < δ₀ := (min_le_right _ _).trans_lt (by linarith)
  have hsum := hord (k + 1) _ _ Z δ η (Nat.lt_succ_self k) hab hZ' hηpos hηδ
  rw [cornerSum_snoc, sub_eq_zero] at hsum
  have hf1 := hZ'.face_snoc (c := η) hηpos.ne' (by rwa [abs_of_pos hηpos])
  have hf2 := hZ'.face_snoc (c := -η) (neg_ne_zero.2 hηpos.ne')
    (by rwa [abs_neg, abs_of_pos hηpos])
  have g1 := cornerSum_eq_singVal hw hf1 hηpos hηδ
  have g2 := cornerSum_eq_singVal hw hf2 hηpos hηδ
  have c1 : Z (Fin.snoc (0 : Fin k → ℝ) η) = Γ (τ' + σ * η) := by
    funext t
    have e : Fin.init (Fin.snoc (0 : Fin k → ℝ) η : Fin (k + 1) → ℝ) = 0 := by
      funext j
      simp [Fin.init]
    simp only [hZ, e, Fin.snoc_last, pushFamily_zero]
  have c2 : Z (Fin.snoc (0 : Fin k → ℝ) (-η)) = Γ (τ' + σ * -η) := by
    funext t
    have e : Fin.init (Fin.snoc (0 : Fin k → ℝ) (-η) : Fin (k + 1) → ℝ) = 0 := by
      funext j
      simp [Fin.init]
    simp only [hZ, e, Fin.snoc_last, pushFamily_zero]
  rw [c1] at g1
  rw [c2] at g2
  have key : singVal w (Γ (τ' - η)) a b = singVal w (Γ (τ' + η)) a b := by
    rw [g1, g2] at hsum
    rcases hσ with h | h
    · subst h
      simp only [one_mul] at hsum
      rw [← sub_eq_add_neg] at hsum
      exact hsum.symm
    · subst h
      simp only [neg_mul, one_mul, neg_neg] at hsum
      rw [← sub_eq_add_neg] at hsum
      exact hsum
  have hle₀ : δ₀ ≤ τ' - τ₀ := min_le_left _ _
  have hle₁ : δ₀ ≤ τ₁ - τ' := min_le_right _ _
  have p1 := singVal_eq_of_path hw hab' hΓ hper (τ₀ := τ₀) (τ₁ := τ' - η) (by linarith)
    fun τ hτ => hsing τ ⟨hτ.1, by linarith [hτ.2]⟩ (by linarith [hτ.2])
  have p2 := singVal_eq_of_path hw hab' hΓ hper (τ₀ := τ' + η) (τ₁ := τ₁) (by linarith)
    fun τ hτ => hsing τ ⟨by linarith [hτ.1], hτ.2⟩ (by linarith [hτ.1])
  rw [p1, key, p2]

end Vassiliev
