import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceTime
import Canon.Lemmas.Tangle.Higher.Limit.FramePlane

/-!
# The frames of a thin family of tangles along a shifting move

A family of tangles in `ℝ^M × ℝ^k` is thin for `q` when the points and the complements of the
planes of its framings vanish in the last `q` coordinates of `ℝ^M`.  Then a move that shifts the
coordinates of `ℝ^M` by `q` carries its frames to injective maps that leave the coordinates
before `q` free at the end, so that they may detour through `k` of them.

## Main definitions and results

* `HigherTangle.Bridge.IsThin σ q`: thinness.
* `HigherTangle.Bridge.shiftLin`: the derivative of a shifting move.
* `HigherTangle.Bridge.movedFrame`: the moved and detoured frames, and their injectivity.
-/

open ContinuousLinearMap ProjectionPath Module

namespace HigherTangle.Bridge

open HigherBord

variable {M k l q : ℕ} {K : Fin (M + k) → ℕ}

/-- The points and the complements of the planes of a family of tangles vanish in the coordinates
of `ℝ^M` from `M - q` on. -/
structure IsThin (σ : TangSimplex 0 M k K l) (q : ℕ) : Prop where
  /-- The points vanish there. -/
  point : ∀ x ∈ σ.M, ∀ i : Fin M, M ≤ q + i → x.2.1 (Fin.castAdd k i) = 0
  /-- The complements of the planes vanish there. -/
  compl : ∀ (x : σ.M) (τ : unitInterval) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) (i : Fin M),
    M ≤ q + i → σ.complPath x τ v (Sum.inr (Fin.castAdd k i)) = 0

/-- The frames of a thin family vanish in the last coordinates. -/
theorem IsThin.planeFrame {σ : TangSimplex 0 M k K l} (h : IsThin σ q) (x : σ.M)
    (τ : unitInterval) (w : EuclideanSpace ℝ (Fin k)) {i : Fin M} (hi : M ≤ q + i) :
    σ.planeFrame x τ w (Sum.inr (Fin.castAdd k i)) = 0 := by
  have e : σ.complPath x τ (σ.planeFrame x τ w) = σ.planeFrame x τ w :=
    apply_frameAlong (σ.continuous_complPath_apply x) (σ.isStarProjection_complPath x) τ w
  rw [← e]
  exact h.compl x τ _ i hi

variable (M k q)

/-- The value of the shifted reading at a coordinate of `ℝ^M`. -/
noncomputable def shiftCoord (d : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) (i : Fin M) :
    ℝ :=
  if q ≤ (i : ℕ) then
    d ((i : ℕ) - q) * v (Sum.inr (Fin.castAdd k (⟨(i : ℕ) - q, by omega⟩ : Fin M)))
  else 0

/-- The derivative of a move that interpolates, at the time `t`, from the identity to the shift
of the coordinates of `ℝ^M` by `q` with the factors `d`; the last `k` coordinates are kept. -/
noncomputable def shiftLin (t : ℝ) (d : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Sum.elim (fun a => a.elim0) (Fin.addCases
        (fun i => (1 - t) * v (Sum.inr (Fin.castAdd k i)) + t * shiftCoord M k q d v i)
        fun j => v (Sum.inr (Fin.natAdd M j))))
      map_add' := fun v w => by
        ext a
        rcases a with a | a
        · exact a.elim0
        · induction a using Fin.addCases with
          | left i =>
            simp only [shiftCoord, PiLp.add_apply, Sum.elim_inr, Fin.addCases_left]
            split_ifs <;> ring
          | right j => simp
      map_smul' := fun c v => by
        ext a
        rcases a with a | a
        · exact a.elim0
        · induction a using Fin.addCases with
          | left i =>
            simp only [shiftCoord, PiLp.smul_apply, smul_eq_mul, Sum.elim_inr, Fin.addCases_left,
              RingHom.id_apply]
            split_ifs <;> ring
          | right j => simp }

variable {M k q} {t : ℝ} {d : ℕ → ℝ} (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))

/-- The derivative at a coordinate of `ℝ^M`. -/
theorem shiftLin_castAdd (i : Fin M) :
    shiftLin M k q t d v (Sum.inr (Fin.castAdd k i)) =
      (1 - t) * v (Sum.inr (Fin.castAdd k i)) + t * shiftCoord M k q d v i := by
  simp [shiftLin]

/-- The derivative keeps the last coordinates. -/
theorem shiftLin_natAdd (j : Fin k) :
    shiftLin M k q t d v (Sum.inr (Fin.natAdd M j)) = v (Sum.inr (Fin.natAdd M j)) := by
  simp [shiftLin]

/-- The derivative is the identity at time `0`. -/
theorem shiftLin_zero : shiftLin M k q 0 d = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  · induction a using Fin.addCases with
    | left i => simp [shiftLin_castAdd]
    | right j => simp [shiftLin_natAdd]

/-- The derivative fixes the frame of the last coordinates. -/
theorem shiftLin_tailIncl (w : EuclideanSpace ℝ (Fin k)) :
    shiftLin M k q t d (tailIncl M k w) = tailIncl M k w := by
  have h0 : ∀ i : Fin M, tailIncl M k w (Sum.inr (Fin.castAdd k i)) = 0 := fun i =>
    coordIncl_apply_eq_zero _ w fun a h => by
      have := congrArg Fin.val (Sum.inr_injective h)
      simp only [Function.Embedding.coeFn_mk, Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  ext a
  rcases a with a | a
  · exact a.elim0
  · induction a using Fin.addCases with
    | left i =>
      rw [shiftLin_castAdd, shiftCoord, h0 i]
      split_ifs with hq
      · rw [h0 ⟨(i : ℕ) - q, by omega⟩]
        simp
      · simp
    | right j => exact shiftLin_natAdd _ j

/-- The derivative kills no vector that vanishes in the coordinates from `M - q` on. -/
theorem eq_zero_of_shiftLin (hd : ∀ i, 0 < d i) (ht0 : t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : shiftLin M k q t d v = 0)
    (hv : ∀ i : Fin M, M ≤ q + i → v (Sum.inr (Fin.castAdd k i)) = 0) : v = 0 := by
  have e : ∀ b, shiftLin M k q t d v b = 0 := fun b => by rw [h0]; rfl
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | right j => simpa using (shiftLin_natAdd v j).symm.trans (e _)
  | left i =>
    suffices h : ∀ n (i : Fin M), (i : ℕ) = n → v (Sum.inr (Fin.castAdd k i)) = 0 by
      simpa using h i i rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hin
      by_cases hbig : M ≤ q + i
      · exact hv i hbig
      by_cases ht : t = 1
      · have h1 := e (Sum.inr (Fin.castAdd k ⟨q + i, by omega⟩))
        rw [shiftLin_castAdd, ht, sub_self, zero_mul, zero_add, one_mul, shiftCoord,
          if_pos (Nat.le_add_right q i)] at h1
        have h2 : (⟨(⟨q + i, by omega⟩ : Fin M).1 - q, by omega⟩ : Fin M) = i :=
          Fin.ext (Nat.add_sub_cancel_left q i)
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (hd _).ne'
      · have h1 := e (Sum.inr (Fin.castAdd k i))
        rw [shiftLin_castAdd, shiftCoord] at h1
        split_ifs at h1 with hqi
        · rcases Nat.eq_zero_or_pos q with hq0 | hq0
          · subst hq0
            have h2 : ((1 - t) + t * d ((i : ℕ) - 0)) * v (Sum.inr (Fin.castAdd k i)) = 0 := by
              rw [← h1]
              simp only [Nat.sub_zero, Fin.eta]
              ring
            refine (mul_eq_zero.1 h2).resolve_left (ne_of_gt ?_)
            have := mul_nonneg ht0.1 (hd ((i : ℕ) - 0)).le
            have : t < 1 := lt_of_le_of_ne ht0.2 ht
            linarith
          rw [ih (i - q) (by omega) ⟨i - q, by omega⟩ rfl, mul_zero, mul_zero, add_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm ht))
        · rw [mul_zero, add_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm ht))

/-- At the end the derivative leaves the coordinates before `q` free. -/
theorem shiftLin_one_eq_zero {i : Fin M} (hi : (i : ℕ) < q) :
    shiftLin M k q 1 d v (Sum.inr (Fin.castAdd k i)) = 0 := by
  rw [shiftLin_castAdd, shiftCoord, if_neg (not_le.2 hi)]
  ring

/-- The coordinates from `q - k` to `q`, through which frames detour. -/
noncomputable def auxIncl (hkq : k ≤ q) (hqM : q ≤ M) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  (coordIncl 0 ⟨fun a : Fin k => Fin.castAdd k (⟨q - k + a, by omega⟩ : Fin M), fun a b h => by
    have := congrArg Fin.val h
    exact Fin.ext (by simpa using this)⟩).toContinuousLinearMap

/-- The moved frames detoured up to the time `u`. -/
noncomputable def movedFrame (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l) (t : ℝ)
    (d : ℕ → ℝ) (u : unitInterval) (x : σ.M) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  square (auxIncl hkq hqM) (fun τ => (shiftLin M k q t d).comp (σ.planeFrame x τ)) u τ

/-- The moved and detoured frames are injective. -/
theorem injective_movedFrame (hkq : k ≤ q) (hqM : q ≤ M) {σ : TangSimplex 0 M k K l}
    (h : IsThin σ q) (hd : ∀ i, 0 < d i) (ht0 : t ∈ Set.Icc (0 : ℝ) 1) {u : unitInterval}
    (hu : u ≠ 0 → t = 1) (x : σ.M)
    (τ : unitInterval) : Function.Injective (movedFrame hkq hqM σ t d u x τ) := by
  have hi : ∀ τ, Function.Injective ((shiftLin M k q t d).comp (σ.planeFrame x τ)) := fun τ =>
    (injective_iff_map_eq_zero _).2 fun w hw =>
      (injective_iff_map_eq_zero _).1 (σ.injective_planeFrame x τ) w
        (eq_zero_of_shiftLin _ hd ht0 hw fun i hi => h.planeFrame x τ w hi)
  by_cases hu0 : u = 0
  · subst hu0
    rw [movedFrame, square_zero]
    exact hi τ
  refine injective_square ?_ (fun τ => ?_) hi u τ
  · refine ContinuousLinearMap.ext fun w => ?_
    ext a
    rw [ContinuousLinearMap.comp_apply, auxIncl, adjoint_coordIncl]
    exact coordIncl_apply_apply _ w a
  · refine ContinuousLinearMap.ext fun w => ?_
    ext a
    rw [ContinuousLinearMap.comp_apply, auxIncl, adjoint_coordIncl, hu hu0]
    exact shiftLin_one_eq_zero (σ.planeFrame x τ w) (by simp; omega)

/-- The derivative depends continuously on the time and the factors. -/
theorem continuous_shiftLin {X : Type*} [TopologicalSpace X] {t : X → ℝ} {d : X → ℕ → ℝ}
    (ht : Continuous t) (hd : ∀ i, Continuous fun x => d x i) :
    Continuous fun x => shiftLin M k q (t x) (d x) := by
  refine continuous_clm_apply.2 fun v => ?_
  refine (PiLp.continuous_toLp 2 fun _ : Fin 0 ⊕ Fin (M + k) => ℝ).comp (continuous_pi fun a => ?_)
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    simp only [Sum.elim_inr, Fin.addCases_left, shiftCoord]
    split_ifs
    · exact ((continuous_const.sub ht).mul continuous_const).add
        (ht.mul ((hd _).mul continuous_const))
    · exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
  | right j =>
    simp only [Sum.elim_inr, Fin.addCases_right]
    exact continuous_const

/-- The detoured images of frames under maps depend continuously on all data. -/
theorem continuous_square_comp {X V W : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : W →L[ℝ] V)
    {D : X → V →L[ℝ] V} {A : X → unitInterval → W →L[ℝ] V} {u : X → unitInterval}
    (hD : Continuous D) (hA : Continuous fun p : X × unitInterval => A p.1 p.2)
    (hu : Continuous u) :
    Continuous fun p : X × unitInterval => square e (fun τ => (D p.1).comp (A p.1 τ)) (u p.1) p.2 :=
  Continuous.comp (g := fun p : X × unitInterval × unitInterval =>
      square e (fun τ => (D p.1).comp (A p.1 τ)) p.2.1 p.2.2)
    (continuous_square (A := fun x τ => (D x).comp (A x τ))
      (((hD.comp continuous_fst).clm_comp hA) : _))
    (continuous_fst.prodMk ((hu.comp continuous_fst).prodMk continuous_snd))

/-- The moved frames are jointly continuous. -/
theorem continuous_movedFrame (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l)
    {t : σ.M → ℝ} {d : σ.M → ℕ → ℝ} {u : σ.M → unitInterval} (ht : Continuous t)
    (hd : ∀ i, Continuous fun x => d x i) (hu : Continuous u) :
    Continuous fun p : σ.M × unitInterval =>
      movedFrame hkq hqM σ (t p.1) (d p.1) (u p.1) p.1 p.2 :=
  continuous_square_comp (auxIncl hkq hqM) (D := fun x => shiftLin M k q (t x) (d x))
    (A := σ.planeFrame) (continuous_shiftLin ht hd) σ.continuous_planeFrame hu

/-- At the beginning the moved frames are the frames. -/
theorem movedFrame_zero (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l) (x : σ.M)
    (τ : unitInterval) : movedFrame hkq hqM σ 0 d 0 x τ = σ.planeFrame x τ := by
  rw [movedFrame, square_zero, shiftLin_zero]
  exact ContinuousLinearMap.id_comp _

/-- All the moved frames end at the frame of the last coordinates. -/
theorem movedFrame_at_one (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l)
    (u : unitInterval) (x : σ.M) :
    movedFrame hkq hqM σ t d u x 1 = (tailIncl M k).toContinuousLinearMap := by
  rw [movedFrame, square_at_one, σ.planeFrame_one]
  exact ContinuousLinearMap.ext shiftLin_tailIncl

/-- At the end the moved frames are the detour of the moved frames at the ends. -/
theorem movedFrame_one (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l) (x : σ.M)
    (τ : unitInterval) :
    movedFrame hkq hqM σ 1 d 1 x τ =
      detour (auxIncl hkq hqM) ((shiftLin M k q 1 d).comp (σ.planeFrame x 0))
        (tailIncl M k).toContinuousLinearMap τ := by
  rw [movedFrame, square_one, σ.planeFrame_one]
  have e : (shiftLin M k q 1 d).comp (tailIncl M k).toContinuousLinearMap =
      (tailIncl M k).toContinuousLinearMap := ContinuousLinearMap.ext fun w => shiftLin_tailIncl w
  rw [e]

end HigherTangle.Bridge
