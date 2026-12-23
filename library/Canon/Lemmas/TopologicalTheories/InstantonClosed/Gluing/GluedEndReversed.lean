/-
A trajectory glued before a solution: the half-line of solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# The half-line of a broken solution, trajectory first

Reversing the time turns an equation `v' + A(t) v + B(t) v = f` into one of the same kind, with
all three data negated.  So a trajectory which ends at the early end of a solution glues to it as
one that starts at the late end does.

* `FarTopology.InstantonClosed.revPath`: a bounded path reversed in time.
* `FarTopology.InstantonClosed.isWeakPath_comp_neg`: the reversed equation.
* `FarTopology.InstantonClosed.exists_gluedEnd_reversed`: the half-line of solutions.
-/

open Set Filter Topology
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- A bounded path reversed in time. -/
def revPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] : (ℝ →ᵇ Z) →L[ℝ] (ℝ →ᵇ Z) :=
  BoundedContinuousFunction.compContinuousCLM Z ℝ ⟨fun t => -t, continuous_neg⟩

/-- The value of a reversed path. -/
@[simp]
theorem revPath_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : ℝ →ᵇ Z) (t : ℝ) :
    revPath v t = v (-t) :=
  rfl

/-- A path reversed twice is the path. -/
@[simp]
theorem revPath_revPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : ℝ →ᵇ Z) :
    revPath (revPath v) = v :=
  BoundedContinuousFunction.ext fun t => by simp

/-- Reversing does not change the size of a path. -/
@[simp]
theorem norm_revPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : ℝ →ᵇ Z) :
    ‖revPath v‖ = ‖v‖ := by
  have h : ∀ w : ℝ →ᵇ Z, ‖revPath w‖ ≤ ‖w‖ := fun w =>
    (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun t => w.norm_coe_le_norm (-t)
  refine le_antisymm (h v) ?_
  have := h (revPath v)
  rwa [revPath_revPath] at this

/-- Reversing turns a move in time into the opposite move. -/
theorem revPath_shiftPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : ℝ)
    (v : ℝ →ᵇ Z) : revPath (shiftPath h v) = shiftPath (-h) (revPath v) :=
  BoundedContinuousFunction.ext fun t => by simp [add_comm]

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H}
  {A : ℝ → S →ₗ[ℝ] H} {A₁ : S →ₗ[ℝ] H}

/-- **The reversed equation.** -/
theorem isWeakPath_comp_neg {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} (h : IsWeakPath i A B f v) :
    IsWeakPath i (fun t => -A (-t)) (fun t => -B (-t)) (fun t => -f (-t)) fun t => v (-t) :=
  fun φ t => by
    have h1 := (h φ (-t)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    simp only [LinearMap.neg_apply, neg_apply, inner_neg_left, inner_neg_right]
    ring

/-- The reversed equation has the reversed solutions. -/
theorem isWeakPath_revPath_iff {f v : ℝ →ᵇ H} {B' : ℝ →ᵇ (H →L[ℝ] H)}
    (B₁ : ℝ →ᵇ (H →L[ℝ] H)) (hB : ∀ t, B₁ t = -B' (-t)) :
    IsWeakPath i (fun t => -A (-t)) B₁ f v ↔ IsWeakPath i A B' ⇑(-revPath f) ⇑(revPath v) := by
  constructor <;> intro h
  · convert isWeakPath_comp_neg h using 1 <;> funext t <;> simp [hB]
  · convert isWeakPath_comp_neg h using 1 <;> funext t <;> simp [hB]

variable [CompleteSpace H] {b : H} {p d p' d' g g' : ℝ → H} {C δ : ℝ} {G : ℝ → H → H} {G₁ : H → H}
  {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)} {R₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  {R₁ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)} {Q₁ : (ℝ →ᵇ H) →L[ℝ] Y}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The spliced path of negated pieces reversed in time. -/
theorem preglue_zero_neg [NormedSpace ℝ H] (g g' : ℝ → H) (T t : ℝ) :
    preglue 0 (fun s => -g' (-s)) (fun s => -g (-s)) T (-t) = -preglue 0 g g' T t := by
  rw [preglue_neg]
  simp [preglue_eq]
  abel

/-- **The half-line of solutions, trajectory first.**  The trajectory `p` ends where the regular
solution `p'` starts, and the equation is that of trajectories before the time `-1`. -/
theorem exists_gluedEnd_reversed (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hmove : ∃ s, d s ≠ 0) (hA : ∀ s, s ≤ -1 → A s = A₁) (hG : ∀ s, s ≤ -1 → G s = G₁)
    {K : ℝ≥0} (hG₁ : LipschitzOnWith K G₁ (Metric.closedBall 0 C))
    {E : ℝ → H → H →L[ℝ] H} {E₁ : H → H →L[ℝ] H} (hE : ∀ s, s ≤ -1 → E s = E₁)
    (hGd : ∀ s, Differentiable ℝ (G s)) (hGc : Continuous (Function.uncurry G))
    (hDc : Continuous (Function.uncurry fun s => fderiv ℝ (G s)))
    (hEc : Continuous (Function.uncurry E)) {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ |d₁ s| ≤ D)
    (hd₁ : ∀ s t, |d₁ s - d₁ t| ≤ D * |s - t|) (hd₀ : Continuous d₀)
    (hz₀ : ∀ s, s ≤ -1 → φ₀ s = 0 ∧ d₀ s = 0) (hz₁ : ∀ s, 1 ≤ s → φ₁ s = 0 ∧ d₁ s = 0)
    (hwp : IsWeakPath i (fun _ => A₁) 0 (fun s => g s - G₁ (p s)) p)
    (hwp' : IsWeakPath i A 0 (fun s => g' s - G s (p' s)) p')
    (hB₀ : ∀ s, B₀ s = fderiv ℝ (G s) (p' s) + E s (p' s) - d₀ s • ContinuousLinearMap.id ℝ H)
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p s) + E₁ (p s) - d₁ s • ContinuousLinearMap.id ℝ H)
    (hR₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B₀ f v ↔ v = R₀ f)
    (hR₁ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i (fun _ => A₁) B₁ w.1 v ∧ Q₁ v = w.2) ↔ v = R₁ w)
    {r q : ℝ} (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w) (hq : 0 ≤ q)
    (hQq : ∀ h v, ‖Q₁ (shiftPath h v) - Q₁ v‖ ≤ q * |h| * ‖v‖) :
    ∃ (w v P : ℝ → ℝ →ᵇ H) (T₀ C' c ρ : ℝ), 0 < ρ ∧ 2 ≤ T₀ ∧
      ContinuousOn (fun T => P T + v T) (Ici T₀) ∧ InjOn (fun T => P T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T → (∀ s, P T s = preglue b p p' T (s + T)) ∧
        (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • w T s) ∧
        IsWeakPath i A 0 (fun s => preglue 0 g g' T (s + T) - G s (P T s + v T s) -
          E s (P T s) (v T s)) (fun s => P T s + v T s) ∧
        ‖w T‖ ≤ C' * Real.exp (-δ * T) ∧ Q₁ (shiftPath (-(2 * T)) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i A 0
            (fun s => preglue 0 g g' T (s + T) -
              G s (P T s + Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • u s) -
              E s (P T s) (Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • u s))
            (fun s => P T s + Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • u s) →
          Q₁ (shiftPath (-(2 * T)) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B s = fderiv ℝ (G s) (P T s + x s) + E s (P T s + x s) -
            (d₀ s + d₁ (s + 2 * T)) • ContinuousLinearMap.id ℝ H) →
          (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
            ‖v‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (-(2 * T)) v)‖)) ∧
          ∀ (f : ℝ →ᵇ H) (y : Y),
            ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ Q₁ (shiftPath (-(2 * T)) v) = y := by
  let A' := fun t => -A (-t)
  let G' : ℝ → H → H := fun t x => -G (-t) x
  have hG' : ∀ t, fderiv ℝ (G' t) = fun x => -fderiv ℝ (G (-t)) x := fun t =>
    funext fun x => fderiv_fun_neg
  obtain ⟨w, v, P, T₀, C', c, ρ, hρ, hT₀, hzc, hzi, hz⟩ :=
    exists_gluedEnd (i := i) (A := A') (A₁ := -A₁) (G := G') (G₁ := fun x => -G₁ x) (b := b)
      (p := fun s => p' (-s)) (d := fun s => -d' (-s)) (p' := fun s => p (-s))
      (d' := fun s => -d (-s)) (g := fun s => -g' (-s)) (g' := fun s => -g (-s))
      (B₀ := -revPath B₀) (B₁ := -revPath B₁)
      (R₀ := -revPath.comp (R₀.comp revPath))
      (R₁ := revPath.comp (R₁.comp ((-(revPath.comp (ContinuousLinearMap.fst ℝ _ _))).prod
        (ContinuousLinearMap.snd ℝ _ _))))
      (Q₁ := Q₁.comp revPath) (r := r) (E := fun t x => -E (-t) x) (E₁ := fun x => -E₁ x)
      (φ₀ := fun t => φ₀ (-t)) (d₀ := fun t => -d₀ (-t)) (φ₁ := fun t => φ₁ (-t))
      (d₁ := fun t => -d₁ (-t)) hp' (by simpa using hp) hδ
      (hmove.imp' (fun s => -s) fun s hs => by simpa using hs)
      (fun s hs => by simp only [A', hA (-s) (by linarith)])
      (fun s hs => by simp only [G', hG (-s) (by linarith)]) hG₁.neg
      (fun s hs => by simp only [hE (-s) (by linarith)])
      (fun s => (hGd (-s)).neg) ((hGc.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
      (by
        have h := (hDc.comp ((continuous_fst (X := ℝ) (Y := H)).neg.prodMk continuous_snd)).neg
        exact h.congr fun x => (congrFun (hG' x.1) x.2).symm)
      ((hEc.comp (continuous_fst.neg.prodMk continuous_snd)).neg) hk
      (fun s x y hx hy => by
        simp only [hG', ← neg_sub', norm_neg]
        exact hGK (-s) x y hx hy)
      hD
      (fun t => ⟨by simpa [Function.comp_def] using (hφ₀ (-t)).1.comp t (hasDerivAt_neg t),
        (hφ₀ _).2⟩)
      (fun t => ⟨by simpa [Function.comp_def] using (hφ₁ (-t)).1.comp t (hasDerivAt_neg t),
        (hφ₁ _).2.1, (abs_neg _).trans_le (hφ₁ _).2.2⟩)
      (fun x y => by
        have h := hd₁ (-y) (-x)
        rw [neg_sub_neg] at h ⊢
        exact h)
      (hd₀.comp continuous_neg).neg
      (fun x hx => by simp [hz₀ (-x) (by linarith)])
      (fun x hx => by simp [hz₁ (-x) (by linarith)])
      (by convert isWeakPath_comp_neg hwp' using 1 <;> funext s <;> simp [G', sub_eq_add_neg,
        add_comm])
      (by convert isWeakPath_comp_neg hwp using 1 <;> funext s <;> simp [sub_eq_add_neg, add_comm])
      (fun s => by simp [hG', hB₀]; abel)
      (fun s => by simp [hB₁, fderiv_fun_neg]; abel)
      (fun f v => by
        rw [isWeakPath_revPath_iff (B' := B₀) _ (fun t => by simp), hR₀]
        constructor <;> intro h
        · rw [← revPath_revPath v, h]
          simp
        · simp [h])
      (fun w v => by
        rw [isWeakPath_revPath_iff (A := fun _ => A₁) (B' := B₁) _ (fun t => by simp),
          ContinuousLinearMap.comp_apply, hR₁ (-revPath w.1, w.2) (revPath v)]
        constructor <;> intro h
        · rw [← revPath_revPath v, h]
          rfl
        · simp [h])
      (fun v w h => hQr _ _ fun s hs => h (-s) (by rwa [abs_neg])) hq
      (fun h v => by
        simpa [revPath_shiftPath] using hQq (-h) (revPath v))
  have hφ : ∀ T s : ℝ, φ₀ s + φ₁ (-(-s - 2 * T)) = φ₀ s + φ₁ (s + 2 * T) := fun T s => by
    rw [show -(-s - 2 * T) = s + 2 * T by ring]
  refine ⟨fun T => revPath (w T), fun T => revPath (v T), fun T => revPath (P T), T₀, C', c, ρ,
    hρ, hT₀, ?_, fun T hT T' hT' h => hzi hT hT' ?_, fun T hT => ?_⟩
  · exact (revPath.continuous.comp_continuousOn hzc).congr fun T _ => by simp
  · have := congrArg revPath h
    simpa using this
  obtain ⟨hP, hv, hw, hsize, hQ, hlip, huniq, hlin⟩ := hz T hT
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_, ?_, fun T' hT' => ?_, fun u hu hu' hQu => ?_,
    fun x B hx hB => ?_⟩
  · rw [revPath_apply, hP, show -s - T = -(s + T) by ring, preglue_neg]
    simp
  · rw [revPath_apply, hv, neg_neg, hφ]
    rfl
  · convert isWeakPath_comp_neg hw using 1
    · funext s
      simp [A']
    · funext s
      simp
    · funext s
      simp only [revPath_apply, show -s - T = -(s + T) by ring, preglue_zero_neg, neg_neg, G',
        neg_apply]
      abel
    · funext s
      simp
  · rw [norm_revPath]
    exact hsize
  · rw [← revPath_shiftPath]
    exact hQ
  · rw [← map_sub, norm_revPath, ← map_sub, norm_revPath]
    exact hlip T' hT'
  · have h := huniq (revPath u) (by rwa [norm_revPath]) (by
      convert isWeakPath_comp_neg hu' using 1
      · funext s
        simp
      · funext s
        simp only [revPath_apply, neg_neg, show s - 2 * T = -(-s + 2 * T) by ring,
          show s - T = -(-s + T) by ring, preglue_zero_neg, G', neg_apply]
        abel
      · funext s
        simp only [revPath_apply, neg_neg, show s - 2 * T = -(-s + 2 * T) by ring])
      (by simpa [revPath_shiftPath] using hQu)
    show u = revPath (w T)
    rw [← h, revPath_revPath]
  · obtain ⟨hlow, hex⟩ := hlin (fun s => x (-s)) (-revPath B) (fun s => hx (-s)) fun s => by
      simp [hG', hB, show -(s - 2 * T) = -s + 2 * T by ring, add_smul]
      abel
    refine ⟨fun f v hv => ?_, fun f y => ?_⟩
    · have h := hlow (-revPath f) (revPath v)
        ((isWeakPath_revPath_iff (B' := B) _ (fun t => by simp)).2 (by simpa using hv))
      simpa [revPath_shiftPath] using h
    · obtain ⟨v, hv, hy⟩ := hex (-revPath f) y
      refine ⟨revPath v, ?_, by simpa [revPath_shiftPath] using hy⟩
      simpa using (isWeakPath_revPath_iff (B' := B) _ (fun t => by simp)).1 hv

end FarTopology.InstantonClosed

end
