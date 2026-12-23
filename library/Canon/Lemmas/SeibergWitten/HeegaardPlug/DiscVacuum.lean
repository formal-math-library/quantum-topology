/-
The fluxes of the curvatures of lines that follow a disc, compared with those of the vacua.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurrents
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldsBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedVacuum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MotionEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripFlux
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.StaticZeroForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormExists

/-!
# The fluxes of lines that follow a disc

A rigid surface gives a moving field that follows a holomorphic disc. We consider solutions for
large multiples of this field, or of one between it and the field at late times, that follow a disc,
too. The fluxes of their curvatures through the velocity of the one-forms are nearly those of the
vacua.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_abs_integral_vacuum_le`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface SymmetricProductSpace Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A property of arbitrarily large numbers and some numbers in an interval holds along a sequence
with a limit. -/
private theorem exists_tendsto_of_frequently {p : ℝ → ℝ → Prop}
    (h : ∃ᶠ r in atTop, ∃ s ∈ Icc (0 : ℝ) 1, p r s) : ∃ (r s : ℕ → ℝ) (s₀ : ℝ), StrictMono r ∧
      Tendsto r atTop atTop ∧ Tendsto s atTop (𝓝 s₀) ∧ ∀ n, s n ∈ Icc 0 1 ∧ p (r n) (s n) := by
  obtain ⟨r, hr, hr', h⟩ := exists_strictMono_of_frequently h
  choose s hs hp using h
  obtain ⟨s₀, -, φ, hφ, hs₀⟩ := isCompact_Icc.tendsto_subseq hs
  exact ⟨r ∘ φ, s ∘ φ, s₀, hr.comp hφ, hr'.comp hφ.tendsto_atTop, hs₀, fun n =>
    ⟨hs (φ n), hp (φ n)⟩⟩

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {w l : ℝ}
  {H : Handle w l} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {u₀ : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {W : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {G₁ G₂ : ExactField o}

/-- **The fluxes of lines that follow a disc**, for one guided field. -/
private theorem AlignedField.IsGuided.eventually_abs_vacuum_le (hA : IsClosed A)
    (hμ : 0 < μ) (hB : H.radius 0 < B) (h : N.IsGuided K κ ℓ η u₀ G ξ W)
    (hG : IsMovingField G A G₁ G₂) {K₁ κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    (hK₁ : ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤ K₁ * Real.exp (-κ₁ * |s|))
    {e : ℝ} (he : 0 ≤ e) (hGe : ∫⁻ p : ℝ × M, ‖deriv (fun t => (G t).field p.2) p.1‖ₑ ^ 2
      ∂(volume.prod (frameVolume N.frame)) ≤ ENNReal.ofReal e)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfN : ∀ k x, f k x = -N.frame k x) {x y : J × ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {C₀ : PageFunction c → ℝ}
    {ε₀ c₀ D₀ δ₁ ℓ₁ δ₂ ρ : ℝ}
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    (h1 : ∀ E Q, F.FollowDisc A d ε₀ c₀ D₀ E q C₀ V u x y Q →
      ∀ (D : ℝ) (v : ℕ → ℝ → M → Fin 3 → ℝ), (∀ i, IsMeanField N.frame D G (v i)) →
      ∀ (z : ℕ → ℝ → MonopoleFloer.Field M) (s : ℕ → ℝ),
        (∀ i, Q.path i = scaledPath (Q.strength i) fun t => z i (t + s i)) →
        (∀ i, IsFlowOn N.isFrame (fun x => N.vector (d x) x)
          (fun t _ => (Q.strength i • v i t, 0)) univ (z i)) →
        (∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤
          D₀ * Q.strength i) →
        ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, energyDensity
          N.isFrame (fun x => N.vector (d x) x) (fun t => Q.strength i • v i t) (z i) p.1 p.2
              ∂(volume.prod (frameVolume N.frame)) ≤ C * Q.strength i)
    (h2 : ∀ E Q, F.FollowDisc A d ε₀ c₀ D₀ E q C₀ V u x y Q →
      ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (U : Filter ℕ) [U.NeBot], U ≤ map (φ ∘ ψ) atTop →
          ∀ {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
            {Λ : PathForm M →ₗ[ℝ] ℝ} {G : ℝ → M → Fin 3 → ℝ},
            (∀ᶠ i in U, ∀ p : ℝ × M, p.2 ∉ A → τ i p = (Q.shift s).form i p) →
            (∀ t, ∀ x ∉ A, G t x ⬝ᵥ G t x = 1) → TendsToCurrent N.frame G U τ Λ →
              ∃ O Y, N.IsPageCurrent δ₁ ℓ₁ O Y Λ)
    (h3 : ∀ v : ℝ → M → Fin 3 → ℝ, (∀ s, Continuous (v s)) →
      (∀ s x, v s x ∈ closedConvexHull ℝ (range fun t => (G t).field x)) →
      ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
      IsPositiveCurrent N.frame v Λ → N.IsPageCurrent δ₁ ℓ₁ O Y Λ →
      (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
        (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
        (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * (100 * D₀)) ≤ Λ (X, 0)) →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
        |Λ (fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0)| ≤ δ₂)
    (hρ : 4 * π * δ₂ + 12 * e < ρ) : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      let t₀ := Real.log r ^ 2
      let v t := AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ t₀ (-t)) s
      ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
        (z : ℝ → MonopoleFloer.Field M),
        IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
        (∃ l l', l.label = y ∧ l'.label = x ∧ l.degree ≤ l'.degree + 1 ∧
          (∀ᶠ t in atBot, z t ∈ F.gradedSet d ε₀ r c₀ E q l) ∧
          ∀ᶠ t in atTop, z t ∈ F.gradedSet d ε₀ r c₀ E q l') →
        (∃ σ, ∀ τ, (discMeans C₀ u τ, F.pageMeans hf (fun x => ∑ k, d x k • f k x)
          fun t => z (t + (σ + τ))) ∈ V) →
        ∀ (A' : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
          (∀ t, IsVacuumData N.isFrame (fun x => N.vector (d x) x) (v t) (A' t) (τ t)) →
          s * |∫ t, ∫ y, deriv (fun t => stoppedForm f G G₁ G₂ t₀ (-t) y) t ⬝ᵥ
            (starCurvature hf (fun x => ∑ k, d x k • f k x) (z t).1 y - A' t y)
              ∂frameVolume f| ≤ ρ := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  have hfG (k : Fin 3) (x : M) : f k x = -G₁.frame k x := by rw [hfN, hfr]
  have hopp : AreOpposite f N.frame (fun x => ∑ k, d x k • f k x) (fun x => N.vector (d x) x) 0 0 :=
    ⟨funext fun k => funext fun x => by rw [hfN, neg_neg], funext fun x => by
      simp [ExactField.vector, hfN], fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  have hdir := ExactField.direction_eq (G := N.toExactField) hd1
  have hfA (x : M) (hx : x ∉ A) : F.field x ⬝ᵥ F.field x = 1 ∧ ∀ s, (G s).field x = F.field x := by
    obtain ⟨h1, h2⟩ := N.field_eq_of_notMem hA hB hx
    exact ⟨h2, fun s => ((h.eventually_field_eq_of_notMem hμ hx).self_of_nhds s).trans h1⟩
  by_contra hcon
  obtain ⟨r, s, s₀, hr, hr', hs₀, hbad⟩ := exists_tendsto_of_frequently
    ((not_eventually.1 hcon).mono fun r hr => by simpa only [not_forall, exists_prop] using hr)
  simp only [not_le] at hbad
  choose hs E z hz hzE hl hσ A' τ hA' hbad using hbad
  choose σ hσ using hσ
  -- the fields
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ → M → Fin 3 → ℝ, ∀ n t, v n t =
    AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (s n) :=
      ⟨_, fun _ _ => rfl⟩
  simp only [← hv] at hz hA'
  obtain ⟨κ', hκ'⟩ := hG.exists_isMotion_lineMap hfG hA fun x => h.eq_of_notMem hG hB
  have hmot (n : ℕ) : F.IsMotion A f κ' fun t => v n (-t) := by
    simp only [hv]
    exact hκ' _ (sq_nonneg _) _ (hs n)
  obtain ⟨D, hD⟩ := hG.exists_derivSize_lineMap_le 3
  have hmean (n : ℕ) : IsMeanField N.frame D G (v n) := by
    rw [funext (hv n)]
    obtain ⟨h1, h2⟩ := hD (Real.log (r n) ^ 2) (s n) (hs n)
    exact ⟨h1, hfr ▸ h2, fun t x => hG.lineMap_mem convex_closedConvexHull isClosed_closedConvexHull
      (fun s => subset_closedConvexHull (mem_range_self s)) (sq_nonneg _) (hs n) t, h.frame_eq⟩
  obtain ⟨E', Q, hQ, hQr, hQz⟩ := PlugField.exists_followDisc hd hd1 hf hmot hr hr' hz hzE hl hσ
  -- the lines read backwards
  obtain ⟨w, hwz⟩ : ∃ w : ℕ → ℝ → MonopoleFloer.Field M, ∀ n, w n = reverseField (z n) :=
    ⟨_, fun _ => rfl⟩
  have hw (n : ℕ) : IsFlowOn N.isFrame (fun x => N.vector (d x) x)
      (fun t _ => (r n • v n t, 0)) univ (w n) := by
    rw [hwz]
    simpa only [neg_neg] using isFlowOn_reverseField (he' := N.isFrame) hopp (hz n)
  have hwE (n : ℕ) (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (w n) t) ^ 2 ≤ D₀ * r n := by
    rw [hwz, integral_timeDeriv_reverseField (he := hf) hopp]
    exact hzE n _ _ (neg_le_neg hab)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, energyDensity
      N.isFrame (fun x => N.vector (d x) x) (fun t => r n • v n t) (w n) p.1 p.2
        ∂(volume.prod (frameVolume N.frame)) ≤ C * r n := by
    have h4 := h1 E' Q hQ D v hmean w fun n => -σ n
    rw [hQr] at h4
    exact h4 (fun n => by simp only [hQz, hwz, sub_eq_add_neg]) hw hwE
  have hL := hG.isLargeSequence_lineMap hfr hr' hs hs₀ hv hw hC
  choose τ' hτ' using fun n => exists_isZeroForm (hdir.symm ▸ hd) (fun x => by rw [hdir, hd1])
    ((hL.smooth n).const_smul (r n)) (hw n).1
  -- the limit current
  obtain ⟨ψ, hψ, h4⟩ := h2 E' Q hQ σ id strictMono_id
  obtain ⟨U, hU1⟩ := Ultrafilter.exists_le (map (id ∘ ψ) atTop)
  have hU : (U : Filter ℕ) ≤ atTop := hU1.trans hψ.tendsto_atTop
  obtain ⟨Λ, hΛ, hΛ'⟩ := hL.exists_isPositiveCurrent (hdir.symm ▸ hd)
    (fun x => by rw [hdir, hd1]) hτ' U hU
  have hform : ∀ᶠ n in (U : Filter ℕ), ∀ p : ℝ × M, p.2 ∉ A → τ' n p = (Q.shift σ).form n p := by
    filter_upwards [hU (hr'.eventually_gt_atTop 0)] with n hn p hp
    have h6 := (Q.shift σ).isWindingForm n
    have h7 : (Q.shift σ).path n = scaledPath (r n) (w n) := by
      funext t
      change Q.path n (t + σ n) = _
      rw [hQz, hwz, scaledPath, scaledPath, add_sub_cancel_right]
    rw [h7, show (Q.shift σ).field n = F.toExactField from hQ.field_eq n] at h6
    refine IsSameOn.eq_of_isZeroForm (v := F.field) (U := Aᶜ) ⟨hA.isOpen_compl, fun x hx k =>
      N.frame_eq x hx k, fun x _ => ?_, fun _ _ => rfl⟩ (hdir.symm ▸ hd)
        (fun x => by rw [hdir, hd1]) F.contMDiff (fun x hx => (hfA x hx).1) (fun t x hx => ?_)
          hn (hτ' n) h6 hp
    · rw [hdir]
      exact (congrFun hQ.direction_eq x).symm.trans (congrFun (ExactField.direction_eq
        (G := F.toExactField) Q.direction_self) x).symm
    · have h8 := hmot n |>.eq_field (-t) x hx
      rwa [neg_neg] at h8
  have hlim : IsSmoothFunctionFamily fun t => AffineMap.lineMap G₂.field (G t).field s₀ :=
    hL.smooth_limit
  have hmem (t : ℝ) (x : M) : AffineMap.lineMap G₂.field (G t).field s₀ x ∈
      closedConvexHull ℝ (range fun t => (G t).field x) :=
    isClosed_closedConvexHull.mem_of_tendsto (hL.tendsto_field t x)
      (.of_forall fun n => (hmean n).mem_closedConvexHull t x)
  obtain ⟨O, Y, hY⟩ := h4 U hU1 hform (fun t x hx => by
    have h5 : AffineMap.lineMap G₂.field (G t).field s₀ x = F.field x :=
      closedConvexHull_min (range_subset_iff.2 (hfA x hx).2) (convex_singleton _)
        isClosed_singleton (hmem t x)
    rw [h5, (hfA x hx).1]) hΛ
  have hΛδ := h3 _ (fun s => (hlim.comp (contMDiff_const.prodMk contMDiff_id)).continuous) hmem
    O Y Λ hΛ' hY fun C X hC hX h6 h7 => hL.neg_le_apply (hdir.symm ▸ hd)
      (fun x => by rw [hdir, hd1]) hτ' hU hΛ hC
        (fun R => .of_forall fun n => setIntegral_velocity_le N.isFrame (hw n).1 (hwE n) _ _)
          hX h6 h7
  -- the fluxes
  obtain ⟨n, hn⟩ := (h.eventually_abs_integral_vacuum_le hG hκ₁ hK₁ (hdir.symm ▸ hd)
    (fun x => by rw [hdir, hd1]) hs hs₀ hv hL hwE hC hτ' hU hΛ (W := fun n t => A' n (-t))
      (σ := fun n t => τ n (-t)) (fun n t => by simpa only [neg_neg] using hA' n (-t)) hΛδ he hGe
        hρ).exists
  refine (hbad n).not_ge (le_trans (le_of_eq ?_) hn)
  rw [hwz]
  exact congrArg (s n * |·|) (integral_deriv_stoppedForm_reverseField hopp hf N.isFrame G hfr G₂ _
    (z n) (A' n)).symm

end

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines that follow discs**, for a guided field or a field between it and the still field at
late times: the flux of their curvature through the velocity of the one-forms is nearly that of the
vacua. -/
theorem exists_forall_abs_integral_vacuum_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {I : Type*} [Finite I] {x y : I → J × ℕ}
    {u : I → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : ∀ i, IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q (x i).1)
      (q (y i).1) (u i))
    (hJ : ∀ i, IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) (u i))
    (hn : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u i, hu i⟩) (((y i).2 : ℤ) - (x i).2))
    {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (C₀ : PageFunction c → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n l H _ _} η N =>
        ∀ (u₀ : ℂ → SymmetricProductSpace S g) (v : (y : M) → TangentSpace (𝓡 3) y)
          (G : Fin 2 → ExactField o) (x₀ : SymmetricProductSpace S g) (k₀ k₁ m : ℕ) (δ' η' : ℝ)
          {σ₀ : Option ℂ} (R : N.RigidSurface (K l H.stretch H.radius) κ ℓ C₁ η u₀ v (G 0) (G 1) x₀
            k₀ k₁ m δ' η' σ₀) (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
            (∀ k x, f k x = -N.frame k x) → ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
          let t₀ := Real.log r ^ 2
          let v t := AffineMap.lineMap (G 1).field (stoppedField R.field (G 0) (G 1) t₀ (-t)) s
          ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (z : ℝ → MonopoleFloer.Field M) (i : I),
            IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
            (∃ l l', l.label = y i ∧ l'.label = x i ∧ l.degree ≤ l'.degree + 1 ∧
              (∀ᶠ t in atBot, z t ∈ (F n).gradedSet d ε₀ r c₀ E q l) ∧
              ∀ᶠ t in atTop, z t ∈ (F n).gradedSet d ε₀ r c₀ E q l') →
            (∃ σ, ∀ τ, (discMeans C₀ (u i) τ, (F n).pageMeans hf (fun x => ∑ k, d x k • f k x)
              fun t => z (t + (σ + τ))) ∈ V) →
            ∀ (A' : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
              (∀ t, IsVacuumData N.isFrame (fun x => N.vector (d x) x) (v t) (A' t) (τ t)) →
              s * |∫ t, ∫ y, deriv (fun t => stoppedForm f R.field (G 0) (G 1) t₀ (-t) y) t ⬝ᵥ
                (starCurvature hf (fun x => ∑ k, d x k • f k x) (z t).1 y - A' t y)
                  ∂frameVolume f| ≤ ρ := by
  obtain ⟨δ₁, hcur, hδ₁⟩ := ((eventually_all.2 fun i => eventually_exists_isPageCurrent hD hF hw hA
    hd hd1 hqT hshort (hu i) (hJ i) (hn i) C₀).and (Ioo_mem_nhdsGT hA.pos)).exists
  choose e₁ he₁ ℓ₁ hℓ₁ hcur using hcur
  choose e₂ he₂ hen using fun i => exists_forall_integral_energyDensity_le hD hF hw hA hd hd1 hqT
    ht hpos hshort (hu i) (hJ i) C₀
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun i => ((eventually_le_nhds (he₁ i)).and
    (eventually_le_nhds (he₂ i))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨ℓ', hℓ', hℓ0⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hℓ₁ i)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  refine ⟨e, he0, fun ε₀ h0 hfine c₀ D₀ hc => ?_⟩
  choose V₁ hV₁ hcur using fun i => hcur i ε₀ (h0.trans_le (he i).1) hfine c₀ D₀ hc
  choose V₂ hV₂ hen using fun i => hen i ε₀ (h0.trans_le (he i).2) hfine c₀ D₀ hc
  have hflux : HoldsForFineFields F w A P ν ε δ fun {n l H μ B} η N => 0 < μ ∧ H.radius 0 < B ∧
      (∀ i E Q, (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ (V₁ i) (u i) (x i) (y i) Q →
        ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ (U : Filter ℕ) [U.NeBot], U ≤ map (φ ∘ ψ) atTop →
            ∀ {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
              {Λ : PathForm M →ₗ[ℝ] ℝ} {G : ℝ → M → Fin 3 → ℝ},
              (∀ᶠ i in U, ∀ p : ℝ × M, p.2 ∉ A n → τ i p = (Q.shift s).form i p) →
              (∀ t, ∀ x ∉ A n, G t x ⬝ᵥ G t x = 1) → TendsToCurrent N.frame G U τ Λ →
                ∃ O Y, N.IsPageCurrent δ₁ ℓ' O Y Λ) ∧
      ∀ (u₀ : ℂ → SymmetricProductSpace S g) (G : ℝ → ExactField o)
        (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (W : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) (ℓ'' : ℝ),
        N.IsGuided (K l H.stretch H.radius) κ ℓ'' η u₀ G ξ W →
        ∀ v : ℝ → M → Fin 3 → ℝ, (∀ s, Continuous (v s)) →
          (∀ s x, v s x ∈ closedConvexHull ℝ (range fun t => (G t).field x)) →
        let X s x := deriv (fun s => formField N.frame (G s).form x) s
        IsSmoothFunctionFamily X →
        (∀ s x, ‖X s x‖ ≤ K l H.stretch H.radius * μ * Real.exp (-κ * |s|)) →
        ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
          IsPositiveCurrent N.frame v Λ → N.IsPageCurrent δ₁ ℓ' O Y Λ →
          (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
            (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
            (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * (100 * D₀)) ≤ Λ (X, 0)) →
          ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
            |Λ (fun s x => χ s • X s x, 0)| ≤ ρ / 32 := by
    refine .of_isFlat ⟨0, 3, 1, one_pos, fun l d H a₀ a₁ b₁ _ hl _ _ _ => ?_⟩
    filter_upwards [eventually_all.2 hcur, hA.tendsto_right.eventually_le_const hδ₁.1,
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n h1 h2 h3
    refine .of_forall fun α H' _ _ => ?_
    filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1), eventually_gt_atTop (H'.radius 0)]
      with B hB hB0
    have h4 (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ₁) (ht : t ∈ Ioo (-ℓ') 0) :
        (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε n + t)) ∈ (F n).page.source := by
      have h4 := hA.pos_left n
      refine PlugField.mem_page_source_of_mem_Ioo (fun h => hA.notMem j z (hz.trans hδ₁.2)
        ⟨0, by simp, h.symm⟩) ?_
      rcases j with j | j <;> constructor <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;>
        linarith [ht.1, ht.2, hℓ0.2]
    obtain ⟨η₁, hη₁, h5⟩ := AlignedField.exists_abs_apply_le (F := F n) (A := A n) (H := H') hw
      (by linarith) ⟨hA.pos_right n, h2⟩ (fun j => (hA.isSqueeze j).mono hδ₁.2.le) hB hℓ0.1 hκ
        (show 0 < ρ / 32 by positivity) h4 (K d H'.stretch H'.radius) (100 * D₀)
    filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
    filter_upwards [h5 η hη, self_mem_nhdsWithin] with μ hμ hμ0 N _
    refine ⟨hμ0, hB0, fun i E Q hQ s φ hφ => ?_, fun _ _ _ _ _ h => hμ N _ _ _ _ _ h⟩
    obtain ⟨ψ, hψ, h5⟩ := h1 i E Q hQ s φ hφ
    exact ⟨ψ, hψ, fun U _ hU τ Λ G h6 h7 h8 => h5 U hU N h6 h7 h8 ℓ' ⟨hℓ0.1, hℓ' i⟩⟩
  have hV (i : I) : ⋂ i, V₁ i ∩ V₂ i ⊆ V₁ i ∩ V₂ i := iInter_subset _ i
  refine ⟨⋂ i, V₁ i ∩ V₂ i, iInter_mem.2 fun i => inter_mem (hV₁ i) (hV₂ i), ((hflux.and
    ((hA.holds_runsForward hF hD hw hshort).and (.finite_forall hen))).and
      (hA.holds_lintegral_norm_sq_deriv_le hw hκ hℓ C₁ (e := ENNReal.ofReal (ρ / 32))
        (by simpa using hρ))).mono fun {n l H μ B} η N _ ⟨⟨⟨hμ, hB, h1, h2⟩, hrun, h3⟩, h4⟩ => ?_⟩
  intro u₀ v G x₀ k₀ k₁ m δ' η' σ₀ R f hf hfN
  obtain ⟨C', hC'⟩ := hrun R.isGuided R.isMovingField
  have hX : IsSmoothFunctionFamily fun s => formField N.frame (R.field s).form := by
    have h4 := R.isMovingField.contMDiff_form
    rwa [← R.isMovingField.frame_eq 0, R.isGuided.frame_eq] at h4
  have hall (i : I) := R.isGuided.eventually_abs_vacuum_le (hA.isClosed n) hμ hB
    R.isMovingField hκ R.norm_deriv_le (e := ρ / 32) (by positivity) (h4 _ _ _ _ _ _ _ _ _ _ _ _ R)
    hd hd1 hf hfN
    (fun E Q hQ D v hv z s => h3 i N.isFrame hC' (ExactField.direction_eq hd1) _ _ (hn i) E Q
      (hQ.mono ((hV i).trans inter_subset_right)) z s v D hv)
    (fun E Q hQ => h1 i E Q (hQ.mono ((hV i).trans inter_subset_left)))
    (fun v hv hvG => h2 _ _ _ _ _ R.isGuided v hv hvG hX.deriv R.norm_deriv_le) (ρ := ρ)
      (by nlinarith [Real.pi_lt_four])
  filter_upwards [eventually_all.2 hall] with r hr s hs t₀ v E z i
  exact hr i s hs E z

end SeibergWitten.HeegaardPlug
