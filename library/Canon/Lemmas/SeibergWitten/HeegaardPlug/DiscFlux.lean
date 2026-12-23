/-
The fluxes of the curvatures of lines that follow a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurrents
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripFlux
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.StaticZeroForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormExists
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# The fluxes of lines that follow a disc

A rigid surface gives a moving field that follows a holomorphic disc. We consider solutions for
large multiples of it that follow a disc, too, perhaps another one or at other times. The fluxes of
their curvatures through the velocity of the one-forms of the field are nearly the same for all such
solutions.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_abs_curvatureFlux_sub_le`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface SymmetricProductSpace Topology Uniformity
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- What holds for arbitrarily large numbers `r` and some `θ` in the unit interval holds along a
sequence where `θ` converges. -/
private theorem exists_tendsto_of_frequently {p : ℝ → ℝ → Prop}
    (h : ∃ᶠ r in atTop, ∃ θ ∈ Icc (0 : ℝ) 1, p r θ) : ∃ (r θ : ℕ → ℝ), ∃ θ₀ ∈ Icc (0 : ℝ) 1,
      StrictMono r ∧ Tendsto r atTop atTop ∧ Tendsto θ atTop (𝓝 θ₀) ∧
        ∀ n, θ n ∈ Icc (0 : ℝ) 1 ∧ p (r n) (θ n) := by
  obtain ⟨r, hr, hr', h⟩ := exists_strictMono_of_frequently h
  choose θ hθ hp using h
  obtain ⟨θ₀, hθ₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hθ
  exact ⟨r ∘ φ, θ ∘ φ, θ₀, hθ₀, hr.comp hφ, hr'.comp hφ.tendsto_atTop, hlim, fun n =>
    ⟨hθ _, hp _⟩⟩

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

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Off the small set the early field of a moving field is that of the plug. -/
theorem AlignedField.IsGuided.form_eq_of_notMem (h : N.IsGuided K κ ℓ η u₀ G ξ W)
    (hG : IsMovingField G A G₁ G₂) (hB : H.radius 0 < B) {x : M} (hx : x ∉ A) :
    G₁.form x = F.form x ∧ ∀ k, G₁.frame k x = F.frame k x := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  refine ⟨?_, fun k => (congrFun (congrFun hfr k) x).trans (N.frame_eq x hx k)⟩
  rw [← hG.form_eq 0 x hx, h.form_eq 0 x fun j p hp ht hpx => hx (hpx ▸
    N.line_mem j p (h.mem_lineDomain j p hp.1 hp.2.le) hp.1.1), N.form_eq]
  rintro j ⟨p, hp, rfl⟩
  exact hx (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
    closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))

/-- **The fluxes of lines that follow two discs**, for one guided field. This may be mixed with its
early end. -/
private theorem AlignedField.IsGuided.eventually_abs_curvatureFlux_sub_le (hA : IsClosed A)
    (hμ : 0 < μ) (hB : H.radius 0 < B) (h : N.IsGuided K κ ℓ η u₀ G ξ W)
    (hG : IsMovingField G A G₁ G₂) {B' : Set M} (hrun : N.RunsForward N.frame B' G) {K₁ κ₁ : ℝ}
    (hκ₁ : 0 < κ₁)
    (hK₁ : ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤ K₁ * Real.exp (-κ₁ * |s|))
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfN : ∀ k x, f k x = -N.frame k x) {x y : Fin 2 → J × ℕ}
    {u : Fin 2 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {C₀ : PageFunction c → ℝ}
    {ε₀ c₀ D₀ δ₁ ℓ₁ δ₂ ρ : ℝ}
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    (h1 : ∀ j E Q, F.FollowDisc A d ε₀ c₀ D₀ E q C₀ V (u j) (x j) (y j) Q →
      ∀ (D : ℝ) (v : ℕ → ℝ → M → Fin 3 → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field M) (s : ℕ → ℝ),
        (∀ i, IsMeanField N.frame D G (v i)) →
        (∀ i, Q.path i = scaledPath (Q.strength i) fun t => z i (t + s i)) →
        (∀ i, IsFlowOn N.isFrame (fun x => N.vector (d x) x)
          (fun t _ => (Q.strength i • v i t, 0)) univ (z i)) →
        (∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤
          D₀ * Q.strength i) →
        ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, MovingPath.energyDensity
          N.isFrame (fun x => N.vector (d x) x) (fun t => Q.strength i • v i t) (z i) p.1 p.2
            ∂(volume.prod (frameVolume N.frame)) ≤ C * Q.strength i)
    (h2 : ∀ j E Q, F.FollowDisc A d ε₀ c₀ D₀ E q C₀ V (u j) (x j) (y j) Q →
      ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (U : Filter ℕ) [U.NeBot], U ≤ map (φ ∘ ψ) atTop →
          ∀ {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
            {Λ : PathForm M →ₗ[ℝ] ℝ} {G : ℝ → M → Fin 3 → ℝ},
            (∀ᶠ i in U, ∀ p : ℝ × M, p.2 ∉ A → τ i p = (Q.shift s).form i p) →
            (∀ t, ∀ x ∉ A, G t x ⬝ᵥ G t x = 1) → TendsToCurrent N.frame G U τ Λ →
              ∃ O Y, N.IsPageCurrent δ₁ ℓ₁ O Y Λ)
    (h3 : ∀ v : ℝ → M → Fin 3 → ℝ, (∀ t, Continuous (v t)) →
      (∀ t x, v t x ∈ closedConvexHull ℝ (range fun s => (G s).field x)) →
      ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
      IsPositiveCurrent N.frame v Λ → N.IsPageCurrent δ₁ ℓ₁ O Y Λ →
      (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
        (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
        (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * (100 * D₀)) ≤ Λ (X, 0)) →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
        |Λ (fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0)| ≤ δ₂)
    (hρ : 4 * π * (2 * δ₂) < ρ) : ∀ᶠ r in atTop,
      let t₀ := Real.log r ^ 2
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
        (z : Fin 2 → ℝ → MonopoleFloer.Field M), (∀ k,
        IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ =>
          (r • ((1 - θ) • stoppedField G G₁ G₂ t₀ (-t) + θ • G₁.field), 0)) univ (z k) ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z k) t) ^ 2 ≤ D₀ * r) ∧
        (∃ l l', l.label = y k ∧ l'.label = x k ∧ l.degree ≤ l'.degree + 1 ∧
          (∀ᶠ t in atBot, z k t ∈ F.gradedSet d ε₀ r c₀ E q l) ∧
          ∀ᶠ t in atTop, z k t ∈ F.gradedSet d ε₀ r c₀ E q l') ∧
        ∃ σ, ∀ τ, (discMeans C₀ (u k) τ, F.pageMeans hf (fun x => ∑ k, d x k • f k x)
          fun t => z k (t + (σ + τ))) ∈ V) →
      let α t x := deriv (fun t => stoppedForm f G G₁ G₂ t₀ (-t) x) t
      |curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 0) -
        curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 1)| ≤ ρ := by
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
  simp only [not_eventually, not_forall, not_le, exists_prop] at hcon
  obtain ⟨r, θ, θ₀, hθ₀, hr, hr', hlim, hbad⟩ := exists_tendsto_of_frequently hcon
  choose hθ E z hz hρz using hbad
  choose σ hσ using fun n j => (hz n j).2.2.2
  -- the fields
  obtain ⟨D, hD⟩ := hG.exists_isMeanField (h.frame_eq 0)
  obtain ⟨D', hD₀, hD₁⟩ := hG.exists_isMeanField_self (h.frame_eq 0)
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ → M → Fin 3 → ℝ, ∀ n t,
    v n t = (1 - θ n) • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t + θ n • G₁.field :=
      ⟨_, fun _ _ => rfl⟩
  have hvG (n : ℕ) : IsMeanField N.frame (D + D') G (v n) := by
    rw [funext (hv n)]
    exact (hD _ (sq_nonneg _)).mix N.isFrame hD₁ (hθ n)
  have hv₀ := hD₀.mix N.isFrame hD₁ hθ₀
  obtain ⟨_, hκ⟩ := hG.exists_isMotion (F₀ := F) hfG hA fun x => h.form_eq_of_notMem hG hB
  have hmot (n : ℕ) : F.IsMotion A f (D + D') fun t => v n (-t) := by
    obtain ⟨S, hS⟩ := (hκ _ (sq_nonneg (Real.log (r n)))).exists_eq
    rw [funext₂ hfN]
    exact hrun.isMotion hA hB (by simpa using hvG n) ⟨S, fun t => by rw [hv, hv, hS]⟩
  choose E' Q hQ hQr hQz using fun j => F.exists_followDisc hd hd1 hf hmot hr hr'
    (fun n => by simpa only [hv] using (hz n j).1) (fun n => (hz n j).2.1)
    (fun n => (hz n j).2.2.1) (σ := fun n => σ n j) fun n => hσ n j
  -- the lines read backwards
  obtain ⟨w, hwz⟩ : ∃ w : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M,
    ∀ j n, w j n = reverseField (z n j) := ⟨_, fun _ _ => rfl⟩
  have hw (j : Fin 2) (n : ℕ) : IsFlowOn N.isFrame (fun x => N.vector (d x) x)
      (fun t _ => (r n • v n t, 0)) univ (w j n) := by
    simp only [hwz, hv]
    simpa only [neg_neg] using isFlowOn_reverseField (he' := N.isFrame) hopp (hz n j).1
  have hwE (j : Fin 2) (n : ℕ) (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (w j n) t) ^ 2 ≤ D₀ * r n := by
    rw [hwz, integral_timeDeriv_reverseField (he := hf) hopp]
    exact (hz n j).2.1 _ _ (neg_le_neg hab)
  have hE (j : Fin 2) : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, energyDensity
      N.isFrame (fun x => N.vector (d x) x) (fun t => r n • v n t) (w j n) p.1 p.2
        ∂(volume.prod (frameVolume N.frame)) ≤ C * r n := by
    have h4 := h1 j (E' j) (Q j) (hQ j) _ v (w j) (fun n => -σ n j) hvG
    rw [hQr] at h4
    exact h4 (fun n => by simp only [hQz, hwz, sub_eq_add_neg]) (hw j) (hwE j)
  choose C hC using hE
  have hL (j : Fin 2) : IsLargeSequence N.isFrame (fun x => N.vector (d x) x) v
      (fun t => (1 - θ₀) • (G t).field + θ₀ • G₁.field) r (w j) := by
    refine ⟨hr', fun n => (hvG n).isSmoothFunctionFamily, hv₀.isSmoothFunctionFamily, hw j,
      fun t x => ?_, ⟨max D D' + D', fun t x => ((derivSize_mono (by norm_num) _ _ _).trans
        (hv₀.derivSize_le t x)).trans (add_le_add_left (le_max_right _ _) _), fun s =>
          .of_forall fun n t _ x => ((hvG n).derivSize_le t x).trans
            (add_le_add_left (le_max_left _ _) _)⟩, ⟨C j, fun s => (hC j).mono fun n hn => hn s⟩⟩
    simp only [hv]
    refine ((hlim.const_sub 1).smul ?_).add (hlim.smul_const _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop).comp
      hr').eventually_ge_atTop |t|] with n hn
    simp only [Function.comp_apply] at hn
    rw [stoppedField, Real.smoothTransition.zero_of_nonpos (by linarith [neg_le_abs t]),
      Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self t])]
    simp
  choose τ hτ using fun j n => exists_isZeroForm (hdir.symm ▸ hd) (fun x => by rw [hdir, hd1])
    (((hL j).smooth n).const_smul (r n)) (hw j n).1
  -- the limit currents
  obtain ⟨ψ₀, hψ₀, h4⟩ := h2 0 (E' 0) (Q 0) (hQ 0) (fun n => σ n 0) id strictMono_id
  obtain ⟨ψ₁, hψ₁, h5⟩ := h2 1 (E' 1) (Q 1) (hQ 1) (fun n => σ n 1) ψ₀ hψ₀
  obtain ⟨U, hU1⟩ := Ultrafilter.exists_le (map (ψ₀ ∘ ψ₁) atTop)
  have hU0 : (U : Filter ℕ) ≤ map (id ∘ ψ₀) atTop := hU1.trans (by
    rw [← Filter.map_map]
    exact map_mono hψ₁.tendsto_atTop)
  have hU : (U : Filter ℕ) ≤ atTop := hU1.trans (hψ₀.comp hψ₁).tendsto_atTop
  choose Λ hΛ hΛ' using fun j => (hL j).exists_isPositiveCurrent (hdir.symm ▸ hd)
    (fun x => by rw [hdir, hd1]) (hτ j) U hU
  have hform (j : Fin 2) : ∀ᶠ n in (U : Filter ℕ), ∀ p : ℝ × M, p.2 ∉ A →
      τ j n p = ((Q j).shift fun n => σ n j).form n p := by
    filter_upwards [hU (hr'.eventually_gt_atTop 0)] with n hn p hp
    have h6 := ((Q j).shift fun n => σ n j).isWindingForm n
    have h7 : ((Q j).shift fun n => σ n j).path n = scaledPath (r n) (w j n) := by
      funext t
      change (Q j).path n (t + σ n j) = _
      rw [hQz, hwz, scaledPath, scaledPath, add_sub_cancel_right]
    rw [h7, show ((Q j).shift fun n => σ n j).field n = F.toExactField from (hQ j).field_eq n] at h6
    refine IsSameOn.eq_of_isZeroForm (v := F.field) (U := Aᶜ) ⟨hA.isOpen_compl, fun x hx k =>
      N.frame_eq x hx k, fun x _ => ?_, fun _ _ => rfl⟩ (hdir.symm ▸ hd)
        (fun x => by rw [hdir, hd1]) F.contMDiff (fun x hx => (hfA x hx).1) (fun t x hx =>
          (hvG n).eq_of_forall (hfA x hx).2 t) hn (hτ j n) h6 hp
    rw [hdir]
    exact (congrFun (hQ j).direction_eq x).symm.trans (congrFun (ExactField.direction_eq
      (G := F.toExactField) (Q j).direction_self) x).symm
  have hpage (j : Fin 2) : ∃ O Y, N.IsPageCurrent δ₁ ℓ₁ O Y (Λ j) := by
    have h6 (t : ℝ) (x : M) (hx : x ∉ A) : let v := ((1 - θ₀) • (G t).field + θ₀ • G₁.field) x
        v ⬝ᵥ v = 1 := by
      intro v
      rw [show v = F.field x from hv₀.eq_of_forall (hfA x hx).2 t, (hfA x hx).1]
    fin_cases j
    exacts [h4 U hU0 (hform 0) h6 (hΛ 0), h5 U hU1 (hform 1) h6 (hΛ 1)]
  choose O Y hY using hpage
  have hΛδ (j : Fin 2) := h3 _ (fun t => (hv₀.isSmoothFunctionFamily.contMDiff t).continuous)
    hv₀.mem_closedConvexHull (O j) (Y j) (Λ j) (hΛ' j) (hY j) fun C X hC hX h6 h7 =>
      (hL j).neg_le_apply (hdir.symm ▸ hd) (fun x => by rw [hdir, hd1]) (hτ j) hU (hΛ j) hC
        (fun R => .of_forall fun n =>
          setIntegral_velocity_le N.isFrame (hw j n).1 (hwE j n) _ _) hX h6 h7
  -- the fluxes
  obtain ⟨n, hn⟩ := (h.eventually_abs_integral_le hG hκ₁ hK₁ hfN (hdir.symm ▸ hd)
    (fun x => by rw [hdir, hd1]) hvG hL hwE (fun j => ⟨C j, hC j⟩) hτ hU hΛ hΛδ hρ).exists
  refine (hρz n).not_ge ?_
  rw [← curvatureFlux_reverseField (he := hf) (he' := N.isFrame) hopp,
    ← curvatureFlux_reverseField (he := hf) (he' := N.isFrame) hopp, ← hwz, ← hwz]
  have hα (t : ℝ) (x : M) :
      deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) (-t) x) (-t) =
        -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t x) t := by
    rw [deriv_comp_neg fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t x, neg_neg]
  have hα' : IsSmoothFunctionFamily fun t x =>
      -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t x) t :=
    ContMDiff.neg (hG.isSmoothFunctionFamily_stoppedForm hfG _).deriv
  simp only [hα]
  rw [curvatureFlux_sub (hdir.symm ▸ hd) hα' (R := Real.log (r n) ^ 2 + 1) (fun t ht =>
    funext fun x => ?_) (hw 0 n).1 (hw 1 n).1]
  · exact hn
  · rw [deriv_stoppedForm_of_lt f G G₁ G₂ (sq_nonneg _) ht, neg_zero]
    rfl

end

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines that follow discs** have nearly the same flux of the curvature through the velocity of
the one-forms, also if the field is mixed with its late end, with the coefficient `θ`. -/
theorem exists_forall_abs_curvatureFlux_sub_le_of_mixed (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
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
    (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ {κ : ℝ}, 0 < κ → ∀ (ℓ : ℝ) (C₁ : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {ρ : ℝ}, 0 < ρ →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n l H _ _} η N =>
        ∀ (u₀ : ℂ → SymmetricProductSpace S g) (v : (y : M) → TangentSpace (𝓡 3) y)
          (G : Fin 2 → ExactField o) (x₀ : SymmetricProductSpace S g) (k₀ k₁ m : ℕ) (δ' η' : ℝ)
          {σ₀ : Option ℂ} (R : N.RigidSurface (K l H.stretch H.radius) κ ℓ C₁ η u₀ v (G 0) (G 1) x₀
            k₀ k₁ m δ' η' σ₀) (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
            (∀ k x, f k x = -N.frame k x) → ∀ᶠ r in atTop,
          let t₀ := Real.log r ^ 2
          ∀ θ ∈ Icc (0 : ℝ) 1,
          ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (z : Fin 2 → ℝ → MonopoleFloer.Field M), (∀ k,
            IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • ((1 - θ) •
              stoppedField R.field (G 0) (G 1) t₀ (-t) + θ • (G 0).field), 0)) univ (z k) ∧
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z k) t) ^ 2 ≤ D₀ * r) ∧
            ∃ i, (∃ l l', l.label = y i ∧ l'.label = x i ∧ l.degree ≤ l'.degree + 1 ∧
                (∀ᶠ t in atBot, z k t ∈ (F n).gradedSet d ε₀ r c₀ E q l) ∧
                ∀ᶠ t in atTop, z k t ∈ (F n).gradedSet d ε₀ r c₀ E q l') ∧
              ∃ σ, ∀ τ, (discMeans C₀ (u i) τ, (F n).pageMeans hf (fun x => ∑ k, d x k • f k x)
                fun t => z k (t + (σ + τ))) ∈ V) →
          let α t x := (1 - θ) • deriv (fun t => stoppedForm f R.field (G 0) (G 1) t₀ (-t) x) t
          |curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 0) -
            curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 1)| ≤ ρ := by
  obtain ⟨δ₁, hcur, hδ₁⟩ := ((eventually_all.2 fun i => eventually_exists_isPageCurrent hD hF hw hA
    hd hd1 hqT hshort (hu i) (hJ i) (hn i) C₀).and (Ioo_mem_nhdsGT hA.pos)).exists
  choose e₁ he₁ ℓ₁ hℓ₁ hcur using hcur
  choose e₂ he₂ hen using fun i => exists_forall_integral_energyDensity_le hD hF hw hA hd hd1 hqT ht
    hpos hshort (hu i) (hJ i) C₀
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun i => ((eventually_le_nhds (he₁ i)).and
    (eventually_le_nhds (he₂ i))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨ℓ', hℓ', hℓ0⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hℓ₁ i)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  refine ⟨e, he0, fun ε₀ h0 hfine c₀ D₀ hc κ hκ ℓ C₁ K ρ hρ => ?_⟩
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
    refine ⟨hμ0, hB0, fun i E Q hQ s φ hφ => ?_, hμ N⟩
    obtain ⟨ψ, hψ, h5⟩ := h1 i E Q hQ s φ hφ
    exact ⟨ψ, hψ, fun U _ hU τ Λ G h6 h7 h8 => h5 U hU N h6 h7 h8 ℓ' ⟨hℓ0.1, hℓ' i⟩⟩
  have hV (i : I) : ⋂ i, V₁ i ∩ V₂ i ⊆ V₁ i ∩ V₂ i := iInter_subset _ i
  refine ⟨⋂ i, V₁ i ∩ V₂ i, iInter_mem.2 fun i => inter_mem (hV₁ i) (hV₂ i), ((hflux.and
    (hA.holds_runsForward hF hD hw hshort)).and (.finite_forall hen)).mono
      fun {n l H μ B} η N _ ⟨⟨⟨hμ, hB, h1, h2⟩, hrun⟩, h3⟩ => ?_⟩
  intro u₀ v G x₀ k₀ k₁ m δ' η' σ₀ R f hf hfN
  obtain ⟨C', hC'⟩ := hrun R.isGuided R.isMovingField
  have hX : IsSmoothFunctionFamily fun s => formField N.frame (R.field s).form := by
    have h4 := R.isMovingField.contMDiff_form
    rwa [← R.isMovingField.frame_eq 0, R.isGuided.frame_eq] at h4
  have hall (i : Fin 2 → I) := R.isGuided.eventually_abs_curvatureFlux_sub_le (hA.isClosed n) hμ hB
    R.isMovingField hC' hκ R.norm_deriv_le hd hd1 hf hfN (x := x ∘ i) (y := y ∘ i) (u := u ∘ i)
    (fun j E Q hQ D v z s => h3 (i j) N.isFrame hC' (ExactField.direction_eq hd1) _ _ (hn (i j)) E Q
      (hQ.mono ((hV _).trans inter_subset_right)) z s v D)
    (fun j E Q hQ => h1 (i j) E Q (hQ.mono ((hV _).trans inter_subset_left)))
    (fun v hv hv' => h2 _ _ _ _ _ R.isGuided v hv hv' hX.deriv R.norm_deriv_le) (ρ := ρ)
    (by nlinarith [Real.pi_lt_four])
  filter_upwards [eventually_all.2 hall] with r hr t₀ θ hθ E z hz
  choose i hi using fun k => (hz k).2.2
  have h4 := hr i θ hθ E z fun k => ⟨(hz k).1, (hz k).2.1, hi k⟩
  simp only [curvatureFlux, smul_dotProduct, smul_eq_mul, integral_const_mul, ← mul_sub, abs_mul]
    at h4 ⊢
  rw [abs_of_nonneg (sub_nonneg.2 hθ.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hθ.1])).trans h4

/-- **Lines that follow discs** have nearly the same flux of the curvature through the velocity of
the one-forms. -/
theorem exists_forall_abs_curvatureFlux_sub_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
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
    (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ {κ : ℝ}, 0 < κ → ∀ (ℓ : ℝ) (C₁ : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {ρ : ℝ}, 0 < ρ →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n l H _ _} η N =>
        ∀ (u₀ : ℂ → SymmetricProductSpace S g) (v : (y : M) → TangentSpace (𝓡 3) y)
          (G : Fin 2 → ExactField o) (x₀ : SymmetricProductSpace S g) (k₀ k₁ m : ℕ) (δ' η' : ℝ)
          {σ₀ : Option ℂ} (R : N.RigidSurface (K l H.stretch H.radius) κ ℓ C₁ η u₀ v (G 0) (G 1) x₀
            k₀ k₁ m δ' η' σ₀) (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
            (∀ k x, f k x = -N.frame k x) → ∀ᶠ r in atTop,
          let t₀ := Real.log r ^ 2
          ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (z : Fin 2 → ℝ → MonopoleFloer.Field M), (∀ k,
            IsFlowOn hf (fun x => ∑ k, d x k • f k x)
              (fun t _ => (r • stoppedField R.field (G 0) (G 1) t₀ (-t), 0)) univ (z k) ∧
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z k) t) ^ 2 ≤ D₀ * r) ∧
            ∃ i, (∃ l l', l.label = y i ∧ l'.label = x i ∧ l.degree ≤ l'.degree + 1 ∧
                (∀ᶠ t in atBot, z k t ∈ (F n).gradedSet d ε₀ r c₀ E q l) ∧
                ∀ᶠ t in atTop, z k t ∈ (F n).gradedSet d ε₀ r c₀ E q l') ∧
              ∃ σ, ∀ τ, (discMeans C₀ (u i) τ, (F n).pageMeans hf (fun x => ∑ k, d x k • f k x)
                fun t => z k (t + (σ + τ))) ∈ V) →
          let α t x := deriv (fun t => stoppedForm f R.field (G 0) (G 1) t₀ (-t) x) t
          |curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 0) -
            curvatureFlux hf (fun x => ∑ k, d x k • f k x) α (z 1)| ≤ ρ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_abs_curvatureFlux_sub_le_of_mixed hD hF hw hA hd hd1 hqT ht
    hpos hshort hu hJ hn C₀
  refine ⟨ε₁, hε₁, fun ε₀ h0 hfine c₀ D₀ hc κ hκ ℓ C₁ K ρ hρ => ?_⟩
  obtain ⟨V, hV, h1⟩ := h1 ε₀ h0 hfine c₀ D₀ hc hκ ℓ C₁ K hρ
  refine ⟨V, hV, h1.mono fun η N _ h => ?_⟩
  intro u₀ v G x₀ k₀ k₁ m δ' η' σ₀ R f hf hfN
  filter_upwards [h u₀ v G x₀ k₀ k₁ m δ' η' R f hf hfN] with r hr t₀ E z hz
  simpa using hr 0 (by simp) E z (by simpa using hz)

end SeibergWitten.HeegaardPlug
