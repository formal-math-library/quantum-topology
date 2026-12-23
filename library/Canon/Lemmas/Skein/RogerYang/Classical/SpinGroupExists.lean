/-
The existence of spin groups.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.DirectionTransferExists
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup
import Canon.Lemmas.Skein.RogerYang.Classical.SpinorExists
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Existence of spin groups

The matrices that keep a uniformisation and commute with a spinor field form a spin group.  Along
a loop the transport of the spinor is the element of the loop.  For a loop without curls, such as a
simple loop, the directions are homotopic to the chords, whose frame lift has trace at least `2` or
is `-1`; so the sign of the frames times the trace is at least `2` unless the loop bounds a disc.
A small circle around a puncture has the sign `-1`, so the element around a cusp is minus a shear.

## Main definitions

* `Skein.RogerYang.Classical.spinLifts`: the matrices commuting with a spinor field.

## Main statements

* `Skein.RogerYang.Classical.IsSpinor.eventually_isFrameLiftOn_secantDir`: the sign of a loop from
  the chords of a lift.
* `Skein.RogerYang.Classical.IsSpinor.two_le_trace_of_lift`: the signs along loops without curls.
* `Skein.RogerYang.Classical.IsSpinor.two_le_trace`: the signs along simple loops.
* `Skein.RogerYang.Classical.exists_isSpinGroup`: spin data exist for every metric of finite area.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A lifted vector moved by a matrix that keeps the uniformisation. -/
theorem smul_mem_tangentPoints {T : SL(2, ℝ)} (hT : ∀ w, p (T • w) = p w)
    {q : ℍ × PuncturedTangentBundle (𝓡 2) Sbar} (hq : q ∈ tangentPoints ι p) :
    (T • q.1, q.2) ∈ tangentPoints ι p :=
  (congrArg ι (hT q.1)).trans hq

/-- The matrices that keep `p` and commute with the spinor field `Ψ`. -/
def spinLifts (ι : S → Sbar) (p : ℍ → S)
    (Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)) : Subgroup SL(2, ℝ) where
  carrier := {T | (∀ w, p (T • w) = p w) ∧
    ∀ q ∈ tangentPoints ι p, Ψ (T • q.1, q.2) = T * Ψ q}
  one_mem' := ⟨fun w => by rw [one_smul], fun q _ => by rw [one_smul, one_mul]⟩
  mul_mem' := by
    rintro A B ⟨hA₁, hA₂⟩ ⟨hB₁, hB₂⟩
    refine ⟨fun w => by rw [mul_smul, hA₁, hB₁], fun q hq => ?_⟩
    have h := hA₂ (B • q.1, q.2) (smul_mem_tangentPoints hB₁ hq)
    rw [hB₂ q hq, ← mul_assoc] at h
    rw [mul_smul]
    exact h
  inv_mem' := by
    rintro A ⟨hA₁, hA₂⟩
    have h1 : ∀ w, p (A⁻¹ • w) = p w := fun w => by
      conv_rhs => rw [← smul_inv_smul A w, hA₁]
    refine ⟨h1, fun q hq => ?_⟩
    have h := hA₂ (A⁻¹ • q.1, q.2) (smul_mem_tangentPoints h1 hq)
    simp only [smul_inv_smul] at h
    rw [h, inv_mul_cancel_left]

namespace IsSpinor

variable {P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar} {a b : ℝ} {T U : SL(2, ℝ)}

/-- A spinor field follows the transport. -/
theorem apply_of_isTransport (hΨ : IsSpinor ι j N p D Ψ) (hab : a ≤ b)
    (hP : IsVectorPath ι p P a b) (hU : IsTransport j N D P a b U) : Ψ (P b) = U * Ψ (P a) := by
  obtain ⟨M, hM, rfl⟩ := hU
  exact hΨ.along P a b hab hP.1 hP.2 M hM

/-- Along a path closed by an element of the group the transport is that element. -/
theorem transport_eq_of_mem (hΨ : IsSpinor ι j N p D Ψ) (hab : a ≤ b)
    (hP : IsVectorPath ι p P a b) (hT : T ∈ spinLifts ι p Ψ) (hloop : P b = (T • (P a).1, (P a).2))
    (hU : IsTransport j N D P a b U) : U = T := by
  have h := hΨ.apply_of_isTransport hab hP hU
  rw [hloop, hT.2 _ (hP.2 (left_mem_Icc.2 hab))] at h
  exact (mul_right_cancel h).symm

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The opposite of the identity is not in the group. -/
theorem neg_one_notMem {q : ℍ × PuncturedTangentBundle (𝓡 2) Sbar}
    (hq : q ∈ tangentPoints ι p) : (-1 : SL(2, ℝ)) ∉ spinLifts ι p Ψ := fun h => by
  have h1 := h.2 q hq
  rw [Teichmuller.neg_smul_eq, one_smul] at h1
  have h2 : (1 : SL(2, ℝ)) * Ψ q = -1 * Ψ q := by simpa using h1
  have h3 := congrArg (fun M : SL(2, ℝ) => M 0 0) (mul_right_cancel h2)
  norm_num at h3

end IsSpinor

variable [TopologicalSpace S]

/-- A matrix that keeps `p` commutes with the spinor field up to sign. -/
theorem mem_or_neg_mem_spinLifts (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ)
    (hι : Continuous ι) (hp : Continuous p) {q₀ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar}
    (hq₀ : q₀ ∈ tangentPoints ι p) {T : SL(2, ℝ)} (hT : ∀ w, p (T • w) = p w) :
    T ∈ spinLifts ι p Ψ ∨ -T ∈ spinLifts ι p Ψ := by
  -- the relation spreads along paths
  have key : ∀ A : SL(2, ℝ), (∀ w, p (A • w) = p w) → Ψ (A • q₀.1, q₀.2) = A * Ψ q₀ →
      A ∈ spinLifts ι p Ψ := by
    intro A hA h₀
    refine ⟨hA, fun q hq => ?_⟩
    obtain ⟨U, P, hP, rfl, rfl, hU⟩ := exists_isJoined (j := j) (N := N) hD hι hp hq₀ hq
    let P' : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun t => (A • (P t).1, (P t).2)
    have hP' : IsVectorPath ι p P' 0 1 :=
      ⟨((continuous_const_smul A).comp_continuousOn (continuous_fst.comp_continuousOn hP.1)).prodMk
        (continuous_snd.comp_continuousOn hP.1),
        fun t ht => smul_mem_tangentPoints hA (hP.2 ht)⟩
    have hU' : IsTransport j N D P' 0 1 (A * U * A⁻¹) := by
      obtain ⟨M, hM, rfl⟩ := hU
      refine ⟨A * M * A⁻¹, hM.conj fun t ht => hD.carries A hA _ (hP.2 ht), ?_⟩
      rw [← mul_assoc A, ← signMatrix_mul_comm, mul_assoc, mul_assoc, ← mul_assoc A]
    have h1 := hΨ.apply_of_isTransport zero_le_one hP' hU'
    simp only [P', h₀] at h1
    rw [h1, hΨ.apply_of_isTransport zero_le_one hP hU]
    group
  have h1 := hΨ.carries _ (smul_mem_tangentPoints hT hq₀)
  have h2 := (hΨ.carries _ hq₀).mul (hD.carries T hT _ hq₀)
  rcases h1.eq_or_eq_neg h2 Complex.I_ne_zero with e | e
  · exact Or.inl (key T hT e)
  · refine Or.inr (key (-T) (fun w => by rw [Teichmuller.neg_smul_eq, hT]) ?_)
    rw [Teichmuller.neg_smul_eq, e, neg_mul]

/-- The group of a spinor field uniformises through `p`. -/
theorem isUniformization_spinLifts {Δ : Subgroup SL(2, ℝ)} (hΔ : IsUniformization Δ p)
    (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ) (hι : Continuous ι)
    {q₀ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar} (hq₀ : q₀ ∈ tangentPoints ι p) :
    IsUniformization (spinLifts ι p Ψ) p := by
  refine ⟨?_, hΔ.2.1, hΔ.2.2.1, fun z w => ⟨fun h => ?_, ?_⟩⟩
  · rw [discreteTopology_iff_isOpen_singleton_one]
    obtain ⟨W, hW, hIW, hinj⟩ := hΔ.2.2.1.isLocallyInjective UpperHalfPlane.I
    have h1 : ({1} : Set (spinLifts ι p Ψ)) =
        (fun T : spinLifts ι p Ψ => (T : SL(2, ℝ)) • UpperHalfPlane.I) ⁻¹' W := by
      ext T
      refine ⟨fun h => by rw [mem_singleton_iff.1 h]; simpa using hIW, fun h => ?_⟩
      rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hΔ.2.2.1 _ T.2.1 _
        (hinj h hIW (T.2.1 _)) with e | e
      · exact Subtype.ext e
      · exact absurd (e ▸ T.2) (IsSpinor.neg_one_notMem hq₀)
    rw [h1]
    exact hW.preimage (continuous_subtype_val.smul continuous_const)
  · obtain ⟨T, hT, rfl⟩ := (hΔ.2.2.2 z w).1 h
    rcases mem_or_neg_mem_spinLifts hD hΨ hι hΔ.2.1.continuous hq₀
      (fun u => hΔ.apply_smul hT u) with e | e
    · exact ⟨T, e, rfl⟩
    · exact ⟨-T, e, Teichmuller.neg_smul_eq T z⟩
  · rintro ⟨T, hT, rfl⟩
    exact (hT.1 z).symm

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- A shift of the parameter shifts the velocity. -/
theorem velocity_comp_add {γ : ℝ → Sbar} (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 2) γ) (a δ : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u => γ (a + u)) δ ∧
      (⟨γ (a + δ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => γ (a + u)) δ (1 : ℝ)⟩ :
        TangentBundle (𝓡 2) Sbar) = ⟨γ (a + δ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (a + δ) (1 : ℝ)⟩ := by
  have h : HasDerivAt (fun u : ℝ => a + u) 1 δ := (hasDerivAt_id δ).const_add a
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => a + u) δ :=
    mdifferentiableAt_iff_differentiableAt.2 h.differentiableAt
  refine ⟨(hγ _).comp δ h2, ?_⟩
  rw [show (fun u => γ (a + u)) = γ ∘ fun u : ℝ => a + u from rfl, mfderiv_comp δ (hγ _) h2,
    mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (a + δ)) (one_smul ℝ (1 : ℝ))

/-- **The sign of a loop from its chords.**  Along a lift of a loop, which may cross itself, the
short chords turn the frames by the sign of the loop times the element that moves the lift. -/
theorem IsSpinor.eventually_isFrameLiftOn_secantDir (hD : IsDirectionTransfer ι p D)
    (hΨ : IsSpinor ι j N p D Ψ) (hι : Function.Injective ι) {Γ : Subgroup SL(2, ℝ)}
    (hΓ : Γ = spinLifts ι p Ψ) (hu : IsUniformization Γ p) (γ : ℝ → Sbar)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) (hper : Function.Periodic γ 1)
    (l : C(ℝ, ℍ)) (M : SL(2, ℝ)) (hl : ∀ t, ι (p (l t)) = γ t) (hM : M ∈ Γ)
    (hMl : M • l 0 = l 1) :
    let σ : ℤˣ := seg (fun t =>
      immersionFrame (𝓡 2) j N ⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)⟩) 0 1
    (∀ t, l (t + 1) = M • l t) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsFrameLiftOn l (fun t => secantDir (l t) (l (t + ε))) 0 1 (signMatrix σ * M) := by
  intro σ
  have hγd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 2) γ := hγ.mdifferentiable (by simp)
  let V : ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun t =>
    ⟨⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)⟩, hreg t⟩
  have hVc : Continuous V := ((hγ.continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))).subtype_mk _
  have hVper : ∀ t, V (1 + t) = V t := fun t => Subtype.ext <| by
    refine (velocity_comp_add hγd 1 t).2.symm.trans ?_
    have e : (fun u => γ (1 + u)) = γ := funext fun u => by rw [add_comm]; exact hper u
    exact congrArg (fun f : ℝ → Sbar =>
      (⟨f t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar)) e
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  have hstep : ∀ t, l (t + 1) = M • l t := congrFun (cov.eq_of_comp_eq
    (g₁ := fun t => l (t + 1)) (g₂ := fun t => M • l t) (l.continuous.comp (by fun_prop))
    ((continuous_const_smul M).comp l.continuous)
    (funext fun t => by
      simp only [Function.comp_apply]
      rw [hu.apply_smul hM]
      exact hι (by rw [hl, hl, hper t])) 0 (by rw [zero_add, hMl]))
  -- the path of the velocities
  let P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun t => (l t, V t)
  have hP : IsVectorPath ι p P 0 1 :=
    ⟨(l.continuous.prodMk hVc).continuousOn, fun t _ => hl t⟩
  obtain ⟨U, hU⟩ := exists_isTransport (j := j) (N := N) hD zero_le_one hP
  have hUM : U = M := hΨ.transport_eq_of_mem zero_le_one hP (hΓ ▸ hM)
    (Prod.ext hMl.symm (by simpa using hVper 0)) hU
  obtain ⟨M₀, hM₀, rfl⟩ := hU
  -- the chords
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}
  obtain ⟨ε₀, hε₀, hch⟩ := hD.exists_chord K (isCompact_Icc.prod isCompact_singleton)
    (fun x => l x.1) (fun x => V x.1) (fun x δ => γ (x.1 + δ)) 1 one_pos
    (l.continuous.comp continuous_fst).continuousOn (hVc.comp continuous_fst).continuousOn
    (fun x _ => hl x.1) (fun x _ δ _ => (velocity_comp_add hγd x.1 δ).1)
    (ContinuousOn.congr (f := fun q : (ℝ × ℝ) × ℝ => (V (q.1.1 + q.2)).1)
      (continuous_subtype_val.comp (hVc.comp (by fun_prop))).continuousOn
      fun q _ => (velocity_comp_add hγd q.1.1 q.2).2)
    (fun x _ => by
      refine (velocity_comp_add hγd x.1 0).2.trans ?_
      show (V (x.1 + 0)).1 = (V x.1).1
      rw [add_zero])
  refine ⟨hstep, eventually_of_mem (Ioc_mem_nhdsGT hε₀.1) fun ε hε => ?_⟩
  obtain ⟨-, H, hHc, hH0, hHD, hH1, hHT⟩ := hch ε hε
    (fun x δ => l (x.1 + δ)) (l.continuous.comp (by fun_prop)).continuousOn
    (fun x _ => by rw [add_zero]) (fun x _ δ _ => hl _)
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ K := fun t ht => ⟨ht, rfl⟩
  have hHc' : ContinuousOn (fun q : ℝ × ℝ => H ((q.2, 0), q.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hHc.comp (by fun_prop) fun q hq => ⟨hK _ hq.2, hq.1⟩
  obtain ⟨M', hM'⟩ := exists_isFrameLiftOn zero_le_one l.continuous.continuousOn
    (hHc'.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)
      fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩)
    fun t ht => hH0 _ ⟨hK t ht, right_mem_Icc.2 zero_le_one⟩
  have hMM : M₀ = M' := IsFrameLiftOn.eq_of_homotopy (c := fun _ t => l t)
    (u := fun s t => H ((t, 0), s)) zero_le_one (l.continuous.comp continuous_snd).continuousOn
    hHc' (fun q hq => hH0 _ ⟨hK _ hq.2, hq.1⟩) (T := M)
    (fun s hs => hHT _ (hK 0 (left_mem_Icc.2 zero_le_one)) _
      (hK 1 (right_mem_Icc.2 zero_le_one)) M (fun w => hu.apply_smul hM w) hMl
      (by simpa using hVper 0) (fun δ _ => by simpa [add_comm] using hper δ) s hs)
    (hM₀.congr (fun t _ => rfl) fun t ht => ⟨1, one_pos, by rw [hHD _ (hK t ht)]; simp [P]⟩) hM'
  have hUM' : signMatrix σ * M₀ = M := hUM
  rw [← hUM', hMM, ← mul_assoc, ← map_mul, Int.units_mul_self, map_one, one_mul]
  exact hM'.congr (fun t _ => rfl) fun t ht => ⟨1, one_pos, by simp [hH1 _ (hK t ht)]⟩

/-- **The signs along loops without curls.**  The loop may cross itself; no part of a period of its
lift is closed. -/
theorem IsSpinor.two_le_trace_of_lift (hD : IsDirectionTransfer ι p D)
    (hΨ : IsSpinor ι j N p D Ψ) (hι : Function.Injective ι) {Γ : Subgroup SL(2, ℝ)}
    (hΓ : Γ = spinLifts ι p Ψ) (hu : IsUniformization Γ p) (γ : ℝ → Sbar)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) (hper : Function.Periodic γ 1)
    (l : C(ℝ, ℍ)) (M : SL(2, ℝ)) (hl : ∀ t, ι (p (l t)) = γ t) (hM : M ∈ Γ)
    (hMl : M • l 0 = l 1) (hcurl : ∀ s t, s < t → t < s + 1 → l s ≠ l t) :
    let σ : ℤˣ := seg (fun t =>
      immersionFrame (𝓡 2) j N ⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)⟩) 0 1
    (l 1 = l 0 ∧ σ = -1) ∨ l 1 ≠ l 0 ∧ 2 ≤ ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1) := by
  intro σ
  obtain ⟨hstep, hev⟩ :=
    hΨ.eventually_isFrameLiftOn_secantDir hD hι hΓ hu γ hγ hreg hper l M hl hM hMl
  obtain ⟨ε, hsec, hε, hε1⟩ : ∃ ε : ℝ, IsFrameLiftOn l (fun t => secantDir (l t) (l (t + ε))) 0 1
      (signMatrix σ * M) ∧ ε ∈ Ioc 0 (1 / 2) :=
    (hev.and (Ioc_mem_nhdsGT one_half_pos)).exists
  have hone : ∀ z, M • z = z → M = 1 := fun z hz => by
    rcases hu.eq_one_or_eq_neg_one hM hz with e | e
    · exact e
    · exact absurd (e ▸ hΓ ▸ hM) (IsSpinor.neg_one_notMem
        (q := (l 0, ⟨⟨γ 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ)⟩, hreg 0⟩)) (hl 0))
  by_cases h01 : l 1 = l 0
  · refine Or.inl ⟨h01, ?_⟩
    have hM1 : M = 1 := hone _ (hMl.trans h01)
    have hinj' : InjOn l (Ico 0 1) := fun s hs t ht hst => by
      rcases lt_trichotomy s t with h | h | h
      · exact absurd hst (hcurl s t h (by linarith [hs.1, ht.2]))
      · exact h
      · exact absurd hst.symm (hcurl t s h (by linarith [ht.1, hs.2]))
    have h1 := isFrameLiftOn_secantDir_eq_neg_one l.continuous
      (fun t => by rw [hstep, hM1, one_smul]) hinj' hε hε1 hsec
    rw [hM1, mul_one] at h1
    rcases Int.units_eq_one_or σ with e | e
    · rw [e, map_one] at h1
      have := congrArg (fun A : SL(2, ℝ) => A 0 0) h1
      norm_num at this
    · exact e
  · refine Or.inr ⟨h01, ?_⟩
    have hfree : ∀ z, M • z ≠ z := fun z hz => h01 (by rw [← hMl, hone z hz, one_smul])
    have h2 := isFrameLiftOn_secantDir_two_le_trace l.continuous hfree hstep hε
      (hε1.trans (by norm_num)) (fun t δ hδ hδ1 e => by
        rcases hδ1.lt_or_eq with h | rfl
        · exact hcurl t (t + δ) (by linarith) (by linarith) e.symm
        · exact hfree _ ((hstep t).symm.trans e)) hsec
    rwa [trace_signMatrix_mul] at h2

/-- **The signs along simple loops.** -/
theorem IsSpinor.two_le_trace (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ)
    (hι : Function.Injective ι) {Γ : Subgroup SL(2, ℝ)} (hΓ : Γ = spinLifts ι p Ψ)
    (hu : IsUniformization Γ p) (γ : ℝ → Sbar) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) (hper : Function.Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) (l : C(ℝ, ℍ)) (M : SL(2, ℝ))
    (hl : ∀ t, ι (p (l t)) = γ t) (hM : M ∈ Γ) (hMl : M • l 0 = l 1) :
    let σ : ℤˣ := seg (fun t =>
      immersionFrame (𝓡 2) j N ⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)⟩) 0 1
    (l 1 = l 0 ∧ σ = -1) ∨ l 1 ≠ l 0 ∧ 2 ≤ ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1) :=
  hΨ.two_le_trace_of_lift hD hι hΓ hu γ hγ hreg hper l M hl hM hMl fun s t h0 h1 e => by
    obtain ⟨m, hm⟩ := hinj s t (by rw [← hl, ← hl, e])
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    have hm1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    omega

/-- **The element around a cusp is minus a shear.** -/
theorem neg_shear_mem_spinLifts [T2Space Sbar] {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n)
    (hpA : IsFiniteAreaUniformization p) (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ) {Γ : Subgroup SL(2, ℝ)}
    (hΓ : Γ = spinLifts ι p Ψ) (hu : IsUniformization Γ p) (q : Puncture ι) (a : SL(2, ℝ))
    (ha : IsCuspCoordinate ι p q a) : a * -Teichmuller.trans 1 * a⁻¹ ∈ Γ := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) q.1
  set c₀ := φ q.1
  set W : Set Sbar := ((range ι)ᶜ \ {q.1})ᶜ
  have hW : IsOpen W := (hι.2.2.1.sdiff).isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (φ.symm.isOpen_inter_preimage hW) c₀
    ⟨φ.map_source (mem_chart_source _ _), by
      show φ.symm c₀ ∈ W
      rw [φ.left_inv (mem_chart_source _ _)]
      exact fun h => h.2 rfl⟩
  -- the disc
  let κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) Sbar :=
    (OpenPartialHomeomorph.univBall c₀ (ρ / 2)).trans φ.symm
  have hball : ∀ x, OpenPartialHomeomorph.univBall c₀ (ρ / 2) x ∈ Metric.ball c₀ ρ := fun x => by
    refine Metric.ball_subset_ball (half_le_self hρ.le) ?_
    rw [← OpenPartialHomeomorph.univBall_target c₀ (half_pos hρ)]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have he : e.source = univ := eq_univ_of_forall fun x =>
    ⟨by simp, (hρW (hball x)).1⟩
  let E : ℂ → Sbar := e ∘ κ
  have hE : IsOpenEmbedding E :=
    (e.isOpenEmbedding he).comp κ.toHomeomorph.isOpenEmbedding
  have hE0 : E 0 = q.1 := by
    show φ.symm (OpenPartialHomeomorph.univBall c₀ (ρ / 2) (κ 0)) = q.1
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv (mem_chart_source _ _)]
  have hmem : ∀ z : ℂ, E (Complex.exp z) ∈ range ι := fun z => by
    by_contra h
    exact (hρW (hball (κ (Complex.exp z)))).2
      ⟨h, fun h' => Complex.exp_ne_zero z (hE.injective (h'.trans hE0.symm))⟩
  obtain ⟨x₀, hx₀⟩ := hmem 0
  obtain ⟨u₀, hu₀⟩ := hu.2.1.surjective x₀
  obtain ⟨γ₀, Φ, L, -⟩ := hu.exists_isEndLift_of_chart hι.2.1 q.2 hE hE0 hmem
    (z₀ := 0) (u₀ := u₀) (by rw [hu₀, hx₀])
  obtain ⟨Dm, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨c, hc, s, hs, hcs⟩ := L.exists_isCuspChart_turn hDm hDs hDf
  -- the circle of radius one
  let r := ρ / 2 / √2
  have hr : 0 < r := div_pos (half_pos hρ) (by positivity)
  let γc : ℝ → Sbar := fun t => φ.symm (c₀ + r • (Real.sin (2 * Real.pi * t) • κ Complex.I -
    Real.cos (2 * Real.pi * t) • -κ 1))
  have hκ : ∀ t : ℝ, Real.sin (2 * Real.pi * t) • κ Complex.I -
      Real.cos (2 * Real.pi * t) • -κ 1 = κ (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
    intro t
    have e1 : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
        Real.cos (2 * Real.pi * t) • (1 : ℂ) + Real.sin (2 * Real.pi * t) • Complex.I := by
      rw [Complex.exp_mul_I]
      simp
    rw [e1, map_add, map_smul, map_smul]
    module
  have hγE : ∀ t, γc t = E (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := fun t => by
    simp only [γc, hκ, E, e, Function.comp_apply, OpenPartialHomeomorph.coe_trans]
    rw [OpenPartialHomeomorph.univBall, dif_pos (half_pos hρ)]
    refine congrArg φ.symm ?_
    show c₀ + r • κ _ = (ρ / 2) • ((√(1 + ‖κ _‖ ^ 2))⁻¹ • κ _) + c₀
    rw [κ.norm_map, Complex.norm_exp_ofReal_mul_I, smul_smul, add_comm, one_pow]
    norm_num [r, div_eq_mul_inv]
  have hder : ∀ t, HasDerivAt
      (fun t => c₀ + r • (Real.sin (2 * Real.pi * t) • κ Complex.I -
        Real.cos (2 * Real.pi * t) • -κ 1))
      ((2 * Real.pi * r) • (Real.cos (2 * Real.pi * t) • κ Complex.I +
        Real.sin (2 * Real.pi * t) • -κ 1)) t := fun t => by
    have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hd := (((hl.sin.smul_const (κ Complex.I)).sub (hl.cos.smul_const (-κ 1))).const_smul
      r).const_add c₀
    refine (hd.congr_deriv ?_)
    module
  have hin : ∀ t, c₀ + r • (Real.sin (2 * Real.pi * t) • κ Complex.I -
      Real.cos (2 * Real.pi * t) • -κ 1) ∈ Metric.ball c₀ ρ := fun t => by
    rw [hκ, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, κ.norm_map,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_lt_self (half_pos hρ) (by norm_num [Real.lt_sqrt])).trans (half_lt_self hρ)
  have hli : LinearIndependent ℝ ![κ Complex.I, -κ 1] :=
      LinearIndependent.pair_iff.2 fun x y h => by
    have h1 : (x : ℂ) * Complex.I - y = 0 := κ.injective (by
      rw [map_zero, ← h, sub_eq_add_neg, map_add, map_neg, ← Complex.real_smul, map_smul,
        show (y : ℂ) = y • (1 : ℂ) by simp, map_smul, smul_neg])
    exact ⟨by simpa using congrArg Complex.im h1, by simpa using congrArg Complex.re h1⟩
  have hvel : ∀ t, (⟨γc t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γc t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) =
      chartVec q.1 (c₀ + r • (Real.sin (2 * Real.pi * t) • κ Complex.I -
        Real.cos (2 * Real.pi * t) • -κ 1), (2 * Real.pi * r) • (Real.cos (2 * Real.pi * t) •
        κ Complex.I + Real.sin (2 * Real.pi * t) • -κ 1)) := fun t =>
    (chartVec_eq_velocity (x₀ := q.1) (hρW (hin t)).1 (hder t)).2
  let l : C(ℝ, ℍ) := ⟨fun t => Φ ((2 * Real.pi * t : ℝ) * Complex.I),
    L.continuous_lift.comp (by fun_prop)⟩
  have hl : ∀ t, ι (p (l t)) = γc t := fun t => (L.proj_apply _).trans (hγE t).symm
  have hγl : γ₀ • l 0 = l 1 := by
    show γ₀ • Φ _ = Φ _
    rw [← L.apply_add]
    simp
  -- the two elements
  have hneg : (-1 : SL(2, ℝ)) ∉ Γ := by
    rw [hΓ]
    exact IsSpinor.neg_one_notMem
      (q := (l 0, ⟨⟨γc 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γc 0 (1 : ℝ)⟩, by
        rw [hvel]; exact chartVec_ne_zero (hρW (hin 0)).1 (by simp [hr.ne'])⟩))
      (hl 0)
  have hfree : ∀ {A B : SL(2, ℝ)}, A ∈ Γ → B ∈ Γ → ∀ z : ℍ, A • z = B • z → A = B := by
    intro A B hA hB z h
    have hmem : B⁻¹ * A ∈ Γ := Γ.mul_mem (Γ.inv_mem hB) hA
    rcases hu.eq_one_or_eq_neg_one hmem
      (by rw [mul_smul, h, inv_smul_smul] : (B⁻¹ * A) • z = z) with e' | e'
    · exact (inv_mul_eq_one.1 e').symm
    · exact absurd (e' ▸ hmem) hneg
  -- the turn has negative trace
  have hturn : γ₀ 0 0 + γ₀ 1 1 ≤ -2 := by
    have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γc :=
      (contMDiffOn_chart_symm (n := ∞) (x := q.1)).comp_contMDiff
        (contMDiff_iff_contDiff.2 (by fun_prop)) fun t => (hρW (hin t)).1
    have hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γc t (1 : ℝ) ≠ 0 := fun t h0 => by
      refine chartVec_ne_zero (x₀ := q.1) (hρW (hin t)).1 (b := (2 * Real.pi * r) •
        (Real.cos (2 * Real.pi * t) • κ Complex.I + Real.sin (2 * Real.pi * t) • -κ 1)) ?_ ?_
      · refine smul_ne_zero (by positivity) fun h => ?_
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ h
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
        rw [h1, h2] at this
        norm_num at this
      · rw [← hvel]
        exact h0
    have hperiod : Function.Periodic γc 1 := fun t => by simp [γc, mul_add]
    have hinjc : ∀ s t, γc s = γc t → ∃ m : ℤ, t = s + m := fun s t h => by
      rw [hγE, hγE] at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hE.injective h).symm
      refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      have := congrArg Complex.im hm
      simp at this
      linarith
    have hσ : seg (fun t =>
        immersionFrame (𝓡 2) j N ⟨γc t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γc t (1 : ℝ)⟩) 0 1 = -1 := by
      simp only [hvel]
      refine seg_chartCircle hF hinj htr hli hr ?_
      refine fun x hx => (hρW (Metric.mem_ball.2 ?_)).1
      refine lt_of_le_of_lt (Metric.mem_closedBall.1 hx) ?_
      simp only [norm_neg, κ.norm_map, Complex.norm_I, norm_one]
      calc r * (1 + 1) = ρ / √2 := by simp only [r]; ring
        _ < ρ := div_lt_self hρ (by norm_num [Real.lt_sqrt])
    rcases hΨ.two_le_trace hD hι.2.1.injective hΓ hu γc hsm hreg hperiod hinjc l γ₀ hl L.mem hγl
      with ⟨h1, -⟩ | ⟨-, h2⟩
    · exfalso
      have hγ1 : γ₀ = 1 := hfree L.mem Γ.one_mem (l 0) (by rw [hγl, h1, one_smul])
      have h3 := hcs UpperHalfPlane.I
      rw [hγ1, one_smul] at h3
      have h4 := congrArg UpperHalfPlane.re ((smul_left_cancel_iff c).1 h3)
      rw [trans_smul_re] at h4
      rcases hs with rfl | rfl <;> simp at h4
    · rw [hσ] at h2
      push_cast at h2
      linarith
  obtain ⟨γ₁, hγ₁, hγ₁c, htr₁⟩ : ∃ γ₁ ∈ Γ,
      (∀ w : ℍ, γ₁ • c • w = c • Teichmuller.trans 1 • w) ∧ γ₁ 0 0 + γ₁ 1 1 ≤ -2 := by
    rcases hs with rfl | rfl
    · exact ⟨γ₀, L.mem, hcs, hturn⟩
    · refine ⟨γ₀⁻¹, Γ.inv_mem L.mem, fun w => inv_smul_eq_iff.2 ?_, ?_⟩
      · rw [hcs, ← mul_smul (Teichmuller.trans (-1)), ← trans_add, neg_add_cancel, trans_zero,
          one_smul]
      · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm] using hturn
  have ha' := ha.isCuspChart hu hι hpA
  obtain ⟨δ, hδ, b, hδb⟩ := hc.exists_eq_smul_trans ha' (comp_ne_of_notMem_range q.2)
    (hu.exists_smul_of_comp_eq hι.2.1.injective) fun _ h u => hu.comp_smul h u
  obtain ⟨γ₂, hγ₂, hγ₂a⟩ := ha'.exists_trans
  have heq : γ₂ = δ * γ₁ * δ⁻¹ :=
    hfree hγ₂ (Γ.mul_mem (Γ.mul_mem hδ hγ₁) (Γ.inv_mem hδ)) (a • UpperHalfPlane.I) (by
      rw [hγ₂a, mul_smul, mul_smul, hδb UpperHalfPlane.I, inv_smul_smul, hγ₁c, hδb,
        ← mul_smul (Teichmuller.trans 1), ← mul_smul (Teichmuller.trans b), ← trans_add,
        ← trans_add, add_comm])
  have htr₂ : γ₂ 0 0 + γ₂ 1 1 ≤ -2 := by
    have e : ((δ * γ₁ * δ⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (γ₁ : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ← heq] at e
    linarith
  have hfix : ∀ᶠ u in 𝓝 UpperHalfPlane.I,
      ((a * Teichmuller.trans 1 * a⁻¹)⁻¹ * γ₂) • u = u := Filter.Eventually.of_forall fun u => by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, ← hγ₂a, smul_inv_smul]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix _ _ hfix with e' | e'
  · exfalso
    have e2 := (inv_mul_eq_one.1 e').symm
    have h4 : (a * Teichmuller.trans 1 * a⁻¹) 0 0 + (a * Teichmuller.trans 1 * a⁻¹) 1 1 = 2 := by
      rw [← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
        ← Matrix.SpecialLinearGroup.coe_mul a⁻¹, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul, Matrix.trace_fin_two]
      simp [trans_apply]
      norm_num
    rw [e2] at htr₂
    linarith
  · have e2 : γ₂ = a * -Teichmuller.trans 1 * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e'
      rw [e', mul_neg, neg_mul]
    exact e2 ▸ hγ₂

/-- **Spin data exist** for every metric of finite area on a punctured surface immersed in space
with a transverse field. -/
theorem exists_isSpinGroup [CompactSpace Sbar] [T2Space Sbar] {g n : ℕ}
    (hι : Surface.IsPuncturedSurface ι g n) (hpA : IsFiniteAreaUniformization p)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    ∃ D Ψ, IsDirectionTransfer ι p D ∧ IsSpinor ι j N p D Ψ ∧
      IsSpinGroup ι j N p (spinLifts ι p Ψ) := by
  obtain ⟨Δ, hΔ⟩ := hpA.1
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  obtain ⟨D, hD⟩ := exists_isDirectionTransfer hι.2.1 cov
  have hF : Continuous (vectorFrame j N) := continuous_immersionFrame hj hN hinj htr
  have : Nonempty S := ⟨p UpperHalfPlane.I⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isSpinor hD hι.2.1 hΔ.2.2.1 hΔ.2.1.surjective hF hinj htr
  obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  set q₀ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar :=
    (UpperHalfPlane.I, ⟨⟨ι (p UpperHalfPlane.I), w⟩, hw⟩)
  have hq₀ : q₀ ∈ tangentPoints ι p := rfl
  have hu := isUniformization_spinLifts hΔ hD hΨ hι.2.1.continuous hq₀
  exact ⟨D, Ψ, hD, hΨ, hu, IsSpinor.neg_one_notMem hq₀,
    fun q a ha => neg_shear_mem_spinLifts hι hpA hF hinj htr hD hΨ rfl hu q a ha,
    fun γ hγ hreg hper hinjγ l M hl hM hMl =>
      hΨ.two_le_trace hD hι.2.1.injective rfl hu γ hγ hreg hper hinjγ l M hl hM hMl⟩

end Skein.RogerYang.Classical
