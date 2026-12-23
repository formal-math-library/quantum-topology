/-
Discs on the central fibre from coordinates with a further mark.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Smooth
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PointedFamily
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.RelabelIntegral

/-!
# The axis of a family with one more mark

In a local family of the points of the nearby fibres near a point `x`, the axis of the last
coordinate is a holomorphic disc of the central fibre at `x`: its points are the marks added.

## Main results

* `exists_fibreDisc`: the disc.
* `automorphismCount_eq_one_of_free`: a free further mark kills the automorphisms.
* `forgetClass_extraMark`: forgetting the further mark.
-/

open Set Metric Topology Function StableMappingClass.Moduli ModuliIntersectionData
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- **The axis is a disc of the central fibre.** -/
theorem exists_fibreDisc (B : BallFamilyData g n d) {r : ℝ} (hr : 0 < r)
    (hsub : ball (0 : Fin d → ℂ) r ⊆ ball 0 1) {P : BallFamilyData g (n + 1) (d + 1)}
    {Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))} {ρ : ℝ} (hρ : 0 < ρ)
    {x : (B.curve (ballCentre d)).carrier} (hmem : B.incl (ballCentre d) x ∈ Ψ.source)
    (hx : Ψ (B.incl (ballCentre d) x) = (0, 0)) (hsnd : ∀ z ∈ Ψ.source, (Ψ z).2 = B.proj z)
    (hd : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Ψ Ψ.source)
    (hd' : MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Ψ.symm Ψ.target)
    (htarget : ∀ c : BallBase (d + 1), ((ρ : ℂ) * (baseSnd c : Fin 1 → ℂ) 0,
      (r : ℂ) • (baseFst c : Fin d → ℂ)) ∈ Ψ.target)
    (hP : ∀ c, ∃ (y : (B.curve (ballShift hr hsub (baseFst c))).carrier)
      (hy : y ∉ range (B.curve (ballShift hr hsub (baseFst c))).mark),
      P.curve c = extraMark _ (B.nodes_eq _) y hy ∧ B.incl _ y =
        Ψ.symm ((ρ : ℂ) * (baseSnd c : Fin 1 → ℂ) 0, (r : ℂ) • (baseFst c : Fin d → ℂ))) :
    ∃ φ : (Fin 1 → ℂ) → (B.curve (ballCentre d)).carrier,
      MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) φ (ball 0 1) ∧
      IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 => φ b) ∧ φ 0 = x ∧
      ∀ b : ball (0 : Fin 1 → ℂ) 1, ∃ hy, StableNodalCurve.Moduli.mk
        (P.curve (ballPair d 1 (ballZero d, b))) =
          .mk (extraMark (B.curve (ballCentre d)) (B.nodes_eq _) (φ b) hy) := by
  have := (B.curve (ballCentre d)).compactSpace
  have : Nonempty (B.curve (ballCentre d)).carrier := ⟨x⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := B.isFibre_incl (ballCentre d)
  obtain ⟨ψ, hψ, hψs, hψc, hψt, hψi⟩ := exists_sliceChart (b₀ := 0) hd hd'
    (fun z hz => (hsnd z hz).trans (sub_zero _).symm) h1 h2 h3 h4
  simp only [sub_zero] at hψt hψi
  let L : (Fin 1 → ℂ) ≃ₜ ℂ := (Homeomorph.funUnique (Fin 1) ℂ).trans
    (Homeomorph.smulOfNeZero (ρ : ℂ) (Complex.ofReal_ne_zero.2 hρ.ne'))
  have hL : ∀ v, L v = (ρ : ℂ) * v 0 := fun v => rfl
  have hzero : ∀ b : ball (0 : Fin 1 → ℂ) 1,
      baseFst (ballPair d 1 (ballZero d, b)) = ballCentre d ∧
        baseSnd (ballPair d 1 (ballZero d, b)) = b := fun b =>
    ⟨ballFst_ballPair (ballZero d, b), ballSnd_ballPair (ballZero d, b)⟩
  have hLt : ∀ v ∈ ball (0 : Fin 1 → ℂ) 1, L v ∈ ψ.target := fun v hv => by
    have h := htarget (ballPair d 1 (ballZero d, ⟨v, hv⟩))
    rw [(hzero _).1, (hzero _).2, smul_zero] at h
    rw [hψt]
    exact h
  have hxs : x ∈ ψ.source := hψs.symm ▸ hmem
  refine ⟨fun v => ψ.symm (L v), ?_, ?_, ?_, fun b => ?_⟩
  · refine (((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (n := ω) (by simp))).comp
      ?_ hLt
    exact ((differentiable_apply (0 : Fin 1)).const_mul (ρ : ℂ)).mdifferentiable.mdifferentiableOn
  · refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact ψ.continuousOn_symm.comp_continuous (L.continuous.comp continuous_subtype_val)
        fun b => hLt b b.2
    · exact fun b b' h => Subtype.ext (L.injective (ψ.symm.injOn (hLt b b.2) (hLt b' b'.2) h))
    · intro U hU
      rw [show (fun b : ball (0 : Fin 1 → ℂ) 1 => ψ.symm (L b)) '' U =
        ψ.symm '' (L '' (Subtype.val '' U)) by simp only [image_image]]
      refine ψ.isOpen_image_symm_of_subset_target
        (L.isOpenMap _ (isOpen_ball.isOpenMap_subtype_val _ hU)) ?_
      rintro _ ⟨_, ⟨b, -, rfl⟩, rfl⟩
      exact hLt b b.2
  · have h0 : ψ x = 0 := by rw [hψc, hx]
    show ψ.symm (L 0) = x
    rw [hL, Pi.zero_apply, mul_zero, ← h0, ψ.left_inv hxs]
  · have hcentre : ballShift hr hsub (baseFst (ballPair d 1 (ballZero d, b))) = ballCentre d := by
      rw [(hzero b).1]
      exact Subtype.ext (by simp [ballShift])
    obtain ⟨y, hy, hc, hyi⟩ := hP (ballPair d 1 (ballZero d, b))
    rw [(hzero b).2] at hyi
    have hz : (r : ℂ) • (baseFst (ballPair d 1 (ballZero d, b)) : Fin d → ℂ) = 0 := by
      rw [(hzero b).1]
      exact smul_zero _
    rw [hz, ← hL, ← hψi _ (hLt b b.2)] at hyi
    rw [hc]
    clear hc
    beta_reduce
    generalize ψ.symm (L b) = z at hyi ⊢
    revert y hy
    rw [hcentre]
    intro y hy hyi
    obtain rfl := h2 hyi
    exact ⟨hy, rfl⟩

/-- **A free further mark kills the automorphisms.** -/
theorem automorphismCount_eq_one_of_free {C : StableNodalCurve g n} (hC : C.nodes = 0)
    {x : C.carrier} (hx : x ∉ range C.mark)
    (hfix : ∀ e : RiemannSurface.Biholomorph C.carrier C.carrier, IsNodalIso C C e →
      e.toEquiv x = x → ∀ y, e.toEquiv y = y)
    {D : StableNodalCurve g (n + 1)} (hD : Isomorphic D (extraMark C hC x hx)) :
    D.automorphismCount = 1 := by
  obtain ⟨f, hf⟩ := hD
  rw [← automorphismCount_eq 1 f fun j => by simpa using hf.2 j]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨⟨biholRefl _, fun _ => rfl⟩⟩⟩
  have hid : ∀ (a : {e : RiemannSurface.Biholomorph C.carrier C.carrier //
      ∀ i, e.toEquiv (Fin.snoc (α := fun _ => C.carrier) C.mark x i) =
        Fin.snoc (α := fun _ => C.carrier) C.mark x i}) (y : C.carrier), a.1.toEquiv y = y :=
    fun a => hfix a.1 ⟨by rw [nodePairs_eq_empty hC, image_empty], fun i => by
      simpa using (a.2 i.castSucc).symm⟩ (by simpa using a.2 (Fin.last n))
  exact Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun y =>
    (hid a y).trans (hid b y).symm))

/-- Forgetting a further mark of a smooth curve. -/
theorem forgetClass_extraMark (h : 2 < 2 * g + n) {C : StableNodalCurve g n} (hC : C.nodes = 0)
    {x : C.carrier} (hx : x ∉ range C.mark) :
    forgetClass h (.mk (extraMark C hC x hx)) = .mk C := by
  obtain ⟨π, hπ, -, hmk⟩ := exists_fibreMap h C hC
  rw [← hmk x hx]
  exact hπ.subset (mem_range_self x)

end StableMappingClass.Recon
