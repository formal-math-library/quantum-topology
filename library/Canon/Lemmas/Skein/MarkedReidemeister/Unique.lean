/-
Two families of bands realising one marked diagram are carried one to the other.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.UniqueStep
import Canon.Lemmas.Skein.MarkedReidemeister.Carried
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.SubBand

/-!
# Uniqueness of the framed link of a marked diagram

Two families of bands which realise the same marked diagram on the base of an `I`-bundle with
zero section are carried one to the other by an ambient isotopy, after turning over some of the
bands of the second family (which does not change the bands as sets).

The two families are compatible germs in the sense of `Diagram.MarkedDiagram.IsCompatible` once
the bands of the second family are turned over where their shadows lie on the other side of the
curves of the diagram: the side is the sign of the twist function, which does not vanish since
the shadows of the bands are immersed, and so it is constant along each curve.  The image of the
diagram is covered by finitely many fibre charts, and the first family is moved to the second in
one chart after the other (`Diagram.MarkedDiagram.exists_step`).

## Main results

* `Skein.IsTwistedBandFamily.flip`, `Skein.bandSet_flip`: turning over bands.
* `Diagram.MarkedDiagram.exists_isCompatible_of_isRealizationBand`: two families of bands
  realising one diagram are compatible after turning over some bands.
* `Diagram.MarkedDiagram.thinCarries_of_isCompatible`: the thin bands of compatible families are
  carried one to the other.
* `Diagram.MarkedDiagram.exists_bandCarries_of_isRealizationBand`: uniqueness of the framed
  link of a marked diagram.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Turning over some of the bands of a family of pairwise disjoint embedded annuli and Möbius
bands, by changing the sign of the second parameter, gives such a family. -/
theorem IsTwistedBandFamily.flip [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsTwistedBandFamily I fun i q => b i (q.1, ε i * q.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have habs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ε i * t ∈ Icc (-1 : ℝ) 1 := fun i t ht => by
    rcases hε i with h | h <;> rw [h]
    · rwa [one_mul]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp : ∀ i, (fun q : ℝ × ℝ => b i (q.1, ε i * q.2)) =
      fun q => b i (widthAffine 0 (ε i) q) := by
    intro i
    funext q
    simp [widthAffine]
  refine ⟨fun i => ?_, fun i => ?_, fun i s t ht => ?_, ?_, fun i s t ht => h5 i s _ (habs i t ht)⟩
  · show ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i (q.1, ε i * q.2)
    rw [hcomp i]
    exact (h1 i).comp (contDiff_widthAffine 0 (ε i)).contMDiff
  · rcases h2 i with h | h
    · exact Or.inl fun s t => h s (ε i * t)
    · refine Or.inr fun s t => ?_
      show b i (s + 2 * Real.pi, ε i * t) = b i (s, ε i * -t)
      rw [mul_neg]
      exact h s (ε i * t)
  · show Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (q.1, ε i * q.2)) (s, t))
    rw [hcomp i]
    refine injective_mfderiv_comp_widthAffine (h1 i) 0 (hε0 i) (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact h3 i s (ε i * t) (habs i t ht)
  · rintro ⟨i, s, t⟩ ⟨hs, ht⟩ ⟨j, s', t'⟩ ⟨hs', ht'⟩ heq
    have heq' : b i (s, ε i * t) = b j (s', ε j * t') := heq
    have := @h4 (i, s, ε i * t) ⟨hs, habs i t ht⟩ (j, s', ε j * t') ⟨hs', habs j t' ht'⟩ heq'
    simp only [Prod.mk.injEq] at this
    obtain ⟨hij, hss, htt⟩ := this
    subst hij
    rw [mul_left_cancel₀ (hε0 i) htt, hss]

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Turning over bands does not change the union of the bands. -/
theorem bandSet_flip {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    bandSet (fun i q => b i (q.1, ε i * q.2)) = bandSet b := by
  have habs : ∀ i t, |ε i * t| = |t| := fun i t => by
    rcases hε i with h | h <;> rw [h] <;> simp
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, ε i * t, by rwa [habs], rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, s, ε i * t, by rwa [habs], ?_⟩
    show b i (s, ε i * (ε i * t)) = b i (s, t)
    have h1 : ε i * (ε i * t) = t := by
      rcases hε i with h | h <;> rw [h] <;> ring
    rw [h1]

end Skein

namespace Skein.Fibred

open Diagram Reidemeister

variable {M F : Type*} [TopologicalSpace F] {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- The twist function of a band turned over is the opposite twist function. -/
theorem twistDet_flip (g : Fin n → ℝ × ℝ → M) (ε : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    twistDet p e (fun j q => g j (q.1, ε j * q.2)) i s = ε i * twistDet p e g i s := by
  have h1 : (fun τ : ℝ => e (p (g i (τ, ε i * 0)))) = fun τ : ℝ => e (p (g i (τ, 0))) := by
    funext τ
    rw [mul_zero]
  have h2 : deriv (fun τ : ℝ => e (p (g i (s, ε i * τ)))) 0 =
      ε i • deriv (fun τ : ℝ => e (p (g i (s, τ)))) 0 := by
    have h3 := deriv_comp_mul_left (ε i) (fun τ : ℝ => e (p (g i (s, τ)))) 0
    rw [mul_zero] at h3
    exact h3
  show planeDet (deriv (fun τ : ℝ => e (p (g i (τ, ε i * 0)))) s)
      (deriv (fun τ : ℝ => e (p (g i (s, ε i * τ)))) 0) = ε i * twistDet p e g i s
  rw [h1, h2, planeDet_smul_right]
  rfl

/-- The twist function of a band which is periodic in the first parameter is periodic. -/
theorem twistDet_add_of_periodic {i : Fin n} {T : ℝ} (h : ∀ s t, g i (s + T, t) = g i (s, t))
    (s : ℝ) : twistDet p e g i (s + T) = twistDet p e g i s := by
  have h1 : deriv (fun τ : ℝ => e (p (g i (τ, 0)))) (s + T) =
      deriv (fun τ : ℝ => e (p (g i (τ, 0)))) s := by
    rw [← deriv_comp_add_const]
    simp only [h]
  have h2 : (fun τ : ℝ => e (p (g i (s + T, τ)))) = fun τ : ℝ => e (p (g i (s, τ))) := by
    funext τ
    rw [h]
  show planeDet (deriv (fun τ : ℝ => e (p (g i (τ, 0)))) (s + T))
      (deriv (fun τ : ℝ => e (p (g i (s + T, τ)))) 0) = _
  rw [h1, h2]
  rfl

/-- The twist function of a band which is turned over by a shift of the first parameter changes
its sign under the shift. -/
theorem twistDet_add_of_antiperiodic {i : Fin n} {T : ℝ}
    (h : ∀ s t, g i (s + T, t) = g i (s, -t)) (s : ℝ) :
    twistDet p e g i (s + T) = -twistDet p e g i s := by
  have h1 : deriv (fun τ : ℝ => e (p (g i (τ, 0)))) (s + T) =
      deriv (fun τ : ℝ => e (p (g i (τ, 0)))) s := by
    rw [← deriv_comp_add_const]
    simp only [h, neg_zero]
  have h2 : deriv (fun τ : ℝ => e (p (g i (s + T, τ)))) 0 =
      (-1 : ℝ) • deriv (fun τ : ℝ => e (p (g i (s, τ)))) 0 := by
    have h3 : (fun τ : ℝ => e (p (g i (s + T, τ)))) = fun τ : ℝ => e (p (g i (s, -1 * τ))) := by
      funext τ
      rw [h, neg_one_mul]
    have h4 := deriv_comp_mul_left (-1 : ℝ) (fun τ : ℝ => e (p (g i (s, τ)))) 0
    rw [mul_zero] at h4
    rw [h3]
    exact h4
  show planeDet (deriv (fun τ : ℝ => e (p (g i (τ, 0)))) (s + T))
      (deriv (fun τ : ℝ => e (p (g i (s + T, τ)))) 0) = -twistDet p e g i s
  rw [h1, h2, planeDet_smul_right, neg_one_mul]
  rfl

/-- The two columns of an injective linear map of the plane of parameters into the plane have
nonzero determinant. -/
theorem planeDet_ne_zero_of_injective {B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hB : Function.Injective B) : planeDet (B (1, 0)) (B (0, 1)) ≠ 0 := by
  intro h0
  have hv : ∀ x y : ℝ, B (x, y) = x • B (1, 0) + y • B (0, 1) := by
    intro x y
    have h1 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul]
  unfold planeDet at h0
  have hz1 : B (B (0, 1) 0, -(B (1, 0) 0)) = 0 := by
    rw [hv]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linear_combination (-1 : ℝ) * h0
  have hz2 : B (B (0, 1) 1, -(B (1, 0) 1)) = 0 := by
    rw [hv]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linear_combination h0
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
  have e1 := hB (hz1.trans (map_zero B).symm)
  have e2 := hB (hz2.trans (map_zero B).symm)
  have a0 : B (1, 0) 0 = 0 := by
    have := congrArg Prod.snd e1
    simpa using this
  have a1 : B (1, 0) 1 = 0 := by
    have := congrArg Prod.snd e2
    simpa using this
  have hB10 : B (1, 0) = 0 := by
    ext k
    fin_cases k
    · simpa using a0
    · simpa using a1
  have h3 := hB (hB10.trans (map_zero B).symm)
  exact one_ne_zero (congrArg Prod.fst h3)

end Skein.Fibred

namespace Diagram

namespace MarkedDiagram

open Skein Skein.Fibred

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### The shadows of the bands of a marked diagram are immersed -/

/-- The velocity, read in smooth local coordinates of the surface, of the image of a curve of
parameters under a smooth map of the plane of parameters to the surface. -/
theorem deriv_chart_comp_curve
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source) {P : ℝ × ℝ → F}
    (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t₀ : ℝ}
    (hγ : HasDerivAt γ v t₀) (hsrc : P (γ t₀) ∈ e.source) :
    deriv (fun τ => e (P (γ τ))) t₀ =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (P (γ t₀))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (γ t₀) v) := by
  have hγm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t₀ :=
    hγ.differentiableAt.mdifferentiableAt
  have hPm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J P (γ t₀) := hP.mdifferentiable (by simp) _
  have h1 := deriv_chart_comp_eq he (γ := fun τ => P (γ τ)) (hPm.comp t₀ hγm) hsrc
  rw [h1]
  have hcomp : mfderiv 𝓘(ℝ, ℝ) J (P ∘ γ) t₀ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (γ t₀)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t₀) :=
    mfderiv_comp t₀ hPm hγm
  have hγd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t₀ (1 : ℝ) = v := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := γ) (x := t₀)).trans hγ.deriv
  have h2 : mfderiv 𝓘(ℝ, ℝ) J (fun τ => P (γ τ)) t₀ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) J P (γ t₀) v := by
    change mfderiv 𝓘(ℝ, ℝ) J (P ∘ γ) t₀ (1 : ℝ) = _
    rw [hcomp]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) J P (γ t₀) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t₀ (1 : ℝ)) = _
    rw [hγd]
  rw [h2]

/-- The twist function of a family of bands realising a marked diagram vanishes nowhere: the
shadows of the bands are immersed. -/
theorem twistDet_ne_zero_of_isRealizationBand {s₀ : F → M} (hps : IsSectioned I J p s₀)
    {b : Fin n → ℝ × ℝ → M} [T2Space M] (hb : IsRealizationBand D o p b)
    (hψ : IsFibreChart o p e ψ) (i : Fin n) {s : ℝ} (hsrc : D i s ∈ e.source) :
    twistDet p e b i s ≠ 0 := by
  have he := hψ.contMDiffOn_chart hps
  have he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target :=
    (hψ.contMDiff_symm hps.contMDiff_proj).contMDiffOn
  have hPsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun x => p (b i x) :=
    hps.contMDiff_proj.comp (hb.1.1 i)
  have hpt : p (b i (s, 0)) = D i s := hb.2.1 i s
  have hsrcP : p (b i (s, 0)) ∈ e.source := by rw [hpt]; exact hsrc
  have hA : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, 0)) :=
    hb.2.2.1 i s 0 (by simp)
  have hde : Function.Injective
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (p (b i (s, 0)))) :=
    injective_mfderiv_chart he he' hsrcP
  have hγ1 : HasDerivAt (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hγ2 : HasDerivAt (fun τ : ℝ => ((s, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  have hT := deriv_chart_comp_curve he hPsm hγ1 hsrcP
  have hN := deriv_chart_comp_curve he hPsm hγ2 hsrcP
  have hB : Function.Injective
      ((mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (p (b i (s, 0))) :
          E' →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, 0) : ℝ × ℝ →L[ℝ] E')) :=
    hde.comp hA
  have key := planeDet_ne_zero_of_injective hB
  show planeDet (deriv (fun τ : ℝ => e (p (b i (τ, 0)))) s)
      (deriv (fun τ : ℝ => e (p (b i (s, τ)))) 0) ≠ 0
  rw [hT, hN]
  exact key

/-! ### The side of the shadow of a band is constant along its core -/

/-- Let `b` and `b'` be two families of bands whose cores lie over the curves of `D` and whose
twist functions vanish nowhere.  Then along each curve the twist functions of the two bands have
the same sign at all parameters and in all fibre charts, or opposite signs at all parameters and
in all fibre charts. -/
theorem exists_sign_forall_twistDet_mul_pos (hp : IsFibred o p) {b b' : Fin n → ℝ × ℝ → M}
    (hbsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hbsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i))
    (hint : ∀ i s, I.IsInteriorPoint (b i (s, 0)))
    (hint' : ∀ i s, I.IsInteriorPoint (b' i (s, 0)))
    (hcore : ∀ i s, p (b i (s, 0)) = D i s) (hcore' : ∀ i s, p (b' i (s, 0)) = D i s)
    (hnz : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, D i s ∈ e.source → twistDet p e b i s ≠ 0)
    (hnz' : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, D i s ∈ e.source → twistDet p e b' i s ≠ 0)
    (i : Fin n) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ e ψ, IsFibreChart o p e ψ → ∀ s, D i s ∈ e.source →
      0 < c * (twistDet p e b i s * twistDet p e b' i s) := by
  -- the sign does not depend on the chart
  have hA : ∀ (c s : ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M), IsFibreChart o p e ψ → D i s ∈ e.source →
      0 < c * (twistDet p e b i s * twistDet p e b' i s) →
      ∀ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ → D i s ∈ e₁.source →
        0 < c * (twistDet p e₁ b i s * twistDet p e₁ b' i s) := by
    intro c s e ψ hψ hsrc hpos e₁ ψ₁ h₁ hsrc₁
    obtain ⟨κ, hκ, hκeq⟩ := hψ.exists_twistDet_eq_mul (n := n) h₁ hsrc hsrc₁
    rw [hκeq b i s (hbsm i) (hint i s) (hcore i s), hκeq b' i s (hbsm' i) (hint' i s) (hcore' i s)]
    calc (0 : ℝ) < κ * κ * (c * (twistDet p e b i s * twistDet p e b' i s)) :=
          mul_pos (mul_self_pos.2 hκ) hpos
      _ = _ := by ring
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ → Set ℝ, U = fun c => {s | ∀ e ψ, IsFibreChart o p e ψ →
      D i s ∈ e.source → 0 < c * (twistDet p e b i s * twistDet p e b' i s)} := ⟨_, rfl⟩
  have hUmem : ∀ c s, s ∈ U c ↔ ∀ e ψ, IsFibreChart o p e ψ → D i s ∈ e.source →
      0 < c * (twistDet p e b i s * twistDet p e b' i s) := fun c s => by rw [hUdef]; rfl
  have hchart : ∀ s, ∃ e ψ, IsFibreChart o p e ψ ∧ D i s ∈ e.source := fun s => by
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i (s, 0)) (hint i s)
    exact ⟨e, ψ, hψ, by rwa [hcore] at hsrc⟩
  have hopen : ∀ c, IsOpen (U c) := by
    intro c
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart s₀
    have hr : b i (s₀, 0) ∈ range ψ := hψ.mem_range _ (hint i s₀) (by rw [hcore]; exact hsrc)
    have hr' : b' i (s₀, 0) ∈ range ψ :=
      hψ.mem_range _ (hint' i s₀) (by rw [hcore']; exact hsrc)
    have hcont : ContinuousAt
        (fun s => c * (twistDet p e b i s * twistDet p e b' i s)) s₀ :=
      continuousAt_const.mul ((hψ.differentiableAt_twistDet hbsm i hr).continuousAt.mul
        (hψ.differentiableAt_twistDet hbsm' i hr').continuousAt)
    have hev1 : ∀ᶠ s in 𝓝 s₀, 0 < c * (twistDet p e b i s * twistDet p e b' i s) :=
      hcont.eventually (lt_mem_nhds ((hUmem c s₀).1 hs₀ e ψ hψ hsrc))
    have hev2 : ∀ᶠ s in 𝓝 s₀, D i s ∈ e.source :=
      (D.contMDiff i).continuous.continuousAt.eventually (e.open_source.mem_nhds hsrc)
    filter_upwards [hev1, hev2] with s h1 h2
    exact (hUmem c s).2 (hA c s e ψ hψ h2 h1)
  have hcover : ∀ s, s ∈ U 1 ∨ s ∈ U (-1) := by
    intro s
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart s
    rcases lt_or_gt_of_ne (mul_ne_zero (hnz e ψ hψ i s hsrc) (hnz' e ψ hψ i s hsrc)) with h | h
    · exact Or.inr ((hUmem _ s).2 (hA (-1) s e ψ hψ hsrc (by linarith)))
    · exact Or.inl ((hUmem _ s).2 (hA 1 s e ψ hψ hsrc (by linarith)))
  have hdisj : Disjoint (U 1) (U (-1)) := by
    rw [Set.disjoint_left]
    intro s h1 h2
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart s
    have h3 := (hUmem _ s).1 h1 e ψ hψ hsrc
    have h4 := (hUmem _ s).1 h2 e ψ hψ hsrc
    linarith
  rcases isPreconnected_univ.subset_or_subset (hopen 1) (hopen (-1)) hdisj
    (fun s _ => hcover s) with h | h
  · exact ⟨1, Or.inl rfl, fun e ψ hψ s hsrc => (hUmem _ s).1 (h (mem_univ s)) e ψ hψ hsrc⟩
  · exact ⟨-1, Or.inr rfl, fun e ψ hψ s hsrc => (hUmem _ s).1 (h (mem_univ s)) e ψ hψ hsrc⟩

/-! ### Two families of bands of one diagram are compatible -/

/-- **Two families of bands realising one marked diagram are compatible**, in the sense of
`IsCompatible`, after turning over the bands of the second family whose shadows lie on the other
side of the curves of the diagram. -/
theorem exists_isCompatible_of_isRealizationBand [T2Space M] [IsManifold J ∞ F]
    (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) {s₀ : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s₀) {b b' : Fin n → ℝ × ℝ → M}
    (hb : IsRealizationBand D o p b) (hb' : IsRealizationBand D o p b') :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      IsCompatible D o p b fun i q => b' i (q.1, ε i * q.2) := by
  have hp : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hsec := hps.isSectioned
  have hgerm := hb.1.isTwistedBandGerm
  have hgerm' := hb'.1.isTwistedBandGerm
  have hsign : ∀ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ e ψ, IsFibreChart o p e ψ → ∀ s,
      D i s ∈ e.source → 0 < c * (twistDet p e b i s * twistDet p e b' i s) := fun i =>
    exists_sign_forall_twistDet_mul_pos hp hgerm.1 hgerm'.1 hgerm.2.2.2.2 hgerm'.2.2.2.2
      hb.2.1 hb'.2.1
      (fun e ψ hψ i s hsrc => twistDet_ne_zero_of_isRealizationBand hsec hb hψ i hsrc)
      (fun e ψ hψ i s hsrc => twistDet_ne_zero_of_isRealizationBand hsec hb' hψ i hsrc) i
  choose ε hε hpos using hsign
  refine ⟨ε, hε, hgerm, (hb'.1.flip hε).isTwistedBandGerm, fun i => ?_, hb.isMarkedShadow, ?_,
    fun e ψ hψ i s hsrc => ?_⟩
  · -- the types of the bands
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i (0, 0)) (hgerm.2.2.2.2 i 0)
    rw [hb.2.1] at hsrc
    have hsrc2 : D i (0 + 2 * Real.pi) ∈ e.source := by rw [D.periodic i 0]; exact hsrc
    have h0 := hpos i e ψ hψ 0 hsrc
    have h2 := hpos i e ψ hψ (0 + 2 * Real.pi) hsrc2
    rcases hb.1.2.1 i with hA | hB <;> rcases hb'.1.2.1 i with hA' | hB'
    · exact Or.inl ⟨hA, fun s u => hA' s (ε i * u)⟩
    · exfalso
      rw [twistDet_add_of_periodic hA, twistDet_add_of_antiperiodic hB'] at h2
      have h3 : ε i * (twistDet p e b i 0 * -twistDet p e b' i 0) =
          -(ε i * (twistDet p e b i 0 * twistDet p e b' i 0)) := by ring
      rw [h3] at h2
      linarith
    · exfalso
      rw [twistDet_add_of_antiperiodic hB, twistDet_add_of_periodic hA'] at h2
      have h3 : ε i * (-twistDet p e b i 0 * twistDet p e b' i 0) =
          -(ε i * (twistDet p e b i 0 * twistDet p e b' i 0)) := by ring
      rw [h3] at h2
      linarith
    · refine Or.inr ⟨hB, fun s u => ?_⟩
      show b' i (s + 2 * Real.pi, ε i * u) = b' i (s, ε i * -u)
      rw [mul_neg]
      exact hB' s (ε i * u)
  · -- the cores of the second family are not changed
    have h1 : (fun i s => b' i (s, ε i * 0)) = fun i s => b' i (s, 0) := by
      funext i s
      rw [mul_zero]
    show IsMarkedShadow o p (fun i s => b' i (s, ε i * 0)) D
    rw [h1]
    exact hb'.isMarkedShadow
  · rw [twistDet_flip]
    have h1 := hpos i e ψ hψ s hsrc
    have h2 : twistDet p e b i s * (ε i * twistDet p e b' i s) =
        ε i * (twistDet p e b i s * twistDet p e b' i s) := by ring
    rw [h2]
    exact h1

/-! ### The isotopy, chart by chart -/

variable [T2Space M] [T2Space F] {G g' : Fin n → ℝ × ℝ → M}

/-- **Compatible families have the same thin bands up to isotopy.**  If the families `G` and
`g'` of germs of bands are compatible over a marked diagram, the thin bands of `G` are carried
to the thin bands of `g'` by ambient isotopies. -/
theorem thinCarries_of_isCompatible (hE : Module.finrank ℝ E = 3) (hp : IsFibred o p)
    (hc : IsCompatible D o p G g') : ThinCarries I G g' := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- a fibre chart about every point of the diagram
  have hchart : ∀ x : Fin n × ℝ, ∃ e ψ, IsFibreChart o p e ψ ∧ D x.1 x.2 ∈ e.source := by
    intro x
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp (G x.1 (x.2, 0)) (hc.1.2.2.2.2 x.1 x.2)
    exact ⟨e, ψ, hψ, by rwa [hc.2.2.2.1.1] at hsrc⟩
  choose ex ψx hx hxsrc using hchart
  obtain ⟨O, hOdef⟩ : ∃ O : Fin n × ℝ → Set F, O = fun x =>
      (ex x).source ∩ (ex x) ⁻¹' Metric.ball (ex x (D x.1 x.2)) 1 := ⟨_, rfl⟩
  have hOmem : ∀ x y, y ∈ O x ↔
      y ∈ (ex x).source ∧ ex x y ∈ Metric.ball (ex x (D x.1 x.2)) 1 := fun x y => by
    rw [hOdef]
    rfl
  have hO : ∀ x, IsOpen (O x) := fun x => by
    rw [hOdef]
    exact (ex x).isOpen_inter_preimage Metric.isOpen_ball
  have hself : ∀ x, D x.1 x.2 ∈ O x := fun x =>
    (hOmem x _).2 ⟨hxsrc x, Metric.mem_ball_self one_pos⟩
  -- one chart after the other
  have hind : ∀ T : Finset (Fin n × ℝ), ∃ G₁ : Fin n → ℝ × ℝ → M, IsCompatible D o p G₁ g' ∧
      ThinCarries I G G₁ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ T, ∀ j t τ, |τ| ≤ δ → D j t ∈ O x →
        G₁ j (t, τ) = g' j (t, τ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨G, hc, ThinCarries.refl G, 1, one_pos, fun x hx => absurd hx (by simp)⟩
    | insert x T _ ih =>
      obtain ⟨G₁, hc₁, hthin₁, δ, hδ, hagree⟩ := ih
      let lam : ContDiffBump (ex x (D x.1 x.2)) := ⟨1, 2, one_pos, one_lt_two⟩
      obtain ⟨G₂, hc₂, hthin₂, hkeep, δ₂, hδ₂, hnew⟩ := exists_step hE hp hc₁ (hx x)
        lam.contDiff lam.hasCompactSupport (fun v => ⟨lam.nonneg, lam.le_one⟩)
      refine ⟨G₂, hc₂, hthin₁.trans hthin₂, min δ δ₂, lt_min hδ hδ₂, fun y hy j t τ hτ hD => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hyT
      · have hD' := (hOmem _ _).1 hD
        exact hnew j t τ (hτ.trans (min_le_right _ _)) hD'.1
          (lam.one_of_mem_closedBall (Metric.ball_subset_closedBall hD'.2))
      · exact hkeep j (t, τ) (hagree y hyT j t τ (hτ.trans (min_le_left _ _)) hD)
  -- finitely many charts cover the diagram
  have hcover : ∀ j, ∃ T : Finset (Fin n × ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∃ x ∈ T, D j t ∈ O x := by
    intro j
    obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover (fun x : Fin n × ℝ => D j ⁻¹' O x)
      (fun x => (hO x).preimage (D.contMDiff j).continuous)
      (fun t _ => mem_iUnion.2 ⟨(j, t), hself (j, t)⟩)
    refine ⟨T, fun t ht => ?_⟩
    have h1 := hT ht
    simp only [mem_iUnion, exists_prop] at h1
    exact h1
  choose Tj hTj using hcover
  obtain ⟨G₁, hc₁, hthin, δ, hδ, hagree⟩ := hind (Finset.univ.biUnion Tj)
  refine hthin.trans (thinCarries_of_eqOn hδ fun j t τ hτ => ?_)
  have hmem : toIcoMod hT 0 t ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := toIcoMod_mem_Ico hT 0 t
  rw [zero_add] at hmem
  have ht0 : t = toIcoMod hT 0 t + (toIcoDiv hT 0 t : ℤ) * (2 * Real.pi) := by
    have := toIcoMod_add_toIcoDiv_zsmul hT 0 t
    rw [zsmul_eq_mul] at this
    exact this.symm
  have hDt : D j (toIcoMod hT 0 t) = D j t := by
    conv_rhs => rw [ht0]
    exact ((D.periodic j).int_mul (toIcoDiv hT 0 t) (toIcoMod hT 0 t)).symm
  obtain ⟨x, hxT, hxO⟩ := hTj j (toIcoMod hT 0 t) ⟨hmem.1, hmem.2.le⟩
  exact hagree x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hxT⟩) j t τ hτ (by rwa [← hDt])

/-! ### Uniqueness of the framed link of a marked diagram -/

/-- **Two families of bands realising one marked diagram are carried one to the other**, after
turning over some of the bands of the second family: on the base of an `I`-bundle with zero
section over a surface, if the families of bands `b` and `b'` realise the same marked diagram,
then there are signs `ε i = ±1` and a compactly supported diffeotopy of the three-manifold which
carries the point `b i (s, t)` to the point `b' i (s, ε i * t)`, for all `i`, `s` and
`|t| ≤ 1`. -/
theorem exists_bandCarries_of_isRealizationBand [IsManifold J ∞ F]
    (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s₀ : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s₀) {D : MarkedDiagram J F n}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b)
    (hb' : IsRealizationBand D o p b') :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      BandCarries I b fun i q => b' i (q.1, ε i * q.2) := by
  have hp : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  obtain ⟨ε, hε, hc⟩ := exists_isCompatible_of_isRealizationBand hE hE' hps hb hb'
  refine ⟨ε, hε, ?_⟩
  have hthin := thinCarries_of_isCompatible hE hp hc
  unfold BandCarries
  rw [strips_eq]
  exact hthin.isotopyCarries hE hb.1 (hb'.1.flip hε)

end MarkedDiagram

end Diagram
