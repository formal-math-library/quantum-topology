/-
The sign of a family of bands glued from pieces.
-/
import Canon.Lemmas.Perm.CycleSignIterate
import Canon.Lemmas.Skein.FrameSign.Band
import Canon.Lemmas.Skein.FrameSign.NecklaceCore

/-!
# The sign of a necklace of pieces

A family of bands glued from pieces (`Skein.PieceGluing.bandMap`) has one band for each cycle of
the permutation `ν` that sends each piece to the next one, and each band runs through the pieces
of its cycle at constant speed.  The frame of a band for a parallelization does not see a
change of constant speed, so the closed curve of frames of a band is made of the curves of
frames of its pieces, and the sign of the family of bands (`Skein.FrameSign.linkSignOf`) is
computed from the signs of the curves of frames of the pieces.

## Main results

* `Skein.FrameSign.bandFrame_eq_of_eventually_eq`: the frame of a band does not change when the
  band is run through at another constant speed.
* `Skein.FrameSign.linkSignOf_eq_of_pieces`: the sign of a necklace of pieces with `n` bands is
  `(-1) ^ n` times the product of the signs of the curves of frames of the pieces.
* `Skein.FrameSign.linkSignOf_eq_sign_mul_prod`: the same sign is the sign of the permutation
  `ν` times the product of the opposites of the signs of the curves of frames of the pieces.
-/

open Set Function FundamentalGroup

open scoped Topology Manifold ContDiff

noncomputable section

namespace Skein

namespace FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- The frame of a band does not change when the band is run through at another constant
speed: if `β'` is `β` near `q` after the change `x = a + w s`, `w > 0`, of the lengthwise
parameter, and `β'` is differentiable at `q`, then the frame of `β'` at `q` is the frame of `β`
at the corresponding point. -/
theorem bandFrame_eq_of_eventually_eq (hτ : IsParallelization J τ) {β β' : ℝ × ℝ → M} {a w : ℝ}
    (hw : 0 < w) {q : ℝ × ℝ} (hβ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β' q)
    (h : ∀ᶠ q' in 𝓝 q, β' q' = β (a + w * q'.1, q'.2)) :
    bandFrame J τ β' q = bandFrame J τ β (a + w * q.1, q.2) := by
  set θ : ℝ × ℝ → ℝ × ℝ := fun q' => (a + w * q'.1, q'.2) with hθdef
  set ψ : ℝ × ℝ → ℝ × ℝ := fun y => ((y.1 - a) / w, y.2) with hψdef
  have hψθ : ψ (θ q) = q := by
    simp only [hψdef, hθdef]
    refine Prod.ext ?_ rfl
    simp only
    field_simp
    ring
  have hθψ : ∀ y, θ (ψ y) = y := by
    intro y
    simp only [hψdef, hθdef]
    refine Prod.ext ?_ rfl
    simp only
    field_simp
    ring
  have hθ : HasFDerivAt θ
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul w).const_add a).prodMk hasFDerivAt_snd
  have hψc : ContinuousAt ψ (θ q) := by
    simp only [hψdef]
    fun_prop
  have hψd : DifferentiableAt ℝ ψ (θ q) := by
    simp only [hψdef]
    fun_prop
  -- `β` is `β' ∘ ψ` near `θ q`, hence differentiable there
  have hev : ∀ᶠ y in 𝓝 (θ q), β y = β' (ψ y) := by
    have h1 : ∀ᶠ y in 𝓝 (θ q), β' (ψ y) = β (θ (ψ y)) :=
      hψc.eventually (p := fun q' => β' q' = β (θ q')) (by rw [hψθ]; exact h)
    filter_upwards [h1] with y hy
    rw [hy, hθψ]
  have hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (θ q) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (β' ∘ ψ) (θ q) :=
      MDifferentiableAt.comp (θ q) (by rw [hψθ]; exact hβ') hψd.mdifferentiableAt
    exact h1.congr_of_eventuallyEq hev
  have hq : β' q = β (θ q) := h.self_of_nhds
  have hd : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) J β' q v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q) ((w * v.1, v.2) : ℝ × ℝ) := by
    intro v
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) J β' q = mfderiv 𝓘(ℝ, ℝ × ℝ) J (β ∘ θ) q :=
      Filter.EventuallyEq.mfderiv_eq h
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) J (β ∘ θ) q =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ q) :=
      mfderiv_comp q hβ hθ.differentiableAt.mdifferentiableAt
    rw [h1, h2, mfderiv_eq_fderiv, hθ.fderiv]
    rfl
  have hmk : ∀ (x y : M) (u v : E), x = y → u = v →
      τ (⟨x, u⟩ : TangentBundle J M) = τ (⟨y, v⟩ : TangentBundle J M) := by
    rintro x _ u _ rfl rfl
    rfl
  have e1 : τ ⟨β' q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β' q (1, 0)⟩ =
      w • τ ⟨β (θ q), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q) (1, 0)⟩ := by
    rw [← hτ.map_smul]
    refine hmk _ _ _ _ hq ?_
    rw [hd (1, 0)]
    have h1 : ((w * 1, 0) : ℝ × ℝ) = w • ((1, 0) : ℝ × ℝ) := by simp
    rw [h1]
    exact (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q)).map_smul w (1, 0)
  have e2 : τ ⟨β' q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β' q (0, 1)⟩ =
      τ ⟨β (θ q), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q) (0, 1)⟩ := by
    refine hmk _ _ _ _ hq ?_
    rw [hd (0, 1), mul_zero]
  unfold bandFrame
  rw [e1, e2]
  have h3 := flagFrame_smul_add (τ ⟨β (θ q), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q) (1, 0)⟩)
    (τ ⟨β (θ q), mfderiv 𝓘(ℝ, ℝ × ℝ) J β (θ q) (0, 1)⟩) hw 0 one_pos
  rwa [zero_smul, zero_add, one_smul] at h3

/-- **The sign of a necklace of pieces.**  Let finitely many pieces `R p`, of lengths `ℓ p`, each
continued by the piece `R (ν p)`, be given in a parallelized manifold, with a family of `n`
bands `b i` which are the bands of the chains of pieces starting at points `rep i`, one in each
cycle of `ν`.  The sign of the family of bands is `(-1) ^ n` times the product over the pieces
of the signs of the curves of frames of the pieces along their cores. -/
theorem linkSignOf_eq_of_pieces (hτ : IsParallelization J τ) {P : Type*} [Fintype P]
    {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {ν : Equiv.Perm P} {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') {b : Fin n → ℝ × ℝ → M}
    (hbf : IsBandFamily J b)
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = PieceGluing.bandMap R ℓ ν (rep i) (s, t)) :
    linkSignOf J τ b = (-1) ^ n * ∏ p, seg (fun x => bandFrame J τ (R p) (x, 0)) 0 (ℓ p) := by
  have hF : ∀ i, ContinuousOn (fun s : ℝ => bandFrame J τ (b i) (s, 0)) (Icc 0 1) := fun i =>
    (continuous_bandFrame_level hτ hbf i (by simp)).continuousOn
  have h1 : ∏ i, seg (fun s => bandFrame J τ (b i) (s, 0)) 0 1 =
      ∏ p, seg (fun x => bandFrame J τ (R p) (x, 0)) 0 (ℓ p) :=
    PieceGluing.prod_segValue_eq_prod ν hρ hℓ hjoin rep hrep1 hrep2 hb
      (F := fun i s => bandFrame J τ (b i) (s, 0)) (G := fun p x => bandFrame J τ (R p) (x, 0))
      (fun i p a w s hw hev =>
        bandFrame_eq_of_eventually_eq hτ hw ((hbf.1 i).mdifferentiableAt (by simp)) hev)
      hF
  rw [linkSignOf_eq, ← h1]
  rfl

/-- **The sign of a necklace of pieces, by the sign of the permutation.**  In the situation of
`Skein.FrameSign.linkSignOf_eq_of_pieces`, the sign of the family of bands is the sign of the
permutation `ν` that sends each piece to the next one, times the product over the pieces of the
opposites of the signs of the curves of frames of the pieces along their cores.  The number of
bands does not appear. -/
theorem linkSignOf_eq_sign_mul_prod (hτ : IsParallelization J τ) {P : Type*} [Fintype P]
    [DecidableEq P] {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {ν : Equiv.Perm P} {ρ : ℝ} (hρ : 0 < ρ)
    (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') {b : Fin n → ℝ × ℝ → M}
    (hbf : IsBandFamily J b)
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = PieceGluing.bandMap R ℓ ν (rep i) (s, t)) :
    linkSignOf J τ b =
      Equiv.Perm.sign ν * ∏ p, -seg (fun x => bandFrame J τ (R p) (x, 0)) 0 (ℓ p) := by
  rw [linkSignOf_eq_of_pieces hτ hρ hℓ hjoin rep hrep1 hrep2 hbf hb,
    Equiv.Perm.sign_eq_neg_one_pow_of_iterate ν rep hrep1 hrep2, Finset.prod_neg,
    Finset.card_univ, pow_add, mul_comm ((-1 : ℤˣ) ^ Fintype.card P), mul_assoc,
    ← mul_assoc ((-1 : ℤˣ) ^ Fintype.card P), ← mul_pow]
  simp

end FrameSign

end Skein
