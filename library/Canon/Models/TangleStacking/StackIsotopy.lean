import Canon.Models.TangleStacking.AmbientMove

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The squeeze of heights into the lower half: `(x, y, h) ↦ (x, y, h / 2)`. -/
def lowSq (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2 / 2)

/-- The inverse of the lower squeeze: `(x, y, h) ↦ (x, y, 2 h)`. -/
def lowUnsq (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2)

/-- The squeeze of heights into the upper half: `(x, y, h) ↦ (x, y, (1 + h) / 2)`. -/
def upSq (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, (1 + p.2.2) / 2)

/-- The inverse of the upper squeeze: `(x, y, h) ↦ (x, y, 2 h - 1)`. -/
def upUnsq (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2 - 1)

/-- The lower squeeze is smooth. -/
theorem contDiff_lowSq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lowSq :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.div_const 2))

/-- The inverse of the lower squeeze is smooth. -/
theorem contDiff_lowUnsq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lowUnsq :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))

/-- The upper squeeze is smooth. -/
theorem contDiff_upSq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) upSq :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_const.add contDiff_snd.snd).div_const 2))

/-- The inverse of the upper squeeze is smooth. -/
theorem contDiff_upUnsq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) upUnsq :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((contDiff_const.mul contDiff_snd.snd).sub contDiff_const))

/-- The lower squeeze undoes its inverse. -/
@[simp] theorem lowSq_lowUnsq (p : ℝ × ℝ × ℝ) : lowSq (lowUnsq p) = p := by
  simp only [lowSq, lowUnsq]
  ext <;> simp

/-- The inverse of the lower squeeze undoes it. -/
@[simp] theorem lowUnsq_lowSq (p : ℝ × ℝ × ℝ) : lowUnsq (lowSq p) = p :=
  Prod.ext rfl (Prod.ext rfl (by show 2 * (p.2.2 / 2) = p.2.2; ring))

/-- The upper squeeze undoes its inverse. -/
@[simp] theorem upSq_upUnsq (p : ℝ × ℝ × ℝ) : upSq (upUnsq p) = p :=
  Prod.ext rfl (Prod.ext rfl (by show (1 + (2 * p.2.2 - 1)) / 2 = p.2.2; ring))

/-- The inverse of the upper squeeze undoes it. -/
@[simp] theorem upUnsq_upSq (p : ℝ × ℝ × ℝ) : upUnsq (upSq p) = p :=
  Prod.ext rfl (Prod.ext rfl (by show 2 * ((1 + p.2.2) / 2) - 1 = p.2.2; ring))

/-- The isotopy `φ` conjugated by a map `S` with inverse `S'`: `(t, p) ↦ S (φ (t, S' p))`. -/
def conjIso (S S' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (q : ℝ × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  S (φ (q.1, S' q.2))

/-- The isotopy of a stacking: the upper factor's isotopy squeezed into `[½, 1]`, followed by the
lower factor's isotopy squeezed into `[0, ½]`. -/
def stackIso (φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (q : ℝ × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  conjIso lowSq lowUnsq φ₁ (q.1, conjIso upSq upUnsq φ₂ q)

/-- A conjugated isotopy is smooth. -/
theorem contDiff_conjIso {S S' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hS' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S')
    {φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (conjIso S S' φ) :=
  hS.comp (hφ.comp (contDiff_fst.prodMk (hS'.comp contDiff_snd)))

/-- The isotopy of a stacking is smooth. -/
theorem contDiff_stackIso {φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (hφ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₁) (hφ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₂) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stackIso φ₁ φ₂) :=
  (contDiff_conjIso contDiff_lowSq contDiff_lowUnsq hφ₁).comp
    (contDiff_fst.prodMk (contDiff_conjIso contDiff_upSq contDiff_upUnsq hφ₂))

/-- The isotopy of a stacking is the identity at time zero. -/
theorem stackIso_zero {φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (h₁ : ∀ p, φ₁ (0, p) = p)
    (h₂ : ∀ p, φ₂ (0, p) = p) (p : ℝ × ℝ × ℝ) : stackIso φ₁ φ₂ (0, p) = p := by
  simp only [stackIso, conjIso, h₁, h₂, upSq_upUnsq, lowSq_lowUnsq]

/-- The isotopy of a stacking has a smooth inverse at every time. -/
theorem stackIso_inverse {φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (h₁ : ∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (φ₁ (t, p)) = p) ∧ ∀ p, φ₁ (t, ψ p) = p)
    (h₂ : ∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (φ₂ (t, p)) = p) ∧ ∀ p, φ₂ (t, ψ p) = p) (t : ℝ) :
    ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (stackIso φ₁ φ₂ (t, p)) = p) ∧ ∀ p, stackIso φ₁ φ₂ (t, ψ p) = p := by
  obtain ⟨ψ₁, hψ₁, l₁, r₁⟩ := h₁ t
  obtain ⟨ψ₂, hψ₂, l₂, r₂⟩ := h₂ t
  refine ⟨fun p => upSq (ψ₂ (upUnsq (lowSq (ψ₁ (lowUnsq p))))),
    contDiff_upSq.comp (hψ₂.comp (contDiff_upUnsq.comp (contDiff_lowSq.comp
      (hψ₁.comp contDiff_lowUnsq)))), fun p => ?_, fun p => ?_⟩
  · simp only [stackIso, conjIso, lowUnsq_lowSq, l₁, lowSq_lowUnsq, upUnsq_upSq, l₂,
      upSq_upUnsq]
  · simp only [stackIso, conjIso, upUnsq_upSq, r₂, upSq_upUnsq, lowUnsq_lowSq, r₁,
      lowSq_lowUnsq]

variable {φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
  (hfix₁ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ₁ (t, p) = p)
  (hfix₂ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ₂ (t, p) = p)

include hfix₁ hfix₂ in
/-- The isotopy of a stacking is the identity near the two planes (within `ε / 2`). -/
theorem stackIso_fix (t : ℝ) (p : ℝ × ℝ × ℝ) (hp : p.2.2 < ε / 2 ∨ 1 - ε / 2 < p.2.2) :
    stackIso φ₁ φ₂ (t, p) = p := by
  have hup : conjIso upSq upUnsq φ₂ (t, p) = p := by
    simp only [conjIso]
    rw [hfix₂ t _ ?_, upSq_upUnsq]
    simp only [upUnsq]
    rcases hp with hp | hp
    · left
      linarith
    · right
      linarith
  show conjIso lowSq lowUnsq φ₁ (t, conjIso upSq upUnsq φ₂ (t, p)) = p
  rw [hup]
  simp only [conjIso]
  rw [hfix₁ t _ ?_, lowSq_lowUnsq]
  simp only [lowUnsq]
  rcases hp with hp | hp
  · left
    linarith
  · right
    linarith

include hε hfix₂ in
/-- At time one the isotopy of a stacking acts on the lower half as `φ₁`, read through the
squeeze. -/
theorem stackIso_one_lowSq (x : ℝ × ℝ × ℝ) (hx : x.2.2 ≤ 1) :
    stackIso φ₁ φ₂ (1, lowSq x) = lowSq (φ₁ (1, x)) := by
  have hup : conjIso upSq upUnsq φ₂ (1, lowSq x) = lowSq x := by
    simp only [conjIso]
    rw [hfix₂ 1 _ ?_, upSq_upUnsq]
    left
    simp only [upUnsq, lowSq]
    linarith
  show conjIso lowSq lowUnsq φ₁ (1, conjIso upSq upUnsq φ₂ (1, lowSq x)) = _
  rw [hup]
  simp only [conjIso, lowUnsq_lowSq]

include hε hfix₁ hfix₂ in
/-- At time one the isotopy of a stacking acts on the upper half as `φ₂`, read through the
squeeze. -/
theorem stackIso_one_upSq (hinj : Function.Injective fun p => φ₂ (1, p)) (x : ℝ × ℝ × ℝ)
    (hx : 0 ≤ x.2.2) : stackIso φ₁ φ₂ (1, upSq x) = upSq (φ₂ (1, x)) := by
  have hpos : 0 ≤ (φ₂ (1, x)).2.2 := by
    by_cases h : (φ₂ (1, x)).2.2 < ε
    · have := eq_of_near (F := fun p => φ₂ (1, p)) hinj (fun p hp => hfix₂ 1 p hp) x (Or.inl h)
      rw [show φ₂ (1, x) = x from this]
      exact hx
    · push Not at h
      linarith
  simp only [stackIso, conjIso, upUnsq_upSq]
  rw [hfix₁ 1 _ ?_, lowSq_lowUnsq]
  right
  simp only [lowUnsq, upSq]
  linarith

end TangleStacking
