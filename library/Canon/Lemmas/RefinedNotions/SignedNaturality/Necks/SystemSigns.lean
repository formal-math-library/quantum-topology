/-
Two normalised systems of signs differ by signs of the ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSignBasic

/-!
# Comparing systems of signs

Two systems of signs of the normal forms on the strip differ by a sign for each pair of ends.  It
multiplies under gluing, so it is the product of signs of the two ends, and insertions of zeros
keep it, so these signs do not change under whole turns.  Systems on the triangle over them differ
by one sign and the signs of the three ends.

## Main results

* `RefinedNotions.SignedNecks.exists_systemSigns`: systems on the strip.
* `RefinedNotions.SignedNecks.exists_triangleSystemSigns_of_laws`: systems on the triangle.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {s s' s₁ s₂ s₃ : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- The signs `μ` of the ends turn the system `s` into `s'`, and whole turns keep them. -/
def IsSystemSign (s s' : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d) (μ : (Fin d → ℝ) → ℤˣ) :
    Prop :=
  (∀ (k : ℤ) (a), IsGeneric a → μ (shiftEnd k a) = μ a) ∧
    ∀ a b, IsGeneric a → IsGeneric b → ∀ S f, IsPotential a b S → IsModelFraming f S →
      s' a b S f = μ a * μ b * s a b S f

/-- Signs that differ by the factors `x` and `y` from one value that is not zero agree. -/
theorem units_eq_of_mul_eq {x y : ℤˣ} {z : ℤ} (hz : z = 1 ∨ z = -1) (h : (x : ℤ) * z = y * z) :
    x = y :=
  Units.ext (mul_right_cancel₀ (by rcases hz with rfl | rfl <;> norm_num) h)

/-- **Two normalised systems of signs** differ by signs of the ends, which whole turns keep. -/
theorem exists_systemSigns [NeZero d] (hs : IsSignSystem s) (hn : IsNormalised s)
    (hs' : IsSignSystem s') (hn' : IsNormalised s') : ∃ μ, IsSystemSign s s' μ := by
  have hex : ∀ a, IsGeneric a → ∀ b, IsGeneric b → ∃ η : ℤˣ, ∀ S f, IsPotential a b S →
      IsModelFraming f S → s' a b S f = η * s a b S f := fun a ha b hb => by
    obtain ⟨η, hη, h⟩ := (hs.isModelSign a b ha hb).exists_eq_mul (stripModel d) ha hb
      (hs'.isModelSign a b ha hb)
    obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
    exact ⟨u, h⟩
  choose! l hl using hex
  have hone : ∀ {a b : Fin d → ℝ}, IsGeneric a → IsGeneric b → ∀ {S f}, IsPotential a b S →
      IsModelFraming f S → s a b S f = 1 ∨ s a b S f = -1 := fun ha hb _ _ hS hf =>
    (hs.isModelSign _ _ ha hb).eq_one_or _ _ hS hf
  have hmul : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → l a c = l a b * l b c := by
    intro a b c ha hb hc
    obtain ⟨S, f, -, hS, hR, hf, -⟩ := exists_static_framed_windowed ha hb
    obtain ⟨S', f', -, hS', hR', hf', -⟩ := exists_static_framed_windowed hb hc
    obtain ⟨T, hT⟩ := hs.glue a b c ha hb hc 1 S S' f f' hS hR hS' hR' hf hf'
    obtain ⟨T', hT'⟩ := hs'.glue a b c ha hb hc 1 S S' f f' hS hR hS' hR' hf hf'
    set L := max (max T T') 2
    obtain ⟨hF, e⟩ := hT L ((le_max_left _ _).trans (le_max_left _ _))
    have e' := (hT' L ((le_max_right _ _).trans (le_max_left _ _))).2
    have hg := hS.glue hR hS' hR' (show |1| < L by
      rw [abs_one]; linarith [le_max_right (max T T') 2])
    refine units_eq_of_mul_eq (hone ha hc hg hF) ?_
    rw [← hl a ha c hc _ _ hg hF, e', e, hl a ha b hb S f hS hf, hl b hb c hc S' f' hS' hf']
    push_cast
    ring
  have hturn : ∀ a b, IsGeneric a → IsGeneric b → l a (shiftEnd 1 b) = l a b := by
    intro a b ha hb
    have h := isInsertion_normal a b (p := ((1 / 2, 0) : ℝ × ℝ)) (by norm_num)
    obtain ⟨f, Q, hf, hQ⟩ := h.exists_framing_isLift ha hb
    have hg := h.isFraming_of_isLift ha hb hf hQ
    have e := hn a b ha hb 1 _ _ _ _ _ h f Q hf hQ
    have e' := hn' a b ha hb 1 _ _ _ _ _ h f Q hf hQ
    have hb' : IsGeneric (shiftEnd 1 b) := isGeneric_shiftEnd 1 hb
    have hP := h.potential'
    simp only [Nat.cast_one, one_mul] at e e' hP
    refine units_eq_of_mul_eq (hone ha hb h.potential hf) ?_
    rw [← hl a ha b hb _ _ h.potential hf, ← e', hl a ha _ hb' _ _ hP hg, e]
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  have hself : ∀ a, IsGeneric a → l a a = 1 := fun a ha => by
    have h := hmul a a a ha ha ha
    rwa [eq_comm, mul_eq_left] at h
  refine ⟨l o, fun k a ha => ?_, fun a b ha hb S f hS hf => ?_⟩
  · induction k with
    | zero => rw [shiftEnd_zero]
    | succ n ih =>
      rw [← ih, add_comm, ← shiftEnd_add]
      exact hturn o _ ho (isGeneric_shiftEnd _ ha)
    | pred n ih =>
      rw [← ih, ← hturn o _ ho (isGeneric_shiftEnd _ ha), shiftEnd_add]
      congr 2
      ring
  · have h₁ := hmul a o b ha ho hb
    have h₂ := hmul o a o ho ha ho
    rw [hself o ho] at h₂
    have h₃ : l a o = l o a := by
      rw [← Int.units_inv_eq_self (l o a)]
      exact eq_inv_of_mul_eq_one_right h₂.symm
    rw [hl a ha b hb S f hS hf, h₁, h₃]
    push_cast
    ring

section Triangle

variable {a a' b b' c c' : Fin d → ℝ} {t t' σ σ' : SignFunction d} {κ η : ℤ}

/-- A changed orientation of the strip at the first corner. -/
theorem isIncomingSign_strip (h : IsIncomingSign a' a b c t σ σ' κ)
    (ht : ∀ S f, IsPotential a' a S → IsModelFraming f S → t S f = η * t' S f) :
    IsIncomingSign a' a b c t' σ σ' (κ * η) := fun R S' S f' f hS' hR' hS hR hf' hf => by
  obtain ⟨T, hT⟩ := h R S' S f' f hS' hR' hS hR hf' hf
  exact ⟨T, fun x hx => ⟨(hT x hx).1, by rw [(hT x hx).2, ht S' f' hS' hf']; ring⟩⟩

/-- A changed orientation of the strip at the last corner. -/
theorem isOutgoingSign_strip (h : IsOutgoingSign a b c c' σ t σ' κ)
    (ht : ∀ S f, IsPotential c c' S → IsModelFraming f S → t S f = η * t' S f) :
    IsOutgoingSign a b c c' σ t' σ' (κ * η) := fun R S S' f f' hS hR hS' hR' hf hf' => by
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' hR' hf hf'
  exact ⟨T, fun x hx => ⟨(hT x hx).1, by rw [(hT x hx).2, ht S' f' hS' hf']; ring⟩⟩

/-- A changed orientation of the strip at the middle corner. -/
theorem isCornerSign_strip (h : IsCornerSign b' b a c t σ σ' κ)
    (ht : ∀ S f, IsPotential b' b S → IsModelFraming f S → t S f = η * t' S f) :
    IsCornerSign b' b a c t' σ σ' (κ * η) := fun R S S' f f' hS hR hS' hR' hf hf' => by
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' hR' hf hf'
  exact ⟨T, fun x hx => ⟨(hT x hx).1, by rw [(hT x hx).2, ht S' f' hS' hf']; ring⟩⟩

/-- **Signs on the triangle over three systems on the strip** that are glued to them at the three
corners differ from a system on the triangle by one sign and the signs of the three ends. -/
theorem exists_triangleSystemSigns_of_laws (hs : IsSignSystem s) (h : IsTriangleSignSystem s sgn)
    {μ₁ μ₂ μ₃ : (Fin d → ℝ) → ℤˣ} (h₁ : IsSystemSign s s₁ μ₁) (h₂ : IsSystemSign s s₂ μ₂)
    (h₃ : IsSystemSign s s₃ μ₃) (hM : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign a b c (sgn' a b c))
    (hin : ∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsIncomingSign a' a b c (s₁ a' a) (sgn' a b c) (sgn' a' b c) 1)
    (hcor : ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
      IsCornerSign b' b a c (s₂ b' b) (sgn' a b c) (sgn' a b' c) 1)
    (hout : ∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
      IsOutgoingSign a b c c' (sgn' a b c) (s₃ c c') (sgn' a b c') 1) :
    ∃ κ : ℤˣ, ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S f,
      IsTrianglePotential a b c S → IsTriangleFraming f S →
        sgn' a b c S f = κ * μ₁ a * μ₂ b * μ₃ c * sgn a b c S f := by
  have hex : ∀ a, IsGeneric a → ∀ b, IsGeneric b → ∀ c, IsGeneric c → ∃ η : ℤˣ, ∀ S f,
      IsTrianglePotential a b c S → IsTriangleFraming f S → sgn' a b c S f = η * sgn a b c S f :=
    fun a ha b hb c hc => by
      obtain ⟨η, hη, h'⟩ :=
        (h.isModelSign a b c ha hb hc).exists_eq_mul ha hb hc (hM a b c ha hb hc)
      obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
      exact ⟨u, h'⟩
  choose! l hl using hex
  have hu : ∀ {x y z w : ℤˣ}, (1 : ℤ) * (z * w) = x * 1 * y → x = z * w * y := fun {x y z w} e => by
    have e' : z * w = x * y := Units.ext (by push_cast; linarith)
    rw [e', mul_assoc, Int.units_mul_self, mul_one]
  have k₁ : ∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      l a' b c = μ₁ a' * μ₁ a * l a b c := fun a' a b c ha' ha hb hc =>
    hu ((isIncomingSign_strip (hin a' a b c ha' ha hb hc) (h₁.2 a' a ha' ha)).unique
      ((h.incoming a' a b c ha' ha hb hc).scale (Int.isUnit_iff.1 (l a b c).isUnit)
        (hl a ha b hb c hc) (hl a' ha' b hb c hc)) ha' ha hb hc (hs.isModelSign a' a ha' ha)
      (hM a b c ha hb hc))
  have k₂ : ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
      l a b' c = μ₂ b' * μ₂ b * l a b c := fun b' b a c hb' hb ha hc =>
    hu ((isCornerSign_strip (hcor b' b a c hb' hb ha hc) (h₂.2 b' b hb' hb)).unique
      ((h.corner b' b a c hb' hb ha hc).scale (Int.isUnit_iff.1 (l a b c).isUnit)
        (hl a ha b hb c hc) (hl a ha b' hb' c hc)) hb' hb ha hc (hs.isModelSign b' b hb' hb)
      (hM a b c ha hb hc))
  have k₃ : ∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
      l a b c' = μ₃ c * μ₃ c' * l a b c := fun a b c c' ha hb hc hc' =>
    hu ((isOutgoingSign_strip (hout a b c c' ha hb hc hc') (h₃.2 c c' hc hc')).unique
      ((h.outgoing a b c c' ha hb hc hc').scale (Int.isUnit_iff.1 (l a b c).isUnit)
        (hl a ha b hb c hc) (hl a ha b hb c' hc')) ha hb hc hc' (hs.isModelSign c c' hc hc')
      (hM a b c ha hb hc))
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  refine ⟨μ₁ o * μ₂ o * μ₃ o * l o o o, fun a b c ha hb hc S f hS hf => ?_⟩
  rw [hl a ha b hb c hc S f hS hf, k₁ a o b c ha ho hb hc, k₂ b o o c hb ho ho hc,
    k₃ o o o c ho ho ho hc]
  push_cast
  ring

end Triangle

end RefinedNotions.SignedNecks

end
