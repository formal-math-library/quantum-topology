/-
The class of a cable turned any number of times about a vertical axis is a power of the twist
of its word.
-/
import Canon.Lemmas.Tangle.Ribbon.CableTwist
import Canon.Lemmas.Tangle.Ribbon.GraphBraidSets

/-!
# The class of a cable turned several times

A cable of strands over points of the line `y = 0` is turned rigidly about a vertical axis by a
phase that goes from `0` to `k` full turns, `k` an integer, and every strand carries the framing
that turns with the cable. The class of this framed tangle is the `k`-th power of the twist of
the word of the cable (`TangleB.FramedHom.Stacking.isClassOf_twistWordAut_zpow_spin`), and so
is the class of every framed tangle with the oriented image and the framing of the turned cable
(`TangleB.FramedHom.Stacking.isClassOf_twistWordAut_zpow_of_sets`).

* `FramedTangleB.freeEndIsotopic_spin_of_phase`: the tangle depends, up to isotopy with free
  ends, only on the number of turns;
* `TangleB.FramedHom.Stacking.isClassOf_comp_spin`: turning `k₂` times and then `k₁` times gives
  the composite of the classes;
* `TangleB.FramedHom.Stacking.isClassOf_strands_spin`: no turn gives the class of the vertical
  strands.
-/

open Set Autonomous.WordCat CategoryTheory MonoidalCategory
open scoped ContDiff

namespace TangleB

namespace RibbonCat

/-- The twist of a word, as an element of the group of automorphisms of the word; the product
of this group is the composition in the order of functions. -/
noncomputable def twistWordAut (w : List Bool) : Aut (ofList w) := twist.app (ofList w)

end RibbonCat

variable {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ}

/-- A cable turned rigidly by a phase that vanishes at the bottom and is a multiple of the full
turn at the top is a braid of graphs. -/
theorem IsCableConfig.isGraphBraid_of_phase (hc : IsCableConfig W A x) (hH : 0 < H) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) {k : ℤ} (h1 : φ H = k * (2 * Real.pi)) :
    IsGraphBraid W H (spinStrands A x fun _ => φ) :=
  hc.isGraphBraid hH (fun _ => hφ) (fun _ => by rw [h0, Real.sin_zero])
    (fun _ => by
      rw [h1]
      exact Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩)
    fun i j _ z _ => Or.inl rfl

/-- The phase of a turning cable gives a framing of it. -/
theorem isGraphFraming_of_phase {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) {k : ℤ}
    (h1 : φ H = k * (2 * Real.pi)) : IsGraphFraming H fun _ : Fin n => φ :=
  isGraphFraming_of_ends (fun _ => hφ) (fun _ => h0) fun _ => ⟨k, h1⟩

end TangleB

namespace FramedTangleB

open TangleB

variable {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ}

/-- **The turned cable depends only on the number of turns.** Two phases with the same values
at the bottom and at the top give turned cables that are isotopic with free ends. -/
theorem freeEndIsotopic_spin_of_phase (hc : IsCableConfig W A x) {φ φ' : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') (h0 : φ 0 = 0) (h0' : φ' 0 = 0) {k : ℤ}
    (h1 : φ H = k * (2 * Real.pi)) (h1' : φ' H = k * (2 * Real.pi)) (d : Fin n → Bool)
    (h : IsGraphBraid W H (spinStrands A x fun _ => φ))
    (hθ : IsGraphFraming H fun _ : Fin n => φ)
    (h' : IsGraphBraid W H (spinStrands A x fun _ => φ'))
    (hθ' : IsGraphFraming H fun _ : Fin n => φ') :
    (graphBraid h hθ d).FreeEndIsotopic (graphBraid h' hθ' d) :=
  freeEndIsotopic_spin hc hc h.height_pos (fun _ => hφ) (fun _ => hφ') (fun _ => hφ)
    (fun _ => hφ') (fun _ => h0) (fun _ => h0') (fun _ => ⟨k, h1, h1'⟩) (fun _ => h0)
    (fun _ => h0') (fun _ => ⟨k, h1, h1'⟩) (fun _ _ _ _ _ _ _ => Or.inl rfl) d h hθ h' hθ'

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ}

/-- **A cable that is not turned.** A cable turned by a phase that vanishes at the bottom and at
the top has the class of the vertical strands of its word. -/
theorem isClassOf_strands_spin (hc : IsCableConfig W A x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ H = 0) (h : IsGraphBraid W H (spinStrands A x fun _ => φ))
    (hθ : IsGraphFraming H fun _ : Fin n => φ) (d : Fin n → Bool) :
    (strands (List.ofFn d)).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  have hH := h.height_pos
  have h1' : φ H = (0 : ℤ) * (2 * Real.pi) := by
    rw [h1]
    simp
  have hz : (fun _ : ℝ => (0 : ℝ)) H = (0 : ℤ) * (2 * Real.pi) := by simp
  have b := hc.isGraphBraid_of_phase hH (contDiff_const (c := (0 : ℝ))) rfl hz
  have hX : (b.tangle d).IsMorseWord [] :=
    b.isMorseWord_tangle d [] List.Pairwise.nil (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      fun z _ _ i k hik => by
        have e : A + (x i - A) * Real.cos 0 = A + (x k - A) * Real.cos 0 := hik
        rw [Real.cos_zero] at e
        exact hc.strictMono.injective (by linarith)
  have hS := isClassOf_strands_of_isMorseWord_nil (FramedTangleB.graphBraid_isBlackboard b d) hX
  have hb : (FramedTangleB.graphBraid b (isGraphFraming_zero H) d).botWord = List.ofFn d := by
    show (b.tangle d).botWord = List.ofFn d
    refine b.botWord_tangle_ofFn d fun i k hik => ?_
    show A + (x i - A) * Real.cos 0 < A + (x k - A) * Real.cos 0
    rw [Real.cos_zero]
    linarith [hc.strictMono hik]
  rw [hb] at hS
  exact hS.of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_spin_of_phase hc contDiff_const hφ rfl h0 hz h1' d b
      (isGraphFraming_zero H) h hθ)

end FramedHom

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking) {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ}

/-- If the class `c` followed by `f`, and `f` followed by `g`, are both the class of the vertical
strands, then `c = g`. -/
theorem eq_of_comp_eq_strands {v : List Bool} {c f g : FramedHom v v}
    (h₁ : G.comp c f = strands v) (h₂ : G.comp f g = strands v) : c = g :=
  calc c = G.comp c (strands v) := (G.comp_strands c).symm
    _ = G.comp c (G.comp f g) := by rw [h₂]
    _ = G.comp (G.comp c f) g := (G.comp_assoc c f g).symm
    _ = G.comp (strands v) g := by rw [h₁]
    _ = g := G.strands_comp g

/-- **Turning a cable twice.** If `f` is the class of a cable turned `k₂` times and `g` the
class of the same cable turned `k₁` times, then the cable turned `k₂ + k₁` times has the class
of `f` followed by `g`. -/
theorem isClassOf_comp_spin {H₁ H₂ : ℝ} (hc : IsCableConfig W A x) (d : Fin n → Bool)
    {k₁ k₂ : ℤ} {φ₁ φ₂ φ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (hφ : ContDiff ℝ ∞ φ) (h₁0 : φ₁ 0 = 0) (h₂0 : φ₂ 0 = 0) (h0 : φ 0 = 0)
    (h₁1 : φ₁ H₁ = k₁ * (2 * Real.pi)) (h₂1 : φ₂ H₂ = k₂ * (2 * Real.pi))
    (h1 : φ (H₁ + H₂) = (k₂ + k₁ : ℤ) * (2 * Real.pi))
    (h₁ : IsGraphBraid W H₁ (spinStrands A x fun _ => φ₁))
    (hθ₁ : IsGraphFraming H₁ fun _ : Fin n => φ₁)
    (h₂ : IsGraphBraid W H₂ (spinStrands A x fun _ => φ₂))
    (hθ₂ : IsGraphFraming H₂ fun _ : Fin n => φ₂)
    (h : IsGraphBraid W (H₁ + H₂) (spinStrands A x fun _ => φ))
    (hθ : IsGraphFraming (H₁ + H₂) fun _ : Fin n => φ)
    {u v w : List Bool} {f : FramedHom u v} {g : FramedHom v w}
    (hf : f.IsClassOf (FramedTangleB.graphBraid h₂ hθ₂ d))
    (hg : g.IsClassOf (FramedTangleB.graphBraid h₁ hθ₁ d)) :
    (G.comp f g).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  have hH₁ := h₁.height_pos
  have hH₂ := h₂.height_pos
  -- a phase that makes `k₂` turns up to the height `H₂` and `k₁` turns above
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ, ψ = fun z =>
      k₂ * (2 * Real.pi) * Real.smoothTransition (z / H₂) +
        k₁ * (2 * Real.pi) * Real.smoothTransition ((z - H₂) / H₁) := ⟨_, rfl⟩
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [hψdef]
    exact (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const H₂))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const H₁)))
  have hψ0 : ψ 0 = 0 := by
    rw [hψdef]
    show k₂ * (2 * Real.pi) * Real.smoothTransition (0 / H₂) +
      k₁ * (2 * Real.pi) * Real.smoothTransition ((0 - H₂) / H₁) = 0
    rw [zero_div, Real.smoothTransition.zero, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hH₁.le)]
    ring
  have hψ2 : ψ H₂ = k₂ * (2 * Real.pi) := by
    rw [hψdef]
    show k₂ * (2 * Real.pi) * Real.smoothTransition (H₂ / H₂) +
      k₁ * (2 * Real.pi) * Real.smoothTransition ((H₂ - H₂) / H₁) = _
    rw [div_self hH₂.ne', sub_self, zero_div, Real.smoothTransition.zero,
      Real.smoothTransition.one]
    ring
  have hψ1 : ψ (H₁ + H₂) = (k₂ + k₁ : ℤ) * (2 * Real.pi) := by
    rw [hψdef]
    show k₂ * (2 * Real.pi) * Real.smoothTransition ((H₁ + H₂) / H₂) +
      k₁ * (2 * Real.pi) * Real.smoothTransition ((H₁ + H₂ - H₂) / H₁) = _
    rw [add_sub_cancel_right, div_self hH₁.ne', Real.smoothTransition.one,
      Real.smoothTransition.one_of_one_le ((one_le_div hH₂).2 (by linarith))]
    push_cast
    ring
  obtain ⟨ψ₁, hψ₁def⟩ : ∃ ψ₁ : ℝ → ℝ, ψ₁ = fun z => ψ (z + H₂) - k₂ * (2 * Real.pi) :=
    ⟨_, rfl⟩
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := by
    rw [hψ₁def]
    exact (hψ.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hψ₁0 : ψ₁ 0 = 0 := by
    rw [hψ₁def]
    show ψ (0 + H₂) - k₂ * (2 * Real.pi) = 0
    rw [zero_add, hψ2, sub_self]
  have hψ₁1 : ψ₁ H₁ = k₁ * (2 * Real.pi) := by
    rw [hψ₁def]
    show ψ (H₁ + H₂) - k₂ * (2 * Real.pi) = _
    rw [hψ1]
    push_cast
    ring
  have b := hc.isGraphBraid_of_phase (add_pos hH₁ hH₂) hψ hψ0 hψ1
  have fr : IsGraphFraming (H₁ + H₂) fun _ : Fin n => ψ := isGraphFraming_of_phase hψ hψ0 hψ1
  have b₂ := hc.isGraphBraid_of_phase hH₂ hψ hψ0 hψ2
  have fr₂ : IsGraphFraming H₂ fun _ : Fin n => ψ := isGraphFraming_of_phase hψ hψ0 hψ2
  have b₁ := hc.isGraphBraid_of_phase hH₁ hψ₁ hψ₁0 hψ₁1
  have fr₁ : IsGraphFraming H₁ fun _ : Fin n => ψ₁ := isGraphFraming_of_phase hψ₁ hψ₁0 hψ₁1
  have hf' := hf.of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_spin_of_phase hc hφ₂ hψ h₂0 hψ0 h₂1 hψ2 d h₂ hθ₂ b₂ fr₂)
  have hg' := hg.of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_spin_of_phase hc hφ₁ hψ₁ h₁0 hψ₁0 h₁1 hψ₁1 d h₁ hθ₁ b₁ fr₁)
  have hprod := FramedTangleB.isProduct_graphBraid b₁ b₂ b fr₁ fr₂ fr d (fun i z _ => rfl)
    (fun i z _ => by
      show (A + (x i - A) * Real.cos (ψ₁ z), (x i - A) * Real.sin (ψ₁ z)) =
        (A + (x i - A) * Real.cos (ψ (z + H₂)), (x i - A) * Real.sin (ψ (z + H₂)))
      rw [hψ₁def]
      show (A + (x i - A) * Real.cos (ψ (z + H₂) - k₂ * (2 * Real.pi)),
        (x i - A) * Real.sin (ψ (z + H₂) - k₂ * (2 * Real.pi))) = _
      rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi])
    (fun i z _ => rfl) (fun i z _ => rfl)
    (fun i z _ => by
      rw [hψ₁def]
      exact Real.sin_sub_int_mul_two_pi _ _)
    (fun i z _ => by
      rw [hψ₁def]
      exact Real.cos_sub_int_mul_two_pi _ _)
  exact (G.isClassOf_comp hf' hg' hprod).of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_spin_of_phase hc hψ hφ hψ0 h0 hψ1 h1 d b fr h hθ)

/-- **The class of a cable turned `k` times.** A cable of strands over points of the line
`y = 0` is turned rigidly about a vertical axis, with the phase `φ` going from `0` to `k` full
turns, and every strand carries the framing that turns with the cable. The class of this framed
tangle is the `k`-th power of the twist of the word of the cable. -/
theorem isClassOf_twistWordAut_zpow_spin (k : ℤ) (hc : IsCableConfig W A x) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ H = k * (2 * Real.pi))
    (h : IsGraphBraid W H (spinStrands A x fun _ => φ))
    (hθ : IsGraphFraming H fun _ : Fin n => φ) (d : Fin n → Bool) :
    (G.real (twistWordAut (List.ofFn d) ^ k).hom).IsClassOf
      (FramedTangleB.graphBraid h hθ d) := by
  -- a linear phase with a given number of turns
  have lin : ∀ (m : ℤ) {H' : ℝ}, 0 < H' → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧
      ψ H' = m * (2 * Real.pi) := fun m H' hH' =>
    ⟨fun z => m * (2 * Real.pi) * (z / H'), contDiff_const.mul (contDiff_id.div_const H'),
      by simp, by
        show m * (2 * Real.pi) * (H' / H') = _
        rw [div_self hH'.ne', mul_one]⟩
  have one : ∀ {H' : ℝ} {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ψ 0 = 0 →
      ψ H' = (1 : ℤ) * (2 * Real.pi) →
      ∀ (b : IsGraphBraid W H' (spinStrands A x fun _ => ψ))
        (fr : IsGraphFraming H' fun _ : Fin n => ψ),
        (G.real (twistWordAut (List.ofFn d) ^ (1 : ℤ)).hom).IsClassOf
          (FramedTangleB.graphBraid b fr d) := by
    intro H' ψ hψ hψ0 hψ1 b fr
    rw [zpow_one]
    exact G.isClassOf_twistHom_spin hc hψ hψ0 (by rw [hψ1]; simp) b fr d
  -- the inverse turn
  have negOne : ∀ {H' : ℝ} {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ψ 0 = 0 →
      ψ H' = (-1 : ℤ) * (2 * Real.pi) →
      ∀ (b : IsGraphBraid W H' (spinStrands A x fun _ => ψ))
        (fr : IsGraphFraming H' fun _ : Fin n => ψ),
        (G.real (twistWordAut (List.ofFn d) ^ (-1 : ℤ)).hom).IsClassOf
          (FramedTangleB.graphBraid b fr d) := by
    intro H' ψ hψ hψ0 hψ1 b fr
    have hH' := b.height_pos
    obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁1⟩ := lin 1 hH'
    obtain ⟨ψ₂, hψ₂, hψ₂0, hψ₂1⟩ := lin ((-1 : ℤ) + 1) (add_pos hH' hH')
    have b₁ := hc.isGraphBraid_of_phase hH' hψ₁ hψ₁0 hψ₁1
    have fr₁ : IsGraphFraming H' fun _ : Fin n => ψ₁ := isGraphFraming_of_phase hψ₁ hψ₁0 hψ₁1
    have b₂ := hc.isGraphBraid_of_phase (add_pos hH' hH') hψ₂ hψ₂0 hψ₂1
    have fr₂ : IsGraphFraming (H' + H') fun _ : Fin n => ψ₂ :=
      isGraphFraming_of_phase hψ₂ hψ₂0 hψ₂1
    have hbot : (FramedTangleB.graphBraid b fr d).botWord = List.ofFn d := by
      show (b.tangle d).botWord = List.ofFn d
      refine b.botWord_tangle_ofFn d fun i k hik => ?_
      show A + (x i - A) * Real.cos (ψ 0) < A + (x k - A) * Real.cos (ψ 0)
      rw [hψ0, Real.cos_zero]
      linarith [hc.strictMono hik]
    have htop : (FramedTangleB.graphBraid b fr d).topWord = List.ofFn d := by
      show (b.tangle d).topWord = List.ofFn d
      refine b.topWord_tangle_ofFn d fun i k hik => ?_
      show A + (x i - A) * Real.cos (ψ H') < A + (x k - A) * Real.cos (ψ H')
      rw [hψ1, Real.cos_int_mul_two_pi]
      linarith [hc.strictMono hik]
    have hE : (FramedTangleB.graphBraid b fr d).HasEnds (List.ofFn d) (List.ofFn d) :=
      ⟨hbot, htop⟩
    have hcl := FramedHom.isClassOf_mk (FramedTangleB.graphBraid b fr d) hE
    have hcomp := G.isClassOf_comp_spin hc d hψ₁ hψ hψ₂ hψ₁0 hψ0 hψ₂0 hψ₁1 hψ1 hψ₂1 b₁ fr₁ b fr
      b₂ fr₂ hcl (one hψ₁ hψ₁0 hψ₁1 b₁ fr₁)
    have hstr := isClassOf_strands_spin hc hψ₂ hψ₂0 (by rw [hψ₂1]; simp) b₂ fr₂ d
    have e := hcomp.eq hstr
    have e1 : G.comp (G.real (twistWordAut (List.ofFn d) ^ (1 : ℤ)).hom)
        (G.real (twistWordAut (List.ofFn d) ^ (-1 : ℤ)).hom) = strands (List.ofFn d) := by
      rw [← G.real_comp, zpow_one, zpow_neg_one]
      exact (congrArg (fun f => G.real f) (twistWordAut (List.ofFn d)).hom_inv_id).trans
        (G.real_id _)
    have key : FramedHom.mk (FramedTangleB.graphBraid b fr d) hE =
        G.real (twistWordAut (List.ofFn d) ^ (-1 : ℤ)).hom := G.eq_of_comp_eq_strands e e1
    exact key ▸ hcl
  induction k using Int.induction_on generalizing H φ with
  | zero =>
    rw [zpow_zero]
    exact (G.real_id _).symm ▸ isClassOf_strands_spin hc hφ h0 (by rw [h1]; simp) h hθ d
  | succ i ih =>
    have hH := h.height_pos
    obtain ⟨η, rfl⟩ : ∃ η : ℝ, H = η + η := ⟨H / 2, by ring⟩
    have hη : 0 < η := by linarith
    obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁1⟩ := lin 1 hη
    obtain ⟨ψ₂, hψ₂, hψ₂0, hψ₂1⟩ := lin (i : ℤ) hη
    have b₁ := hc.isGraphBraid_of_phase hη hψ₁ hψ₁0 hψ₁1
    have fr₁ : IsGraphFraming η fun _ : Fin n => ψ₁ := isGraphFraming_of_phase hψ₁ hψ₁0 hψ₁1
    have b₂ := hc.isGraphBraid_of_phase hη hψ₂ hψ₂0 hψ₂1
    have fr₂ : IsGraphFraming η fun _ : Fin n => ψ₂ := isGraphFraming_of_phase hψ₂ hψ₂0 hψ₂1
    have hcomp := G.isClassOf_comp_spin hc d hψ₁ hψ₂ hφ hψ₁0 hψ₂0 h0 hψ₁1 hψ₂1 h1 b₁ fr₁ b₂ fr₂
      h hθ (ih hψ₂ hψ₂0 hψ₂1 b₂ fr₂) (one hψ₁ hψ₁0 hψ₁1 b₁ fr₁)
    rw [← G.real_comp] at hcomp
    rw [add_comm, zpow_add]
    exact hcomp
  | pred i ih =>
    have hH := h.height_pos
    obtain ⟨η, rfl⟩ : ∃ η : ℝ, H = η + η := ⟨H / 2, by ring⟩
    have hη : 0 < η := by linarith
    obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁1⟩ := lin (-1) hη
    obtain ⟨ψ₂, hψ₂, hψ₂0, hψ₂1⟩ := lin (-(i : ℤ)) hη
    have b₁ := hc.isGraphBraid_of_phase hη hψ₁ hψ₁0 hψ₁1
    have fr₁ : IsGraphFraming η fun _ : Fin n => ψ₁ := isGraphFraming_of_phase hψ₁ hψ₁0 hψ₁1
    have b₂ := hc.isGraphBraid_of_phase hη hψ₂ hψ₂0 hψ₂1
    have fr₂ : IsGraphFraming η fun _ : Fin n => ψ₂ := isGraphFraming_of_phase hψ₂ hψ₂0 hψ₂1
    have hcomp := G.isClassOf_comp_spin hc d hψ₁ hψ₂ hφ hψ₁0 hψ₂0 h0 hψ₁1 hψ₂1
      (by rw [h1, sub_eq_add_neg]) b₁ fr₁ b₂ fr₂ h hθ (ih hψ₂ hψ₂0 hψ₂1 b₂ fr₂)
      (negOne hψ₁ hψ₁0 hψ₁1 b₁ fr₁)
    rw [← G.real_comp] at hcomp
    rw [sub_eq_add_neg, add_comm, zpow_add]
    exact hcomp

/-- **The class of a turned cable given by its sets.** A framed tangle whose oriented image
consists of the strands of a cable turned rigidly about a vertical axis, with the phase `φ` going
from `0` to `k` full turns, and whose framing is the horizontal framing that turns with the
cable, has the class of the `k`-th power of the twist of the word of the cable. -/
theorem isClassOf_twistWordAut_zpow_of_sets (k : ℤ) (hc : IsCableConfig W A x) (hH : 0 < H)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ H = k * (2 * Real.pi))
    (d : Fin n → Bool) {a c : ℕ} {X : FramedTangleB a c} (hw : X.width = W) (hh : X.height = H)
    (hoc : X.orientedCarrier =
      ⋃ i, Curve.graphRays H (spinStrands A x (fun _ => φ) i) (d i))
    (hfr : X.framing = ⋃ i, Curve.graphFrames H (spinStrands A x (fun _ => φ) i) φ) :
    (G.real (twistWordAut (List.ofFn d) ^ k).hom).IsClassOf X :=
  (G.isClassOf_twistWordAut_zpow_spin k hc hφ h0 h1 (hc.isGraphBraid_of_phase hH hφ h0 h1)
    (isGraphFraming_of_phase hφ h0 h1) d).of_graphBraid_sets hw hh hoc hfr

end FramedHom.Stacking

end TangleB
