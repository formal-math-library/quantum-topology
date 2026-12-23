import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGeneric
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabJuxtapositionMotion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPieces

/-!
# Generic bands side by side

Two straight bands side by side with generic projections, one left of the other, have a generic
projection. A motion to the right by an amount that depends on the level moves no normal coordinate
onto a negative multiple of itself, so their turns are the sum of those of the two bands.

## Main results

* `Canon.isGeneric_besideShift`
* `Canon.hasTurns_besideShift`
-/

noncomputable section

open scoped ContDiff Real
open Set Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Shearing along the levels moves no normal coordinate onto a negative multiple of itself. -/
lemma frontNormalCoord_shear_div_mem {v w : E} (c : ℝ) (hv : frontProjection v ≠ 0)
    (hw : ∀ r : ℝ, w ≠ r • v) :
    frontNormalCoord (v + EuclideanSpace.single 0 (c * v 2))
        (w + EuclideanSpace.single 0 (c * w 2)) / frontNormalCoord v w ∈ slitPlane := by
  have hz := frontNormalCoord_ne_zero hv hw
  have hP : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    by_contra hc
    refine hv (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have hP' : 0 < (v 0 + c * v 2) ^ 2 + v 2 ^ 2 := by
    rcases eq_or_ne (v 2) 0 with h2 | h2
    · simpa [h2] using hP
    · positivity
  set z := frontNormalCoord v w
  set z' := frontNormalCoord (v + EuclideanSpace.single 0 (c * v 2))
    (w + EuclideanSpace.single 0 (c * w 2))
  set p := (v 0 ^ 2 + v 2 ^ 2) / ((v 0 + c * v 2) ^ 2 + v 2 ^ 2)
  have hp : 0 < p := div_pos hP hP'
  have hre : z'.re = p * z.re := by
    simp [z, z', p, frontNormalCoord, div_ofReal_re, -ofReal_pow, -ofReal_add]
    field_simp
    ring
  by_cases h0 : z.re = 0
  · have him : z'.im = z.im := by
      simp [z, frontNormalCoord, div_ofReal_re, -ofReal_pow, -ofReal_add, hP.ne'] at h0
      simp [z, z', frontNormalCoord, div_ofReal_im, -ofReal_pow, -ofReal_add]
      rw [div_eq_div_iff hP'.ne' hP.ne']
      linear_combination (v 1 * (c * (v 0 ^ 2 - v 2 ^ 2) + c ^ 2 * v 0 * v 2)) * h0
    have e : z' = z := Complex.ext (by rw [hre, h0, mul_zero]) him
    rw [e, div_self hz]
    exact one_mem_slitPlane
  · by_cases hi : (z' / z).im = 0
    · refine .inl ?_
      simp only [div_im, ← sub_div, div_eq_zero_iff, normSq_eq_zero, hz, or_false] at hi
      have e : z'.im = p * z.im := by
        rw [hre] at hi
        exact mul_right_cancel₀ h0 (by linear_combination hi)
      have e' : z' = (p : ℂ) * z := Complex.ext (by simp [hre]) (by simp [e])
      rw [e', mul_div_assoc, div_self hz, mul_one, ofReal_re]
      exact hp
    · exact .inr hi

variable {n m n' m' a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin l → ℝ → E} {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}
  {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

/-- The velocity of a curve moved to the right. -/
lemma hasDerivAt_levelShift {L : ℝ → ℝ} (hL : Differentiable ℝ L) (c : Fin a ⊕ Fin l) {t : ℝ}
    (h : DifferentiableAt ℝ (γ c) t) :
    HasDerivAt (levelShift L γ c)
      (deriv (γ c) t + EuclideanSpace.single 0 (deriv L (γ c t 2) * deriv (γ c) t 2)) t := by
  have h2 : HasDerivAt (fun t => γ c t 2) (deriv (γ c) t 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have := h.hasDerivAt.add
    (((hL _).hasDerivAt.comp t h2).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  have hsingle : ∀ r : ℝ, r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      EuclideanSpace.single 0 r := fun r => by ext j; fin_cases j <;> simp
  simp only [Function.comp_apply, hsingle] at this
  exact this

/-- **Generic bands side by side.** Two straight bands with generic projections, the first left
of the second, have a generic projection side by side. -/
theorem isGeneric_besideShift {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (h : IsStraightBand e γ W)
    (h' : IsStraightBand e' γ' W')
    (hb : IsStraightBand (besideEnds e e') (besideShift L (γ, W) (γ', W')).1
      (besideShift L (γ, W) (γ', W')).2)
    (hl : IsLeftOf γ (levelShift L γ')) (hg : h.tangle.IsGeneric) (hg' : h'.tangle.IsGeneric) :
    hb.tangle.IsGeneric := by
  let φ : h.tangle.Component ⊕ h'.tangle.Component ≃ hb.tangle.Component :=
    besideComponent a l a' l'
  have hb' : hb.tangle.curve = (besideShift L (γ, W) (γ', W')).1 :=
    funext fun c => by cases c <;> rfl
  have hcl : ∀ x, hb.tangle.curve (φ (.inl x)) = γ x := fun x =>
    (congrFun hb' _).trans (besideCurve_component γ (levelShift L γ') (.inl x))
  have hcr : ∀ x, hb.tangle.curve (φ (.inr x)) = levelShift L γ' x := fun x =>
    (congrFun hb' _).trans (besideCurve_component γ (levelShift L γ') (.inr x))
  have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
  have hc' : h'.tangle.curve = γ' := funext fun c => by cases c <;> rfl
  have hdom : ∀ x t, t ∈ hb.tangle.domain (φ x) →
      t ∈ Sum.elim h.tangle.domain h'.tangle.domain x := by
    rintro ((i | i) | (i | i)) t ht <;> exact ht
  have htimes : ∀ x t, t ∈ hb.tangle.domain (φ x) → t ∈ Sum.elim slabTimes slabTimes x := by
    rintro ((i | i) | (i | i)) t ht <;> first
      | exact mem_univ t
      | exact ht
  have hmixed : ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d,
      (γ c s 0, γ c s 2) ≠ (levelShift L γ' d t 0, levelShift L γ' d t 2) :=
    fun c d s hs t ht he => (hl c d s hs t ht (congrArg Prod.snd he)).ne (congrArg Prod.fst he)
  have hsame : ∀ {c d : Fin a' ⊕ Fin l'} {s t : ℝ},
      (levelShift L γ' c s 0, levelShift L γ' c s 2) =
        (levelShift L γ' d t 0, levelShift L γ' d t 2) →
      γ' c s 2 = γ' d t 2 ∧ h'.tangle.Meets (c, s) (d, t) := fun {c d s t} he => by
    obtain ⟨e0, e2⟩ := Prod.ext_iff.1 he
    simp [levelShift] at e0 e2
    refine ⟨e2, ?_⟩
    simp only [Tangle.Meets, Tangle.shadow, hc']
    rw [e2] at e0
    exact Prod.ext (by linarith) e2
  have hvel₀ : ∀ (c : Fin a' ⊕ Fin l') t, deriv (levelShift L γ' c) t 0 =
        deriv (γ' c) t 0 + deriv L (γ' c t 2) * deriv (γ' c) t 2 ∧
      deriv (levelShift L γ' c) t 2 = deriv (γ' c) t 2 := fun c t => by
    rw [(hasDerivAt_levelShift (hL.differentiable (by simp)) c
      ((h'.contDiff c).differentiable (by simp) t)).deriv]
    simp
  have hvel : ∀ (c : h'.tangle.Component) t, deriv (levelShift L γ' c) t 0 =
        deriv (γ' c) t 0 + deriv L (γ' c t 2) * deriv (γ' c) t 2 ∧
      deriv (levelShift L γ' c) t 2 = deriv (γ' c) t 2 := hvel₀
  refine ⟨fun c t ht => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h₁ => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective c
    rw [Tangle.deriv_shadow_eq]
    rcases x with x | x
    · rw [hcl]
      have := hg.immersed x t (hdom (.inl x) t ht)
      rwa [Tangle.deriv_shadow_eq, hc] at this
    · rw [hcr]
      have := hg'.immersed x t (hdom (.inr x) t ht)
      rw [Tangle.deriv_shadow_eq, hc'] at this
      refine fun e0 => this ?_
      simp only [frontProjection_apply, Prod.mk_eq_zero, hvel] at e0 ⊢
      exact ⟨by simpa [e0.2] using e0.1, e0.2⟩
  · obtain ⟨p, s⟩ := p
    obtain ⟨q, t⟩ := q
    obtain ⟨r, u⟩ := r
    obtain ⟨x, rfl⟩ := φ.surjective p
    obtain ⟨y, rfl⟩ := φ.surjective q
    obtain ⟨z, rfl⟩ := φ.surjective r
    have sx := htimes x s hp
    have sy := htimes y t hq
    have sz := htimes z u hr
    simp only [Tangle.Meets, Tangle.shadow] at h₁ h₂
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp only [hcl, hcr] at h₁ h₂ <;> first
      | exact absurd h₁ (hmixed _ _ _ sx _ sy)
      | exact absurd h₁.symm (hmixed _ _ _ sy _ sx)
      | exact absurd h₂ (hmixed _ _ _ sx _ sz)
      | exact absurd h₂.symm (hmixed _ _ _ sz _ sx)
      | skip
    · rcases hg.double (x, s) (y, t) (z, u) (hdom (.inl x) s hp) (hdom (.inl y) t hq)
        (hdom (.inl z) u hr) (by simpa [Tangle.Meets, Tangle.shadow, hc] using h₁)
        (by simpa [Tangle.Meets, Tangle.shadow, hc] using h₂) with e | e | e <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> simp
    · rcases hg'.double (x, s) (y, t) (z, u) (hdom (.inr x) s hp) (hdom (.inr y) t hq)
        (hdom (.inr z) u hr) (hsame h₁).2 (hsame h₂).2 with e | e | e <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> simp
  · obtain ⟨p, s⟩ := p
    obtain ⟨q, t⟩ := q
    obtain ⟨x, rfl⟩ := φ.surjective p
    obtain ⟨y, rfl⟩ := φ.surjective q
    have sx := htimes x s hp
    have sy := htimes y t hq
    simp only [Tangle.Meets, Tangle.shadow] at h₁
    simp only [Tangle.deriv_shadow_eq, frontProjection_apply]
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [hcl, hcr] at h₁ ⊢
    · have := hg.transverse (x, s) (y, t) (hdom (.inl x) s hp) (hdom (.inl y) t hq)
        (fun e => hne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl))
        (by simpa [Tangle.Meets, Tangle.shadow, hc] using h₁)
      simpa [Tangle.deriv_shadow_eq, hc, frontProjection_apply] using this
    · exact absurd h₁ (hmixed _ _ _ sx _ sy)
    · exact absurd h₁.symm (hmixed _ _ _ sy _ sx)
    · obtain ⟨hz, hm⟩ := hsame h₁
      have := hg'.transverse (x, s) (y, t) (hdom (.inr x) s hp) (hdom (.inr y) t hq)
        (fun e => hne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)) hm
      simp only [Tangle.deriv_shadow_eq, hc', frontProjection_apply] at this
      simp only [hvel, hz]
      exact fun e0 => this (by linear_combination e0)

/-- **Turns of bands side by side.** The turns of straight bands side by side are the sum of
theirs. -/
theorem hasTurns_besideShift {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (h : IsStraightBand e γ W)
    (h' : IsStraightBand e' γ' W')
    (hb : IsStraightBand (besideEnds e e') (besideShift L (γ, W) (γ', W')).1
      (besideShift L (γ, W) (γ', W')).2)
    (hg' : h'.tangle.IsGeneric) (hgb : hb.tangle.IsGeneric) {F F' : ℤ}
    (hF : Tangle.HasTurns (T := h.tangle) γ W F)
    (hF' : Tangle.HasTurns (T := h'.tangle) γ' W' F') :
    Tangle.HasTurns (T := hb.tangle) (besideShift L (γ, W) (γ', W')).1
      (besideShift L (γ, W) (γ', W')).2 (F + F') := by
  classical
  obtain ⟨f, hf, hs⟩ : ∃ f : Fin a ⊕ Fin l → ℤ, (∀ c : Fin a ⊕ Fin l,
      HasLogShift (Tangle.turnLoop (T := h.tangle) γ W c) (f c)) ∧ ∑ c, f c = F := hF
  obtain ⟨f', hf', hs'⟩ : ∃ f : Fin a' ⊕ Fin l' → ℤ, (∀ c : Fin a' ⊕ Fin l',
      HasLogShift (Tangle.turnLoop (T := h'.tangle) γ' W' c) (f c)) ∧ ∑ c, f c = F' := hF'
  set Γ := (besideShift L (γ, W) (γ', W')).1 with hΓ
  set V := (besideShift L (γ, W) (γ', W')).2 with hV
  obtain ⟨g, hg, -⟩ : ∃ g : Fin (a + a') ⊕ Fin (l + l') → ℤ, (∀ c : Fin (a + a') ⊕ Fin (l + l'),
      HasLogShift (Tangle.turnLoop (T := hb.tangle) Γ V c) (g c)) ∧ True := by
    obtain ⟨ε, hε, hW⟩ := hb.exists_isEndFramed
    have hc : hb.tangle.curve = Γ := funext fun c => by cases c <;> rfl
    have hA := hb.tangle.admits_curve
    rw [hc] at hA
    obtain ⟨_, g, hg, -⟩ := hW.exists_hasTurns hε hA fun c t ht =>
      hb.frontProjection_deriv_ne_zero hgb c (Icc_subset_slabTimes c ht)
    exact ⟨g, hg, trivial⟩
  -- the loops of the components
  have hleft : ∀ c, Tangle.turnLoop (T := hb.tangle) Γ V (besideComponent a l a' l' (.inl c)) =
      Tangle.turnLoop (T := h.tangle) γ W c := by
    have e₁ : ∀ c, Γ (besideComponent a l a' l' (.inl c)) = γ c :=
      fun c => besideCurve_component _ _ (.inl c)
    have e₂ : ∀ c, V (besideComponent a l a' l' (.inl c)) = W c :=
      fun c => besideCurve_component _ _ (.inl c)
    rintro (i | i) <;> funext t
    · show Tangle.turnLoop (T := hb.tangle) Γ V (.inl (Fin.castAdd a' i)) t = _
      simp only [Tangle.turnLoop]
      erw [show Γ (.inl (Fin.castAdd a' i)) = _ from e₁ (.inl i),
        show V (.inl (Fin.castAdd a' i)) = _ from e₂ (.inl i)]
      rfl
    · show Tangle.turnLoop (T := hb.tangle) Γ V (.inr (Fin.castAdd l' i)) t = _
      simp only [Tangle.turnLoop]
      erw [show Γ (.inr (Fin.castAdd l' i)) = _ from e₁ (.inr i),
        show V (.inr (Fin.castAdd l' i)) = _ from e₂ (.inr i)]
      rfl
  have hright : ∀ c, Tangle.turnLoop (T := hb.tangle) Γ V (besideComponent a l a' l' (.inr c)) =
      Tangle.turnLoop (T := h'.tangle) (levelShift L γ') (levelShiftField L γ' W') c := by
    have e₁ : ∀ c, Γ (besideComponent a l a' l' (.inr c)) = levelShift L γ' c :=
      fun c => besideCurve_component _ _ (.inr c)
    have e₂ : ∀ c, V (besideComponent a l a' l' (.inr c)) = levelShiftField L γ' W' c :=
      fun c => besideCurve_component _ _ (.inr c)
    rintro (i | i) <;> funext t
    · show Tangle.turnLoop (T := hb.tangle) Γ V (.inl (Fin.natAdd a i)) t = _
      simp only [Tangle.turnLoop]
      erw [show Γ (.inl (Fin.natAdd a i)) = _ from e₁ (.inl i),
        show V (.inl (Fin.natAdd a i)) = _ from e₂ (.inl i)]
      rfl
    · show Tangle.turnLoop (T := hb.tangle) Γ V (.inr (Fin.natAdd l i)) t = _
      simp only [Tangle.turnLoop]
      erw [show Γ (.inr (Fin.natAdd l i)) = _ from e₁ (.inr i),
        show V (.inr (Fin.natAdd l i)) = _ from e₂ (.inr i)]
      rfl
  have key : ∀ c t, t ∈ slabTimes c →
      frontNormalCoord (deriv (levelShift L γ' c) t) (levelShiftField L γ' W' c t) /
        frontNormalCoord (deriv (γ' c) t) (W' c t) ∈ slitPlane := fun c t ht => by
    rw [(hasDerivAt_levelShift (hL.differentiable (by simp)) c
      ((h'.contDiff c).differentiable (by simp) t)).deriv]
    refine frontNormalCoord_shear_div_mem _ (h'.frontProjection_deriv_ne_zero hg' c ht) fun r => ?_
    exact h'.derivWithin_eq c ht ▸ h'.ne_smul c ht r
  have hratio : ∀ c t,
      Tangle.turnLoop (T := h'.tangle) (levelShift L γ') (levelShiftField L γ' W') c t /
        Tangle.turnLoop (T := h'.tangle) γ' W' c t ∈ slitPlane := by
    rintro (i | i) t
    · simp only [Tangle.turnLoop]
      split_ifs with ht
      · exact key (.inl i) _ ⟨by positivity [Int.fract_nonneg t], by linarith⟩
      · rw [div_self I_ne_zero]
        exact one_mem_slitPlane
    · exact key (.inr i) t (mem_univ t)
  have hloop : ∀ {φ : ℝ → ℂ} {k : ℤ}, HasLogShift φ k →
      Continuous φ ∧ Periodic φ 1 ∧ ∀ t, φ t ≠ 0 := by
    rintro φ k ⟨θ, hθ, eθ, pθ⟩
    obtain rfl : φ = fun t => exp (θ t) := funext fun t => (eθ t).symm
    refine ⟨continuous_exp.comp hθ, fun t => ?_, fun t => exp_ne_zero _⟩
    simp only [pθ, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have el : ∀ c, g (besideComponent a l a' l' (.inl c)) = f c := fun c =>
    (hleft c ▸ hg (besideComponent a l a' l' (.inl c))).unique (hf c)
  have er : ∀ c, g (besideComponent a l a' l' (.inr c)) = f' c := fun c => by
    have h₁ := hright c ▸ hg (besideComponent a l a' l' (.inr c))
    obtain ⟨c₁, p₁, -⟩ := hloop h₁
    obtain ⟨c₀, p₀, n₀⟩ := hloop (hf' c)
    have := (hf' c).mul_slitPlane (c₁.div c₀ n₀) (p₁.div p₀) (hratio c)
    simp only [Pi.div_apply, div_mul_cancel₀ _ (n₀ _)] at this
    exact h₁.unique this
  refine ⟨g, hg, ?_⟩
  refine ((besideComponent a l a' l').sum_comp g).symm.trans ?_
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun c _ => el c,
    Finset.sum_congr rfl fun c _ => er c, hs, hs']

end Canon

end
