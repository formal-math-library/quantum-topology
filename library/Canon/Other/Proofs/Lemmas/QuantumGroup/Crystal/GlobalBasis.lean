import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalString

/-!
# The global basis of `f`

For a labelling of `B(∞)` compatible with every `V(λ)`, by induction on the degree: every label
has exactly one bar-invariant integral representative, these span the integral form over
`ℤ[q, q⁻¹]`, are orthonormal modulo `q`, begin with the divided powers of one another and vanish
in the `V(λ)` in which their labels do not survive. The elements built along two indices agree
because their difference lies in a right ideal `f θ_k` and is carried by the anti-automorphism
into `θ_k f`, where the representatives are unique.

## Main definitions

* `Canon.NegativeHalf.CrystalLabelling.globalVec`: the global element of a label.

## Main statements

* `Canon.NegativeHalf.CrystalLabelling.exists_isGlobalPart`
* `Canon.NegativeHalf.CrystalLabelling.mem_span_globalVec`
-/

noncomputable section

open Finsupp (single)

namespace Canon

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- A homogeneous part of the integral form is spanned by the words of divided powers of that
degree. -/
lemma mem_span_dividedWord_image {ν : I →₀ ℕ} {x : NegativeHalf D} (hx : x ∈ integralForm D)
    (hx' : x ∈ weightSpace ν) : x ∈ Submodule.span integralLaurent
      (dividedWord D '' {w | (w.map fun p => Finsupp.single p.1 p.2).sum = ν}) := by
  suffices ∀ y : integralForm D, y ∈ Submodule.span (LaurentPolynomial ℤ)
      {y : integralForm D | ∃ w : List (I × ℕ),
        (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧ (y : NegativeHalf D) =
          dividedWord D w} →
      (y : NegativeHalf D) ∈ Submodule.span integralLaurent
        (dividedWord D '' {w | (w.map fun p => Finsupp.single p.1 p.2).sum = ν}) from
    this ⟨x, hx⟩ (mem_span_dividedWord (show ⟨x, hx⟩ ∈ integralWeightSpace D ν from hx'))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, e⟩ := hy
    exact Submodule.subset_span ⟨w, hw, e.symm⟩
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul p a _ ha =>
    rw [SetLike.val_smul, laurent_smul_def]
    exact Submodule.smul_mem _ (⟨_, p, rfl⟩ : integralLaurent) ha

/-- A word of divided powers is `1` or a left multiple of some `θ_i`. -/
lemma dividedWord_eq_one_or_mem_range (w : List (I × ℕ)) :
    ((w.map fun p => Finsupp.single p.1 p.2).sum = 0 ∧ dividedWord D w = 1) ∨
      ∃ i, dividedWord D w ∈ leftMultiples i 1 := by
  induction w with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons p w ih =>
    obtain ⟨l, a⟩ := p
    cases a with
    | zero =>
      have h0 : dividedPower (D := D) l 0 = 1 := by simp [dividedPower, qFactorial_zero]
      rw [dividedWord_cons, h0, one_mul]
      simpa using ih
    | succ a =>
      refine .inr ⟨l, ?_⟩
      rw [dividedWord_cons]
      exact range_mulLeft_theta_pow_anti l (Nat.le_add_left 1 a)
        (dividedPower_mul_mem_range l (a + 1) (j := 0) ⟨dividedWord D w, by simp⟩)

namespace CrystalLabelling

variable {ι : Type*} (C : CrystalLabelling D ι)

/-- The part of degree zero. -/
lemma isGlobalPart_zero : C.IsGlobalPart 0 fun _ => 1 := by
  have hone : ∀ {b}, C.deg b = 0 → b = C.one := fun h => C.eq_one_of_deg_eq_zero h
  have heps : ∀ {i b}, C.deg b = 0 → C.eps i b = 0 := fun {i b} hb => by
    have := hb ▸ C.eps_le_deg i b
    simpa using this
  refine ⟨fun b hb => ?_, fun x hx hx' => ?_, fun i b hb h => absurd (heps hb) h,
    fun i b c y hb h => absurd (heps hb) h, fun n hn b hb h => ?_⟩
  · obtain rfl := hone hb
    exact ⟨one_mem _, by rw [hb]; exact one_mem_weightSpace, map_one _, by simp [C.vec_one]⟩
  · refine Submodule.span_le.2 ?_ (mem_span_dividedWord_image hx hx')
    rintro _ ⟨w, hw, rfl⟩
    rcases dividedWord_eq_one_or_mem_range (D := D) w with ⟨-, h1⟩ | ⟨i, z, hz⟩
    · exact h1 ▸ Submodule.subset_span ⟨C.one, C.deg_one, rfl⟩
    · have hw' : dividedWord D w ∈ weightSpace 0 :=
        (show _ = (0 : I →₀ ℕ) from hw) ▸ dividedWord_mem_weightSpace w
      obtain ⟨N, -, hsum⟩ := exists_sum_kerComponent (i := i) (dividedWord D w)
      suffices dividedWord D w = 0 by rw [this]; exact zero_mem _
      rw [← hsum, Finset.sum_eq_zero]
      intro a _
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [← hz, LinearMap.mulLeft_apply, kerComponent_theta_pow_mul one_pos, mul_zero]
      · rw [(kerComponent_mem_weightSpace hw' a).2 ha, mul_zero]
  · exact absurd (hn.one_mem_surviving) (hone hb ▸ h)

variable {C}

/-- Elements of two string parts with the same label agree. -/
lemma IsStringPart.eq_of_compatible (H : ∀ n, C.IsCompatible n) {η : I →₀ ℕ}
    {G : I → ι → NegativeHalf D} (hG : ∀ i, C.IsStringPart i η 1 (G i)) {i j : I} {b : ι}
    (hb : C.deg b = η) (hi : C.eps i b ≠ 0) (hj : C.eps j b ≠ 0) : G i b = G j b := by
  classical
  have hi' := (hG i).isGlobal b hb (Nat.pos_of_ne_zero hi)
  have hj' := (hG j).isGlobal b hb (Nat.pos_of_ne_zero hj)
  have hb1 : b ≠ C.one := fun e => hi (by
    have := C.eps_le_deg i b
    rw [e, C.deg_one] at this
    simpa [e] using this)
  obtain ⟨k, hk⟩ := C.exists_notMem_surviving hb1
  set n : I → ℕ := Function.update η k 0 with hn
  have hnk : n k = 0 := Function.update_self ..
  have hbS := hk n hnk (H n)
  set z := G i b - G j b with hz
  have hzη : z ∈ weightSpace η :=
    sub_mem (hb ▸ hi'.mem_weightSpace) (hb ▸ hj'.mem_weightSpace)
  have hπ : projHighestWeight D n z = 0 := by
    rw [map_sub, (hG i).vanish n (H n) b hb (Nat.pos_of_ne_zero hi) hbS,
      (hG j).vanish n (H n) b hb (Nat.pos_of_ne_zero hj) hbS, sub_zero]
  obtain ⟨y, hy⟩ := (projHighestWeight_eq_zero_iff_mem_powerIdeal (i := k)
    (fun l hl => (Function.update_of_ne hl _ _).ge) hzη).1 hπ
  suffices rev D z = 0 from sub_eq_zero.1 (rev_injective (this.trans (map_zero _).symm))
  refine C.eq_zero_of_mem_span_isGlobal (S := {b | C.deg b = η ∧ 1 ≤ C.eps k b})
    (fun b hb => (hG k).isGlobal b hb.1 hb.2)
    ((hG k).mem_span _ (rev_mem_integralForm (sub_mem hi'.mem_integralForm hj'.mem_integralForm))
      (rev_mem_weightSpace hzη) ?_) ?_ ?_
  · refine ⟨rev D y, ?_⟩
    rw [← hy]
    simp
  · rw [bar_rev, hz, map_sub, hi'.bar_eq, hj'.bar_eq]
  · exact C.rev_mem_qMul (by simpa [hz] using sub_mem hi'.sub_mem hj'.sub_mem)

variable (C)

/-- The global elements exist in every degree. -/
theorem exists_isGlobalPart (H : ∀ n, C.IsCompatible n) (η : I →₀ ℕ) :
    ∃ g, C.IsGlobalPart η g := by
  classical
  induction hd : η.degree using Nat.strong_induction_on generalizing η with
  | _ d ih =>
    subst hd
    rcases eq_or_ne η 0 with rfl | hη
    · exact ⟨_, C.isGlobalPart_zero⟩
    choose G hG using fun i => C.exists_isStringPart i η fun μ hμ => ih _ hμ μ rfl
    have hidx : ∀ b, C.deg b = η → ∃ i, C.eps i b ≠ 0 := fun b hb =>
      C.exists_eps b fun e => hη (by rw [← hb, e, C.deg_one])
    set g : ι → NegativeHalf D := fun b =>
      if h : C.deg b = η then G (hidx b h).choose b else 0
    have hg : ∀ {b i}, C.deg b = η → C.eps i b ≠ 0 → g b = G i b := fun {b i} hb hi => by
      simp only [g, dif_pos hb]
      exact IsStringPart.eq_of_compatible H hG hb (hidx b hb).choose_spec hi
    refine ⟨g, fun b hb => ?_, fun x hx hx' => ?_, fun i b hb hi => ?_,
      fun i b c y hb hi => ?_, fun n hn b hb hbn => ?_⟩
    · obtain ⟨i, hi⟩ := hidx b hb
      rw [hg hb hi]
      exact (hG i).isGlobal b hb (Nat.pos_of_ne_zero hi)
    · refine Submodule.span_le.2 ?_ (mem_span_dividedWord_image hx hx')
      rintro _ ⟨w, hw, rfl⟩
      rcases dividedWord_eq_one_or_mem_range (D := D) w with ⟨h0, -⟩ | ⟨i, hi⟩
      · exact absurd (hw.symm.trans h0) hη
      have hw' : dividedWord D w ∈ weightSpace η :=
        (show _ = η from hw) ▸ dividedWord_mem_weightSpace w
      refine Submodule.span_mono ?_ ((hG i).mem_span _ (dividedWord_mem w) hw' hi)
      rintro _ ⟨b, ⟨hb, hi'⟩, rfl⟩
      exact ⟨b, hb, hg hb (Nat.one_le_iff_ne_zero.1 hi')⟩
    · rw [hg hb hi]
      simpa [leftMultiples] using range_mulLeft_theta_pow_anti i (Nat.pos_of_ne_zero hi)
        ((hG i).mem_range b hb (Nat.pos_of_ne_zero hi))
    · rw [hg hb hi]
      exact (hG i).leading b c y hb (Nat.pos_of_ne_zero hi)
    · obtain ⟨i, hi⟩ := hidx b hb
      rw [hg hb hi]
      exact (hG i).vanish n hn b hb (Nat.pos_of_ne_zero hi) hbn

/-- The global element of a label. -/
def globalVec (H : ∀ n, C.IsCompatible n) (b : ι) : NegativeHalf D :=
  (C.exists_isGlobalPart H (C.deg b)).choose b

variable (H : ∀ n, C.IsCompatible n) {b c : ι} {x : NegativeHalf D}

lemma isGlobal_globalVec (b : ι) : C.IsGlobal b (C.globalVec H b) :=
  (C.exists_isGlobalPart H _).choose_spec.isGlobal b rfl

lemma globalVec_eq (hx : C.IsGlobal b x) : x = C.globalVec H b :=
  (C.exists_isGlobalPart H _).choose_spec.eq C rfl hx

lemma globalVec_eq_one (hb : C.deg b = 0) : C.globalVec H b = 1 :=
  (C.globalVec_eq H (C.isGlobalPart_zero.isGlobal b hb)).symm

lemma isNearlyOrthonormal_globalVec : IsNearlyOrthonormal (form D) (C.globalVec H) :=
  C.isNearlyOrthonormal_of_isGlobal (f := id) Function.injective_id (C.isGlobal_globalVec H)

/-- The global elements span the integral form over `ℤ[q, q⁻¹]`. -/
theorem mem_span_globalVec (hx : x ∈ integralForm D) :
    x ∈ Submodule.span integralLaurent (Set.range (C.globalVec H)) := by
  refine Submodule.iSup_induction
    (motive := fun y => y ∈ Submodule.span integralLaurent (Set.range (C.globalVec H)))
    _ (mem_iSup_integralPart hx) (fun ν y hy => ?_) (zero_mem _) fun _ _ => add_mem
  obtain ⟨g, hg⟩ := C.exists_isGlobalPart H ν
  obtain ⟨h₁, h₂⟩ := mem_integralPart.1 hy
  refine Submodule.span_le.2 ?_ (hg.mem_span y h₁ h₂)
  rintro _ ⟨b, hb, rfl⟩
  exact Submodule.subset_span ⟨b, (C.globalVec_eq H (hg.isGlobal b hb)).symm⟩

/-- The global element of a label with `ε_i = n` begins with `θ_i^(n)` times that of the label
with `ε_i = 0` below it. -/
lemma globalVec_sub_mem_leftMultiples {i : I} (hc : C.eps i c = 0)
    (hcb : (C.next i)^[C.eps i b] c = b) :
    C.globalVec H b - dividedPower i (C.eps i b) * C.globalVec H c ∈
      leftMultiples i (C.eps i b + 1) := by
  rcases Nat.eq_zero_or_pos (C.eps i b) with h | h
  · rw [h] at hcb ⊢
    obtain rfl : c = b := hcb
    simp [dividedPower, qFactorial_zero]
  · exact (C.exists_isGlobalPart H _).choose_spec.leading i b c _ rfl h.ne' hc hcb
      (C.isGlobal_globalVec H c)

/-- The global element of a label with `ε_i ≠ 0` is a left multiple of `θ_i`. -/
lemma globalVec_mem_leftMultiples {i : I} (hi : C.eps i b ≠ 0) :
    C.globalVec H b ∈ leftMultiples i 1 := by
  simpa [leftMultiples, globalVec] using (C.exists_isGlobalPart H _).choose_spec.dvd i b rfl hi

/-- `ẽ i` kills modulo `q` the global element of a label with `ε_i = 0`. -/
lemma kashiwaraE_globalVec {i : I} (hc : C.eps i c = 0) :
    kashiwaraE D i (C.globalVec H c) ∈ qMul (crystalLattice D) := by
  simpa using add_mem (C.kashiwaraE_mem_qMul i (C.isGlobal_globalVec H c).sub_mem)
    (C.kashiwaraE_vec i c hc)

/-- The global element of a label that does not survive in `V(λ)` vanishes there. -/
lemma projHighestWeight_globalVec {n : I → ℕ} (hb : b ∉ C.surviving n) :
    projHighestWeight D n (C.globalVec H b) = 0 :=
  (C.exists_isGlobalPart H _).choose_spec.vanish n (H n) b rfl hb

end CrystalLabelling

end NegativeHalf

end Canon

end
