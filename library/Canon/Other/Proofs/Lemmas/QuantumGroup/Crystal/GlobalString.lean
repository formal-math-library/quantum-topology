import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalElement

/-!
# Global elements along one index

Given global elements in every smaller degree, those of degree `η` with `ε_i ≥ 1` are built by
descending induction on `ε_i`: the divided power of a global element with `ε_i = 0` is corrected
by a bar-invariant combination of the ones with larger `ε_i`. They span the part of the integral
form of degree `η` in `θ_i f`, and vanish in the `V(λ)` in which their labels do not survive.

## Main statements

* `Canon.NegativeHalf.CrystalLabelling.exists_isStringPart`
-/

noncomputable section

open Finsupp (single)

namespace Canon

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- The left multiples of `θ_i^m`. -/
def leftMultiples (i : I) (m : ℕ) : Submodule (RatFunc ℚ) (NegativeHalf D) :=
  LinearMap.range (LinearMap.mulLeft (RatFunc ℚ) (theta (D := D) i ^ m))

lemma range_mulLeft_theta_pow_anti (i : I) {m k : ℕ} (h : m ≤ k) :
    leftMultiples (D := D) i k ≤ leftMultiples i m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨z, rfl⟩
  exact ⟨theta i ^ j * z, by simp [pow_add]⟩

lemma dividedPower_mul_mem_range (i : I) (m : ℕ) {j : ℕ} {x : NegativeHalf D}
    (hx : x ∈ leftMultiples i j) : dividedPower i m * x ∈ leftMultiples i (m + j) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨(qFactorial (qVar ^ D.d i) m)⁻¹ • z, by
    simp [dividedPower, pow_add]⟩

namespace CrystalLabelling

variable {ι : Type*} (C : CrystalLabelling D ι) {i : I} {η : I →₀ ℕ}

lemma eps_le_deg (i : I) (b : ι) : C.eps i b ≤ C.deg b i := by
  obtain ⟨c, -, hb⟩ := C.exists_iterate i b
  conv_rhs => rw [← hb, C.deg_iterate]
  simp

/-- The properties of global elements of the labels of degree `η` with `ε_i ≥ m`. -/
structure IsStringPart (i : I) (η : I →₀ ℕ) (m : ℕ) (G : ι → NegativeHalf D) : Prop where
  isGlobal : ∀ b, C.deg b = η → m ≤ C.eps i b → C.IsGlobal b (G b)
  mem_range : ∀ b, C.deg b = η → m ≤ C.eps i b → G b ∈ leftMultiples i (C.eps i b)
  mem_span : ∀ x ∈ integralForm D, x ∈ weightSpace η → x ∈ leftMultiples i m →
    x ∈ Submodule.span integralLaurent (G '' {b | C.deg b = η ∧ m ≤ C.eps i b})
  leading : ∀ b c y, C.deg b = η → m ≤ C.eps i b → C.eps i c = 0 →
    (C.next i)^[C.eps i b] c = b → C.IsGlobal c y →
    G b - dividedPower i (C.eps i b) * y ∈ leftMultiples i (C.eps i b + 1)
  vanish : ∀ n, C.IsCompatible n → ∀ b, C.deg b = η → m ≤ C.eps i b → b ∉ C.surviving n →
    projHighestWeight D n (G b) = 0

lemma IsStringPart.span_le {m : ℕ} {G : ι → NegativeHalf D} (hG : C.IsStringPart i η m G) :
    Submodule.span integralLaurent (G '' {b | C.deg b = η ∧ m ≤ C.eps i b}) ≤
      (leftMultiples i m).restrictScalars integralLaurent :=
  Submodule.span_le.2 <| Set.image_subset_iff.2 fun b hb =>
    range_mulLeft_theta_pow_anti i hb.2 (hG.mem_range b hb.1 hb.2)

lemma exists_isStringPart_top :
    ∃ G, C.IsStringPart i η (η i + 1) G := by
  have hno : ∀ {b}, C.deg b = η → ¬η i + 1 ≤ C.eps i b := fun {b} hb h => by
    have := hb ▸ C.eps_le_deg i b
    omega
  refine ⟨0, fun b hb h => absurd h (hno hb), fun b hb h => absurd h (hno hb),
    fun x _ hx ⟨z, hz⟩ => ?_, fun b _ _ hb h => absurd h (hno hb),
    fun _ _ b hb h => absurd h (hno hb)⟩
  suffices x = 0 from this ▸ zero_mem _
  obtain ⟨N, -, hsum⟩ := exists_sum_kerComponent (i := i) x
  rw [← hsum, Finset.sum_eq_zero]
  intro a _
  rcases lt_or_ge a (η i + 1) with ha | ha
  · rw [← hz, LinearMap.mulLeft_apply, kerComponent_theta_pow_mul ha, mul_zero]
  · rw [(kerComponent_mem_weightSpace hx a).2 (by omega), mul_zero]

section Step

variable {m : ℕ} {μ : I →₀ ℕ} {g G : ι → NegativeHalf D}
variable (hμ : single i m + μ = η) (hg : C.IsGlobalPart μ g) (hG : C.IsStringPart i η (m + 1) G)
include hμ hg hG

/-- The corrected divided power of the global element of `c`, for `ε_i c = 0`. -/
lemma exists_corrected {b c : ι} (hb : C.deg b = η) (hc : C.eps i c = 0)
    (hcb : (C.next i)^[m] c = b) :
    ∃ w ∈ Submodule.span integralLaurent (G '' {b' | C.deg b' = η ∧ m + 1 ≤ C.eps i b'}),
      C.IsGlobal b (dividedPower i m * g c - w) ∧
      ∀ n, C.IsCompatible n → b ∉ C.surviving n →
        projHighestWeight D n (dividedPower i m * g c - w) = 0 := by
  set T := {b' | C.deg b' = η ∧ m + 1 ≤ C.eps i b'} with hT
  have hdc : C.deg c = μ := by
    rw [← hcb, C.deg_iterate, ← hμ] at hb
    exact add_left_cancel hb
  have hgc := hg.isGlobal c hdc
  have hgcμ : g c ∈ weightSpace μ := hdc ▸ hgc.mem_weightSpace
  set x := dividedPower i m * g c with hx
  set u := kerComponent D i 0 (g c)
  have hker : skewDerivation i u = 0 := skewDerivation_kerComponent 0 _
  have hu0 : kerComponent D i 0 (g c - u) = 0 := by
    have := kerComponent_dividedPower_mul hker 0 0
    rw [if_pos rfl, dividedPower, qFactorial_zero, inv_one, one_smul, pow_zero, one_mul] at this
    rw [map_sub, this, sub_self]
  obtain ⟨z, hz⟩ := kerComponent_zero_eq_zero_iff.1 hu0
  have hwη : x - dividedPower i m * u ∈ weightSpace η := by
    rw [hx, ← hμ, ← mul_sub]
    refine mul_mem_weightSpace (dividedPower_mem_weightSpace i m) (sub_mem hgcμ ?_)
    simpa using (kerComponent_mem_weightSpace (i := i) hgcμ 0).1
  have hwG := hG.mem_span (x - dividedPower i m * u)
    (sub_mem (mul_mem (dividedPower_mem_integralForm i m) hgc.mem_integralForm)
      (mul_mem (dividedPower_mem_integralForm i m)
        (kerComponent_mem_integralForm hgc.mem_integralForm 0))) hwη
    (by rw [hx, ← mul_sub]; exact dividedPower_mul_mem_range i m ⟨z, by simp [hz]⟩)
  obtain ⟨w, hw, hwbar, hwq⟩ := exists_fixed_sub_mem_qMul bar_toAddMonoidHom_smul
    (L := crystalLattice D) (by
      rintro _ ⟨b', hb', rfl⟩
      exact ⟨(hG.isGlobal b' hb'.1 hb'.2).bar_eq, (hG.isGlobal b' hb'.1 hb'.2).mem⟩) hwG
  have hwU : w ∈ integralForm D ∧ w ∈ weightSpace η := by
    clear hwbar hwq
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b', hb', rfl⟩ := hy
      exact ⟨(hG.isGlobal b' hb'.1 hb'.2).mem_integralForm,
        hb'.1 ▸ (hG.isGlobal b' hb'.1 hb'.2).mem_weightSpace⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add _ _ _ _ h₁ h₂ => exact ⟨add_mem h₁.1 h₂.1, add_mem h₁.2 h₂.2⟩
    | smul a _ _ h₁ =>
      exact ⟨smul_mem_integralForm a.2 h₁.1, Submodule.smul_mem _ (a : RatFunc ℚ) h₁.2⟩
  have hlead : dividedPower i m * u - C.vec b ∈ qMul (crystalLattice D) := by
    have h1 : u - C.vec c ∈ qMul (crystalLattice D) := by
      have hE : kashiwaraE D i (g c) ∈ qMul (crystalLattice D) := by
        simpa using add_mem (C.kashiwaraE_mem_qMul i hgc.sub_mem) (C.kashiwaraE_vec i c hc)
      have hu : u = g c - kashiwaraF D i (kashiwaraE D i (g c)) := by
        rw [kashiwaraF_kashiwaraE, sub_sub_cancel]
      rw [hu, sub_right_comm]
      exact sub_mem hgc.sub_mem (map_mem_qMul _ (map_mem_wordLattice i) hE)
    rw [← kashiwaraF_iterate_dividedPower_mul hker, ← hcb]
    have h2 := kashiwaraF_iterate_mem_qMul i m h1
    rw [← Module.End.coe_pow, map_sub, Module.End.coe_pow] at h2
    simpa using sub_mem h2 (C.vec_iterate i m c)
  have hxbar : bar x = x := by rw [hx, map_mul, bar_dividedPower, hgc.bar_eq]
  have hxG : C.IsGlobal b (x - w) := by
    refine ⟨sub_mem (mul_mem (dividedPower_mem_integralForm i m) hgc.mem_integralForm) hwU.1,
      hb.symm ▸ sub_mem (hμ ▸ mul_mem_weightSpace (dividedPower_mem_weightSpace i m) hgcμ) hwU.2,
      ?_, ?_⟩
    · rw [map_sub, hxbar]
      exact congrArg (x - ·) hwbar
    · have := add_mem hwq hlead
      rwa [show x - dividedPower i m * u - w + (dividedPower i m * u - C.vec b) =
        x - w - C.vec b by abel] at this
  refine ⟨w, hw, hxG, fun n hn hbn => ?_⟩
  -- the images of the elements with larger `ε_i` that survive
  set S := {b' | b' ∈ T ∧ b' ∈ C.surviving n}
  have hred : ∀ y ∈ Submodule.span integralLaurent (G '' T), projHighestWeight D n y ∈
      Submodule.span integralLaurent ((fun b' => projHighestWeight D n (G b')) '' S) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b', hb', rfl⟩ := hy
      by_cases hs : b' ∈ C.surviving n
      · exact Submodule.subset_span ⟨b', ⟨hb', hs⟩, rfl⟩
      · rw [hG.vanish n hn b' hb'.1 hb'.2 hs]; exact zero_mem _
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul a _ _ h₁ => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a h₁
  have hπx : projHighestWeight D n x ∈
      Submodule.span integralLaurent ((fun b' => projHighestWeight D n (G b')) '' S) := by
    rw [hx, projHighestWeight_dividedPower_mul]
    by_cases hcn : c ∈ C.surviving n
    swap
    · rw [hg.vanish n hn c hdc hcn, smul_zero]; exact zero_mem _
    have hlt : degreeWeight D n μ i < m := hdc ▸ hn.weight_lt i c m hcn hc (hcb.symm ▸ hbn)
    obtain ⟨v, hv, hsum⟩ := exists_dividedF_smul_eq_sum_integralDegreePart
      (mem_integralDegreePart.2 ⟨g c, hgc.mem_integralForm, hgcμ, rfl⟩) hlt
    rw [hsum]
    refine sum_mem fun t ht => ?_
    obtain ⟨y, hy, hyw, hyv⟩ := mem_integralDegreePart.1 (hv t)
    rw [← hyv, ← projHighestWeight_dividedPower_mul]
    refine hred _ (hG.mem_span _ (mul_mem (dividedPower_mem_integralForm i _) hy) ?_ ?_)
    · have hle : single i (t + 1) ≤ μ := Finsupp.single_le_iff.2 (Finset.mem_range.1 ht)
      have := mul_mem_weightSpace (dividedPower_mem_weightSpace (D := D) i (m + (t + 1))) hyw
      rwa [Finsupp.single_add, add_assoc, add_tsub_cancel_of_le hle, hμ] at this
    · exact range_mulLeft_theta_pow_anti i (by omega)
        (dividedPower_mul_mem_range i (m + (t + 1)) (j := 0) ⟨y, by simp⟩)
  have hmem : projHighestWeight D n (x - w) ∈
      Submodule.span integralLaurent ((fun b' => projHighestWeight D n (G b')) '' S) := by
    rw [map_sub]; exact sub_mem hπx (hred w hw)
  have horth : IsNearlyOrthonormal (polarisation D n)
      fun s : S => projHighestWeight D n (G s) := by
    refine (hn.orth.comp (f := fun s : S => (⟨s, s.2.2⟩ : C.surviving n))
      fun s t h => Subtype.ext (Subtype.ext_iff.1 h :)).of_congr
      (fun _ hv _ hw => hn.bilin_mem hv hw) (fun s => hn.projHighestWeight_mem (C.vec_mem s))
      fun s => ?_
    change projHighestWeight D n (G s) - projHighestWeight D n (C.vec s) ∈ _
    rw [← map_sub]
    exact hn.projHighestWeight_mem_qMul (hG.isGlobal s s.2.1.1 s.2.1.2).sub_mem
  rw [Set.image_eq_range] at hmem
  refine horth.eq_zero_of_fixed highestWeightBar_scalar_smul (fun s : S => ?_) hmem ?_ ?_
  · rw [highestWeightBar_projHighestWeight, (hG.isGlobal s s.2.1.1 s.2.1.2).bar_eq]
  · rw [highestWeightBar_projHighestWeight, hxG.bar_eq]
  · have hq : projHighestWeight D n (x - w) ∈ qMul (highestWeightCrystalLattice D n) := by
      have := add_mem (hn.projHighestWeight_mem_qMul hxG.sub_mem) (not_not.1 hbn)
      rwa [← map_add, sub_add_cancel] at this
    exact hn.isSmall_polarisation hq (qMul_le _ hq)

lemma exists_isStringPart_step : ∃ G', C.IsStringPart i η m G' := by
  classical
  have hval : ∀ b, ∃ v, C.deg b = η → C.eps i b = m →
      ∃ c, C.eps i c = 0 ∧ (C.next i)^[m] c = b ∧ C.deg c = μ ∧
        dividedPower i m * g c - v ∈
          Submodule.span integralLaurent (G '' {b' | C.deg b' = η ∧ m + 1 ≤ C.eps i b'}) ∧
        C.IsGlobal b v ∧
        ∀ n, C.IsCompatible n → b ∉ C.surviving n → projHighestWeight D n v = 0 := by
    intro b
    by_cases h : C.deg b = η ∧ C.eps i b = m
    · obtain ⟨c, hc, hcb⟩ := C.exists_iterate i b
      rw [h.2] at hcb
      obtain ⟨w, hw, h₁, h₂⟩ := C.exists_corrected hμ hg hG h.1 hc hcb
      refine ⟨_, fun _ _ => ⟨c, hc, hcb, ?_, by simpa using hw, h₁, h₂⟩⟩
      exact add_left_cancel (a := single i m) (by rw [← C.deg_iterate, hcb, hμ, h.1])
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose v hv using hval
  set G' : ι → NegativeHalf D := fun b => if C.eps i b = m then v b else G b
  have hnew : ∀ {b}, C.eps i b = m → G' b = v b := fun h => if_pos h
  have hold : ∀ {b}, m + 1 ≤ C.eps i b → G' b = G b := fun h => if_neg (by omega)
  have hold' : G '' {b' | C.deg b' = η ∧ m + 1 ≤ C.eps i b'} ⊆
      G' '' {b' | C.deg b' = η ∧ m ≤ C.eps i b'} := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, ⟨hb.1, by linarith [hb.2]⟩, hold hb.2⟩
  have hupper : ∀ y ∈ Submodule.span integralLaurent
      (G '' {b' | C.deg b' = η ∧ m + 1 ≤ C.eps i b'}), y ∈ leftMultiples i (m + 1) :=
    fun y hy => hG.span_le C hy
  refine ⟨G', fun b hb h => ?_, fun b hb h => ?_, fun x hxU hxη hxm => ?_,
    fun b c y hb h hc hcb hy => ?_, fun n hn b hb h hbn => ?_⟩
  · rcases h.eq_or_lt with h' | h'
    · obtain ⟨-, -, -, -, -, hg', -⟩ := hv b hb h'.symm
      rw [hnew h'.symm]; exact hg'
    · rw [hold h']; exact hG.isGlobal b hb h'
  · rcases h.eq_or_lt with h' | h'
    · obtain ⟨c, -, -, -, hd, -⟩ := hv b hb h'.symm
      rw [hnew h'.symm, ← h',
        show v b = dividedPower i m * g c - (dividedPower i m * g c - v b) by abel]
      exact sub_mem (dividedPower_mul_mem_range i m (j := 0) ⟨g c, by simp⟩)
        (range_mulLeft_theta_pow_anti i (Nat.le_succ m) (hupper _ hd))
    · rw [hold h']; exact hG.mem_range b hb h'
  · set u := kerComponent D i m x with hu
    have huμ : u ∈ weightSpace μ := by
      have := (kerComponent_mem_weightSpace (i := i) hxη m).1
      rwa [← hμ, add_tsub_cancel_left] at this
    have hterm : ∀ y ∈ Submodule.span integralLaurent (g '' {c | C.deg c = μ}),
        dividedPower i m * y ∈
          Submodule.span integralLaurent (G' '' {b' | C.deg b' = η ∧ m ≤ C.eps i b'}) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨c, hdc, rfl⟩ := hy
        have hdc : C.deg c = μ := hdc
        rcases Nat.eq_zero_or_pos (C.eps i c) with hc | hc
        · have hb : C.deg ((C.next i)^[m] c) = η := by rw [C.deg_iterate, hdc, hμ]
          have he : C.eps i ((C.next i)^[m] c) = m := by rw [C.eps_iterate, hc, zero_add]
          obtain ⟨c', -, hc'b, -, hd, -⟩ := hv _ hb he
          obtain rfl : c' = c := C.next_iterate_injective i m hc'b
          have := add_mem (Submodule.span_mono hold' hd)
            (Submodule.subset_span ⟨_, ⟨hb, he.ge⟩, hnew he⟩)
          rwa [sub_add_cancel] at this
        · refine Submodule.span_mono hold' (hG.mem_span _
            (mul_mem (dividedPower_mem_integralForm i m) (hg.isGlobal c hdc).mem_integralForm)
            (hμ ▸ mul_mem_weightSpace (dividedPower_mem_weightSpace i m)
              (hdc ▸ (hg.isGlobal c hdc).mem_weightSpace))
            (dividedPower_mul_mem_range i m (by simpa [leftMultiples] using hg.dvd i c hdc hc.ne')))
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul a _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h₁
    have hrest : x - dividedPower i m * u ∈
        Submodule.span integralLaurent (G' '' {b' | C.deg b' = η ∧ m ≤ C.eps i b'}) := by
      refine Submodule.span_mono hold' (hG.mem_span _ (sub_mem hxU
        (mul_mem (dividedPower_mem_integralForm i m) (kerComponent_mem_integralForm hxU m)))
        (sub_mem hxη (hμ ▸ mul_mem_weightSpace (dividedPower_mem_weightSpace i m) huμ)) ?_)
      obtain ⟨z, hz⟩ := hxm
      obtain ⟨y, hy⟩ := exists_theta_pow_mul_eq (i := i) (n := m + 1)
        (x := x - dividedPower i m * u) fun a ha => by
          rw [map_sub, hu, kerComponent_dividedPower_mul (skewDerivation_kerComponent m x)]
          split_ifs with ham
          · rw [ham, sub_self]
          · rw [sub_zero, ← hz, LinearMap.mulLeft_apply, kerComponent_theta_pow_mul (by omega)]
      exact ⟨y, hy.symm⟩
    have := add_mem (hterm u (hg.mem_span u (kerComponent_mem_integralForm hxU m) huμ)) hrest
    rwa [add_sub_cancel] at this
  · rcases h.eq_or_lt with h' | h'
    · obtain ⟨c', hc', hc'b, hdc', hd, -⟩ := hv b hb h'.symm
      rw [← h'] at hcb ⊢
      obtain rfl : c = c' := C.next_iterate_injective i m (hcb.trans hc'b.symm)
      rw [hg.eq C hdc' hy, hnew h'.symm, ← neg_sub]
      exact neg_mem (hupper _ hd)
    · rw [hold h']; exact hG.leading b c y hb h' hc hcb hy
  · rcases h.eq_or_lt with h' | h'
    · obtain ⟨-, -, -, -, -, -, hvan⟩ := hv b hb h'.symm
      rw [hnew h'.symm]; exact hvan n hn hbn
    · rw [hold h']; exact hG.vanish n hn b hb h' hbn

end Step

/-- Global elements of the labels of degree `η` with `ε_i ≥ 1`, from those of smaller degree. -/
theorem exists_isStringPart (i : I) (η : I →₀ ℕ)
    (ih : ∀ μ : I →₀ ℕ, μ.degree < η.degree → ∃ g, C.IsGlobalPart μ g) :
    ∃ G, C.IsStringPart i η 1 G := by
  suffices key : ∀ k m, m + k = η i + 1 → 1 ≤ m → ∃ G, C.IsStringPart i η m G from
    key (η i) 1 (by omega) le_rfl
  intro k
  induction k with
  | zero =>
    intro m hm _
    obtain rfl : m = η i + 1 := hm
    exact C.exists_isStringPart_top
  | succ k hk =>
    intro m hm h1
    obtain ⟨G, hG⟩ := hk (m + 1) (by omega) (by omega)
    have hle : single i m ≤ η := Finsupp.single_le_iff.2 (by omega)
    have hμ : single i m + (η - single i m) = η := add_tsub_cancel_of_le hle
    obtain ⟨g, hg⟩ := ih (η - single i m) (by
      conv_rhs => rw [← hμ, map_add, Finsupp.degree_single]
      omega)
    exact C.exists_isStringPart_step hμ hg hG

end CrystalLabelling

end NegativeHalf

end Canon

end
