/-
The homomorphism of the spin group to the symmetry group, and the product with the internal part.
-/
import Canon.Lemmas.SymmetryType.CentralLift
import Canon.Lemmas.SymmetryType.PinReflection
import Canon.Lemmas.SymmetryType.SpinCover.CoverPairs

/-!
# The spin group inside a symmetry group

Let `ρ : H → O(n)` be a homomorphism for `n ≥ 3` along which the rotations of planes lift to
one-parameter groups, compatibly with conjugation. Then `Spinₙ` maps to `H` over the covering of
`SO(n)`, by exactly one homomorphism whose image commutes with the kernel `K` of `ρ`.
-/

open Matrix

noncomputable section

namespace CliffordAlgebra

variable {n : ℕ}

/-- A unit vector as an element of `Pin⁺ₙ`. -/
def pinVector (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) : pinPlus n :=
  ⟨⟨ι (sumSquaresForm n) v, ι (sumSquaresForm n) v,
      by rw [ι_sq_scalar, sumSquaresForm_apply, hv, map_one],
      by rw [ι_sq_scalar, sumSquaresForm_apply, hv, map_one]⟩,
    Subgroup.subset_closure (Or.inr ⟨v, rfl, Or.inl (by rw [sumSquaresForm_apply, hv])⟩)⟩

/-- The element of the Clifford algebra of an element of `Pin⁺ₙ`. -/
abbrev pinValue (u : pinPlus n) : CliffordAlgebra (sumSquaresForm n) :=
  ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n))

theorem pinPlus_ext {u v : pinPlus n} (h : pinValue u = pinValue v) : u = v :=
  Subtype.ext (Units.ext h)

/-- A unit vector of `Pin⁺ₙ` covers the reflection in its orthogonal hyperplane. -/
theorem coe_pinPlusCover_pinVector (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    (pinPlusCover n (pinVector v hv) : Matrix (Fin n) (Fin n) ℝ) = reflectionIn v :=
  Matrix.toLin'.injective (LinearMap.ext fun w => by
    rw [toLin'_apply, toLin'_apply, reflectionIn_mulVec,
      pinPlusCover_mulVec_of_eq_ι (pinVector v hv) v rfl hv])

/-- The twisted action of `Pin⁺ₙ` on vectors is that of the covered matrix. -/
theorem involute_mul_ι_mul_inv (u : pinPlus n) (w : Fin n → ℝ) :
    involute (pinValue u) * ι (sumSquaresForm n) w * pinValue u⁻¹ =
      ι (sumSquaresForm n) ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
  have key : ∀ x ∈ pinPlus n, ∀ u : pinPlus n, (u : (CliffordAlgebra (sumSquaresForm n))ˣ) = x →
      ∀ w, involute (pinValue u) * ι (sumSquaresForm n) w * pinValue u⁻¹ =
        ι (sumSquaresForm n) ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro u hu w
      rcases hx with rfl | ⟨v, hxv, hv⟩
      · have h1 : u = pinPlusNegOne n := Subtype.ext hu
        have h2 : pinValue u = -1 := by rw [pinValue, hu]; rfl
        have h3 : pinValue u⁻¹ = -1 := by
          rw [pinValue, InvMemClass.coe_inv, hu, inv_neg, inv_one]; rfl
        rw [h2, h3, h1, MonoidHom.mem_ker.mp (pinPlusNegOne n).2, OneMemClass.coe_one, one_mulVec,
          map_neg, map_one, neg_one_mul, mul_neg_one, neg_neg]
      · have hvv : v ⬝ᵥ v = 1 := by
          have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
          rw [sumSquaresForm_apply] at hv
          exact hv.resolve_right fun h => by linarith
        obtain rfl : u = pinVector v hvv := pinPlus_ext (by rw [pinValue, hu, hxv]; rfl)
        rw [pinPlusCover_mulVec_of_eq_ι (pinVector v hvv) v rfl hvv]
        show involute (ι (sumSquaresForm n) v) * ι (sumSquaresForm n) w *
          ι (sumSquaresForm n) v = _
        rw [involute_ι, neg_mul, neg_mul, ι_mul_ι_mul_ι, polar_sumSquaresForm,
          sumSquaresForm_apply, hvv, one_smul, ← map_neg, neg_sub]
    | one =>
      intro u hu w
      obtain rfl : u = 1 := Subtype.ext hu
      rw [inv_one, map_one, OneMemClass.coe_one, one_mulVec]
      show involute (1 : CliffordAlgebra (sumSquaresForm n)) * _ * 1 = _
      rw [map_one, one_mul, mul_one]
    | mul x y hx hy ihx ihy =>
      intro u hu w
      obtain rfl : u = (⟨x, hx⟩ : pinPlus n) * ⟨y, hy⟩ := Subtype.ext hu
      rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← ihx ⟨x, hx⟩ rfl, ← ihy ⟨y, hy⟩ rfl,
        _root_.mul_inv_rev]
      show involute (pinValue ⟨x, hx⟩ * pinValue ⟨y, hy⟩) * _ *
        (pinValue (⟨y, hy⟩ : pinPlus n)⁻¹ * pinValue (⟨x, hx⟩ : pinPlus n)⁻¹) = _
      rw [map_mul]
      simp only [mul_assoc]
    | inv x hx ihx =>
      intro u hu w
      obtain rfl : u = (⟨x, hx⟩ : pinPlus n)⁻¹ := Subtype.ext hu
      obtain ⟨w, rfl⟩ : ∃ w', (pinPlusCover n ⟨x, hx⟩ : Matrix (Fin n) (Fin n) ℝ) *ᵥ w' = w :=
        ⟨(pinPlusCover n (⟨x, hx⟩ : pinPlus n)⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ w, by
          rw [mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one,
            OneMemClass.coe_one, one_mulVec]⟩
      have hi : involute (pinValue (⟨x, hx⟩ : pinPlus n)⁻¹) * involute (pinValue ⟨x, hx⟩) = 1 := by
        rw [← map_mul]
        show involute (((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
          CliffordAlgebra (sumSquaresForm n)) * (x : CliffordAlgebra (sumSquaresForm n))) = 1
        rw [Units.inv_mul, map_one]
      have hj : pinValue (⟨x, hx⟩ : pinPlus n)⁻¹ * pinValue ⟨x, hx⟩ = 1 := Units.inv_mul x
      rw [mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        OneMemClass.coe_one, one_mulVec, ← ihx ⟨x, hx⟩ rfl, inv_inv]
      calc _ = involute (pinValue (⟨x, hx⟩ : pinPlus n)⁻¹) * involute (pinValue ⟨x, hx⟩) *
            ι (sumSquaresForm n) w * (pinValue (⟨x, hx⟩ : pinPlus n)⁻¹ * pinValue ⟨x, hx⟩) := by
            simp only [mul_assoc]
        _ = _ := by rw [hi, hj, one_mul, mul_one]
  exact key u u.2 u rfl w

/-- Conjugation in `Pin⁺ₙ` moves both factors of a product of two vectors. -/
theorem conj_ι_mul_ι (u : pinPlus n) (a b : Fin n → ℝ) :
    pinValue u * (ι (sumSquaresForm n) a * ι (sumSquaresForm n) b) * pinValue u⁻¹ =
      ι (sumSquaresForm n) ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ a) *
        ι (sumSquaresForm n) ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ b) := by
  have hd := det_pinPlusCover_smul u
  set d := (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det
  have hdd : d * d = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 (pinPlusCover n u).2)
    simpa [det_mul] using this
  have hj : pinValue u⁻¹ * pinValue u = 1 :=
    Units.inv_mul (u : (CliffordAlgebra (sumSquaresForm n))ˣ)
  rw [← involute_mul_ι_mul_inv, ← involute_mul_ι_mul_inv, ← hd]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hdd, one_smul]
  calc _ = pinValue u * ι (sumSquaresForm n) a * 1 * ι (sumSquaresForm n) b * pinValue u⁻¹ := by
        simp only [mul_assoc, one_mul]
    _ = _ := by rw [← hj]; simp only [mul_assoc]

open Classical in
/-- The lift of a plane rotation to `Pin⁺ₙ`: the product of two unit vectors. -/
def pinTurn (u v : Fin n → ℝ) (t : ℝ) : pinPlus n :=
  if h : IsOrthoPair u v then
    pinVector (Real.cos (t / 2) • u + Real.sin (t / 2) • v) (h.turn (t / 2)).left *
      pinVector u h.left
  else 1

theorem pinValue_pinTurn {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    pinValue (pinTurn u v t) =
      ι (sumSquaresForm n) (Real.cos (t / 2) • u + Real.sin (t / 2) • v) *
        ι (sumSquaresForm n) u := by
  rw [pinTurn, dif_pos h]
  rfl

theorem pinValue_pinTurn_eq {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    pinValue (pinTurn u v t) = Real.cos (t / 2) • 1 +
      Real.sin (t / 2) • (ι (sumSquaresForm n) v * ι (sumSquaresForm n) u) := by
  rw [pinValue_pinTurn h, map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
    ι_sq_scalar, sumSquaresForm_apply, h.left, map_one]

/-- The lifts of plane rotations to `Pin⁺ₙ`. -/
def pinTurnSystem (n : ℕ) : TurnSystem n (pinPlus n) where
  π := pinPlusCover n
  turn := pinTurn
  turn_add {u v} h s t := by
    refine pinPlus_ext ?_
    show _ = pinValue (pinTurn u v s) * pinValue (pinTurn u v t)
    rw [pinValue_pinTurn_eq h, pinValue_pinTurn_eq h, pinValue_pinTurn_eq h]
    have hsq : ι (sumSquaresForm n) v * ι (sumSquaresForm n) u *
        (ι (sumSquaresForm n) v * ι (sumSquaresForm n) u) = -1 := by
      have hac := ι_mul_ι_add_swap (Q := sumSquaresForm n) u v
      rw [polar_sumSquaresForm, h.inner, mul_zero, map_zero, add_eq_zero_iff_eq_neg] at hac
      rw [mul_assoc, ← mul_assoc (ι (sumSquaresForm n) u), hac, neg_mul, mul_neg,
        mul_assoc (ι (sumSquaresForm n) v) (ι (sumSquaresForm n) u), ι_sq_scalar,
        sumSquaresForm_apply, h.left, map_one, mul_one, ι_sq_scalar, sumSquaresForm_apply, h.right,
        map_one]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hsq, one_mul, mul_one,
      add_div, Real.cos_add, Real.sin_add]
    module
  coe_π_turn {u v} h t := by
    rw [pinTurn, dif_pos h, map_mul, Submonoid.coe_mul, coe_pinPlusCover_pinVector,
      coe_pinPlusCover_pinVector, reflectionIn_mul_reflectionIn h t]
  conj_turn g {u v} h t := by
    refine pinPlus_ext ?_
    show pinValue g * pinValue (pinTurn u v t) * pinValue g⁻¹ = _
    rw [pinValue_pinTurn h, conj_ι_mul_ι, mulVec_add, mulVec_smul, mulVec_smul,
      pinValue_pinTurn (h.mulVec (pinPlusCover n g).2)]
  turn_neg_right {u v} h t := by
    refine pinPlus_ext ?_
    rw [pinValue_pinTurn h.neg_right, pinValue_pinTurn h, neg_div, Real.cos_neg, Real.sin_neg,
      smul_neg, neg_smul]

variable (hn : 3 ≤ n)

theorem pinValue_fullTurn : pinValue ((pinTurnSystem n).fullTurn (by omega)) = -1 := by
  show pinValue (pinTurn _ _ _) = _
  rw [pinValue_pinTurn_eq (isOrthoPair_single (by simp)), mul_div_cancel_left₀ _ two_ne_zero]
  simp

/-- A product of two unit vectors is a lifted rotation. -/
theorem pinVector_mul_mem {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    pinVector a ha * pinVector b hb ∈ (pinTurnSystem n).turnGroup hn 0 := by
  obtain ⟨w₀, hw₀⟩ := TurnSystem.exists_orthoPair hn hb
  obtain ⟨w, -, α, hw, rfl⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top hb ha
    ⟨w₀, Submodule.mem_top, hw₀⟩
  have he : pinVector _ ha * pinVector b hb = pinTurn b w (2 * α) := by
    refine pinPlus_ext ?_
    rw [pinValue_pinTurn hw, mul_div_cancel_left₀ _ two_ne_zero]
    rfl
  rw [he]
  exact (pinTurnSystem n).turn_mem_turnGroup_zero hn hw _

/-- An element of `Pin⁺ₙ` is a lifted rotation or one times a unit vector. -/
theorem mem_turnGroup_or_pinVector_mul_mem {r : Fin n → ℝ} (hr : r ⬝ᵥ r = 1) (g : pinPlus n) :
    g ∈ (pinTurnSystem n).turnGroup hn 0 ∨
      pinVector r hr * g ∈ (pinTurnSystem n).turnGroup hn 0 := by
  have hrr : pinVector r hr * pinVector r hr = 1 := pinPlus_ext (by
    show ι (sumSquaresForm n) r * ι (sumSquaresForm n) r = 1
    rw [ι_sq_scalar, sumSquaresForm_apply, hr, map_one])
  have hri : (pinVector r hr)⁻¹ = pinVector r hr := inv_eq_of_mul_eq_one_right hrr
  have hmem : ∀ x ∈ pinPlus n, ∀ g : pinPlus n, (g : (CliffordAlgebra (sumSquaresForm n))ˣ) = x →
      g ∈ (pinTurnSystem n).turnGroup hn 0 ∨
        pinVector r hr * g ∈ (pinTurnSystem n).turnGroup hn 0 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro g hg
      rcases hx with rfl | ⟨v, hxv, hv⟩
      · refine Or.inl ?_
        have h1 : g = (pinTurnSystem n).fullTurn (by omega) := pinPlus_ext (by
          rw [pinValue_fullTurn hn, pinValue, hg]; rfl)
        rw [h1]
        exact (pinTurnSystem n).fullTurn_mem_turnGroup hn 0
      · have hvv : v ⬝ᵥ v = 1 := by
          have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
          rw [sumSquaresForm_apply] at hv
          exact hv.resolve_right fun h => by linarith
        obtain rfl : g = pinVector v hvv := pinPlus_ext (by rw [pinValue, hg, hxv]; rfl)
        exact Or.inr (pinVector_mul_mem hn hr hvv)
    | one =>
      intro g hg
      obtain rfl : g = 1 := Subtype.ext hg
      exact Or.inl (one_mem _)
    | mul x y hx hy ihx ihy =>
      intro g hg
      obtain rfl : g = (⟨x, hx⟩ : pinPlus n) * ⟨y, hy⟩ := Subtype.ext hg
      rcases ihx ⟨x, hx⟩ rfl with h | h <;> rcases ihy ⟨y, hy⟩ rfl with h' | h'
      · exact Or.inl (mul_mem h h')
      · refine Or.inr ?_
        have := mul_mem ((pinTurnSystem n).conj_mem_turnGroup_zero hn (pinVector r hr) h) h'
        rwa [mul_assoc, inv_mul_cancel_left, mul_assoc] at this
      · exact Or.inr (by rw [← mul_assoc]; exact mul_mem h h')
      · refine Or.inl ?_
        have := mul_mem ((pinTurnSystem n).conj_mem_turnGroup_zero hn (pinVector r hr) h) h'
        rwa [hri, ← mul_assoc (pinVector r hr), hrr, one_mul, mul_assoc,
          ← mul_assoc (pinVector r hr), hrr, one_mul] at this
    | inv x hx ihx =>
      intro g hg
      obtain rfl : g = (⟨x, hx⟩ : pinPlus n)⁻¹ := Subtype.ext hg
      rcases ihx ⟨x, hx⟩ rfl with h | h
      · exact Or.inl (inv_mem h)
      · refine Or.inr ?_
        have := (pinTurnSystem n).conj_mem_turnGroup_zero hn (pinVector r hr) (inv_mem h)
        rwa [_root_.mul_inv_rev, mul_assoc, mul_assoc, hri, hrr, mul_one] at this
  exact hmem g g.2 g rfl

/-- The elements of `Spinₙ` are lifted rotations. -/
theorem mem_turnGroup_of_mem_spin {g : pinPlus n} (hg : g ∈ spinOfPinPlus n) :
    g ∈ (pinTurnSystem n).turnGroup hn 0 := by
  have hr : (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) ⬝ᵥ Pi.single ⟨0, by omega⟩ 1 = 1 := by simp
  refine (mem_turnGroup_or_pinVector_mul_mem hn hr g).resolve_right fun h => ?_
  have hd := (pinTurnSystem n).det_mat_of_mem hn h
  rw [TurnSystem.mat_mul, det_mul] at hd
  change (pinPlusCover n (pinVector _ hr) : Matrix (Fin n) (Fin n) ℝ).det *
    (pinPlusCover n g : Matrix (Fin n) (Fin n) ℝ).det = 1 at hd
  rw [coe_pinPlusCover_pinVector, det_reflectionIn hr, (mem_spinOfPinPlus_iff_det g).1 hg] at hd
  norm_num at hd

end CliffordAlgebra

namespace TurnSystem

open CliffordAlgebra

variable {n : ℕ} {H : Type*} [Group H] (T : TurnSystem n H) (hn : 3 ≤ n)

include hn

/-- An element of the common cover with `Pin⁺ₙ` is determined by its part in `Pin⁺ₙ`. -/
theorem fst_eq_one_of_mem_coverGroup {h : H}
    (hd : (h, 1) ∈ T.coverGroup (pinTurnSystem n) hn) : h = 1 := by
  rcases T.eq_or_eq_of_mem_coverGroup (pinTurnSystem n) hn hd
    ((T.π_eq_of_mem_coverGroup _ hn hd).trans (map_one _)) with e | e
  · exact congrArg Prod.fst e
  · exfalso
    have h1 : (1 : pinPlus n) = (pinTurnSystem n).fullTurn (by omega) := congrArg Prod.snd e
    have h2 : pinValue (1 : pinPlus n) = -1 := by rw [h1, pinValue_fullTurn hn]
    refine pinPlusNegOne_ne_one n (pinPlus_ext ?_)
    rw [h2]
    rfl

/-- **The spin group maps to the symmetry group**, over the covering of `SO(n)` and by elements
that commute with the kernel. -/
theorem exists_spinHom : ∃ s : spinOfPinPlus n →* H,
    (∀ z, T.π (s z) = pinPlusCover n z) ∧ ∀ z k, T.π k = 1 → Commute (s z) k := by
  let C := T.coverGroup (pinTurnSystem n) hn
  let f : C →* pinPlus n := (MonoidHom.snd H _).comp C.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun d hd => by
    have h1 : d.1.2 = 1 := hd
    exact Subtype.ext (Prod.ext (T.fst_eq_one_of_mem_coverGroup hn (h1 ▸ d.2)) h1)
  have hle : spinOfPinPlus n ≤ f.range := fun z hz => by
    have := mem_turnGroup_of_mem_spin hn hz
    rw [← T.map_snd_coverGroup (pinTurnSystem n) hn] at this
    obtain ⟨d, hd, e⟩ := this
    exact ⟨⟨d, hd⟩, e⟩
  let s : spinOfPinPlus n →* H := (MonoidHom.fst H _).comp (C.subtype.comp
    ((MonoidHom.ofInjective hf).symm.toMonoidHom.comp (Subgroup.inclusion hle)))
  have hs : ∀ z : spinOfPinPlus n, (s z, (z : pinPlus n)) ∈ C := fun z => by
    let d := (MonoidHom.ofInjective hf).symm (Subgroup.inclusion hle z)
    have h2 : d.1.2 = z := congrArg Subtype.val
      ((MonoidHom.ofInjective hf).apply_symm_apply (Subgroup.inclusion hle z))
    exact h2 ▸ d.2
  refine ⟨s, fun z => T.π_eq_of_mem_coverGroup _ hn (hs z), fun z k hk => ?_⟩
  have h1 := T.conj_mem_coverGroup (pinTurnSystem n) hn (g := (k, 1))
    (hk.trans (map_one _).symm) (hs z)
  have h2 := T.fst_eq_one_of_mem_coverGroup hn (h := k * s z * k⁻¹ * (s z)⁻¹) (by
    have := mul_mem h1 (inv_mem (hs z))
    simpa using this)
  exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h2)).symm

end TurnSystem

namespace SymmetryType

open CliffordAlgebra

variable {n : ℕ} {H : Type*} [Group H] {ρ : H →* orthogonalGroup (Fin n) ℝ}

/-- There is at most one homomorphism of the spin group over the covering of `SO(n)` by elements
that commute with the kernel: the lifted rotations are commutators. -/
theorem spinHom_unique (hn : 3 ≤ n) {s s' : spinOfPinPlus n →* H}
    (hs : ∀ z, ρ (s z) = pinPlusCover n z) (hs' : ∀ z, ρ (s' z) = pinPlusCover n z)
    (hc : ∀ z, ρ.CentralisesKer (s z)) (hc' : ∀ z, ρ.CentralisesKer (s' z)) : s = s' := by
  let U := pinTurnSystem n
  have hturn : ∀ {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ), U.turn u v t ∈ spinOfPinPlus n :=
    fun {u v} h t => (mem_spinOfPinPlus_iff_det _).2 (by
      show (U.π (U.turn u v t) : Matrix (Fin n) (Fin n) ℝ).det = 1
      rw [U.coe_π_turn h, det_rotationIn h])
  have key : ∀ {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ),
      s ⟨U.turn u v t, hturn h t⟩ = s' ⟨U.turn u v t, hturn h t⟩ := by
    intro u v h t
    obtain ⟨w, hw, hw'⟩ := exists_unit_orthogonal (n := n) (ι := Fin 2) (by simp; omega) ![u, v]
    have hvw : IsOrthoPair v w := ⟨h.right, hw, hw' 1⟩
    let a : spinOfPinPlus n := ⟨U.turn u v (t / 2), hturn h _⟩
    let y : spinOfPinPlus n := ⟨U.turn v w Real.pi, hturn hvw _⟩
    have hconj : U.turn v w Real.pi * U.turn u v (-(t / 2)) * (U.turn v w Real.pi)⁻¹ =
        U.turn u v (t / 2) := by
      rw [U.conj_turn _ h, U.coe_π_turn hvw, rotationIn_mulVec_left hvw,
        rotationIn_mulVec_of_orthogonal h.inner' (by rw [dotProduct_comm]; exact hw' 0),
        Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, U.turn_neg_right h, neg_neg]
    have he : (⟨U.turn u v t, hturn h t⟩ : spinOfPinPlus n) = a * y * a⁻¹ * y⁻¹ := by
      refine Subtype.ext ?_
      show U.turn u v t = U.turn u v (t / 2) * U.turn v w Real.pi * (U.turn u v (t / 2))⁻¹ *
        (U.turn v w Real.pi)⁻¹
      rw [U.turn_inv h, mul_assoc, mul_assoc, ← mul_assoc (U.turn v w Real.pi), hconj,
        ← U.turn_add h, add_halves]
    rw [he]
    simp only [map_mul, map_inv]
    exact (MonoidHom.commutator_eq_of_apply_eq (hc a) (hc' a) (hc' y) ((hs' a).trans (hs a).symm)
      ((hs' y).trans (hs y).symm)).symm
  have hle : U.turnGroup hn 0 ≤ (MonoidHom.eqLocus s s').map (spinOfPinPlus n).subtype := by
    refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
    · rintro _ rfl
      have h := isOrthoPair_single (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩) (by simp)
      exact ⟨⟨_, hturn h _⟩, key h _, rfl⟩
    · rintro _ ⟨u, -, v, -, t, h, rfl⟩
      exact ⟨⟨_, hturn h _⟩, key h _, rfl⟩
  refine MonoidHom.ext fun z => ?_
  obtain ⟨z', hz', e⟩ := hle (mem_turnGroup_of_mem_spin hn z.2)
  obtain rfl : z' = z := Subtype.ext e
  exact hz'

end SymmetryType

end
