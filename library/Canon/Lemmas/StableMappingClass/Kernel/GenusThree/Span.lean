/-
The span of the commutators of the pushes of the third handle.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Loops
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration

/-!
# The six elements

Modulo the separating twists the commutators of the pushes of the third handle are, up to its
twist, two bounding pair maps and four conjugates of their commutator with the band twist of the
first two handles.  These six span a subgroup that the stabiliser of the first two handles
preserves and that its Torelli elements centralise.

## Main results

* `StableMappingClass.Kernel.conj_mem_sixSpan`, `commute_sixSpan`: invariance.
* `StableMappingClass.Kernel.commutator_loopPushes_mem_sixSpan`
-/

open scoped commutatorElement
open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (HandleFree levelTablesTwo)
open StableMappingClass.Johnson (homAction wordTorelli)

/-- The Torelli group inside the stabiliser of genus three. -/
def torelliThree : Subgroup (wordStabilizer 3) := (wordTorelli 3).subgroupOf (wordStabilizer 3)

/-- It is normal. -/
theorem normal_torelliThree : torelliThree.Normal :=
  ⟨fun _ hx σ => Johnson.conj_mem_wordTorelli σ.2 hx⟩

variable {Q : Type*} [Group Q] {π : wordStabilizer 3 →* Q}

/-- Conjugation preserves the image of the Torelli group. -/
theorem conj_mem_map_torelliThree (σ : wordStabilizer 3) {a : Q}
    (ha : a ∈ torelliThree.map π) : π σ * a * (π σ)⁻¹ ∈ torelliThree.map π := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨σ * x * σ⁻¹, normal_torelliThree.conj_mem x hx σ, by simp⟩

/-- The product rule for commutators with central values. -/
theorem commutator_mul_right_eq {a b c : Q} (h : Commute b ⁅a, c⁆) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by simp [commutatorElement_def, mul_assoc],
    h.eq, mul_inv_cancel_right]

/-- The inverse rule for commutators with central values. -/
theorem commutator_inv_right_eq {a b : Q} (h : Commute b ⁅a, b⁆) : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  rw [show ⁅a, b⁻¹⁆ = b⁻¹ * ⁅a, b⁆⁻¹ * b by simp [commutatorElement_def, mul_assoc],
    h.inv_inv.eq, inv_mul_cancel_right]

/-- The element on the three handles: the commutator of a seat push with the band twist. -/
def tripleCore (π : wordStabilizer 3 →* Q) : Q :=
  ⁅seatPush π 2, part π 0 (pairWord bandPlaces)⁆

/-- The six elements. -/
def six (π : wordStabilizer 3 →* Q) : Fin 6 → Q :=
  let r := part π 0 (pairWord (turnPlaces.getD 0 []))
  let r' := part π 0 (pairWord (turnPlaces.getD 1 []))
  ![seatPush π 1, seatPush π 2, tripleCore π, r * tripleCore π * r⁻¹, r' * tripleCore π * r'⁻¹,
    r' * (r * tripleCore π * r⁻¹) * r'⁻¹]

/-- Their span. -/
def sixSpan (π : wordStabilizer 3 →* Q) : Subgroup Q := Subgroup.closure (Set.range (six π))

/-- The mixed commutators of the pushes of the third handle. -/
theorem mixed_commutators (hπ : KillsAllSep π) :
    ⁅loopPushes π 1, loopPushes π 0⁆ = tripleCore π ∧
      ⁅part π 0 (pairWord bandPlaces), seatPush π 1⁆ = tripleCore π := by
  have hF := loopFrame (π := π)
  have hc := commute_commutator_loopPushes hπ
  obtain ⟨hc₀, hc₁⟩ := commutator_loopPushes hπ
  obtain ⟨-, -, d1, d3⟩ := conj_loopPushes (π := π)
  set d := part π 0 (pairWord bandPlaces)
  have hT : thirdTwist π ∈ Subgroup.zpowers (thirdTwist π) := Subgroup.mem_zpowers _
  have hdt : Commute d (thirdTwist π) := (commute_thirdTwist _).symm
  have hx : ∀ i < 4, loopPushes π i ∈ four (loopPushes π) := fun i hi => ⟨i, hi, rfl⟩
  have hcen : ∀ {z : Q}, z ∈ commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)) →
      ∀ b ∈ Subgroup.closure (loopGens π), Commute z b := fun hz b hb =>
    commute_of_mem_closure (fun a ha => hF.commute_commutatorSpan hc hz ha) hb
  have hm : ∀ i < 4, loopPushes π i ∈ Subgroup.closure (loopGens π) := fun i hi =>
    Subgroup.subset_closure (Or.inl (hx i hi))
  have hcs : ∀ {a b : Q}, a ∈ Subgroup.closure (loopGens π) →
      b ∈ Subgroup.closure (loopGens π) → ∀ c ∈ Subgroup.closure (loopGens π),
      Commute c ⁅a, b⁆ := fun ha hb c hc' =>
    (hcen (hF.commutator_span_mem hc ha hb) c hc').symm
  have htm : thirdTwist π ∈ Subgroup.closure (loopGens π) :=
    Subgroup.subset_closure (Or.inr hT)
  -- expansion of commutators
  have mulR : ∀ {a b c : Q}, a ∈ Subgroup.closure (loopGens π) →
      b ∈ Subgroup.closure (loopGens π) → c ∈ Subgroup.closure (loopGens π) →
      ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := fun ha hb hc' =>
    commutator_mul_right_eq (hcs ha hc' _ hb)
  have invR : ∀ {a b : Q}, a ∈ Subgroup.closure (loopGens π) →
      b ∈ Subgroup.closure (loopGens π) → ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := fun ha hb =>
    commutator_inv_right_eq (hcs ha hb _ hb)
  have cT : ∀ i < 4, ⁅loopPushes π i, thirdTwist π⁆ = 1 := fun i hi =>
    commutatorElement_eq_one_iff_commute.2 (hF.commute_x _ hT i hi).symm
  have first : ⁅loopPushes π 1, loopPushes π 0⁆ = tripleCore π := by
    have e : d * ⁅loopPushes π 1, loopPushes π 3⁆ * d⁻¹ =
        ⁅loopPushes π 1, loopPushes π 3⁆ * ⁅loopPushes π 1, loopPushes π 0⁆ := by
      rw [conjugate_commutatorElement, d1, d3]
      have m0 := hm 0 (by omega)
      have m1 := hm 1 (by omega)
      have m3 := hm 3 (by omega)
      have p1 := mul_mem m3 (inv_mem m1)
      have p2 := mul_mem p1 m0
      have p3 := mul_mem p2 m1
      have p4 := mul_mem p3 (inv_mem m3)
      have p5 := mul_mem p4 (inv_mem m1)
      have p6 := mul_mem p5 m3
      rw [mulR m1 p6 (inv_mem htm), mulR m1 p5 m3, mulR m1 p4 (inv_mem m1),
        mulR m1 p3 (inv_mem m3), mulR m1 p2 m1, mulR m1 p1 m0, mulR m1 m3 (inv_mem m1),
        invR m1 m1, invR m1 m3, invR m1 htm, cT 1 (by omega), commutatorElement_self]
      simp [mul_assoc]
      rw [← commutatorElement_inv, inv_mul_cancel]
    rw [hc₁] at e
    have cu := (commute_seatPush hπ (j := 2) (Or.inr rfl)).2
    set t := thirdTwist π
    set u := seatPush π 2
    have hmid : d * (u⁻¹ * t⁻¹ * t⁻¹) * d⁻¹ = d * u⁻¹ * d⁻¹ * (t⁻¹ * t⁻¹) := by
      have ct : Commute (t⁻¹ * t⁻¹) d⁻¹ :=
        (hdt.symm.inv_inv).mul_left hdt.symm.inv_inv
      rw [mul_assoc u⁻¹, ← mul_assoc d, mul_assoc (d * u⁻¹), ct.eq, ← mul_assoc]
    rw [hmid] at e
    have ct' : Commute (t⁻¹ * t⁻¹) ⁅loopPushes π 1, loopPushes π 0⁆ := by
      have := (hcs (hm 1 (by omega)) (hm 0 (by omega)) t⁻¹ (inv_mem htm))
      exact this.mul_left this
    rw [mul_assoc u⁻¹, mul_assoc u⁻¹, ct'.eq, ← mul_assoc u⁻¹] at e
    have e' := mul_right_cancel e
    rw [eq_inv_mul_iff_mul_eq] at e'
    rw [show tripleCore π = ⁅u, d⁆ from rfl, commutatorElement_def u d]
    simpa only [mul_assoc] using e'.symm
  refine ⟨first, ?_⟩
  have hw : ∀ {n : ℕ} (w : List ℕ), n < 4 → (∀ c ∈ w, c < 8) →
      ((List.range 4).all fun i => decide (netExponent
        ((programTable (2 * 2) (withInverseTables levelTablesTwo) bandPlaces).getD n []) i =
          netExponent w i)) = true →
      ∃ z ∈ commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)),
        d * loopPushes π n * d⁻¹ = z * eval (loopPushes π) w := by
    intro n w hn hw he
    have h₁ := hF.conj_wordHom_mem hc (pairWord bandPlaces) (gen 2 n)
    have h₂ := mul_mem h₁ (wordHom_div_mem (x := loopPushes π)
      (Z := commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)))
      (fun z hz a ha => hF.commute_commutatorSpan hc hz (Or.inl ha))
      (fun a ha b hb => Frame.commutator_mem_commutatorSpan ha hb) (expo_pairWord he))
    rw [wordHom_gen hn, wordHom_eval hw] at h₂
    refine ⟨d * loopPushes π n * d⁻¹ * (eval (loopPushes π) w)⁻¹, ?_,
      (inv_mul_cancel_right _ _).symm⟩
    simpa only [mul_assoc, inv_mul_cancel_left] using h₂
  obtain ⟨z, hz, ez⟩ := hw [0] (show 0 < 4 by omega) (by simp) (by decide +kernel)
  obtain ⟨z', hz', ez'⟩ := hw [4, 1, 2] (show 2 < 4 by omega) (by simp) (by decide +kernel)
  have m0 := hm 0 (by omega)
  have m1 := hm 1 (by omega)
  have m2 := hm 2 (by omega)
  have hy : eval (loopPushes π) [4, 1, 2] =
      loopPushes π 2 * (loopPushes π 0)⁻¹ * loopPushes π 1 := by
    simp [eval, letter, mul_assoc]
  have hy' : eval (loopPushes π) [0] = loopPushes π 0 := by simp [eval, letter]
  rw [hy'] at ez
  rw [hy] at ez'
  have hym := mul_mem (mul_mem m2 (inv_mem m0)) m1
  have e : d * ⁅loopPushes π 0, loopPushes π 2⁆ * d⁻¹ =
      ⁅loopPushes π 0, loopPushes π 2⁆ * (⁅loopPushes π 1, loopPushes π 0⁆)⁻¹ := by
    rw [conjugate_commutatorElement, ez, ez',
      commutator_mul_central (hcen hz _ m0) (hcen hz _ hym) (hcen hz' _ m0) (hcen hz' _ hym)
        (hcen hz _ (commutatorSpan_le_closure hz')),
      mulR m0 (mul_mem m2 (inv_mem m0)) m1, mulR m0 m2 (inv_mem m0), invR m0 m0,
      commutatorElement_self, commutatorElement_inv]
    simp
  rw [hc₀, first] at e
  set t := thirdTwist π
  set u := seatPush π 1
  have cu : Commute u t := (commute_seatPush hπ (j := 1) (Or.inl rfl)).2
  have hmid : d * (u⁻¹ * t⁻¹ * t⁻¹) * d⁻¹ = t⁻¹ * t⁻¹ * (d * u⁻¹ * d⁻¹) := by
    have c1 : Commute (t⁻¹ * t⁻¹) (d * u⁻¹) :=
      ((hdt.symm.inv_left).mul_left hdt.symm.inv_left).mul_right
        ((cu.symm.inv_inv).mul_left cu.symm.inv_inv)
    rw [mul_assoc u⁻¹, ← mul_assoc d, ← c1.eq]
    simp [mul_assoc]
  have c2 : Commute (t⁻¹ * t⁻¹) u⁻¹ := (cu.symm.inv_inv).mul_left cu.symm.inv_inv
  rw [hmid, mul_assoc u⁻¹, ← c2.eq, mul_assoc (t⁻¹ * t⁻¹) u⁻¹] at e
  have e' := mul_left_cancel e
  rw [← inv_inj, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv] at e'
  rw [commutatorElement_def, mul_assoc d u, e', mul_inv_cancel_right]

/-- The place `12` is the bounding pair map of genus one. -/
theorem coe_pairWord_bpMap :
    (pairWord [12] : MulAut (HandleFree 2)) =
      (Torelli.bpMap 0 1 one_lt_two : MulAut (HandleFree 2)) :=
  mul_one _

/-- The four pushes lie in the Torelli group of genus two. -/
theorem pairWord_pushPlaces_mem {n : ℕ} (hn : n < 4) :
    (pairWord (pushPlaces.getD n []) : MulAut (HandleFree 2)) ∈ wordTorelli 2 := by
  have h : (pairWord [12] : MulAut (HandleFree 2)) ∈ wordTorelli 2 :=
    coe_pairWord_bpMap ▸ Johnson.bpMap_mem_wordTorelli 0 1 one_lt_two
  have h' : (pairWord [13] : MulAut (HandleFree 2)) ∈ wordTorelli 2 := by
    rw [show [13] = invWord [12] from rfl, pairWord_invWord]
    exact inv_mem h
  have hc : ∀ c l, (pairWord l : MulAut (HandleFree 2)) ∈ wordTorelli 2 →
      (pairWord (c ++ l ++ invWord c) : MulAut (HandleFree 2)) ∈ wordTorelli 2 := fun c l hl => by
    rw [pairWord_append, pairWord_append, pairWord_invWord]
    exact Johnson.conj_mem_wordTorelli (pairWord c).2 hl
  interval_cases n
  exacts [hc [0, 4, 0, 10] [13] h', hc [2, 6, 2] [13] h', hc [10] [12] h, h]

/-- Each of the six is in the image of the Torelli group. -/
theorem sixSpan_le_map_torelliThree : sixSpan π ≤ torelliThree.map π := by
  have hu : ∀ j : Fin 3, seatPush π j ∈ torelliThree.map π := fun j =>
    ⟨_, pairExt_mem_wordTorelli j (pairWord_pushPlaces_mem (show 1 < 4 by omega)), rfl⟩
  have hn : tripleCore π ∈ torelliThree.map π := by
    rw [tripleCore, commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (part π 0 _)]
    exact mul_mem (hu 2) (conj_mem_map_torelliThree _ (inv_mem (hu 2)))
  rw [sixSpan, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hu 1, hu 2, hn, conj_mem_map_torelliThree _ hn, conj_mem_map_torelliThree _ hn,
    conj_mem_map_torelliThree _ (conj_mem_map_torelliThree _ hn)]

/-- A power of the twist of the third handle outside the identity is not of Torelli type. -/
theorem thirdTwist_zpow_eq_one {m : ℤ} (hker : π.ker ≤ torelliThree)
    (h : thirdTwist π ^ m ∈ torelliThree.map π) : m = 0 := by
  obtain ⟨x, hx, e⟩ := h
  have hk : x⁻¹ * pairExt 1 (pairWord [2]) ^ m ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, e]
    exact inv_mul_cancel _
  have h₂ : pairExt 1 (pairWord [2]) ^ m ∈ torelliThree := by
    simpa using mul_mem hx (hker hk)
  let v : Homology 3 := Unimodular.inclVec (pairEmb 1) (Unimodular.topB 1)
  let a : Homology 3 := Unimodular.inclVec (pairEmb 1) (Unimodular.topA 1)
  let A := Torelli.wordAction 3 (pairExt 1 (pairWord [2]))
  have e₂ : (pairWord [2] : MulAut (HandleFree 2)) = (Torelli.levelA 2 1 : MulAut (HandleFree 2)) :=
    mul_one _
  have hA : A a = a ∧ A v = v - a := by
    change homAction 3 (Handles.ext (pairEmb 1) _) a = a ∧
      homAction 3 (Handles.ext (pairEmb 1) _) v = v - a
    rw [Subgroup.coe_subtype, e₂, Unimodular.homAction_ext_inclVec,
      Unimodular.homAction_ext_inclVec,
      Torelli.homAction_levelA_top.1, Torelli.homAction_levelA_top.2, map_sub]
    exact ⟨rfl, rfl⟩
  have hpow : ∀ k : ℤ, (A ^ k) a = a ∧ (A ^ k) v = v - k • a := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hA.1, hA.2, map_sub, ih.1,
        ih.2, add_smul, one_smul]
      exact ⟨rfl, by abel⟩
    | pred k ih =>
      have i₁ : A⁻¹ a = a := (LinearEquiv.symm_apply_eq A).2 hA.1.symm
      have i₂ : A⁻¹ v = v + a := (LinearEquiv.symm_apply_eq A).2 (by rw [map_add, hA.1, hA.2]; abel)
      rw [zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, i₁, i₂, map_add, ih.1,
        ih.2, sub_smul, one_smul]
      exact ⟨rfl, by abel⟩
  have h₃ : (A ^ m) v = v := by
    rw [show A ^ m = 1 by rw [← map_zpow]; exact h₂.2]
    rfl
  have h₄ : m • a = 0 := sub_eq_self.1 ((hpow m).2.symm.trans h₃)
  have := congrArg (fun f : Homology 3 => f (Sum.inl (pairEmb 1 (Fin.last 1)))) h₄
  simpa [a, Unimodular.inclVec_single, Unimodular.topA] using this

/-- The commutators of the pushes of the third handle lie over the six. -/
theorem commutator_loopPushes_mem_sixSpan (hπ : KillsAllSep π) :
    commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)) ≤
        sixSpan π ⊔ Subgroup.zpowers (thirdTwist π) ∧
      sixSpan π ≤ commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)) := by
  have hF := loopFrame (π := π)
  have hc := commute_commutator_loopPushes hπ
  obtain ⟨hc₀, hc₁⟩ := commutator_loopPushes hπ
  obtain ⟨hm, -⟩ := mixed_commutators hπ
  obtain ⟨⟨r0, r1⟩, ⟨s1, s0, s2⟩, -⟩ := conj_loopPushes (π := π)
  set r := part π 0 (pairWord (turnPlaces.getD 0 []))
  set r' := part π 0 (pairWord (turnPlaces.getD 1 []))
  set t := thirdTwist π
  have m12 : ⁅loopPushes π 1, loopPushes π 2⁆ = six π 3 := by
    change _ = r * tripleCore π * r⁻¹
    rw [← hm, conjugate_commutatorElement, r1, r0]
  have m30 : ⁅loopPushes π 3, loopPushes π 0⁆ = six π 4 := by
    change _ = r' * tripleCore π * r'⁻¹
    rw [← hm, conjugate_commutatorElement, s1, s0]
  have m32 : ⁅loopPushes π 3, loopPushes π 2⁆ = six π 5 := by
    change _ = r' * six π 3 * r'⁻¹
    rw [← m12, conjugate_commutatorElement, s1, s2]
  have m10 : ⁅loopPushes π 1, loopPushes π 0⁆ = six π 2 := hm
  have six_mem : ∀ i, six π i ∈ sixSpan π := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  constructor
  · refine sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right
    let M := sixSpan π ⊔ Subgroup.zpowers t
    have ht : t ∈ M := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have hs : ∀ i, six π i ∈ M := fun i => Subgroup.mem_sup_left (six_mem i)
    have h02 : ⁅loopPushes π 0, loopPushes π 2⁆ ∈ M :=
      hc₀ ▸ mul_mem (mul_mem (inv_mem (hs 0)) (inv_mem ht)) (inv_mem ht)
    have h13 : ⁅loopPushes π 1, loopPushes π 3⁆ ∈ M :=
      hc₁ ▸ mul_mem (mul_mem (inv_mem (hs 1)) (inv_mem ht)) (inv_mem ht)
    have h10 : ⁅loopPushes π 1, loopPushes π 0⁆ ∈ M := m10 ▸ hs 2
    have h12 : ⁅loopPushes π 1, loopPushes π 2⁆ ∈ M := m12 ▸ hs 3
    have h30 : ⁅loopPushes π 3, loopPushes π 0⁆ ∈ M := m30 ▸ hs 4
    have h32 : ⁅loopPushes π 3, loopPushes π 2⁆ ∈ M := m32 ▸ hs 5
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi hj
    change ⁅loopPushes π i, loopPushes π j⁆ ∈ M
    generalize loopPushes π = x at h02 h13 h10 h12 h30 h32 ⊢
    interval_cases i <;> interval_cases j <;>
      first
      | assumption
      | (apply commutator_symm_mem; assumption)
      | simp only [commutatorElement_self, one_mem]
  · rw [sixSpan, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hx : ∀ i < 4, loopPushes π i ∈ four (loopPushes π) := fun i hi => ⟨i, hi, rfl⟩
    have ht : t ∈ commutatorSpan (loopPushes π) (Subgroup.zpowers t) :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have hseat : ∀ {a b u : Q}, a ∈ four (loopPushes π) → b ∈ four (loopPushes π) →
        ⁅a, b⁆ = u⁻¹ * t⁻¹ * t⁻¹ →
        u ∈ commutatorSpan (loopPushes π) (Subgroup.zpowers t) := by
      intro a b u ha hb e
      have h1 := mul_mem (mul_mem (Frame.commutator_mem_commutatorSpan
        (T := Subgroup.zpowers t) ha hb) ht) ht
      rw [e, inv_mul_cancel_right, inv_mul_cancel_right] at h1
      exact inv_mem_iff.1 h1
    fin_cases i
    · exact hseat (hx 0 (by omega)) (hx 2 (by omega)) hc₀
    · exact hseat (hx 1 (by omega)) (hx 3 (by omega)) hc₁
    · exact m10 ▸ Frame.commutator_mem_commutatorSpan (hx 1 (by omega)) (hx 0 (by omega))
    · exact m12 ▸ Frame.commutator_mem_commutatorSpan (hx 1 (by omega)) (hx 2 (by omega))
    · exact m30 ▸ Frame.commutator_mem_commutatorSpan (hx 3 (by omega)) (hx 0 (by omega))
    · exact m32 ▸ Frame.commutator_mem_commutatorSpan (hx 3 (by omega)) (hx 2 (by omega))

/-- Torelli elements of the span are in the span of the six. -/
theorem mem_sixSpan (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree) {z : Q}
    (hz : z ∈ commutatorSpan (loopPushes π) (Subgroup.zpowers (thirdTwist π)))
    (hM : z ∈ torelliThree.map π) : z ∈ sixSpan π := by
  obtain ⟨hle, hge⟩ := commutator_loopPushes_mem_sixSpan hπ
  have hcomm : ∀ a ∈ sixSpan π, Commute a (thirdTwist π) := fun a ha =>
    (loopFrame (π := π)).commute_commutatorSpan (commute_commutator_loopPushes hπ) (hge ha)
      (Or.inr (Subgroup.mem_zpowers _))
  obtain ⟨a, ha, m, rfl⟩ : ∃ a ∈ sixSpan π, ∃ m : ℤ, a * thirdTwist π ^ m = z := by
    let P : Subgroup Q :=
      { carrier := {z | ∃ a ∈ sixSpan π, ∃ m : ℤ, a * thirdTwist π ^ m = z}
        one_mem' := ⟨1, one_mem _, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, l, rfl⟩
          refine ⟨a * b, mul_mem ha hb, m + l, ?_⟩
          rw [zpow_add, mul_assoc, mul_assoc, ← mul_assoc b, ((hcomm b hb).zpow_right m).eq,
            mul_assoc]
        inv_mem' := by
          rintro _ ⟨a, ha, m, rfl⟩
          refine ⟨a⁻¹, inv_mem ha, -m, ?_⟩
          rw [mul_inv_rev, zpow_neg, ((hcomm a ha).zpow_right m).inv_inv.eq] }
    exact (show sixSpan π ⊔ Subgroup.zpowers (thirdTwist π) ≤ P from
      sup_le (fun a ha => ⟨a, ha, 0, by simp⟩) (by
        rintro _ ⟨m, rfl⟩
        exact ⟨1, one_mem _, m, one_mul _⟩)) (hle hz)
  have hm : thirdTwist π ^ m ∈ torelliThree.map π := by
    simpa using mul_mem (inv_mem (sixSpan_le_map_torelliThree ha)) hM
  rw [thirdTwist_zpow_eq_one hker hm, zpow_zero, mul_one]
  exact ha

/-- The stabiliser of the first two handles preserves the span of the six. -/
theorem conj_mem_sixSpan (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree)
    (γ : wordStabilizer 2) {z : Q} (hz : z ∈ sixSpan π) :
    part π 0 γ * z * (part π 0 γ)⁻¹ ∈ sixSpan π :=
  mem_sixSpan hπ hker
    ((loopFrame (π := π)).conj_mem_commutatorSpan (commute_commutator_loopPushes hπ) γ
      ((commutator_loopPushes_mem_sixSpan hπ).2 hz))
    (conj_mem_map_torelliThree _ (sixSpan_le_map_torelliThree hz))

/-- Torelli elements of the first two handles centralise the six. -/
theorem commute_sixSpan (hπ : KillsAllSep π) {γ : wordStabilizer 2}
    (hγ : homAction 2 (γ : MulAut (HandleFree 2)) = 1) {z : Q} (hz : z ∈ sixSpan π) :
    Commute (part π 0 γ) z :=
  (loopFrame (π := π)).commute_of_homAction_eq_one (commute_commutator_loopPushes hπ) hγ
    ((commutator_loopPushes_mem_sixSpan hπ).2 hz)

/-- The commutator of a Torelli element of the first two handles with a push of the third lies in
the span of the six. -/
theorem commutator_loopPush_mem_sixSpan (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree)
    {γ : wordStabilizer 2} (hγ : homAction 2 (γ : MulAut (HandleFree 2)) = 1) {n : ℕ}
    (hn : n < 4) : ⁅part π 0 γ, loopPushes π n⁆ ∈ sixSpan π := by
  refine mem_sixSpan hπ hker
    ((loopFrame (π := π)).conj_commutator_mem (commute_commutator_loopPushes hπ) hγ hn) ?_
  have hm : part π 0 γ ∈ torelliThree.map π :=
    ⟨pairExt 0 γ, pairExt_mem_wordTorelli 0 ⟨γ.2, hγ⟩, rfl⟩
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (loopPushes π n)]
  exact mul_mem hm (conj_mem_map_torelliThree _ (inv_mem hm))

end StableMappingClass.Kernel
