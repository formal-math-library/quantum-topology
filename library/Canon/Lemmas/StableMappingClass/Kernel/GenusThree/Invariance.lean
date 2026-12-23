/-
The twenty elements of genus three.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Span

/-!
# The twenty elements

The four pushes of the first two handles, their four pushes against the third, the six elements
and the conjugates of the six by the half turn of the third handle generate an abelian group
modulo the separating twists that the stabiliser of genus three preserves.

## Main results

* `StableMappingClass.Kernel.conj_mem_twentySpan`: invariance.
* `StableMappingClass.Kernel.commute_twenty`: commutativity.
-/

open scoped commutatorElement
open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (HandleFree levelTablesTwo)
open StableMappingClass.Johnson (homAction wordTorelli)

variable {Q : Type*} [Group Q] {π : wordStabilizer 3 →* Q}

/-- The half turn of the third handle. -/
def thirdTurn (π : wordStabilizer 3 →* Q) : Q :=
  part π 1 (pairWord (turnPlaces.getD 1 []))

/-- The half turn of the third handle seen from the pair `12`. -/
theorem thirdTurn_eq : thirdTurn π = part π 2 (pairWord (turnPlaces.getD 1 [])) := by
  refine (congrArg π (tripleWord_shift (l := turnPlaces.getD 1 []) (by decide) 1)).symm.trans ?_
  refine (map_tripleWord_eq π (l' := shiftPlaces 2 (turnPlaces.getD 1 []))
    (by decide +kernel)).trans
    ?_
  exact congrArg π (tripleWord_shift (by decide) 2)

/-- The twist and the half turn of the first handle seen from the pair `02`. -/
theorem part_one_first :
    part π 1 (pairWord [0]) = part π 0 (pairWord [0]) ∧
      part π 1 (pairWord (turnPlaces.getD 0 [])) = part π 0 (pairWord (turnPlaces.getD 0 [])) ∧
      part π 2 (pairWord (turnPlaces.getD 0 [])) = part π 0 (pairWord (turnPlaces.getD 1 [])) := by
  have h : ∀ (i j : Fin 3) (l l' : List ℕ), (∀ a ∈ l, a < 16) → (∀ a ∈ l', a < 16) →
      programTable (2 * 3) (withInverseTables tripleTables) (shiftPlaces i l) =
        programTable (2 * 3) (withInverseTables tripleTables) (shiftPlaces j l') →
      part π i (pairWord l) = part π j (pairWord l') := fun i j l l' hl hl' e =>
    ((congrArg π (tripleWord_shift hl i)).symm.trans (map_tripleWord_eq π e)).trans
      (congrArg π (tripleWord_shift hl' j))
  exact ⟨h 1 0 [0] [0] (by decide) (by decide) (by decide +kernel),
    h 1 0 (turnPlaces.getD 0 []) (turnPlaces.getD 0 []) (by decide) (by decide) (by decide +kernel),
    h 2 0 (turnPlaces.getD 0 []) (turnPlaces.getD 1 []) (by decide) (by decide)
      (by decide +kernel)⟩

/-- The half turn of the third handle commutes with the first two. -/
theorem commute_thirdTurn (γ : wordStabilizer 2) : Commute (thirdTurn π) (part π 0 γ) := by
  induction γ using forall_of_places with
  | one => rw [map_one]; exact Commute.one_right _
  | mul γ δ hγ hδ => rw [map_mul]; exact hγ.mul_right hδ
  | gen k hk =>
    have h : ((List.range 10).all fun k =>
        programTable (2 * 3) (withInverseTables tripleTables)
            (shiftPlaces 1 (turnPlaces.getD 1 []) ++ [k]) ==
          programTable (2 * 3) (withInverseTables tripleTables)
            ([k] ++ shiftPlaces 1 (turnPlaces.getD 1 []))) = true := by decide +kernel
    have h' := map_tripleWord_eq π (eq_of_beq (List.all_eq_true.1 h k (List.mem_range.2 hk)))
    have e : π (tripleWord (shiftPlaces 1 (turnPlaces.getD 1 []))) = thirdTurn π :=
      congrArg π (tripleWord_shift (by decide) 1)
    rw [tripleWord_append, tripleWord_append, map_mul, map_mul, e,
      tripleWord_single (show k < 16 by omega)] at h'
    exact h'

/-- The twenty elements. -/
def twenty (π : wordStabilizer 3 →* Q) : Fin ((4 + 4) + (6 + 6)) → Q :=
  Fin.append (Fin.append (fun i => pushes (part π 0) i) fun i => farPushes π i)
    (Fin.append (six π) fun i => thirdTurn π * six π i * (thirdTurn π)⁻¹)

/-- Their span. -/
def twentySpan (π : wordStabilizer 3 →* Q) : Subgroup Q := Subgroup.closure (Set.range (twenty π))

/-- The first four are the pushes of the pair `01`. -/
theorem twenty_pair (i : Fin 4) :
    twenty π (Fin.castAdd _ (Fin.castAdd _ i)) = pushes (part π 0) i := by
  rw [twenty, Fin.append_left, Fin.append_left]

/-- The next four are the pushes against the third handle. -/
theorem twenty_far (i : Fin 4) :
    twenty π (Fin.castAdd _ (Fin.natAdd _ i)) = farPushes π i := by
  rw [twenty, Fin.append_left, Fin.append_right]

/-- The next six are the six. -/
theorem twenty_six (i : Fin 6) : twenty π (Fin.natAdd _ (Fin.castAdd _ i)) = six π i := by
  rw [twenty, Fin.append_right, Fin.append_left]

/-- The last six are their conjugates by the half turn of the third handle. -/
theorem twenty_turned (i : Fin 6) :
    twenty π (Fin.natAdd _ (Fin.natAdd _ i)) = thirdTurn π * six π i * (thirdTurn π)⁻¹ := by
  rw [twenty, Fin.append_right, Fin.append_right]

/-- Each of the four families lies in the span. -/
theorem mem_twentySpan :
    (∀ n < 4, pushes (part π 0) n ∈ twentySpan π ∧ farPushes π n ∈ twentySpan π) ∧
      ∀ z ∈ sixSpan π, z ∈ twentySpan π ∧
        thirdTurn π * z * (thirdTurn π)⁻¹ ∈ twentySpan π := by
  refine ⟨fun n hn => ⟨Subgroup.subset_closure ⟨Fin.castAdd _ (Fin.castAdd _ ⟨n, hn⟩), ?_⟩,
    Subgroup.subset_closure ⟨Fin.castAdd _ (Fin.natAdd _ ⟨n, hn⟩), ?_⟩⟩, fun z hz => ?_⟩
  · exact twenty_pair ⟨n, hn⟩
  · exact twenty_far ⟨n, hn⟩
  · induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨Subgroup.subset_closure ⟨_, twenty_six i⟩,
        Subgroup.subset_closure ⟨_, twenty_turned i⟩⟩
    | one => simp
    | mul a b _ _ ha hb =>
      exact ⟨mul_mem ha.1 hb.1, by simpa [mul_assoc] using mul_mem ha.2 hb.2⟩
    | inv a _ ha => exact ⟨inv_mem ha.1, by simpa [mul_assoc] using inv_mem ha.2⟩

/-- To conjugate the span into itself it is enough to do so for the four families. -/
theorem conj_mem_twentySpan_of {σ : Q}
    (hp : ∀ n < 4, σ * pushes (part π 0) n * σ⁻¹ ∈ twentySpan π)
    (hf : ∀ n < 4, σ * farPushes π n * σ⁻¹ ∈ twentySpan π)
    (hs : ∀ i, σ * six π i * σ⁻¹ ∈ twentySpan π ∧
      σ * (thirdTurn π * six π i * (thirdTurn π)⁻¹) * σ⁻¹ ∈ twentySpan π)
    {z : Q} (hz : z ∈ twentySpan π) : σ * z * σ⁻¹ ∈ twentySpan π := by
  refine WordTable.conj_mem_closure ?_ hz
  rintro _ ⟨i, rfl⟩
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      rw [twenty_pair]
      exact hp i i.isLt
    | right i =>
      rw [twenty_far]
      exact hf i i.isLt
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      rw [twenty_six]
      exact (hs i).1
    | right i =>
      rw [twenty_turned]
      exact (hs i).2

/-- A single letter as the target of the action. -/
theorem part_conj_pushes (hπ : KillsAllSep π) (j : Fin 3) {l : List ℕ} {n m : ℕ} (hn : n < 4)
    (hm : m < 4)
    (he : ((List.range 4).all fun i => decide (netExponent
      ((programTable (2 * 2) (withInverseTables levelTablesTwo) l).getD n []) i =
        netExponent [2 * m] i)) = true) :
    part π j (pairWord l) * pushes (part π j) n * (part π j (pairWord l))⁻¹ =
      pushes (part π j) m := by
  rw [(pairFrame (hπ.pair j)).conj_eq_of_expo (commute_pushes (hπ.pair j)) hn
    (by intro c hc; simp at hc; omega) (expo_pairWord he), eval_singleton]

/-- The exchange of the pair `12`. -/
def upperSwap (π : wordStabilizer 3 →* Q) : Q := part π 2 (pairWord [10])

/-- The exchange of the pair `12` is an involution that exchanges the pairs `01` and `02`. -/
theorem upperSwap_spec (hπ : KillsAllSep π) :
    upperSwap π * upperSwap π = 1 ∧ (∀ γ, upperSwap π * part π 0 γ * (upperSwap π)⁻¹ = part π 1 γ) ∧
      ∀ γ, upperSwap π * part π 1 γ * (upperSwap π)⁻¹ = part π 0 γ := by
  have h₁ : ∀ γ, upperSwap π * part π 0 γ * (upperSwap π)⁻¹ = part π 1 γ := fun γ => by
    simpa [upperSwap] using congrArg π (pairExt_conj γ).1
  have h₂ : upperSwap π * upperSwap π = 1 := (hπ.pair 2).swap_sq
  refine ⟨h₂, h₁, fun γ => ?_⟩
  have hi : (upperSwap π)⁻¹ = upperSwap π := inv_eq_of_mul_eq_one_right h₂
  rw [← h₁, hi]
  simp [← mul_assoc, h₂]
  rw [mul_assoc, h₂, mul_one]

/-- The core element goes to the span of the six under the exchange. -/
theorem conj_upperSwap_tripleCore (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree) :
    upperSwap π * tripleCore π * (upperSwap π)⁻¹ ∈ sixSpan π := by
  obtain ⟨hE, h01, h10⟩ := upperSwap_spec hπ
  set E := upperSwap π
  set ρ := thirdTurn π
  set r' := part π 0 (pairWord (turnPlaces.getD 1 []))
  let D := part π 0 (pairWord bandPlaces)
  let v := pushes (part π 0) 3
  have hρ : E * ρ * E⁻¹ = r' := h10 _
  have hu : ρ * seatPush π 1 * ρ⁻¹ = pushes (part π 1) 3 :=
    part_conj_pushes hπ 1 (by omega) (by omega) (by decide +kernel)
  have hb : E * D * E⁻¹ = part π 0 (pairWord [0]) * loopPushes π 0 := by
    rw [h01, loopPushes_eq (show 0 < 4 by omega), if_pos rfl, ← part_one_first.1, ← map_mul,
      ← pairWord_append]
    exact map_pairWord_eq _ (by decide +kernel)
  have key : E * (ρ * tripleCore π * ρ⁻¹) * E⁻¹ ∈ sixSpan π := by
    rw [← (mixed_commutators hπ).2, conjugate_commutatorElement, conjugate_commutatorElement,
      (commute_thirdTurn (π := π) (pairWord bandPlaces)).eq, mul_inv_cancel_right, hu, hb]
    have hv : E * pushes (part π 1) 3 * E⁻¹ = v := h10 _
    rw [hv]
    have hA : Commute (part π 0 (pairWord [0])) v := by
      have := part_conj_pushes hπ 0 (l := [0]) (show 3 < 4 by omega) (show 3 < 4 by omega)
        (by decide +kernel)
      exact mul_inv_eq_iff_eq_mul.1 this
    refine commutator_symm_mem ?_
    rw [show ⁅v, part π 0 (pairWord [0]) * loopPushes π 0⁆ = ⁅v, part π 0 (pairWord [0])⁆ *
      (part π 0 (pairWord [0]) * ⁅v, loopPushes π 0⁆ * (part π 0 (pairWord [0]))⁻¹) by
        simp [commutatorElement_def, mul_assoc],
      commutatorElement_eq_one_iff_commute.2 hA.symm, one_mul]
    refine conj_mem_sixSpan hπ hker _ (commutator_loopPush_mem_sixSpan hπ hker ?_ (by omega))
    exact (pairWord_pushPlaces_mem (show 3 < 4 by omega)).2
  have hm := conj_mem_sixSpan hπ hker ((pairWord (turnPlaces.getD 1 []))⁻¹) key
  rw [map_inv, inv_inv] at hm
  change r'⁻¹ * (E * (ρ * tripleCore π * ρ⁻¹) * E⁻¹) * r' ∈ sixSpan π at hm
  rw [← hρ] at hm
  simpa [mul_assoc] using hm

/-- The stabiliser of the first two handles preserves the span. -/
theorem conj_part_zero_mem (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree)
    (γ : wordStabilizer 2) {z : Q} (hz : z ∈ twentySpan π) :
    part π 0 γ * z * (part π 0 γ)⁻¹ ∈ twentySpan π := by
  obtain ⟨hm, hm'⟩ := mem_twentySpan (π := π)
  refine conj_mem_twentySpan_of (fun n hn => ?_) (fun n hn => ?_) (fun i => ?_) hz
  · refine (Subgroup.closure_le _).2 ?_ ((pairFrame (hπ.pair 0)).conj_mem_closure γ
      (Subgroup.subset_closure ⟨n, hn, rfl⟩))
    rintro _ ⟨m, hmm, rfl⟩
    exact (hm m hmm).1
  · refine (Subgroup.closure_le _).2 ?_ ((farFrame hπ).conj_mem_closure γ
      (Subgroup.subset_closure ⟨n, hn, rfl⟩))
    rintro _ ⟨m, hmm, rfl⟩
    exact (hm m hmm).2
  · have h := hm' _ (conj_mem_sixSpan hπ hker γ (Subgroup.subset_closure ⟨i, rfl⟩))
    refine ⟨h.1, ?_⟩
    have c := commute_thirdTurn (π := π) γ
    have h₂ := h.2
    rw [show thirdTurn π * (part π 0 γ * six π i * (part π 0 γ)⁻¹) * (thirdTurn π)⁻¹ =
      (thirdTurn π * part π 0 γ) * six π i * ((part π 0 γ)⁻¹ * (thirdTurn π)⁻¹) by
        simp [mul_assoc], c.eq, ← c.inv_inv.eq] at h₂
    simpa [mul_assoc] using h₂

/-- The exchange of the pair `12` preserves the span. -/
theorem conj_upperSwap_mem (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree) {z : Q}
    (hz : z ∈ twentySpan π) : upperSwap π * z * (upperSwap π)⁻¹ ∈ twentySpan π := by
  obtain ⟨hE, h01, h10⟩ := upperSwap_spec hπ
  obtain ⟨hm, hm'⟩ := mem_twentySpan (π := π)
  obtain ⟨f₀, f₁, f₂, f₃⟩ := farPushes_eq (π := π)
  set E := upperSwap π with hEdef
  set ρ := thirdTurn π
  have six_mem : ∀ i, six π i ∈ sixSpan π := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hρ : E * ρ * E⁻¹ = part π 0 (pairWord (turnPlaces.getD 1 [])) := h10 _
  have hswap : ∀ n m, n < 4 → m < 4 → ((List.range 4).all fun i => decide (netExponent
      ((programTable (2 * 2) (withInverseTables levelTablesTwo) [10]).getD n []) i =
        netExponent [2 * m] i)) = true →
      E * pushes (part π 2) n * E⁻¹ = pushes (part π 2) m := fun n m hn hm he =>
    part_conj_pushes hπ 2 hn hm he
  have seat3 : ∀ j : Fin 3, part π j (pairWord (turnPlaces.getD 1 [])) * seatPush π j *
      (part π j (pairWord (turnPlaces.getD 1 [])))⁻¹ = pushes (part π j) 3 := fun j =>
    part_conj_pushes hπ j (by omega) (by omega) (by decide +kernel)
  have h13 : pushes (part π 1) 3 ∈ twentySpan π := by
    rw [← seat3 1]
    exact (hm' _ (six_mem 0)).2
  have h23 : pushes (part π 2) 3 ∈ twentySpan π := by
    rw [← seat3 2, ← thirdTurn_eq]
    exact (hm' _ (six_mem 1)).2
  have hsix : ∀ i, E * six π i * E⁻¹ ∈ twentySpan π := by
    intro i
    have hn := conj_upperSwap_tripleCore hπ hker
    set r := part π 0 (pairWord (turnPlaces.getD 0 [])) with hr_def
    have hr : E * r * E⁻¹ = r := (h01 _).trans part_one_first.2.1
    have hr' : E * part π 0 (pairWord (turnPlaces.getD 1 [])) * E⁻¹ = ρ := h01 _
    have hconj : ∀ (a b : Q), E * (a * b * a⁻¹) * E⁻¹ =
        (E * a * E⁻¹) * (E * b * E⁻¹) * (E * a * E⁻¹)⁻¹ := fun a b => by simp [mul_assoc]
    have hrn := conj_mem_sixSpan hπ hker (pairWord (turnPlaces.getD 0 [])) hn
    fin_cases i
    · change E * pushes (part π 1) 1 * E⁻¹ ∈ _
      exact (h10 _).symm ▸ (hm 1 (by omega)).1
    · change E * pushes (part π 2) 1 * E⁻¹ ∈ _
      rw [hswap 1 0 (by omega) (by omega) (by decide +kernel), ← f₁]
      exact (hm 1 (by omega)).2
    · exact (hm' _ hn).1
    · change E * (r * tripleCore π * r⁻¹) * E⁻¹ ∈ _
      rw [hconj, hr]
      exact (hm' _ hrn).1
    · change E * (part π 0 (pairWord (turnPlaces.getD 1 [])) * tripleCore π * _⁻¹) * E⁻¹ ∈ _
      rw [hconj, hr']
      exact (hm' _ hn).2
    · change E * (part π 0 (pairWord (turnPlaces.getD 1 [])) * (r * tripleCore π * r⁻¹) * _⁻¹) *
        E⁻¹ ∈ _
      rw [hconj, hr', hconj, hr]
      exact (hm' _ hrn).2
  refine conj_mem_twentySpan_of (fun n hn => ?_) (fun n hn => ?_) (fun i => ⟨hsix i, ?_⟩) hz
  · change E * part π 0 (pairWord (pushPlaces.getD n [])) * E⁻¹ ∈ _
    rw [h01]
    change pushes (part π 1) n ∈ _
    interval_cases n
    · exact f₀ ▸ (hm 0 (by omega)).2
    · exact (hm' _ (six_mem 0)).1
    · exact f₂ ▸ (hm 2 (by omega)).2
    · exact h13
  · interval_cases n
    · rw [f₀]; exact (h10 _).symm ▸ (hm 0 (by omega)).1
    · rw [f₁, hswap 0 1 (by omega) (by omega) (by decide +kernel)]
      exact (hm' _ (six_mem 1)).1
    · rw [f₂]; exact (h10 _).symm ▸ (hm 2 (by omega)).1
    · rw [f₃, hswap 2 3 (by omega) (by omega) (by decide +kernel)]
      exact h23
  · rw [show E * (ρ * six π i * ρ⁻¹) * E⁻¹ = (E * ρ * E⁻¹) * (E * six π i * E⁻¹) *
      (E * ρ * E⁻¹)⁻¹ by simp [mul_assoc], hρ]
    exact conj_part_zero_mem hπ hker _ (hsix i)

/-- The whole stabiliser preserves the span. -/
theorem conj_mem_twentySpan (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree)
    (x : wordStabilizer 3) {z : Q} (hz : z ∈ twentySpan π) :
    π x * z * (π x)⁻¹ ∈ twentySpan π := by
  obtain ⟨hE, -, -⟩ := upperSwap_spec hπ
  induction x using forall_of_pairExt generalizing z with
  | mul γ δ hγ hδ =>
    rw [map_mul, mul_inv_rev, show π γ * π δ * z * ((π δ)⁻¹ * (π γ)⁻¹) =
      π γ * (π δ * z * (π δ)⁻¹) * (π γ)⁻¹ by simp [mul_assoc]]
    exact hγ (hδ hz)
  | h₀ γ => exact conj_part_zero_mem hπ hker γ hz
  | h₂ γ =>
    have hi : (upperSwap π)⁻¹ = upperSwap π := inv_eq_of_mul_eq_one_right hE
    let F := part π 0 (pairWord [10])
    have e : π (pairExt 2 γ) = F * upperSwap π * part π 0 γ * (F * upperSwap π)⁻¹ := by
      rw [← (pairExt_conj γ).2, ← (pairExt_conj γ).1]
      simp [F, upperSwap, mul_assoc]
    have hF : ∀ w ∈ twentySpan π, F⁻¹ * w * F ∈ twentySpan π := fun w hw => by
      have := conj_part_zero_mem hπ hker (pairWord [10])⁻¹ hw
      rwa [map_inv, inv_inv] at this
    have h₁ := hF z hz
    have h₂ := conj_upperSwap_mem hπ hker h₁
    have h₃ := conj_part_zero_mem hπ hker γ h₂
    have h₄ := conj_upperSwap_mem hπ hker h₃
    have h₅ := conj_part_zero_mem hπ hker (pairWord [10]) h₄
    rw [hi] at h₂ h₃ h₄ h₅
    rw [e]
    simpa [F, hi, mul_assoc] using h₅

/-- **The twenty commute.** -/
theorem commute_twenty (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree) {a b : Q}
    (ha : a ∈ twentySpan π) (hb : b ∈ twentySpan π) : Commute a b := by
  obtain ⟨hE, h01, h10⟩ := upperSwap_spec hπ
  let C : Subgroup Q := Subgroup.centralizer (twentySpan π : Set Q)
  have hconj : ∀ x : wordStabilizer 3, ∀ a ∈ C, π x * a * (π x)⁻¹ ∈ C := fun x a ha w hw => by
    have hw' := conj_mem_twentySpan hπ hker x⁻¹ hw
    rw [map_inv, inv_inv] at hw'
    have := (Commute.conj_iff (π x)).2 (show Commute ((π x)⁻¹ * w * π x) a from ha _ hw')
    simpa [mul_assoc] using this.eq
  have hbp : homAction 2 (pairWord [12] : MulAut (HandleFree 2)) = 1 :=
    (pairWord_pushPlaces_mem (show 3 < 4 by omega)).2
  -- the push along the last generator of the pair `01` is central
  have hseed : pushes (part π 0) 3 ∈ C := fun w hw => by
    refine (commute_of_mem_closure (z := pushes (part π 0) 3) (fun c hc => ?_) hw).symm.eq
    obtain ⟨i, rfl⟩ := hc
    have hsix : ∀ j, Commute (pushes (part π 0) 3) (six π j) := fun j =>
      commute_sixSpan hπ hbp (Subgroup.subset_closure ⟨j, rfl⟩)
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        rw [twenty_pair]
        exact (pairFrame (hπ.pair 0)).commute_torelli (commute_pushes (hπ.pair 0)) hbp
          ⟨i, i.isLt, rfl⟩
      | right i =>
        rw [twenty_far]
        exact (farFrame hπ).commute_torelli (commute_farPushes hπ) hbp ⟨i, i.isLt, rfl⟩
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        rw [twenty_six]
        exact hsix i
      | right i =>
        rw [twenty_turned]
        have e : thirdTurn π * pushes (part π 0) 3 * (thirdTurn π)⁻¹ = pushes (part π 0) 3 := by
          rw [pushes, (commute_thirdTurn _).eq, mul_inv_cancel_right]
        exact e ▸ (Commute.conj_iff (thirdTurn π)).2 (hsix i)
  have hpair : ∀ (j : Fin 3), ∀ n < 4, pushes (part π j) n ∈ C := by
    have h0 : ∀ n < 4, pushes (part π 0) n ∈ C := by
      have hn : ∀ (l : List ℕ) (m n : ℕ), m < 4 → n < 4 → ((List.range 4).all fun i =>
          decide (netExponent ((programTable (2 * 2) (withInverseTables levelTablesTwo) l).getD
            m []) i = netExponent [2 * n] i)) = true →
          pushes (part π 0) m ∈ C → pushes (part π 0) n ∈ C := fun l m n hm hn he h => by
        rw [← part_conj_pushes hπ 0 hm hn he]
        exact hconj _ _ h
      have h2 : pushes (part π 0) 2 ∈ C :=
        hn [10] 3 2 (by omega) (by omega) (by decide +kernel) hseed
      intro n h
      interval_cases n
      · exact hn (invWord (turnPlaces.getD 0 [])) 2 0 (by omega) (by omega) (by decide +kernel) h2
      · exact hn (invWord (turnPlaces.getD 1 [])) 3 1 (by omega) (by omega) (by decide +kernel)
          hseed
      · exact h2
      · exact hseed
    have h1 : ∀ n < 4, pushes (part π 1) n ∈ C := fun n hn => by
      rw [pushes, ← h01]
      exact hconj _ _ (h0 n hn)
    intro j n hn
    fin_cases j
    · exact h0 n hn
    · exact h1 n hn
    · change π (pairExt 2 _) ∈ C
      rw [← (pairExt_conj _).2, map_mul, map_mul, map_inv]
      exact hconj _ _ (h1 n hn)
  have hcore : tripleCore π ∈ C := by
    rw [tripleCore, commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (part π 0 _)]
    exact mul_mem (hpair 2 1 (by omega)) (hconj _ _ (inv_mem (hpair 2 1 (by omega))))
  have hsixC : ∀ i, six π i ∈ C := by
    intro i
    fin_cases i
    exacts [hpair 1 1 (by omega), hpair 2 1 (by omega), hcore, hconj _ _ hcore, hconj _ _ hcore,
      hconj _ _ (hconj _ _ hcore)]
  have hle : twentySpan π ≤ C := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨f₀, f₁, f₂, f₃⟩ := farPushes_eq (π := π)
    have hfar : ∀ n < 4, farPushes π n ∈ C := by
      intro n hn
      interval_cases n
      exacts [f₀ ▸ hpair 1 0 (by omega), f₁ ▸ hpair 2 0 (by omega), f₂ ▸ hpair 1 2 (by omega),
        f₃ ▸ hpair 2 2 (by omega)]
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => rw [twenty_pair]; exact hpair 0 i i.isLt
      | right i => rw [twenty_far]; exact hfar i i.isLt
    | right i =>
      induction i using Fin.addCases with
      | left i => rw [twenty_six]; exact hsixC i
      | right i => rw [twenty_turned]; exact hconj _ _ (hsixC i)
  exact (hle ha b hb).symm

end StableMappingClass.Kernel
