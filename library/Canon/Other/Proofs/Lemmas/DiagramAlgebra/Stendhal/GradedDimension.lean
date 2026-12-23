import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandCases

/-!
# Graded dimensions of the tensor product algebra

The graded dimension of the diagrams of `T^lam` between two triples is the twisted Shapovalov form
of their standard vectors: both satisfy the same recursions at the last strand of the top triple.

## Main statements

* `Canon.TensorProductAlgebra.eval₂_gdim`: the graded dimension is the form.
-/

noncomputable section

namespace Canon

universe u v

open Stendhal QuantumGroup QuantumGroup.HighestWeightTensor
open scoped Classical
open LaurentPolynomial (T)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

namespace Stendhal

variable {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- The algebra without strands has a unit map onto the ground field. -/
def counitOfNoStrands (h : KLR.size ν + ℓ = 0) : StendhalAlgebra P lam ν →ₐ[k] k :=
  StendhalAlgebra.lift
    (fun g => match g with
      | .e _ => 1
      | .x _ => 0
      | .tau _ => 0)
    (by
      have hnil : ∀ w : Triple ν ℓ, w.1 = [] := fun w =>
        List.length_eq_zero_iff.1 (w.length_eq.trans h)
      have huniq : ∀ w z : Triple ν ℓ, w = z := fun w z =>
        Triple.ext ((hnil w).trans (hnil z).symm)
      intro a b hr
      cases hr with
      | e_mul_e w z => simp [huniq w z]
      | sum_e =>
        obtain ⟨l, hl⟩ := Quot.exists_rep
          ((Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none)
        let w : Triple ν ℓ := ⟨l, hl⟩
        rw [map_sum, Finset.sum_eq_single w (fun z _ hz => absurd (huniq z w) hz) (by simp)]
        simp
      | x_out | tau_out | x_mul_x | tau_mul_tau | tau_mul_x | x_mul_e | tau_mul_e => simp
      | x_red w l₁ l₂ hw | tau_red w l₁ l₂ hw | tau_mul_x_left w l₁ l₂ _ _ hw
      | x_mul_tau_left w l₁ l₂ _ _ hw | tau_sq_black w l₁ l₂ _ _ hw
      | tau_sq_black_red w l₁ l₂ _ _ hw | tau_sq_red_black w l₁ l₂ _ _ hw
      | braid_black w l₁ l₂ _ _ _ hw | braid_red_middle w l₁ l₂ _ _ _ hw
      | braid_red_outer w l₁ l₂ _ _ _ hw =>
        have := hnil w
        rw [hw] at this
        simp at this)

end Stendhal

namespace TensorProductAlgebra

/-- Without strands the only diagram is the empty one. -/
lemma gdim_eq_one {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = 0)
    (w z : Triple ν ℓ) : gdim P lam w z = 1 := by
  have hnil : ∀ w : Triple ν ℓ, w.1 = [] := fun w =>
    List.length_eq_zero_iff.1 (w.length_eq.trans h)
  have huniq : ∀ w' : Triple ν ℓ, w' = w := fun w' => Triple.ext ((hnil w').trans (hnil w).symm)
  have he : ∀ w' : Triple ν ℓ, e P lam w' = 1 := fun w' => by
    rw [← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam,
      Finset.sum_eq_single w' (fun u _ hu => absurd ((huniq u).trans (huniq w').symm) hu)
        (by simp)]
    rfl
  have hscalar : ∀ y : TensorProductAlgebra P lam ν, ∃ c : k, algebraMap k _ c = y := fun y => by
    obtain ⟨r, rfl⟩ := ofStendhal_surjective P lam y
    induction r using StendhalAlgebra.induction with
    | algebraMap c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
    | e w' => exact ⟨1, by rw [map_one]; exact (he w').symm⟩
    | x a => exact ⟨0, by rw [StendhalAlgebra.x_out P lam (by omega), map_zero, map_zero]⟩
    | tau a => exact ⟨0, by rw [StendhalAlgebra.tau_out P lam (by omega), map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := And.intro ha hb
      exact ⟨c + c', by rw [map_add, map_add, hc, hc']⟩
    | mul a b ha hb =>
      obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := And.intro ha hb
      exact ⟨c * c', by rw [map_mul, map_mul, hc, hc']⟩
  let χ : TensorProductAlgebra P lam ν →ₐ[k] k :=
    descend (counitOfNoStrands P h) fun w' ⟨i, l, hl⟩ => by simp [hnil w'] at hl
  have hne : (1 : TensorProductAlgebra P lam ν) ≠ 0 := fun h1 => by
    simpa using congrArg χ h1
  refine LaurentPolynomial.ext fun n => ?_
  rw [coeff_gdim, show (1 : LaurentPolynomial ℤ) = T 0 from LaurentPolynomial.T_zero.symm,
    LaurentPolynomial.T_apply]
  rcases eq_or_ne 0 n with rfl | hn
  · rw [if_pos rfl, show corner P lam w z 0 = k ∙ (1 : TensorProductAlgebra P lam ν) from
      le_antisymm (fun y _ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
        ⟨SetLike.GradedOne.one_mem, by rw [he, mul_one], by rw [he, mul_one]⟩),
      finrank_span_singleton hne, Nat.cast_one]
    obtain ⟨c, rfl⟩ := hscalar y
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [if_neg hn, show corner P lam w z n = ⊥ from eq_bot_iff.2 fun y hy => ?_, finrank_bot,
      Nat.cast_zero]
    obtain ⟨c, rfl⟩ := hscalar y
    have h0 : algebraMap k _ c ∈ degreePiece P lam ν 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
    exact Submodule.disjoint_def.1
      ((isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep.pairwiseDisjoint hn)
      _ h0 hy.1

/-- The value of a power of `q`. -/
lemma eval₂_T (a : ℤ) : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar (T a) =
    ((qVar ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
  LaurentPolynomial.eval₂_T _ _ _

lemma qVar_pow_zpow (d : ℕ) (e : ℤ) :
    ((qVar ^ d) ^ e : (RatFunc ℚ)ˣ) = qVar ^ ((d : ℤ) * e) := by
  rw [← zpow_natCast, ← zpow_mul]

/-- The recursion at a last black strand. -/
lemma eval₂_gdim_black {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (j : I)
    (w : Triple ν ℓ) (z : Triple (ν + Finsupp.single j 1) ℓ)
    (ih : ∀ v : Triple ν ℓ,
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar (gdim P lam w v) =
        quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam v.1)) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
        (gdim P lam ((addsLastStrandLeft lam ν j).extend w) z) =
      quasiRTwistedForm D lam (standardVector D lam (w.1 ++ [some j]))
        (standardVector D lam z.1) := by
  set h := addsLastStrandLeft lam ν j
  set g := h.blackDegrees (P := P) rfl z
  have hd : (0 : ℤ) < 2 * D.d j := by have := D.d_pos j; omega
  have hrec := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar)
    (h.one_sub_mul_gdim_extend g w (by simp) fun _ => hd)
  have hne : (1 : RatFunc ℚ) - ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← pow_mul, eq_comm, Units.val_eq_one,
      ← zpow_natCast, ← zpow_zero qVar] at h0
    have := qVar_zpow_injective h0
    have := D.d_pos j
    omega
  refine mul_left_cancel₀ hne ?_
  rw [one_sub_mul_quasiRTwistedForm_standardVector_black, ← Finset.sum_filter]
  simp only [map_mul, map_sub, map_one, map_sum, eval₂_T] at hrec
  rw [show ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 =
    ((qVar ^ g.dot : (RatFunc ℚ)ˣ) : RatFunc ℚ) by
      rw [show g.dot = ((D.d j * 2 : ℕ) : ℤ) by push_cast; exact mul_comm _ _, zpow_natCast,
        ← Units.val_pow_eq_pow_val, ← pow_mul]]
  refine hrec.trans (Finset.sum_bij'
    (fun (d : h.lengths z) _ => KLR.size ν + ℓ - d)
    (fun a ha => ⟨KLR.size ν + ℓ - a,
      (h.sub_mem_lengths (by simp) z (Finset.mem_filter.1 ha).2).2⟩)
    (fun d _ => ?_) (fun _ _ => Finset.mem_univ _) (fun d _ => ?_) (fun a ha => ?_)
    fun d _ => ?_)
  · obtain ⟨A, B, hz, hA, -, -, -⟩ := h.exists_split z d
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (h.getElem?_position z d).1⟩
    rw [hz]
    simp
    omega
  · have := h.le_of_mem_lengths d
    exact Subtype.ext (by simp; omega)
  · have := (h.sub_mem_lengths (by simp) z (Finset.mem_filter.1 ha).2).1
    simp
    omega
  · obtain ⟨hget, hin⟩ := h.getElem?_position z d
    rw [show quasiRTwistedForm D lam (standardVector D lam w.1)
          (standardVector D lam (z.1.eraseIdx (KLR.size ν + ℓ - d))) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
          (gdim P (fun a => lam (Fin.castAdd 0 a)) w (h.inner z d)) by
      rw [← hin]; exact (ih (h.inner z d)).symm,
      mul_sub, mul_one, ← Units.val_mul, ← zpow_add, qVar_pow_zpow, qVar_pow_zpow]
    have e1 := strandWeight_eraseIdx (D := D) lam hget
    congr 5
    · show g.cycle d = _
      simp only [g, AddsLastStrand.blackDegrees]
      rw [e1]
    · show g.rel d = _
      simp only [g, AddsLastStrand.blackDegrees]
      rw [e1]
      ring

/-- The recursion at a last red strand. -/
lemma eval₂_gdim_red {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ)
    (w : Triple ν ℓ) (z : Triple ν (ℓ + 1))
    (ih : ∀ v : Triple ν ℓ,
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar (gdim P (Fin.init lam) w v) =
        quasiRTwistedForm D (Fin.init lam) (standardVector D (Fin.init lam) w.1)
          (standardVector D (Fin.init lam) v.1)) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
        (gdim P lam ((addsLastStrandLastRed lam ν).extend w) z) =
      quasiRTwistedForm D lam (standardVector D lam (w.1 ++ [none]))
        (standardVector D lam z.1) := by
  set h := addsLastStrandLastRed lam ν
  have hcount : redCount z.1 = ℓ + 1 := z.redCount_eq
  obtain ⟨z₁, bs, hz⟩ := exists_eq_append_none (z := z.1)
    (by rw [← redCount_eq_redStrands, hcount]; omega)
  have hz₁ : redCount z₁ = ℓ := by
    rw [hz, redCount_append] at hcount
    have : redCount (List.map some bs) = 0 := by
      rw [redCount_eq_redStrands, redStrands, List.countP_map]
      simp
    simp only [redCount, this] at hcount
    omega
  have hlen : ∀ d : h.lengths z, (d : ℕ) = bs.length ∧ (h.inner z d).1 = z₁ ++ bs.map some := by
    intro d
    obtain ⟨A, B, hz', -, hB, hin, hno⟩ := h.exists_split z d
    obtain ⟨rfl, hB'⟩ : A = z₁ ∧ B = bs.map some := by
      have e := hz'.symm.trans hz
      rcases List.append_eq_append_iff.1 e with ⟨as, h1, h2⟩ | ⟨as, h1, h2⟩
      · rcases as with _ | ⟨c, as⟩
        · simp at h1 h2
          exact ⟨h1.symm, h2⟩
        · simp at h2
          exact absurd (by rw [h2.2]; simp) (hno rfl)
      · rcases as with _ | ⟨c, as⟩
        · simp at h1 h2
          exact ⟨h1, h2.symm⟩
        · simp only [List.cons_append, List.cons.injEq] at h2
          have : none ∈ List.map some bs := by rw [h2.2]; simp
          simp at this
    exact ⟨by rw [← hB, hB', List.length_map], by rw [hin, hB']⟩
  let c : ℤ := (bs.map fun b => (D.d b : ℤ) * lam (Fin.last ℓ) b).sum
  have hn : z₁.length + bs.length = KLR.size ν + ℓ := by
    have := z.length_eq
    rw [hz] at this
    simp at this
    omega
  have hcyc := cycleProd_red_mul_e_mem_degreePiece (P := P) (lam := lam) bs z₁ [] z (by simp [hz])
  rw [show (bs.map fun b => (D.d b : ℤ) * redValue lam (redCount z₁) b).sum = c by
    simp [c, hz₁, redValue, Fin.last]] at hcyc
  rw [hn] at hcyc
  set g := h.redDegrees (P := P) rfl z c fun d => by rw [(hlen d).1]; exact hcyc
  have hmem : bs.length ∈ h.lengths z := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    obtain ⟨A, B, s, hz', hA, hB, hc, hx⟩ :=
      exists_split_cycleTriple h.size_eq (show bs.length ≤ KLR.size ν + ℓ by omega) z
    obtain ⟨rfl, hsB⟩ := List.append_inj (hz'.symm.trans hz) (by omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsB
    exact ⟨fun hc' => by simpa using (hx.1 hc').2, by rw [hc, List.getLast?_append]; rfl⟩
  have hrec := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar)
    (h.gdim_extend_of_none g w rfl)
  rw [Fintype.sum_eq_single (⟨bs.length, hmem⟩ : h.lengths z)
    fun d hd => absurd (Subtype.ext (hlen d).1) hd] at hrec
  rw [hrec, map_mul, eval₂_T, standardVector_append_none, hz,
    quasiRTwistedForm_standardVector_red, ih, (hlen ⟨bs.length, hmem⟩).2]
  rfl

/-- The graded dimension of the diagrams between two triples is the twisted Shapovalov form of
their standard vectors. -/
theorem eval₂_gdim {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ} (w z : Triple ν ℓ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar (gdim P lam w z) =
      quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam z.1) := by
  suffices key : ∀ (l : List (Option I)) (ℓ : ℕ) (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)
      (w z : Triple ν ℓ), w.1 = l →
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar (gdim P lam w z) =
        quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam z.1) from
    key w.1 ℓ lam ν w z rfl
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro ℓ lam ν w z hw
    have h0 : KLR.size ν + ℓ = 0 := by rw [← w.length_eq, hw]; rfl
    obtain rfl : ℓ = 0 := by omega
    have hz : z.1 = [] := List.length_eq_zero_iff.1 (by rw [z.length_eq, h0])
    rw [gdim_eq_one P h0, hw, hz, standardVector_nil, quasiRTwistedForm_empty, map_one,
      map_one, mul_one]
  | append_singleton l s ih =>
    intro ℓ lam ν w z hw
    cases s with
    | some j =>
      have hj : ν j ≠ 0 := by
        have hm : (some j : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simpa [Multiset.mem_replicate] using hm
      obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single j 1 :=
        ⟨ν - Finsupp.single j 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
      obtain ⟨w', rfl⟩ := (addsLastStrandLeft lam ν j).exists_extend
        (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      rw [AddsLastStrand.extend_val]
      exact eval₂_gdim_black P lam ν j w' z fun v => ih ℓ lam ν w' v hl
    | none =>
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := by
        have hm : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simp [Multiset.mem_replicate] at hm
        exact ⟨ℓ - 1, by omega⟩
      obtain ⟨w', rfl⟩ := (addsLastStrandLastRed lam ν).exists_extend
        (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      rw [AddsLastStrand.extend_val]
      exact eval₂_gdim_red P lam ν w' z fun v => ih ℓ (Fin.init lam) ν w' v hl

end TensorProductAlgebra

end Canon

end
