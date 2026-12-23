import Canon.Skein.Surfaces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The polygon model of a closed surface is Hausdorff

The gluing relation of the polygon model `Canon.Skein.ClosedSurface g` is a closed subset of the
square of the disc, so the quotient of the compact disc is a Hausdorff space.
-/

namespace Canon.Skein

open Set

/-- The polygon model `ClosedSurface g` is Hausdorff. The graph of the gluing relation is closed
in the square of the disc: it is the diagonal, the finitely many pairs of corners, and the graphs
of the finitely many side gluings over closed sides; so the quotient map of the compact disc is
closed, and two distinct classes, compact in the disc, have disjoint saturated neighbourhoods. -/
instance ClosedSurface.t2Space (g : ℕ) : T2Space (ClosedSurface g) := by
  let code : Disc → ℂ ⊕ Option (ℕ × Bool × ℝ) := polygonCode g
  let u : Disc → ℝ := fun d => 4 * (g : ℝ) * Int.fract (Complex.arg d / (2 * Real.pi))
  have hin : ∀ d : Disc, ‖(d : ℂ)‖ < 1 → code d = .inl d := fun d hd => if_pos hd
  have hcode : ∀ d : Disc, ‖(d : ℂ)‖ = 1 → code d = if Int.fract (u d) = 0 then .inr none else
      .inr (some (⌊u d⌋₊ / 4, ⌊u d⌋₊ % 2 == 1,
        if ⌊u d⌋₊ % 4 < 2 then Int.fract (u d) else 1 - Int.fract (u d))) := fun d hd => by
    have h1 : code d = .inr (polygonEdgeCode g d) := if_neg (by rw [hd]; exact lt_irrefl 1)
    rw [h1]
    show Sum.inr (if Int.fract (u d) = 0 then none else some (⌊u d⌋₊ / 4, ⌊u d⌋₊ % 2 == 1,
      if ⌊u d⌋₊ % 4 < 2 then Int.fract (u d) else 1 - Int.fract (u d))) = _
    split_ifs <;> rfl
  have hpar : ∀ a b : ℕ, (a % 2 == 1) = (b % 2 == 1) → a % 2 = b % 2 := fun a b h => by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
  have hnorm : ∀ d : Disc, ‖(d : ℂ)‖ < 1 ∨ ‖(d : ℂ)‖ = 1 := fun d =>
    (mem_closedBall_zero_iff.1 d.2).lt_or_eq
  have hR : IsClosed {p : Disc × Disc | code p.1 = code p.2} := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hz : ∀ d : Disc, ‖(d : ℂ)‖ = 1 → code d = .inr none := fun d hd => by
        rw [hcode d hd]
        simp [u]
      have e : {p : Disc × Disc | code p.1 = code p.2} =
          diagonal Disc ∪ {p : Disc × Disc | ‖(p.1 : ℂ)‖ = 1 ∧ ‖(p.2 : ℂ)‖ = 1} := by
        ext ⟨a, b⟩
        change code a = code b ↔ a = b ∨ (‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1)
        constructor
        · intro h
          rcases hnorm a with ha | ha <;> rcases hnorm b with hb | hb
          · rw [hin a ha, hin b hb] at h
            exact Or.inl (Subtype.ext (Sum.inl_injective h))
          · rw [hin a ha, hz b hb] at h
            exact (Sum.inl_ne_inr h).elim
          · rw [hz a ha, hin b hb] at h
            exact (Sum.inr_ne_inl h).elim
          · exact Or.inr ⟨ha, hb⟩
        · rintro (h | ⟨ha, hb⟩)
          · rw [h]
          · rw [hz a ha, hz b hb]
      rw [e]
      exact isClosed_diagonal.union ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
    · have hpi := Real.pi_pos
      have hg' : (0 : ℝ) < 4 * g := by positivity
      have hg0 : (g : ℝ) ≠ 0 := by positivity
      let P : ℝ → Disc := fun x =>
        ⟨Complex.exp (((2 * Real.pi * x / (4 * g) : ℝ) : ℂ) * Complex.I),
          by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩
      have hPn : ∀ x, ‖(P x : ℂ)‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
      have hPc : Continuous P := Continuous.subtype_mk (by fun_prop) _
      have hu : ∀ x, u (P x) = 4 * g * Int.fract (x / (4 * g)) := by
        intro x
        show 4 * (g : ℝ) * Int.fract (Complex.arg (Complex.exp
          (((2 * Real.pi * x / (4 * g) : ℝ) : ℂ) * Complex.I)) / (2 * Real.pi)) = _
        rw [Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul,
          show ∀ m : ℝ, (2 * Real.pi * x / (4 * g) - m * (2 * Real.pi)) / (2 * Real.pi) =
            x / (4 * g) - m from fun m => by field_simp, Int.fract_sub_intCast]
      have hu1 : ∀ x : ℝ, 0 ≤ x → x < 4 * g → u (P x) = x := by
        intro x h0 h1
        rw [hu, Int.fract_eq_self.2 ⟨div_nonneg h0 hg'.le, (div_lt_one hg').2 h1⟩]
        field_simp
      have hvert : ∀ n : ℕ, code (P n) = .inr none := by
        intro n
        rw [hcode _ (hPn _)]
        refine if_pos ?_
        have e : u (P n) = ((n - 4 * g * ⌊(n : ℝ) / (4 * g)⌋ : ℤ) : ℝ) := by
          rw [hu, Int.fract]
          push_cast
          field_simp
        rw [e, Int.fract_intCast]
      have hub : ∀ d : Disc, 0 ≤ u d ∧ u d < 4 * g := fun d => by
        have h0 := Int.fract_nonneg (Complex.arg d / (2 * Real.pi))
        have h1 := Int.fract_lt_one (Complex.arg d / (2 * Real.pi))
        exact ⟨by positivity, by show 4 * (g : ℝ) * _ < _; nlinarith⟩
      have param_inj : ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 →
          4 * (g : ℝ) * Int.fract (Complex.arg z / (2 * Real.pi)) =
            4 * (g : ℝ) * Int.fract (Complex.arg w / (2 * Real.pi)) → z = w := by
        intro z w hz hw h
        obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (mul_left_cancel₀ hg'.ne' h)
        have h1 := Complex.neg_pi_lt_arg z
        have h2 := Complex.arg_le_pi z
        have h3 := Complex.neg_pi_lt_arg w
        have h4 := Complex.arg_le_pi w
        have hm' : Complex.arg z - Complex.arg w = m * (2 * Real.pi) := by
          rw [← hm]
          field_simp
        have hlo : (-1 : ℝ) < m := by nlinarith
        have hhi : (m : ℝ) < 1 := by nlinarith
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < 1 := by exact_mod_cast hhi
        have hm0 : m = 0 := by omega
        rw [hm0, Int.cast_zero, zero_mul] at hm'
        exact Complex.ext_norm_arg (hz.trans hw.symm) (sub_eq_zero.1 hm')
      have hparam : ∀ d : Disc, ‖(d : ℂ)‖ = 1 → P (u d) = d := fun d hd => by
        have e := hu1 (u d) (hub d).1 (hub d).2
        exact Subtype.ext (param_inj (hPn _) hd e)
      have hsplit : ∀ d : Disc, (⌊u d⌋₊ : ℝ) + Int.fract (u d) = u d := fun d => by
        rw [natCast_floor_eq_intCast_floor (hub d).1, Int.floor_add_fract]
      have hGR : ∀ m : ℕ, m < 4 * g → m % 4 < 2 → ∀ t ∈ Icc (0 : ℝ) 1,
          code (P (m + t)) = code (P (m + 3 - t)) := by
        intro m hm hm2 t ⟨ht0, ht1⟩
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rcases ht0.eq_or_lt with rfl | ht0'
        · rw [show (m : ℝ) + 0 = ((m : ℕ) : ℝ) by simp,
            show (m : ℝ) + 3 - 0 = ((m + 3 : ℕ) : ℝ) by push_cast; ring, hvert, hvert]
        rcases ht1.eq_or_lt with rfl | ht1'
        · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
            show (m : ℝ) + 3 - 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring, hvert, hvert]
        have hm1 : (m : ℝ) + 1 ≤ 4 * g := by exact_mod_cast (by omega : m + 1 ≤ 4 * g)
        have hm3 : (m : ℝ) + 3 ≤ 4 * g := by exact_mod_cast (by omega : m + 3 ≤ 4 * g)
        have hx : u (P (m + t)) = m + t := hu1 _ (by linarith) (by linarith)
        have hy : u (P (m + 3 - t)) = m + 3 - t := hu1 _ (by linarith) (by linarith)
        have fx : Int.fract ((m : ℝ) + t) = t :=
          Int.fract_eq_iff.2 ⟨ht0, ht1', m, by push_cast; ring⟩
        have fy : Int.fract ((m : ℝ) + 3 - t) = 1 - t :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, m + 2, by push_cast; ring⟩
        have kx : ⌊(m : ℝ) + t⌋₊ = m :=
          (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩
        have ky : ⌊(m : ℝ) + 3 - t⌋₊ = m + 2 :=
          (Nat.floor_eq_iff (by linarith)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [hcode _ (hPn _), hcode _ (hPn _), hx, hy, fx, fy, kx, ky, if_neg ht0'.ne',
          if_neg (sub_ne_zero.2 ht1'.ne'), if_pos hm2, if_neg (by omega : ¬(m + 2) % 4 < 2),
          show (m + 2) / 4 = m / 4 by omega, show (m + 2) % 2 = m % 2 by omega, sub_sub_cancel]
      let G : ℕ → Set (Disc × Disc) := fun m => (fun t : ℝ => (P (m + t), P (m + 3 - t))) '' Icc 0 1
      let W : Set (Disc × Disc) := (fun n : ℕ × ℕ => (P n.1, P n.2)) '' (Iio (4 * g) ×ˢ Iio (4 * g))
      have e : {p : Disc × Disc | code p.1 = code p.2} =
          diagonal Disc ∪ W ∪ ⋃ m ∈ {m : ℕ | m < 4 * g ∧ m % 4 < 2}, (G m ∪ Prod.swap ⁻¹' G m) := by
        ext ⟨a, b⟩
        constructor
        · intro h
          change code a = code b at h
          rcases hnorm a with ha | ha <;> rcases hnorm b with hb | hb
          · rw [hin a ha, hin b hb] at h
            exact Or.inl (Or.inl (show a = b from Subtype.ext (Sum.inl_injective h)))
          · rw [hin a ha, hcode b hb] at h
            split_ifs at h
          · rw [hcode a ha, hin b hb] at h
            split_ifs at h
          · rw [hcode a ha, hcode b hb] at h
            have hka : ⌊u a⌋₊ < 4 * g := (Nat.floor_lt (hub a).1).2 (by exact_mod_cast (hub a).2)
            have hkb : ⌊u b⌋₊ < 4 * g := (Nat.floor_lt (hub b).1).2 (by exact_mod_cast (hub b).2)
            have pa := hparam a ha
            have pb := hparam b hb
            rw [← hsplit a] at pa
            rw [← hsplit b] at pb
            have fa0 := Int.fract_nonneg (u a)
            have fa1 := Int.fract_lt_one (u a)
            by_cases hfa : Int.fract (u a) = 0 <;> by_cases hfb : Int.fract (u b) = 0
            · refine Or.inl (Or.inr ⟨(⌊u a⌋₊, ⌊u b⌋₊), ⟨hka, hkb⟩, ?_⟩)
              rw [hfa, add_zero] at pa
              rw [hfb, add_zero] at pb
              exact Prod.ext pa pb
            · rw [if_pos hfa, if_neg hfb] at h
              simp at h
            · rw [if_neg hfa, if_pos hfb] at h
              simp at h
            · rw [if_neg hfa, if_neg hfb] at h
              simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨h1, h2', h3⟩ := h
              have h2 := hpar _ _ h2'
              by_cases ca : ⌊u a⌋₊ % 4 < 2 <;> by_cases cb : ⌊u b⌋₊ % 4 < 2 <;>
                simp only [ca, cb, if_true, if_false] at h3
              · have hk : ⌊u a⌋₊ = ⌊u b⌋₊ := by omega
                refine Or.inl (Or.inl (show a = b from ?_))
                rw [← pa, ← pb, hk, h3]
              · have hk : ⌊u b⌋₊ = ⌊u a⌋₊ + 2 := by omega
                refine Or.inr (mem_iUnion₂.2 ⟨⌊u a⌋₊, ⟨hka, ca⟩,
                  Or.inl ⟨Int.fract (u a), ⟨fa0, fa1.le⟩, ?_⟩⟩)
                have e2 : (⌊u a⌋₊ : ℝ) + 3 - Int.fract (u a) = ⌊u b⌋₊ + Int.fract (u b) := by
                  rw [hk]
                  push_cast
                  linarith
                exact Prod.ext pa ((congrArg P e2).trans pb)
              · have hk : ⌊u a⌋₊ = ⌊u b⌋₊ + 2 := by omega
                have fb0 := Int.fract_nonneg (u b)
                have fb1 := Int.fract_lt_one (u b)
                refine Or.inr (mem_iUnion₂.2 ⟨⌊u b⌋₊, ⟨hkb, cb⟩,
                  Or.inr ⟨Int.fract (u b), ⟨fb0, fb1.le⟩, ?_⟩⟩)
                have e2 : (⌊u b⌋₊ : ℝ) + 3 - Int.fract (u b) = ⌊u a⌋₊ + Int.fract (u a) := by
                  rw [hk]
                  push_cast
                  linarith
                exact Prod.ext pb ((congrArg P e2).trans pa)
              · have hk : ⌊u a⌋₊ = ⌊u b⌋₊ := by omega
                refine Or.inl (Or.inl (show a = b from ?_))
                rw [← pa, ← pb, hk, show Int.fract (u a) = Int.fract (u b) by linarith]
        · rintro ((h | ⟨n, -, hn⟩) | h)
          · exact congrArg code (show a = b from h)
          · change code a = code b
            have h1 : P n.1 = a := congrArg Prod.fst hn
            have h2 : P n.2 = b := congrArg Prod.snd hn
            rw [← h1, ← h2, hvert, hvert]
          · obtain ⟨m, ⟨hm, hm2⟩, h⟩ := mem_iUnion₂.1 h
            change code a = code b
            rcases h with ⟨t, ht, hab⟩ | ⟨t, ht, hab⟩
            · have h1 : P (m + t) = a := congrArg Prod.fst hab
              have h2 : P (m + 3 - t) = b := congrArg Prod.snd hab
              rw [← h1, ← h2]
              exact hGR m hm hm2 t ht
            · have h1 : P (m + t) = b := congrArg Prod.fst hab
              have h2 : P (m + 3 - t) = a := congrArg Prod.snd hab
              rw [← h1, ← h2]
              exact (hGR m hm hm2 t ht).symm
      have hGc : ∀ m : ℕ, IsClosed (G m) := fun m =>
        (isCompact_Icc.image ((hPc.comp (by fun_prop)).prodMk (hPc.comp (by fun_prop)))).isClosed
      have hfin : {m : ℕ | m < 4 * g ∧ m % 4 < 2}.Finite :=
        (Set.finite_lt_nat (4 * g)).subset fun m hm => hm.1
      rw [e]
      exact (isClosed_diagonal.union
        (((Set.finite_Iio _).prod (Set.finite_Iio _)).image _).isClosed).union
        (hfin.isClosed_biUnion fun m _ => (hGc m).union ((hGc m).preimage continuous_swap))
  let q : Disc → ClosedSurface g := Quotient.mk (Setoid.ker code)
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have hsat : ∀ C : Set Disc, IsClosed C → IsClosed (q '' C) := by
    intro C hC
    refine hq.isClosed_preimage.1 ?_
    have e : q ⁻¹' (q '' C) =
        Prod.snd '' ({p : Disc × Disc | code p.1 = code p.2} ∩ Prod.fst ⁻¹' C) := by
      ext b
      constructor
      · rintro ⟨a, ha, hab⟩
        exact ⟨(a, b), ⟨Quotient.exact hab, ha⟩, rfl⟩
      · rintro ⟨⟨a, b'⟩, ⟨hab, ha⟩, rfl⟩
        exact ⟨a, ha, Quotient.sound hab⟩
    rw [e]
    exact ((hR.inter (hC.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := hq.surjective x
  obtain ⟨b, rfl⟩ := hq.surjective y
  have hA : IsClosed (q ⁻¹' {q a}) := by
    have := (hsat {a} isClosed_singleton).preimage hq.continuous
    rwa [image_singleton] at this
  have hB : IsClosed (q ⁻¹' {q b}) := by
    have := (hsat {b} isClosed_singleton).preimage hq.continuous
    rwa [image_singleton] at this
  have hAB : Disjoint (q ⁻¹' {q a}) (q ⁻¹' {q b}) :=
    Set.disjoint_left.2 fun c hca hcb => hxy ((mem_singleton_iff.1 hca).symm.trans hcb)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA.isCompact hB.isCompact hAB
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hsat _ hU.isClosed_compl).isOpen_compl,
    (hsat _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, hca⟩
    exact hc (hAU hca)
  · rintro ⟨c, hc, hcb⟩
    exact hc (hBV hcb)
  · refine Set.disjoint_left.2 fun z hzU hzV => ?_
    obtain ⟨c, rfl⟩ := hq.surjective z
    by_cases hcU : c ∈ U
    · by_cases hcV : c ∈ V
      · exact Set.disjoint_left.1 hUV hcU hcV
      · exact hzV ⟨c, hcV, rfl⟩
    · exact hzU ⟨c, hcU, rfl⟩

end Canon.Skein
