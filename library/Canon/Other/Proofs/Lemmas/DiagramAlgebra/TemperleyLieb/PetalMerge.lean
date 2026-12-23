import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PathBlocks

/-!
# Strands join the bundles of a petal

A strand next to a bundle joins it, or closes an arc with its first or last strand. When both
bundles of a petal gain a strand and one of them gets an arc, the arc slides over the hole, where
it either dies or closes to a scalar.

## Main results

* `Canon.StrandPoint.splits_joinLeft`, `Canon.StrandPoint.splits_joinRight`
* `Canon.StrandShift.PetalModel.arcLeft_eq_zero`, `Canon.StrandShift.PetalModel.arcs_eq_smul`
-/

noncomputable section

namespace Canon

namespace StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] {S : StrandShift δ R}
  {c d : ℕ} {f f' : R}

/-- Strands on the right turn to strands on the left. -/
theorem IsTurn.stable_iterate (h : S.IsTurn c d f f') : ∀ m : ℕ,
    S.IsTurn (c + m) (d + m) f (S.sh m f')
  | 0 => h
  | m + 1 => by rw [S.sh_succ']; exact (h.stable_iterate m).stable

variable (S)

/-- The half turn of an arc with the first strand of a bundle. -/
def turnedArcLeft (q : Kˣ) (a : ℕ) : R :=
  S.projection q a * (S.sh a S.cap * S.projection q (a + 1))

/-- The half turn of an arc with the last strand of a bundle. -/
def turnedArcRight (q : Kˣ) (a : ℕ) : R :=
  S.projection q a * (S.cap * S.shift (S.projection q (a + 1)))

variable {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

theorem isTurn_fork_zero_one {a : ℕ} (h : a + 1 < r) :
    S.IsTurn a (a + 2) (S.fork q 0 1 a) (S.turnedArcLeft q a) := by
  have hP : S.IsTurn (a + 2) (a + 2) (S.shift (S.projection q (a + 1))) (S.projection q (a + 1)) :=
    (isTurn_projection hδ hq h).symm.stable.symm
  have hc : S.IsTurn a (a + 2) S.cup (S.sh a S.cap) := by
    simpa using IsTurn.cup (S := S) (Nat.zero_le a)
  have := (isTurn_projection (S := S) hδ hq (show a < r by omega)).comp (hc.comp hP)
  rw [S.fork_eq q (zero_add 1) (add_comm 1 a) (zero_add a), projection_one, one_mul,
    show S.arcCup 1 = S.cup by simp [arcCup_succ], sh_zero]
  exact this

theorem isTurn_fork_one_zero {a : ℕ} (h : a + 1 < r) :
    S.IsTurn a (a + 2) (S.fork q a 1 0) (S.turnedArcRight q a) := by
  have hP : S.IsTurn (a + 2) (a + 2) (S.projection q (a + 1))
      (S.shift (S.projection q (a + 1))) := (isTurn_projection hδ hq h).stable
  have hc : S.IsTurn a (a + 2) (S.sh a S.cup) S.cap := by
    simpa using IsTurn.cup (S := S) (le_refl a)
  have := (isTurn_projection (S := S) hδ hq (show a < r by omega)).comp (hc.comp hP)
  rw [S.fork_eq q rfl (add_zero 1) (add_zero a), projection_one, map_one, mul_one,
    show S.arcCup 1 = S.cup by simp [arcCup_succ]]
  exact this

/-- A turned arc with a first strand dies on the bundle grown by a strand. -/
theorem turnedArcLeft_mul_projection {a : ℕ} (h : a + 2 < r) :
    S.turnedArcLeft q a * S.projection q (a + 2) = 0 := by
  rw [turnedArcLeft, mul_assoc, mul_assoc, S.projection_mul_projection' hδ hq h (by omega),
    S.sh_cap_mul_projection hδ hq h (by omega), mul_zero]

/-- A turned arc with a last strand dies on the bundle grown by a strand. -/
theorem turnedArcRight_mul_projection {a : ℕ} (h : a + 2 < r) :
    S.turnedArcRight q a * S.projection q (a + 2) = 0 := by
  have hc : S.cap * S.projection q (a + 2) = 0 := by
    simpa using S.sh_cap_mul_projection hδ hq (k := 0) h (by omega)
  rw [turnedArcRight, mul_assoc, mul_assoc, show S.shift (S.projection q (a + 1)) =
      S.sh 1 (S.projection q (a + 1)) from rfl, S.sh_mul_projection hδ hq h
          (by omega), hc, mul_zero]

/-- A turned arc with a first strand closes an arc with a last strand to a scalar. -/
theorem turnedArcLeft_mul_fork {a : ℕ} (h : a + 1 < r) :
    S.turnedArcLeft q a * S.fork q a 1 0 =
      -(qInt q (a + 2 : ℕ) / qInt q (a + 1 : ℕ)) • S.projection q a := by
  have hf : S.fork q a 1 0 = S.projection q (a + 1) * (S.sh a S.cup * S.projection q a) := by
    rw [S.fork_eq q rfl (add_zero 1) (add_zero a), projection_one, map_one, mul_one,
      show S.arcCup 1 = S.cup by simp [arcCup_succ], mul_assoc]
  rw [turnedArcLeft, hf, mul_assoc, mul_assoc (S.sh a S.cap),
    ← mul_assoc (S.projection q (a + 1)) (S.projection q (a + 1)), S.projection_mul_self hδ hq h,
    ← mul_assoc (S.sh a S.cap), ← mul_assoc (_ * _) (S.sh a S.cup),
    S.sh_cap_mul_projection_succ_mul_sh_cup hδ hq h, smul_mul_assoc, mul_smul_comm,
    S.projection_mul_self hδ hq (by omega), S.projection_mul_self hδ hq (by omega)]

namespace PetalModel

variable {S}

variable {j g : ℕ} {V : Type*} [AddCommGroup V] [Module K V] (M : S.PetalModel j g V)
  (a : Fin g → ℕ) (i : Fin g) {b m : ℕ} (hb : b + 2 < r) {x : R}
include hb

/-- An arc in the right bundle alone dies on the other side of the hole. -/
theorem arcRight_eq_zero (hx : S.IsHom 0 (j + rowOffset (Function.update a i 0) g + (b + m) +
      (b + 2 + m)) x) (hp : S.sh (j + rowOffset a i + m) (S.projection q (b + 2)) * x = x) :
    M.v (Function.update a i (b + 2 + m))
      (S.sh (j + rowOffset a i + (b + 2 + m)) (S.fork q b 1 0) * x) = 0 := by
  rw [(M.slide a i ((isTurn_fork_one_zero S hδ hq (by omega)).stable_iterate m) x hx).2,
    S.sh_sh rfl, ← hp, ← mul_assoc, ← map_mul, S.turnedArcRight_mul_projection hδ hq hb,
    map_zero, zero_mul, map_zero]

/-- An arc in the left bundle alone dies on the other side of the hole. -/
theorem arcLeft_eq_zero (hx : S.IsHom 0 (j + rowOffset (Function.update a i 0) g + (b + m) +
      (b + 2 + m)) x) (hp : S.sh (j + rowOffset a i + (b + m)) (S.projection q (b + 2)) * x = x) :
    M.v (Function.update a i (b + 2 + m))
      (S.sh (j + rowOffset a i + m) (S.fork q 0 1 b) * x) = 0 := by
  rw [← S.sh_sh (rfl : j + rowOffset a i + m = _),
    (M.slide a i ((isTurn_fork_zero_one S hδ hq (by omega)).symm.stable_iterate m).symm x hx).1,
    ← hp, ← mul_assoc, ← map_mul, S.turnedArcLeft_mul_projection hδ hq hb, map_zero, zero_mul,
    map_zero]

/-- Arcs in both bundles slide into a closed one. -/
theorem arcs_eq_smul (hx : S.IsHom 0 (j + rowOffset (Function.update a i 0) g + (b + m) +
      (b + m)) x) (hp : S.sh (j + rowOffset a i + (b + m)) (S.projection q b) * x = x) :
    M.v (Function.update a i (b + 2 + m)) (S.sh (j + rowOffset a i + m) (S.fork q 0 1 b) *
        (S.sh (j + rowOffset a i + (b + m)) (S.fork q b 1 0) * x)) =
      -(qInt q (b + 2 : ℕ) / qInt q (b + 1 : ℕ)) • M.v (Function.update a i (b + m)) x := by
  have hle : j + rowOffset a i ≤ j + rowOffset (Function.update a i 0) g := by
    refine Nat.add_le_add_left ?_ j
    rw [← rowOffset_update_self a i 0, rowOffset, rowOffset]
    exact Finset.sum_le_sum_of_subset fun n hn => by simp
  have hfork := ((S.isHom_fork (q := q) rfl (add_zero 1) (add_zero b) (x := b) (y := 1) (z := 0)).sh
    (j + rowOffset a i + (b + m))).stable
    (j + rowOffset (Function.update a i 0) g - (j + rowOffset a i) + m)
  rw [show j + rowOffset a i + (b + m) + b + (j + rowOffset (Function.update a i 0) g -
      (j + rowOffset a i) + m) = j + rowOffset (Function.update a i 0) g + (b + m)
          + (b + m) by omega,
    show j + rowOffset a i + (b + m) + (b + 1 + 1) + (j + rowOffset (Function.update a i 0) g -
      (j + rowOffset a i) + m) = j + rowOffset (Function.update a i 0) g + (b + m) + (b + 2 + m)
      by omega] at hfork
  rw [← S.sh_sh (rfl : j + rowOffset a i + m = _),
    (M.slide a i ((isTurn_fork_zero_one S hδ hq (by omega)).symm.stable_iterate m).symm _
      (hfork.mul hx)).1,
    ← mul_assoc, ← map_mul, S.turnedArcLeft_mul_fork hδ hq (by omega), map_smul, smul_mul_assoc,
    hp, map_smul]

end PetalModel

end StrandShift

namespace StrandPoint

open ForkLabel AffineForm

variable {ι : Type*} [Fintype ι]

/-- A strand in front of a bundle joins it, or closes an arc with its first strand. -/
theorem splits_joinLeft (a v : ι → ℤ) {b : AffineForm ι} (hb : IsPositive b) :
    Splits 6 a [(ofInt 1, a), (b, v)] [(b + ofInt 1, v)] [(b - ofInt 1, v)]
      fun P => P.S.fork (P.A ^ 2) 0 1 (P.natValue (b - ofInt 1)) := by
  intro p _ st hst hl
  obtain ⟨T, l₁, rfl, hT₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain ⟨F, l₂, rfl, hF₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain ⟨hT, hF, -⟩ := hst
  simp only [slot, Prod.mk.injEq] at hT₀ hF₀
  obtain ⟨hT₁, -⟩ := hT₀
  obtain ⟨hF₁, hF₂⟩ := hF₀
  rcases strand_cases T hT₁ with ⟨ty, tz⟩ | ⟨ty, tz⟩ | none
  · rw [ty, add_zero] at hT
    rw [hT, tz] at hF
    refine ⟨guarded F.x [(⟨1, 0, [F.x], [p + ofInt 1]⟩, [⟨F.x - ofInt 1, F.y, F.z + ofInt 1⟩])],
      guarded F.y [(⟨1, 0, [F.y, F.x + F.y + F.z + ofInt 1], [p + ofInt 1, b + ofInt 1]⟩,
        [⟨F.x, F.y - ofInt 1, F.z⟩])], hasShape_guarded ?_, hasShape_guarded ?_, fun P w hw => ?_⟩
    iterate 2
      · intro u hu
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨⟨add_right_cancel (b := ofInt 1) (by rw [← hF]; dsimp only; abel), trivial⟩, ?_, ?_⟩
        · simp [slot, ← hF₁, ← hF₂, ofInt, ← add_assoc, sub_add_eq_add_sub]
        · simp only [pathEnd] <;> abel
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hiT := (hw T (by simp)).1
    rw [hT] at hiT
    rw [natValue_add hiT (isAbove_ofInt _ zero_le_one), natValue_ofInt, Int.toNat_one] at hp'
    have e₀ := hiT.natValue_cast
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    have eb : (P.natValue b : ℤ) = AffineForm.eval P.σ b :=
      (hF₁ ▸ hy.add hz : P.IsAbove (w + 6) b).natValue_cast
    refine ⟨isRegular_guarded fun hne => ?_, isRegular_guarded fun hne => ?_, ?_⟩
    iterate 2
      · intro u hu
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨isRegularAt_iff.2 ?_,
          List.forall_mem_singleton.2 ⟨?_, ?_, ?_, ?_⟩⟩
        all_goals
          (try dsimp only)
          first
          | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
              and_true, map_add, eval_ofInt, ← e₀, ← eb]; omega)
          | (simp only [map_add, map_sub, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
          | exact (hx.mono (by omega)).sub_one hne
          | exact (hy.mono (by omega)).sub_one hne
          | exact (hz.mono (by omega)).add_one
          | exact hx.mono (by omega)
          | exact hy.mono (by omega)
          | exact hz.mono (by omega)
    have h := P.S.fork_eq_right_join P.hδ P.hq hp'
      (a := P.natValue b - 1) (show P.natValue F.y + P.natValue F.z = P.natValue b - 1 + 1 by omega)
      (by omega) (by omega) (by omega)
    simp only [pathElement, forkElement, ty, tz, hT, mul_one, natValue_ofInt, Int.toNat_one,
      show P.natValue (0 : AffineForm ι) = 0 by simp [natValue],
      P.S.fork_zero_one_mul P.hδ P.hq hp' (by omega)]
    rw [h, combination_guarded, combination_guarded]
    · simp only [combination, pathElement, forkElement, mul_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, QuantumTerm.eval, QuantumTerm.qProduct,
        List.prod_cons, List.prod_nil, map_add, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃, ← eb,
        mul_smul_comm]
      rw [show P.natValue (F.x - ofInt 1) = P.natValue F.x - 1 by simp [natValue],
        show P.natValue (F.y - ofInt 1) = P.natValue F.y - 1 by simp [natValue],
        show P.natValue (b - ofInt 1) = P.natValue b - 1 by simp [natValue],
        show P.natValue (F.z + ofInt 1) = P.natValue F.z + 1 by simp [natValue]; omega,
        show P.natValue b - 1 + 1 = P.natValue b by omega]
      simp
    all_goals
      intro hf
      simp [combination, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · rw [ty] at hT
    rw [tz, add_zero] at hF
    refine ⟨[(⟨1, 0, [], []⟩, [⟨F.x, F.y + ofInt 1, F.z⟩])],
      guarded F.z [(⟨-1, 0, [F.z], [b + ofInt 1]⟩, [⟨F.x + ofInt 1, F.y, F.z - ofInt 1⟩])],
      ?_, hasShape_guarded ?_, fun P w hw => ?_⟩
    iterate 2
      · intro u hu
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨⟨by dsimp only; rw [← hT, ← hF]; abel, trivial⟩, ?_, ?_⟩
        · simp [slot, ← hF₁, ← hF₂, ofInt, add_right_comm, add_sub_assoc]
        · simp only [pathEnd] <;> abel
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hiT := (hw T (by simp)).1
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    have eb : (P.natValue b : ℤ) = AffineForm.eval P.σ b :=
      (hF₁ ▸ hy.add hz : P.IsAbove (w + 6) b).natValue_cast
    refine ⟨?_, isRegular_guarded fun hne => ?_, ?_⟩
    iterate 2
      · intro u hu
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨isRegularAt_iff.2 ?_,
          List.forall_mem_singleton.2 ⟨?_, ?_, ?_, ?_⟩⟩
        all_goals
          (try dsimp only)
          first
          | exact List.forall_mem_nil _
          | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
              and_true, map_add, eval_ofInt, ← eb]; omega)
          | (simp only [map_add, map_sub, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
          | exact (hz.mono (by omega)).sub_one hne
          | exact (hx.mono (by omega)).add_one
          | exact (hy.mono (by omega)).add_one
          | exact hx.mono (by omega)
          | exact hy.mono (by omega)
          | exact hz.mono (by omega)
    have hp1 : P.natValue p = P.natValue T.x + 1 := by
      rw [← hT, natValue_add hiT (isAbove_ofInt _ zero_le_one), natValue_ofInt, Int.toNat_one]
    simp only [pathElement, forkElement, ty, tz, mul_one, natValue_ofInt, hp1,
      Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
    rw [P.S.fork_mul_fork_eq_right_join P.hδ P.hq hp' hb' (by omega) (by omega) (by omega),
      combination_guarded]
    · simp only [combination, pathElement, forkElement, mul_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, QuantumTerm.eval, QuantumTerm.qProduct,
        List.prod_cons, List.prod_nil, map_add, eval_ofInt, ← e₃, ← eb, mul_smul_comm]
      rw [show P.natValue (F.x + ofInt 1) = P.natValue F.x + 1 by simp [natValue]; omega,
        show P.natValue (F.y + ofInt 1) = P.natValue F.y + 1 by simp [natValue]; omega,
        show P.natValue (b - ofInt 1) = P.natValue b - 1 by simp [natValue],
        show P.natValue (F.z - ofInt 1) = P.natValue F.z - 1 by simp [natValue]]
      simp [sub_eq_add_neg, neg_div]
    · intro hf
      simp [combination, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · exact ⟨[], [], by simp [HasShape], by simp [HasShape],
      fun P w hw => absurd (hw T (by simp)) (none P (w + 4))⟩

/-- A strand behind a bundle joins it, or closes an arc with its last strand. -/
theorem splits_joinRight (a u : ι → ℤ) {b : AffineForm ι} (hb : IsPositive b) :
    Splits 6 a [(b, u), (ofInt 1, u)] [(b + ofInt 1, u)] [(b - ofInt 1, u)]
      fun P => P.S.fork (P.A ^ 2) (P.natValue (b - ofInt 1)) 1 0 := by
  intro p _ st hst hl
  obtain ⟨F, l₁, rfl, hF₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain ⟨T, l₂, rfl, hT₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain ⟨hF, hT, -⟩ := hst
  simp only [slot, Prod.mk.injEq] at hT₀ hF₀
  obtain ⟨hT₁, -⟩ := hT₀
  obtain ⟨hF₁, hF₂⟩ := hF₀
  rcases strand_cases T hT₁ with ⟨ty, tz⟩ | ⟨ty, tz⟩ | none
  · rw [ty, add_zero] at hT
    have he : pathEnd p [F, T] = F.x + F.z + ofInt 1 := by simp [pathEnd, hT, tz]
    refine ⟨[(⟨1, 0, [], []⟩, [⟨F.x, F.y, F.z + ofInt 1⟩])],
      guarded F.y [(⟨-1, 0, [F.y], [b + ofInt 1]⟩, [⟨F.x + ofInt 1, F.y - ofInt 1, F.z⟩])],
      ?_, hasShape_guarded ?_, fun P w hw => ?_⟩
    iterate 2
      · intro x hx
        obtain rfl := List.mem_singleton.1 hx
        refine ⟨⟨by dsimp only; rw [← hF] <;> abel, trivial⟩, ?_, ?_⟩
        · simp [slot, ← hF₁, ← hF₂, ofInt, add_right_comm, sub_add_eq_add_sub, ← add_assoc]
        · rw [he]; simp only [pathEnd]; abel
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    have eb : (P.natValue b : ℤ) = AffineForm.eval P.σ b :=
      (hF₁ ▸ hy.add hz : P.IsAbove (w + 6) b).natValue_cast
    refine ⟨?_, isRegular_guarded fun hne => ?_, ?_⟩
    iterate 2
      · intro x hx'
        obtain rfl := List.mem_singleton.1 hx'
        refine ⟨isRegularAt_iff.2 ?_,
          List.forall_mem_singleton.2 ⟨?_, ?_, ?_, ?_⟩⟩
        all_goals
          (try dsimp only)
          first
          | exact List.forall_mem_nil _
          | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
              and_true, map_add, eval_ofInt, ← eb]; omega)
          | (simp only [map_add, map_sub, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
          | exact (hy.mono (by omega)).sub_one hne
          | exact (hx.mono (by omega)).add_one
          | exact (hz.mono (by omega)).add_one
          | exact hx.mono (by omega)
          | exact hy.mono (by omega)
          | exact hz.mono (by omega)
    have h := P.S.fork_mul_projection_eq_behind P.hδ P.hq hp'
      (a := P.natValue b - 1) (show P.natValue F.y + P.natValue F.z = P.natValue b - 1 + 1 by omega)
      (by omega) (by omega) (by omega)
    simp only [pathElement, forkElement, ty, tz, hT, mul_one, natValue_ofInt,
      Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue],
      show P.natValue (F.x + F.z) = P.natValue F.x + P.natValue F.z by simp [natValue]; omega,
      P.S.fork_zero P.hδ P.hq (show P.natValue F.x + P.natValue F.z + 1 < P.r by omega)]
    rw [h, combination_guarded]
    · simp only [combination, pathElement, forkElement, mul_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, QuantumTerm.eval, QuantumTerm.qProduct,
        List.prod_cons, List.prod_nil, map_add, eval_ofInt, ← e₂, ← eb, mul_smul_comm]
      rw [show P.natValue (F.x + ofInt 1) = P.natValue F.x + 1 by simp [natValue]; omega,
        show P.natValue (F.z + ofInt 1) = P.natValue F.z + 1 by simp [natValue]; omega,
        show P.natValue (b - ofInt 1) = P.natValue b - 1 by simp [natValue],
        show P.natValue (F.y - ofInt 1) = P.natValue F.y - 1 by simp [natValue],
        show P.natValue b - 1 + 1 = P.natValue b by omega]
      simp [sub_eq_add_neg, neg_div]
    · intro hf
      simp [combination, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · rw [ty] at hT
    have he : pathEnd p [F, T] = T.x := by simp [pathEnd, tz]
    refine ⟨guarded F.x [(⟨1, 0, [F.x], [T.x + ofInt 1]⟩, [⟨F.x - ofInt 1, F.y + ofInt 1, F.z⟩])],
      guarded F.z [(⟨1, 0, [F.z, F.x + F.y + F.z + ofInt 1], [T.x + ofInt 1, b + ofInt 1]⟩,
        [⟨F.x, F.y, F.z - ofInt 1⟩])], hasShape_guarded ?_, hasShape_guarded ?_, fun P w hw => ?_⟩
    iterate 2
      · intro x hx
        obtain rfl := List.mem_singleton.1 hx
        refine ⟨⟨by dsimp only; rw [← hF] <;> abel, trivial⟩, ?_, ?_⟩
        · simp [slot, ← hF₁, ← hF₂, ofInt, add_right_comm, add_sub_assoc, sub_add_eq_add_sub]
        · rw [he]; simp only [pathEnd]
          exact add_right_cancel (b := ofInt 1) (by rw [hT]; abel)
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hiT := (hw T (by simp)).1
    have e₄ := hiT.natValue_cast
    have ht : P.natValue F.x + P.natValue F.z = P.natValue T.x + 1 := by
      have := congrArg (AffineForm.eval P.σ) hT
      simp only [map_add, eval_ofInt, ← e₁, ← e₃, ← e₄] at this; omega
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    have eb : (P.natValue b : ℤ) = AffineForm.eval P.σ b :=
      (hF₁ ▸ hy.add hz : P.IsAbove (w + 6) b).natValue_cast
    refine ⟨isRegular_guarded fun hne => ?_, isRegular_guarded fun hne => ?_, ?_⟩
    iterate 2
      · intro x hx'
        obtain rfl := List.mem_singleton.1 hx'
        refine ⟨isRegularAt_iff.2 ?_,
          List.forall_mem_singleton.2 ⟨?_, ?_, ?_, ?_⟩⟩
        all_goals
          (try dsimp only)
          first
          | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
              and_true, map_add, eval_ofInt, ← e₄, ← eb]; omega)
          | (simp only [map_add, map_sub, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
          | exact (hx.mono (by omega)).sub_one hne
          | exact (hz.mono (by omega)).sub_one hne
          | exact (hy.mono (by omega)).add_one
          | exact hx.mono (by omega)
          | exact hy.mono (by omega)
          | exact hz.mono (by omega)
    have h := P.S.fork_mul_fork_eq_behind P.hδ P.hq hp'
      (a := P.natValue b - 1) (show P.natValue F.y + P.natValue F.z = P.natValue b - 1 + 1 by omega)
      ht (by omega) (by omega) (by omega)
    simp only [pathElement, forkElement, ty, tz, mul_one, natValue_ofInt,
      Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
    rw [h, combination_guarded, combination_guarded]
    · simp only [combination, pathElement, forkElement, mul_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, QuantumTerm.eval, QuantumTerm.qProduct,
        List.prod_cons, List.prod_nil, map_add, eval_ofInt, ← e₁, ← e₂, ← e₃, ← e₄, ← eb,
        mul_smul_comm]
      rw [show P.natValue (F.x - ofInt 1) = P.natValue F.x - 1 by simp [natValue],
        show P.natValue (F.y + ofInt 1) = P.natValue F.y + 1 by simp [natValue]; omega,
        show P.natValue (b - ofInt 1) = P.natValue b - 1 by simp [natValue],
        show P.natValue (F.z - ofInt 1) = P.natValue F.z - 1 by simp [natValue],
        show P.natValue b - 1 + 1 = P.natValue b by omega]
      simp
    all_goals
      intro hf
      simp [combination, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · exact ⟨[], [], by simp [HasShape], by simp [HasShape],
      fun P w hw => absurd (hw T (by simp)) (none P (w + 4))⟩

end StrandPoint

end Canon

end
