import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Height
import Mathlib.Data.Sym.Sym2

/-!
# Intersection numbers in planar resolutions

Two disjoint unions of circles in a planar code meet with algebraic intersection number zero. So
where one lies wholly above the other their crossing signs cancel, and the writhe of a stacked
pattern does not depend on the orientations of the circles.
-/

open Finset

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram} {π : Fin D.numCrossings → Fin 3}
  {col : Fin D.numCrossings × Fin 4 → Bool} {h : Fin D.numCrossings × Fin 4 → ℕ}

variable (D) in
/-- The writhe of a resolution: the sum of the signs of its straight crossings. -/
def stateWrithe (π : Fin D.numCrossings → Fin 3) (col : Fin D.numCrossings × Fin 4 → Bool)
    (o : Fin D.numCrossings → Bool) : ℤ :=
  ∑ c ∈ univ.filter (π · = 2), D.crossingSign col o c

/-- Where the circles in `A` lie over those in `B` the signs cancel. -/
theorem sum_crossingSign_eq_zero (hD : D.IsPlanar) (hcol : D.IsOrientation π col)
    {A B : Finset (Fin D.numCrossings × Fin 4)} (hA : D.IsCircleUnion π A)
    (hB : D.IsCircleUnion π B) (hAB : Disjoint A B) {o : Fin D.numCrossings → Bool}
    (h₀ : ∀ c, π c = 2 → (c, 0) ∈ B → (c, 1) ∈ A → o c = false)
    (h₁ : ∀ c, π c = 2 → (c, 1) ∈ B → (c, 0) ∈ A → o c = true) :
    ∑ c ∈ univ.filter (fun c => π c = 2 ∧
        ((c, 0) ∈ B ∧ (c, 1) ∈ A ∨ (c, 1) ∈ B ∧ (c, 0) ∈ A)),
      D.crossingSign col o c = 0 := by
  classical
  let σ : Fin D.numCrossings × Fin 4 → ℝ := fun x => if col x then 1 else -1
  let z : Fin D.numCrossings × Fin 4 → ℝ := fun x => if x ∈ A then σ x else 0
  have hσE : ∀ x, σ (D.edge x) = -σ x := fun x => by
    simp only [σ, hcol.edge]; cases col x <;> simp
  have hσr : ∀ x, σ (D.resolve π x) = -σ x := fun x => by
    simp only [σ, hcol.resolve]; cases col x <;> simp
  have hz : ∀ x, z (D.edge x) = -z x := fun x => by
    simp only [z, hA.edge_mem, hσE]; split <;> simp
  have hz' : ∀ c, ∑ s, z (c, s) = 0 := fun c =>
    sum_involution (fun s _ => pairing (π c) s)
      (fun s _ => by
        rw [show (c, pairing (π c) s) = D.resolve π (c, s) from rfl]
        simp only [z, hA.resolve_mem, hσr]; split <;> simp)
      (fun s _ _ => pairing_ne _ _) (fun s _ => mem_univ _)
      fun s _ => congrArg Prod.snd (D.resolve_involutive π (c, s))
  obtain ⟨ψ, hψ, hψ'⟩ := hD.exists_potential hz hz'
  have step : ∀ c s, ψ (c, s + 1) = ψ (c, s) + z (c, s) := fun c s => by
    have h1 := hψ (D.edge (c, s))
    rw [D.edge_edge] at h1
    change ψ (D.turn (c, s)) = _
    rw [h1, ← hψ' (c, s)]
    ring
  have htotal : ∑ c, ∑ s, (if (c, s) ∈ B then σ (c, s) * ψ (c, s) else 0) = 0 := by
    rw [← Fintype.sum_prod_type (f := fun x => if x ∈ B then σ x * ψ x else 0)]
    refine sum_involution (fun x _ => D.edge x) (fun x _ => ?_) (fun x _ _ => D.edge_ne x)
      (fun x _ => mem_univ _) fun x _ => D.edge_edge x
    simp only [hB.edge_mem]
    by_cases hx : x ∈ B
    · have hzx : z x = 0 := if_neg (disjoint_right.1 hAB hx)
      have := hψ' x
      simp only [hx, if_true, hσE]
      rw [hzx] at this
      linear_combination -σ x * this
    · simp [hx]
  have hlocal : ∀ c, ∑ s, (if (c, s) ∈ B then σ (c, s) * ψ (c, s) else 0) =
      if π c = 2 ∧ ((c, 0) ∈ B ∧ (c, 1) ∈ A ∨ (c, 1) ∈ B ∧ (c, 0) ∈ A) then
        (D.crossingSign col o c : ℝ) else 0 := by
    intro c
    have hr : ∀ s, D.resolve π (c, s) = (c, pairing (π c) s) := fun _ => rfl
    have mB : ∀ s, ((c, pairing (π c) s) ∈ B ↔ (c, s) ∈ B) := fun s => hr s ▸ hB.resolve_mem
    have mA : ∀ s, ((c, pairing (π c) s) ∈ A ↔ (c, s) ∈ A) := fun s => hr s ▸ hA.resolve_mem
    have sσ : ∀ s, σ (c, pairing (π c) s) = -σ (c, s) := fun s => hr s ▸ hσr _
    have s0 := step c 0
    have s1 := step c 1
    have s2 := step c 2
    have s3 := step c 3
    rw [show (0 : Fin 4) + 1 = 1 from rfl] at s0
    rw [show (1 : Fin 4) + 1 = 2 from rfl] at s1
    rw [show (2 : Fin 4) + 1 = 3 from rfl] at s2
    rw [show (3 : Fin 4) + 1 = 0 from rfl] at s3
    have hd : ∀ s, (c, s) ∈ B → z (c, s) = 0 := fun s hs => if_neg (disjoint_right.1 hAB hs)
    rw [Fin.sum_univ_four]
    obtain hc | hc | hc : π c = 0 ∨ π c = 1 ∨ π c = 2 := by omega
    · rw [hc] at mB sσ
      have b0 := mB 0; have b2 := mB 2; have e0 := sσ 0; have e2 := sσ 2
      rw [show pairing 0 0 = 1 from rfl] at b0 e0
      rw [show pairing 0 2 = 3 from rfl] at b2 e2
      simp only [hc, b0, b2, e0, e2, show ¬ (0 : Fin 3) = 2 by decide, false_and, if_false]
      by_cases B0 : (c, 0) ∈ B <;> by_cases B2 : (c, 2) ∈ B <;>
        simp only [B0, B2, if_true, if_false] <;>
        (try rw [hd 0 B0] at s0) <;> (try rw [hd 2 B2] at s2) <;>
        (try rw [s0]) <;> (try rw [s2]) <;> ring
    · rw [hc] at mB sσ
      have b1 := mB 1; have b3 := mB 3; have e1 := sσ 1; have e3 := sσ 3
      rw [show pairing 1 1 = 2 from rfl] at b1 e1
      rw [show pairing 1 3 = 0 from rfl] at b3 e3
      simp only [hc, b1, b3, e1, e3, show ¬ (1 : Fin 3) = 2 by decide, false_and, if_false]
      by_cases B1 : (c, 1) ∈ B <;> by_cases B3 : (c, 3) ∈ B <;>
        simp only [B1, B3, if_true, if_false] <;>
        (try rw [hd 1 B1] at s1) <;> (try rw [hd 3 B3] at s3) <;>
        (try rw [s1]) <;> (try rw [s3]) <;> ring
    · rw [hc] at mB mA sσ
      have b0 := mB 0; have b1 := mB 1; have e0 := sσ 0; have e1 := sσ 1
      have a0 := mA 0
      rw [show pairing 2 0 = 2 from rfl] at b0 a0 e0
      rw [show pairing 2 1 = 3 from rfl] at b1 e1
      have z2 : z (c, 2) = -z (c, 0) := by simp only [z, a0, e0]; split <;> simp
      have n0 : ∀ {s}, (c, s) ∈ B → (c, s) ∉ A := fun hs => disjoint_right.1 hAB hs
      have t0 : (if (c, 0) ∈ B then σ (c, 0) * (ψ (c, 0) - ψ (c, 2)) else 0) =
          if (c, 0) ∈ B ∧ (c, 1) ∈ A then (D.crossingSign col o c : ℝ) else 0 := by
        by_cases B0 : (c, 0) ∈ B
        · rw [if_pos B0, s1, s0, hd 0 B0]
          by_cases A1 : (c, 1) ∈ A
          · have ho := h₀ c hc B0 A1
            simp only [B0, A1, and_self, if_true, z, σ, crossingSign, ho]
            cases col (c, 0) <;> cases col (c, 1) <;> simp
          · simp [B0, A1, z]
        · simp [B0]
      have t1 : (if (c, 1) ∈ B then σ (c, 1) * (ψ (c, 1) - ψ (c, 3)) else 0) =
          if (c, 1) ∈ B ∧ (c, 0) ∈ A then (D.crossingSign col o c : ℝ) else 0 := by
        by_cases B1 : (c, 1) ∈ B
        · rw [if_pos B1, s2, s1, hd 1 B1, z2]
          by_cases A0 : (c, 0) ∈ A
          · have ho := h₁ c hc B1 A0
            simp only [B1, A0, and_self, if_true, z, σ, crossingSign, ho]
            cases col (c, 0) <;> cases col (c, 1) <;> simp
          · simp [B1, A0, z]
        · simp [B1]
      simp only [hc, true_and, b0, b1, e0, e1]
      calc _ = (if (c, 0) ∈ B then σ (c, 0) * (ψ (c, 0) - ψ (c, 2)) else 0) +
          (if (c, 1) ∈ B then σ (c, 1) * (ψ (c, 1) - ψ (c, 3)) else 0) := by
            split_ifs <;> ring
        _ = _ := by
            rw [t0, t1]
            by_cases P : (c, 0) ∈ B ∧ (c, 1) ∈ A
            · have : ¬ ((c, 1) ∈ B ∧ (c, 0) ∈ A) := fun Q => n0 P.1 Q.2
              simp [P, this]
            · simp [P]
  rw [Finset.sum_congr rfl fun c _ => hlocal c, ← sum_filter] at htotal
  exact_mod_cast htotal

/-- Two circles meet only in crossings at which the same one is lower. -/
theorem IsUnimodalOn.lt_of_lt (hh : D.IsUnimodalOn π Finset.univ h) {c d : Fin D.numCrossings}
    {s t u v : Fin 4} (hp : D.resolveSetoid π (c, s) (d, u))
    (hq : D.resolveSetoid π (c, t) (d, v)) (hpq : ¬ D.resolveSetoid π (c, s) (c, t))
    (hlt : h (c, s) < h (c, t)) : h (d, u) < h (d, v) := by
  have hpq' : ∀ {x y}, D.resolveSetoid π (c, s) x → D.resolveSetoid π (c, t) y →
      ¬ D.resolveSetoid π x y := fun hx hy e => hpq (.trans _ _ _ hx
        (.trans _ _ _ e (.symm _ _ hy)))
  have same : ∀ {x y}, h x = h y → x.1 = y.1 := fun {x y} e => by
    rcases hh.eq_or x (mem_univ _) y (mem_univ _) e with rfl | rfl <;> rfl
  rcases lt_trichotomy (h (d, u)) (h (d, v)) with hd | hd | hd
  · exact hd
  · exfalso
    rcases hh.eq_or _ (mem_univ _) _ (mem_univ _) hd with e | e
    · exact hpq' hp hq (e ▸ .refl _)
    · exact hpq' hp hq (e ▸ .rel _ _ (Or.inr rfl))
  · exfalso
    by_cases hcd : c = d
    · subst hcd
      have hdec : ∀ (j : Fin 3) (s t w : Fin 4), t ≠ s → t ≠ pairing j s →
          w = s ∨ w = pairing j s ∨ w = t ∨ w = pairing j t := by decide
      have hr : ∀ w, D.resolveSetoid π (c, w) (c, pairing (π c) w) := fun w =>
        .rel _ _ (Or.inr rfl)
      have hh' : ∀ w, h (c, pairing (π c) w) = h (c, w) := fun w =>
        hh.resolve (c, w) (mem_univ _)
      have hts : t ≠ s := fun e => hpq (e ▸ .refl _)
      have hts' : t ≠ pairing (π c) s := fun e => hpq (e ▸ hr s)
      have hu : h (c, u) = h (c, s) := by
        rcases hdec _ _ _ u hts hts' with e | e | e | e <;> subst e
        exacts [rfl, hh' s, absurd hp hpq, absurd (.trans _ _ _ hp (.symm _ _ (hr t))) hpq]
      have hv : h (c, v) = h (c, t) := by
        rcases hdec _ _ _ v hts hts' with e | e | e | e <;> subst e
        exacts [absurd (.symm _ _ hq) hpq, absurd (.trans _ _ _ (hr s) (.symm _ _ hq)) hpq,
          rfl, hh' t]
      omega
    · have e : h (c, s) ≠ h (d, u) := fun e => hcd (same e)
      have e' : h (c, t) ≠ h (d, v) := fun e => hcd (same e)
      rcases lt_or_gt_of_ne e with e | e <;> rcases lt_or_gt_of_ne e' with e' | e'
      all_goals first
        | omega
        | exact hh.not_interleave hp hq hpq (by omega) (by omega) (by omega) (by omega)
        | exact hh.not_interleave (.symm _ _ hp) (.symm _ _ hq) (hpq' hp hq)
            (by omega) (by omega) (by omega) (by omega)
        | exact hh.not_interleave hp (.symm _ _ hq) (hpq' (.refl _) hq)
            (by omega) (by omega) (by omega) (by omega)

/-- The two passages of a straight crossing have different heights. -/
theorem IsUnimodalOn.ne_of_eq_two (hh : D.IsUnimodalOn π Finset.univ h) {c : Fin D.numCrossings}
    (hc : π c = 2) : h (c, 0) ≠ h (c, 1) := fun e => by
  rcases hh.eq_or _ (mem_univ _) _ (mem_univ _) e with e | e <;>
    simp [UnorientedDiagram.resolve, hc, pairing, Prod.ext_iff] at e

/-- The signs of the crossings of two given circles cancel. -/
theorem IsUnimodalOn.sum_crossingSign_pair_eq_zero (hh : D.IsUnimodalOn π Finset.univ h)
    (hD : D.IsPlanar) (hcol : D.IsOrientation π col) {a b : Fin D.numCrossings × Fin 4}
    (hab : ¬ D.resolveSetoid π a b) [DecidablePred fun c : Fin D.numCrossings =>
      π c = 2 ∧ (D.resolveSetoid π a (c, 0) ∧ D.resolveSetoid π b (c, 1) ∨
        D.resolveSetoid π b (c, 0) ∧ D.resolveSetoid π a (c, 1))] :
    ∑ c ∈ univ.filter (fun c => π c = 2 ∧
        (D.resolveSetoid π a (c, 0) ∧ D.resolveSetoid π b (c, 1) ∨
          D.resolveSetoid π b (c, 0) ∧ D.resolveSetoid π a (c, 1))),
      D.crossingSign col (D.heightPattern h) c = 0 := by
  classical
  let cls : Fin D.numCrossings × Fin 4 → Finset (Fin D.numCrossings × Fin 4) := fun a =>
    univ.filter fun x => D.resolveSetoid π a x
  have hcls : ∀ a x, x ∈ cls a ↔ D.resolveSetoid π a x := fun a x => by simp [cls]
  have hcu : ∀ a, D.IsCircleUnion π (cls a) := fun a x hx =>
    ⟨(hcls _ _).2 (.trans _ _ _ ((hcls _ _).1 hx) (.rel _ _ (Or.inl rfl))),
      (hcls _ _).2 (.trans _ _ _ ((hcls _ _).1 hx) (.rel _ _ (Or.inr rfl)))⟩
  have hd : ∀ {a b}, ¬ D.resolveSetoid π a b → Disjoint (cls a) (cls b) := fun {a b} hab =>
    disjoint_left.2 fun x hx hx' =>
      hab (.trans _ _ _ ((hcls _ _).1 hx) (.symm _ _ ((hcls _ _).1 hx')))
  -- `a` lies lower at one crossing, hence at all
  have key : ∀ a b, ¬ D.resolveSetoid π a b → ∀ c s t, D.resolveSetoid π a (c, s) →
      D.resolveSetoid π b (c, t) → h (c, s) < h (c, t) →
      ∑ c ∈ univ.filter (fun c => π c = 2 ∧
          ((c, 0) ∈ cls a ∧ (c, 1) ∈ cls b ∨ (c, 1) ∈ cls a ∧ (c, 0) ∈ cls b)),
        D.crossingSign col (D.heightPattern h) c = 0 := by
    intro a b hab c s t ha hb hlt
    have hst : ¬ D.resolveSetoid π (c, s) (c, t) := fun e =>
      hab (.trans _ _ _ ha (.trans _ _ _ e (.symm _ _ hb)))
    have low : ∀ d u v, (d, u) ∈ cls a → (d, v) ∈ cls b → h (d, u) < h (d, v) := fun d u v hu hv =>
      hh.lt_of_lt (.trans _ _ _ (.symm _ _ ha) ((hcls _ _).1 hu))
        (.trans _ _ _ (.symm _ _ hb) ((hcls _ _).1 hv)) hst hlt
    exact sum_crossingSign_eq_zero hD hcol (hcu b) (hcu a) (hd hab).symm
      (fun d _ hu hv => by simpa [heightPattern] using (low d 0 1 hu hv).le)
      fun d _ hu hv => by simpa [heightPattern] using low d 1 0 hu hv
  rcases (univ.filter fun c => π c = 2 ∧
      (D.resolveSetoid π a (c, 0) ∧ D.resolveSetoid π b (c, 1) ∨
        D.resolveSetoid π b (c, 0) ∧ D.resolveSetoid π a (c, 1))).eq_empty_or_nonempty with
          he | ⟨c, hc⟩
  · rw [he, sum_empty]
  · obtain ⟨hc2, hc⟩ := (mem_filter.1 hc).2
    obtain ⟨a', b', hab', h0, h1, hset⟩ : ∃ a' b', ¬ D.resolveSetoid π a' b' ∧
        D.resolveSetoid π a' (c, 0) ∧ D.resolveSetoid π b' (c, 1) ∧ ∀ d : Fin D.numCrossings,
          ((D.resolveSetoid π a (d, 0) ∧ D.resolveSetoid π b (d, 1) ∨
            D.resolveSetoid π b (d, 0) ∧ D.resolveSetoid π a (d, 1)) ↔
          ((d, 0) ∈ cls a' ∧ (d, 1) ∈ cls b' ∨ (d, 1) ∈ cls a' ∧ (d, 0) ∈ cls b')) := by
      rcases hc with hc | hc
      · exact ⟨a, b, hab, hc.1, hc.2, fun d => by simp only [hcls]; tauto⟩
      · exact ⟨b, a, fun e => hab (.symm _ _ e), hc.1, hc.2, fun d => by simp only [hcls]; tauto⟩
    rw [filter_congr fun d _ => and_congr_right fun _ => hset d]
    rcases lt_or_gt_of_ne (hh.ne_of_eq_two hc2) with e | e
    · exact key a' b' hab' c 0 1 h0 h1 e
    · rw [filter_congr fun d (_ : d ∈ univ) => and_congr_right fun _ =>
        show ((d, 0) ∈ cls a' ∧ (d, 1) ∈ cls b' ∨ (d, 1) ∈ cls a' ∧ (d, 0) ∈ cls b') ↔
          ((d, 0) ∈ cls b' ∧ (d, 1) ∈ cls a' ∨ (d, 1) ∈ cls b' ∧ (d, 0) ∈ cls a') by tauto]
      exact key b' a' (fun h => hab' (.symm _ _ h)) c 1 0 h1 h0 e

/-- The writhe of the pattern of a unimodal height does not depend on the orientation. -/
theorem IsUnimodalOn.stateWrithe_eq (hh : D.IsUnimodalOn π Finset.univ h) (hD : D.IsPlanar)
    {col' : Fin D.numCrossings × Fin 4 → Bool} (hcol : D.IsOrientation π col)
    (hcol' : D.IsOrientation π col') :
    D.stateWrithe π col (D.heightPattern h) = D.stateWrithe π col' (D.heightPattern h) := by
  classical
  let p : Fin D.numCrossings × Fin 4 → Bool := fun x => col x ^^ col' x
  have hp : ∀ x y, D.resolveSetoid π x y → p x = p y := fun x y hxy => by
    have : D.resolveSetoid π ≤ Setoid.ker p := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl) <;>
        simp [Setoid.ker_def, p, hcol.edge, hcol'.edge, hcol.resolve, hcol'.resolve]
    exact this hxy
  let key : Fin D.numCrossings → Sym2 (Quotient (D.resolveSetoid π)) := fun c =>
    s(Quotient.mk _ (c, 0), Quotient.mk _ (c, 1))
  have hdiff : ∀ c, D.crossingSign col (D.heightPattern h) c -
      D.crossingSign col' (D.heightPattern h) c =
      if p (c, 0) = p (c, 1) then 0 else 2 * D.crossingSign col (D.heightPattern h) c := fun c => by
    have : ∀ a b a' b' o : Bool,
        (if (a ^^ b) ^^ o then (1 : ℤ) else -1) - (if (a' ^^ b') ^^ o then 1 else -1) =
          if (a ^^ a') = (b ^^ b') then 0
          else 2 * if (a ^^ b) ^^ o then (1 : ℤ) else -1 := by decide
    exact this _ _ _ _ _
  rw [← sub_eq_zero]
  simp only [stateWrithe, ← sum_sub_distrib, hdiff]
  rw [← sum_fiberwise (univ.filter (π · = 2)) key]
  refine sum_eq_zero fun k _ => ?_
  rcases ((univ.filter (π · = 2)).filter (key · = k)).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · rw [he, sum_empty]
  obtain ⟨-, rfl⟩ := mem_filter.1 hc
  have hk : ∀ d, key d = key c ↔ D.resolveSetoid π (c, 0) (d, 0) ∧ D.resolveSetoid π (c, 1) (d, 1) ∨
      D.resolveSetoid π (c, 1) (d, 0) ∧ D.resolveSetoid π (c, 0) (d, 1) := fun d => by
    rw [eq_comm, Sym2.eq_iff, Quotient.eq, Quotient.eq, Quotient.eq, Quotient.eq]
    tauto
  by_cases hpc : p (c, 0) = p (c, 1)
  · refine sum_eq_zero fun d hd => if_pos ?_
    rcases (hk d).1 (mem_filter.1 hd).2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [← hp _ _ e, ← hp _ _ e', hpc]
  · have hne : ∀ d ∈ (univ.filter (π · = 2)).filter (key · = key c), ¬ p (d, 0) = p (d, 1) :=
      fun d hd => by
        rcases (hk d).1 (mem_filter.1 hd).2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
          rw [← hp _ _ e, ← hp _ _ e']
        exacts [hpc, fun e => hpc e.symm]
    rw [sum_congr rfl fun d hd => if_neg (hne d hd), ← mul_sum, filter_filter,
      filter_congr fun d _ => and_congr_right fun _ => hk d,
      hh.sum_crossingSign_pair_eq_zero hD hcol fun e => hpc (hp _ _ e), mul_zero]

end UnorientedDiagram

end Canon
