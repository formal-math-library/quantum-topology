/-
Stacks of parallel sheets in a part are exact.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetEdges

/-!
# Stacks of sheets are exact

A pattern with a sheet height, in a part whose lakes are a sphere, is exact: every cycle of sides is
the boundary of a sum of polygons, found level by level as the values of the gaps just above the
level, and so every closed cochain is the change of values at the points.

## Main results

* `PatternedComplex.Pattern.IsSheetHeight.isExact`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {Q : C.Pattern} {g : Place Q.count → ℤ}

namespace IsSheetHeight

variable (h : Q.IsSheetHeight g) (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
  (hmate : ∀ e, C.kind e = .lake → C.kind (C.boundaryMate e) = .lake)

open scoped Classical in
include h hcap hopen hmate in
/-- **A cycle bounds on its sheet.** Weights on points that vanish against all values at the
vertices are at each level the sum of values given to the polygons of that level. -/
theorem exists_levelValue {w : Point Q.count → ZMod 2} (harc : ∀ p, w (Q.arc p) = w p)
    (hw : ∀ G : Point Q.count → ZMod 2, (∀ p, G (Q.flipPoint p) = G p) →
      (∀ p, G (Q.gluePoint p) = G p) → ∑ p, w p * G p = 0)
    (hpot : ∀ ω : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → ω (C.boundaryMate e) = ω e) →
      (∀ a : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → a (C.turn e) = a e) →
        ∑ e with C.kind e = .lake, a e * ω e = 0) →
      ∃ φ : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → φ (C.next e) = φ e) ∧
        ∀ e, C.kind e = .lake → φ e + φ (C.boundaryMate e) = ω e)
    {j : ℤ} (hj : 0 ≤ j) :
    ∃ m : Point Q.count → ZMod 2, ∀ p, sheetLevel g p = j →
      m (Q.arc p) = m p ∧ m (Q.flipPoint p) = m p ∧
        m p + (if C.kind p.1 = .glued then m (Q.gluePoint p) else 0) = glueSum w p := by
  set Γ := glueSum w
  have hΓ : ∀ p, Γ (Q.arc p) = Γ p := glueSum_arc harc
  have hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p := glueSum_gluePoint w
  obtain ⟨c, ψ, hcf, hcg, hψc, hψp, hψ0, hψm⟩ :=
    h.exists_lakeValue harc hw hcap hopen hmate hpot hj
  obtain ⟨Ψ, hend, hf, hg, hsucc⟩ :=
    h.exists_edgeValue hcap hopen hj hΓ hΓg hcf hcg hψc hψp hψm
  have hhigh : ∀ {p : Point Q.count}, sheetLevel g p = j → j < g (highGap g p) := fun {p} hp => by
    have := h.height.step p
    simp only [sheetLevel] at hp
    simp only [highGap]
    split_ifs <;> omega
  have hlake : ∀ {p : Point Q.count}, sheetLevel g p = j → C.kind p.1 ≠ .glued →
      Ψ (highGap g p) = Γ p := fun {p} hp hk => by
    have e := hψp p hk
    rw [if_pos hp] at e
    have := h.height.step p
    simp only [sheetLevel] at hp
    simp only [highGap]
    split_ifs with hu
    · rw [hend p.place hk, e, hψ0 p.before hk (by omega), zero_add]
    · rw [hend p.before hk]
      rw [hψ0 p.place hk (by omega)] at e
      exact CharTwo.add_eq_zero.1 e.symm
  have harcUp : ∀ {p : Point Q.count}, sheetLevel g p = j → C.kind p.1 = .glued →
      IsHeight.IsUp g p → Ψ (highGap g (Q.arc p)) = Ψ (highGap g p) := fun {p} hp hk hu => by
    obtain ⟨q, hq⟩ := h.height.exists_isFall_of_isUp hu
    have hpj : g p.before = j := by
      have := h.height.of_isUp hu
      simp only [sheetLevel] at hp
      omega
    rw [h.glued_arc p hk, h.height.arcFun_of_isUp hu hq]
    have hva := h.height.apply_fall hq
    rw [show highGap g q = q.before from if_neg (by omega),
      show highGap g p = p.place from if_pos hu]
    rw [hpj] at hq
    exact eq_before_of_isFall (v := Ψ) (fun z hz hs _ => hsucc z hz hs) hk hq
  refine ⟨fun p => Ψ (highGap g p), fun p hp => ⟨?_, ?_, ?_⟩⟩
  · by_cases hk : C.kind p.1 = .glued
    · by_cases hu : IsHeight.IsUp g p
      · exact harcUp hp hk hu
      · have hk' : C.kind (Q.arc p).1 = .glued :=
          (C.kind_eq_of_sameRegion (Q.sameRegion_arc p)).trans hk
        have := harcUp ((h.sheetLevel_eq p).1.trans hp) hk'
          (h.glued_arc p hk ▸ (h.height.isUp_arcFun p).2 hu)
        rw [Q.arc_arc] at this
        exact this.symm
    · have hk' : C.kind (Q.arc p).1 ≠ .glued :=
        fun e => hk ((C.kind_eq_of_sameRegion (Q.sameRegion_arc p)).symm.trans e)
      show Ψ (highGap g (Q.arc p)) = Ψ (highGap g p)
      rw [hlake hp hk, hlake ((h.sheetLevel_eq p).1.trans hp) hk', hΓ]
  · exact (congrArg Ψ (h.flipGap_highGap p).symm).trans (hf _ (hhigh hp))
  · by_cases hk : C.kind p.1 = .glued
    · simp only [hk, if_true]
      have hkg : C.kind (highGap g p).1 = .glued := by
        simp only [highGap]; split_ifs <;> exact hk
      rw [← h.glueGap_highGap hk, hg _ hkg (hhigh hp)]
      have := h.fallValue_add (j := j) hΓ hk
      rw [if_pos hp] at this
      have hs := h.height.step p
      simp only [sheetLevel] at hp
      simp only [highGap]
      split_ifs with hu
      · rwa [fallValue_of_le (x := p.before) (by omega), zero_add] at this
      · rwa [fallValue_of_le (x := p.place) (by omega), add_zero] at this
    · simp only [hk, if_false, add_zero]
      exact hlake hp hk

open scoped Classical in
include h hcap hopen hmate in
/-- **A stack of sheets is exact**, when the lakes are a sphere. -/
theorem isExact
    (hpot : ∀ ω : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → ω (C.boundaryMate e) = ω e) →
      (∀ a : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → a (C.turn e) = a e) →
        ∑ e with C.kind e = .lake, a e * ω e = 0) →
      ∃ φ : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → φ (C.next e) = φ e) ∧
        ∀ e, C.kind e = .lake → φ e + φ (C.boundaryMate e) = ω e) : Q.IsExact := by
  intro z hz
  let sV := circleSetoid Q.flipPoint Q.gluePoint
  let δ₀ : (Quotient sV → ZMod 2) →ₗ[ZMod 2] (Point Q.count → ZMod 2) :=
    { toFun := fun G p => G ⟦p⟧ + G ⟦Q.arc p⟧
      map_add' := fun G G' => funext fun p => add_add_add_comm _ _ _ _
      map_smul' := fun a G => funext fun p => (mul_add a _ _).symm }
  suffices hmem : z ∈ LinearMap.range δ₀ by
    obtain ⟨G, rfl⟩ := hmem
    exact ⟨fun p => G ⟦p⟧,
      fun p => congrArg G (Quotient.sound (circleSetoid_left _ _ p)).symm,
      fun p => congrArg G (Quotient.sound (circleSetoid_right _ _ p)).symm, fun p => rfl⟩
  by_contra hne
  obtain ⟨f, hfz, hker⟩ := Submodule.exists_le_ker_of_notMem hne
  let γ : Point Q.count → ZMod 2 := fun p => f (Pi.single p 1)
  have hfx : ∀ x : Point Q.count → ZMod 2, f x = ∑ p, γ p * x p := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_eq_mul, mul_comm]
    exact congrArg (fun v => f v * x p) (funext fun q => by simp [Pi.single_apply, eq_comm])
  let w : Point Q.count → ZMod 2 := fun p => γ p + γ (Q.arc p)
  have harc : ∀ p, w (Q.arc p) = w p := fun p => by simp [w, Q.arc_arc, add_comm]
  have hsumw : ∀ v : Point Q.count → ZMod 2,
      ∑ p, γ p * (v p + v (Q.arc p)) = ∑ p, w p * v p := fun v => by
    simp only [w, mul_add, add_mul, Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_equiv Q.arc (by simp) fun p _ => by rw [Q.arc_arc])
  have hw : ∀ G : Point Q.count → ZMod 2, (∀ p, G (Q.flipPoint p) = G p) →
      (∀ p, G (Q.gluePoint p) = G p) → ∑ p, w p * G p = 0 := fun G hGf hGg => by
    have hG : ∀ a b, sV a b → G a = G b := fun a b e =>
      circleSetoid_le (r := Setoid.ker G) (fun x => (hGf x).symm) (fun x => (hGg x).symm) e
    have : f (δ₀ (Quotient.lift G hG)) = 0 := hker (LinearMap.mem_range_self δ₀ _)
    rw [hfx] at this
    rw [← hsumw]
    exact this
  choose m hm using fun j : ℕ => h.exists_levelValue hcap hopen hmate harc hw hpot
    (j := (j : ℤ)) (Int.natCast_nonneg j)
  let M : Point Q.count → ZMod 2 := fun p => m (sheetLevel g p).toNat p
  have hlev : ∀ p : Point Q.count, sheetLevel g p = ((sheetLevel g p).toNat : ℤ) := fun p =>
    (Int.toNat_of_nonneg (le_min (h.nonneg _) (h.nonneg _))).symm
  have hMa : ∀ p, M (Q.arc p) = M p := fun p => by
    simp only [M, (h.sheetLevel_eq p).1]
    exact (hm _ p (hlev p)).1
  have hMf : ∀ p, M (Q.flipPoint p) = M p := fun p => by
    simp only [M, (h.sheetLevel_eq p).2.1]
    exact (hm _ p (hlev p)).2.1
  apply hfz
  rw [hfx]
  have e : ∀ p, z p = Q.halfValue z p + Q.halfValue z (Q.arc p) := fun p =>
    (Q.halfValue_add_arc hz.arc p).symm
  rw [show ∑ p, γ p * z p = ∑ p, γ p * (Q.halfValue z p + Q.halfValue z (Q.arc p)) from
    Finset.sum_congr rfl fun p _ => congrArg (γ p * ·) (e p), hsumw]
  have hzero := hz.sum_mul_eq_zero Q hMa hMf
  refine (add_zero _).symm.trans ?_
  conv_lhs => arg 2; rw [← hzero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun p _ => Q.gluePoint p) (fun p _ => ?_) (fun p _ hp e' => hp ?_)
    (fun p _ => Finset.mem_univ _) fun p _ => Q.gluePoint_gluePoint p
  · have hp := (hm _ p (hlev p)).2.2
    have hM : M (Q.gluePoint p) = m (sheetLevel g p).toNat (Q.gluePoint p) := by
      simp only [M, (h.sheetLevel_eq p).2.2]
    rw [Q.halfValue_gluePoint hz.glue, hM]
    by_cases hk : C.kind p.1 = .glued
    · simp only [glueSum, hk, if_true] at hp
      simp only [M]
      linear_combination (Q.halfValue z p) * hp +
        CharTwo.add_self_eq_zero ((w p + w (Q.gluePoint p)) * Q.halfValue z p)
    · rw [← hM, Q.gluePoint_eq_self hk, CharTwo.add_self_eq_zero]
  · have hk : C.kind p.1 ≠ .glued := fun hk =>
      (C.glue_ne_iff _).2 hk (by rw [← fst_gluePoint, e'])
    have hp' := (hm _ p (hlev p)).2.2
    simp only [glueSum, hk, if_false, add_zero] at hp'
    simp only [M, hp', CharTwo.add_self_eq_zero]

end IsSheetHeight

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
