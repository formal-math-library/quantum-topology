import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCap
import Canon.Lemmas.Tangle.TensorParts

/-!
# The cuts of a framed link are numbered as its components

Two caps side by side, the first with `l₀` and the second with `l₁` twists, are cut out of framed
links whose first component has the framing `l₀` and whose second has the framing `l₁`, and out of
no others.

* `FramedTangleB.selfLinking_eq_of_isotopicB`: isotopies of framed links whose components keep their
  numbers keep the framings.
* `FurtherTheory.exists_isCutTangle_turnedCaps`: there is such a framed link.
* `FurtherTheory.selfLinking_of_isCutTangle_turnedCaps`: its framings.
-/

open Set Filter GaussLinking Lyubashenko CategoryTheory TangleB Published2
open scoped Topology

namespace FramedTangleB

/-- Framed tangles whose closed components form isotopic framed links have the same self-linking
numbers. -/
theorem selfLinking_eq_of_isotopicB {a a' n : ℕ} {T : FramedTangleB a n} {T' : FramedTangleB a' n}
    (h : T.circleFramedLink.IsotopicB T'.circleFramedLink) (i : Fin n) :
    T.selfLinking i = T'.selfLinking i := by
  obtain ⟨G, hG, hG', e0, e1⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hl : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hd : ∀ u t, deriv (fun t => (G u).toFun i (2 * Real.pi * t)) t =
      (2 * Real.pi) • deriv ((G u).toFun i) (2 * Real.pi * t) :=
    fun u t => deriv_comp_mul_left _ _ _
  obtain ⟨ε₀, hε₀, key⟩ := FramedTangleB.exists_forall_gaussLinking_pushOff_eq
    (γ := fun u t => (G u).toFun i (2 * Real.pi * t))
    (ν := fun u t => (G u).framing i (2 * Real.pi * t)) (a := 0) (b := 1)
    ((contDiff_infty.1 (hG i) 2).comp hl) ((contDiff_infty.1 (hG' i) 2).comp hl)
    (fun u t => by rw [mul_add, mul_one]; exact (G u).toLink.periodic i _)
    (fun u t => by rw [mul_add, mul_one]; exact (G u).periodic_framing i _)
    (fun u _ t => by
      rw [hd]
      exact smul_ne_zero hpi.ne' ((G u).toLink.deriv_ne_zero i _))
    (fun u _ t t' e => by
      obtain ⟨k, hk⟩ := ((G u).toLink.injective e).2
      exact ⟨-k, mul_left_cancel₀ hpi.ne' (by push_cast; linarith)⟩)
    (fun u _ t r e => by
      rw [hd, smul_smul] at e
      exact (G u).not_tangent i _ _ e)
  refine FramedTangleB.selfLinking_eq_of_eventually_eq ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have k := key ε hε 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  have hc : ∀ t, 2 * Real.pi * t / (2 * Real.pi) = t := fun t => by field_simp
  simp only [e0, e1, FramedTangleB.circleFramedLink_toFun,
    FramedTangleB.circleFramedLink_framing, hc] at k
  unfold FramedTangleB.pushOffLinking
  rw [k]

/-- The closed components of a subtangle keep their self-linking numbers. -/
theorem selfLinking_framedSubtangle {a c b m : ℕ} (T : FramedTangleB a c) (e : Fin b ↪ Fin a)
    (f : Fin m ↪ Fin c) (j : Fin m) : (framedSubtangle T e f).selfLinking j = T.selfLinking (f j) :=
  rfl

end FramedTangleB

namespace FurtherTheory

/-- Two caps side by side, the first with `l₀` and the second with `l₁` twists. -/
noncomputable def turnedCaps (l₀ l₁ : ℤ) : FT.of (cutWord 2) ⟶ FT.of [] :=
  FramedHom.stacking.tensor (turnedCap l₀) (turnedCap l₁)

/-- **The cuts are numbered as the components**: if two caps side by side with `l₀` and `l₁` twists
are cut out of a framed link, its components have the framings `l₀` and `l₁`, in this order. -/
theorem selfLinking_of_isCutTangle_turnedCaps {l₀ l₁ : ℤ} {P : FramedTangleB 0 2}
    (h : IsCutTangle (turnedCaps l₀ l₁) P.circleFramedLink) :
    P.selfLinking 0 = l₀ ∧ P.selfLinking 1 = l₁ := by
  classical
  obtain ⟨⟨_, T₀, hT₀⟩, -, a, b, c, d, S, T, Q, hS, hT, hQ, hnum, hL⟩ := h
  obtain ⟨_, S₀, hS₀⟩ := noCircles_cutCups 2
  obtain ⟨rfl, rfl⟩ := hS₀.components hS
  obtain ⟨rfl, rfl⟩ := hT₀.components hT
  rw [← FramedTangleB.selfLinking_eq_of_isotopicB hL 0,
    ← FramedTangleB.selfLinking_eq_of_isotopicB hL 1]
  let κ : ℝ × ℝ × ℝ → Bool := fun p => decide (p ∈ range (Q.circle 0))
  have hκ : Q.IsColouring κ := Q.isColouring_decide_mem_range_circle 0
  have hκS := hQ.1.isColouring_lower hκ
  have hκT := hQ.1.isColouring_upper hκ
  have mid : (S.ptWord κ true).map Prod.fst = [true, true, false, false] := by
    have h : List.Forall₂ (fun e i => κ (S.endPoint e) = decide (i = 0)) (S.faceEnds true)
        (endLabels 2) := hnum.imp fun e i ⟨t, ht⟩ => by
      refine decide_eq_decide.2 ⟨fun ⟨s, hs⟩ => ?_, fun hi => ⟨t, hi ▸ ht⟩⟩
      exact (Q.circle_eq_imp (hs.trans ht.symm)).1.symm
    rw [ptWord, List.map_map]
    exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 h)
  have nil : ∀ {n : ℕ} (R : TangleB n 0) (κ : ℝ × ℝ × ℝ → Bool) (top : Bool),
      R.faceWord top = [] → (R.ptWord κ top).map Prod.fst = [] := fun R κ top h => by
    rw [← R.ptWord_map_snd κ top, List.map_eq_nil_iff] at h
    rw [h, List.map_nil]
  have choose : ∀ {n : ℕ} (col : Fin n → Bool) (x : Bool), ∃ (k : ℕ) (e : Fin k ↪ Fin n),
      ∀ i, i ∈ range e ↔ col i = x := fun col x =>
    ⟨_, (Fintype.equivFin {i // col i = x}).symm.toEmbedding.trans (Function.Embedding.subtype _),
      fun i => ⟨fun ⟨k, hk⟩ => hk ▸ ((Fintype.equivFin _).symm k).2, fun hi =>
        ⟨Fintype.equivFin _ ⟨i, hi⟩, by simp⟩⟩⟩
  obtain ⟨_, e₀, he₀⟩ := choose (fun i => κ (S.arc i 0)) true
  obtain ⟨_, e₁, he₁⟩ := choose (fun i => κ (S.arc i 0)) false
  obtain ⟨_, f₀, hf₀⟩ := choose (fun i => κ (T.arc i 0 + (0, 0, S.height))) true
  obtain ⟨_, f₁, hf₁⟩ := choose (fun i => κ (T.arc i 0 + (0, 0, S.height))) false
  have hS' : (FramedHom.stacking.tensor (FramedHom.cup false) (cutCups 1)).IsClassOf S := by
    have e : cutCups 2 = FramedHom.stacking.tensor (FramedHom.cup false) (cutCups 1) :=
      Category.id_comp _
    exact e ▸ hS
  obtain ⟨s₀, s₁⟩ := hS'.parts_of_tensor (by
    rw [← hκS.ptWord_eq_colWord, nil _ _ _ hS.1.1]; rfl) (by
    rw [← hκS.ptWord_eq_colWord, mid]; rfl) e₀ he₀ e₁ he₁
  have hT' : (FramedHom.stacking.tensor (turnedCap l₀) (turnedCap l₁)).IsClassOf T := hT
  obtain ⟨t₀, t₁⟩ := hT'.parts_of_tensor (by
    rw [← hκT.ptWord_eq_colWord, hQ.1.ptWord_mid, mid]; rfl) (by
    rw [← hκT.ptWord_eq_colWord, nil _ _ _ hT.1.2]; rfl) f₀ hf₀ f₁ hf₁
  have circ : ∀ j, κ (Q.circle j 0) = decide (j = 0) := fun j =>
    decide_eq_decide.2 ⟨fun ⟨s, hs⟩ => (Q.circle_eq_imp hs).1.symm, fun hj => hj ▸ ⟨0, rfl⟩⟩
  have part : ∀ (x : Bool) (j : Fin 2), (∀ j', j = j' ↔ decide (j' = 0) = x) →
      Q.IsPart (fun p => κ p = x) (framedSubtangle Q (Function.Embedding.refl _)
        (⟨fun _ : Fin 1 => j, fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2)) :=
    fun x j hj => Q.isPart_framedSubtangle hκ x _ _ (fun i => i.elim0) fun j' => by
      rw [circ, ← hj]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  have p₀ := (part true 0 (by decide)).isProduct hQ
    (T.isPart_framedSubtangle hκT true f₀ (.refl _) hf₀ fun j => j.elim0)
    (S.isPart_framedSubtangle hκS true e₀ (.refl _) he₀ fun j => j.elim0)
  have p₁ := (part false 1 (by decide)).isProduct hQ
    (T.isPart_framedSubtangle hκT false f₁ (.refl _) hf₁ fun j => j.elim0)
    (S.isPart_framedSubtangle hκS false e₁ (.refl _) he₁ fun j => j.elim0)
  rw [← cutCups_one] at s₀
  have q₀ := FT.isClassOf_comp_of_isProduct (f := cutCups 1) (g := turnedCap l₀) s₀ t₀ p₀
  have q₁ := FT.isClassOf_comp_of_isProduct (f := cutCups 1) (g := turnedCap l₁) s₁ t₁ p₁
  have r₀ := selfLinking_eq_of_turnedCap l₀ q₀
  have r₁ := selfLinking_eq_of_turnedCap l₁ q₁
  rw [FramedTangleB.selfLinking_framedSubtangle] at r₀ r₁
  exact ⟨r₀, r₁⟩

/-- Two caps side by side with `l₀` and `l₁` twists are cut out of a framed link with the framings
`l₀` and `l₁`; if `l₀ ≠ l₁`, they are not cut out of the same link with its two components
exchanged. -/
theorem exists_isCutTangle_turnedCaps (l₀ l₁ : ℤ) : ∃ P : FramedTangleB 0 2,
    IsCutTangle (turnedCaps l₀ l₁) P.circleFramedLink ∧
      P.selfLinking 0 = l₀ ∧ P.selfLinking 1 = l₁ ∧ (l₀ ≠ l₁ → ¬ IsCutTangle (turnedCaps l₀ l₁)
        (P.renumberCircles (Equiv.swap 0 1)).circleFramedLink) := by
  obtain ⟨hn₀, ha₀⟩ := noCircles_admits_turnedCap l₀
  obtain ⟨hn₁, ha₁⟩ := noCircles_admits_turnedCap l₁
  obtain ⟨L, h₁, h₂, a, b, c, d, S, T, P, hS, hT, hP, hn, -⟩ :=
    exists_isCutTangle_of_admits (m := 2) (f := turnedCaps l₀ l₁) (noCircles_tensor hn₀ hn₁)
      ((FramedHom.stacking.admits_tensor_iff _ _).2
        ⟨[0, 0], [1, 1], [], [], rfl, rfl, ha₀, ha₁.map fun _ => 1⟩)
  have h : IsCutTangle (turnedCaps l₀ l₁) P.circleFramedLink :=
    ⟨h₁, h₂, a, b, c, d, S, T, P, hS, hT, hP, hn, Knot.FramedLink.IsotopicB.refl _⟩
  obtain ⟨e₀, e₁⟩ := selfLinking_of_isCutTangle_turnedCaps h
  refine ⟨P, h, e₀, e₁, fun hne h' => hne ?_⟩
  have e : P.selfLinking 1 = l₀ := (selfLinking_of_isCutTangle_turnedCaps h').1
  exact_mod_cast e.symm.trans e₁

end FurtherTheory
