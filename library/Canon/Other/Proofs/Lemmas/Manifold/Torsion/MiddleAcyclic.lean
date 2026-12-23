import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ThreeDegreeFaces
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# The twisted flags about a component of the core

The flags from a component of a core of cycles to the faces off it, with incidences twisted by
units, are the twisted chains of the boundary torus. Complete flags are joined by changes of one
place, so when the vertices of the component are joined by core edges a flat function, or a cycle
of complete flags, that vanishes at one place of the component vanishes on all of it.

## Main results

* `Canon.EndingFlag.of_inner_moves`, `Canon.EndingFlag.weight_mul_add_eq_zero`
* `Canon.EndingFlag.eq_zero_of_flat`, `Canon.EndingFlag.eq_zero_of_top_cycle`
-/

noncomputable section

open Finset
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ} {C C₀ : Finset V} {F : Type*} [Field F]

omit [DecidableEq V] [Fintype ι] in
theorem twist_ne_zero {w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
    (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ}
        {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} {j : ℕ}
    (h : incidence r s = (-1 : ℤ) ^ j) : twist incidence w r s ≠ 0 := by
  rw [twist, h]
  simp

omit [DecidableEq V] [Fintype ι] in
theorem incidence_ne_zero {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
    3)} {j : ℕ} (h : incidence r s = (-1 : ℤ) ^ j) :
    incidence r s ≠ 0 := h ▸ pow_ne_zero _ (by norm_num)

section Core

variable (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
  (hinj : Function.Injective face)
  (hcard : ∀ s, (face s).card = dim s + 1)
  (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
  (hcore : ∀ r, face r ⊆ C → dim r ≤ 1)
include hE hcore

omit [DecidableEq V] hcore in
theorem dim_eq_of_quad {f : Fin 4 → ι} (hf : IsFlagFor (fun r s => face r ⊂ face s) f)
    (i : Fin 4) : dim (f i) = i := by
  have a : dim (f 0) < dim (f 1) := hE.deg_lt (hf 0)
  have b : dim (f 1) < dim (f 2) := hE.deg_lt (hf 1)
  have c : dim (f 2) < dim (f 3) := hE.deg_lt (hf 2)
  have := hE.deg_le (f 3)
  fin_cases i <;> simp <;> omega

omit [DecidableEq V] [Fintype ι] hE hcore in
theorem one_le_deg {r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
    (hr : face r.first ⊆ C) : 1 ≤ r.deg := by
  by_contra h
  have h0 : r.deg = 0 := by omega
  exact r.mem_last (by rw [← r.seq_last h0, show Fin.last 0 = 0 from rfl, r.seq_zero]; exact hr)

omit [DecidableEq V] [Fintype ι] hE in
theorem not_subset_of_dim {g : ι} (hg : 1 < dim g) : ¬face g ⊆ C := fun h => by
  have := hcore g h
  omega

include hinj hcard hdown

open Classical in
/-- A function on the flags of one step that is flat for the twisted incidences vanishes when it
vanishes at one tetrahedron at a vertex and the vertices are joined by core edges. -/
theorem eq_zero_of_flat (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hC₀ : C₀ ⊆ C) (w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ)
          (φ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F)
    (hφ : ∀ x, φ x ≠ 0 → x.deg = 1 ∧ face x.first ⊆ C₀)
    (hflat : ∀ s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), s.deg = 2 →
        face s.first ⊆ C₀ →
      ∑ x, φ x * twist incidence w x s = 0) {v₀ t₀ : ι} (hv₀ : dim v₀ = 0) (hv₀C : face v₀ ⊆ C₀)
    (ht₀ : dim t₀ = 3) (hv₀t : face v₀ ⊂ face t₀)
    (hseed : ∀ r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), r.deg = 1 →
        r.first = v₀ → r.last = t₀ → φ r = 0)
    (hconn : ∀ v, dim v = 0 → face v ⊆ C₀ → Relation.ReflTransGen
      (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) v₀ v) : φ = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  let Z : ι → ι → Prop := fun f g => ∀ r : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3), r.deg = 1 → r.first = f → r.last = g → φ r = 0
  have hlastC : ∀ {f g}, face g ⊆ C → Z f g := fun hg r _ _ hl => absurd (hl ▸ hg) r.mem_last
  have hfirst : ∀ {f g}, ¬face f ⊆ C₀ → Z f g := fun hf r _ hfi _ =>
    of_not_not fun h => hf (hfi ▸ (hφ r h).2)
  -- two vanishing faces of a flag of two steps force the third
  have tri : ∀ {f x g}, face f ⊂ face x → face x ⊂ face g → face f ⊆ C₀ → ¬face g ⊆ C →
      (Z x g → Z f g → Z f x) ∧ (Z x g → Z f x → Z f g) ∧ (Z f g → Z f x → Z x g) := by
    intro f x g hfx hxg hf hg
    obtain ⟨s, hs, hseq⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![f, x, g])
      (fun j => by fin_cases j <;> assumption) hg
    have hs₀ : s.first = f := by rw [← s.seq_zero hs, hseq]; rfl
    have key : ∀ (j : Fin 3) (r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
        3)) (hr : r.deg = 1), r.seq hr = s.seq hs ∘ j.succAbove →
        (∀ i : Fin 3, i ≠ j → ∀ r' : (EndingFlag (fun r s => face r ⊂ face s)
            (fun s => ¬face s ⊆ C) 3), ∀ hr' : r'.deg = 1,
          r'.seq hr' = s.seq hs ∘ i.succAbove → φ r' = 0) → φ r = 0 := by
      intro j r hr hrs hothers
      have h := hflat s hs (hs₀ ▸ hf)
      rw [sum_eq_single_of_mem r (mem_univ r) fun x _ hx => ?_] at h
      · exact (mul_eq_zero.1 h).resolve_right
          (twist_ne_zero (incidence_eq_neg_one_pow hirr hr hs j hrs))
      by_contra h'
      obtain ⟨hφx, ha⟩ := mul_ne_zero_iff.1 h'
      have hx1 := (hφ x hφx).1
      obtain ⟨i, hi⟩ := exists_of_incidence hx1 hs fun e => ha (by simp [twist, e])
      rcases eq_or_ne i j with rfl | hij
      · exact hx (ext_seq hx1 hr (hi.trans hrs.symm))
      · exact hφx (hothers i hij x hx1 hi)
    have faces : ∀ (r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3))
        (hr : r.deg = 1), r.seq hr = ![r.first, r.last] := fun r hr => by
      funext i
      fin_cases i
      exacts [r.seq_zero hr, r.seq_last hr]
    have ends : ∀ (i : Fin 3) (r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
        3)) (hr : r.deg = 1),
        r.seq hr = s.seq hs ∘ i.succAbove →
        r.first = ![x, f, f] i ∧ r.last = ![g, g, x] i := fun i r hr hi => by
      rw [← r.seq_zero hr, ← r.seq_last hr, hi, hseq]
      fin_cases i <;> exact ⟨rfl, rfl⟩
    refine ⟨fun h₁ h₂ r hr hrf hrl => ?_, fun h₁ h₂ r hr hrf hrl => ?_,
      fun h₁ h₂ r hr hrf hrl => ?_⟩
    · refine key 2 r hr (by rw [faces r hr, hrf, hrl, hseq]; funext i; fin_cases i <;> rfl)
        fun i hi r' hr' hr'' => ?_
      obtain ⟨e₁, e₂⟩ := ends i r' hr' hr''
      fin_cases i
      exacts [h₁ r' hr' e₁ e₂, h₂ r' hr' e₁ e₂, absurd rfl hi]
    · refine key 1 r hr (by rw [faces r hr, hrf, hrl, hseq]; funext i; fin_cases i <;> rfl)
        fun i hi r' hr' hr'' => ?_
      obtain ⟨e₁, e₂⟩ := ends i r' hr' hr''
      fin_cases i
      exacts [h₁ r' hr' e₁ e₂, absurd rfl hi, h₂ r' hr' e₁ e₂]
    · refine key 0 r hr (by rw [faces r hr, hrf, hrl, hseq]; funext i; fin_cases i <;> rfl)
        fun i hi r' hr' hr'' => ?_
      obtain ⟨e₁, e₂⟩ := ends i r' hr' hr''
      fin_cases i
      exacts [absurd rfl hi, h₁ r' hr' e₁ e₂, h₂ r' hr' e₁ e₂]
  -- from one tetrahedron at a vertex to its star, and across the core edges
  have htop : ∀ g, ∃ t, (t = g ∨ face g ⊂ face t) ∧ dim t = 3 := hE.exists_top
  have hstar : ∀ v, dim v = 0 → face v ⊆ C₀ → ∀ t, face v ⊂ face t → dim t = 3 → Z v t →
      ∀ t', face v ⊂ face t' → dim t' = 3 → Z v t' := fun v hv0 hv t hvt htd hZ => by
    refine hE.forall_top_of_adjacent (m := 2) (v := v) (by omega) (Z := fun t => Z v t)
      (fun b t t' hb hvb hbt hbt' hZ => ?_) hZ hvt htd
    have hbC : ¬face b ⊆ C := not_subset_of_dim hcore (by omega)
    have hbt₁ := hE.lt_of_incidence hbt
    have hbt₂ := hE.lt_of_incidence hbt'
    have hb₀ : ∀ {u}, Z b u := hfirst fun h => hbC (h.trans hC₀)
    exact (tri hvb hbt₂ hv fun h => hbC (hbt₂.subset.trans h)).2.1 hb₀
      ((tri hvb hbt₁ hv fun h => hbC (hbt₁.subset.trans h)).1 hb₀ hZ)
  have hall : ∀ v, dim v = 0 → face v ⊆ C₀ → ∀ t, face v ⊂ face t → dim t = 3 → Z v t := by
    intro v hv0 hv
    suffices dim v = 0 ∧ face v ⊆ C₀ ∧ ∀ t, face v ⊂ face t → dim t = 3 → Z v t from this.2.2
    have hc := hconn v hv0 hv
    clear hv0 hv
    induction hc with
    | refl => exact ⟨hv₀, hv₀C, hstar v₀ hv₀ hv₀C t₀ hv₀t ht₀ hseed⟩
    | @tail a c _ hstep ih =>
      obtain ⟨e, heC, hae, hce⟩ := hstep
      obtain ⟨ha0, ha, hZa⟩ := ih
      obtain ⟨x, hx⟩ : (face a).Nonempty := card_pos.1 (by rw [hcard]; omega)
      have heC₀ : face e ⊆ C₀ := hclosed e heC ⟨x, mem_inter.2 ⟨hae.subset hx, ha hx⟩⟩
      have he1 := hcore e heC
      have hc0 : dim c = 0 := by have := hE.deg_lt hce; omega
      have hc₀ : face c ⊆ C₀ := hce.subset.trans heC₀
      obtain ⟨t, ht, htd⟩ := htop e
      have het : face e ⊂ face t := ht.resolve_left fun h => by subst h; omega
      have htC : ¬face t ⊆ C := not_subset_of_dim hcore (by omega)
      exact ⟨hc0, hc₀, hstar c hc0 hc₀ t (hce.trans het) htd
        ((tri hce het hc₀ htC).2.1
          ((tri hae het ha htC).2.2 (hZa t (hae.trans het) htd) (hlastC heC)) (hlastC heC))⟩
  have hvertex : ∀ v, dim v = 0 → face v ⊆ C₀ → ∀ g, face v ⊂ face g → Z v g := by
    intro v hv0 hv g hvg
    by_cases hg : face g ⊆ C
    · exact hlastC hg
    obtain ⟨t, rfl | hgt, htd⟩ := htop g
    · exact hall v hv0 hv _ hvg htd
    · exact (tri hvg hgt hv (not_subset_of_dim hcore (by omega))).1
        (hfirst fun h => hg (h.trans hC₀)) (hall v hv0 hv t (hvg.trans hgt) htd)
  funext r
  by_contra hr
  obtain ⟨hr1, hrC⟩ := hφ r hr
  have hfl : face r.first ⊂ face r.last := by
    have := (isFlagFor_iff_liftFun.1 (r.isFlagFor_seq hr1)) 0 (Fin.last 1) (by simp)
    rwa [r.seq_zero, r.seq_last] at this
  obtain ⟨x, hx⟩ : (face r.first).Nonempty := card_pos.1 (by rw [hcard]; omega)
  obtain ⟨v, hv⟩ := hdown r.first {x} (singleton_subset_iff.2 hx) (singleton_nonempty x)
  have hv0 : dim v = 0 := by
    have := hcard v
    rw [hv, card_singleton] at this
    omega
  have hvC : face v ⊆ C₀ := hv ▸ singleton_subset_iff.2 (hrC hx)
  rcases (hv ▸ singleton_subset_iff.2 hx : face v ⊆ face r.first).eq_or_ssubset with h | h
  · exact hr (hvertex v hv0 hvC _ (h ▸ hfl) r hr1 (hinj h).symm rfl)
  · exact hr ((tri h hfl hvC r.mem_last).2.2 (hvertex v hv0 hvC _ (h.trans hfl))
      (hlastC (hrC.trans hC₀)) r hr1 rfl rfl)

omit hdown in
open Classical in
/-- Two fillings of one gap of a quad are all its fillings. -/
theorem eq_or_eq_of_quad
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0) {i : Fin 4}
    {f g g' : Fin 4 → ι} (hf : IsFlagFor (fun r s => face r ⊂ face s) f)
    (hg : IsFlagFor (fun r s => face r ⊂ face s) g)
    (hg' : IsFlagFor (fun r s => face r ⊂ face s) g') (h : ∀ l, l ≠ i → g l = f l)
    (h' : ∀ l, l ≠ i → g' l = f l) (hne : g i ≠ f i) (hi : i = 0 → face (f 1) ⊆ C) :
    g' i = f i ∨ g' i = g i := by
  have hdim := fun {f : Fin 4 → ι} (hf : IsFlagFor (fun r s => face r ⊂ face s) f) =>
    dim_eq_of_quad hE hf
  have hstep : ∀ {f : Fin 4 → ι}, IsFlagFor (fun r s => face r ⊂ face s) f →
      face (f 0) ⊂ face (f 1) ∧ face (f 1) ⊂ face (f 2) ∧ face (f 2) ⊂ face (f 3) :=
    fun hf => ⟨hf 0, hf 1, hf 2⟩
  obtain ⟨a₁, a₂, a₃⟩ := hstep hf
  obtain ⟨b₁, b₂, b₃⟩ := hstep hg
  obtain ⟨c₁, c₂, c₃⟩ := hstep hg'
  fin_cases i
  · have hle := hcore _ (hi rfl)
    rw [h 1 (by simp)] at b₁
    rw [h' 1 (by simp)] at c₁
    have hvert : ∀ {p : Fin 4 → ι}, IsFlagFor (fun r s => face r ⊂ face s) p →
        ∃ a, face (p 0) = {a} := fun hp => card_eq_one.1 (by rw [hcard, hdim hp]; rfl)
    obtain ⟨p, hp⟩ := hvert hf
    obtain ⟨q, hq⟩ := hvert hg
    obtain ⟨u, hu⟩ := hvert hg'
    have hpq : p ≠ q := fun e => hne (hinj (show face (g 0) = face (f 0) from
      hq.trans (e ▸ hp.symm)))
    by_contra hno
    rw [not_or] at hno
    have hthree : ({p, q, u} : Finset V).card = 3 := card_eq_three.2 ⟨p, q, u, hpq,
      fun e => hno.1 (hinj (hu.trans (e ▸ hp.symm))),
      fun e => hno.2 (hinj (hu.trans (e ▸ hq.symm))), rfl⟩
    have := card_le_card (show ({p, q, u} : Finset V) ⊆ face (f 1) from insert_subset
      (a₁.subset (by simp [hp])) (insert_subset (b₁.subset (by simp [hq]))
        (singleton_subset_iff.2 (c₁.subset (by simp [hu])))))
    rw [hthree, hcard] at this
    omega
  · rw [h 0 (by simp)] at b₁; rw [h 2 (by simp)] at b₂
    rw [h' 0 (by simp)] at c₁; rw [h' 2 (by simp)] at c₂
    exact ((eq_or_eq_of_ssubset_ssubset (by rw [hcard, hcard, hdim hf, hdim hf]; rfl)
      ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ fun e => hne (hinj e).symm).imp (fun e => hinj e) fun e => hinj e)
  · rw [h 1 (by simp)] at b₂; rw [h 3 (by simp)] at b₃
    rw [h' 1 (by simp)] at c₂; rw [h' 3 (by simp)] at c₃
    exact ((eq_or_eq_of_ssubset_ssubset (by rw [hcard, hcard, hdim hf, hdim hf]; rfl)
      ⟨a₂, a₃⟩ ⟨b₂, b₃⟩ ⟨c₂, c₃⟩ fun e => hne (hinj e).symm).imp (fun e => hinj e) fun e => hinj e)
  · rw [h 2 (by simp)] at b₃
    rw [h' 2 (by simp)] at c₃
    have key : ∀ {t}, face (f 2) ⊂ face t → dim t = 3 → d (f 2) t ≠ 0 := fun ht htd =>
      hd _ _ ht.subset (by rw [htd, hdim hf]; rfl)
    exact hE.eq_or_eq_of_incidence (m := 2) (hdim hf 2) (key a₃ (hdim hf 3)) (key b₃ (hdim hg 3))
      (key c₃ (hdim hg' 3)) (Ne.symm hne)

omit hdown in
open Classical in
/-- The two fillings of one place of a cycle of complete flags have weighted values that cancel. -/
theorem weight_mul_add_eq_zero (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
    (w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ)
          (x : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F) (hx : ∀ S,
            x S ≠ 0 → S.deg = 3)
    (hcyc : ∀ r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), r.deg = 2 →
        face r.first ⊆ C₀ →
      ∑ S, twist incidence w r S * x S = 0)
    {i : Fin 4} {S S' R : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
        (hS : S.deg = 3) (hS' : S'.deg = 3) (hR : R.deg = 2)
    (hRC : face R.first ⊆ C₀) (hi : i = 0 → face (S.seq hS 1) ⊆ C)
    (hagree : ∀ l, l ≠ i → S'.seq hS' l = S.seq hS l) (hne : S ≠ S')
    (hRs : R.seq hR = S.seq hS ∘ i.succAbove) :
    (w R S : F) * x S + w R S' * x S' = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have hne' : S'.seq hS' i ≠ S.seq hS i := fun e => hne (ext_seq hS hS' (funext fun l =>
    if hl : l = i then hl ▸ e.symm else (hagree l hl).symm))
  have e₁ := incidence_eq_neg_one_pow hirr hR hS i hRs
  have e₂ := incidence_eq_neg_one_pow hirr hR hS' i
    (hRs.trans (funext fun a => (hagree _ (Fin.succAbove_ne i a)).symm))
  have h := hcyc R hR hRC
  rw [sum_eq_add_of_mem S S' (mem_univ S) (mem_univ S') hne fun T _ hT => ?_] at h
  · simp only [twist, e₁, e₂, mul_assoc, ← mul_add] at h
    exact (mul_eq_zero.1 h).resolve_left (by simp)
  by_contra h'
  obtain ⟨ha, hxT⟩ := mul_ne_zero_iff.1 h'
  have hT3 := hx T hxT
  obtain ⟨j, hj⟩ := exists_of_incidence hR hT3 fun e => ha (by simp [twist, e])
  rw [hRs] at hj
  obtain rfl : i = j := Fin.succAbove_left_injective (funext fun a => Fin.ext (by
    rw [← dim_eq_of_quad hE (S.isFlagFor_seq hS) (i.succAbove a),
      ← dim_eq_of_quad hE (T.isFlagFor_seq hT3) (j.succAbove a)]
    exact congrArg dim (congrFun hj a)))
  have hrest : ∀ l, l ≠ i → T.seq hT3 l = S.seq hS l := fun l hl => by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
    exact (congrFun hj a).symm
  rcases eq_or_eq_of_quad hE hinj hcard hcore hd (S.isFlagFor_seq hS) (S'.isFlagFor_seq hS')
    (T.isFlagFor_seq hT3) hagree hrest hne' hi with e | e
  · exact hT.1 (ext_seq hT3 hS (funext fun l => if hl : l = i then hl ▸ e else hrest l hl))
  · exact hT.2 (ext_seq hT3 hS' (funext fun l =>
      if hl : l = i then hl ▸ e else (hrest l hl).trans (hagree l hl).symm))

omit hinj hcore in
open Classical in
/-- What passes along changes of one of the two inner places passes between the complete flags
with given ends. -/
theorem of_inner_moves {Z : (Fin 4 → ι) → Prop}
    (move : ∀ i : Fin 4, i = 1 ∨ i = 2 → ∀ g f, IsFlagFor (fun r s => face r ⊂ face s) g →
      IsFlagFor (fun r s => face r ⊂ face s) f → (∀ l, l ≠ i → g l = f l) → Z g → Z f)
    {g f : Fin 4 → ι} (hg : IsFlagFor (fun r s => face r ⊂ face s) g)
    (hf : IsFlagFor (fun r s => face r ⊂ face s) f) (h0 : g 0 = f 0) (h3 : g 3 = f 3)
    (hZ : Z g) : Z f := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hg' := isFlagFor_iff_liftFun.1 hg
  have hf' := isFlagFor_iff_liftFun.1 hf
  have hb : (2 : ℕ) ≤ (face (g 2) ∩ face (f 2)).card := by
    have h4 := card_union_add_card_inter (face (g 2)) (face (f 2))
    have h5 : (face (g 2) ∪ face (f 2)).card ≤ 4 := by
      refine (card_le_card (union_subset (hg' 2 3 (by decide)).subset
        (h3 ▸ (hf' 2 3 (by decide)).subset))).trans ?_
      rw [hcard, dim_eq_of_quad hE hg]; rfl
    have h6 : (face (g 2)).card = 3 := by rw [hcard, dim_eq_of_quad hE hg]; rfl
    have h7 : (face (f 2)).card = 3 := by rw [hcard, dim_eq_of_quad hE hf]; rfl
    omega
  have hv : face (g 0) ⊆ face (g 2) ∩ face (f 2) :=
    subset_inter (hg' 0 2 (by decide)).subset (h0 ▸ (hf' 0 2 (by decide)).subset)
  obtain ⟨A, hvA, hAs, hA⟩ := exists_subsuperset_card_eq hv
    (show (face (g 0)).card ≤ 2 by rw [hcard, dim_eq_of_quad hE hg]; decide) hb
  obtain ⟨a, ha⟩ := hdown (g 2) A (hAs.trans inter_subset_left) (card_pos.1 (by omega))
  have hva : face (g 0) ⊂ face a := ssubset_of_subset_of_ne (ha ▸ hvA) fun e => by
    have := congrArg Finset.card e
    rw [ha, hA, hcard, dim_eq_of_quad hE hg] at this
    simp at this
  have hab : ∀ {b}, (b = g 2 ∨ b = f 2) → face a ⊂ face b := fun {b} hb' =>
    ssubset_of_subset_of_ne (ha ▸ hAs.trans
      (hb'.elim (fun e => e ▸ inter_subset_left) fun e => e ▸ inter_subset_right)) fun e => by
      have := congrArg Finset.card e
      rw [ha, hA, hcard] at this
      rcases hb' with rfl | rfl
      · rw [dim_eq_of_quad hE hg] at this; simp at this
      · rw [dim_eq_of_quad hE hf] at this; simp at this
  have hQ : ∀ {b}, (b = g 2 ∨ b = f 2) →
      IsFlagFor (fun r s => face r ⊂ face s) ![g 0, a, b, g 3] := fun {b} hb' j => by
    fin_cases j
    · exact hva
    · exact hab hb'
    · exact hb'.elim (fun e => e ▸ hg' 2 3 (by decide)) fun e =>
        e ▸ h3 ▸ hf' 2 3 (by decide)
  refine move 1 (.inl rfl) _ _ (hQ (.inr rfl)) hf (fun l hl => ?_)
    (move 2 (.inr rfl) _ _ (hQ (.inl rfl)) (hQ (.inr rfl)) (fun l hl => ?_)
      (move 1 (.inl rfl) _ _ hg (hQ (.inl rfl)) (fun l hl => ?_) hZ))
  · fin_cases l
    exacts [h0, absurd rfl hl, rfl, h3]
  · fin_cases l
    exacts [rfl, rfl, absurd rfl hl, rfl]
  · fin_cases l
    exacts [rfl, absurd rfl hl, rfl, rfl]


open Classical in
/-- A chain of complete flags that is a twisted cycle vanishes when it vanishes at one of them
and the vertices are joined by core edges. -/
theorem eq_zero_of_top_cycle (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
        (w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
          (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ)
    (x : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F)
        (hx : ∀ S, x S ≠ 0 → S.deg = 3 ∧ face S.first ⊆ C₀)
    (hcyc : ∀ r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), r.deg = 2 →
        face r.first ⊆ C₀ →
      ∑ S, twist incidence w r S * x S = 0)
    {S₀ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} (hS₀ : S₀.deg = 3)
        (hS₀C : face S₀.first ⊆ C₀) (hxS₀ : x S₀ = 0)
    (hconn : ∀ v, dim v = 0 → face v ⊆ C₀ → Relation.ReflTransGen
      (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) S₀.first v) : x = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  let Q : (Fin 4 → ι) → Prop := fun f =>
    IsFlagFor (fun r s => face r ⊂ face s) f ∧ face (f 0) ⊆ C₀
  let Z : (Fin 4 → ι) → Prop := fun f => ∀ (S : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3)) (hS : S.deg = 3), S.seq hS = f → x S = 0
  have hoff : ∀ {f}, Q f → ∀ l : Fin 4, 2 ≤ l → ¬face (f l) ⊆ C := fun {f} hf l hl =>
    not_subset_of_dim hcore (by rw [dim_eq_of_quad hE hf.1]; exact hl)
  -- changing one place of a vanishing flag
  have move : ∀ {i : Fin 4} {g f}, Q g → Q f → (i = 0 → face (f 1) ⊆ C) →
      (∀ l, l ≠ i → g l = f l) → Z g → Z f := by
    intro i g f hg hf hi hgf hZ S hS hSf
    obtain ⟨S', hS', hS'g⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 3) le_rfl hg.1 (hoff hg 3 (by decide))
    have h' := hZ S' hS' hS'g
    by_cases hne : S = S'
    · rw [hne, h']
    have hmono := isFlagFor_iff_liftFun.1 hf.1
    obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := f ∘ i.succAbove)
      (isFlagFor_iff_liftFun.2 fun a b hab => hmono _ _ (Fin.strictMono_succAbove i hab))
      (hoff hf _ (by fin_cases i <;> decide))
    have hRC : face R.first ⊆ C₀ := by
      rw [← R.seq_zero hR, hRs, Function.comp_apply]
      rcases eq_or_ne i 0 with rfl | hi0
      · obtain ⟨y, hy⟩ : (face (f 0)).Nonempty := card_pos.1 (by rw [hcard]; omega)
        exact hclosed _ (hi rfl) ⟨y, mem_inter.2 ⟨(hf.1 0).subset hy, hf.2 hy⟩⟩
      · rw [Fin.succAbove_ne_zero_zero hi0]; exact hf.2
    have h := weight_mul_add_eq_zero hE hinj hcard hcore hd w x (fun S h => (hx S h).1) hcyc
      hS hS' hR hRC (fun h0 => by rw [hSf]; exact hi h0)
      (fun l hl => by rw [hS'g, hSf, hgf l hl]) hne (by rw [hRs, hSf])
    rw [h', mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  have inner : ∀ {g f}, Q g → Q f → g 0 = f 0 → g 3 = f 3 → Z g → Z f := by
    intro g f hg hf h0 h3 hZ
    refine of_inner_moves (Z := fun h => h 0 = g 0 → Z h) hE hcard hdown
      (fun i hi g' f' hg' hf' hgf hZ' hf0 => ?_) hg.1 hf.1 h0 h3 (fun _ => hZ) h0.symm
    have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
    exact move ⟨hg', (hgf 0 hi0.symm).trans hf0 ▸ hg.2⟩ ⟨hf', hf0 ▸ hg.2⟩ (fun h => absurd h hi0)
      hgf (hZ' ((hgf 0 hi0.symm).trans hf0))
  have hsub : ∀ {r s}, face r ⊆ face s → dim r < dim s → face r ⊂ face s := fun h hlt =>
    h.ssubset_of_ne fun e => by
      have := congrArg Finset.card e
      rw [hcard, hcard] at this
      omega
  -- from one flag at a vertex to its star
  have hstar : ∀ {f₀}, Q f₀ → Z f₀ → ∀ g, Q g → g 0 = f₀ 0 → Z g := by
    intro f₀ hf₀ hZ₀ g₁ hg₁ hg₁0
    set v := f₀ 0
    have hv0 : dim v = 0 := dim_eq_of_quad hE hf₀.1 0
    let Zt : ι → Prop := fun t => ∀ g, Q g → g 0 = v → g 3 = t → Z g
    have hZt₀ : Zt (f₀ 3) := fun g hg hg0 hg3 => inner hf₀ hg hg0.symm hg3.symm hZ₀
    have hlt : ∀ {f}, Q f → face (f 0) ⊂ face (f 3) := fun hf =>
      isFlagFor_iff_liftFun.1 hf.1 0 3 (by decide)
    have hall := hE.forall_top_of_adjacent (m := 2) (v := v) (by omega) (Z := Zt)
      (fun b t t' hb hvb hbt hbt' hZt g hg hg0 hg3 => ?_) hZt₀ (hlt hf₀)
      (dim_eq_of_quad hE hf₀.1 3)
    · exact hall _ (hg₁0 ▸ hlt hg₁) (dim_eq_of_quad hE hg₁.1 3) g₁ hg₁ hg₁0 rfl
    obtain ⟨A', hvA', hA'b, hA'⟩ := exists_subsuperset_card_eq hvb.subset
      (show (face v).card ≤ 2 by rw [hcard]; omega) (show 2 ≤ (face b).card by rw [hcard]; omega)
    obtain ⟨a, ha⟩ := hdown b A' hA'b (card_pos.1 (by omega))
    have had : dim a = 1 := by
      have := hcard a
      rw [ha, hA'] at this
      omega
    have hQ : ∀ {t}, d b t ≠ 0 → Q ![v, a, b, t] := fun {t} ht => by
      refine ⟨fun j => ?_, hf₀.2⟩
      fin_cases j
      exacts [hsub (ha ▸ hvA') (by simp; omega), hsub (ha ▸ hA'b) (by simp; omega),
        hE.lt_of_incidence ht]
    refine inner (hQ hbt') hg hg0.symm (by rw [hg3]; rfl) ?_
    refine move (i := 3) (hQ hbt) (hQ hbt') (fun h => absurd h (by decide)) (fun l hl => ?_)
      (hZt _ (hQ hbt) rfl rfl)
    fin_cases l
    exacts [rfl, rfl, rfl, absurd rfl hl]
  -- across the core edges
  have hvert : ∀ v, dim v = 0 → face v ⊆ C₀ → ∀ g, Q g → g 0 = v → Z g := by
    intro v hv0 hv
    suffices dim v = 0 ∧ face v ⊆ C₀ ∧ ∀ g, Q g → g 0 = v → Z g from this.2.2
    have hc := hconn v hv0 hv
    clear hv0 hv
    have hq₀ : Q (S₀.seq hS₀) := ⟨S₀.isFlagFor_seq hS₀, by rw [S₀.seq_zero]; exact hS₀C⟩
    induction hc with
    | refl =>
      refine ⟨by have := dim_eq_of_quad hE hq₀.1 0; rwa [S₀.seq_zero] at this, hS₀C,
        fun g hg hg0 => hstar hq₀ (fun S hS hSe => ?_) g hg (by rw [hg0, S₀.seq_zero])⟩
      rwa [ext_seq hS hS₀ hSe]
    | @tail a c _ hstep ih =>
      obtain ⟨e, heC, hae, hce⟩ := hstep
      obtain ⟨ha0, ha, hZa⟩ := ih
      obtain ⟨y, hy⟩ : (face a).Nonempty := card_pos.1 (by rw [hcard]; omega)
      have heC₀ : face e ⊆ C₀ := hclosed e heC ⟨y, mem_inter.2 ⟨hae.subset hy, ha hy⟩⟩
      have he1 : dim e = 1 := le_antisymm (hcore e heC) (by have := hE.deg_lt hae; omega)
      have hc0 : dim c = 0 := by have := hE.deg_lt hce; omega
      have hc₀ : face c ⊆ C₀ := hce.subset.trans heC₀
      obtain ⟨t, ht, htd⟩ := hE.exists_top e
      have het : face e ⊂ face t := ht.resolve_left fun h => by subst h; omega
      obtain ⟨A, heA, hAt, hA⟩ := exists_subsuperset_card_eq het.subset
        (show (face e).card ≤ 3 by rw [hcard]; omega) (show 3 ≤ (face t).card by rw [hcard]; omega)
      obtain ⟨b, hb⟩ := hdown t A hAt (card_pos.1 (by omega))
      have hbd : dim b = 2 := by
        have := hcard b
        rw [hb, hA] at this
        omega
      have hq : ∀ {u}, face u ⊂ face e → face u ⊆ C₀ → Q ![u, e, b, t] := fun hu huC =>
        ⟨fun j => by
          fin_cases j
          exacts [hu, hsub (hb ▸ heA) (by simp; omega), hsub (hb ▸ hAt) (by simp; omega)], huC⟩
      refine ⟨hc0, hc₀, fun g hg hg0 => hstar (hq hce hc₀)
        (move (i := 0) (hq hae ha) (hq hce hc₀) (fun _ => heC) (fun l hl => ?_)
          (hZa _ (hq hae ha) rfl)) g hg hg0⟩
      fin_cases l
      exacts [absurd rfl hl, rfl, rfl, rfl]
  funext S
  by_contra hS
  obtain ⟨hS3, hSC⟩ := hx S hS
  have hQ : Q (S.seq hS3) := ⟨S.isFlagFor_seq hS3, by rw [S.seq_zero]; exact hSC⟩
  refine hS (hvert S.first ?_ hSC _ hQ (S.seq_zero hS3) S hS3 rfl)
  have := dim_eq_of_quad hE hQ.1 0
  rwa [S.seq_zero] at this

end Core

end Canon.EndingFlag

end
