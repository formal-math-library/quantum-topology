import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SideAcyclic

/-!
# The twisted flags about a component of the core with a twisted chain

When the vertices of a component of the core are joined by core edges and one closed chain of
triangles and tetrahedra meeting it has differing products of the ratios of the weights, the flags
from the component to the faces off the core are acyclic.

## Main results

* `Canon.EndingFlag.isAcyclic_middle_of_cycle`
-/

noncomputable section

open Finset
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ} {C C₀ : Finset V} {F : Type*} [Field F] [CharZero F]

omit [DecidableEq V] [Fintype ι] [CharZero F] in
/-- A flag of two steps has the facet that leaves out its middle. -/
theorem incidence_ne_zero_of_ends {r R : (EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3)} (hr : r.deg = 1) (hR : R.deg = 2)
    (h₀ : r.first = R.first) (h₁ : r.last = R.last) : incidence r R ≠ 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  refine incidence_ne_zero (incidence_eq_neg_one_pow (fun a h => h.ne rfl) hr hR 1 ?_)
  rw [first_last_of_pair hr, h₀, h₁]
  funext l
  fin_cases l
  exacts [(R.seq_zero hR).symm, (R.seq_last hR).symm]

/-- The sign of a complete flag from the top cycle and the incidences along it. -/
def quadSign (d : ι → ι → ℤ) (o : ι → ℤ) (f : Fin 4 → ι) : ℤ :=
  d (f 0) (f 1) * d (f 1) (f 2) * d (f 2) (f 3) * o (f 3)

omit [CharZero F] in
open Classical in
/-- The signs of two complete flags that differ in one place are opposite. -/
theorem quadSign_add_eq_zero (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = dim s + 1)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
    (hend : ∀ v v' e, dim v = 0 → dim v' = 0 → v ≠ v' → dim e = 1 → face v ⊂ face e →
      face v' ⊂ face e → d v e + d v' e = 0)
    {i : Fin 4} {f g : Fin 4 → ι}
    (hf : IsFlagFor (fun r s => face r ⊂ face s) f)
    (hg : IsFlagFor (fun r s => face r ⊂ face s) g) (hgf : ∀ l, l ≠ i → g l = f l)
    (hne : g i ≠ f i) : quadSign d o f + quadSign d o g = 0 := by
  have hdim := dim_eq_of_quad hE hf
  have hdim' := dim_eq_of_quad hE hg
  have hnz : ∀ {r s}, d r s ≠ 0 → face r ⊂ face s := fun h => hE.lt_of_incidence h
  -- one inner place
  have inner : ∀ {lo hi m m' : ι}, dim hi = dim lo + 2 → face lo ⊂ face m → face m ⊂ face hi →
      face lo ⊂ face m' → face m' ⊂ face hi → m ≠ m' → d lo m * d m hi + d lo m' * d m' hi = 0 :=
    fun {lo hi m m'} hh h₁ h₂ h₁' h₂' hmm => by
      rw [← hE.incidence_mul lo hi]
      refine (sum_eq_add_of_mem (f := fun u => d lo u * d u hi) m m' (mem_univ _) (mem_univ _) hmm
        fun u _ hu => ?_).symm
      by_contra h
      obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
      rcases eq_or_eq_of_ssubset_ssubset (by rw [hcard, hcard, hh]) ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
        ⟨hnz a, hnz b⟩ fun e => hmm (hinj e) with e | e
      exacts [hu.1 (hinj e), hu.2 (hinj e)]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · have h0 := hend (f 0) (g 0) (f 1) (hdim 0) (hdim' 0) (Ne.symm hne) (hdim 1) (hf 0)
      (hgf 1 (by simp) ▸ hg 0)
    simp only [quadSign, hgf 1 (by simp), hgf 2 (by simp), hgf 3 (by simp)]
    linear_combination (d (f 1) (f 2) * d (f 2) (f 3) * o (f 3)) * h0
  · have h0 := inner (lo := f 0) (hi := f 2) (by rw [hdim, hdim]; rfl)
      (show face (f 0) ⊂ face (f 1) from hf 0) (show face (f 1) ⊂ face (f 2) from hf 1)
      (hgf 0 (by simp) ▸ hg 0) (hgf 2 (by simp) ▸ hg 1) (Ne.symm hne)
    simp only [quadSign, hgf 0 (by simp), hgf 2 (by simp), hgf 3 (by simp)]
    linear_combination (d (f 2) (f 3) * o (f 3)) * h0
  · have h0 := inner (lo := f 1) (hi := f 3) (by rw [hdim, hdim]; rfl)
      (show face (f 1) ⊂ face (f 2) from hf 1) (show face (f 2) ⊂ face (f 3) from hf 2)
      (hgf 1 (by simp) ▸ hg 1) (hgf 3 (by simp) ▸ hg 2) (Ne.symm hne)
    simp only [quadSign, hgf 0 (by simp), hgf 1 (by simp), hgf 3 (by simp)]
    linear_combination (d (f 0) (f 1) * o (f 3)) * h0
  · have h₁ : d (f 2) (f 3) ≠ 0 := hd _ _ (hf 2).subset (by rw [hdim, hdim]; rfl)
    have h₂ : d (f 2) (g 3) ≠ 0 :=
      hd _ _ (hgf 2 (by simp) ▸ (hg 2).subset) (by rw [hdim', hdim]; rfl)
    have h0 : d (f 2) (f 3) * o (f 3) + d (f 2) (g 3) * o (g 3) = 0 := by
      rw [← hE.incidence_cycle (f 2)]
      refine (sum_eq_add_of_mem (f := fun u => d (f 2) u * o u) _ _ (mem_univ _)
        (mem_univ _) (Ne.symm hne) fun u _ hu => ?_).symm
      by_contra h
      rcases hE.eq_or_eq_of_incidence (m := 2) (hdim 2) h₁ h₂ (left_ne_zero_of_mul h)
        (Ne.symm hne) with e | e
      exacts [hu.1 e, hu.2 e]
    simp only [quadSign, hgf 0 (by simp), hgf 1 (by simp), hgf 2 (by simp)]
    linear_combination (d (f 0) (f 1) * d (f 1) (f 2)) * h0

omit [DecidableEq V] [Fintype ι] [CharZero F] in
theorem exists_pair_flag {f g : ι} (h : face f ⊂ face g) (hg : ¬face g ⊆ C) :
    ∃ r : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), r.deg = 1 ∧ r.first =
        f ∧ r.last = g := by
  obtain ⟨r, hr, hrs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 1) (by omega) (f := ![f, g])
    (fun j => by fin_cases j; exact h) hg
  exact ⟨r, hr, by rw [← r.seq_zero hr, hrs]; rfl, by rw [← r.seq_last hr, hrs]; rfl⟩

omit [DecidableEq V] [Fintype ι] [CharZero F] in
theorem ssubset_of_dim_lt (hcard : ∀ s, (face s).card = dim s + 1) {r s : ι}
    (h : face r ⊆ face s) (hlt : dim r < dim s) : face r ⊂ face s :=
  h.ssubset_of_ne fun e => by
    have := congrArg Finset.card e
    rw [hcard, hcard] at this
    omega

omit [Fintype ι] [CharZero F] in
/-- Every face of a chain at the component has a vertex of the component. -/
theorem exists_vertex (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A) {k : ℕ}
    {b t : ℕ → ι} (hc : IsFaceCycle face dim C k b t) (hcC₀ : ∀ i, (face (b i) ∩ C₀).Nonempty)
    (g : ι) : ∃ v, IsOnCycle b t g → dim v = 0 ∧ face v ⊆ C₀ ∧ face v ⊂ face g := by
  by_cases hg : IsOnCycle b t g
  · obtain ⟨x, hx⟩ : (face g ∩ C₀).Nonempty := by
      rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [hcC₀ i, (hcC₀ i).mono (inter_subset_inter_right (hc.wall_left i).subset)]
    obtain ⟨v, hv⟩ := hdown g {x} (singleton_subset_iff.2 (mem_inter.1 hx).1)
      (singleton_nonempty x)
    have hv0 : dim v = 0 := by
      have := hcard v
      rw [hv, card_singleton] at this
      omega
    refine ⟨v, fun _ => ⟨hv0, hv ▸ singleton_subset_iff.2 (mem_inter.1 hx).2,
      ssubset_of_dim_lt hcard (hv ▸ singleton_subset_iff.2 (mem_inter.1 hx).1) ?_⟩⟩
    rcases hc.dim_eq hg with e | e <;> omega
  · exact ⟨g, fun h => absurd h hg⟩

section Value

variable (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
  (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = dim s + 1)
  (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
  (hcore : ∀ r, face r ⊆ C → dim r ≤ 1)
  (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
  (hend : ∀ v v' e, dim v = 0 → dim v' = 0 → v ≠ v' → dim e = 1 → face v ⊂ face e →
    face v' ⊂ face e → d v e + d v' e = 0)
  (w : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 →
    EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 → Fˣ)
  (hw : ∀ r t t' s : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3,
    face r.first ⊆ C₀ → incidence r t ≠ 0 → incidence t s ≠ 0 →
    incidence r t' ≠ 0 → incidence t' s ≠ 0 → w r t * w t s = w r t' * w t' s)
  (x : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 → F)
  (hx : ∀ S, x S ≠ 0 → S.deg = 3)
  (hcyc : ∀ r : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3,
    r.deg = 2 → face r.first ⊆ C₀ → ∑ S, twist incidence w r S * x S = 0)
include hE hinj hcard hcore hd hend hx hcyc

/-- The value of a complete flag of a chain, with its sign. -/
def signedValue (d : ι → ι → ℤ) (o : ι → ℤ)
    (x : EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3 → F)
        (S : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3))
    (hS : S.deg = 3) : F :=
  (quadSign d o (S.seq hS) : F) * x S

omit [CharZero F] in
open Classical in
/-- The weighted signed values of two fillings of one place are equal. -/
theorem weight_mul_signedValue_eq {i : Fin 4} {S S' R :
    (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} (hS : S.deg = 3)
        (hS' : S'.deg = 3)
    (hR : R.deg = 2) (hRC : face R.first ⊆ C₀) (hi : i = 0 → face (S.seq hS 1) ⊆ C)
    (hagree : ∀ l, l ≠ i → S'.seq hS' l = S.seq hS l) (hRs : R.seq hR = S.seq hS ∘ i.succAbove) :
    (w R S : F) * signedValue d o x S hS = w R S' * signedValue d o x S' hS' := by
  by_cases hne : S = S'
  · subst hne; rfl
  have h₁ := weight_mul_add_eq_zero hE hinj hcard hcore hd w x hx
    hcyc hS hS' hR hRC hi hagree hne hRs
  have h₂ : (quadSign d o (S.seq hS) : F) + quadSign d o (S'.seq hS') = 0 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : F)) (quadSign_add_eq_zero hE hinj hcard hd hend
      (S.isFlagFor_seq hS) (S'.isFlagFor_seq hS') hagree fun e => hne
        (ext_seq hS hS' (funext fun l => if hl : l = i then hl ▸ e.symm
          else (hagree l hl).symm)))
  simp only [signedValue]
  linear_combination (quadSign d o (S.seq hS) : F) * h₁ - (w R S' : F) * x S' * h₂

open Classical in
include hdown hw in
omit [CharZero F] in
/-- Complete flags with the same ends carry one value, read at the flag of their ends. -/
theorem exists_endValue (v T : ι) : ∃ c : F, ∀ f, IsFlagFor (fun r s => face r ⊂ face s) f →
    face (f 0) ⊆ C₀ → f 0 = v → f 3 = T → ∀ (S R r :
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hS : S.deg = 3),
      S.seq hS = f → R.deg = 2 → r.deg = 1 → r.first = f 0 → r.last = f 3 →
      incidence r R ≠ 0 → incidence R S ≠ 0 →
        (w r R : F) * w R S * signedValue d o x S hS = c := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  let Val : (Fin 4 → ι) → F → Prop := fun f c => ∀ (S R r :
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hS : S.deg = 3),
    S.seq hS = f → R.deg = 2 → r.deg = 1 → r.first = f 0 → r.last = f 3 →
    incidence r R ≠ 0 → incidence R S ≠ 0 → (w r R : F) * w R S * signedValue d o x S hS = c
  by_cases hex : ∃ f : Fin 4 → ι, IsFlagFor (fun r s => face r ⊂ face s) f ∧
      face (f 0) ⊆ C₀ ∧ f 0 = v ∧ f 3 = T
  swap
  · exact ⟨0, fun f h₁ h₂ h₃ h₄ => absurd ⟨f, h₁, h₂, h₃, h₄⟩ hex⟩
  obtain ⟨g, hg, hgC, rfl, rfl⟩ := hex
  have hquad : ∀ {f : Fin 4 → ι}, IsFlagFor (fun r s => face r ⊂ face s) f →
      ∀ (j : Fin 4), j ≠ 0 → j ≠ 3 → ∃ S R r : (EndingFlag (fun r s => face r ⊂ face s)
          (fun s => ¬face s ⊆ C) 3), ∃ (hS : S.deg = 3) (hR : R.deg = 2),
        S.seq hS = f ∧ R.seq hR = f ∘ j.succAbove ∧ r.deg = 1 ∧ r.first = f 0 ∧
        r.last = f 3 ∧ incidence r R ≠ 0 ∧ incidence R S ≠ 0 := by
    intro f hf j hj0 hj3
    have hmono := isFlagFor_iff_liftFun.1 hf
    have h3 : ¬face (f 3) ⊆ C := not_subset_of_dim hcore (by rw [dim_eq_of_quad hE hf]; decide)
    obtain ⟨S, hS, hSf⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 3) le_rfl hf h3
    have hlast : j.succAbove (Fin.last 2) = 3 := by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals decide
    obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := f ∘ j.succAbove)
      (isFlagFor_iff_liftFun.2 fun a b hab => hmono _ _ (Fin.strictMono_succAbove j hab))
      (by rw [Function.comp_apply, hlast]; exact h3)
    obtain ⟨r, hr, hr₀, hr₁⟩ := exists_pair_flag (hmono 0 3 (by decide)) h3
    refine ⟨S, R, r, hS, hR, hSf, hRs, hr, hr₀, hr₁,
      incidence_ne_zero_of_ends hr hR ?_ ?_,
      incidence_ne_zero (incidence_eq_neg_one_pow hirr hR hS j (by rw [hRs, hSf]))⟩
    · rw [hr₀, ← R.seq_zero hR, hRs, Function.comp_apply, Fin.succAbove_ne_zero_zero hj0]
    · rw [hr₁, ← R.seq_last hR, hRs, Function.comp_apply, hlast]
  -- the value does not depend on the middle flag
  have hone : ∀ {S R R' r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
      (hS : S.deg = 3), face r.first ⊆ C₀ → r.deg = 1 →
      r'.deg = 1 → r.first = r'.first → r.last = r'.last → incidence r R ≠ 0 →
      incidence R S ≠ 0 → incidence r' R' ≠ 0 → incidence R' S ≠ 0 →
      (w r R : F) * w R S * signedValue d o x S hS = w r' R' * w R' S * signedValue d o x S hS := by
    intro S R R' r r' hS hrC hr hr' h₀ h₁ a₁ a₂ a₃ a₄
    obtain rfl := eq_of_pair hr hr' h₀ h₁
    have := congrArg Units.val (hw r R R' S hrC a₁ a₂ a₃ a₄)
    rw [Units.val_mul, Units.val_mul] at this
    rw [this]
  obtain ⟨S₁, R₁, r₁, hS₁, hR₁, hS₁g, -, hr₁, hr₁₀, hr₁₃, a₁, a₂⟩ :=
    hquad hg 1 (by decide) (by decide)
  refine ⟨(w r₁ R₁ : F) * w R₁ S₁ * signedValue d o x S₁ hS₁, fun f hf _ h0 h3 => ?_⟩
  refine of_inner_moves (Z := fun f => f 0 = g 0 → f 3 = g 3 →
    Val f ((w r₁ R₁ : F) * w R₁ S₁ * signedValue d o x S₁ hS₁)) hE hcard hdown
    (fun j hj g' f' hg' hf' hgf hZ hf0 hf3 => ?_) hg hf h0.symm h3.symm
    (fun _ _ S R r hS hSg _ hr hr0 hr3 b₁ b₂ => ?_) h0 h3
  · intro S R r hS hSf _ hr hr0 hr3 b₁ b₂
    have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hj3 : j ≠ 3 := by rcases hj with rfl | rfl <;> decide
    obtain ⟨S', R', r', hS', hR', hS'g, hR's, hr', hr'0, hr'3, c₁, c₂⟩ :=
      hquad hg' j hj0 hj3
    have e0 : g' 0 = f' 0 := hgf 0 hj0.symm
    have e3 : g' 3 = f' 3 := hgf 3 hj3.symm
    have hR'S : R'.seq hR' = S.seq hS ∘ j.succAbove := by
      rw [hR's, hSf]
      exact funext fun a => hgf _ (Fin.succAbove_ne j a)
    have hR'C : face R'.first ⊆ C₀ := by
      rw [← R'.seq_zero hR', hR's, Function.comp_apply, Fin.succAbove_ne_zero_zero hj0, e0,
        hf0]
      exact hgC
    rw [hone hS (by rw [hr0, hf0]; exact hgC) hr hr' (hr0.trans (e0 ▸ hr'0.symm))
      (hr3.trans (e3 ▸ hr'3.symm)) b₁ b₂ c₁
      (incidence_ne_zero (incidence_eq_neg_one_pow hirr hR' hS j hR'S)), mul_assoc,
      weight_mul_signedValue_eq hE hinj hcard hcore hd hend w x hx hcyc hS hS' hR' hR'C
        (fun h => absurd h hj0)
        (fun l hl => by rw [hS'g, hSf]; exact hgf l hl) hR'S, ← mul_assoc]
    exact hZ (e0.trans hf0) (e3.trans hf3) S' R' r' hS' hS'g hR' hr' hr'0 hr'3 c₁ c₂
  · obtain rfl := ext_seq hS hS₁ (hSg.trans hS₁g.symm)
    exact hone hS (by rw [hr0]; exact hgC) hr hr₁ (hr0.trans hr₁₀.symm) (hr3.trans hr₁₃.symm)
      b₁ b₂ a₁ a₂

open Classical in
include hdown hw in
omit [CharZero F] in
/-- The value of complete flags with given ends is one over the vertices of the component in a
tetrahedron. -/
theorem endValue_eq_of_vertices (hC₀ : C₀ ⊆ C)
    (hw₁ : ∀ r s, face r.first ⊆ C₀ → incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1)
    (K : ι → ι → F) (hK : ∀ v T f, IsFlagFor (fun r s => face r ⊂ face s) f →
      face (f 0) ⊆ C₀ → f 0 = v → f 3 = T → ∀ (S R r :
          (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hS : S.deg = 3),
        S.seq hS = f → R.deg = 2 → r.deg = 1 → r.first = f 0 → r.last = f 3 →
        incidence r R ≠ 0 → incidence R S ≠ 0 →
          (w r R : F) * w R S * signedValue d o x S hS = K v T)
    {v v' T : ι} (hv : dim v = 0) (hv' : dim v' = 0) (hvC : face v ⊆ C₀) (hv'C : face v' ⊆ C₀)
    (hT : dim T = 3) (hvT : face v ⊂ face T) (hv'T : face v' ⊂ face T) : K v T = K v' T := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  by_cases hvv : v = v'
  · rw [hvv]
  have hu : face v ∪ face v' ⊆ face T := union_subset hvT.subset hv'T.subset
  obtain ⟨e, he⟩ := hdown T _ hu ((card_pos.1 (by rw [hcard]; omega)).mono subset_union_left)
  have heC : face e ⊆ C := he ▸ union_subset (hvC.trans hC₀) (hv'C.trans hC₀)
  have hve : face v ⊂ face e := (he ▸ subset_union_left).ssubset_of_ne fun e' => hvv <|
    hinj (eq_of_subset_of_card_le (by rw [e', he]; exact subset_union_right)
      (by rw [hcard, hcard, hv, hv'])).symm
  have he1 : dim e = 1 := le_antisymm (hcore e heC) (by have := hE.deg_lt hve; omega)
  have hv'e : face v' ⊂ face e := ssubset_of_dim_lt hcard (he ▸ subset_union_right) (by omega)
  have heC₀ : face e ⊆ C₀ := he ▸ union_subset hvC hv'C
  obtain ⟨A, heA, hAT, hA⟩ := exists_subsuperset_card_eq (he ▸ hu : face e ⊆ face T)
    (show (face e).card ≤ 3 by rw [hcard]; omega) (show 3 ≤ (face T).card by rw [hcard]; omega)
  obtain ⟨c, hc'⟩ := hdown T A hAT (card_pos.1 (by omega))
  have hcd : dim c = 2 := by
    have := hcard c
    rw [hc', hA] at this
    omega
  have hTC : ¬face T ⊆ C := not_subset_of_dim hcore (by omega)
  have hec : face e ⊂ face c := ssubset_of_dim_lt hcard (hc' ▸ heA) (by omega)
  have hcT : face c ⊂ face T := ssubset_of_dim_lt hcard (hc' ▸ hAT) (by omega)
  have hq : ∀ {u}, face u ⊂ face e →
      IsFlagFor (fun r s => face r ⊂ face s) ![u, e, c, T] := fun hu j => by
    fin_cases j
    exacts [hu, hec, hcT]
  obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![e, c, T])
    (fun j => by fin_cases j; exacts [hec, hcT]) hTC
  obtain ⟨re, hre, hre₀, hre₁⟩ := exists_pair_flag (hec.trans hcT) hTC
  have hreR : incidence re R ≠ 0 := incidence_ne_zero_of_ends hre hR
    (by rw [hre₀, ← R.seq_zero hR, hRs]; rfl) (by rw [hre₁, ← R.seq_last hR, hRs]; rfl)
  have key : ∀ {u}, face u ⊂ face e → face u ⊆ C₀ → ∀ S :
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀ hS : S.deg = 3,
      S.seq hS = ![u, e, c, T] → K u T = (w re R : F) * w R S * signedValue d o x S hS := by
    intro u hue huC S hS hSs
    obtain ⟨R', hR', hR's⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![u, e, T])
      (fun j => by fin_cases j; exacts [hue, hec.trans hcT]) hTC
    obtain ⟨ru, hru, hru₀, hru₁⟩ := exists_pair_flag (hue.trans (hec.trans hcT)) hTC
    have a₁ : incidence ru R' ≠ 0 := incidence_ne_zero_of_ends hru hR'
      (by rw [hru₀, ← R'.seq_zero hR', hR's]; rfl) (by rw [hru₁, ← R'.seq_last hR', hR's]; rfl)
    have a₂ : incidence R' S ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hR' hS 2
      (by rw [hR's, hSs]; funext l; fin_cases l <;> rfl))
    have a₃ : incidence R S ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hR hS 0
      (by rw [hRs, hSs]; funext l; fin_cases l <;> rfl))
    have a₄ : incidence re R' ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hre hR' 0
      (by rw [first_last_of_pair hre, hre₀, hre₁, hR's]; funext l; fin_cases l <;> rfl))
    have w₁ : w ru R' = 1 := hw₁ _ _ (hru₀ ▸ huC) a₁
      (restFaces_eq_of_prefix hru hR' hR's (huC.trans hC₀) heC (hru₀ ▸ huC.trans hC₀) hru₁)
    have w₂ : w re R' = 1 := hw₁ _ _ (hre₀ ▸ heC₀) a₄
      (restFaces_eq_of_prefix hre hR' hR's (huC.trans hC₀) heC (hre₀ ▸ heC) hre₁)
    rw [← hK u T _ (hq hue) huC rfl rfl S R' ru hS hSs hR' hru hru₀ hru₁ a₁ a₂]
    have := congrArg Units.val (hw re R R' S (hre₀ ▸ heC₀) hreR a₃ a₄ a₂)
    simp only [Units.val_mul, w₁, w₂, Units.val_one, one_mul] at this ⊢
    rw [this]
  obtain ⟨S, hS, hSs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 3) le_rfl (hq hve) hTC
  obtain ⟨S', hS', hS's⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 3) le_rfl (hq hv'e) hTC
  rw [key hve hvC S hS hSs, key hv'e hv'C S' hS' hS's, mul_assoc, mul_assoc,
    weight_mul_signedValue_eq hE hinj hcard hcore hd hend w x hx hcyc (i := 0) hS hS' hR
      (by rw [← R.seq_zero hR, hRs]; exact heC₀)
      (fun _ => by rw [hSs]; exact heC) (fun l hl => ?_)
      (by rw [hRs, hSs]; funext l; fin_cases l <;> rfl)]
  rw [hS's, hSs]
  fin_cases l
  exacts [absurd rfl hl, rfl, rfl, rfl]

open Classical in
include hdown hw in
/-- A cycle of complete flags vanishes when the products of the ratios along a chain differ. -/
theorem eq_zero_of_top_cycle_of_chain (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hx₀ : ∀ S, x S ≠ 0 → face S.first ⊆ C₀)
    (hw₁ : ∀ r s, face r.first ⊆ C₀ → incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1)
    (hconn : ∀ v v', dim v = 0 → face v ⊆ C₀ → dim v' = 0 → face v' ⊆ C₀ →
      Relation.ReflTransGen (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) v v')
    {k : ℕ} {b t : ℕ → ι} (hc : IsFaceCycle face dim C k b t)
    (hcC₀ : ∀ i, (face (b i) ∩ C₀).Nonempty) (ρ ρ' : ℕ → Fˣ)
    (hρ : ∀ i < k, ∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀
        hs : s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
      incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
        (s.last = t i → r'.last = t i → ρ i * w r s = w r' s) ∧
        (s.last = t (i + 1) → r'.last = t (i + 1) → ρ' i * w r s = w r' s))
    (hne : ∏ i ∈ range k, ρ i ≠ ∏ i ∈ range k, ρ' i) : x = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have hk : 0 < k := by linarith [hc.two_le]
  have hoff : ∀ g, IsOnCycle b t g → ¬face g ⊆ C := fun g hg h => by
    have := hcore g h
    rcases hc.dim_eq hg with e | e <;> omega
  choose vert hvert using exists_vertex hcard hdown hc hcC₀
  choose K hK using exists_endValue hE hinj hcard hdown hcore hd hend w hw x hx hcyc
  -- across a wall the value changes by the ratio
  let Φ : ι → F := fun T => K (vert T) T
  have hstep : ∀ i < k, ((ρ i)⁻¹ : Fˣ) * Φ (t i) = ((ρ' i)⁻¹ : Fˣ) * Φ (t (i + 1)) := by
    intro i hi
    obtain ⟨hv, hvC, hvb⟩ := hvert (b i) (.inl ⟨i, rfl⟩)
    set v := vert (b i)
    have hb2 := hc.dim_wall i
    obtain ⟨A, hvA, hAb, hA⟩ := exists_subsuperset_card_eq hvb.subset
      (show (face v).card ≤ 2 by rw [hcard]; omega)
      (show 2 ≤ (face (b i)).card by rw [hcard]; omega)
    obtain ⟨a, ha⟩ := hdown (b i) A hAb (card_pos.1 (by omega))
    have ha1 : dim a = 1 := by
      have := hcard a
      rw [ha, hA] at this
      omega
    have hva : face v ⊂ face a := ssubset_of_dim_lt hcard (ha ▸ hvA) (by omega)
    have hab : face a ⊂ face (b i) := ssubset_of_dim_lt hcard (ha ▸ hAb) (by omega)
    have hbC := hoff _ (.inl ⟨i, rfl⟩)
    obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![v, a, b i])
      (fun j => by fin_cases j; exacts [hva, hab]) hbC
    obtain ⟨rb, hrb, hrb₀, hrb₁⟩ := exists_pair_flag hvb hbC
    have hrbR : incidence rb R ≠ 0 := incidence_ne_zero_of_ends hrb hR
      (by rw [hrb₀, ← R.seq_zero hR, hRs]; rfl) (by rw [hrb₁, ← R.seq_last hR, hRs]; rfl)
    have key : ∀ {T : ι} (ν : Fˣ), dim T = 3 → IsOnCycle b t T → face (b i) ⊂ face T →
        (∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀ hs :
            s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
          incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
          s.last = T → r'.last = T → ν * w r s = w r' s) →
        ∀ S : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀ hS : S.deg = 3,
            S.seq hS = ![v, a, b i, T] →
          (ν⁻¹ : Fˣ) * Φ T = (w rb R : F) * w R S * signedValue d o x S hS := by
      intro T ν hT hTc hbT hν S hS hSs
      obtain ⟨R', hR', hR's⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
        (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![v, b i, T])
        (fun j => by fin_cases j; exacts [hvb, hbT]) (hoff T hTc)
      obtain ⟨rt, hrt, hrt₀, hrt₁⟩ := exists_pair_flag (hvb.trans hbT) (hoff T hTc)
      have a₁ : incidence rt R' ≠ 0 := incidence_ne_zero_of_ends hrt hR'
        (by rw [hrt₀, ← R'.seq_zero hR', hR's]; rfl) (by rw [hrt₁, ← R'.seq_last hR', hR's]; rfl)
      have a₂ : incidence R' S ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hR' hS 1
        (by rw [hR's, hSs]; funext l; fin_cases l <;> rfl))
      have a₃ : incidence R S ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hR hS 3
        (by rw [hRs, hSs]; funext l; fin_cases l <;> rfl))
      have a₄ : incidence rb R' ≠ 0 := incidence_ne_zero (incidence_eq_neg_one_pow hirr hrb hR' 2
        (by rw [first_last_of_pair hrb, hrb₀, hrb₁, hR's]; funext l; fin_cases l <;> rfl))
      have hR'₀ : R'.first = v := by rw [← R'.seq_zero hR', hR's]; rfl
      have hν' := hν R' rb rt hR' (hR'₀ ▸ hvC.trans hC₀) (by rw [hR's]; rfl) a₄ a₁ hrb₁
        (hrt₀.trans hR'₀.symm) (by rw [← R'.seq_last hR', hR's]; rfl) hrt₁
      obtain ⟨hvT0, hvTC, hvTT⟩ := hvert T hTc
      have hval' := hK v T _ (fun j => by fin_cases j; exacts [hva, hab, hbT]) hvC
        rfl rfl S R' rt hS hSs hR' hrt hrt₀ hrt₁ a₁ a₂
      show ((ν⁻¹ : Fˣ) : F) * K (vert T) T = _
      rw [endValue_eq_of_vertices hE hinj hcard hdown hcore hd hend w hw x hx hcyc
          hC₀ hw₁ K hK hvT0 hv hvTC hvC hT hvTT (hvb.trans hbT), ← hval', ← hν', Units.val_mul,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
      have := congrArg Units.val (hw rb R R' S (hrb₀ ▸ hvC) hrbR a₃ a₄ a₂)
      simp only [Units.val_mul] at this
      rw [this]
    have hquad : ∀ {T}, IsOnCycle b t T → face (b i) ⊂ face T →
        ∃ S : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∃ hS : S.deg = 3,
            S.seq hS = ![v, a, b i, T] := fun hTc hbT =>
      exists_seq_eq le_rfl (fun j => by fin_cases j; exacts [hva, hab, hbT]) (hoff _ hTc)
    obtain ⟨S, hS, hSs⟩ := hquad (.inr ⟨i, rfl⟩) (hc.wall_left i)
    obtain ⟨S', hS', hS's⟩ := hquad (.inr ⟨i + 1, rfl⟩) (hc.wall_right i)
    rw [key (ρ i) (hc.dim_tet i) (.inr ⟨i, rfl⟩) (hc.wall_left i)
        (fun s r r' hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
          (hρ i hi s r r' hs h₁ h₂ h₃ h₄ h₅ h₆).1 h₇ h₈) S hS hSs,
      key (ρ' i) (hc.dim_tet _) (.inr ⟨i + 1, rfl⟩) (hc.wall_right i)
        (fun s r r' hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
          (hρ i hi s r r' hs h₁ h₂ h₃ h₄ h₅ h₆).2 h₇ h₈) S' hS' hS's, mul_assoc, mul_assoc,
      weight_mul_signedValue_eq hE hinj hcard hcore hd hend w x hx hcyc (i := 3) hS hS' hR
        (by rw [← R.seq_zero hR, hRs]; exact hvC)
        (fun h => absurd h (by decide)) (fun l hl => ?_)
        (by rw [hRs, hSs]; funext l; fin_cases l <;> rfl)]
    rw [hS's, hSs]
    fin_cases l
    exacts [rfl, rfl, rfl, absurd rfl hl]
  have hne' : ∏ i ∈ range k, (ρ i)⁻¹ ≠ ∏ i ∈ range k, (ρ' i)⁻¹ := by
    rw [prod_inv_distrib, prod_inv_distrib]
    exact fun e => hne (inv_injective e)
  obtain ⟨-, hz⟩ := eq_zero_of_zigzag hk (fun i => ((ρ (i % k))⁻¹ : Fˣ) * Φ (t i))
    (fun i => Φ (t i)) (fun i => by simp only [Nat.add_mod_right, hc.periodic_tet i])
    (fun i => by simp only [hc.periodic_tet i]) (fun i => (ρ i)⁻¹) (fun i => (ρ' i)⁻¹)
    (fun i hi => by simp only [Nat.mod_eq_of_lt hi])
    (fun i hi => by simp only [Nat.mod_eq_of_lt hi]; exact hstep i hi) hne'
  -- so one complete flag carries zero, and then all
  obtain ⟨hv, hvC, hvt⟩ := hvert (t 0) (.inr ⟨0, rfl⟩)
  obtain ⟨A, hvA, hAt, hA⟩ := exists_subsuperset_card_eq hvt.subset
    (show (face (vert (t 0))).card ≤ 3 by rw [hcard]; omega)
    (show 3 ≤ (face (t 0)).card by rw [hcard, hc.dim_tet]; omega)
  obtain ⟨c, hc'⟩ := hdown (t 0) A hAt (card_pos.1 (by omega))
  have hcd : dim c = 2 := by
    have := hcard c
    rw [hc', hA] at this
    omega
  obtain ⟨A', hvA', hA'c, hA'⟩ := exists_subsuperset_card_eq
    (hc' ▸ hvA : face (vert (t 0)) ⊆ face c)
    (show (face (vert (t 0))).card ≤ 2 by rw [hcard]; omega)
    (show 2 ≤ (face c).card by rw [hcard]; omega)
  obtain ⟨a, ha⟩ := hdown c A' hA'c (card_pos.1 (by omega))
  have had : dim a = 1 := by
    have := hcard a
    rw [ha, hA'] at this
    omega
  have hq : IsFlagFor (fun r s => face r ⊂ face s) ![vert (t 0), a, c, t 0] := fun j => by
    fin_cases j
    exacts [ssubset_of_dim_lt hcard (ha ▸ hvA') (by simp; omega),
      ssubset_of_dim_lt hcard (ha ▸ hA'c) (by simp; omega),
      ssubset_of_dim_lt hcard (hc' ▸ hAt) (by simp [hc.dim_tet]; omega)]
  obtain ⟨S, hS, hSs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 3) le_rfl hq (hoff _ (.inr ⟨0, rfl⟩))
  obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![vert (t 0), c, t 0])
    (fun j => by
      fin_cases j
      exacts [ssubset_of_dim_lt hcard (hc' ▸ hvA) (by simp; omega),
        ssubset_of_dim_lt hcard (hc' ▸ hAt) (by simp [hc.dim_tet]; omega)])
    (hoff _ (.inr ⟨0, rfl⟩))
  obtain ⟨r, hr, hr₀, hr₁⟩ := exists_pair_flag hvt (hoff _ (.inr ⟨0, rfl⟩))
  have hval0 := hK _ _ _ hq hvC rfl rfl S R r hS hSs hR hr hr₀ hr₁
    (incidence_ne_zero_of_ends hr hR (by rw [hr₀, ← R.seq_zero hR, hRs]; rfl)
      (by rw [hr₁, ← R.seq_last hR, hRs]; rfl))
    (incidence_ne_zero (incidence_eq_neg_one_pow hirr hR hS 1
      (by rw [hRs, hSs]; funext l; fin_cases l <;> rfl)))
  replace hval0 := hval0.trans (hz 0)
  have hsign : (quadSign d o (S.seq hS) : F) ≠ 0 := by
    have hm : ∀ l : Fin 3, d (S.seq hS l.castSucc) (S.seq hS l.succ) ≠ 0 := fun l =>
      hd _ _ (S.isFlagFor_seq hS l).subset (by
        rw [dim_eq_of_quad hE (S.isFlagFor_seq hS), dim_eq_of_quad hE (S.isFlagFor_seq hS)]
        simp)
    simp only [quadSign, ne_eq, Int.cast_eq_zero, mul_eq_zero, not_or]
    exact ⟨⟨⟨hm 0, hm 1⟩, hm 2⟩,
      (hE.isUnit_top (dim_eq_of_quad hE (S.isFlagFor_seq hS) 3)).ne_zero⟩
  have hS₀ : S.first = vert (t 0) := by rw [← S.seq_zero hS, hSs]; rfl
  have hx0 := eq_zero_of_top_cycle hE hinj hcard hdown hcore hclosed hd w x
    (fun S h => ⟨hx S h, hx₀ S h⟩) hcyc hS (hS₀ ▸ hvC) (by simpa [signedValue, hsign] using hval0)
    (fun u hu huC => hS₀ ▸ hconn _ u hv hvC hu huC)
  exact hx0

end Value

omit [CharZero F] in
open Classical in
/-- A flat function vanishes when the products of the ratios along a chain differ. -/
theorem eq_zero_of_flat_of_chain (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    (hcore : ∀ r, face r ⊆ C → dim r ≤ 1) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hconn : ∀ v v', dim v = 0 → face v ⊆ C₀ → dim v' = 0 → face v' ⊆ C₀ →
      Relation.ReflTransGen (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) v v')
    (w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ)
    (hw₁ : ∀ r s, face r.first ⊆ C₀ → incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1)
    {k : ℕ} {b t : ℕ → ι} (hc : IsFaceCycle face dim C k b t)
    (hcC₀ : ∀ i, (face (b i) ∩ C₀).Nonempty) (ρ ρ' : ℕ → Fˣ)
    (hρ : ∀ i < k, ∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀
        hs : s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
      incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
        (s.last = t i → r'.last = t i → ρ i * w r s = w r' s) ∧
        (s.last = t (i + 1) → r'.last = t (i + 1) → ρ' i * w r s = w r' s))
    (hne : ∏ i ∈ range k, ρ i ≠ ∏ i ∈ range k, ρ' i)
        (φ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F)
    (hψ : ∀ f, φ f ≠ 0 → f.deg = 1 ∧ face f.first ⊆ C₀)
    (hflat : ∀ s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), s.deg = 2 →
        face s.first ⊆ C₀ →
      ∑ x, φ x * twist incidence w x s = 0) : φ = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  have hoff : ∀ g, IsOnCycle b t g → ¬face g ⊆ C := fun g hg h => by
    have := hcore g h
    rcases hc.dim_eq hg with e | e <;> omega
  choose vert hvert using exists_vertex hcard hdown hc hcC₀
  have hψC : ∀ f, φ f ≠ 0 → f.deg = 1 ∧ face f.first ⊆ C := fun f hf =>
    ⟨(hψ f hf).1, (hψ f hf).2.trans hC₀⟩
  have hmeet : ∀ g, IsOnCycle b t g → (face g ∩ C₀).Nonempty := by
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hcC₀ i, (hcC₀ i).mono (inter_subset_inter_right (hc.wall_left i).subset)]
  have hpre : ∀ g, ∃ f, IsOnCycle b t g → face f = face g ∩ C := fun g => by
    by_cases hg : IsOnCycle b t g
    · obtain ⟨f, hf⟩ := hdown g _ inter_subset_left
        ((hmeet g hg).mono (inter_subset_inter_left hC₀))
      exact ⟨f, fun _ => hf⟩
    · exact ⟨g, fun h => absurd h hg⟩
  choose pre hpre using hpre
  have hpre' : ∀ g, IsOnCycle b t g → face (pre g) ⊆ C ∧ face (pre g) ⊂ face g := fun g hg =>
    ⟨hpre g hg ▸ inter_subset_right, (hpre g hg ▸ inter_subset_left).ssubset_of_ne fun e =>
      hoff g hg (e ▸ hpre g hg ▸ inter_subset_right)⟩
  have hpre₀ : ∀ g, IsOnCycle b t g → face (pre g) ⊆ C₀ := fun g hg => by
    obtain ⟨z, hz⟩ := hmeet g hg
    exact hclosed _ (hpre' g hg).1 ⟨z, mem_inter.2 ⟨hpre g hg ▸ mem_inter.2
      ⟨(mem_inter.1 hz).1, hC₀ (mem_inter.1 hz).2⟩, (mem_inter.1 hz).2⟩⟩
  have hconst : ∀ (r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)),
      r.deg = 1 → r'.deg = 1 → face r.first ⊆ C₀ →
      IsOnCycle b t r.last → r'.first = pre r.last → r'.last = r.last →
      φ r = φ r' := by
    intro r r' hr hr' hrC hg h₁ h₂
    by_cases hf : r.first = pre r.last
    · rw [eq_of_pair hr hr' (hf.trans h₁.symm) h₂.symm]
    have hrl : face r.first ⊂ face r.last := by
      have := (r.isFlagFor_seq hr) 0
      rwa [show Fin.castSucc (0 : Fin 1) = 0 from rfl,
        show (Fin.succ (0 : Fin 1)) = Fin.last 1 from rfl, r.seq_zero, r.seq_last] at this
    have hfp : face r.first ⊂ face (pre r.last) :=
      (hpre _ hg ▸ subset_inter hrl.subset (hrC.trans hC₀)).ssubset_of_ne
        fun e => hf (hinj e)
    obtain ⟨s, hs, hseq⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega)
      (f := ![r.first, pre r.last, r.last])
      (fun j => by fin_cases j; exacts [hfp, (hpre' _ hg).2]) (hoff _ hg)
    refine apply_eq_of_prefix hψC hr hr' hs (hrC.trans hC₀) (h₁ ▸ (hpre' _ hg).1) h₂
      (h₁.symm ▸ hf) (by rw [h₁, hseq]) (fun u hu hus hres => hw₁ u s ?_ hus hres)
      (hflat s hs (by rw [← s.seq_zero hs, hseq]; exact hrC))
    rcases hu with rfl | rfl
    exacts [hrC, h₁ ▸ hpre₀ _ hg]
  have hz := eq_zero_on_cycle hcore hc w ρ ρ' hρ hne hψC pre hpre'
    (fun i z hz r r'' hr hr'' e₁ e₁' e₂ e₂' => by
      refine hconst r r'' hr hr'' (e₁ ▸ hpre₀ _ (.inl ⟨i, rfl⟩)) ?_ (e₁'.trans (by rw [e₂]))
        (e₂'.trans e₂.symm)
      exact e₂ ▸ hz.elim (fun e => .inr ⟨i, e⟩) fun e => .inr ⟨i + 1, e⟩)
    (fun s hs ⟨i, h₀, _⟩ => hflat s hs (h₀ ▸ hpre₀ _ (.inl ⟨i, rfl⟩)))
  obtain ⟨hv, hvC, hvt⟩ := hvert (t 0) (.inr ⟨0, rfl⟩)
  have hφ0 := eq_zero_of_flat hE hinj hcard hdown hcore hclosed hC₀ w φ hψ hflat hv hvC
    (hc.dim_tet 0) hvt (fun r hr hr₀ hr₁ => by
      have ht : IsOnCycle b t r.last := hr₁ ▸ .inr ⟨0, rfl⟩
      obtain ⟨r', hr', hr'₀, hr'₁⟩ := exists_pair_flag (hpre' _ ht).2 (hoff _ ht)
      rw [hconst r r' hr hr' (hr₀ ▸ hvC) ht hr'₀ hr'₁]
      exact hz r' hr' (by rw [hr'₀, hr'₁]) (hr'₁ ▸ ht))
    (fun u hu huC => hconn _ u hv hvC hu huC)
  exact hφ0

open Classical in
/-- The twisted flags from a component of the core to the faces off it are acyclic when the
products of the ratios along one chain at the component differ. -/
theorem isAcyclic_middle_of_cycle (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    (hcore : ∀ r, face r ⊆ C → dim r ≤ 1) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
    (hend : ∀ v v' e, dim v = 0 → dim v' = 0 → v ≠ v' → dim e = 1 → face v ⊂ face e →
      face v' ⊂ face e → d v e + d v' e = 0)
    (htwo : ∀ v, dim v = 0 → face v ⊆ C₀ →
      (univ.filter fun e => face v ⊂ face e ∧ face e ⊆ C).card = 2)
    (hconn : ∀ v v', dim v = 0 → face v ⊆ C₀ → dim v' = 0 → face v' ⊆ C₀ →
      Relation.ReflTransGen (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) v v')
    (w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ)
    (hw : ∀ r t t' s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
        r.first ⊆ C₀ → incidence r t ≠ 0 → incidence t s ≠ 0 →
      incidence r t' ≠ 0 → incidence t' s ≠ 0 → w r t * w t s = w r t' * w t' s)
    (hw₁ : ∀ r s, face r.first ⊆ C₀ → incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1)
    {k : ℕ} {b t : ℕ → ι} (hc : IsFaceCycle face dim C k b t)
    (hcC₀ : ∀ i, (face (b i) ∩ C₀).Nonempty) (ρ ρ' : ℕ → Fˣ)
    (hρ : ∀ i < k, ∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∀
        hs : s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
      incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
        (s.last = t i → r'.last = t i → ρ i * w r s = w r' s) ∧
        (s.last = t (i + 1) → r'.last = t (i + 1) → ρ' i * w r s = w r' s))
    (hne : ∏ i ∈ range k, ρ i ≠ ∏ i ∈ range k, ρ' i)
    (h : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
        3) // face s.first ⊆ C₀} => s.1.deg)
      fun r s => twist incidence w r.1 s.1) : (ofFaces _ _ h).IsAcyclic := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  let σ := {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // face s.first
      ⊆ C₀}
  let ext : (σ → F) → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → F := fun
      φ f => if hf : face f.first ⊆ C₀ then φ ⟨f, hf⟩ else 0
  have hsum : ∀ (φ : σ → F) (G : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)
      → F), ∑ f, ext φ f * G f = ∑ r : σ, φ r * G r.1 :=
    fun φ G => by
      refine Eq.trans (sum_filter_of_ne (p := fun f :
          (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) => face f.first ⊆ C₀)
        fun f _ hne => of_not_not fun hn => hne (by simp [ext, hn])).symm ?_
      rw [Finset.sum_subtype (p := fun f : (EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3) => face f.first ⊆ C₀) _ (fun f => by simp)]
      exact sum_congr rfl fun r _ => by simp [ext, r.2]
  have hval : ∀ (φ : σ → F) (r : σ), ext φ r.1 = φ r := fun φ r => dif_pos r.2
  have hsupp : ∀ (φ : σ → F) {f}, ext φ f ≠ 0 → ∃ hf, φ ⟨f, hf⟩ ≠ 0 := fun φ {f} hne => by
    by_cases hf : face f.first ⊆ C₀
    · exact ⟨hf, by simpa [ext, hf] using hne⟩
    · exact absurd (dif_neg hf) hne
  refine BasedChainComplex.isAcyclic_ofFaces_of_three_degrees h 1
    (fun s => ⟨one_le_deg (C := C) (s.2.trans hC₀), s.1.deg_le⟩) (fun x hx hrow => ?_)
    (fun φ hφ hcol => ?_) ?_
  · have hx0 := eq_zero_of_top_cycle_of_chain hE hinj hcard hdown hcore hd hend w hw (ext x)
      (fun S hS => by
        obtain ⟨_, hne⟩ := hsupp x hS
        exact hx _ hne) (fun r hr hrC => by
        have h' := hrow ⟨r, hrC⟩ hr
        rw [sum_congr rfl fun S _ => mul_comm (twist incidence w r S) (ext x S), hsum]
        exact (sum_congr rfl fun S _ => mul_comm _ _).trans h')
      hC₀ hclosed (fun S hS => (hsupp x hS).1) hw₁ hconn hc hcC₀ ρ ρ' hρ hne
    exact funext fun r => (hval x r).symm.trans (congrFun hx0 r.1)
  · have hφ0 := eq_zero_of_flat_of_chain hE hinj hcard hdown hcore hC₀ hclosed hconn w hw₁ hc hcC₀
      ρ ρ' hρ hne (ext φ) (fun f hf => by
        obtain ⟨hf', hne⟩ := hsupp φ hf
        exact ⟨hφ _ hne, hf'⟩) fun s hs hsC => by
        rw [hsum]
        exact hcol ⟨s, hsC⟩ hs
    exact funext fun r => (hval φ r).symm.trans (congrFun hφ0 r.1)
  · rw [← sum_fiberwise univ (fun s : σ => s.1.first) fun s => (-1 : ℤ) ^ s.1.deg]
    refine sum_eq_zero fun r _ => ?_
    by_cases hr : face r ⊆ C₀
    · refine Eq.trans ?_ (sum_middle_eq_zero hE hcore (r := r) (hr.trans hC₀)
        fun h0 => htwo r h0 hr)
      refine sum_bij (fun s _ => s.1) (fun s hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩)
        (fun _ _ _ _ => Subtype.ext) (fun f hf => ?_) fun _ _ => rfl
      exact ⟨⟨f, (mem_filter.1 hf).2.symm ▸ hr⟩, mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hf).2⟩, rfl⟩
    · exact sum_eq_zero fun s hs => absurd ((mem_filter.1 hs).2 ▸ s.2) hr

end Canon.EndingFlag

end
