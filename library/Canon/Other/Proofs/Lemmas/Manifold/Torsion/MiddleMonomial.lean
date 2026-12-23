import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutFamily
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleCycleAcyclic
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SideAcyclic

/-!
# The torsion of the flags about a component of the core is a constant

Crossings with ribbons about a component of the core are integer functions on the incidences of the
flags from it to the faces off it, which add on squares and vanish where the faces off the core
agree. Their change along a step between two faces off the core depends on these faces alone.
When the sum of the changes round every ribbon's chain of faces is detected by a further such
function, the flags twisted by the crossings have up to sign a real constant as torsion wherever
round some chain the sums do not give the exponential one.

## Main definitions

* `Canon.EndingFlag.IsCrossing`, `Canon.EndingFlag.IsStepValue`, `Canon.EndingFlag.windingSum`

## Main results

* `Canon.EndingFlag.IsCrossing.exists_stepValue`
* `Canon.EndingFlag.exists_real_torsion_middle`
* `Canon.EndingFlag.exists_constants_of_components`
-/

noncomputable section

open Finset
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ} {C C₀ : Finset V} {A : Type*} [AddCommGroup A]

/-- A function on incidences adds on the squares from the component and vanishes between flags
from it with the same faces off the core. -/
structure IsCrossing (C₀ : Finset V) (χ : EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3 → EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3 → A) : Prop where
  add : ∀ r t t' s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
      r.first ⊆ C₀ → incidence r t ≠ 0 → incidence t s ≠ 0 →
    incidence r t' ≠ 0 → incidence t' s ≠ 0 → χ r t + χ t s = χ r t' + χ t' s
  eq_zero : ∀ r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
      r.first ⊆ C₀ → incidence r s ≠ 0 →
    restFaces r = restFaces s → χ r s = 0

/-- The change of a crossing along the steps between faces off the core. -/
def IsStepValue (C₀ : Finset V) (χ : EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3 → EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3 → A) (g : ι → ι → A) : Prop :=
  ∀ (s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hs : s.deg = 2),
      face s.first ⊆ C₀ → ¬face (s.seq hs 1) ⊆ C →
    incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = s.seq hs 1 → r'.first = s.first →
    r'.last = s.last → χ r' s - χ r s = g (s.seq hs 1) s.last

/-- The sum of the changes round a chain of faces. -/
def windingSum (g : ι → ι → A) (k : ℕ) (b t : ℕ → ι) : A :=
  ∑ i ∈ range k, (g (b i) (t i) - g (b i) (t (i + 1)))

omit [DecidableEq V] [Fintype ι] in
theorem first_subset_of_incidence {r s : (EndingFlag (fun r s => face r ⊂ face s)
    (fun s => ¬face s ⊆ C) 3)} (h : incidence r s ≠ 0) :
    face s.first ⊆ face r.first :=
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  (first_last_of_incidence h).1.elim (fun e => e ▸ subset_rfl) fun e => e.subset

open Classical in
/-- The change of a crossing along a step does not depend on the prefix. -/
theorem IsCrossing.exists_stepValue (hinj : Function.Injective face)
    (hne : ∀ s, (face s).Nonempty)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    {χ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → A}
          (hχ : IsCrossing C₀ χ) : ∃ g, IsStepValue C₀ χ g := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a h => h.ne rfl
  let χ' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → A := fun r s => if face
        r.first ⊆ C₀ then χ r s else 0
  refine ⟨fun b t => if h : ∃ p : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
      3) × (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) ×
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∃ (hs : p.1.deg = 2),
      p.1.seq hs 1 = b ∧ p.1.last = t ∧ face p.1.first = face b ∩ C ∧ face p.1.first ⊆ C₀ ∧
      (∃ hr : p.2.1.deg = 1, p.2.1.seq hr = ![p.1.first, b]) ∧
      ∃ hr : p.2.2.deg = 1, p.2.2.seq hr = ![p.1.first, t]
    then χ h.choose.2.2 h.choose.1 - χ h.choose.2.1 h.choose.1 else 0, ?_⟩
  intro s r r' hs hsC hbC hrs hr's hrl hr'f hr'l
  set b := s.seq hs 1
  set t := s.last
  have hq := s.isFlagFor_seq hs
  have hfb : face s.first ⊂ face b := by
    have := hq 0
    rwa [show Fin.castSucc (0 : Fin 2) = 0 from rfl, s.seq_zero] at this
  have hbt : face b ⊂ face t := by
    have := hq 1
    rwa [show Fin.castSucc (1 : Fin 2) = 1 from rfl,
      show Fin.succ (1 : Fin 2) = Fin.last 2 from rfl, s.seq_last] at this
  have hseq : s.seq hs = ![s.first, b, t] := by
    funext i
    fin_cases i
    exacts [s.seq_zero hs, rfl, s.seq_last hs]
  have hr : r.deg = 1 := by have := deg_of_incidence hrs; omega
  have hr' : r'.deg = 1 := by have := deg_of_incidence hr's; omega
  have hrf : r.first = s.first := by
    rcases exists_of_incidence hr hs hrs with ⟨j, hj⟩
    have h₀ := congrFun hj 0
    have h₁ := congrFun hj (Fin.last 1)
    rw [r.seq_zero, hseq] at h₀
    rw [r.seq_last, hrl, hseq] at h₁
    fin_cases j
    · exact absurd h₁ (fun e => hbt.ne (congrArg face e))
    · exact h₀
    · exact h₀
  -- the longest prefix
  obtain ⟨B, hB⟩ := hdown b (face b ∩ C) inter_subset_left
    ((hne s.first).mono (subset_inter hfb.subset (hsC.trans hC₀)))
  have hfB : face s.first ⊆ face B := hB ▸ subset_inter hfb.subset (hsC.trans hC₀)
  have hBC : face B ⊆ C := hB ▸ inter_subset_right
  have hB₀ : face B ⊆ C₀ := by
    obtain ⟨x, hx⟩ := hne s.first
    exact hclosed B hBC ⟨x, mem_inter.2 ⟨hfB hx, hsC hx⟩⟩
  have hBb : face B ⊂ face b := (hB ▸ inter_subset_left).ssubset_of_ne fun e => hbC (e ▸ hBC)
  have hpair : ∀ {x}, face B ⊂ face x → ¬face x ⊆ C →
      ∃ (p : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hp : p.deg = 1),
          p.seq hp = ![B, x] := fun {x} h hx =>
    exists_seq_eq (by omega) (fun i => by fin_cases i; exact h) hx
  obtain ⟨S, hS, hSs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
    (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2) (by omega) (f := ![B, b, t])
    (fun i => by fin_cases i <;> assumption) s.mem_last
  obtain ⟨R, hR, hRs⟩ := hpair hBb hbC
  obtain ⟨R', hR', hR's⟩ := hpair (hBb.trans hbt) s.mem_last
  have hSf : S.first = B := by rw [← S.seq_zero hS, hSs]; rfl
  have hSl : S.last = t := by rw [← S.seq_last hS, hSs]; rfl
  have hex : ∃ p : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) ×
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) ×
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), ∃ (hs : p.1.deg = 2),
      p.1.seq hs 1 = b ∧ p.1.last = t ∧ face p.1.first = face b ∩ C ∧ face p.1.first ⊆ C₀ ∧
      (∃ hr : p.2.1.deg = 1, p.2.1.seq hr = ![p.1.first, b]) ∧
      ∃ hr : p.2.2.deg = 1, p.2.2.seq hr = ![p.1.first, t] :=
    ⟨(S, R, R'), hS, by rw [hSs]; rfl, hSl, hSf.symm ▸ hB, hSf.symm ▸ hB₀,
      ⟨hR, hSf.symm ▸ hRs⟩, hR', hSf.symm ▸ hR's⟩
  simp only [dif_pos hex]
  obtain ⟨hS₀, h1, h2, h3, -, ⟨hR₀, h4⟩, hR₀', h5⟩ := hex.choose_spec
  have eB : hex.choose.1.first = B := hinj (h3.trans hB.symm)
  rw [show hex.choose.1 = S from ext_seq hS₀ hS (by
      rw [hSs]; funext i; fin_cases i
      exacts [(seq_zero _ hS₀).trans eB, h1, (seq_last _ hS₀).trans h2]),
    show hex.choose.2.1 = R from ext_seq hR₀ hR (by rw [h4, eB, hRs]),
    show hex.choose.2.2 = R' from ext_seq hR₀' hR' (by rw [h5, eB, hR's])]
  rcases eq_or_ne s.first B with e | e
  · rw [show s = S from ext_seq hs hS (by rw [hseq, hSs, e]),
      show r = R from ext_seq hr hR (by rw [first_last_of_pair hr, hRs, hrf, hrl, e]),
      show r' = R' from ext_seq hr' hR' (by rw [first_last_of_pair hr', hR's, hr'f, hr'l, e])]
  have hfB' : face s.first ⊂ face B := hfB.ssubset_of_ne fun h => e (hinj h)
  have key := fun {x} (hx : x = b ∨ x = t) {u u' : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3)} (hu : ∃ h : u.deg = 1,
      u.seq h = ![s.first, x]) (hu' : ∃ h : u'.deg = 1, u'.seq h = ![B, x]) =>
    facet_value_eq_of_prefix (m := 3) le_rfl (p := fun x => ¬face x ⊆ C₀) (χ := χ')
      (fun r u u' s hrf h₁ h₂ h₃ h₄ => by
        have hrC := not_not.1 hrf
        simp only [χ', if_pos hrC, if_pos ((first_subset_of_incidence h₁).trans hrC),
          if_pos ((first_subset_of_incidence h₃).trans hrC)]
        exact hχ.add r u u' s hrC h₁ h₂ h₃ h₄)
      (fun r s h hrest => by
        simp only [χ']
        split_ifs with hrC
        · refine hχ.eq_zero r s hrC h (Finset.ext fun x => ?_)
          simp only [restFaces, mem_filter]
          refine and_congr_left fun hxC => ⟨mem_image_seq_of_incidence h, fun hx => ?_⟩
          obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          obtain ⟨j, hj⟩ := hrest i fun h' => hxC (h'.trans hC₀)
          exact mem_image.2 ⟨j, mem_univ _, hj⟩
        · rfl)
      (fun r s k hr hs j h => incidence_ne_zero (incidence_eq_neg_one_pow hirr hr hs j h))
      hfB' hBb hbt hx (not_not.2 hsC) (not_not.2 hB₀) hu ⟨hs, hseq⟩ hu' ⟨hS, hSs⟩
  have e₁ := key (.inl rfl) ⟨hr, by rw [first_last_of_pair hr, hrf, hrl]⟩ ⟨hR, hRs⟩
  have e₂ := key (.inr rfl) ⟨hr', by rw [first_last_of_pair hr', hr'f, hr'l]⟩ ⟨hR', hR's⟩
  have hRf : R.first = B := by rw [← R.seq_zero hR, hRs]; rfl
  have hR'f : R'.first = B := by rw [← R'.seq_zero hR', hR's]; rfl
  simp only [χ', if_pos (hrf ▸ hsC : face r.first ⊆ C₀), if_pos (hr'f ▸ hsC : face r'.first ⊆ C₀),
    if_pos (hRf ▸ hB₀ : face R.first ⊆ C₀), if_pos (hR'f ▸ hB₀ : face R'.first ⊆ C₀)] at e₁ e₂
  rw [e₁, e₂]

variable {F : Type*} [Field F]

omit [Fintype ι] in
open Classical in
/-- The weight of a family of crossings on the incidences from the component, one elsewhere. -/
theorem exists_weight_of_crossings {κ : Type*} [Fintype κ]
    {χ : κ → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → ℤ}
    (hχ : ∀ l, IsCrossing C₀ (χ l))
    {ψ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → ℤ}
          (hψ : IsCrossing C₀ ψ) {g : κ → ι → ι → ℤ}
    (hg : ∀ l, IsStepValue C₀ (χ l) (g l)) {g₀ : ι → ι → ℤ} (hg₀ : IsStepValue C₀ ψ g₀)
    (x : Fˣ) (z : κ → Fˣ) :
    ∃ w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ,
      (∀ r s, face r.first ⊆ C₀ → w r s = x ^ ψ r s * ∏ l, z l ^ χ l r s) ∧
      (∀ r t t' s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
          r.first ⊆ C₀ → incidence r t ≠ 0 → incidence t s ≠ 0 →
        incidence r t' ≠ 0 → incidence t' s ≠ 0 → w r t * w t s = w r t' * w t' s) ∧
      (∀ r s, incidence r s ≠ 0 → restFaces r = restFaces s → w r s = 1) ∧
      ∀ (k : ℕ) (b t : ℕ → ι), (∀ i, ¬face (b i) ⊆ C) → (∀ i, face (b i) ∩ C ⊆ C₀) →
        ∃ ρ ρ' : ℕ → Fˣ,
          (∀ i < k, ∀ s r r' : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3),
              ∀ hs : s.deg = 2, face s.first ⊆ C → s.seq hs 1 = b i →
            incidence r s ≠ 0 → incidence r' s ≠ 0 → r.last = b i → r'.first = s.first →
              (s.last = t i → r'.last = t i → ρ i * w r s = w r' s) ∧
              (s.last = t (i + 1) → r'.last = t (i + 1) → ρ' i * w r s = w r' s)) ∧
          (∏ i ∈ range k, ρ i) / ∏ i ∈ range k, ρ' i =
            x ^ windingSum g₀ k b t * ∏ l, z l ^ windingSum (g l) k b t := by
  let v : ℤ → (κ → ℤ) → Fˣ := fun a b => x ^ a * ∏ l, z l ^ b l
  have hv : ∀ a a' b b', v (a + a') (b + b') = v a b * v a' b' := fun a a' b b' => by
    simp only [v, Pi.add_apply, zpow_add, prod_mul_distrib]
    rw [mul_mul_mul_comm]
  have hv₀ : v 0 0 = 1 := by simp [v]
  let w : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
      (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fˣ := fun r s =>
    if face r.first ⊆ C₀ then v (ψ r s) (fun l => χ l r s) else 1
  have hw : ∀ r s, face r.first ⊆ C₀ → w r s = v (ψ r s) (fun l => χ l r s) :=
    fun r s h => if_pos h
  refine ⟨w, hw, fun r t t' s hr h₁ h₂ h₃ h₄ => ?_, fun r s h hrest => ?_,
    fun k b t hbC hb₀ => ?_⟩
  · rw [hw r t hr, hw r t' hr, hw t s ((first_subset_of_incidence h₁).trans hr),
      hw t' s ((first_subset_of_incidence h₃).trans hr), ← hv, ← hv,
      hψ.add r t t' s hr h₁ h₂ h₃ h₄]
    congr 1
    exact funext fun l => (hχ l).add r t t' s hr h₁ h₂ h₃ h₄
  · by_cases hr : face r.first ⊆ C₀
    · rw [hw r s hr, hψ.eq_zero r s hr h hrest,
        funext fun l => (hχ l).eq_zero r s hr h hrest]
      exact hv₀
    · exact if_neg hr
  refine ⟨fun i => v (g₀ (b i) (t i)) (fun l => g l (b i) (t i)),
    fun i => v (g₀ (b i) (t (i + 1))) (fun l => g l (b i) (t (i + 1))),
    fun i _ s r r' hs hsC hsb hrs hr's hrl hr'f => ?_, ?_⟩
  · have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
    have hfb : face s.first ⊆ face (b i) := by
      have := (s.isFlagFor_seq hs) 0
      rw [show Fin.castSucc (0 : Fin 2) = 0 from rfl, s.seq_zero] at this
      exact hsb ▸ this.subset
    have hs₀ : face s.first ⊆ C₀ := fun y hy => hb₀ i (mem_inter.2 ⟨hfb hy, hsC hy⟩)
    have hr₀ : face r.first ⊆ C₀ := by
      have hd := first_subset_of_incidence hrs
      obtain ⟨j, hj⟩ := exists_of_incidence (r := r) (k := 1)
        (by have := deg_of_incidence hrs; omega) hs hrs
      have h₀ := congrFun hj 0
      have h₁ := congrFun hj (Fin.last 1)
      rw [r.seq_zero] at h₀
      rw [r.seq_last, hrl, ← hsb] at h₁
      have hq := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs)
      fin_cases j
      · exact absurd h₁ (fun e => (hq 1 2 (by decide)).ne (congrArg face e))
      · rw [h₀, Function.comp_apply]
        exact (s.seq_zero hs).symm ▸ hs₀
      · rw [h₀, Function.comp_apply]
        exact (s.seq_zero hs).symm ▸ hs₀
    have key : r'.last = s.last → v (g₀ (b i) s.last) (fun l => g l (b i) s.last) * w r s =
        w r' s := fun hl => by
      rw [hw r s hr₀, hw r' s (hr'f ▸ hs₀), ← hv, ← hsb]
      congr 1
      · rw [← hg₀ s r r' hs hs₀ (hsb ▸ hbC i) hrs hr's (hrl.trans hsb.symm) hr'f hl, sub_add_cancel]
      · funext l
        rw [Pi.add_apply, ← hg l s r r' hs hs₀ (hsb ▸ hbC i) hrs hr's (hrl.trans hsb.symm) hr'f hl,
          sub_add_cancel]
    exact ⟨fun e e' => (congrArg (fun x => v (g₀ (b i) x) (fun l => g l (b i) x) * w r s)
        e.symm).trans
        (key (e'.trans e.symm)),
      fun e e' => (congrArg (fun x => v (g₀ (b i) x) (fun l => g l (b i) x) * w r s) e.symm).trans
        (key (e'.trans e.symm))⟩
  · have hprod : ∀ (a : ℕ → ℤ) (c : ℕ → κ → ℤ),
        ∏ i ∈ range k, v (a i) (c i) = v (∑ i ∈ range k, a i) (∑ i ∈ range k, c i) := fun a c => by
      induction k with
      | zero => simp [hv₀]
      | succ k ih => rw [prod_range_succ, ih, ← hv, ← sum_range_succ, ← sum_range_succ]
    rw [hprod, hprod]
    simp only [v, windingSum, sum_sub_distrib, zpow_sub, Finset.sum_apply, ← div_eq_mul_inv,
      prod_div_distrib]
    rw [mul_div_mul_comm]

omit [Fintype ι] in
theorem restFaces_iff {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}
    (h : restFaces r = restFaces s) {n : ℕ → ι} {n' : ℕ → ι} :
    (∀ l, ¬face (r.seq rfl l) ⊆ C → IsOnCycle n n' (r.seq rfl l)) ↔
      ∀ l, ¬face (s.seq rfl l) ⊆ C → IsOnCycle n n' (s.seq rfl l) := by
  classical
  have key : ∀ {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)},
      restFaces r = restFaces s →
      (∀ l, ¬face (r.seq rfl l) ⊆ C → IsOnCycle n n' (r.seq rfl l)) →
      ∀ l, ¬face (s.seq rfl l) ⊆ C → IsOnCycle n n' (s.seq rfl l) := fun {r s} h H l hl => by
    obtain ⟨⟨l', hl'⟩, -⟩ := (mem_restFaces (s := r) rfl).1
      (h ▸ (mem_restFaces (s := s) rfl).2 ⟨⟨l, rfl⟩, hl⟩)
    exact hl' ▸ H l' (hl'.symm ▸ hl)
  exact ⟨key h, key h.symm⟩

open Classical in
/-- **The torsion of the flags about a component is a real constant.** Twisted by a combination
of crossings with chains of faces round the component, each detected by one further crossing, the
flags from a connected component to the faces off the core are acyclic when at every parameter
without exponential one some chain at the component is twisted, and their torsion is there up to
sign and the gauge one real number. -/
theorem exists_real_torsion_middle
    (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o) (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    (hcore : ∀ r, face r ⊆ C → dim r ≤ 1) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ r, face r ⊆ C → (face r ∩ C₀).Nonempty → face r ⊆ C₀)
    (hd : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s ≠ 0)
    (htwo : ∀ v, dim v = 0 → face v ⊆ C₀ →
      (univ.filter fun e => face v ⊂ face e ∧ face e ⊆ C).card = 2)
    {κ : Type*} [Fintype κ] {k : κ → ℕ} {b t : κ → ℕ → ι}
    (hc : ∀ l, IsFaceCycle face dim C (k l) (b l) (t l))
    (hside : ∀ l i, face (b l i) ∩ C ⊆ C₀)
    {χ : κ → (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → ℤ}
    (hadd : ∀ l r u u' s, face r.first ⊆ C₀ → incidence r u ≠ 0 → incidence u s ≠ 0 →
      incidence r u' ≠ 0 → incidence u' s ≠ 0 → χ l r u + χ l u s = χ l r u' + χ l u' s)
    (hoff : ∀ l r s, face r.first ⊆ C₀ → incidence r s ≠ 0 →
      (IsSideFlag (b l) (t l) r ↔ IsSideFlag (b l) (t l) s) → χ l r s = 0)
    {ψ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → ℤ}
          (hψ : IsCrossing C₀ ψ)
    {g : κ → ι → ι → ℤ} (hg : ∀ l, IsStepValue C₀ (χ l) (g l))
    {g₀ : ι → ι → ℤ} (hg₀ : IsStepValue C₀ ψ g₀)
    (ha : ∀ l, windingSum g₀ (k l) (b l) (t l) ≠ 0)
    (hend : ∀ v v' e, dim v = 0 → dim v' = 0 → v ≠ v' → dim e = 1 → face v ⊂ face e →
      face v' ⊂ face e → d v e + d v' e = 0)
    (hconn : ∀ v v', dim v = 0 → face v ⊆ C₀ → dim v' = 0 → face v' ⊆ C₀ →
      Relation.ReflTransGen (fun a b => ∃ e, face e ⊆ C ∧ face a ⊂ face e ∧ face b ⊂ face e) v v')
    {N : ℕ} (n : κ → Fin N → ℤ)
    (hnontriv : ∀ u : Fin N → ℂ, (∀ i, Complex.exp (2 * u i) ≠ 1) →
      ∃ (k₁ : ℕ) (b₁ t₁ : ℕ → ι), IsFaceCycle face dim C k₁ b₁ t₁ ∧
        (∀ i, face (b₁ i) ∩ C ⊆ C₀) ∧
        exponentChar u (∑ l, windingSum (g l) k₁ b₁ t₁ • n l) ≠ 1)
    (W : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → Fin N → ℤ)
    (hW : ∀ r s, face r.first ⊆ C₀ → incidence r s ≠ 0 → W r s = ∑ l, χ l r s • n l) :
    ∃ K : ℝ, ∀ u : Fin N → ℂ, (∀ i, Complex.exp (2 * u i) ≠ 1) →
      ∀ (c : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // face
          s.first ⊆ C₀} → ℂˣ) (a : _ → _ → ℂ)
        (ha : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s)
            (fun s => ¬face s ⊆ C) 3) // face s.first ⊆ C₀} => s.1.deg) a),
      (∀ r s, s.1.deg = r.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
            3) // face s.first ⊆ C₀} => incidence r.1 s.1)
          (fun r s => exponentChar u (W r.1 s.1)) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.deg + 1))) * (K : ℂ) := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hoffC : ∀ {l} (i : ℕ), ¬face (b l i) ⊆ C := fun {l} i h => by
    have := hcore _ h
    rw [(hc l).dim_wall] at this
    omega
  have hχ : ∀ l, IsCrossing C₀ (χ l) := fun l => ⟨hadd l, fun r s hr hrs hrest =>
    hoff l r s hr hrs ⟨fun h => ⟨(first_subset_of_incidence hrs).trans h.1,
      (restFaces_iff hrest).1 h.2⟩, fun h => ⟨hr.trans hC₀, (restFaces_iff hrest).2 h.2⟩⟩⟩
  let σ := {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // face s.first
      ⊆ C₀}
  have hup : ∀ {r t : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}, face
      r.first ⊆ C₀ → incidence r t ≠ 0 → face t.first ⊆ C₀ :=
    fun hr h => (first_subset_of_incidence h).trans hr
  have hdσ : IsSquareZero (fun s : σ => s.1.deg) fun r s => incidence r.1 s.1 :=
    ((isSquareZero_incidence (lt := fun r s => face r ⊂ face s) (m := 3)
      (q := fun s => ¬face s ⊆ C) fun hr h hs => hr (h.subset.trans hs)) :
        IsSquareZero deg (incidence : (EndingFlag (fun r s => face r ⊂ face s)
            (fun s => ¬face s ⊆ C) 3) → (EndingFlag (fun r s => face r ⊂ face s)
              (fun s => ¬face s ⊆ C) 3) → ℤ)).restrict
      fun r t s hr _ h _ => hup hr h
  refine (BasedChainComplex.exists_real_torsion_twist_of_cuts hdσ
    (χ := fun l r s => χ l r.1 s.1) (fun l r t t' s h₁ h₂ h₃ h₄ => hadd l _ _ _ _ r.2 h₁ h₂ h₃ h₄)
    (p := fun l s => IsSideFlag (b l) (t l) s.1)
    (fun l r s hs h => ⟨r.2.trans hC₀, fun i hi => by
      obtain ⟨i', -, e⟩ := mem_image.1
        (mem_image_seq_of_incidence h (mem_image_of_mem _ (mem_univ i)))
      rw [← e] at hi ⊢
      exact hs.2 i' hi⟩)
    (fun l r s h hp => hoff l _ _ r.2 h hp)
    (ψ := fun r s => ψ r.1 s.1) (fun r t t' s h₁ h₂ h₃ h₄ => hψ.add _ _ _ _ r.2 h₁ h₂ h₃ h₄)
    (m := fun k' l => windingSum (g l) (k k') (b k') (t k'))
    (a := fun l => windingSum g₀ (k l) (b l) (t l)) ha
    (fun F _ l x z hne h => ?_) n {u | ∀ i, Complex.exp (2 * u i) ≠ 1} (fun u hu h => ?_)
    (u₀ := fun _ => 1) (fun i h => ?_) (fun i => rfl)).elim
      fun K hK => ⟨K, fun u hu c a ha hg' => hK u hu c a ha fun r s hrs =>
        (hg' r s hrs).trans <| congrArg _ <| by
          simp only [twist]
          rcases eq_or_ne (incidence r.1 s.1) 0 with h | h
          · simp [h]
          · rw [hW r.1 s.1 r.2 h]⟩
  · -- a chain of faces
    obtain ⟨w, hw, -, hw₁, hρ⟩ := exists_weight_of_crossings hχ hψ hg hg₀ x z
    obtain ⟨ρ, ρ', hρ, hprod⟩ := hρ (k l) (b l) (t l) hoffC (hside l)
    have hne' : ∏ i ∈ range (k l), ρ i ≠ ∏ i ∈ range (k l), ρ' i := fun e => hne (by
      rw [← hprod, e, div_self'])
    have hfirst : ∀ {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)},
        IsSideFlag (b l) (t l) s → face s.first ⊆ C₀ := fun {s} hs => by
      have hlast := hs.2 (Fin.last _) (by rw [s.seq_last]; exact s.mem_last)
      have hle : face s.first ⊆ face s.last := by
        rcases eq_or_lt_of_le (f := s.seq rfl) (isFlagFor_iff_liftFun.1 (s.isFlagFor_seq rfl))
          (Fin.zero_le (Fin.last _)) with e | e <;> rw [s.seq_zero, s.seq_last] at e
        exacts [(congrArg face e).subset, e.subset]
      rw [s.seq_last] at hlast
      rcases hlast with ⟨i, e⟩ | ⟨i, e⟩
      · exact fun y hy => hside l i (mem_inter.2 ⟨e ▸ hle hy, hs.1 hy⟩)
      · obtain ⟨y, hy⟩ := (hc l).wall_meets i
        obtain ⟨f, hf⟩ := hdown (t l i) _ inter_subset_left
          (((hc l).wall_meets i).mono (inter_subset_inter_right ((hc l).wall_left i).subset))
        have := hclosed f (hf ▸ inter_subset_right) ⟨y, mem_inter.2 ⟨hf ▸ mem_inter.2
          ⟨((hc l).wall_left i).subset (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩, hside l i hy⟩⟩
        exact fun y hy => this (hf ▸ mem_inter.2 ⟨e ▸ hle hy, hs.1 hy⟩)
    let φ : {s : σ // IsSideFlag (b l) (t l) s.1} ≃
        {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // IsSideFlag
          (b l) (t l) s} :=
      Equiv.subtypeSubtypeEquivSubtype hfirst
    have heq : ∀ r s : {s : σ // IsSideFlag (b l) (t l) s.1},
        twist incidence w r.1.1 s.1.1 = twist (fun r s : σ => incidence r.1 s.1)
          (fun r s => x ^ ψ r.1 s.1 * ∏ l, z l ^ χ l r.1 s.1) r.1 s.1 := fun r s => by
      rw [twist, twist, hw _ _ r.1.2]
    have hsq : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3) // IsSideFlag (b l) (t l) s} => s.1.deg)
        fun r s => twist incidence w r.1 s.1 := fun r s hrs => by
      obtain ⟨r, rfl⟩ := φ.surjective r
      obtain ⟨s, rfl⟩ := φ.surjective s
      refine Eq.trans ?_ (h r s hrs)
      rw [sum_filter, sum_filter, ← φ.sum_comp]
      exact sum_congr rfl fun i _ => by
        simp only [← heq]
        rfl
    exact (BasedChainComplex.exists_sign_torsion_ofFaces h hsq φ (fun _ => rfl) (fun _ => 1)
      fun r s _ => by rw [← heq, Units.val_one, mul_one, one_mul]; rfl).1.2
        (isAcyclic_side hcore (hc l) w ρ ρ' hρ hne' hE hinj hcard hdown hd hw₁ hsq)
  · -- all flags
    obtain ⟨w, hw, hwc, hw₁, hρ⟩ := exists_weight_of_crossings hχ hψ hg hg₀ (1 : ℂˣ)
      fun l => exponentChar u (n l)
    obtain ⟨k₁, b₁, t₁, hc₁, hb₁, hne₁⟩ := hnontriv u hu
    obtain ⟨ρ, ρ', hρ, hprod⟩ := hρ k₁ b₁ t₁
      (fun i h => by have := hcore _ h; rw [hc₁.dim_wall] at this; omega) hb₁
    have hne' : ∏ i ∈ range k₁, ρ i ≠ ∏ i ∈ range k₁, ρ' i := fun e' => hne₁ (by
      rw [e', div_self', one_zpow, one_mul, BasedChainComplex.prod_exponentChar_zpow] at hprod
      exact hprod.symm)
    have hcC₀ : ∀ i, (face (b₁ i) ∩ C₀).Nonempty := fun i =>
      (hc₁.wall_meets i).mono (subset_inter inter_subset_left (hb₁ i))
    have hsq : IsSquareZero (fun s : σ => s.1.deg) fun r s => twist incidence w r.1 s.1 := by
      have : (fun r s : σ => twist incidence w r.1 s.1) = twist (fun r s : σ => incidence r.1 s.1)
          fun r s => exponentChar u (∑ l, χ l r.1 s.1 • n l) := funext₂ fun r s => by
        rw [twist, twist, hw _ _ r.2, one_zpow, one_mul, BasedChainComplex.prod_exponentChar_zpow]
      rw [this]
      exact h
    refine (BasedChainComplex.exists_sign_torsion_ofFaces h hsq (Equiv.refl σ) (fun _ => rfl)
      (fun _ => 1) fun r s _ => ?_).1.2
        (isAcyclic_middle_of_cycle hE hinj hcard hdown hcore hC₀ hclosed hd hend htwo hconn w hwc
          (fun r s _ => hw₁ r s) hc₁ hcC₀ ρ ρ' hρ hne' hsq)
    simp [twist, hw _ _ r.2, BasedChainComplex.prod_exponentChar_zpow]
  · rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    simpa using congrArg Complex.re hm

open Classical in
/-- The flags that start in the core, sorted by components, have one real constant per component
once those from every component have. -/
theorem exists_constants_of_components {κ : Type*} [DecidableEq κ] {C₁ : κ → Finset V}
    (comp : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // ¬¬face
        s.first ⊆ C} → κ)
    (hcomp : ∀ s j, comp s = j ↔ face s.1.first ⊆ C₁ j) (hC₁ : ∀ j, C₁ j ⊆ C)
    {U : Type*} (P : U → Prop) (wt : U → (EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3) → (EndingFlag (fun r s => face r ⊂ face s)
          (fun s => ¬face s ⊆ C) 3) → ℂˣ)
    (hmid : ∀ j, ∃ K : ℝ, ∀ u, P u →
      ∀ (c : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) // face
          s.first ⊆ C₁ j} → ℂˣ) (a : _ → _ → ℂ)
        (ha : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s)
            (fun s => ¬face s ⊆ C) 3) // face s.first ⊆ C₁ j} => s.1.deg) a),
      (∀ r s, s.1.deg = r.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
            3) // face s.first ⊆ C₁ j} => incidence r.1 s.1)
          (fun r s => wt u r.1 s.1) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.deg + 1))) * (K : ℂ)) :
    ∃ K : κ → ℝ, ∀ u, P u → ∀ j (c : {s // comp s = j} → ℂˣ) (a : _ → _ → ℂ)
      (ha : IsSquareZero (fun s : {s // comp s = j} => s.1.1.deg) a),
      (∀ r s, s.1.1.deg = r.1.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s // comp s = j} => incidence r.1.1 s.1.1)
          (fun r s => wt u r.1.1 s.1.1) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))) * (K j : ℂ) := by
  choose K hK using hmid
  refine ⟨K, fun u hu j c a ha hg => ?_⟩
  let φ : {s // comp s = j} ≃ {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C)
      3) // face s.first ⊆ C₁ j} :=
    { toFun := fun s => ⟨s.1.1, (hcomp _ _).1 s.2⟩
      invFun := fun s => ⟨⟨s.1, not_not.2 (s.2.trans (hC₁ j))⟩, (hcomp _ _).2 s.2⟩ }
  have hb : IsSquareZero (fun s : {s : (EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3) // face s.first ⊆ C₁ j} => s.1.deg)
      fun r s => a (φ.symm r) (φ.symm s) := fun r s hrs => by
    refine Eq.trans ?_ (ha (φ.symm r) (φ.symm s) hrs)
    rw [sum_filter, sum_filter, ← φ.symm.sum_comp]
    rfl
  obtain ⟨hb', ε, hε⟩ := hK j u hu (c ∘ φ.symm) _ hb fun r s hrs => hg (φ.symm r) (φ.symm s) hrs
  obtain ⟨hiff, ε', hε'⟩ := BasedChainComplex.exists_sign_torsion_ofFaces hb ha φ.symm
    (fun _ => rfl) (fun _ => 1) fun r s _ => by simp
  refine ⟨hiff.1 hb', ε' * ε, ?_⟩
  rw [hε' hb', hε, ← φ.symm.prod_comp fun s : {s // comp s = j} =>
    (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))]
  simp only [Function.comp_apply, Units.val_one, _root_.one_zpow, prod_const_one, mul_one,
    Units.val_mul, Int.cast_mul, mul_assoc]
  rfl

end Canon.EndingFlag
