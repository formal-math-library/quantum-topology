/-
Graded strings of a nilpotent operator with a covector.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Graded strings of a nilpotent operator with a covector

Let `Z` be a nilpotent operator on a graded finite-dimensional vector space which moves the
degrees by an injective map `σ`, and let `η` be a covector living in one degree.  Then there is a
basis of strings `Z ^ t (g i)`, `t < L i`, of homogeneous vectors on which `η` takes the value
one at the mark of each marked string and zero elsewhere, and for two marked strings the lengths
below the marks and the lengths above the marks are ordered in the same strict sense.

## Main results

* `SkeinStructure.GradedStrings.exists_isStrings_marks`.
-/

open Module Submodule Function

namespace SkeinStructure.GradedStrings

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Z : End K V) (p : ι → Submodule K V) (σ : ι → ι) (r₀ : ι) (η : Dual K V)

/-- Homogeneous strings spanning `W`, as many vectors as the dimension, the covector being one at
the marks and zero elsewhere. -/
structure IsStrings {m : ℕ} (W : Submodule K V) (L : Fin m → ℕ) (d : Fin m → ι) (g : Fin m → V)
    (b : Fin m → Option ℕ) : Prop where
  pos : ∀ i, 0 < L i
  mem : ∀ i, g i ∈ p (d i)
  pow_eq_zero : ∀ i, (Z ^ L i) (g i) = 0
  span_eq : span K (Set.range fun x : Σ i, Fin (L i) => (Z ^ (x.2 : ℕ)) (g x.1)) = W
  card_eq : ∑ i, L i = finrank K W
  covector : ∀ i t, η ((Z ^ t) (g i)) = if b i = some t then 1 else 0
  mark_degree : ∀ i t, b i = some t → σ^[t] (d i) = r₀

variable {Z p σ r₀ η}

/-- The vectors of a family of strings are linearly independent. -/
theorem IsStrings.linearIndependent [FiniteDimensional K V] {m : ℕ} {W : Submodule K V}
    {L : Fin m → ℕ} {d : Fin m → ι} {g : Fin m → V} {b : Fin m → Option ℕ}
    (h : IsStrings Z p σ r₀ η W L d g b) :
    LinearIndependent K fun x : Σ i, Fin (L i) => (Z ^ (x.2 : ℕ)) (g x.1) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h.span_eq, ← h.card_eq]
  simp

/-- The mark of a string is one of its positions. -/
theorem IsStrings.mark_lt {m : ℕ} {W : Submodule K V}
    {L : Fin m → ℕ} {d : Fin m → ι} {g : Fin m → V} {b : Fin m → Option ℕ}
    (h : IsStrings Z p σ r₀ η W L d g b) {i : Fin m} {t : ℕ} (ht : b i = some t) : t < L i := by
  by_contra hle
  have h1 : (Z ^ t) (g i) = 0 := by
    have : t = (t - L i) + L i := by omega
    rw [this, pow_add, End.mul_apply, h.pow_eq_zero i, map_zero]
  have := h.covector i t
  simp [h1, ht] at this

/-- The powers of `Z` move the degree by the iterates of `σ`. -/
theorem pow_mem (hZ : ∀ r, p r ≤ (p (σ r)).comap Z) {r : ι} {v : V} (hv : v ∈ p r) (t : ℕ) :
    (Z ^ t) v ∈ p (σ^[t] r) := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
      rw [pow_succ', End.mul_apply, iterate_succ_apply']
      exact hZ _ ih

/-- A string may be changed so that the covector is one at one position and zero elsewhere. -/
theorem exists_marked (hZ : ∀ r, p r ≤ (p (σ r)).comap Z) (hσ : Injective σ)
    (hη : ∀ r, r ≠ r₀ → p r ≤ LinearMap.ker η) {W : Submodule K V}
    (hW : W ≤ W.comap Z) {d : ι} {g : V} (hg : g ∈ W) (hgd : g ∈ p d) {h : ℕ}
    (hh : (Z ^ h) g = 0) (hne : (Z ^ (h - 1)) g ≠ 0) :
    ∃ g' b, g' ∈ W ∧ g' ∈ p d ∧ (Z ^ h) g' = 0 ∧ (Z ^ (h - 1)) g' ≠ 0 ∧
      (∀ t, η ((Z ^ t) g') = if b = some t then 1 else 0) ∧ ∀ t, b = some t → σ^[t] d = r₀ := by
  classical
  have hzero : ∀ {v : V} {k : ℕ}, (Z ^ k) v = 0 → ∀ t, k ≤ t → (Z ^ t) v = 0 := by
    intro v k hv t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm, pow_add, End.mul_apply, hv, map_zero]
  have hdeg : ∀ {v : V} {t : ℕ}, v ∈ p d → η ((Z ^ t) v) ≠ 0 → σ^[t] d = r₀ := by
    intro v t hv hne'
    by_contra hr
    exact hne' (LinearMap.mem_ker.mp (hη _ hr (pow_mem hZ hv t)))
  have hWpow : ∀ {v : V}, v ∈ W → ∀ t, (Z ^ t) v ∈ W := by
    intro v hv t
    induction t with
    | zero => simpa using hv
    | succ t ih => rw [pow_succ', End.mul_apply]; exact hW ih
  by_cases hall : ∀ t < h, η ((Z ^ t) g) = 0
  · refine ⟨g, none, hg, hgd, hh, hne, fun t => ?_, by simp⟩
    rcases lt_or_ge t h with ht | ht
    · simp [hall t ht]
    · simp [hzero hh t ht]
  push Not at hall
  obtain ⟨t₁, ht₁, hv₁⟩ := hall
  set S := (Finset.range h).filter fun t => η ((Z ^ t) g) ≠ 0 with hS
  have hSne : S.Nonempty := ⟨t₁, by simp [hS, ht₁, hv₁]⟩
  obtain ⟨hb, hbv⟩ := Finset.mem_filter.mp (S.max'_mem hSne)
  set b := S.max' hSne with hbdef
  have habove : ∀ t, b < t → η ((Z ^ t) g) = 0 := by
    intro t ht
    rcases lt_or_ge t h with hth | hth
    · by_contra hne'
      have := S.le_max' t (by simp [hS, hth, hne'])
      omega
    · simp [hzero hh t hth]
  have hbd : σ^[b] d = r₀ := hdeg hgd hbv
  suffices H : ∀ k ≤ b, ∃ g', g' ∈ W ∧ g' ∈ p d ∧ (Z ^ h) g' = 0 ∧ (Z ^ (h - 1)) g' ≠ 0 ∧
      η ((Z ^ b) g') = 1 ∧ ∀ t, b - k ≤ t → t ≠ b → η ((Z ^ t) g') = 0 by
    obtain ⟨g', h1, h2, h3, h4, h5, h6⟩ := H b le_rfl
    refine ⟨g', some b, h1, h2, h3, h4, fun t => ?_, ?_⟩
    · by_cases ht : t = b
      · simp [ht, h5]
      · simp [Ne.symm ht, h6 t (by omega) ht]
    · intro t ht
      obtain rfl : b = t := by simpa using ht
      exact hbd
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨(η ((Z ^ b) g))⁻¹ • g, W.smul_mem _ hg, (p d).smul_mem _ hgd, by simp [hh],
        ?_, by simp [inv_mul_cancel₀ hbv], fun t ht htb => ?_⟩
      · rw [map_smul]
        exact smul_ne_zero (inv_ne_zero hbv) hne
      · simp [habove t (by omega)]
  | succ k ih =>
      intro hk
      obtain ⟨g', h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
      obtain hc | hc := eq_or_ne (η ((Z ^ (b - (k + 1))) g')) 0
      · refine ⟨g', h1, h2, h3, h4, h5, fun t ht htb => ?_⟩
        rcases eq_or_lt_of_le ht with rfl | ht'
        · exact hc
        · exact h6 t (by omega) htb
      · have hper : σ^[k + 1] d = d := by
          apply hσ.iterate (b - (k + 1))
          rw [← iterate_add_apply, show b - (k + 1) + (k + 1) = b by omega, hbd, hdeg h2 hc]
        have hval : ∀ t, η ((Z ^ t) (g' - η ((Z ^ (b - (k + 1))) g') • (Z ^ (k + 1)) g')) =
            η ((Z ^ t) g') - η ((Z ^ (b - (k + 1))) g') * η ((Z ^ (t + (k + 1))) g') := by
          intro t
          simp [pow_add]
        have hlate : ∀ t, b < t → η ((Z ^ t) g') = 0 := fun t ht => h6 t (by omega) (by omega)
        refine ⟨g' - η ((Z ^ (b - (k + 1))) g') • (Z ^ (k + 1)) g',
          W.sub_mem h1 (W.smul_mem _ (hWpow h1 _)),
          (p d).sub_mem h2 ((p d).smul_mem _ (by simpa [hper] using pow_mem hZ h2 (k + 1))),
          ?_, ?_, ?_, fun t ht htb => ?_⟩
        · rw [map_sub, map_smul, h3, ← End.mul_apply, ← pow_add,
            hzero h3 (h + (k + 1)) (by omega)]
          simp
        · rw [map_sub, map_smul, ← End.mul_apply, ← pow_add,
            hzero h3 (h - 1 + (k + 1)) (by omega)]
          simpa using h4
        · rw [hval, hlate (b + (k + 1)) (by omega), h5]
          simp
        · rw [hval]
          rcases eq_or_lt_of_le ht with rfl | ht'
          · rw [show b - (k + 1) + (k + 1) = b by omega, h5]
            simp
          · rw [h6 t (by omega) htb, hlate (t + (k + 1)) (by omega)]
            simp

/-- A family of strings of a graded invariant subspace. -/
theorem exists_isStrings [FiniteDimensional K V] (hind : iSupIndep p) (hnil : IsNilpotent Z)
    (hZ : ∀ r, p r ≤ (p (σ r)).comap Z) (hσ : Injective σ)
    (hη : ∀ r, r ≠ r₀ → p r ≤ LinearMap.ker η) {W : Submodule K V} (hW : W ≤ W.comap Z)
    (hgr : W ≤ ⨆ r, W ⊓ p r) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (d : Fin m → ι) (g : Fin m → V) (b : Fin m → Option ℕ),
      IsStrings Z p σ r₀ η W L d g b := by
  classical
  induction hn : finrank K W using Nat.strong_induction_on generalizing W with
  | _ N ih =>
  subst hn
  rcases eq_or_ne W ⊥ with rfl | hWne
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, by simp [Set.range_eq_empty], by simp, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨n, hn⟩ := hnil
  have hex : ∃ h, ∀ w ∈ W, (Z ^ h) w = 0 := ⟨n, fun w _ => by simp [hn]⟩
  set h := Nat.find hex with hdef
  have hh : ∀ w ∈ W, (Z ^ h) w = 0 := Nat.find_spec hex
  have hpos : 0 < h := by
    by_contra hlt
    refine hWne ((Submodule.eq_bot_iff _).mpr fun w hw => ?_)
    simpa [show h = 0 by omega] using hh w hw
  obtain ⟨g₀, d, hg₀, hgd₀, hne₀⟩ : ∃ g₀ r, g₀ ∈ W ∧ g₀ ∈ p r ∧ (Z ^ (h - 1)) g₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine Nat.find_min hex (m := h - 1) (by omega) fun w hw => ?_
    have hle : W ≤ LinearMap.ker (Z ^ (h - 1)) :=
      hgr.trans (iSup_le fun r => fun x hx => LinearMap.mem_ker.mpr (hcon x r hx.1 hx.2))
    exact LinearMap.mem_ker.mp (hle hw)
  obtain ⟨g, bg, hg, hgd, hgh, hne, hgη, hgm⟩ :=
    exists_marked hZ hσ hη hW hg₀ hgd₀ (hh _ hg₀) hne₀
  have hWpow : ∀ {v : V}, v ∈ W → ∀ t, (Z ^ t) v ∈ W := by
    intro v hv t
    induction t with
    | zero => simpa using hv
    | succ t ih' => rw [pow_succ', End.mul_apply]; exact hW ih'
  set r₁ := σ^[h - 1] d with hr₁
  have hnot : (Z ^ (h - 1)) g ∉ ⨆ (r) (_ : r ≠ r₁), p r := fun hmem =>
    hne (Submodule.disjoint_def.mp (hind r₁) _ (pow_mem hZ hgd _) hmem)
  obtain ⟨ξ, hξne, hξ⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hξdeg : ∀ {r : ι} {v : V}, v ∈ p r → r ≠ r₁ → ξ v = 0 := fun {r v} hv hr =>
    LinearMap.mem_ker.mp (hξ (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr hv)))
  set Φ : W →ₗ[K] (Fin h → K) :=
    LinearMap.pi fun i : Fin h => (ξ ∘ₗ (Z ^ (i : ℕ))) ∘ₗ W.subtype with hΦ
  set str : Submodule K V := span K (Set.range fun t : Fin h => (Z ^ (t : ℕ)) g) with hstr
  have hstrW : str ≤ W := span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hWpow hg _)
  have hsolve : ∀ a : Fin h → K, ∀ k ≤ h, ∃ y ∈ str,
      ∀ i : Fin h, h - k ≤ (i : ℕ) → ξ ((Z ^ (i : ℕ)) y) = a i := by
    intro a k
    induction k with
    | zero => exact fun _ => ⟨0, str.zero_mem, fun i hi => absurd i.isLt (by omega)⟩
    | succ k ihk =>
        intro hk
        obtain ⟨y, hy, hya⟩ := ihk (by omega)
        set i₀ : Fin h := ⟨h - (k + 1), by omega⟩ with hi₀
        set c := (a i₀ - ξ ((Z ^ (i₀ : ℕ)) y)) / ξ ((Z ^ (h - 1)) g) with hc
        refine ⟨y + c • (Z ^ k) g, str.add_mem hy (str.smul_mem _
          (subset_span ⟨⟨k, by omega⟩, rfl⟩)), fun i hi => ?_⟩
        rw [map_add, map_smul, ← End.mul_apply, ← pow_add, map_add, map_smul]
        rcases eq_or_lt_of_le hi with hi' | hi'
        · obtain rfl : i = i₀ := Fin.ext hi'.symm
          rw [show (i₀ : ℕ) + k = h - 1 by simp [hi₀]; omega, smul_eq_mul, hc,
            div_mul_cancel₀ _ hξne]
          abel
        · have : (Z ^ ((i : ℕ) + k)) g = 0 := by
            obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show h ≤ (i : ℕ) + k by omega)
            rw [hu, add_comm, pow_add, End.mul_apply, hgh, map_zero]
          rw [this, map_zero, smul_zero, add_zero, hya i (by omega)]
  have hsurj : Surjective Φ := by
    intro a
    obtain ⟨y, hy, hya⟩ := hsolve a h le_rfl
    exact ⟨⟨y, hstrW hy⟩, funext fun i => hya i (by omega)⟩
  set C := (LinearMap.ker Φ).map W.subtype with hC
  have hCmem : ∀ {v : V}, v ∈ C ↔ v ∈ W ∧ ∀ i : Fin h, ξ ((Z ^ (i : ℕ)) v) = 0 := by
    intro v
    simp [hC, hΦ, funext_iff, and_comm]
  have hCW : C ≤ W := fun v hv => (hCmem.mp hv).1
  have hCcard : h + finrank K C = finrank K W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fin_fun] at h1
    rw [hC, Submodule.finrank_map_subtype_eq]
    exact h1
  have hCZ : C ≤ C.comap Z := by
    intro v hv
    obtain ⟨hvW, hv0⟩ := hCmem.mp hv
    refine hCmem.mpr ⟨hW hvW, fun i => ?_⟩
    rw [← End.mul_apply, ← pow_succ]
    rcases lt_or_ge ((i : ℕ) + 1) h with hi | hi
    · exact hv0 ⟨(i : ℕ) + 1, hi⟩
    · rw [show (i : ℕ) + 1 = h by have := i.isLt; omega, hh v hvW, map_zero]
  have hCgr : C ≤ ⨆ r, C ⊓ p r := by
    intro v hv
    obtain ⟨hvW, hv0⟩ := hCmem.mp hv
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hgr hvW)
    refine (Submodule.mem_iSup_iff_exists_finsupp _ _).mpr ⟨f, fun r => ⟨?_, (hf r).2⟩, hsum⟩
    refine hCmem.mpr ⟨(hf r).1, fun i => ?_⟩
    by_cases hr : σ^[(i : ℕ)] r = r₁
    · have hsum' := congrArg (fun w => ξ ((Z ^ (i : ℕ)) w)) hsum
      simp only [Finsupp.sum, map_sum, hv0 i] at hsum'
      rw [Finset.sum_eq_single r] at hsum'
      · exact hsum'
      · intro r' _ hr'
        exact hξdeg (pow_mem hZ (hf r').2 _) fun heq => hr' (hσ.iterate _ (heq.trans hr.symm))
      · intro hr'
        simp [Finsupp.notMem_support_iff.mp hr']
    · exact hξdeg (pow_mem hZ (hf r).2 _) hr
  obtain ⟨m, L, dd, gg, bb, hS⟩ := ih (finrank K C) (by omega) hCZ hCgr rfl
  refine ⟨m + 1, Fin.cons h L, Fin.cons d dd, Fin.cons g gg, Fin.cons bg bb,
    Fin.cases (by simpa using hpos) (fun i => by simpa using hS.pos i),
    Fin.cases (by simpa using hgd) (fun i => by simpa using hS.mem i),
    Fin.cases (by simpa using hgh) (fun i => by simpa using hS.pow_eq_zero i), ?_, ?_,
    Fin.cases (fun t => by simpa using hgη t) (fun i t => by simpa using hS.covector i t),
    Fin.cases (fun t => by simpa using hgm t) (fun i t => by simpa using hS.mark_degree i t)⟩
  · refine le_antisymm (span_le.mpr ?_) fun w hw => ?_
    · rintro _ ⟨⟨i, t⟩, rfl⟩
      induction i using Fin.cases with
      | zero => simpa using hWpow hg t
      | succ i =>
          refine hCW ?_
          rw [← hS.span_eq]
          exact subset_span ⟨⟨i, Fin.cast (by simp) t⟩, by simp⟩
    · obtain ⟨y, hy, hya⟩ := hsolve (fun i => ξ ((Z ^ (i : ℕ)) w)) h le_rfl
      have hrest : w - y ∈ C := by
        refine hCmem.mpr ⟨W.sub_mem hw (hstrW hy), fun i => ?_⟩
        simp [hya i (by omega)]
      rw [← sub_add_cancel w y]
      refine Submodule.add_mem _ ?_ ?_
      · rw [← hS.span_eq] at hrest
        refine span_mono ?_ hrest
        rintro _ ⟨⟨i, t⟩, rfl⟩
        exact ⟨⟨i.succ, Fin.cast (by simp) t⟩, by simp⟩
      · refine span_mono ?_ hy
        rintro _ ⟨t, rfl⟩
        exact ⟨⟨0, Fin.cast (by simp) t⟩, by simp⟩
  · rw [Fin.sum_univ_succ]
    simp [hS.card_eq, hCcard]

/-- There is a family of strings in which for two marked strings the lengths below the marks and
the lengths above the marks are ordered in the same strict sense. -/
theorem exists_isStrings_marks [FiniteDimensional K V] (hind : iSupIndep p) (htop : ⨆ r, p r = ⊤)
    (hnil : IsNilpotent Z) (hZ : ∀ r, p r ≤ (p (σ r)).comap Z) (hσ : Injective σ)
    (hη : ∀ r, r ≠ r₀ → p r ≤ LinearMap.ker η) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (d : Fin m → ι) (g : Fin m → V) (b : Fin m → Option ℕ),
      IsStrings Z p σ r₀ η ⊤ L d g b ∧
        ∀ i j s t, b i = some s → b j = some t → i ≠ j →
          (s < t ∧ L i - s < L j - t) ∨ (t < s ∧ L j - t < L i - s) := by
  classical
  obtain ⟨m, L, d, g, b, h⟩ := exists_isStrings (Z := Z) (p := p) (σ := σ) (r₀ := r₀) (η := η)
    hind hnil hZ hσ hη (W := ⊤) (by simp) (by simp [htop])
  induction hN : (Finset.univ.filter fun i => b i ≠ none).card using Nat.strong_induction_on
    generalizing d g b with
  | _ N ih =>
  by_contra hcon
  obtain ⟨i, j, s, t, hi, hj, hij, hst, hlen⟩ : ∃ i j s t, b i = some s ∧ b j = some t ∧ i ≠ j ∧
      t ≤ s ∧ L i - s ≤ L j - t := by
    by_contra hno
    push Not at hno
    refine hcon ⟨m, L, d, g, b, h, fun i j s t hi hj hij => ?_⟩
    have h1 := hno i j s t hi hj hij
    have h2 := hno j i t s hj hi hij.symm
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact Or.inl ⟨hlt, h2 hlt.le⟩
    · exact absurd (h1 le_rfl) (not_lt.mpr (h2 le_rfl).le)
    · exact Or.inr ⟨hgt, h1 hgt.le⟩
  have hs := h.mark_lt hi
  have ht := h.mark_lt hj
  have hzero : ∀ i' u, L i' ≤ u → (Z ^ u) (g i') = 0 := by
    intro i' u hu
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [add_comm, pow_add, End.mul_apply, h.pow_eq_zero i', map_zero]
  have hdeg : σ^[s - t] (d i) = d j := by
    apply hσ.iterate t
    rw [← iterate_add_apply, show t + (s - t) = s by omega, h.mark_degree i s hi,
      h.mark_degree j t hj]
  set g' := update g j (g j - (Z ^ (s - t)) (g i)) with hg'
  have hcard : (Finset.univ.filter fun k => update b j none k ≠ none).card < N := by
    rw [← hN]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k => ?_).mpr ⟨j, by simp [hj],
      by simp⟩)
    by_cases hk : k = j <;> simp [hk]
  refine hcon (ih _ hcard d g' (update b j none)
    ⟨h.pos, fun k => ?_, fun k => ?_, ?_, h.card_eq, fun k u => ?_, fun k u => ?_⟩ rfl)
  · by_cases hk : k = j
    · subst hk
      rw [hg', update_self]
      exact (p _).sub_mem (h.mem k) (hdeg ▸ pow_mem hZ (h.mem i) _)
    · simpa [hg', hk] using h.mem k
  · by_cases hk : k = j
    · subst hk
      rw [hg', update_self, map_sub, h.pow_eq_zero, ← End.mul_apply, ← pow_add,
        hzero i _ (by omega), sub_zero]
    · simpa [hg', hk] using h.pow_eq_zero k
  · refine eq_top_iff.mpr (h.span_eq.ge.trans (span_le.mpr ?_))
    rintro _ ⟨⟨k, u⟩, rfl⟩
    have hgi : g' i = g i := by simp [hg', hij]
    by_cases hk : k = j
    · subst hk
      have hsplit : (Z ^ (u : ℕ)) (g k) =
          (Z ^ (u : ℕ)) (g' k) + (Z ^ ((u : ℕ) + (s - t))) (g' i) := by
        rw [hgi, hg', update_self, map_sub, ← End.mul_apply, ← pow_add]
        abel
      simp only [SetLike.mem_coe, hsplit]
      refine Submodule.add_mem _ (subset_span ⟨⟨k, u⟩, rfl⟩) ?_
      rcases lt_or_ge ((u : ℕ) + (s - t)) (L i) with hlt | hge
      · exact subset_span ⟨⟨i, ⟨_, hlt⟩⟩, rfl⟩
      · rw [hgi, hzero i _ hge]
        exact zero_mem _
    · exact subset_span ⟨⟨k, u⟩, by simp [hg', hk]⟩
  · by_cases hk : k = j
    · subst hk
      rw [hg', update_self, map_sub, map_sub, h.covector, hj, ← End.mul_apply, ← pow_add,
        h.covector, hi]
      by_cases hut : u = t
      · simp [hut, show t + (s - t) = s by omega]
      · simp [Ne.symm hut, show ¬s = u + (s - t) by omega]
    · simpa [hg', hk] using h.covector k u
  · by_cases hk : k = j
    · simp [hk]
    · simpa [hk] using h.mark_degree k u

end SkeinStructure.GradedStrings
