import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BarSymmetrisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalData
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.HighestWeightBar
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.IntegralSl2

/-!
# Global elements for a labelling of `B(∞)`

A bar-invariant combination over `ℤ[q, q⁻¹]` of a bar-invariant nearly orthonormal family that
vanishes modulo `q` is zero, and every combination is congruent to a bar-invariant one. For a
labelling of `B(∞)` this makes the bar-invariant integral representative of a class unique once
the integral form is spanned by such representatives.

## Main definitions

* `Canon.NegativeHalf.CrystalLabelling.IsGlobal`: the conditions on the global element of a label.
* `Canon.NegativeHalf.CrystalLabelling.IsGlobalPart`: the properties of those of one degree.

## Main statements

* `Canon.CrystalLattice.IsNearlyOrthonormal.eq_zero_of_fixed`
* `Canon.NegativeHalf.CrystalLabelling.IsGlobalPart.eq`
* `Canon.NegativeHalf.CrystalLabelling.exists_notMem_surviving`
-/

noncomputable section

open Finsupp (single linearCombination)

namespace Canon

namespace CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {σ : Type*} {e : σ → M}

lemma IsNearlyOrthonormal.comp (h : IsNearlyOrthonormal B e) {τ : Type*} {f : τ → σ}
    (hf : Function.Injective f) : IsNearlyOrthonormal B (e ∘ f) :=
  ⟨fun s => h.diag (f s), fun _ _ hst => h.offDiag _ _ (hf.ne hst)⟩

/-- A combination over `ℤ[q, q⁻¹]` of a fixed family that is fixed and has norm divisible by `q`
is zero. -/
lemma IsNearlyOrthonormal.eq_zero_of_fixed (h : IsNearlyOrthonormal B e) {β : M →+ M}
    (hβ : ∀ (c : RatFunc ℚ) x, β (c • x) = barQ c • β x) (he : ∀ s, β (e s) = e s) {w : M}
    (hw : w ∈ Submodule.span integralLaurent (Set.range e)) (hfix : β w = w)
    (hs : IsSmall (B w w)) : w = 0 := by
  obtain ⟨c₀, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  set c : σ →₀ RatFunc ℚ := c₀.mapRange (fun a : integralLaurent => (a : RatFunc ℚ)) rfl with hc
  have hsum : (c₀.sum fun s a => a • e s) = linearCombination (RatFunc ℚ) e c := by
    rw [hc, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rfl
  rw [hsum] at hfix hs ⊢
  have hb : c.mapRange barQ (map_zero _) = c := by
    refine h.linearIndependent (Eq.trans ?_ hfix)
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum_mapRange_index (by simp)]
    exact Finset.sum_congr rfl fun s _ => by simp [hβ, he]
  suffices hc0 : c = 0 by rw [hc0, map_zero]
  refine Finsupp.ext fun s => eq_zero_of_barQ_eq ?_ ?_ (h.isSmall_coeff hs s)
  · refine mem_rationalLaurent_of_mem_integralLaurent ?_
    rw [hc, Finsupp.mapRange_apply]
    exact (c₀ s).2
  · simpa using DFunLike.congr_fun hb s

/-- A combination over `ℤ[q, q⁻¹]` of fixed vectors of a lattice is congruent to a fixed one. -/
lemma exists_fixed_sub_mem_qMul {β : M →+ M}
    (hβ : ∀ (c : RatFunc ℚ) x, β (c • x) = barQ c • β x) {L : Submodule regularAtZero M}
    {T : Set M} (hT : ∀ x ∈ T, β x = x ∧ x ∈ L) {w : M}
    (hw : w ∈ Submodule.span integralLaurent T) :
    ∃ w' ∈ Submodule.span integralLaurent T, β w' = w' ∧ w - w' ∈ qMul L := by
  suffices key : ∀ c : integralLaurent, ∃ w' ∈ Submodule.span integralLaurent T,
      β w' = w' ∧ c • w - w' ∈ qMul L by simpa using key 1
  induction hw using Submodule.span_induction with
  | mem x hx =>
    intro c
    obtain ⟨d, hd, hbar, hs⟩ := exists_barQ_fixed_sub_isSmall c.2
    refine ⟨(⟨d, hd⟩ : integralLaurent) • x, Submodule.smul_mem _ _ (Submodule.subset_span hx),
      ?_, ?_⟩
    · rw [Subring.smul_def, hβ, hbar, (hT x hx).1]
    · rw [Subring.smul_def, Subring.smul_def, ← sub_smul]
      exact smul_mem_qMul_of_isSmall hs (hT x hx).2
  | zero => exact fun c => ⟨0, zero_mem _, map_zero _, by simp⟩
  | add a b _ _ ha hb =>
    intro c
    obtain ⟨a', ha1, ha2, ha3⟩ := ha c
    obtain ⟨b', hb1, hb2, hb3⟩ := hb c
    exact ⟨a' + b', add_mem ha1 hb1, by rw [map_add, ha2, hb2],
      by rw [smul_add, add_sub_add_comm]; exact add_mem ha3 hb3⟩
  | smul d a _ ha =>
    intro c
    rw [smul_smul]
    exact ha (c * d)

end CrystalLattice

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- The bar involution is semilinear. -/
lemma bar_toAddMonoidHom_smul (c : RatFunc ℚ) (x : NegativeHalf D) :
    (bar (D := D)).toAddMonoidHom (c • x) = barQ c • (bar (D := D)).toAddMonoidHom x :=
  bar_smul c x

/-- The component killed by `e'_i` of `f̃ i x` is zero. -/
lemma kerComponent_zero_kashiwaraF (i : I) (x : NegativeHalf D) :
    kerComponent D i 0 (kashiwaraF D i x) = 0 := by
  have h := kashiwaraF_kashiwaraE (i := i) (kashiwaraF D i x)
  rw [kashiwaraE_kashiwaraF_apply] at h
  simpa using h.symm

lemma kashiwaraF_iterate_mem_qMul (i : I) (m : ℕ) {x : NegativeHalf D}
    (hx : x ∈ qMul (crystalLattice D)) :
    (kashiwaraF D i)^[m] x ∈ qMul (crystalLattice D) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact map_mem_qMul _ (map_mem_wordLattice i) ih

namespace CrystalLabelling

variable {ι : Type*} (C : CrystalLabelling D ι) {b : ι} {x : NegativeHalf D}

/-- The conditions on the global element of a label: integral, of its degree, fixed by the bar
involution and congruent to its vector modulo `qL(∞)`. -/
structure IsGlobal (b : ι) (x : NegativeHalf D) : Prop where
  mem_integralForm : x ∈ integralForm D
  mem_weightSpace : x ∈ weightSpace (C.deg b)
  bar_eq : bar x = x
  sub_mem : x - C.vec b ∈ qMul (crystalLattice D)

lemma IsGlobal.mem {C : CrystalLabelling D ι} (hx : C.IsGlobal b x) :
    x ∈ crystalLattice D := by
  simpa using add_mem (qMul_le _ hx.sub_mem) (C.vec_mem b)

lemma isNearlyOrthonormal_of_isGlobal {σ : Type*} {f : σ → ι} (hf : Function.Injective f)
    {g : σ → NegativeHalf D} (hg : ∀ s, C.IsGlobal (f s) (g s)) :
    IsNearlyOrthonormal (form D) g :=
  (C.orth.comp hf).of_congr (fun _ hv _ hw => C.bilin_mem hv hw) (fun _ => C.vec_mem _)
    fun s => (hg s).sub_mem

/-- A fixed combination over `ℤ[q, q⁻¹]` of global elements in `qL(∞)` is zero. -/
lemma eq_zero_of_mem_span_isGlobal {S : Set ι} {g : ι → NegativeHalf D}
    (hg : ∀ b ∈ S, C.IsGlobal b (g b))
    (hx : x ∈ Submodule.span integralLaurent (g '' S)) (hbar : bar x = x)
    (hq : x ∈ qMul (crystalLattice D)) : x = 0 := by
  rw [Set.image_eq_range] at hx
  exact (C.isNearlyOrthonormal_of_isGlobal Subtype.val_injective fun s : S => hg s s.2)
    |>.eq_zero_of_fixed bar_toAddMonoidHom_smul (fun s : S => (hg s s.2).bar_eq) hx hbar
      (C.mem_qMul_iff.1 hq)

/-- The properties of the global elements of degree `η`: they span the integral form in that
degree, those with `ε_i ≠ 0` are left multiples of `θ_i` with leading term the divided power of a
global element with `ε_i = 0`, and those of labels that do not survive in `V(λ)` vanish there. -/
structure IsGlobalPart (η : I →₀ ℕ) (g : ι → NegativeHalf D) : Prop where
  isGlobal : ∀ b, C.deg b = η → C.IsGlobal b (g b)
  mem_span : ∀ x ∈ integralForm D, x ∈ weightSpace η →
    x ∈ Submodule.span integralLaurent (g '' {b | C.deg b = η})
  dvd : ∀ i b, C.deg b = η → C.eps i b ≠ 0 →
    g b ∈ LinearMap.range (LinearMap.mulLeft (RatFunc ℚ) (theta (D := D) i))
  leading : ∀ i b c y, C.deg b = η → C.eps i b ≠ 0 → C.eps i c = 0 →
    (C.next i)^[C.eps i b] c = b → C.IsGlobal c y →
    g b - dividedPower i (C.eps i b) * y ∈
      LinearMap.range (LinearMap.mulLeft (RatFunc ℚ) (theta (D := D) i ^ (C.eps i b + 1)))
  vanish : ∀ n, C.IsCompatible n → ∀ b, C.deg b = η → b ∉ C.surviving n →
    projHighestWeight D n (g b) = 0

/-- Uniqueness of the global element. -/
lemma IsGlobalPart.eq {η : I →₀ ℕ} {g : ι → NegativeHalf D} (hg : C.IsGlobalPart η g)
    (hb : C.deg b = η) (hx : C.IsGlobal b x) : x = g b := by
  have hgb := hg.isGlobal b hb
  refine sub_eq_zero.1 (C.eq_zero_of_mem_span_isGlobal (S := {b | C.deg b = η}) hg.isGlobal
    (hg.mem_span _ (sub_mem hx.mem_integralForm hgb.mem_integralForm)
      (sub_mem (hb ▸ hx.mem_weightSpace) (hb ▸ hgb.mem_weightSpace))) ?_ ?_)
  · rw [map_sub, hx.bar_eq, hgb.bar_eq]
  · simpa using sub_mem hx.sub_mem hgb.sub_mem

/-! ### Compatibility with `V(λ)` -/

variable {C} {n : I → ℕ}

namespace IsCompatible

variable (hn : C.IsCompatible n)
include hn

lemma projHighestWeight_mem (hx : x ∈ crystalLattice D) :
    projHighestWeight D n x ∈ highestWeightCrystalLattice D n := by
  rw [← C.span_eq] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    by_cases hb : b ∈ C.surviving n
    · exact hn.span_eq ▸ Submodule.subset_span ⟨b, hb, rfl⟩
    · exact qMul_le _ (not_not.1 hb)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha

lemma projHighestWeight_mem_qMul (hx : x ∈ qMul (crystalLattice D)) :
    projHighestWeight D n x ∈ qMul (highestWeightCrystalLattice D n) := by
  rw [mem_qMul, ← map_smul]
  exact hn.projHighestWeight_mem hx

lemma bilin_mem {v w : HighestWeightModule D n} (hv : v ∈ highestWeightCrystalLattice D n)
    (hw : w ∈ highestWeightCrystalLattice D n) : polarisation D n v w ∈ regularAtZero := by
  rw [← hn.span_eq, Set.image_eq_range] at hv hw
  exact bilin_mem_of_mem_span hn.orth.regular hv hw

lemma isSmall_polarisation {v w : HighestWeightModule D n}
    (hv : v ∈ qMul (highestWeightCrystalLattice D n))
    (hw : w ∈ highestWeightCrystalLattice D n) : IsSmall (polarisation D n v w) := by
  change polarisation D n v w / RatFunc.X ∈ regularAtZero
  have := hn.bilin_mem hv hw
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this

lemma one_mem_surviving : C.one ∈ C.surviving n := by
  by_contra h1
  have hall : ∀ (k : ℕ) b, (C.deg b).degree = k → b ∉ C.surviving n := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b hk
      rcases eq_or_ne b C.one with rfl | hb
      · exact h1
      obtain ⟨i, c, rfl⟩ := C.exists_eq_next hb
      refine hn.next_notMem i c (ih _ ?_ c rfl)
      rw [← hk, C.deg_next, map_add, Finsupp.degree_single]
      omega
  refine highestWeightVector_ne_zero (D := D) (n := n) ?_
  have h := highestWeightVector_mem_crystalLattice D n
  rwa [← hn.span_eq, Set.eq_empty_of_forall_notMem (s := C.surviving n)
    fun b => hall _ b rfl, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h

end IsCompatible

/-- A label other than that of `1` dies in some `V(λ)` with `⟨h_k, λ⟩ = 0`. -/
lemma exists_notMem_surviving (hb : b ≠ C.one) :
    ∃ k, ∀ n : I → ℕ, n k = 0 → C.IsCompatible n → b ∉ C.surviving n := by
  classical
  have hrevL : ∀ {x}, x ∈ crystalLattice D → rev D x ∈ crystalLattice D := fun hx => by
    rw [C.mem_iff, form_rev_rev]; exact C.mem_iff.1 hx
  obtain ⟨c, hc⟩ : ∃ c, ¬IsSmall (form D (rev D (C.vec b)) (C.vec c)) := by
    by_contra! hall
    have hr := hrevL (C.vec_mem b)
    rw [← C.span_eq] at hr
    obtain ⟨a, ha, hav⟩ := IsNearlyOrthonormal.exists_linearCombination hr
    have hq : rev D (C.vec b) ∈ qMul (crystalLattice D) := by
      rw [← hav, ← C.span_eq]
      refine IsNearlyOrthonormal.linearCombination_mem_qMul fun s => ?_
      have h2 := (hall s).sub (hav ▸ C.orth.isSmall_bilin_sub_coeff ha s)
      rwa [sub_sub_cancel] at h2
    have h := C.rev_mem_qMul hq
    rw [rev_rev] at h
    exact not_isSmall_of_sub_one (C.orth.diag b) (C.mem_qMul_iff.1 h)
  have hdeg : C.deg b = C.deg c := by
    by_contra hne
    exact hc (by rw [form_eq_zero_of_ne hne (rev_mem_weightSpace (C.vec_mem_weightSpace b))
      (C.vec_mem_weightSpace c)]; exact isSmall_zero)
  have hc1 : c ≠ C.one := fun e => hb (C.eq_one_of_deg_eq_zero (by rw [hdeg, e, C.deg_one]))
  obtain ⟨k, d, rfl⟩ := C.exists_eq_next hc1
  refine ⟨k, fun n hk hn hbS => ?_⟩
  set y := rev D (kashiwaraF D k (C.vec d))
  have hy0 : projHighestWeight D n y = 0 := by
    obtain ⟨z, hz⟩ := kerComponent_zero_eq_zero_iff.1
      (kerComponent_zero_kashiwaraF k (C.vec d))
    rw [projHighestWeight_eq_zero_iff]
    exact Submodule.mem_iSup_of_mem k ⟨rev D z, by simp [y, hz, hk]⟩
  have hyL : y ∈ crystalLattice D := hrevL (map_mem_wordLattice k _ (C.vec_mem d))
  rw [← C.span_eq] at hyL
  obtain ⟨a, ha, hay⟩ := IsNearlyOrthonormal.exists_linearCombination hyL
  have hab : IsSmall (a b) := by
    have hcol : IsSmall (∑ s ∈ a.support,
        (a s * polarisation D n (projHighestWeight D n (C.vec s))
          (projHighestWeight D n (C.vec b)) - if s = b then a s else 0)) := by
      refine IsSmall.sum fun s _ => ?_
      rcases eq_or_ne s b with rfl | hsb
      · simpa [mul_sub] using (hn.orth.diag ⟨s, hbS⟩).mul_left (ha s)
      · rw [if_neg hsb, sub_zero]
        refine IsSmall.mul_left (ha s) ?_
        by_cases hs : s ∈ C.surviving n
        · exact hn.orth.offDiag ⟨s, hs⟩ ⟨b, hbS⟩ fun e => hsb (congrArg Subtype.val e)
        · exact hn.isSmall_polarisation (not_not.1 hs) (hn.projHighestWeight_mem (C.vec_mem b))
    have h0 : ∑ s ∈ a.support, a s * polarisation D n (projHighestWeight D n (C.vec s))
        (projHighestWeight D n (C.vec b)) = 0 := by
      have := congrArg (fun v => polarisation D n v (projHighestWeight D n (C.vec b)))
        (show projHighestWeight D n (linearCombination (RatFunc ℚ) C.vec a) = 0 by rw [hay, hy0])
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
    rw [Finset.sum_sub_distrib, h0, Finset.sum_ite_eq', zero_sub] at hcol
    split_ifs at hcol with hs
    · simpa using hcol.neg
    · rw [Finsupp.notMem_support_iff.1 hs]; exact isSmall_zero
  refine hc ?_
  have h1 : IsSmall (form D y (C.vec b)) := by
    rw [← hay]; simpa using (C.orth.isSmall_bilin_sub_coeff ha b).add hab
  have h2 : IsSmall (form D (rev D (C.vec (C.next k d)) - y) (C.vec b)) := by
    have hq := C.rev_mem_qMul (C.vec_next k d)
    rw [map_sub] at hq
    change _ / RatFunc.X ∈ regularAtZero
    have := C.bilin_mem hq (C.vec_mem b)
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this
  have h3 := h2.add h1
  rw [map_sub, LinearMap.sub_apply, sub_add_cancel, form_rev_left, form_comm] at h3
  exact h3

end CrystalLabelling

end NegativeHalf

end Canon

end
