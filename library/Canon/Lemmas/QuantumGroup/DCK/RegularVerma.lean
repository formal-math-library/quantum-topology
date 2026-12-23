/-
Baby Verma modules at regular points of the torus are simple.
-/
import Canon.Lemmas.QuantumGroup.DCK.RankOneOperator
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.Algebra.Order.Group.PiLex

/-!
# Baby Verma modules at regular points

Let `χ` be a character of the torus part such that `χ β ^ (2 l) ≠ 1` for all roots `β`.  Then the
baby Verma module of `χ` is simple, also after an extension of the scalars.

A multiple of a homogeneous vector other than zero lies in the lowest depth, since the monomials in
the `F_β` have leading terms.  The simple quotient has this depth, so the lowest vector leads back to
the highest one.

## Main results

* `QuantumGroup.Uq.exists_apply_eq_smul_of_regular`
-/

noncomputable section

open Finsupp Multiplicative
open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- Exponents below `l` whose sum of roots is the greatest one are the greatest ones. -/
theorem eq_of_wordWeight_eq (hw : C.IsReducedWord w) {a : Fin w.length → ℕ} (ha : ∀ r, a r < l)
    (h : C.wordWeight w a = C.wordWeight w fun _ => l - 1) : a = fun _ => l - 1 := by
  have h₁ : ∑ r, (l - 1 - a r) • C.wordRoot w r = 0 := by
    rw [CartanDatum.wordWeight_apply, CartanDatum.wordWeight_apply, eq_comm, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => sub_nsmul _ (Nat.le_sub_one_of_lt (ha r)) |>.trans
      (sub_eq_add_neg _ _).symm
  funext r
  have h₂ := (smul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => nsmul_nonneg
    (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) (l - 1 - a r)).1 h₁ r
      (Finset.mem_univ r))).resolve_right (C.wordRoot_ne_zero w r)
  have := ha r
  omega

omit [DecidableEq I] in
/-- An element of the root lattice that has a negative form with all positive roots. -/
theorem exists_latticeForm_wordRoot_neg (hC : C.IsFiniteType) (hw : C.IsReducedWord w) :
    ∃ y, ∀ r, C.latticeForm (C.wordRoot w r) y < 0 := by
  classical
  let β : I →₀ ℤ := equivFunOnFinite.symm (C.cartan.adjugate.mulVec 1)
  have hβ (i : I) : C.simpleCoroot i β = C.cartan.det := by
    have h := congrFun (Matrix.mulVec_mulVec (1 : I → ℤ) C.cartan C.cartan.adjugate) i
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    rw [CartanDatum.simpleCoroot_eq_sum]
    refine (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (h.trans ?_)
    simp
  have hform (α : I →₀ ℤ) : C.latticeForm α (-β) = -∑ i, α i * (C.d i * C.cartan.det) := by
    conv_lhs => rw [← univ_sum_single α]
    rw [map_sum, AddMonoidHom.finsetSum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.latticeForm_single_left, map_neg, hβ]
    ring
  refine ⟨-β, fun r => ?_⟩
  have h₀ := CartanDatum.IsReducedWord.wordRoot_nonneg C hw r
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (C.wordRoot_ne_zero w r)
  have hd (i) : (0 : ℤ) < C.d i * C.cartan.det :=
    mul_pos (by exact_mod_cast C.d_pos i) hC.det_cartan_pos
  rw [hform, neg_lt_zero]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h₀ j) (hd j).le)
    ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (h₀ i) (Ne.symm hi)) (hd i)⟩

/-- The monomials are homogeneous. -/
theorem specMonomial_mem_specPart (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (p) : specMonomial hC hg hw p ∈
      specPart hg (C.wordWeight w p.2.2 - C.wordWeight w p.1) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  set γ := C.wordWeight w p.2.2 - C.wordWeight w p.1
  let S (γ : I →₀ ℤ) : Set ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
    {p | C.wordWeight w p.2.2 - C.wordWeight w p.1 = γ}
  have hle (γ) : specPart hg γ ≤ Submodule.span k (b '' S γ) :=
    hb ▸ specPart_le_span_specMonomial hC hg hw γ
  have htop : specMonomial hC hg hw p ∈ specPart hg γ ⊔ ⨆ (γ') (_ : γ' ≠ γ), specPart hg γ' := by
    rw [← iSup_split_single, iSup_specPart]
    trivial
  obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 htop
  have hcompl : ⨆ (γ') (_ : γ' ≠ γ), specPart hg γ' ≤ Submodule.span k (b '' (S γ)ᶜ) :=
    iSup₂_le fun γ' hγ' => (hle γ').trans (Submodule.span_mono (Set.image_mono fun p hp hp' =>
      hγ' (hp.symm.trans hp')))
  have ht₂ : t ∈ Submodule.span k (b '' S γ) := by
    rw [← add_sub_cancel_left y t, hyt]
    exact sub_mem (Submodule.subset_span ⟨p, rfl, congrFun hb p⟩) (hle γ hy)
  rw [← hyt, Submodule.disjoint_def.1 (b.linearIndependent.disjoint_span_image
    disjoint_compl_right) t ht₂ (hcompl ht), add_zero]
  exact hy

/-- **Products of monomials in the lowest depth.** -/
theorem specMonomial_mul_sub_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) (χ : (I →₀ ℤ) → k) {a b : Fin w.length → ℕ}
    (hab : C.wordWeight w (a + b) = C.wordWeight w fun _ => l - 1)
    (hlex : toLex (a + b) ≤ toLex fun _ => l - 1) : ∃ c : k, c ≠ 0 ∧
      specMonomial hC hg hw (a, 0, 0) * specMonomial hC hg hw (b, 0, 0) -
        c • specMonomial hC hg hw (a + b, 0, 0) ∈ vermaIdeal C ζ w l χ := by
  obtain ⟨B, hB⟩ := exists_basis_specMonomial hC hg hw
  have h₁ := specMonomial_mul_sub_mem hC hg hw (a, 0, 0) (b, 0, 0)
  set c : k := ((ζ ^ dckTwist C w (a, 0, 0) (b, 0, 0) : kˣ) : k)
  have hp : ((a, 0, 0) : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) + (b, 0, 0) =
    (a + b, 0, 0) := by simp
  rw [hp] at h₁
  refine ⟨c, Units.ne_zero _, ?_⟩
  set x := specMonomial hC hg hw (a, 0, 0) * specMonomial hC hg hw (b, 0, 0) -
    c • specMonomial hC hg hw (a + b, 0, 0)
  have h₂ : x ∈ specPart hg (-C.wordWeight w fun _ => l - 1) := by
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have h := mul_mem_specPart hg (specMonomial_mem_specPart hC hg hw (a, 0, 0))
        (specMonomial_mem_specPart hC hg hw (b, 0, 0))
      rwa [map_zero, zero_sub, zero_sub, ← neg_add, ← map_add, hab] at h
    · have h := specMonomial_mem_specPart hC hg hw (a + b, 0, 0)
      rwa [map_zero, zero_sub, hab] at h
  replace h₂ := specPart_le_span_specMonomial hC hg hw _ h₂
  rw [← hB, B.mem_span_image] at h₁ h₂
  rw [← B.linearCombination_repr x, linearCombination_apply]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_of_tower_mem _ _ ?_
  rw [hB]
  refine (specMonomial_mem_or_sub_smul_mem_vermaIdeal hC hg hl hodd hd hζ hw χ p).resolve_right
    fun ⟨h₃, h₄, _⟩ => ?_
  have h₅ : C.wordWeight w p.1 = C.wordWeight w fun _ => l - 1 := by
    have h : C.wordWeight w p.2.2 - C.wordWeight w p.1 = _ := h₂ hp
    rwa [h₃, map_zero, zero_sub, neg_inj] at h
  have h₆ := eq_of_wordWeight_eq hw.1 h₄ h₅
  rcases h₁ hp with h | ⟨-, h | ⟨-, h⟩⟩
  · refine h.ne ?_
    simp [dckHeight, h₃, h₅, hab]
  · exact h.not_ge (h₆ ▸ hlex)
  · exact h.ne (congrArg toLex h₃)

/-- Homogeneous elements modulo the left ideal of a baby Verma module. -/
theorem exists_sub_linearCombination_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) (χ : (I →₀ ℤ) → k) {δ : I →₀ ℤ}
    {x : deConciniKacSpecialization k C ζ} (hx : x ∈ specPart hg (-δ)) :
    ∃ f : (Fin w.length → ℕ) →₀ k, (∀ a ∈ f.support, (∀ r, a r < l) ∧ C.wordWeight w a = δ) ∧
      x - linearCombination k (fun a => specMonomial hC hg hw (a, 0, 0)) f ∈
        vermaIdeal C ζ w l χ := by
  let S : Set (Fin w.length → ℕ) := {a | (∀ r, a r < l) ∧ C.wordWeight w a = δ}
  have hle : specPart hg (-δ) ≤ (vermaIdeal C ζ w l χ).restrictScalars k ⊔
      Submodule.span k ((fun a => specMonomial hC hg hw (a, 0, 0)) '' S) := by
    refine (specPart_le_span_specMonomial hC hg hw _).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, rfl⟩
    rcases specMonomial_mem_or_sub_smul_mem_vermaIdeal hC hg hl hodd hd hζ hw χ p with
      h | ⟨h, ha, h'⟩
    · exact Submodule.mem_sup_left h
    · rw [SetLike.mem_coe, ← sub_add_cancel (specMonomial hC hg hw p)
        (χ p.2.1 • specMonomial hC hg hw (p.1, 0, 0))]
      refine Submodule.add_mem_sup h' (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨p.1, ⟨ha, ?_⟩, rfl⟩))
      have hp' : C.wordWeight w p.2.2 - C.wordWeight w p.1 = -δ := hp
      rwa [h, map_zero, zero_sub, neg_inj] at hp'
  obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  obtain ⟨f, hf, rfl⟩ := (mem_span_image_iff_linearCombination k).1 ht
  exact ⟨f, fun a ha => hf ha, by rwa [add_sub_cancel_right]⟩

/-- **Every homogeneous vector of a baby Verma module leads to the lowest depth.** -/
theorem exists_specMonomial_mul_sub_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) (χ : (I →₀ ℤ) → k) {δ : I →₀ ℤ}
    {x : deConciniKacSpecialization k C ζ} (hx : x ∈ specPart hg (-δ))
    (hx' : x ∉ vermaIdeal C ζ w l χ) :
    ∃ y ∈ specPart hg (δ - C.wordWeight w fun _ => l - 1),
      y * x - specMonomial hC hg hw (fun _ => l - 1, 0, 0) ∈ vermaIdeal C ζ w l χ := by
  obtain ⟨f, hf, hxf⟩ :=
    exists_sub_linearCombination_mem_vermaIdeal hC hg hl hodd hd hζ hw χ hx
  have hf₀ : f.support.Nonempty := by
    refine support_nonempty_iff.2 fun h => hx' ?_
    rwa [h, map_zero, sub_zero] at hxf
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun a => toLex a) hf₀
  let b : Fin w.length → ℕ := fun r => l - 1 - a r
  have hba : b + a = fun _ => l - 1 := funext fun r => by
    have := (hf a ha).1 r
    simp only [b, Pi.add_apply]
    omega
  let J := (vermaIdeal C ζ w l χ).restrictScalars k
  let M (a : Fin w.length → ℕ) := specMonomial hC hg hw (a, 0, 0)
  have key (a') (ha' : a' ∈ f.support) : ∃ c : k, (a' = a → c ≠ 0) ∧ (a' ≠ a → c = 0) ∧
      M b * M a' - c • M (fun _ => l - 1) ∈ J := by
    have hwt : C.wordWeight w (b + a') = C.wordWeight w fun _ => l - 1 := by
      rw [← hba, map_add, map_add, (hf a ha).2, (hf a' ha').2]
    obtain ⟨c, hc, h⟩ := specMonomial_mul_sub_mem_vermaIdeal hC hg hl hodd hd hζ hw χ hwt
      (hba ▸ add_le_add_right (hmax a' ha') (toLex b))
    by_cases haa : a' = a
    · exact ⟨c, fun _ => hc, fun h => (h haa).elim, by rwa [haa, hba, ← haa] at h⟩
    · refine ⟨0, fun h => (haa h).elim, fun _ => rfl, ?_⟩
      have h₁ : M (b + a') ∈ J :=
        (specMonomial_mem_or_sub_smul_mem_vermaIdeal hC hg hl hodd hd hζ hw χ _).resolve_right
          fun ⟨_, h₂, _⟩ => haa (add_left_cancel ((eq_of_wordWeight_eq hw.1 h₂ hwt).trans hba.symm))
      have h₂ := add_mem h (J.smul_mem c h₁)
      rwa [zero_smul, sub_zero, ← sub_add_cancel (M b * M a') (c • M (b + a'))]
  choose! c hc hc' hcJ using key
  have h₁ : M b * linearCombination k M f - (f a * c a) • M (fun _ => l - 1) ∈ J := by
    have h₂ (a') (ha' : a' ∈ f.support) : J.mkQ (M b * f a' • M a') =
        (f a' * c a') • J.mkQ (M fun _ => l - 1) := by
      rw [mul_smul_comm, map_smul, mul_smul, ← map_smul J.mkQ (c a')]
      exact congrArg _ ((Submodule.Quotient.eq J).2 (hcJ a' ha'))
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
      linearCombination_apply, Finsupp.sum, Finset.mul_sum, map_sum, Finset.sum_eq_single a,
      h₂ a ha, map_smul]
    · exact fun a' ha' h => by rw [h₂ a' ha', hc' a' ha' h, mul_zero, zero_smul]
    · exact fun h => (h ha).elim
  have hne : f a * c a ≠ 0 := mul_ne_zero (mem_support_iff.1 ha) (hc a ha rfl)
  refine ⟨(f a * c a)⁻¹ • M b, Submodule.smul_mem _ _ ?_, ?_⟩
  · have h₂ := specMonomial_mem_specPart hC hg hw (b, 0, 0)
    rwa [map_zero, zero_sub, show -C.wordWeight w b = δ - C.wordWeight w fun _ => l - 1 by
      rw [← hba, map_add, (hf a ha).2, sub_add_cancel_right]] at h₂
  · have h₂ := add_mem (Ideal.mul_mem_left _ (M b) hxf) h₁
    rw [mul_sub, sub_add_sub_cancel] at h₂
    have h₃ := J.smul_mem (f a * c a)⁻¹ h₂
    rwa [smul_sub, inv_smul_smul₀ hne, ← smul_mul_assoc] at h₃

/-- **The lowest vector leads back to the highest one** at a regular point of the torus. -/
theorem exists_mul_specMonomial_sub_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {ψ : Multiplicative (I →₀ ℤ) →* kˣ}
    (hψ : ∀ β : I →₀ ℤ, ⇑β ∈ C.roots → (ψ (ofAdd β) : k) ^ (2 * l) ≠ 1) :
    ∃ x ∈ specPart hg (C.wordWeight w fun _ => l - 1),
      x * specMonomial hC hg hw (fun _ => l - 1, 0, 0) - 1 ∈
        vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k) := by
  obtain ⟨L, _, _, ρ, P, v, hP, htop, h, h0, hv, hdep, hJ⟩ := exists_babyVerma
    (χ := fun μ => (ψ (ofAdd μ) : k)) hC hg hl hodd hd hζ hw (by simp) fun μ ν => by
      rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨M, _, _, ρ', P', v', hP', hs', h', hM⟩ := h.exists_isGradedSimple hg hP h0 hv
  obtain ⟨y, hy⟩ := exists_latticeForm_wordRoot_neg hC hw.1
  have hint (β) (hβ : IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) β) : False := hψ β hβ.1 hβ.2
  obtain ⟨γ, t, hγ, ht, -, ht'⟩ := h'.exists_depth hC hg hl hodd hd hζ hw (y₀ := y) y
    (w := AddMonoidHom.id _) Function.injective_id (fun _ => rfl) hP' hs' ψ (A := 0)
    fun β hβ => (hint β hβ).elim
  obtain ⟨x, hx, x', hx', hxx⟩ := hM γ hγ
  have hxv : ρ x v ≠ 0 := fun h₁ => h.ne_zero <| by
    rw [← hxx, map_mul, Module.End.mul_apply, h₁, map_zero]
  have hxP : ρ x v ∈ P γ := hP.apply_mem hg hx (by simpa using h.mem)
  -- the depth is the lowest one
  obtain ⟨n, hn, rfl⟩ := hdep γ fun h₁ => hxv ((Submodule.mem_bot k).1 (h₁ ▸ hxP))
  have hn' (r) : n r = l - 1 := by
    have h₁ : ∑ r, ((l : ℤ) - 1 - n r) * -C.latticeForm (C.wordRoot w r) y = 0 := by
      rw [ht' fun β hβ => (hint β hβ).elim, sub_zero, AddMonoidHom.zero_apply, add_zero, sub_zero,
        mul_assoc] at ht
      have h₂ : C.latticeForm (∑ r, n r • C.wordRoot w r) y = (l - 1) * C.negativeSum w y := by
        exact_mod_cast mul_left_cancel₀ two_ne_zero ht
      rw [map_sum, AddMonoidHom.finsetSum_apply, CartanDatum.negativeSum, Finset.mul_sum,
        ← sub_eq_zero, ← Finset.sum_sub_distrib] at h₂
      rw [← h₂]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [min_eq_left (hy r).le, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      ring
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (by
      have := hn r; omega) (neg_nonneg.2 (hy r).le)).1 h₁ r (Finset.mem_univ r)
    have h₃ := (mul_eq_zero.1 h₂).resolve_right (neg_ne_zero.2 (hy r).ne)
    omega
  obtain rfl : n = fun _ => l - 1 := funext hn'
  rw [← CartanDatum.wordWeight_apply] at hx hx'
  obtain ⟨f, hf, hxf⟩ := exists_sub_linearCombination_mem_vermaIdeal hC hg hl hodd hd hζ hw
    (fun μ => (ψ (ofAdd μ) : k)) hx
  have hf' : linearCombination k (fun a => specMonomial hC hg hw (a, 0, 0)) f =
      f (fun _ => l - 1) • specMonomial hC hg hw (fun _ => l - 1, 0, 0) := by
    rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_single fun _ => l - 1]
    · exact fun a ha h => (h (eq_of_wordWeight_eq hw.1 (hf a ha).1 (hf a ha).2)).elim
    · exact fun h => by rw [notMem_support_iff.1 h, zero_smul]
  refine ⟨f (fun _ => l - 1) • x', Submodule.smul_mem _ _ hx', ?_⟩
  have h₁ : x' * x - 1 ∈ vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k) := (hJ _).1 (by
    rw [map_sub, LinearMap.sub_apply, hxx, map_one, Module.End.one_apply, sub_self])
  have h₂ := sub_mem h₁ (Ideal.mul_mem_left _ x' hxf)
  rwa [hf', mul_sub, sub_sub_sub_comm, sub_self, zero_sub, neg_sub, mul_smul_comm,
    ← smul_mul_assoc] at h₂

/-- The baby Verma module at a regular point is simple, in terms of its left ideal. -/
theorem exists_mul_sub_one_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {ψ : Multiplicative (I →₀ ℤ) →* kˣ}
    (hψ : ∀ β : I →₀ ℤ, ⇑β ∈ C.roots → (ψ (ofAdd β) : k) ^ (2 * l) ≠ 1)
    {x : deConciniKacSpecialization k C ζ}
    (hx : x ∉ vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k)) :
    ∃ y, y * x - 1 ∈ vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k) := by
  obtain ⟨L, _, _, ρ, P, v, hP, htop, h, h0, hv, hdep, hJ⟩ := exists_babyVerma
    (χ := fun μ => (ψ (ofAdd μ) : k)) hC hg hl hodd hd hζ hw (by simp) fun μ ν => by
      rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨e, he₀, he₁, he⟩ := exists_mul_sub_mem_vermaIdeal hC hg hl hodd hd hζ hw (ψ := ψ)
    ⟨0, fun β hβ => (hψ β hβ.1 hβ.2).elim⟩
  set J := vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k)
  -- `e` kills the other depths
  have hG {γ : I →₀ ℤ} (hγ : γ ≠ 0) {u : deConciniKacSpecialization k C ζ}
      (hu : u ∈ specPart hg γ) : e * u ∈ J := by
    obtain ⟨c, hc⟩ := he u
    have h₁ := (hJ _).2 hc
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, AlgHom.commutes, Module.algebraMap_end_apply]
      at h₁
    have h₂ : ρ (e * u) v ∈ P (-γ) :=
      hP.apply_mem hg (γ := γ) (by simpa using mul_mem_specPart hg he₀ hu) (by simpa using h.mem)
    refine (hJ _).1 (Submodule.disjoint_def.1 (hP.iSupIndep.pairwiseDisjoint (neg_ne_zero.2 hγ))
      _ h₂ ?_)
    rw [h₁]
    exact Submodule.smul_mem _ c h.mem
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1
    (iSup_specPart hg ▸ Submodule.mem_top)
  obtain ⟨γ, hγ, hfγ⟩ : ∃ γ ∈ f.support, f γ ∉ J := by
    by_contra! h₁
    exact hx (sum_mem h₁)
  obtain ⟨y₁, hy₁, h₁⟩ := exists_specMonomial_mul_sub_mem_vermaIdeal hC hg hl hodd hd hζ hw
    (fun μ => (ψ (ofAdd μ) : k)) (δ := -γ) (x := f γ) (by simpa using hf γ) hfγ
  obtain ⟨y₂, hy₂, h₂⟩ := exists_mul_specMonomial_sub_mem_vermaIdeal hC hg hl hodd hd hζ hw hψ
  have hy : y₂ * y₁ ∈ specPart hg (-γ) := by simpa using mul_mem_specPart hg hy₂ hy₁
  have h₃ : y₂ * y₁ * f γ - 1 ∈ J := by
    have := add_mem (Ideal.mul_mem_left _ y₂ h₁) h₂
    rwa [mul_sub, sub_add_sub_cancel, ← mul_assoc] at this
  refine ⟨e * (y₂ * y₁), ?_⟩
  rw [Finsupp.sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ hγ, add_sub_right_comm]
  refine add_mem ?_ (sum_mem fun γ' hγ' => ?_)
  · have := add_mem (Ideal.mul_mem_left _ e h₃) he₁
    rwa [mul_sub, mul_one, sub_add_sub_cancel, ← mul_assoc] at this
  · rw [mul_assoc]
    exact hG (fun h₄ => (Finset.mem_erase.1 hγ').1 (neg_add_eq_zero.1 h₄).symm)
      (mul_mem_specPart hg hy (hf γ'))

/-- **Baby Verma modules at regular points are simple**, also over extensions of the scalars. -/
theorem exists_apply_eq_smul_of_regular (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {ψ : Multiplicative (I →₀ ℤ) →* kˣ}
    (hψ : ∀ β : I →₀ ℤ, ⇑β ∈ C.roots → (ψ (ofAdd β) : k) ^ (2 * l) ≠ 1) {κ M : Type*} [Field κ]
    [Algebra k κ] [AddCommGroup M] [Module κ M] [Module k M] [IsScalarTower k κ M]
    (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End κ M) {v : M}
    (hJ : ∀ x ∈ vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k), ρ x v = 0)
    (hv : Submodule.span κ (Set.range fun x => ρ x v) = ⊤) {z : M} (hz : z ≠ 0) :
    ∃ x, ∃ c : κ, c ≠ 0 ∧ ρ x z = c • v := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    refine hz ((Submodule.mem_bot κ).1 ?_)
    rw [← Submodule.span_zero_singleton κ]
    exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; simp) (hv.ge trivial)
  obtain ⟨e, -, he₁, he⟩ := exists_mul_sub_mem_vermaIdeal hC hg hl hodd hd hζ hw (ψ := ψ)
    ⟨0, fun β hβ => (hψ β hβ.1 hβ.2).elim⟩
  set J := vermaIdeal C ζ w l fun μ => (ψ (ofAdd μ) : k)
  choose φ hφ using he
  -- the expansion of `z` for a basis of `κ`
  let b := Module.Basis.ofVectorSpace k κ
  let T : deConciniKacSpecialization k C ζ →ₗ[k] M :=
    { toFun := fun x => ρ x v
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  obtain ⟨t, rfl⟩ : z ∈ LinearMap.range (T.liftBaseChange κ) := by
    rw [LinearMap.range_liftBaseChange]
    exact hv.ge trivial
  obtain ⟨f, rfl⟩ := TensorProduct.eq_repr_basis_left b t
  have hf : T.liftBaseChange κ (f.sum fun i x => b i ⊗ₜ x) = ∑ i ∈ f.support, b i • ρ (f i) v := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.liftBaseChange_tmul ..
  rw [hf] at hz ⊢
  obtain ⟨i, hi, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨y, hy⟩ := exists_mul_sub_one_mem_vermaIdeal hC hg hl hodd hd hζ hw hψ (x := f i)
    fun h => hz (by rw [hJ _ h, smul_zero])
  have hφ' (x) : ρ (e * x) v = φ x • v := by
    have h₁ := hJ _ (hφ x)
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero, AlgHom.commutes, Module.algebraMap_end_apply]
      at h₁
  refine ⟨e * y, ∑ j ∈ f.support, φ (y * f j) • b j, fun h₁ => ?_, ?_⟩
  · have h₂ := linearIndependent_iff'.1 b.linearIndependent _ _ h₁ i hi
    have h₃ := hJ _ (add_mem (Ideal.mul_mem_left _ e hy) he₁)
    rw [mul_sub, mul_one, sub_add_sub_cancel, map_sub, LinearMap.sub_apply, hφ', h₂, zero_smul,
      map_one, Module.End.one_apply, zero_sub, neg_eq_zero] at h₃
    exact hv₀ h₃
  · rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, mul_assoc, hφ', smul_assoc, smul_comm]

end Uq

end QuantumGroup

end
