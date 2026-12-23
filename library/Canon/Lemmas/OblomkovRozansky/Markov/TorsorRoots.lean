/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.MatrixFactorization.Equivariant.Commutator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic

/-!
# The roots of a first row

The roots `(k, 0, j)` of one copy `k` commute with each other and have the weight `-1` for the
first torus coordinate `t` of that copy, which fixes all others up to columns.  So a form fixed by
this coordinate has, on the monomials with `m` of these roots, coefficients of weight `t ^ m`, and
the total operator raises `m` only by the infinitesimal action of these roots: to the top of the
range where a form lives it is `rowDifferential`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.Root.firstRow`: these roots.
* `MatrixFactorization.Root.firstRowPart`: the roots of this kind of a monomial.
* `MatrixFactorization.rowTorus`: the first coordinate of the torus of a copy.
* `MatrixFactorization.BorelSpace.rowDifferential`: the part of the differential along these roots.

## Main results

* `MatrixFactorization.EquivariantFactorization.total_apply_of_firstRowPart`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace Root

/-- The root `(k, 0, j + 1)`. -/
def firstRow (k : Fin ℓ) : Fin n ↪ Root (n + 1) ℓ where
  toFun j := ⟨k, 0, j.succ, Fin.succ_pos j⟩
  inj' _ _ h := Fin.succ_injective _ (congrArg Root.col h)

theorem firstRow_strictMono (k : Fin ℓ) : StrictMono (firstRow (n := n) k) := fun i j h => by
  show Root.toLexTriple (firstRow k i) < Root.toLexTriple (firstRow k j)
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2
    (Or.inr ⟨rfl, Fin.succ_lt_succ_iff.2 h⟩)⟩)

theorem exists_firstRow_eq {k : Fin ℓ} {r : Root (n + 1) ℓ} (hk : r.copy = k) (h0 : r.row = 0) :
    ∃ j, firstRow k j = r := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt (h0 ▸ r.row_lt_col))
  exact ⟨j, Root.ext' hk.symm h0.symm hj⟩

theorem not_composes_firstRow (k : Fin ℓ) (i j : Fin n) :
    ¬(firstRow k i).Composes (firstRow k j) := fun h => Fin.succ_ne_zero i h.2

/-- The roots of the first row of a copy in a monomial. -/
def firstRowPart (k : Fin ℓ) (T : Finset (Root (n + 1) ℓ)) : Finset (Root (n + 1) ℓ) :=
  T.filter fun r => r.copy = k ∧ r.row = 0

theorem mem_firstRowPart {k : Fin ℓ} {T : Finset (Root (n + 1) ℓ)} {r : Root (n + 1) ℓ} :
    r ∈ firstRowPart k T ↔ r ∈ T ∧ r.copy = k ∧ r.row = 0 :=
  Finset.mem_filter

theorem map_firstRow_filter (k : Fin ℓ) (T : Finset (Root (n + 1) ℓ)) :
    (Finset.univ.filter fun j => firstRow k j ∈ T).map (firstRow k) = firstRowPart k T := by
  ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mem_firstRowPart]
  refine ⟨?_, fun ⟨hr, hk, h0⟩ => ?_⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, rfl, rfl⟩
  · obtain ⟨j, rfl⟩ := exists_firstRow_eq hk h0
    exact ⟨j, hr, rfl⟩

theorem firstRowPart_erase_of_not {k : Fin ℓ} {T : Finset (Root (n + 1) ℓ)} {r : Root (n + 1) ℓ}
    (h : ¬(r.copy = k ∧ r.row = 0)) : firstRowPart k (T.erase r) = firstRowPart k T := by
  ext a
  simp only [mem_firstRowPart, Finset.mem_erase]
  exact ⟨fun ha => ⟨ha.1.2, ha.2⟩, fun ha => ⟨⟨fun e => h (e ▸ ha.2), ha.1⟩, ha.2⟩⟩

theorem card_firstRowPart_le (k : Fin ℓ) (T : Finset (Root (n + 1) ℓ)) :
    (firstRowPart k T).card ≤ n := by
  rw [← map_firstRow_filter, Finset.card_map]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

end Root

open Root

/-- The first coordinate of the torus of a copy. -/
def rowTorus (k : Fin ℓ) (t : ℂˣ) : ScaledTorus (n + 1) ℓ :=
  (Pi.mulSingle k (Pi.mulSingle 0 t), 1)

theorem rootWeight_rowTorus (k : Fin ℓ) (t : ℂˣ) (r : Root (n + 1) ℓ) :
    rootWeight G r ((1 : G), rowTorus k t) = if r.copy = k ∧ r.row = 0 then t⁻¹ else 1 := by
  have hcol : r.col ≠ 0 := Fin.ne_zero_of_lt r.row_lt_col
  simp only [rootWeight, MonoidHom.coe_mk, OneHom.coe_mk, rowTorus, Prod.snd_one, inv_one, mul_one]
  by_cases hk : r.copy = k
  · subst hk
    by_cases h0 : r.row = 0
    · simp [h0, hcol]
    · simp [h0, hcol]
  · simp [hk]

theorem monomialWeight_rowTorus (k : Fin ℓ) (t : ℂˣ) (T : Finset (Root (n + 1) ℓ)) :
    monomialWeight G T ((1 : G), rowTorus k t) = t⁻¹ ^ (firstRowPart k T).card := by
  rw [monomialWeight, MonoidHom.finsetProd_apply]
  simp only [rootWeight_rowTorus, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    Root.firstRowPart]

theorem eq_zero_of_rowTorus_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (hm : m ≠ 0)
    {x : V} (h : ∀ t : ℂˣ, ((t⁻¹ ^ m : ℂˣ) : ℂ) • x = x) : x = 0 := by
  have h2 := h (Units.mk0 2 two_ne_zero)
  rw [← sub_eq_zero] at h2
  have e : ((((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ ^ m : ℂˣ) : ℂ) - 1) • x = 0 := by
    rwa [sub_smul, one_smul]
  refine (smul_eq_zero.1 e).resolve_left fun h0 => ?_
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, sub_eq_zero] at h0
  have := congrArg norm h0
  rw [norm_pow, norm_inv, norm_one, Complex.norm_ofNat] at this
  exact absurd this (pow_lt_one₀ (by norm_num) (by norm_num) hm).ne

namespace BorelSpace

variable {S : BorelSpace G R₀ (n + 1) ℓ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G (n + 1) ℓ) W}

variable (S) in
/-- The part of the differential along the roots of the first row of a copy. -/
def rowDifferential (ρ : Representation ℂ (EquivGroup G (n + 1) ℓ) W) (k : Fin ℓ)
    (m : Finset (Root (n + 1) ℓ) → S.Point → W) : Finset (Root (n + 1) ℓ) → S.Point → W :=
  ∑ j : Fin n, Forms.ext (firstRow k j) (S.lieForm ρ (firstRow k j) m)

theorem rowDifferential_apply (k : Fin ℓ) (m : Finset (Root (n + 1) ℓ) → S.Point → W)
    (T : Finset (Root (n + 1) ℓ)) (z : S.Point) :
    S.rowDifferential ρ k m T z = ∑ j ∈ Finset.univ.filter fun j => firstRow k j ∈ T,
      Forms.shuffle {firstRow k j} (T.erase (firstRow k j)) •
        S.lie ρ (firstRow k j) (m (T.erase (firstRow k j))) z := by
  simp only [rowDifferential, Finset.sum_apply, Forms.ext_apply, Finset.sum_filter, lieForm]

/-- On the monomials with more roots of the first row than a form has, the Chevalley–Eilenberg
differential is the part along these roots. -/
theorem ce_apply_of_firstRowPart {k : Fin ℓ} {d : ℕ}
    {m : Finset (Root (n + 1) ℓ) → S.Point → W}
    (hm : ∀ T, d < (firstRowPart k T).card → m T = 0) {T : Finset (Root (n + 1) ℓ)}
    (hT : d < (firstRowPart k T).card) : S.ce ρ m T = S.rowDifferential ρ k m T := by
  funext z
  have hlie0 : ∀ a, S.lie ρ a (0 : S.Point → W) = 0 := fun a => lie_zero a
  have hb : ∀ a, S.bracketForm a m T z = 0 := fun a => by
    simp only [bracketForm, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Forms.ext_apply]
    split_ifs with hp
    swap; · rfl
    rw [Forms.ext_apply]
    split_ifs with hq
    swap; · rw [smul_zero]
    set p : Root (n + 1) ℓ := Root.mk a.copy a.row j j.2.1
    set q : Root (n + 1) ℓ := Root.mk a.copy j a.col j.2.2
    show _ • _ • (if a ∈ (T.erase p).erase q then (0 : W) else _) = 0
    split_ifs with ha
    · rw [smul_zero, smul_zero]
    rw [hm _ ?_, Pi.zero_apply, smul_zero, smul_zero, smul_zero]
    have hq' : ¬(q.copy = k ∧ q.row = 0) := fun h =>
      (Fin.ne_zero_of_lt j.2.1) h.2
    by_cases hp' : p.copy = k ∧ p.row = 0
    · have e1 : firstRowPart k ((T.erase p).erase q) = (firstRowPart k T).erase p := by
        rw [firstRowPart_erase_of_not hq']
        exact Finset.filter_erase _ _ _
      have ha' : a ∈ firstRowPart k (insert a ((T.erase p).erase q)) :=
        mem_firstRowPart.2 ⟨Finset.mem_insert_self _ _, hp'⟩
      have e2 : firstRowPart k (insert a ((T.erase p).erase q)) =
          insert a ((firstRowPart k T).erase p) := by
        rw [← e1, Root.firstRowPart, Root.firstRowPart, Finset.filter_insert,
          if_pos (show a.copy = k ∧ a.row = 0 from hp')]
      have hpT : p ∈ firstRowPart k T := mem_firstRowPart.2 ⟨hp, hp'⟩
      have ha'' : a ∉ (firstRowPart k T).erase p := fun h =>
        ha (mem_firstRowPart.1 (e1.symm ▸ h)).1
      rw [e2, Finset.card_insert_of_notMem ha'', Finset.card_erase_add_one hpT]
      exact hT
    · have e : firstRowPart k (insert a ((T.erase p).erase q)) = firstRowPart k T := by
        rw [Root.firstRowPart, Finset.filter_insert,
          if_neg (show ¬(a.copy = k ∧ a.row = 0) from hp')]
        exact (firstRowPart_erase_of_not hq').trans (firstRowPart_erase_of_not hp')
      rw [e]
      exact hT
  show S.ceOn ρ Finset.univ m T z = _
  simp only [ceOn, Finset.sum_apply, Pi.sub_apply, hb, sub_zero, Finset.mem_univ,
    Finset.filter_true, Forms.ext_apply, lieForm]
  rw [rowDifferential_apply, Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => firstRow k j) (fun _ _ _ => Finset.mem_univ _)
    (fun i _ _ j _ _ h => (firstRow k).injective h) (fun r _ hr => ?_) fun j _ _ => rfl
  by_cases h : r.copy = k ∧ r.row = 0
  · obtain ⟨j, rfl⟩ := exists_firstRow_eq h.1 h.2
    exact ⟨j, Finset.mem_univ _, hr, rfl⟩
  · refine absurd ?_ hr
    split_ifs
    · rw [hm _ (by rw [firstRowPart_erase_of_not h]; exact hT), hlie0, Pi.zero_apply, smul_zero]
    · rfl

/-- A vector of regular maps killed by the infinitesimal action of a root is fixed by its
subgroup. -/
theorem mapRep_rootSubgroup_eq_self (hρ : IsRationalRep R₀ ρ) (a : Root (n + 1) ℓ)
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) (h0 : S.lie ρ a f = 0) (t : ℂ) :
    S.mapRep ρ (rootSubgroup a t) f = f := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hd : ∀ s, HasDerivAt (fun u => φ (S.mapRep ρ (rootSubgroup a u) f)) 0 s := fun s => by
    have h := hasDerivAt_curveDeriv (curve_mem hρ a hf)
      (φ.comp (S.mapRep ρ (rootSubgroup a s)))
    rw [show curveDeriv (fun t => S.mapRep ρ (rootSubgroup a t) f) = 0 from h0, map_zero] at h
    have h' := h.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
    rw [zero_mul] at h'
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show φ (S.mapRep ρ (rootSubgroup a u) f) =
      φ (S.mapRep ρ (rootSubgroup a s) (S.mapRep ρ (rootSubgroup a (u - s)) f))
    rw [← Module.End.mul_apply, ← map_mul, ← rootSubgroup_add, add_sub_cancel]
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [map_sub, this, rootSubgroup_zero, map_one, Module.End.one_apply, sub_self]

end BorelSpace

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ (n + 1) ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- When the differential has no roots of the first row, the total operator on the monomials with
more of them than a form has is the part along these roots. -/
theorem total_apply_of_firstRowPart {k : Fin ℓ}
    (hd : ∀ A, (firstRowPart k A).Nonempty → P.diff A = 0) {d : ℕ}
    {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : ∀ T, d < (firstRowPart k T).card → m T = 0) {T : Finset (Root (n + 1) ℓ)}
    (hT : d < (firstRowPart k T).card) : P.total m T = S.rowDifferential P.rep k m T := by
  have hact : S.act P.sign P.sign P.diff m T = 0 := by
    funext z
    simp only [act, Forms.mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun U hU => ?_
    by_cases hUk : (firstRowPart k U).Nonempty
    · rw [hd U hUk]
      simp
    · have e : firstRowPart k (T \ U) = firstRowPart k T := by
        ext a
        simp only [mem_firstRowPart, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ha =>
          hUk ⟨a, mem_firstRowPart.2 ⟨ha, h.2⟩⟩⟩, h.2⟩⟩
      rw [hm _ (by rw [e]; exact hT)]
      simp
  rw [EquivariantFactorization.total, totalOp, Pi.add_apply, hact, add_zero,
    ce_apply_of_firstRowPart hm hT]

end EquivariantFactorization

end MatrixFactorization
