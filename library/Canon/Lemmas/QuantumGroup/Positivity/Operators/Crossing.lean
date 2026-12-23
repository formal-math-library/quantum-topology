import Canon.Lemmas.QuantumGroup.Positivity.Operators.Young
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Lift
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Entries
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Shift

/-!
# Products of crossings

A layout is a placing of the coloured variables that is increasing on each colour.  For layouts
`p`, `p'` and a colour preserving permutation `u`, a product of crossings along the permutation
`p' u p⁻¹` of the places lifts from the line product of `p` to that of `p'`, and its leading term
is `T ∂_u` with `T` the product of the roots of the entries of `p'` that are no entries of
`p u⁻¹`.

* `QuantumGroup.PositivityRoute.Young.exists_crossingProduct`: the products of crossings.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {J : Type*} [LinearOrder J]
  (c : Fin (n + 1) → J) (a : J → J → ℕ)

/-- The places of each colour increase with the variable. -/
def IsLayout (p : Perm (Fin (n + 1))) : Prop := ∀ x y, c x = c y → x < y → p x < p y

/-- The entries of `p'` that are no entries of `p u⁻¹`. -/
def leadingSet (p p' u : Perm (Fin (n + 1))) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  entries c p' \ entries c ⇑(p * u⁻¹)

/-- The degree shift of a product of crossings. -/
def crossingShift (p p' u : Perm (Fin (n + 1))) : ℤ :=
  (∑ z ∈ leadingSet c p p' u, a (c z.1) (c z.2) : ℕ) - Perm.coxeterLength n u

variable {c} in
/-- For two layouts, the places change in no way only for the identity. -/
theorem IsLayout.eq_one (hc : Monotone c) {p p' u : Perm (Fin (n + 1))} (hp : IsLayout c p)
    (hp' : IsLayout c p') (hu : IsPreserving c u) (h : p' * u * p⁻¹ = 1) : u = 1 := by
  by_contra h1
  obtain ⟨i, he, hl, -⟩ := exists_preserving_descent c hc hu h1
  have hd := descent_of_coxeterLength n i u hl
  have hcol : ∀ x, c (u⁻¹ x) = c x := fun x => by
    conv_rhs => rw [← apply_inv_apply n u x, hu]
  have h' : p' * u = p := mul_inv_eq_one.1 h
  have h2 := hp _ _ (by rw [hcol, hcol, he]) hd
  rw [← h', Perm.mul_apply, Perm.mul_apply, apply_inv_apply, apply_inv_apply] at h2
  exact lt_asymm h2 (hp' _ _ he Fin.castSucc_lt_succ)

/-- Membership in the entries after exchanging two neighbouring places. -/
theorem mem_entries_coxeterGen_mul (j : Fin n) (p : Perm (Fin (n + 1)))
    (z : Fin (n + 1) × Fin (n + 1)) :
    z ∈ entries c ⇑(Perm.coxeterGen n j * p) ↔ c z.1 < c z.2 ∧
      ((p z.1 = j.castSucc ∧ p z.2 = j.succ) ∨
        (p z.2 < p z.1 ∧ ¬(p z.2 = j.castSucc ∧ p z.1 = j.succ))) := by
  rw [mem_entries, Perm.mul_apply, Perm.mul_apply, coxeterGen_lt_iff]

/-- The leading sets of a product of crossings after exchanging two places of different colours:
the pair that changes is an entry of `p u⁻¹` exactly when it is one after the exchange. -/
theorem leadingSet_eq_union {j : Fin n} {p p' u : Perm (Fin (n + 1))}
    (hq : (p * u⁻¹) (p'⁻¹ j.succ) < (p * u⁻¹) (p'⁻¹ j.castSucc)) :
    leadingSet c p p' u =
        (entries c p' \ entries c ⇑(Perm.coxeterGen n j * p')) ∪
          leadingSet c p (Perm.coxeterGen n j * p') u ∧
      Disjoint (entries c p' \ entries c ⇑(Perm.coxeterGen n j * p'))
        (leadingSet c p (Perm.coxeterGen n j * p') u) := by
  constructor
  · ext ⟨x, y⟩
    simp only [leadingSet, Finset.mem_union, Finset.mem_sdiff, mem_entries_coxeterGen_mul]
    simp only [mem_entries]
    by_cases hU : p' x = j.castSucc ∧ p' y = j.succ
    · have hx : p'⁻¹ j.castSucc = x := Perm.inv_eq_iff_eq.2 hU.1.symm
      have hy : p'⁻¹ j.succ = y := Perm.inv_eq_iff_eq.2 hU.2.symm
      rw [hx, hy] at hq
      have : ¬p' y < p' x := by rw [hU.1, hU.2]; exact lt_asymm Fin.castSucc_lt_succ
      tauto
    · by_cases hV : p' y = j.castSucc ∧ p' x = j.succ
      · have hy : p'⁻¹ j.castSucc = y := Perm.inv_eq_iff_eq.2 hV.1.symm
        have hx : p'⁻¹ j.succ = x := Perm.inv_eq_iff_eq.2 hV.2.symm
        rw [hx, hy] at hq
        have := lt_asymm hq
        tauto
      · tauto
  · rw [Finset.disjoint_left]
    intro z hz hz'
    exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_sdiff.1 hz').1

variable {c} in
/-- The products of crossings: for a colour preserving permutation `u`, an operator from the
layout `p` to the layout `p'` with leading term `T ∂_u`. -/
theorem exists_crossingProduct (hc : Monotone c) {p p' u : Perm (Fin (n + 1))}
    (hp : IsLayout c p) (hp' : IsLayout c p') (hu : IsPreserving c u) :
    ∃ ψ : Module.End R (MvPolynomial (Fin (n + 1)) R),
      Lifts {s : MvPolynomial (Fin (n + 1)) R | IsColourSymmetric c s}
        (lineProduct c a (entries c p))
        (lineProduct c a (entries c p')) ψ ∧
      ShiftsDegree ψ (crossingShift c a p p' u) ∧
      ψ - rootProduct (R := R) c a (leadingSet c p p' u) • divDiffOfPerm R u ∈
        below R c (Perm.coxeterLength n u) := by
  induction hk : inversionCount n (p' * u * p⁻¹) using Nat.strong_induction_on
    generalizing p' u with
  | _ k ih =>
    by_cases h1 : p' * u * p⁻¹ = 1
    · obtain rfl := hp.eq_one hc hp' hu h1
      rw [mul_one, mul_inv_eq_one] at h1
      subst h1
      refine ⟨1, Lifts.one, ?_, ?_⟩
      · simpa [crossingShift, leadingSet, coxeterLength_one] using ShiftsDegree.one
      · simp [leadingSet, rootProduct, divDiffOfPerm_one]
    obtain ⟨j, hj⟩ := exists_descent n _ h1
    have hπ : inversionCount n (Perm.coxeterGen n j * (p' * u * p⁻¹)) < k := by
      have := inversionCount_coxeterGen_mul_of_gt n j _ hj
      omega
    simp only [mul_inv_rev, inv_inv, Perm.mul_apply] at hj
    set x := p'⁻¹ j.castSucc with hx
    set y := p'⁻¹ j.succ with hy
    have hpx : p' x = j.castSucc := apply_inv_apply n p' _
    have hpy : p' y = j.succ := apply_inv_apply n p' _
    have hne : ∀ z w, c z = c w → z < w → ¬(p' z = j.succ ∧ p' w = j.castSucc) := fun z w e l h =>
      lt_asymm (hp' z w e l) (by rw [h.1, h.2]; exact Fin.castSucc_lt_succ)
    by_cases hxy : c x = c y
    · have hlt : x < y := by
        rcases lt_trichotomy x y with h | h | h
        · exact h
        · exact absurd (congrArg p' h) (by rw [hpx, hpy]; exact (Fin.castSucc_lt_succ).ne)
        · exact absurd ⟨hpy, hpx⟩ (hne y x hxy.symm h)
      obtain ⟨i, hix, hiy⟩ : ∃ i : Fin n, i.castSucc = x ∧ i.succ = y := by
        have hxn : (x : ℕ) < n := by have := y.2; have : (x : ℕ) < y := hlt; omega
        refine ⟨⟨x, hxn⟩, Fin.ext rfl, ?_⟩
        rcases lt_trichotomy (⟨x, hxn⟩ : Fin n).succ y with h | h | h
        · exfalso
          have hxz : x < (⟨x, hxn⟩ : Fin n).succ := Fin.castSucc_lt_succ (i := ⟨x, hxn⟩)
          have he : c x = c (⟨x, hxn⟩ : Fin n).succ :=
            le_antisymm (hc hxz.le) (hxy ▸ hc h.le)
          have h2 := hp' _ _ he hxz
          have h3 := hp' _ _ (he.symm.trans hxy) h
          rw [hpx] at h2
          rw [hpy] at h3
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h2 h3
          omega
        · exact h
        · have h' : (x : ℕ) < y := hlt
          simp only [Fin.lt_def, Fin.val_succ] at h
          omega
      have he : c i.castSucc = c i.succ := by rw [hix, hiy, hxy]
      have hs : IsPreserving c (Perm.coxeterGen n i) := (isPreserving_coxeterGen_iff c i).2 he
      have hps : p' * Perm.coxeterGen n i = Perm.coxeterGen n j * p' := by
        rw [Perm.coxeterGen_eq_swap, Perm.coxeterGen_eq_swap, mul_swap_eq_swap_mul, hix, hiy,
          hpx, hpy]
      have hd : u⁻¹ i.succ < u⁻¹ i.castSucc := by
        rw [hix, hiy]
        rcases lt_trichotomy (u⁻¹ y) (u⁻¹ x) with h | h | h
        · exact h
        · exact absurd (u⁻¹.injective h) hlt.ne'
        · refine absurd (hp _ _ ?_ h) (lt_asymm hj)
          rw [← hu (u⁻¹ x), ← hu (u⁻¹ y), apply_inv_apply, apply_inv_apply, hxy]
      have hl : Perm.coxeterLength n u = Perm.coxeterLength n (Perm.coxeterGen n i * u) + 1 := by
        have := inversionCount_coxeterGen_mul_of_gt n i u hd
        rw [hLenInv n, hLenInv n]
        omega
      obtain ⟨ψ, hψ, hdeg, hlead⟩ := ih _ hπ hp' (hs.mul hu)
        (by rw [← mul_assoc p', hps, mul_assoc, mul_assoc, mul_assoc])
      have hfix : (entries c p').map
          ((Perm.coxeterGen n i).prodCongr (Perm.coxeterGen n i)).toEmbedding =
            entries c p' := by
        rw [map_entries c _ hs]
        have hfun : ⇑p' ∘ ⇑(Perm.coxeterGen n i).symm = ⇑(Perm.coxeterGen n j * p') := by
          rw [← hps, Perm.coe_mul, Perm.coxeterGen_eq_swap, symm_swap]
        rw [hfun]
        ext ⟨z, w⟩
        rw [mem_entries_coxeterGen_mul, mem_entries]
        have hsame : ∀ {z w}, p' z = j.castSucc → p' w = j.succ → c z = c w := fun hz hw => by
          rw [show _ = x from p'.injective (hz.trans hpx.symm),
            show _ = y from p'.injective (hw.trans hpy.symm), hxy]
        constructor
        · rintro ⟨hcol, ⟨hz, hw⟩ | ⟨hlt', -⟩⟩
          · exact absurd (hsame hz hw) hcol.ne
          · exact ⟨hcol, hlt'⟩
        · exact fun h => ⟨h.1, Or.inr ⟨h.2, fun h' => h.1.ne' (hsame h'.1 h'.2)⟩⟩
      have hmap : (leadingSet c p p' (Perm.coxeterGen n i * u)).map
          ((Perm.coxeterGen n i).prodCongr (Perm.coxeterGen n i)).toEmbedding =
            leadingSet c p p' u := by
        rw [leadingSet, leadingSet, Finset.map_sdiff, hfix, map_entries c _ hs]
        congr 2
        funext z
        simp [Perm.coxeterGen_eq_swap, mul_inv_rev, Perm.mul_apply]
      refine ⟨divDiff R i * ψ, ?_, ?_, ?_⟩
      · have hD : divDiff R i = Soergel.demazure i.castSucc i.succ :=
          LinearMap.ext (divDiff_eq_demazure i)
        rw [hD]
        refine hψ.comp (Lifts.demazure (Fin.castSucc_lt_succ (i := i)).ne (fun s hs' => ?_)
          fun k => ?_)
        · rw [← Perm.coxeterGen_eq_swap]
          exact hs' _ hs
        · rw [← Perm.coxeterGen_eq_swap]
          conv_rhs => rw [← hfix, ← map_rename_lineProduct c a _ hs, Polynomial.coeff_map]
          rfl
      · have hD : divDiff R i = Soergel.demazure i.castSucc i.succ :=
          LinearMap.ext (divDiff_eq_demazure i)
        rw [hD]
        have hdeg' := (ShiftsDegree.demazure (R := R) (Fin.castSucc_lt_succ (i := i)).ne).mul hdeg
        convert hdeg' using 1
        rw [crossingShift, crossingShift, ← hmap, Finset.sum_map]
        simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          hs _]
        push_cast
        omega
      · have hT : rename (Perm.coxeterGen n i)
            (rootProduct (R := R) c a (leadingSet c p p' (Perm.coxeterGen n i * u))) =
              rootProduct c a (leadingSet c p p' u) := by
          rw [rename_rootProduct c a _ hs, hmap]
        have hDu : divDiff R i * divDiffOfPerm R (Perm.coxeterGen n i * u) =
            divDiffOfPerm R u := by
          rw [divDiff_mul_divDiffOfPerm, coxeterGen_mul_coxeterGen_mul, if_pos hl]
        set T := rootProduct (R := R) c a (leadingSet c p p' (Perm.coxeterGen n i * u)) with hTdef
        have h : divDiff R i * ψ - rootProduct (R := R) c a (leadingSet c p p' u) •
            divDiffOfPerm R u =
            divDiff R i * (ψ - T • divDiffOfPerm R (Perm.coxeterGen n i * u)) +
              divDiff R i T • divDiffOfPerm R (Perm.coxeterGen n i * u) := by
          refine LinearMap.ext fun f => ?_
          rw [← hDu, ← hT]
          simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.add_apply, smul_eq_mul, map_sub]
          rw [divDiff_mul]
          ring
        rw [h, hl]
        exact add_mem (divDiff_mul_mem_below c he hlead)
          (Submodule.smul_mem _ _ (divDiffOfPerm_mem_below c (hs.mul hu) (Nat.lt_succ_self _)))
    · have hp'' : IsLayout c (Perm.coxeterGen n j * p') := fun z w e l => by
        rw [Perm.mul_apply, Perm.mul_apply, coxeterGen_lt_iff]
        refine Or.inr ⟨hp' z w e l, fun h => hxy ?_⟩
        rwa [show z = x from p'.injective (h.1.trans hpx.symm),
          show w = y from p'.injective (h.2.trans hpy.symm)] at e
      obtain ⟨ψ, hψ, hdeg, hlead⟩ := ih _ hπ hp'' hu (by simp only [mul_assoc])
      obtain ⟨hunion, hdisj⟩ := leadingSet_eq_union (c := c) (j := j) (p := p) (p' := p') (u := u)
        (by rw [← hx, ← hy, Perm.mul_apply, Perm.mul_apply]; exact hj)
      set Z := entries c p' \ entries c ⇑(Perm.coxeterGen n j * p') with hZ
      set Z' := leadingSet c p (Perm.coxeterGen n j * p') u with hZ'
      refine ⟨LinearMap.mulLeft R (rootProduct c a Z) * ψ, ?_, ?_, ?_⟩
      · rw [← coeff_zero_lineProduct]
        exact hψ.comp (Lifts.mulLeft (lineProduct_dvd_mul c a _ _))
      · convert (ShiftsDegree.mulLeft (rootProduct_isHomogeneous (R := R) c a Z)).mul hdeg using 1
        rw [crossingShift, crossingShift, hunion, Finset.sum_union hdisj]
        push_cast
        ring
      · have h : LinearMap.mulLeft R (rootProduct c a Z) * ψ -
              rootProduct (R := R) c a (leadingSet c p p' u) • divDiffOfPerm R u =
            rootProduct (R := R) c a Z • (ψ - rootProduct (R := R) c a Z' • divDiffOfPerm R u) := by
          refine LinearMap.ext fun f => ?_
          have hprod : rootProduct (R := R) c a (leadingSet c p p' u) =
              rootProduct c a Z * rootProduct c a Z' := by
            rw [hunion]
            exact Finset.prod_union hdisj
          simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.mulLeft_apply, smul_eq_mul, hprod]
          ring
        rw [h]
        exact Submodule.smul_mem _ _ hlead

end QuantumGroup.PositivityRoute.Young

end
