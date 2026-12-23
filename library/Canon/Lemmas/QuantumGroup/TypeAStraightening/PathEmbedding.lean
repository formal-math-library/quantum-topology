/-
Injectivity of homomorphisms given by sums along two systems of paths.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.ExponentInjective

/-!
# Homomorphisms given by path sums

A homomorphism from a triangular algebra of type A to a quantum torus sends both kinds of
Chevalley generators to sums of monomials along two systems of paths, and the group-like elements
to monomials in the end points of the paths.  If the partial exponents of the paths have
coordinates as in `HasPathCoordinates`, the homomorphism is injective.  The lattice of the torus
may be a quotient by some combinations of end points, which gives the descent to the quotient by
central monomials.
-/

namespace QuantumGroup.TypeAStraightening

open Skein Skein.QuantumTorus

/-- The elements `E l` of a quantum torus are sums of monomials along paths with partial exponents
`P l r`: the weight grows along each path, monomials of distant paths commute and those of
neighbours q-commute with a power `±1` given by a triangular relation between the indices. -/
structure IsPathSum {k : Type*} [Field k] {t₀ : kˣ} {Λ : Type*} [AddCommGroup Λ]
    {ω : Λ →+ Λ →+ ℤ} (φ : Λ →+ ℤ) (q : k) (E : ℕ → QuantumTorus k t₀ ω) (P : ℕ → ℤ → Λ)
    (n : ℕ) : Prop where
  /-- There are monomials and a relation with all these properties. -/
  exists_monomials : ∃ (w : ℕ → ℤ → QuantumTorus k t₀ ω) (R : ℕ → ℤ → ℤ → Prop)
    (_ : ∀ l t r, Decidable (R l t r)),
      (∀ l t r, R l t r → r ≤ t) ∧ (∀ l i : ℕ, i ≤ l → l + 1 < n → R l i i) ∧
      (∀ l < n, ∀ r ∈ pathRange l, ∃ c : k, c ≠ 0 ∧ w l r = c • e t₀ ω (P l r)) ∧
      (∀ l < n, ∀ r ∈ pathRange l, ∀ r' ∈ pathRange l, r < r' → φ (P l r) < φ (P l r')) ∧
      (∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
        Commute (w l t) (w l' r)) ∧
      (∀ l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
        w (l + 1) r * w l t = (if R l t r then q else q⁻¹) • (w l t * w (l + 1) r)) ∧
      ∀ l < n, E l = ∑ r ∈ pathRange l, w l r

/-- An additive map commutes with top exponents. -/
theorem map_topExponent {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] (π : Λ →+ Λ')
    (P : ℕ → ℤ → Λ) (i d : ℕ) :
    topExponent (fun l r => π (P l r)) i d = π (topExponent P i d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [topExponent, topExponent, map_add, ih]

/-- The coefficient that a family of exponents gives to an interval, zero outside the range. -/
noncomputable def intervalCoeff (n : ℕ) (m : Fin (rootIndices n n).length → ℕ) (i d : ℕ) : ℤ :=
  ∑ p, if (rootIndices n n)[p] = (i, d) then (m p : ℤ) else 0

/-- The coefficient of a listed interval is its exponent. -/
theorem intervalCoeff_getElem (n : ℕ) (m : Fin (rootIndices n n).length → ℕ)
    (p : Fin (rootIndices n n).length) :
    intervalCoeff n m (rootIndices n n)[p].1 (rootIndices n n)[p].2 = m p := by
  rw [intervalCoeff, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · simp
  · intro p' _ hne
    rw [if_neg]
    intro h
    exact hne (Fin.ext ((nodup_rootIndices le_rfl).getElem_inj_iff.1 h))

/-- A combination over the listed intervals is a double sum with interval coefficients. -/
theorem sum_nsmul_topExponent {Λ : Type*} [AddCommGroup Λ] (P : ℕ → ℤ → Λ) (n : ℕ)
    (m : Fin (rootIndices n n).length → ℕ) :
    ∑ p, m p • topExponent P (rootIndices n n)[p].1 (rootIndices n n)[p].2 =
      pathCombination P n (intervalCoeff n m) 0 := by
  simp only [pathCombination, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [← sum_rootIndices fun x : ℕ × ℕ => intervalCoeff n m x.1 x.2 • topExponent P x.1 x.2]
  exact Finset.sum_congr rfl fun p _ => by rw [intervalCoeff_getElem, natCast_zsmul]

/-- **Independence of the images of triangular monomials.**  Let `g` send both kinds of generators
to path sums with partial exponents `π (P l r)` and `π (Q l r)` and `K a` to a monomial with
exponent `π (κ a)`, where `κ a` is a combination of end points and `π` kills only combinations of
end points and separates the `κ a`.  If `P`, `Q` have path coordinates, the images of the
triangular monomials are linearly independent. -/
theorem IsTriangular.linearIndependent_of_pathSum {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
    {G : Type*} [AddCommGroup G] {q q' : k} {E F : ℕ → A} {K : G → A} {n : ℕ}
    (h : IsTriangular q q' E F K n) (hq : q ^ 2 ≠ 1) (hq' : q' ^ 2 ≠ 1)
    {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {t₀ : kˣ} {ω : Λ' →+ Λ' →+ ℤ}
    {φ : Λ' →+ ℤ} (g : A →ₐ[k] QuantumTorus k t₀ ω) (π : Λ →+ Λ') {P Q : ℕ → ℤ → Λ}
    (hE : IsPathSum φ q (fun l => g (E l)) (fun l r => π (P l r)) n)
    (hF : IsPathSum φ q' (fun l => g (F l)) (fun l r => π (Q l r)) n)
    (κ : G → Λ) (hκ : ∀ a, ∃ u v : ℕ → ℤ,
      κ a = pathCombination P n 0 u + pathCombination Q n 0 v)
    (hK : ∀ a, ∃ c : k, c ≠ 0 ∧ g (K a) = c • e t₀ ω (π (κ a)))
    (hker : ∀ x, π x = 0 → ∃ u v : ℕ → ℤ,
      x = pathCombination P n 0 u + pathCombination Q n 0 v)
    (hsep : ∀ a a', π (κ a) = π (κ a') → a = a')
    (hP : HasPathCoordinates P Q n) (hQ : HasPathCoordinates Q P n) :
    LinearIndependent k fun x => g (triangularMonomial q q' E F K n x) := by

  obtain ⟨w, R, decR, hR, hRtop, hw, hmono, hfar, hnear, hsum⟩ := hE.exists_monomials
  obtain ⟨w', R', decR', hR', hRtop', hw', hmono', hfar', hnear', hsum'⟩ := hF.exists_monomials
  let := decR
  let := decR'
  refine linearIndependent_map_of_hasTopTerm (φ := φ) g (TE := topExponent fun l r => π (P l r))
    (TF := topExponent fun l r => π (Q l r)) (κ := fun a => π (κ a)) ?_ ?_ ?_ ?_
  · intro i d hn
    rw [map_rootVec]
    exact hasTopTerm_rootVec h.q_ne hq hR hRtop hw hmono hfar hnear hsum i d hn
  · intro i d hn
    rw [map_rootVec]
    exact hasTopTerm_rootVec h.q'_ne hq' hR' hRtop' hw' hmono' hfar' hnear' hsum' i d hn
  · intro a
    obtain ⟨c, hc, hKa⟩ := hK a
    rw [hKa]
    exact hasTopTerm_smul_e hc _
  · rintro ⟨a, s, b⟩ ⟨a', s', b'⟩ hxy
    simp only [map_topExponent π, ← map_nsmul, ← map_sum, ← map_add] at hxy
    rw [sum_nsmul_topExponent, sum_nsmul_topExponent, sum_nsmul_topExponent,
      sum_nsmul_topExponent] at hxy
    obtain ⟨us, vs, hs⟩ := hκ s
    obtain ⟨us', vs', hs'⟩ := hκ s'
    obtain ⟨cu, cv, hd⟩ := hker
      (pathCombination P n (intervalCoeff n a) 0 + κ s + pathCombination Q n (intervalCoeff n b) 0 -
        (pathCombination P n (intervalCoeff n a') 0 + κ s' +
          pathCombination Q n (intervalCoeff n b') 0))
      (by rw [map_sub, hxy, sub_self])
    have hz : pathCombination P n (fun i d => intervalCoeff n a i d - intervalCoeff n a' i d)
        (fun l => us l - us' l - cu l) +
      pathCombination Q n (fun i d => intervalCoeff n b i d - intervalCoeff n b' i d)
        (fun l => vs l - vs' l - cv l) = 0 := by
      rw [hs, hs'] at hd
      simp only [pathCombination, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
        add_zero, sub_smul, Finset.sum_sub_distrib] at hd ⊢
      rw [← sub_eq_zero] at hd
      rw [← hd]
      abel
    obtain ⟨hab, -⟩ := hP.eq_zero hQ hz
    have hlt : ∀ p : Fin (rootIndices n n).length,
        (rootIndices n n)[p].1 + (rootIndices n n)[p].2 < n :=
      fun p => rootIndices_lt (List.getElem_mem (l := rootIndices n n) p.2)
    have ha : a = a' := funext fun p => by
      have := (hab _ _ (hlt p)).1
      rw [intervalCoeff_getElem, intervalCoeff_getElem, sub_eq_zero] at this
      exact_mod_cast this
    have hb : b = b' := funext fun p => by
      have := (hab _ _ (hlt p)).2
      rw [intervalCoeff_getElem, intervalCoeff_getElem, sub_eq_zero] at this
      exact_mod_cast this
    subst ha hb
    rw [map_add, map_add, map_add, map_add, add_left_inj, add_right_inj] at hxy
    exact Prod.ext rfl (Prod.ext (hsep _ _ hxy) rfl)

/-- **Injectivity of path homomorphisms.**  Under the hypotheses of
`IsTriangular.linearIndependent_of_pathSum` the homomorphism is injective. -/
theorem IsTriangular.injective_of_pathSum {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
    {G : Type*} [AddCommGroup G] {q q' : k} {E F : ℕ → A} {K : G → A} {n : ℕ}
    (h : IsTriangular q q' E F K n) (hq : q ^ 2 ≠ 1) (hq' : q' ^ 2 ≠ 1)
    {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {t₀ : kˣ} {ω : Λ' →+ Λ' →+ ℤ}
    {φ : Λ' →+ ℤ} (g : A →ₐ[k] QuantumTorus k t₀ ω) (π : Λ →+ Λ') {P Q : ℕ → ℤ → Λ}
    (hE : IsPathSum φ q (fun l => g (E l)) (fun l r => π (P l r)) n)
    (hF : IsPathSum φ q' (fun l => g (F l)) (fun l r => π (Q l r)) n)
    (κ : G → Λ) (hκ : ∀ a, ∃ u v : ℕ → ℤ,
      κ a = pathCombination P n 0 u + pathCombination Q n 0 v)
    (hK : ∀ a, ∃ c : k, c ≠ 0 ∧ g (K a) = c • e t₀ ω (π (κ a)))
    (hker : ∀ x, π x = 0 → ∃ u v : ℕ → ℤ,
      x = pathCombination P n 0 u + pathCombination Q n 0 v)
    (hsep : ∀ a a', π (κ a) = π (κ a') → a = a')
    (hP : HasPathCoordinates P Q n) (hQ : HasPathCoordinates Q P n) :
    Function.Injective g :=
  h.injective_of_linearIndependent g
    (h.linearIndependent_of_pathSum hq hq' g π hE hF κ hκ hK hker hsep hP hQ)

end QuantumGroup.TypeAStraightening
