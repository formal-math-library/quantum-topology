/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.Irreducible
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing

/-!
# Real and prime simple objects from cluster monomials

If an isomorphism of the cluster algebra onto the Grothendieck ring of `C_1` takes the cluster
monomials exactly to the classes of the simple objects, then it is a monoidal categorification.
Every simple object is real, as the square of a cluster monomial is one.  A cluster variable gives
a prime object, as it is irreducible in the cluster algebra, and a cluster monomial of degree at
least two gives a tensor product.

## Main statements

* `QuantumGroup.QuantumAffine.isMonoidalCategorification_of_image_clusterMonomials`.
-/

noncomputable section

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- Membership of `C_1` is read off the dominant monomials of the q-character. -/
theorem isInCategoryC_one_iff_dominant (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) :
    IsInCategoryC C q (bipartiteHeight I₀) 1 V ↔ ∀ m, (qCharacter C q V).coeff m ≠ 0 →
      IsDominant m → ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 :=
  isInCategoryC_iff_dominant hfin hq (fun _ _ hm hy hdom _ hx =>
    mem_categoryVariables_of_add_lowerCone hq hd
      (fun i j => neg_one_le_cartan_of_isSymmetric hfin hd) bipartiteHeight_eq_zero_or_one
      (fun i j h => by
        have := bipartiteHeight_add_of_cartan_neg hI₀ h
        rcases bipartiteHeight_eq_zero_or_one (I₀ := I₀) i with h' | h' <;> omega) hm hy hdom hx) V

variable {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ}

/-- The monomials of an extended cluster are in the cluster algebra. -/
theorem prod_pow_mem_clusterSubring {T : (Fin (n + n) → DoubledField n) × Matrix (Fin (n + n))
      (mutableLabels n) ℤ}
    (hT : LabelledReachable ((indeterminates (n := n)), B) T) (c : Fin (n + n) → ℕ) :
    ∏ u, T.1 u ^ c u ∈ clusterSubring ((indeterminates (n := n)), B) :=
  prod_mem fun u _ => pow_mem
    (Subring.subset_closure (show T.1 u ∈ clusterVariables _ from ⟨T, hT, u, rfl⟩)) _

/-- An isomorphism onto the Grothendieck ring of `C_1` under which cluster monomials are the
classes of the simple objects is a monoidal categorification, and is bijective from the cluster
monomials to the classes of the real simple objects. -/
theorem isMonoidalCategorification_of_image_clusterMonomials (hfin : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q)
    (hB : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).IsSkewSymmetrizable)
    {Φ : clusterSubring ((indeterminates (n := n)), B) →+ RepGroup C q}
    (hΦ : IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ)
    (hmon : Φ '' {a | (a : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)} =
      RepGroup.of C q '' {V | IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧
        IsSimpleModule (QuantumAffine C q) V}) :
    IsMonoidalCategorification C q (IsInCategoryC C q (bipartiteHeight I₀) 1)
        ((indeterminates (n := n)), B) Φ ∧
      Set.BijOn Φ {a | (a : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)}
        (RepGroup.of C q '' {V | IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧
          IsRealSimple C q V}) := by
  classical
  set mem := IsInCategoryC C q (bipartiteHeight I₀) 1
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  have hchar : ∀ {V W : TypeOneModule C q}, RepGroup.of C q V = RepGroup.of C q W →
      qCharacter C q V = qCharacter C q W := fun h => by rw [← hφ, ← hφ, h]
  obtain ⟨hinj, hrange, ⟨V₁, hV₁, -, hone⟩, htens, hmul⟩ := id hΦ
  have hone' : φ (Φ 1) = 1 := by rw [hone, hφ, qCharacter_of_isTrivialModule hq V₁ hV₁]
  -- trivial modules
  have htriv : ∀ a (V : TypeOneModule C q), Φ a = RepGroup.of C q V →
      (IsTrivialModule C q V ↔ a = 1) := fun a V ha => by
    refine ⟨fun hV => hinj ?_, fun h => isTrivialModule_of_qCharacter_eq_one hfin hq V ?_⟩
    · obtain ⟨φ', hφ', hφinj⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
      exact hφinj (by rw [ha, hone, hφ', hφ', qCharacter_of_isTrivialModule hq V hV,
        qCharacter_of_isTrivialModule hq V₁ hV₁])
    · rw [← hφ, ← ha, h, hone']
  have hneg : ∀ a (V : TypeOneModule C q), Φ a = RepGroup.of C q V → a ≠ -1 := fun a V ha h => by
    have h1 := congrArg φ ha
    rw [h, map_neg, map_neg, hone', hφ] at h1
    have h2 := coeff_qCharacter_nonneg hq V 0
    rw [← h1, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    omega
  -- simple objects are real
  have hreal : {V : TypeOneModule C q | mem V ∧ IsSimpleModule (QuantumAffine C q) V} =
      {V | mem V ∧ IsRealSimple C q V} := by
    refine Set.ext fun V => ⟨fun ⟨hV, hs⟩ => ⟨hV, hs,
      let ⟨U, hU, _⟩ := htens V V hV hV; ⟨U, hU⟩, fun U hU => ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    obtain ⟨a, ⟨T, hT, c, hc⟩, ha⟩ := hmon.symm ▸ Set.mem_image_of_mem (RepGroup.of C q)
      (show V ∈ {V | mem V ∧ IsSimpleModule (QuantumAffine C q) V} from ⟨hV, hs⟩)
    obtain ⟨W, ⟨-, hW⟩, hWa⟩ := hmon.subset (Set.mem_image_of_mem Φ
      (show a * a ∈ {b : clusterSubring ((indeterminates (n := n)), B) |
          (b : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)} from
        ⟨T, hT, fun u => c u + c u, by
          rw [Subring.coe_mul, ← hc, ← Finset.prod_mul_distrib]
          simp [pow_add]⟩))
    rw [hmul a a V V U hV hV hU ha ha] at hWa
    obtain ⟨e⟩ := nonempty_equiv_of_qCharacter_eq hfin hq U W (hchar hWa.symm)
    exact IsSimpleModule.congr e
  rw [hreal] at hmon
  refine ⟨⟨hΦ, hmon, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun a ha => hmon ▸ Set.mem_image_of_mem Φ ha, hinj.injOn, hmon.symm.subset⟩⟩
  · rintro _ ⟨a, ⟨T, hT, u, hu⟩, rfl⟩
    have hT0 := algebraicIndependent_int_of_labelledReachable hB hT
    obtain ⟨V, ⟨hV, hVr⟩, hVa⟩ := hmon.subset (Set.mem_image_of_mem Φ
      (show a ∈ {b : clusterSubring ((indeterminates (n := n)), B) |
          (b : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)} from
        ⟨T, hT, fun v => if v = u then 1 else 0, by simp [hu]⟩))
    refine ⟨V, ⟨hV, hVr, htens, hV, hVr.1, fun h => ?_, ?_⟩, hVa⟩
    · have h1 : T.1 u = 1 := by rw [hu, (htriv a V hVa.symm).1 h, Subring.coe_one]
      have h2 : (X u : MvPolynomial (Fin (n + n)) ℤ) = 1 :=
        algebraicIndependent_iff_injective_aeval.1 hT0 (by rw [aeval_X, map_one, h1])
      simpa using congrArg constantCoeff h2
    · rintro ⟨V', W', hV'mem, hW'mem, hV', hW', htens'⟩
      have hcls : ∀ U, mem U → ∃ b, Φ b = RepGroup.of C q U := fun U hU => by
        have : RepGroup.of C q U ∈ Φ.range := hrange ▸ AddSubgroup.subset_closure ⟨U, hU, rfl⟩
        exact this
      obtain ⟨b, hb⟩ := hcls V' hV'mem
      obtain ⟨c, hc⟩ := hcls W' hW'mem
      have hbc : b * c = a := hinj ((hmul b c V' W' V hV'mem hW'mem htens' hb hc).trans hVa)
      rcases eq_one_or_neg_one_of_mul_eq_clusterVariable hB hT b.2 c.2 (u := u)
        (by rw [hu, ← hbc, Subring.coe_mul]) with h | h | h | h
      · exact hV' ((htriv b V' hb).2 (Subtype.ext h))
      · exact hneg b V' hb (Subtype.ext h)
      · exact hW' ((htriv c W' hc).2 (Subtype.ext h))
      · exact hneg c W' hc (Subtype.ext h)
  · rintro _ ⟨V, ⟨hV, hVr, -, -, -, hVnt, hprime⟩, rfl⟩
    obtain ⟨a, ⟨T, hT, c, hc⟩, ha⟩ := hmon.symm.subset
      (Set.mem_image_of_mem (RepGroup.of C q) (show V ∈ {V | mem V ∧ IsRealSimple C q V} from
        ⟨hV, hVr⟩))
    by_cases h0 : c = 0
    · exact absurd ((htriv a V ha).2 (Subtype.ext (by rw [← hc, h0]; simp))) hVnt
    obtain ⟨u, hu⟩ := Function.ne_iff.1 h0
    set d : Fin (n + n) → ℕ := fun v => if v = u then c v - 1 else c v
    by_cases hd0 : d = 0
    · refine ⟨a, ⟨T, hT, u, ?_⟩, ha⟩
      rw [← hc, Finset.prod_eq_single u (fun v _ hv => by
        have := congrFun hd0 v
        simp only [d, if_neg hv, Pi.zero_apply] at this
        rw [this, pow_zero]) (by simp)]
      have := congrFun hd0 u
      simp only [d, if_true, Pi.zero_apply] at this hu
      rw [show c u = 1 by omega, pow_one]
    · exfalso
      set a₁ : clusterSubring ((indeterminates (n := n)), B) :=
        ⟨T.1 u, Subring.subset_closure ⟨T, hT, u, rfl⟩⟩
      set a₂ : clusterSubring ((indeterminates (n := n)), B) :=
        ⟨∏ v, T.1 v ^ d v, prod_pow_mem_clusterSubring hT d⟩
      have hmonmem : ∀ b : clusterSubring ((indeterminates (n := n)), B),
          (b : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B) →
            ∃ W, mem W ∧ Φ b = RepGroup.of C q W := fun b hb => by
        obtain ⟨W, ⟨hW, -⟩, hWb⟩ := hmon.subset (Set.mem_image_of_mem Φ
          (show b ∈ {b : clusterSubring ((indeterminates (n := n)), B) |
            (b : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)} from hb))
        exact ⟨W, hW, hWb.symm⟩
      obtain ⟨W₁, hW₁, hW₁a⟩ := hmonmem a₁ ⟨T, hT, fun v => if v = u then 1 else 0, by simp [a₁]⟩
      obtain ⟨W₂, hW₂, hW₂a⟩ := hmonmem a₂ ⟨T, hT, d, rfl⟩
      obtain ⟨U, hU, -⟩ := htens W₁ W₂ hW₁ hW₂
      have hprod : a₁ * a₂ = a := Subtype.ext (by
        show T.1 u * ∏ v, T.1 v ^ d v = (a : DoubledField n)
        rw [← hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase _ (fun v => T.1 v ^ c v) (Finset.mem_univ u), ← mul_assoc,
          ← pow_succ']
        congr 1
        · simp only [d, if_true]
          congr 1
          have := Nat.pos_of_ne_zero hu
          omega
        · exact Finset.prod_congr rfl fun v hv => by
            simp only [d, if_neg (Finset.ne_of_mem_erase hv)])
      have hUV := hmul a₁ a₂ W₁ W₂ U hW₁ hW₂ hU hW₁a hW₂a
      rw [hprod, ha] at hUV
      have := hVr.1
      obtain ⟨e⟩ := nonempty_equiv_of_qCharacter_eq hfin hq U V (hchar hUV.symm)
      refine hprime ⟨W₁, W₂, hW₁, hW₂, fun h => ?_, fun h => ?_, hU.congr e⟩
      · have h2 : (X u : MvPolynomial (Fin (n + n)) ℤ) = 1 :=
          algebraicIndependent_iff_injective_aeval.1
            (algebraicIndependent_int_of_labelledReachable hB hT)
            (by rw [aeval_X, map_one]; exact congrArg Subtype.val ((htriv a₁ W₁ hW₁a).1 h))
        simpa using congrArg constantCoeff h2
      · have h2 : (monomial (Finsupp.equivFunOnFinite.symm d) 1 :
            MvPolynomial (Fin (n + n)) ℤ) = monomial 0 1 :=
          algebraicIndependent_iff_injective_aeval.1
            (algebraicIndependent_int_of_labelledReachable hB hT) (by
              rw [aeval_monomial_eq_prod, aeval_monomial_eq_prod]
              simpa [a₂] using congrArg Subtype.val ((htriv a₂ W₂ hW₂a).1 h))
        exact hd0 (funext fun v =>
          DFunLike.congr_fun (monomial_left_injective one_ne_zero h2) v)

end QuantumGroup.QuantumAffine
