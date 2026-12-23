import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.Parity
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values
import Canon.Lemmas.Soergel.Yified.ReducedFinite
import Canon.Lemmas.Soergel.Yified.ReducedInvariance
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The symmetry of reduced homology from the Lefschetz property

In the normalisation of Dunfield, Gukov and Rasmussen a part of reduced homology is one part in
the tridegree of the complex, of weight the quantum degree plus `1 - n`. So an operator that is
Lefschetz with centre `1 - n` gives the symmetry of quantum degree `q` and `-q`, and the shift
between two words of one closure preserves the normalised degrees.

## Main results

* `Soergel.bijOn_pow_reducedPiece`, `Soergel.bijOn_pow_reducedPiece_pair`.
* `Soergel.nonempty_reducedPiece_equiv_neg`, `Soergel.finsum_single_comp_eq`.
* `Soergel.exists_reducedPieceEquiv_of_tautologicalRel`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

section Linear

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Bijections between two pairs of submodules with independent targets give one between the
sums. -/
theorem bijOn_sup {f : Module.End k V} {p p' q q' : Submodule k V} (h : Set.BijOn ⇑f p q)
    (h' : Set.BijOn ⇑f p' q') (hd : Disjoint q q') :
    Set.BijOn ⇑f ↑(p ⊔ p') ↑(q ⊔ q') := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [SetLike.mem_coe, map_add]
    exact Submodule.add_mem_sup (h.mapsTo hu) (h'.mapsTo hv)
  · rw [← sub_eq_zero]
    have hm : z - z' ∈ p ⊔ p' := sub_mem hz hz'
    have h0 : f (z - z') = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hm
    rw [← huv] at h0 ⊢
    rw [map_add, add_eq_zero_iff_eq_neg] at h0
    have hu0 : f u = 0 :=
      Submodule.disjoint_def.mp hd _ (h.mapsTo hu) (h0 ▸ neg_mem (h'.mapsTo hv))
    rw [hu0, zero_eq_neg] at h0
    rw [h.injOn hu (zero_mem p) (hu0.trans (map_zero f).symm),
      h'.injOn hv (zero_mem p') (h0.trans (map_zero f).symm), add_zero]
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u', hu', rfl⟩ := h.surjOn hu
    obtain ⟨v', hv', rfl⟩ := h'.surjOn hv
    exact ⟨u' + v', Submodule.add_mem_sup hu' hv', map_add _ _ _⟩

/-- An operator bijective between two submodules makes them isomorphic. -/
theorem nonempty_linearEquiv_of_bijOn {f : Module.End k V} {p q : Submodule k V}
    (h : Set.BijOn ⇑f p q) : Nonempty (↥p ≃ₗ[k] ↥q) :=
  ⟨LinearEquiv.ofBijective (f.restrict fun _ hz => h.mapsTo hz)
    ⟨fun u v huv => Subtype.ext (h.injOn u.2 v.2 (congrArg Subtype.val huv)),
      fun v => let ⟨u, hu, he⟩ := h.surjOn v.2; ⟨⟨u, hu⟩, Subtype.ext he⟩⟩⟩

end Linear

/-- A generating function is unchanged by an involution of the degrees that preserves the
coefficients. -/
theorem finsum_single_comp_eq {ι R : Type*} [Semiring R] (c : ι → R) {σ : ι → ι}
    (hσ : Function.Involutive σ) (hc : ∀ d, c (σ d) = c d) :
    ∑ᶠ d, AddMonoidAlgebra.single d (c d) = ∑ᶠ d, AddMonoidAlgebra.single (σ d) (c d) :=
  finsum_eq_of_bijective σ hσ.bijective fun d => by rw [hc, hσ d]

section Reduced

variable {k : Type} [CommRing k] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {r : Fin n}

/-- An operator that is Lefschetz with centre `1 - n` has powers mapping quantum degree `-2 m`
bijectively onto `2 m`. -/
theorem bijOn_pow_reducedPiece {F : Module.End k (ReducedHomology k n w r)}
    (h : IsLefschetz F ((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r) (1 - (n : ℤ)))
    (a t : ℤ) (m : ℕ) :
    Set.BijOn ⇑(F ^ m) (reducedPiece k n w r a (-(2 * m)) t)
      (reducedPiece k n w r a (2 * m) (t + 2 * m)) := by
  by_cases hj : ∃ j : ℤ, 2 * j - n + Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1 = a
  · obtain ⟨j, hj⟩ := hj
    rw [reducedPiece_eq_basepointPiece r rfl hj (a' := -(2 * m) - 2 * j - n + 1) (by ring)
        (b := j - t + Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (by ring),
      reducedPiece_eq_basepointPiece r rfl hj (a' := -(2 * m) - 2 * j - n + 1 + 4 * m) (by ring)
        (b := j - t + Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) - 2 * m)
        (by ring)]
    have h' := h (-(2 * m) - 2 * j - n + 1) j (j - t + Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) m (by ring)
    exact h'
  · push Not at hj
    rw [reducedPiece_eq_bot_of_parity r rfl hj, reducedPiece_eq_bot_of_parity r rfl hj]
    simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]

/-- The same for the sum of the homological degrees `t` and `t + 1`. -/
theorem bijOn_pow_reducedPiece_pair {F : Module.End k (ReducedHomology k n w r)}
    (h : IsLefschetz F ((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r) (1 - (n : ℤ)))
    (a t : ℤ) (m : ℕ) :
    Set.BijOn ⇑(F ^ m)
      ↑(reducedPiece k n w r a (-(2 * m)) t ⊔ reducedPiece k n w r a (-(2 * m)) (t + 1))
      ↑(reducedPiece k n w r a (2 * m) (t + 2 * m) ⊔
        reducedPiece k n w r a (2 * m) (t + 2 * m + 1)) := by
  have h' := bijOn_pow_reducedPiece h a (t + 1) m
  rw [add_right_comm] at h'
  exact bijOn_sup (bijOn_pow_reducedPiece h a t m) h'
    ((isInternal_reducedPiece k n w r).submodule_iSupIndep.pairwiseDisjoint
      (i := (a, 2 * m, t + 2 * m)) (j := (a, 2 * m, t + 2 * m + 1)) fun hne => by simp at hne)

/-- The parts of degrees `(a, q, t)` and `(a, -q, t - q)` are isomorphic. -/
theorem nonempty_reducedPiece_equiv_neg {F : Module.End k (ReducedHomology k n w r)}
    (h : IsLefschetz F ((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r) (1 - (n : ℤ)))
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) (a q t : ℤ) :
    Nonempty (↥(reducedPiece k n w r a q t) ≃ₗ[k] ↥(reducedPiece k n w r a (-q) (t - q))) := by
  rcases Int.even_or_odd q with ⟨p, rfl⟩ | hq
  · rcases le_total p 0 with hp | hp
    · obtain ⟨e⟩ := nonempty_linearEquiv_of_bijOn
        (bijOn_pow_reducedPiece h a t (-p).toNat)
      refine ⟨(LinearEquiv.ofEq _ _ ?_).trans (e.trans (LinearEquiv.ofEq _ _ ?_))⟩ <;>
        congr 1 <;> omega
    · obtain ⟨e⟩ := nonempty_linearEquiv_of_bijOn
        (bijOn_pow_reducedPiece h a (t - (p + p)) p.toNat)
      refine ⟨(LinearEquiv.ofEq _ _ ?_).trans (e.symm.trans (LinearEquiv.ofEq _ _ ?_))⟩ <;>
        congr 1 <;> omega
  · exact ⟨LinearEquiv.ofEq _ _ (by
      rw [reducedPiece_eq_bot_of_odd n w r hσ _ _ _ hq]
      exact (reducedPiece_eq_bot_of_odd n w r hσ _ _ _ hq.neg).symm) |>.trans
        (LinearEquiv.refl k _)⟩

end Reduced

/-- Two related words have reduced homologies isomorphic in every normalised degree, compatibly
with the tautological operators. -/
theorem exists_reducedPieceEquiv_of_tautologicalRel (k : Type) [CommRing k] [Algebra ℚ k]
    {ι : Type} (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
    (h : TautologicalRel k x y) (r : Fin x.1) (hσ : ∀ i, (Braid.BraidGroup.toPerm x.1
      (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2.1)))⁻¹.SameCycle r i)
    (r' : Fin y.1) (hσ' : ∀ i, (Braid.BraidGroup.toPerm y.1
      (Braid.BraidGroup.mk y.1 (FreeGroup.mk y.2.1)))⁻¹.SameCycle r' i) :
    ∃ e : ReducedHomology k x.1 x.2.1 r ≃ₗ[k] ReducedHomology k y.1 y.2.1 r',
      (∀ (l : ℕ) (hl : 2 ≤ l) z,
        e ((rouquierAction k x.1 x.2.1).basepointClass r (Finset.Subset.refl _) hσ l hl z) =
          (rouquierAction k y.1 y.2.1).basepointClass r' (Finset.Subset.refl _) hσ' l hl (e z)) ∧
      ∀ a q t : ℤ, (reducedPiece k x.1 x.2.1 r a q t).map e.toLinearMap =
        reducedPiece k y.1 y.2.1 r' a q t := by
  obtain ⟨Δa, Δj, Δb, e, hF, hp, hs⟩ :=
    exists_reducedEquiv_of_tautologicalRel k x y h r hσ r' hσ'
  simp only [IsMarkovShift] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨e, hF, fun a q t => ?_⟩
  simp only [reducedPiece, Submodule.map_iSup, hp]
  refine le_antisymm (iSup_le fun a' => iSup_le fun j => iSup_le fun b => iSup_le fun c1 =>
    iSup_le fun c2 => iSup_le fun c3 => ?_) (iSup_le fun a' => iSup_le fun j => iSup_le fun b =>
    iSup_le fun c1 => iSup_le fun c2 => iSup_le fun c3 => ?_)
  · exact le_iSup_of_le (a' + Δa) (le_iSup_of_le (j + Δj) (le_iSup_of_le (b + Δb)
      (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) le_rfl)))))
  · refine le_iSup_of_le (a' - Δa) (le_iSup_of_le (j - Δj) (le_iSup_of_le (b - Δb)
      (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) ?_)))))
    simp

end Soergel
