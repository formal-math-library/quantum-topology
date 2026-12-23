import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmooth

/-!
# Maps of coherent modules over smooth algebras into modules of high degrees

Over a discrete algebra with smooth `H₀` there is one bound `N` such that coherent modules without
homology in positive degrees have no maps to modules with homology above `N` alone.

## Main results

* `DerivedGeometry.exists_forall_homHomology_eq_zero_of_smooth`
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open CommDGAlgCat DGModule SemifreeModule

variable {k : Type u} [Field k] [CharZero k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
  (hfinH : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
  [Algebra.FiniteType k R.zeroHomology]

include hR hfinH in
/-- **Coherent modules of degrees at most zero have no maps to modules of high degrees**, with one
bound for all of them, over a classical smooth algebra. -/
theorem exists_forall_homHomology_eq_zero_of_smooth
    (hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n)
    (hsmooth : Algebra.Smooth k R.zeroHomology) :
    ∃ N : ℤ, ∀ F : SemifreeModule R.obj, F.toDGModule.IsCoherent →
      (∀ q, 0 < q → F.toDGModule.HomologyVanishes q) →
      ∀ W : DGModule R.obj, (∀ q ≤ N, W.HomologyVanishes q) →
        ∀ x : homHomology F.toDGModule W 0, x = 0 := by
  have hA : ∀ e < 0, R.obj.deg e = ⊥ := fun e he => eq_bot_iff.2 fun x hx => hR e he x hx
  have := Algebra.FiniteType.isNoetherianRing k R.zeroHomology
  have := (Algebra.smooth_iff_isRegularRing k R.zeroHomology).1 hsmooth
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    ‹Algebra.FiniteType k R.zeroHomology›
  have hdim : ringKrullDim R.zeroHomology ≤ m := by
    refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans (le_of_eq ?_)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]
  refine ⟨m + 1, fun F hF h0 W hW x => ?_⟩
  obtain ⟨F', hcells, ⟨a, ha⟩, -, i, r, hir, hri⟩ := DG.exists_finiteCells_equiv hA hfinH hF
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h0' : ∀ q, 0 < q → F'.toDGModule.HomologyVanishes q := fun q hq =>
    HomologyVanishes.of_retract (add_zero 0) i r hri (by rw [add_zero]; exact h0 q hq)
  have hl : ∀ q, F'.LiftsCocycles W 0 q := fun q => by
    by_cases hq : q ≤ m + 1
    · exact fun φ hφ _ _ => ⟨0, fun _ _ => zero_mem _, fun _ _ => rfl, fun j hj => by
        rw [show F'.extendDeg 0 0 (F'.differential j) = (0 : W.carrier) from
          extendDeg_eq_zero _ fun _ _ => rfl, sub_zero, add_zero]
        exact hW q hq (add_zero q ▸ hφ j hj)⟩
    · exact liftsCocycles_of_globalDimension hR
        (fun M _ => IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le hdim M) hcells ha
        (fun t ht => hdisc t (by omega)) h0' (by omega)
  have h : homComp (add_zero 0) (homClass x) (homClass i) = 0 := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective
      (homComp (add_zero 0) (homClass x) (homClass i))
    obtain ⟨h, hh, hd, -⟩ := exists_homD_eq (a := y) (q₀ := a - 1) hA (fun q _ => hl q) (h₀ := 0)
      (zero_mem _) fun j hj => absurd (ha j) (by omega)
    exact hy.symm.trans ((homClass_eq_zero_iff y).2 ⟨h, hh, hd⟩)
  calc homClass x = homComp (add_zero 0) (homClass x) (homId F.toDGModule) :=
        congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))
    _ = homComp (add_zero 0) (homComp (add_zero 0) (homClass x) (homClass i)) (homClass r) := by
        rw [← hir]
        exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))
    _ = 0 := by rw [h, map_zero, AddMonoidHom.zero_apply]

end DerivedGeometry
