/-
Powers in the field of fractions of a Laurent polynomial ring.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Powers of monomials

A monomial of a Laurent polynomial ring over a domain is an `l`-th power in the field of fractions
only if its exponent is divisible by `l`: each coordinate of the exponent is an order.

## Main result

* `StatementNotions.GenusOne.exists_pow_eq_single_iff`
-/

namespace StatementNotions.GenusOne

/-- **A monomial is an `l`-th power** in the field of fractions only if it is the `l`-th power of a
monomial. -/
theorem exists_pow_eq_single_iff {k B M L : Type*} [Field k] [IsAlgClosed k] [CommRing B]
    [IsDomain B] [Algebra k B] [AddCommGroup M] [Module.Free ℤ M] [Field L]
    [Algebra (AddMonoidAlgebra B M) L] [IsFractionRing (AddMonoidAlgebra B M) L] {l : ℕ}
    (hl : l ≠ 0) {c : k} (hc : c ≠ 0) (m : M) :
    (∃ u : L, u ^ l = algebraMap (AddMonoidAlgebra B M) L (.single m (algebraMap k B c))) ↔
      ∃ n, m = l • n := by
  constructor
  · rintro ⟨u, hu⟩
    have hinj := IsFractionRing.injective (AddMonoidAlgebra B M) L
    have : IsDomain (AddMonoidAlgebra B M) := hinj.isDomain (algebraMap _ L)
    let b := Module.Free.chooseBasis ℤ M
    have hs : AddMonoidAlgebra.single m (algebraMap k B c) ≠ 0 :=
      AddMonoidAlgebra.single_ne_zero.2 ((map_ne_zero_iff _ (algebraMap k B).injective).2 hc)
    have key (i) : (l : ℤ) ∣ b.repr m i := by
      -- the order in the `i`-th variable
      let φ : M →+ ℤ := (b.coord i).toAddMonoidHom
      let ι : AddMonoidAlgebra B M →+* HahnSeries ℤ (AddMonoidAlgebra B M) :=
        AddMonoidAlgebra.liftNCRingHom
          ((HahnSeries.C (Γ := ℤ)).comp (algebraMap B (AddMonoidAlgebra B M)))
          { toFun := fun x => HahnSeries.single (φ x.toAdd) (AddMonoidAlgebra.single x.toAdd 1)
            map_one' := by simp; rfl
            map_mul' := fun x y => by simp [AddMonoidAlgebra.single_mul_single] }
          fun _ _ => Commute.all _ _
      have hι (x : M) (a : B) : ι (.single x a) =
          HahnSeries.single (φ x) (AddMonoidAlgebra.single x a) := by
        refine (AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _).trans ?_
        simp [HahnSeries.C_apply, AddMonoidAlgebra.single_mul_single]
      have hι' : Function.Injective ι := by
        have h (f : AddMonoidAlgebra B M) (x : M) : ((ι f).coeff (φ x)).coeff x = f.coeff x := by
          induction f using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add f g hf hg => simp [hf, hg]
          | single y a =>
            rw [hι, HahnSeries.coeff_single]
            split_ifs with h
            · rfl
            · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun e => h (by rw [e])]
              rfl
        exact fun f g hfg => by
          ext x
          rw [← h, hfg, h]
      obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra B M) u
      have hg := nonZeroDivisors.ne_zero hg
      have hg' : algebraMap (AddMonoidAlgebra B M) L g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg
      have h1 : f ^ l = g ^ l * AddMonoidAlgebra.single m (algebraMap k B c) := hinj <| by
        rw [map_pow, map_mul, map_pow, ← hu, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hg')]
      have h2 := congrArg (fun f => (ι f).order) h1
      simp only [map_pow, map_mul] at h2
      rw [HahnSeries.order_mul (pow_ne_zero _ ((map_ne_zero_iff _ hι').2 hg))
        ((map_ne_zero_iff _ hι').2 hs), HahnSeries.order_pow, HahnSeries.order_pow, hι,
        HahnSeries.order_single hs] at h2
      exact ⟨(ι f).order - (ι g).order, by
        rw [mul_sub]
        simpa [φ] using (eq_sub_of_add_eq' h2.symm)⟩
    refine ⟨b.repr.symm ((b.repr m).mapRange (· / (l : ℤ)) (by simp)),
      b.repr.injective (Finsupp.ext fun i => ?_)⟩
    simp [Int.mul_ediv_cancel' (key i)]
  · rintro ⟨n, rfl⟩
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hl)
    exact ⟨algebraMap _ L (AddMonoidAlgebra.single n (algebraMap k B d)), by
      rw [← map_pow, AddMonoidAlgebra.single_pow, ← map_pow, hd]⟩

end StatementNotions.GenusOne
