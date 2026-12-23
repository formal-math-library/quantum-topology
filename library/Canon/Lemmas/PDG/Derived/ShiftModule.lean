import Canon.Lemmas.PDG.Derived.TruncRelation

/-!
# The action of the unit shift on the Grothendieck group

An automorphism `q` of `K₀` that is the shift by `t` on classes has as iterates the shifts by
`i t` (`PDG.GrothendieckGroup.iterate_of`). For `t = 1` and a differential of degree `e` it
satisfies `∑ i < p, q^(e i) = 0`, so `K₀` is a module over `ℤ[X]/(∑ i < p, X^(e i))` with the
root acting as `q` (`PDG.GrothendieckGroup.exists_module_shift_one`).
-/

noncomputable section

open CategoryTheory Limits Polynomial

namespace PDG

universe u

/-- An endomorphism `q` killed by a polynomial `P` gives the action of `ℤ[X]/(P)` in which the
root acts as `q`. -/
theorem exists_module_of_aeval_eq_zero {G : Type*} [AddCommGroup G] (q : AddMonoid.End G)
    (P : ℤ[X]) (h : aeval q P = 0) :
    ∃ _ : Module (AdjoinRoot P) G, ∀ x, AdjoinRoot.root P • x = q x := by
  let φ : ℤ[X] →ₐ[ℤ] AddMonoid.End G := aeval q
  let ψ : AdjoinRoot P →+* AddMonoid.End G := Ideal.Quotient.lift _ φ.toRingHom fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [φ, h]
  refine ⟨Module.compHom G ψ, fun x => ?_⟩
  change ψ (AdjoinRoot.root P) x = q x
  rw [show ψ (AdjoinRoot.root P) = φ X from Ideal.Quotient.lift_mk _ _ _,
    show φ X = q from aeval_X _]

namespace GrothendieckGroup

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  [(quasiIso A).HasLeftCalculusOfFractions] [HasCoproducts.{u} (DerivedCategory A)]

omit [(quasiIso A).HasLeftCalculusOfFractions] in
/-- The iterates of a shift automorphism are the shifts by the multiples. -/
theorem iterate_of (q : GrothendieckGroup A ≃+ GrothendieckGroup A) (t : ℤ)
    (hq : ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
      q (of (toDerived M) hM) = of (toDerived (M.shift t)) (hM.shift t))
    (M : Mod A) (hM : IsCompact.{u} (toDerived M)) (i : ℕ) :
    q^[i] (of (toDerived M) hM) = of (toDerived (M.shift (i * t))) (hM.shift _) := by
  induction i with
  | zero =>
    refine of_eq_of_iso _ _ (toDerivedIso ?_)
    rw [Nat.cast_zero, zero_mul]
    exact (Mod.shiftZeroIso M).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hq]
    exact of_eq_of_iso _ _ (toDerivedIso (Mod.shiftShiftIso M _ _ _ (by push_cast; ring)))

/-- The unit shift makes `K₀` a module over `ℤ[X]/(∑ i < p, X^(e i))`. -/
theorem exists_module_shift_one (e : ℕ) (he : (e : ℤ) = δ) :
    ∃ q : GrothendieckGroup A ≃+ GrothendieckGroup A,
      (∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        q (of (toDerived M) hM) = of (toDerived (M.shift 1)) (hM.shift 1)) ∧
      ∃ _ : Module (AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (e * i)))
          (GrothendieckGroup A),
        ∀ x, AdjoinRoot.root (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (e * i)) • x = q x := by
  obtain ⟨q, hq⟩ := exists_shift_equiv (A := A) 1
  let φ : AddMonoid.End (GrothendieckGroup A) := q.toAddMonoidHom
  refine ⟨q, hq, exists_module_of_aeval_eq_zero φ _ (hom_ext fun Z hZ => ?_)⟩
  have := Localization.essSurj (derivedQ A) (quasiIso A)
  obtain ⟨M, ⟨i⟩⟩ : ∃ M : Mod A, Nonempty (Z ≅ toDerived M) :=
    ⟨((derivedQ A).objPreimage Z).as, ⟨((derivedQ A).objObjPreimageIso Z).symm⟩⟩
  have hM : IsCompact.{u} (toDerived M) := hZ.of_iso i
  rw [of_eq_of_iso hZ hM i]
  simp only [map_sum, map_pow, aeval_X]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
  have hpow : ∀ n : ℕ, (φ ^ n)
      (of (toDerived M) hM) = q^[n] (of (toDerived M) hM) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg q ih
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_of_shift_eq_zero (M := M) hM)
  refine ((hpow _).trans (iterate_of q _ hq M hM _)).trans
    (of_eq_of_iso _ _ (toDerivedIso (eqToIso (congrArg M.shift ?_))))
  rw [← he]
  push_cast
  ring

end GrothendieckGroup

end PDG
