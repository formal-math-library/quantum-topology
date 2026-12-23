import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.RingTheory.RegularQuotientExt.FreeExtension

/-!
# The generators of `Z₀` are regular in any order in `U_ζ`

At a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, the `E_β ^ l`, the
`ω(E_β) ^ l` and the `K_i ^ l - 1` of a longest word are central and regular in any order, because
`U_ζ` is free over `Z₀` and `Z₀` is a polynomial algebra tensored with Laurent polynomials.

* `Uq.exists_centralFamily`: the family; a surjection which kills it onto an algebra of dimension
  `l ^ (#I + 2 N)` has the ideal of the family as kernel.
-/

noncomputable section

open CentralRegular

namespace QuantumGroup

namespace Uq

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)
/-- The indices of the monomials from those of the monoid algebra. -/
def indexEquiv (w : List I) :
    ((Fin w.length ⊕ Fin w.length) →₀ ℕ) × (I →₀ ℤ) ≃+
      (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) where
  toFun p := (fun r => p.1 (Sum.inr r), p.2, fun r => p.1 (Sum.inl r))
  invFun q := (Finsupp.equivFunOnFinite.symm (Sum.elim q.2.2 q.1), q.2.1)
  left_inv p := Prod.ext (Finsupp.ext fun r => by rcases r with r | r <;> rfl) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
/-- The index of an exponent. -/
theorem indexEquiv_apply (w : List I) (p : ((Fin w.length ⊕ Fin w.length) →₀ ℕ) × (I →₀ ℤ)) :
    indexEquiv w p = (fun r => p.1 (Sum.inr r), p.2, fun r => p.1 (Sum.inl r)) :=
  rfl

include hC hl hodd hd hζ

/-- **The generators of `Z₀`** are central and regular in any order, and the quotient by them has
dimension `l ^ (#I + 2 N)`. -/
theorem exists_centralFamily {w : List I} (hw : C.IsLongestWord w) :
    ∃ f : (Fin w.length ⊕ Fin w.length) ⊕ I → Subalgebra.center k
        (deConciniKacSpecialization k C ζ),
      IsRegularFamily f ∧
      (∀ r, (f (.inl (.inl r)) : deConciniKacSpecialization k C ζ) =
        deConciniKacSpecialization.posRootVector k C ζ w r ^ l) ∧
      (∀ r, (f (.inl (.inr r)) : deConciniKacSpecialization k C ζ) =
        chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l) ∧
      (∀ i, (f (.inr i) : deConciniKacSpecialization k C ζ) =
        deConciniKacSpecialization.K k C ζ (Finsupp.single i (l : ℤ)) -
          1) ∧
      ∀ {H : Type} [Ring H] [Algebra k H]
        (π : deConciniKacSpecialization k C ζ →ₐ[k] H),
        Function.Surjective π → (∀ i, π (f i) = 0) →
        Module.finrank k H = l ^ (Fintype.card I + 2 * w.length) →
        IsQuotientBy f π Finset.univ := by
  classical
  have : NeZero l := ⟨by omega⟩
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hcen := lCenter_le_center hC hl hodd hd hζ w
  obtain ⟨e, he⟩ := exists_algEquiv_lCenter hC hl hodd hd hζ hw
  obtain ⟨β, -⟩ := exists_basis_over_lCenter hC hl hodd hd hζ hw
  let A := deConciniKacSpecialization k C ζ
  let Z := deConciniKacSpecialization.lCenter k C ζ w l
  let R := AddMonoidAlgebra k (((Fin w.length ⊕ Fin w.length) →₀ ℕ) × (I →₀ ℤ))
  let φ : R ≃ₐ[k] Z := (AddMonoidAlgebra.domCongr k k (indexEquiv w)).trans e
  let ψ : R →+* A := Z.val.toRingHom.comp φ.toAlgHom.toRingHom
  let _ : Algebra R A := ψ.toAlgebra' fun r x =>
    (Subalgebra.mem_center_iff.1 (hcen (φ r).2) x).symm
  have hψ : ∀ m, ψ (AddMonoidAlgebra.single m 1) =
      specMonomial hC hgood hw (l • indexEquiv w m) := fun m => by
    show ((e (AddMonoidAlgebra.domCongr k k (indexEquiv w) (AddMonoidAlgebra.single m 1))) : A) = _
    rw [AddMonoidAlgebra.domCongr_single, he, one_smul]
  let f : (Fin w.length ⊕ Fin w.length) ⊕ I → Subalgebra.center k A := fun i =>
    ⟨ψ (MonoidAlgebraRegular.regularElem i), hcen (φ _).2⟩
  let β' := β.mapCoeffs φ.toRingEquiv.symm fun c x => show ψ (φ.symm c) * x = (c : A) * x by
    show ((φ (φ.symm c)) : A) * x = (c : A) * x
    rw [AlgEquiv.apply_symm_apply]
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k A c = ((φ (algebraMap k R c)) : A)
    rw [AlgEquiv.commutes]
    rfl
  refine ⟨f, isRegularFamily_of_basis β' f
    MonoidAlgebraRegular.regularElem (fun i => rfl)
    (fun s i hi a ha => MonoidAlgebraRegular.mul_mem_span_imp s hi ha), fun r => ?_, fun r => ?_,
    fun i => ?_, fun π hsurj hkill hdim => isQuotientBy_univ_of_basis β' f
      MonoidAlgebraRegular.regularElem (fun i => rfl)
      MonoidAlgebraRegular.exists_sub_algebraMap_mem π hsurj hkill (hdim.trans ?_)⟩
  · show ψ (AddMonoidAlgebra.single _ 1) = _
    rw [hψ, ← specMonomial_single_pos hC hgood hw r l]
    congr 1
    refine Prod.ext (funext fun s => ?_) (Prod.ext (smul_zero _) (funext fun s => ?_)) <;>
      simp [indexEquiv_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · show ψ (AddMonoidAlgebra.single _ 1) = _
    rw [hψ, ← specMonomial_single_neg hC hgood hw r l]
    congr 1
    refine Prod.ext (funext fun s => ?_) (Prod.ext (smul_zero _) (funext fun s => ?_)) <;>
      simp [indexEquiv_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · show ψ (AddMonoidAlgebra.single _ 1 - 1) = _
    rw [map_sub, map_one, hψ, ← specMonomial_torus hC hgood hw]
    congr 2
    refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ (funext fun s => ?_))
    · simp [indexEquiv_apply]
    · show l • Finsupp.single i (1 : ℤ) = Finsupp.single i (l : ℤ)
      rw [Finsupp.smul_single, nsmul_one]
    · simp [indexEquiv_apply]
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring

end Uq

end QuantumGroup
