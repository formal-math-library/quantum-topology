import Canon.Lemmas.MainEquivalence.Doubled.BlockLevi
import Canon.Lemmas.MainEquivalence.Doubled.CentralPoints
import Canon.Lemmas.MainEquivalence.Groups.Swap

/-!
# The exchange of the blocks of a doubled group

If a doubled group of `SL_n` is the Levi subgroup of two blocks of `SL_{2n}`, then the exchange of
the two blocks is the conjugation by an element of the large group.

## Main results

* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_conjugation`: the exchange as a conjugation.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv SatakeTheory.Parabolic SatakeTheory.MainEquivalence

universe u

namespace MainEquivalence

/-- Conjugates of points with the same conjugation have the same conjugation. -/
theorem pointConjugationHom_comp_congr {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (g : H →ₐ[k] k) {z z' : H →ₐ[k] k} (h : pointConjugationHom z = pointConjugationHom z') :
    pointConjugationHom (z.comp (pointConjugationHom g : H →ₐ[k] H)) =
      pointConjugationHom (z'.comp (pointConjugationHom g : H →ₐ[k] H)) :=
  BialgHom.ext fun a => (pointConjugationEquiv g).injective <|
    (StatementNotions.apply_pointConjugation (pointConjugationHom g) z a).trans <|
      (DFunLike.congr_fun h _).trans
        (StatementNotions.apply_pointConjugation (pointConjugationHom g) z' a).symm

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ')} {m : Module.Dual ℤ Λ' →+ ℤ} (hm : Pd₂.IsDominant m)
  {n : ℕ} {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ'}

section Diagonal

variable {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  (M : DoubledGroup Z P Pd P' Pd')

omit [CharZero k] in
theorem DoubledGroup.diagonal_comp_fst : M.diagonal.comp M.fst = BialgHom.id k Hd :=
  BialgHom.ext fun a => by
    rw [BialgHom.comp_apply, M.fst_apply, M.diagonal_apply]
    simp

omit [CharZero k] in
theorem DoubledGroup.diagonal_comp_snd : M.diagonal.comp M.snd = BialgHom.id k Hd :=
  BialgHom.ext fun a => by
    rw [BialgHom.comp_apply, M.snd_apply, M.diagonal_apply]
    simp

end Diagonal

include hm in
/-- The one-parameter group of the two blocks is not zero on one simple root only. -/
theorem DoubledGroup.IsBlockLevi.exists_simpleRoot {Hd' : Type u} [CommRing Hd']
    [HopfAlgebra k Hd'] {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} {M : DoubledGroup Z P Pd P' Pd'}
    (hM : M.IsBlockLevi Pd₂ m β β') :
    ∃ α ∈ Pd₂.toBorelTorus.simpleRoots, 0 < m α ∧
      ∀ γ ∈ Pd₂.toBorelTorus.simpleRoots, γ ≠ α → m γ = 0 := by
  have hα := hM.isTypeA'.range_eq ▸ Set.mem_range_self (f := β') ⟨n, by omega⟩
  refine ⟨_, hα, lt_of_le_of_ne (hm _ (Pd₂.simpleRoots_subset hα)) (Ne.symm fun h =>
    (hM.apply_eq_zero_iff _).1 h rfl), fun γ hγ hγα => ?_⟩
  rw [← hM.isTypeA'.range_eq] at hγ
  obtain ⟨i, rfl⟩ := hγ
  exact (hM.apply_eq_zero_iff i).2 fun h => hγα (congrArg β' (Fin.ext h))

variable [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] (hGd : IsReductive k Hd) (hGd₂ : IsReductive k Hd₂)
  (M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm))

include hGd in
/-- **The exchange of the blocks** of a doubled group is the conjugation by an element of the large
group. -/
theorem DoubledGroup.IsBlockLevi.exists_conjugation (hM : M.IsBlockLevi Pd₂ m β β') :
    ∃ (s : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k]
        Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) (w g : Hd₂ →ₐ[k] k)
      (p : AddMonoidAlgebra k ℤ →ₐ[k] k),
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m)).comp
        (pointConjugationHom w) = s.comp (Bialgebra.Quotient.mkBialgHom (R := k) _) ∧
      (p.comp (leviCocharacter Pd₂.torus m :
          Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐ[k] _)).comp
        (((Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m)).comp
          (pointConjugationHom g) : Hd₂ →ₐc[k] _) : Hd₂ →ₐ[k] _) = w ∧
      (M.diagonal.comp (Bialgebra.Quotient.mkBialgHom (R := k) _)).comp (pointConjugationHom g) =
        M.diagonal.comp (Bialgebra.Quotient.mkBialgHom (R := k) _) ∧
      M.diagonal.comp s = M.diagonal ∧ s.comp M.fst = M.snd ∧ s.comp M.snd = M.fst := by
  obtain ⟨PP, T, Q, hPP, -, hQ, hφ⟩ := M.exists_isIsogeny_dual
  obtain ⟨δ, s, w, g, z, hw, hz, hg, hs, hδs, hδ, hs'⟩ := exists_swap hGd hGd₂ hM.isTypeA
    hM.closure_range hM.isTypeA' hM.closure_range' hm hM.apply_eq_zero_iff hPP hQ hφ
    fun i => ⟨LinearMap.ext fun x => (hM.apply_first i x).symm,
      LinearMap.ext fun x => (hM.apply_last i x).symm⟩
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m)
  -- the diagonal
  have hM' := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  have : Algebra.FiniteType k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := (StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)).2
  obtain ⟨h₂, _⟩ := isReductive_tensorProduct hGd hGd
  obtain ⟨hQr, _⟩ := isReductive_tensorProduct h₂ (isReductive_addMonoidAlgebra k (Module.Dual ℤ Z))
  have : Algebra.Smooth k ((Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) := hQr.1
  have h₃ : δ.comp M.dualHom = M.diagonal.comp M.dualHom := BialgHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => exact (hδ a b c).trans (M.diagonal_apply a b c).symm
  have hδM : δ = M.diagonal := StatementNotions.eq_of_map_eq fun ξ =>
    (hφ.bijective_map hM' hQr).1 (by rw [← HopfAlgebra.map_comp, h₃, HopfAlgebra.map_comp])
  subst hδM
  -- the central element
  obtain ⟨α, hα, h₀, h⟩ := hM.exists_simpleRoot hm
  obtain ⟨p, hp⟩ := exists_pointConjugationHom_eq hGd₂ Pd₂ hm hα h₀ h (BialgHom.ext hz)
  refine ⟨s, _, g.ofConv, p, ?_, rfl, BialgHom.ext hg, BialgHom.ext hδs, ?_, ?_⟩
  · have hw' : w.ofConv = z.ofConv.comp (pointConjugationHom g.ofConv : Hd₂ →ₐ[k] Hd₂) :=
      AlgHom.ext fun a => (congrArg (fun x => x.ofConv a) hw).trans (apply_conj g z a)
    refine BialgHom.ext fun a => Eq.trans ?_ (hs a).symm
    rw [hw']
    exact congrArg π (DFunLike.congr_fun (pointConjugationHom_comp_congr g.ofConv hp) a)
  · exact BialgHom.ext fun a => by
      rw [BialgHom.comp_apply, M.fst_apply, hs', M.snd_apply]
      simp
  · exact BialgHom.ext fun a => by
      rw [BialgHom.comp_apply, M.snd_apply, hs', M.fst_apply]
      simp

end MainEquivalence

end
