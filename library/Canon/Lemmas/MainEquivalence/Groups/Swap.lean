import Canon.Lemmas.MainEquivalence.Groups.BlockExchange
import Canon.Lemmas.MainEquivalence.Groups.BlockLattice
import Canon.Lemmas.MainEquivalence.Groups.DiagonalExchange
import Canon.Lemmas.MainEquivalence.Groups.Lifts
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Groups.ProductCoroots
import Canon.Lemmas.MainEquivalence.Parabolic.DualLevi
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.StatementNotions.CartanTorus

/-!
# The exchange of two blocks in an adjoint group of type `A`

The adjoint group of type `A` of odd rank `2 m + 1` has a Levi subgroup `M` with two equal blocks,
which is isogenous to `G × G × T` for the adjoint group `G` of type `A` of rank `m` and a torus `T`.
An element `w` of the group normalises `M`, exchanges the blocks and inverts `T`. It is conjugate to
a central element of `M` by an element `g` that commutes with the diagonal of the two blocks.

## Main results

* `MainEquivalence.exists_swap`: the exchange of the blocks.
-/

noncomputable section

open Coalgebra HopfAlgebra WithConv TensorProduct SatakeTheory.Parabolic Set

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section Levi

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- The roots of a Levi subgroup have the same coroots. -/
theorem exists_isCoroot_leviPinning (hH : IsReductive k H) {P : Pinning k H X} {l : X →+ ℤ}
    (hl : P.IsDominant l) {α : X} (hα : α ∈ P.roots) (h0 : l α = 0) :
    ∃ c, P.IsCoroot α c ∧ (leviPinning hH P hl).IsCoroot α c := by
  obtain ⟨ι, _, R, b, -, -, -, -, hR, -⟩ := exists_decomposition hH P
  obtain ⟨c, hc, -⟩ := hasBasedRootDatum_leviPinning hH hR hl
  obtain ⟨i, rfl⟩ := hR.range_root.superset hα
  exact ⟨_, hR.isCoroot i, hc.isCoroot ⟨i, h0⟩⟩

end Levi

variable {m : ℕ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Y : Type u} [AddCommGroup Y] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] {D : Pinning k Hd Y} {β : Fin m → Y} {Hd' : Type u} [CommRing Hd']
  [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd'] [ConnectedSpace (PrimeSpectrum Hd')] {Y' : Type u}
  [AddCommGroup Y'] [Module.Free ℤ Y'] [Module.Finite ℤ Y'] {D' : Pinning k Hd' Y'}
  {β' : Fin (2 * m + 1) → Y'} {W V U : Type u} [AddCommGroup W] [Module.Free ℤ W]
  [Module.Finite ℤ W] [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup U]
  [Module.Free ℤ U] [Module.Finite ℤ U] {T : Pinning k (AddMonoidAlgebra k W) W}
  {DD : Pinning k (Hd ⊗[k] Hd) V} {R : Pinning k ((Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k W) U}
  {i₁ i₂ : Y →+ V} {j : V →+ U} {j' : W →+ U}

/-- **The exchange of two blocks.** Let `φ` be the functions of an isogeny from the Levi subgroup
`M` with two equal blocks in an adjoint group of type `A` to `G × G × T`. The automorphism `s` of
`M` that exchanges the factors and inverts `T` is conjugation by a point `w` of the large group. It
fixes the diagonal `δ : G → M`, and `w` is conjugate to a central point `z` of `M` by a point `g`
that commutes with the diagonal. -/
theorem exists_swap (hHd : IsReductive k Hd) (hHd' : IsReductive k Hd') (hβ : IsTypeA D β)
    (had : AddSubgroup.closure (range β) = ⊤) (hβ' : IsTypeA D' β')
    (had' : AddSubgroup.closure (range β') = ⊤) {μ : Y' →+ ℤ} (hμ : D'.IsDominant μ)
    (hμβ : ∀ i, μ (β' i) = 0 ↔ (i : ℕ) ≠ m) (hDD : IsProduct D D DD i₁ i₂)
    (hR : IsProduct DD T R j j')
    {φ : (Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k W →ₐc[k] Hd' ⧸ fixedIdeal (innerAction D'.torus) μ}
    {f : U →+ Y'} (hφ : IsIsogeny (leviPinning hHd' D' hμ) R φ f)
    (hf : ∀ i : Fin m, f (j (i₁ (β i))) = β' ⟨i, by omega⟩ ∧
      f (j (i₂ (β i))) = β' ⟨m + 1 + i, by omega⟩) :
    ∃ (δ : Hd' ⧸ fixedIdeal (innerAction D'.torus) μ →ₐc[k] Hd)
      (s : Hd' ⧸ fixedIdeal (innerAction D'.torus) μ →ₐc[k]
        Hd' ⧸ fixedIdeal (innerAction D'.torus) μ) (w g z : WithConv (Hd' →ₐ[k] k)),
      w = g * z * g⁻¹ ∧
      (∀ a, Ideal.Quotient.mk (fixedIdeal (innerAction D'.torus) μ) (pointConjugation z.ofConv a) =
        Ideal.Quotient.mk _ a) ∧
      (∀ a, δ (Ideal.Quotient.mk _ (pointConjugation g.ofConv a)) = δ (Ideal.Quotient.mk _ a)) ∧
      (∀ a, s (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (pointConjugation w.ofConv a)) ∧
      (∀ a, δ (s a) = δ a) ∧
      (∀ a b c, δ (φ ((a ⊗ₜ b) ⊗ₜ c)) = counit (R := k) c • (a * b)) ∧
      ∀ a b c, s (φ ((a ⊗ₜ b) ⊗ₜ c)) = φ ((b ⊗ₜ a) ⊗ₜ antipode k c) := by
  let M := leviPinning hHd' D' hμ
  have hM := isReductive_levi hHd' D'.toBorelTorus μ
  have : Algebra.FiniteType k (Hd' ⧸ fixedIdeal (innerAction D'.torus) μ) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := (StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k W).2
  obtain ⟨hDDr, _⟩ := isReductive_tensorProduct hHd hHd
  obtain ⟨hRr, _⟩ := isReductive_tensorProduct hDDr (isReductive_addMonoidAlgebra k W)
  have : Algebra.Smooth k ((Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k W) := hRr.1
  -- the roots inside the blocks
  have hf' (i : Fin m) : f (j (i₁ (β i))) = β' (blockRoot 0 i) ∧
      f (j (i₂ (β i))) = β' (blockRoot 1 i) :=
    ⟨(hf i).1, (hf i).2.trans (congrArg β' (Fin.ext (by simp [blockRoot, add_comm])))⟩
  have hμ' (a i) : μ (β' (blockRoot a i)) = 0 := (hμβ _).2 <| by
    have := i.2
    fin_cases a
    · exact i.2.ne
    · change (i : ℕ) + (m + 1) * 1 ≠ m
      omega
  have hMs {α} (hα : α ∈ M.simpleRoots) : ∃ a i, α = β' (blockRoot a i) := by
    obtain ⟨hα, h0⟩ := (simpleRoots_leviBorelTorus hHd' D'.toBorelTorus hμ).subset hα
    rw [← hβ'.range_eq] at hα
    obtain ⟨l, rfl⟩ := hα
    have hl := (hμβ l).1 h0
    by_cases h : (l : ℕ) < m
    · exact ⟨0, ⟨l, h⟩, rfl⟩
    · exact ⟨1, ⟨l - (m + 1), by omega⟩, congrArg β' (Fin.ext (by simp [blockRoot]; omega))⟩
  -- the exchange and the sum of the blocks on characters
  obtain ⟨x, hxi, hx, hxr, -⟩ := hβ.exists_coordinates hHd had
  obtain ⟨x', hxi', hx', hxr', hxc'⟩ := hβ'.exists_coordinates hHd' had'
  obtain ⟨σ, ν, hσ, hν, hνσ, hσν⟩ := exists_blockSwap_blockSum hxi hxr hxi' hxr'
  have hσβ (a i) : σ (β' (blockRoot a i)) = β' (blockRoot (Equiv.swap 0 1 a) i) :=
    hxi' (funext fun p ↦ by
      obtain ⟨⟨b, c⟩, rfl⟩ := (blockEquiv m).surjective p
      rw [hσ, hx', hx', blockSwap_apply]
      simp only [castSucc_blockRoot, succ_blockRoot, Pi.sub_apply, Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Equiv.swap_apply_eq_iff])
  have hνβ (a i) : ν (β' (blockRoot a i)) = β i :=
    hxi (funext fun p ↦ by
      rw [hν, hx', hx]
      simp only [castSucc_blockRoot, succ_blockRoot, Pi.sub_apply, Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      fin_cases a <;> simp)
  have hj' (t) : σ (f (j' t)) = -f (j' t) ∧ ν (f (j' t)) = 0 := hσν _ fun a i ↦ by
    obtain ⟨c, hc, hcM⟩ := exists_isCoroot_leviPinning hHd' hμ (D'.positiveRoots_subset <|
      D'.simpleRoots_subset (hβ'.range_eq ▸ mem_range_self (blockRoot a i))) (hμ' a i)
    obtain ⟨v, hv⟩ : ∃ v, f (j v) = β' (blockRoot a i) := by
      fin_cases a
      exacts [⟨_, (hf' i).1⟩, ⟨_, (hf' i).2⟩]
    rw [← sub_eq_zero, ← hxc' _ c hc]
    rw [← hv] at hcM
    exact DFunLike.congr_fun (hR.comp_eq_zero_of_isCoroot
      (hφ.isCoroot_comp ((hφ.mem_roots_iff hM hRr).1 hcM.1) hcM)) t
  -- the diagonal `δ` and the automorphism `s`
  have hφi := hφ.bijective_map hM hRr
  obtain ⟨δ, hδ, hδt⟩ := exists_comp_eq_of_bijective_map hHd hφi (hφ.comp_diagonalHom hDD hR
    (AddMonoidHom.eq_of_eqOn_dense had <| by
      rintro _ ⟨i, rfl⟩
      exact (congrArg ν (hf' i).1).trans (hνβ 0 i))
    (AddMonoidHom.eq_of_eqOn_dense had <| by
      rintro _ ⟨i, rfl⟩
      exact (congrArg ν (hf' i).2).trans (hνβ 1 i))
    (AddMonoidHom.ext fun t ↦ (hj' t).2))
  obtain ⟨s, hs, hst⟩ := exists_comp_eq_of_bijective_map (P := M) hM hφi (hφ.comp_exchangeHom hDD hR
    (AddMonoidHom.eq_of_eqOn_dense had <| by
      rintro _ ⟨i, rfl⟩
      exact (congrArg σ (hf' i).1).trans ((hσβ 0 i).trans (hf' i).2.symm))
    (AddMonoidHom.eq_of_eqOn_dense had <| by
      rintro _ ⟨i, rfl⟩
      exact (congrArg σ (hf' i).2).trans ((hσβ 1 i).trans (hf' i).1.symm))
    (AddMonoidHom.ext fun t ↦ (hj' t).1))
  -- the vectors of the pinnings
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D'.torus) μ)
  have hπt (l) : PointDerivation.map π (torusLie M.torus l) = torusLie D'.torus l :=
    map_torusLie_eq _ _ _
  have hπv (a i) : PointDerivation.map π (M.rootVector (β' (blockRoot a i))) =
      D'.rootVector (β' (blockRoot a i)) := map_rootVector_leviPinning hHd' D' hμ (hμ' a i)
  have hφv (i) : PointDerivation.map φ (M.rootVector (β' (blockRoot 0 i))) =
      R.rootVector (j (i₁ (β i))) ∧ PointDerivation.map φ (M.rootVector (β' (blockRoot 1 i))) =
        R.rootVector (j (i₂ (β i))) := by
    rw [← (hf' i).1, ← (hf' i).2]
    exact ⟨hφ.map_rootVector _, hφ.map_rootVector _⟩
  have hδv (i) : PointDerivation.map δ (D.rootVector (β i)) =
      M.rootVector (β' (blockRoot 0 i)) + M.rootVector (β' (blockRoot 1 i)) := hφi.1 <| by
    rw [← HopfAlgebra.map_comp, hδ, hDD.map_diagonalHom hR, map_add, (hφv i).1, (hφv i).2]
  have hsv (a i) : PointDerivation.map s (M.rootVector (β' (blockRoot a i))) =
      M.rootVector (β' (blockRoot (Equiv.swap 0 1 a) i)) := hφi.1 <| by
    rw [← HopfAlgebra.map_comp, hs, HopfAlgebra.map_comp]
    fin_cases a
    · exact (congrArg _ (hφv i).1).trans ((hDD.map_exchangeHom hR _).1.trans (hφv i).2.symm)
    · exact (congrArg _ (hφv i).2).trans ((hDD.map_exchangeHom hR _).2.trans (hφv i).1.symm)
  -- the points
  obtain ⟨w, g, z, hwgz, hwt, hgt, hzt, hwv, hgv, hzv⟩ :=
    exists_points_blockSwap hHd' hβ' had' hx' hσ
  have hz : π.comp (pointConjugationHom z) = π := bialgHom_ext_pinning (P := M) hM
    (fun l ↦ by rw [HopfAlgebra.map_comp, hπt]; exact hzt l) fun α hα ↦ by
      obtain ⟨a, i, rfl⟩ := hMs hα
      rw [HopfAlgebra.map_comp, hπv]
      exact hzv a i
  have hg : (δ.comp π).comp (pointConjugationHom g) = δ.comp π := bialgHom_ext_pinning (P := D) hHd
    (fun l ↦ by
      rw [HopfAlgebra.map_comp, HopfAlgebra.map_comp, map_torusLie_eq, hδt,
        torusLie_mapDomainBialgHom_comp, hπt]
      exact hgt _ (by rw [AddMonoidHom.comp_assoc, hνσ])) fun α hα ↦ by
      rw [← hβ.range_eq] at hα
      obtain ⟨i, rfl⟩ := hα
      rw [HopfAlgebra.map_comp, HopfAlgebra.map_comp, hδv, map_add, hπv, hπv]
      exact hgv i
  have hw : s.comp π = π.comp (pointConjugationHom w) := bialgHom_ext_pinning (P := M) hM
    (fun l ↦ by
      rw [HopfAlgebra.map_comp, HopfAlgebra.map_comp, map_torusLie_eq, hst, hπt,
        torusLie_mapDomainBialgHom_comp, hπt]
      exact (hwt l).symm) fun α hα ↦ by
      obtain ⟨a, i, rfl⟩ := hMs hα
      rw [HopfAlgebra.map_comp, HopfAlgebra.map_comp, hsv, hπv, hπv]
      exact (hwv a i).symm
  have hδs : δ.comp s = δ := StatementNotions.eq_of_map_eq fun ξ ↦ hφi.1 <| by
    rw [← HopfAlgebra.map_comp, ← HopfAlgebra.map_comp, BialgHom.comp_assoc, hs,
      ← BialgHom.comp_assoc, hδ, diagonalHom_comp_exchangeHom]
  exact ⟨δ, s, toConv w, toConv g, toConv z, hwgz, DFunLike.congr_fun hz, DFunLike.congr_fun hg,
    DFunLike.congr_fun hw, DFunLike.congr_fun hδs,
    fun a b c ↦ (DFunLike.congr_fun hδ _).trans (diagonalHom_tmul a b c),
    fun a b c ↦ (DFunLike.congr_fun hs _).trans (congrArg φ (exchangeHom_tmul a b c))⟩

end MainEquivalence

end
