/-
A covering group with simply connected derived group, with its points and its Weyl group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.AuxiliaryOrder
import Canon.Lemmas.StatementNotions.GenusOne.CoveringDatum
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.SimplyConnectedLattice

/-!
# A covering group with simply connected derived group

If a reductive group and a root of unity satisfy the standing assumption, the group has a covering
group with simply connected derived group whose index is prime to the order of the root of unity
(`StatementNotions.GenusOne.exists_covering_datum`).
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs

namespace StatementNotions.GenusOne

/-- **A covering group with simply connected derived group**: `f` embeds the weights of the group in
those of the covering group. The points of the torus and the elements of the Weyl group come from
those of the covering group, which has data of a braiding for the roots of unity of the group of an
order prime to the index `N`. -/
theorem exists_covering_datum {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (hGq : SatisfiesRootOfUnityAssumption G q) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M)
      (G' : ReductiveDatum I M) (f : Λ →+ M) (N : ℕ), 0 < N ∧ N.Coprime (orderOf q) ∧
      G'.cartan = G.cartan ∧ Function.Injective f ∧ (∀ i, f (G.root i) = G'.root i) ∧
      (∀ i x, G'.coroot i (f x) = G.coroot i x) ∧ (∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) ∧
      (∀ y : M, N • y ∈ f.range) ∧
      (∀ s : Multiplicative Λ →* ℂˣ, ∃ s' : Multiplicative M →* ℂˣ,
        s'.comp (AddMonoidHom.toMultiplicative f) = s) ∧
      (∀ q' : ℂˣ, SatisfiesRootOfUnityAssumption G q' → N.Coprime (orderOf q') →
        ∃ D : RibbonDatum G' ℂ q', IsFactorisableBraiding D) ∧
      ∀ v ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
        ∃ v' ∈ Subgroup.closure (Set.range (rootDatum G').reflection), ∀ x, v' (f x) = f (v x) := by
  obtain ⟨N, M, G', hN, hNq, hM, hC, hroot, hcoroot, hG'⟩ :=
    exists_reductiveDatum_forall_exists_coroot_eq hGq
  let f : Λ →+ M :=
    AddMonoidHom.mk' (fun x => ⟨N • x, hM x⟩) fun x y => Subtype.ext (smul_add N x y)
  have hf (i) : f (G.root i) = G'.root i := Subtype.ext (hroot i).symm
  have hf' (i x) : G'.coroot i (f x) = G.coroot i x := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') ((hcoroot i _).trans ?_)
    exact (map_nsmul _ _ _).trans (nsmul_eq_mul _ _)
  refine ⟨M, inferInstance, inferInstance, inferInstance, G', f, N, hN, hNq, hC, fun x y h => ?_,
    hf, hf', hG', fun y => ⟨y, rfl⟩, fun s => ?_, fun q' hq' hNq' =>
      exists_isFactorisableBraiding_covering hq' hN hNq' hM hC hroot hcoroot, fun v hv => ?_⟩
  · have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
    exact nsmul_right_injective hN.ne' (congrArg Subtype.val h)
  · obtain ⟨c, hc⟩ := exists_forall_pow_eq hN.ne' s
    exact ⟨c.comp (AddMonoidHom.toMultiplicative M.subtype.toAddMonoidHom),
      MonoidHom.ext fun x => (map_pow c x N).trans (hc x)⟩
  · rw [← pointWeylGroup_one] at hv ⊢
    exact exists_covering_forall_apply_eq (c := 1) hC hf hf' hv

end StatementNotions.GenusOne
