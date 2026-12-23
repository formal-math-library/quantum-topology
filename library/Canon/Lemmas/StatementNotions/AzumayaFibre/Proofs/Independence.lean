/-
The first order parts of the generators of the `ℓ`-centre are a basis.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Faithful
import Canon.Lemmas.StatementNotions.AzumayaFibre.LatticeSequence
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.CentreDerivative
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Deformation
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Dimension

/-!
# The first order parts of the central parameters

Serre's Lie algebra acts faithfully on some irreducible representation of the classical group, so
an element of the `ℓ`-centre has only one first order part in it.  The first order parts of all
elements form a Lie algebra that contains the Chevalley generators, and they are spanned by those of
the central parameters.  There are as many parameters as the dimension of Serre's Lie algebra, so
their first order parts are a basis.

## Main definitions

* `StatementNotions.AzumayaFibre.serreHom`: the action of Serre's Lie algebra on a representation.
* `StatementNotions.AzumayaFibre.centreLie`: the Lie algebra of the first order parts.

## Main results

* `StatementNotions.AzumayaFibre.HasDerivative.eq`: the first order part is unique.
* `StatementNotions.AzumayaFibre.exists_basis_hasDerivative`: the basis.
-/

open QuantumGroup ReductiveDatum envelopingAlgebra Canon.SerreAlgebra

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action of Serre's Lie algebra on a representation. -/
def serreHom (L : ClassicalRep G ℂ) :
    Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ⁅ℂ⁆ Module.End ℂ L.V :=
  { L.ρ.toLinearMap ∘ₗ ιLinear G ℂ ∘ₗ (serreMap G).toLinearMap with
    map_lie' := fun {x y} => by
      change L.ρ (ι G ℂ (serreMap G ⁅x, y⁆)) = _
      rw [LieHom.map_lie, ι_lie, map_sub, map_mul, map_mul]
      rfl }

/-- The action is faithful on some irreducible representation. -/
theorem exists_injective_serreHom (hq : G.IsFrobeniusOrder q) :
    ∃ (L : ClassicalRep G ℂ) (_ : Module.Finite ℂ L.V), Hopf.IsIrreducibleRep L.ρ ∧
      Function.Injective (serreHom L) := by
  obtain ⟨L, h, hL, hL0⟩ := exists_irreducible_classical hq
  have hgen (i) := lift_gen (k := ℂ) G.isSerreFamily_lieAlgebra i
  exact ⟨L, h, hL, G.cartan.injective_of_gen_ne_zero G.isFiniteType (serreHom L)
    (fun i h => (hL0 i).1 ((congrArg (fun x => L.ρ (ι G ℂ x)) (hgen i).2.1).symm.trans h))
    (fun i h => (hL0 i).2 ((congrArg (fun x => L.ρ (ι G ℂ x)) (hgen i).2.2).symm.trans h))⟩

/-- **The first order part in Serre's Lie algebra is unique.** -/
theorem HasDerivative.eq {hq : G.IsFrobeniusOrder q} {u u' : Uq.dckLocalForm ℂ G.cartan q}
    {x x' : Matrix.ToLieAlgebra ℂ G.cartan.cartan} (h : HasDerivative hq u (serreMap G x))
    (h' : HasDerivative hq u' (serreMap G x'))
    (hu : Uq.dckLocalMk ℂ G.cartan q u = Uq.dckLocalMk ℂ G.cartan q u') : x = x' := by
  obtain ⟨L, _, hL, hL0⟩ := exists_injective_serreHom hq
  obtain ⟨T⟩ := nonempty_formLattice hq L hL
  refine hL0 (LinearMap.ext fun v => ?_)
  obtain ⟨y, rfl⟩ := T.isReduction.surjective v
  obtain ⟨t, ht, ht'⟩ := h.congr hu L T y
  obtain ⟨s, hs, hs'⟩ := h' L T y
  exact ht'.symm.trans ((congrArg T.red (T.eq_of_smul_eq (ht.symm.trans hs))).trans hs')

variable [hq : Fact (G.IsFrobeniusOrder q)] {w : List I}

variable (q) in
/-- The Lie algebra of the first order parts of the elements of the `ℓ`-centre. -/
def centreLie (hw : G.cartan.IsLongestWord w) :
    LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ G.cartan.cartan) where
  carrier := {x | ∃ u, Uq.dckLocalMk ℂ G.cartan q u ∈
    Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q) ∧
      HasDerivative hq.1 u (serreMap G x)}
  zero_mem' := ⟨Uq.localSMul 0 1,
    by rw [Uq.dckLocalMk_localSMul, map_zero, zero_smul]; exact zero_mem _,
    by rw [map_zero]; exact HasDerivative.scalar 0⟩
  add_mem' := by
    rintro x x' ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    exact ⟨u + u', by rw [map_add]; exact add_mem hu hu', by rw [map_add]; exact h.add h'⟩
  smul_mem' := by
    rintro c x ⟨u, hu, h⟩
    refine ⟨Uq.localSMul (algebraMap ℂ _ c) u, ?_, ?_⟩
    · rw [Uq.dckLocalMk_localSMul]
      exact Subalgebra.smul_mem _ hu _
    · have h' := h.smul (algebraMap ℂ _ c)
      rwa [AlgHom.commutes, ← map_smul] at h'
  lie_mem' := by
    rintro x x' ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    have hc := Uq.lCenter_le_center G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime
      SmallHopf.isPrimitiveRoot w hu
    have hc' := Uq.lCenter_le_center G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime
      SmallHopf.isPrimitiveRoot w hu'
    obtain ⟨w, hw', e⟩ := Uq.exists_dckPoisson (Subalgebra.mem_center_iff.1 hc' _)
    refine ⟨w, ?_, LieHom.map_lie (serreMap G) x x' ▸ h.lie h' (Subtype.ext hw')⟩
    rw [← e, ← Uq.centreBracket_mk hc hc']
    exact Uq.centreBracket_mem_lCenter G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime
      SmallHopf.isPrimitiveRoot hw hu hu'

/-- All elements of Serre's Lie algebra are first order parts. -/
theorem mem_centreLie (hw : G.cartan.IsLongestWord w)
    (x : Matrix.ToLieAlgebra ℂ G.cartan.cartan) : x ∈ centreLie q hw := by
  have hgen (i : I) := Uq.generator_pow_mem_lCenter G.isFiniteType hq.1.one_lt hq.1.odd
    hq.1.coprime (SmallHopf.isPrimitiveRoot (q := q)) hw i
  have hlift (i : I) := lift_gen (k := ℂ) G.isSerreFamily_lieAlgebra i
  refine eq_top_of_genE_genF_mem G.cartan.cartan (centreLie q hw) (fun i => ?_) (fun i => ?_) x
  · obtain ⟨c, hc, h⟩ := exists_hasDerivative_E hq.1 i
    rw [← inv_smul_smul₀ hc (genE ℂ G.cartan.cartan i)]
    refine (centreLie q hw).smul_mem _
      ⟨_, by rw [map_pow, Uq.dckLocalMk_localE]; exact (hgen i).1, ?_⟩
    rw [map_smul]
    exact (hlift i).2.1 ▸ h
  · obtain ⟨c, hc, h⟩ := exists_hasDerivative_F hq.1 i
    rw [← inv_smul_smul₀ hc (genF ℂ G.cartan.cartan i)]
    refine (centreLie q hw).smul_mem _
      ⟨_, by rw [map_pow, Uq.dckLocalMk_localF]; exact (hgen i).2, ?_⟩
    rw [map_smul]
    exact (hlift i).2.2 ▸ h

/-- The first order parts of the central parameters span those of the `ℓ`-centre. -/
theorem lCenter_le_derivativeSubalgebra (hw : G.cartan.IsLongestWord w)
    {x : (Fin w.length ⊕ Fin w.length) ⊕ I → Matrix.ToLieAlgebra ℂ G.cartan.cartan}
    (hx : ∀ j, ∃ u, Uq.dckLocalMk ℂ G.cartan q u = centralParameter G q w j ∧
      HasDerivative hq.1 u (serreMap G (x j))) :
    Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q) ≤
      derivativeSubalgebra hq.1
        ((Submodule.span ℂ (Set.range x)).map (serreMap G).toLinearMap) := by
  set S := (Submodule.span ℂ (Set.range x)).map (serreMap G).toLinearMap
  have hS (j) : serreMap G (x j) ∈ S := ⟨x j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have hmem (j) : centralParameter G q w j ∈ derivativeSubalgebra hq.1 S := by
    obtain ⟨u, hu, h⟩ := hx j
    exact ⟨u, _, hS j, hu, h⟩
  rw [← Uq.range_lCenterHom G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime
    SmallHopf.isPrimitiveRoot hw]
  rintro _ ⟨f, rfl⟩
  refine LaurentCotangent.mem_of_coordinates ((derivativeSubalgebra hq.1 S).comap
    (Uq.lCenterHom G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime SmallHopf.isPrimitiveRoot hw))
    (fun r => ?_) (fun i => ?_) (fun i => ?_) (fun r => ?_) f
  · rw [Subalgebra.mem_comap, Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_neg]
    exact hmem (.inl (.inr r))
  · have h := add_mem (hmem (.inr i)) (one_mem _)
    rw [centralParameter, Sum.elim_inr, sub_add_cancel] at h
    rwa [Subalgebra.mem_comap, Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_torus, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  · refine ⟨_, _, ?_, ?_, hasDerivative_K hq.1 (Finsupp.single i (-1))⟩
    · obtain ⟨u, hu, h⟩ := hx (.inr i)
      obtain ⟨y, hy⟩ := h_rootSum_mem_range G (Finsupp.single i 1)
      have h2 := (hasDerivative_K hq.1 (Finsupp.single i 1)).add
        (HasDerivative.scalar (hq := hq.1) (-1))
      rw [add_zero, ← hy, ← map_smul] at h2
      have h3 := h.eq h2 (by
        rw [hu, map_add, Uq.dckLocalMk_localK, Uq.dckLocalMk_localSMul, map_one, map_neg, map_one,
          neg_smul, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        exact sub_eq_add_neg _ _)
      rw [Finsupp.single_neg, map_neg, ← lieAlgebra.hHom_apply, map_neg, lieAlgebra.hHom_apply,
        ← hy, smul_neg, ← map_smul, ← h3]
      exact neg_mem (hS (.inr i))
    · rw [Uq.dckLocalMk_localK]
      exact (Uq.coe_lCenterEquiv_torus ..).symm
  · rw [Subalgebra.mem_comap, Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_pos]
    exact hmem (.inl (.inl r))

variable (q) in
/-- **The first order parts of the central parameters are a basis** of Serre's Lie algebra. -/
theorem exists_basis_hasDerivative (hw : G.cartan.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length ⊕ Fin w.length) ⊕ I) ℂ
      (Matrix.ToLieAlgebra ℂ G.cartan.cartan), ∀ j, ∃ u,
        Uq.dckLocalMk ℂ G.cartan q u = centralParameter G q w j ∧
          HasDerivative hq.1 u (serreMap G (b j)) := by
  choose u x hu hx using fun j =>
    exists_hasDerivative_of_mem_lCenter hq.1 hw (centralParameter_mem_lCenter hw j)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range x) := fun y _ => by
    obtain ⟨v, hv, h⟩ := mem_centreLie (q := q) hw y
    obtain ⟨v', _, ⟨y', hy', rfl⟩, hv', h'⟩ := lCenter_le_derivativeSubalgebra hw
      (fun j => ⟨u j, hu j, hx j⟩) hv
    exact h.eq h' hv'.symm ▸ hy'
  have hcard : Fintype.card ((Fin w.length ⊕ Fin w.length) ⊕ I) =
      Module.finrank ℂ (Matrix.ToLieAlgebra ℂ G.cartan.cartan) := by
    rw [CartanDatum.finrank_toLieAlgebra G.isFiniteType hw, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, two_mul, add_comm]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank x hspan hcard, fun j => ⟨u j, hu j, ?_⟩⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hx j

end StatementNotions.AzumayaFibre

end
