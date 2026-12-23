/-
A faithful action of the quantum group of a reductive group modulo its l-centre.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.ShortProofs.CharacterVariety.BraidingCharacters
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction
import Canon.Lemmas.StatementNotions.SmallHopf.HomogeneousBasis

/-!
# The quantum group modulo its `l`-centre

Lemmas only.  Let `q` be a root of unity of order `l`.  The quantum group `U` of a reductive group
modulo the augmentation ideal of its `l`-centre has at most the dimension of the small quantum
group.  If the `l`-centre acts by the counit on all objects, then the quotient acts faithfully on
some object, because its image there contains the one of the small quantum group.

## Main results

* `StatementNotions.GenusOne.powerPart_le_center`: the `l`-centre is central.
* `StatementNotions.GenusOne.exists_forall_weightAction_eq_zero`
-/

noncomputable section

open ChainFactorization QuantumGroup ShortProofs

namespace StatementNotions.GenusOne

open Uq.latticeSpecialization

section Monomials

variable {I k Λ : Type*} [DecidableEq I] [Field k] [AddCommGroup Λ] {C : CartanDatum I} {w : List I}
  {ζ : kˣ}

/-- The powers of a root vector. -/
private theorem specE_single (r : Fin w.length) (n : ℕ) :
    Uq.specE C ζ w (Pi.single r n) = Uq.deConciniKacSpecialization.posRootVector k C ζ w r ^ n := by
  refine MulOpposite.op_injective ?_
  rw [Uq.specE, MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn,
    OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by simp [Pi.single_eq_of_ne hs]]
  simp

variable [Fintype I] (hC : C.IsFiniteType) (hw : C.IsLongestWord w) (hg : Uq.IsGoodValue C ζ)
  (R : LatticeDatum C Λ)

/-- The monomials as products of powers. -/
private theorem monomial_eq (a b : Fin w.length → ℕ) (x : Λ) : monomial R hC hg hw (a, x, b) =
    (List.ofFn fun r => ofRootLattice R (Uq.chevalleySpec k C ζ
      (Uq.deConciniKacSpecialization.posRootVector k C ζ w r)) ^ a r).prod * K k R ζ x *
        (List.ofFn fun r => ofRootLattice R
          (Uq.deConciniKacSpecialization.posRootVector k C ζ w r) ^ b r).prod := by
  have h0 : Uq.deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← Uq.specHom_K hg, Uq.K_zero, map_one]
  simp [monomial, Uq.specMonomial_eq_mul hC hg hw, h0, List.prod_eq_one, map_list_prod,
    Function.comp_def]

/-- The exponents of a monomial can be reduced modulo `l` over a central subalgebra that contains
the `l`-th powers of the root vectors and of the torus. -/
theorem exists_monomial_eq_mul {Z : Subalgebra k (Uq.latticeSpecialization k R ζ)}
    (hZ : Z ≤ Subalgebra.center k _) {l : ℕ}
    (hE : ∀ r, ofRootLattice R (Uq.specE C ζ w (Pi.single r l)) ∈ Z)
    (hF : ∀ r, ofRootLattice R (Uq.specF C ζ w (Pi.single r l)) ∈ Z) (hK : ∀ x, K k R ζ (l • x) ∈ Z)
    (a b : Fin w.length → ℕ) (x y : Λ) : ∃ z ∈ Z, monomial R hC hg hw (a, x + l • y, b) =
      z * monomial R hC hg hw (fun r => a r % l, x, fun r => b r % l) := by
  simp only [Uq.specF, specE_single, map_pow] at hE hF
  obtain ⟨z, hz, e⟩ := exists_prod_pow_eq_mul_prod_mod Z hZ l _ hF a
  obtain ⟨z', hz', e'⟩ := exists_prod_pow_eq_mul_prod_mod Z hZ l _ hE b
  have c {v} (hv : v ∈ Z) (u) : u * v = v * u := Subalgebra.mem_center_iff.1 (hZ hv) u
  refine ⟨z * K k R ζ (l • y) * z', mul_mem (mul_mem hz (hK y)) hz', ?_⟩
  rw [monomial_eq, monomial_eq, e, e', add_comm x, ← K_mul_K, c hz' (z * _), ← mul_assoc _ z',
    c hz', ← mul_assoc (z * _), mul_assoc z (List.prod _), c (hK y)]
  simp only [mul_assoc]

end Monomials

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The `l`-centre is central. -/
theorem powerPart_le_center : powerPart G q ≤ Subalgebra.center ℂ _ := by
  refine sup_le (sup_le inf_le_right inf_le_right) (Algebra.adjoin_le ?_)
  rintro _ ⟨x, rfl⟩
  have h0 (i) : q ^ G.weightDatum.pairing i (orderOf q • x) = 1 := by
    rw [map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have h : Subalgebra.centralizer ℂ {K ℂ G.weightDatum q (orderOf q • x)} = ⊤ := by
    rw [eq_top_iff, ← adjoin_eq_top, Algebra.adjoin_le_iff]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩) <;>
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · rw [K_mul_E, h0, Units.val_one, one_smul]
    · rw [K_mul_F, zpow_neg, h0, inv_one, Units.val_one, one_smul]
    · rw [K_mul_K, K_mul_K, add_comm]
  exact Subalgebra.mem_center_iff.2 fun y =>
    ((Subalgebra.mem_centralizer_iff ℂ).1 (h.ge (Algebra.mem_top (x := y))) _ rfl).symm

variable [hq : Fact (G.IsFrobeniusOrder q)]

open Classical in
/-- The exponents of a monomial can be reduced modulo the order of `q` over the `l`-centre. -/
private theorem exists_smallMonomial_eq_mul {w : List I} (hw : G.cartan.IsLongestWord w)
    (a b : Fin w.length → ℕ) (x y : Λ) : ∃ z ∈ powerPart G q,
      monomial G.weightDatum G.isFiniteType SmallHopf.isGoodValue hw (a, x + orderOf q • y, b) =
        z * monomial G.weightDatum G.isFiniteType SmallHopf.isGoodValue hw
          (fun r => a r % orderOf q, x, fun r => b r % orderOf q) := by
  have hr (r r' : Fin w.length) : orderOf q ∣ (Pi.single r (orderOf q) : Fin w.length → ℕ) r' := by
    obtain rfl | h := eq_or_ne r' r
    · rw [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne h]
  refine exists_monomial_eq_mul G.isFiniteType hw SmallHopf.isGoodValue _ powerPart_le_center
    (fun r => ?_) (fun r => ?_) (fun x => ?_) a b x y
  · have h := (Uq.span_specE_powers G.isFiniteType hw hq.1.one_lt hq.1.odd hq.1.coprime
      SmallHopf.isPrimitiveRoot G.weightDatum (injective_rootSum_weightDatum G)).le
        (Submodule.subset_span ⟨Pi.single r (orderOf q), hr r, rfl⟩)
    exact (le_sup_left.trans le_sup_left : _ ≤ powerPart G q) h
  · have h := (Uq.span_specF_powers G.isFiniteType hw hq.1.one_lt hq.1.odd hq.1.coprime
      SmallHopf.isPrimitiveRoot G.weightDatum (injective_rootSum_weightDatum G)).le
        (Submodule.subset_span ⟨Pi.single r (orderOf q), hr r, rfl⟩)
    exact (le_sup_right.trans le_sup_left : _ ≤ powerPart G q) h
  · exact (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨x, rfl⟩)

variable {D : RibbonDatum G ℂ q}

/-- The small quantum group acts through the quantum group with the torus of the weights. -/
theorem rep_mem_range_weightAction (hD : IsFactorisableBraiding D) (V : FreeLusztigRep G ℂ q)
    (a : SmallHopf G q) : SmallHopf.rep V a ∈ (weightAction D V.obj).range := by
  have hK (μ) : SmallHopf.rep V (SmallHopf.K G q μ) ∈ (weightAction D V.obj).range := by
    obtain ⟨y, hy⟩ := hD.exists_bicharacter_eq hq.1
      (c := (zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative μ)) fun x => by
        change (q ^ μ x.toAdd) ^ orderOf q = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow]
    refine ⟨K ℂ _ q (2 • y), V.obj.linearMap_ext fun x v hv => ?_⟩
    change weightAction D V.obj _ v = _
    have h : D.bicharacter (2 • y) x = q ^ μ x := by
      refine Eq.trans ?_ (hy x)
      rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm x,
        two_nsmul, map_add, AddMonoidHom.add_apply, zpow_add]
    rw [SmallHopf.rep_K_apply V μ hv, weightAction_K, V.obj.scale_apply_of_mem _ hv, h]
  have h {S : Set (SmallHopf G q)} (hS : ∀ s ∈ S, SmallHopf.rep V s ∈ (weightAction D V.obj).range)
      {a} (ha : a ∈ Algebra.adjoin ℂ S) : SmallHopf.rep V a ∈ (weightAction D V.obj).range :=
    Algebra.adjoin_le (S := (weightAction D V.obj).range.comap (SmallHopf.rep V)) hS ha
  refine SmallHopf.triangular_induction (p := fun a => SmallHopf.rep V a ∈ _)
    (fun a b ha hb => ?_) (fun f hf k hk g hg => ?_) a
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (h ?_ hf) (h ?_ hk)) (h ?_ hg)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, weightAction_F D V.obj i⟩
    · rintro _ ⟨μ, rfl⟩
      exact hK μ
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, weightAction_E D V.obj i⟩

/-- **The quantum group modulo its `l`-centre** acts faithfully on some object, if the `l`-centre
acts by the counit on all of them. -/
theorem exists_forall_weightAction_eq_zero (hD : IsFactorisableBraiding D)
    (h : ∀ (V : FreeLusztigRep G ℂ q), ∀ z ∈ powerPart G q,
      weightAction D V.obj z = Coalgebra.counit (R := ℂ) z • 1) :
    ∃ V : FreeLusztigRep G ℂ q, ∀ u, weightAction D V.obj u = 0 →
      u ∈ Ideal.span {z | z ∈ powerPart G q ∧ Coalgebra.counit (R := ℂ) z = 0} := by
  classical
  obtain ⟨V, hV⟩ := SmallHopf.exists_injective_rep hq.1
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨B, -⟩ := SmallHopf.exists_basis (q := q) hw
  have hl : (orderOf q : ℤ) ≠ 0 := by have := hq.1.one_lt; omega
  let J := Ideal.span {z | z ∈ powerPart G q ∧ Coalgebra.counit (R := ℂ) z = 0}
  let b := Module.finBasis ℤ Λ
  let s (p : (Fin w.length → Fin (orderOf q)) × (Fin w.length → Fin (orderOf q)) ×
      (Fin (Module.finrank ℤ Λ) → Fin (orderOf q))) :=
    monomial G.weightDatum G.isFiniteType (SmallHopf.isGoodValue (q := q)) hw
      (fun r => (p.1 r : ℕ), ∑ j, (p.2.2 j : ℤ) • b j, fun r => (p.2.1 r : ℕ))
  -- the monomials with small exponents span the quotient
  have h1 (u) : u ∈ J.restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range s) := by
    obtain ⟨b', hb'⟩ := exists_basis_monomial (k := ℂ) G.isFiniteType
      (SmallHopf.isGoodValue (q := q)) hw (injective_rootSum_weightDatum G)
    suffices ⊤ ≤ J.restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range s) from this trivial
    rw [← b'.span_eq, hb', Submodule.span_le]
    rintro _ ⟨⟨a, y, a'⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := exists_smallMonomial_eq_mul (q := q) hw a a'
      (∑ j, (b.repr y j % orderOf q) • b j) (∑ j, (b.repr y j / orderOf q) • b j)
    have hy : (∑ j, (b.repr y j % orderOf q) • b j) +
        orderOf q • ∑ j, (b.repr y j / orderOf q) • b j = y := by
      conv_rhs => rw [← b.sum_repr y]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_mul_ediv]
    rw [hy] at e
    have h0 (j) := Int.emod_nonneg (b.repr y j) hl
    have h2 (j) := Int.emod_lt_of_pos (b.repr y j) (lt_of_le_of_ne (Int.natCast_nonneg _) hl.symm)
    have hs : monomial G.weightDatum G.isFiniteType (SmallHopf.isGoodValue (q := q)) hw
        (fun r => a r % orderOf q, ∑ j, (b.repr y j % orderOf q) • b j, fun r => a' r % orderOf q) =
          s (fun r => ⟨a r % orderOf q, Nat.mod_lt _ (by omega)⟩,
            fun r => ⟨a' r % orderOf q, Nat.mod_lt _ (by omega)⟩,
            fun j => ⟨(b.repr y j % orderOf q).toNat, by have := h0 j; have := h2 j; omega⟩) := by
      simp only [s, Int.toNat_of_nonneg (h0 _)]
    rw [SetLike.mem_coe, e, hs, ← sub_add_cancel z (algebraMap ℂ _ (Coalgebra.counit z)), add_mul]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [← Subalgebra.mem_center_iff.1 (powerPart_le_center (sub_mem hz (algebraMap_mem _ _)))]
      refine J.mul_mem_left _ (Ideal.subset_span ⟨sub_mem hz (algebraMap_mem _ _), ?_⟩)
      rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  -- the ideal acts by zero
  have hJ {u} (hu : u ∈ J) : weightAction D V.obj u = 0 := by
    refine (Ideal.span_le (I := RingHom.ker (weightAction D V.obj))).2 ?_ hu
    rintro z ⟨hz, hz0⟩
    exact (h V z hz).trans (by rw [hz0, zero_smul])
  have h2 : LinearIndependent ℂ fun p => weightAction D V.obj (s p) := by
    have : Module.Finite ℂ V.obj.V := V.property.1
    rw [linearIndependent_iff_card_le_finrank_span, ← Module.finrank_eq_card_basis B,
      ← LinearMap.finrank_range_of_inj (f := (SmallHopf.rep V).toLinearMap) hV]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨u, hu⟩ := rep_mem_range_weightAction hD V a
    obtain ⟨j, hj, v, hv, rfl⟩ := Submodule.mem_sup.1 (h1 u)
    have h3 := Submodule.mem_map_of_mem (f := (weightAction D V.obj).toLinearMap) hv
    rw [Submodule.map_span, ← Set.range_comp] at h3
    change SmallHopf.rep V a ∈ _
    rw [← hu]
    change weightAction D V.obj (j + v) ∈ _
    rw [map_add, hJ hj, zero_add]
    exact h3
  refine ⟨V, fun u hu => ?_⟩
  obtain ⟨j, hj, v, hv, rfl⟩ := Submodule.mem_sup.1 (h1 u)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  rw [map_add, hJ hj, zero_add, map_sum] at hu
  simp only [map_smul] at hu
  have h4 := Fintype.linearIndependent_iff.1 h2 c hu
  simpa [h4] using hj

end StatementNotions.GenusOne

end
