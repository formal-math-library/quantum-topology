/-
The specialised form of a lattice as a base change of the one of a sublattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# The specialised form of a lattice over the one of a sublattice

Let `f : Λ → M` be an injective map of lattices that respects the simple roots and the pairings with
them, with an index prime to `l`.  Then the specialised form of `M` is the one of `Λ` with scalars
extended from the `l`-centre of `Λ` to the `l`-centre of `M`.

## Main results

* `Uq.latticeSpecialization.exists_ringHom_map`: the map of the `l`-centres.
* `Uq.latticeSpecialization.isBaseChange_map`: the base change.
-/

noncomputable section

open Module TensorProduct

namespace QuantumGroup.Uq

variable {I Λ M : Type*} [AddCommGroup Λ] [AddCommGroup M] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {D : LatticeDatum C M} {f : Λ →+ M}

/-- A map of lattices that respects the simple roots is the identity on the root lattice. -/
theorem comp_rootSum (hroot : ∀ i, f (R.root i) = D.root i) : f.comp (rootSum R) = rootSum D :=
  Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int <| by
    have h1 := rootSum_root R i
    have h2 := rootSum_root D i
    change rootSum R (Finsupp.single i 1) = _ at h1
    change rootSum D (Finsupp.single i 1) = _ at h2
    simp [h1, h2, hroot]

namespace latticeSpecialization

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] {ζ : kˣ} {l : ℕ} {w : List I}

/-- The induced map sends monomials to monomials. -/
theorem map_monomial (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
    (hroot : ∀ i, f (R.root i) = D.root i) (hpair : ∀ i x, D.pairing i (f x) = R.pairing i x)
    (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) :
    map f hroot hpair (monomial R hC hg hw p) = monomial D hC hg hw (p.1, f p.2.1, p.2.2) := by
  have h : (map f hroot hpair).comp (ofRootLattice R) = ofRootLattice (k := k) (ζ := ζ) D := by
    refine AlgHom.ext_of_adjoin_eq_top (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
    · simp
    · simp
    · rw [AlgHom.comp_apply, ofRootLattice_K, map_K, ofRootLattice_K, ← comp_rootSum hroot]
      rfl
  simp only [monomial, map_mul, map_K, ← h, AlgHom.comp_apply]

/-- **The induced map sends the `l`-centre into the `l`-centre.** -/
theorem exists_ringHom_map (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
    (hroot : ∀ i, f (R.root i) = D.root i) (hpair : ∀ i x, D.pairing i (f x) = R.pairing i x)
    {Z Z' : Type*} [CommRing Z] [CommRing Z'] [Algebra Z (latticeSpecialization k R ζ)]
    [Algebra Z' (latticeSpecialization k D ζ)]
    (hZR : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p)))
    (hZ' : Function.Injective (algebraMap Z' (latticeSpecialization k D ζ)))
    (hZD : ∀ x, x ∈ (algebraMap Z' (latticeSpecialization k D ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial D hC hg hw (l • p))) :
    ∃ φ : Z →+* Z', ∀ z, algebraMap Z' (latticeSpecialization k D ζ) (φ z) =
      map f hroot hpair (algebraMap Z (latticeSpecialization k R ζ) z) := by
  have h (z : Z) : map f hroot hpair (algebraMap Z (latticeSpecialization k R ζ) z) ∈
      (algebraMap Z' (latticeSpecialization k D ζ)).range := by
    have h : Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p)) ≤
        (Submodule.span k (Set.range fun p => monomial D hC hg hw (l • p))).comap
          (map f hroot hpair).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨(p.1, f p.2.1, p.2.2), by simp [map_monomial]⟩
    exact (hZD _).2 (h ((hZR _).1 ⟨z, rfl⟩))
  let e : Z' ≃+* (algebraMap Z' (latticeSpecialization k D ζ)).range :=
    .ofBijective (algebraMap Z' (latticeSpecialization k D ζ)).rangeRestrict
      ⟨fun x y h => hZ' (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  exact ⟨e.symm.toRingHom.comp (((map f hroot hpair).toRingHom.comp (algebraMap Z _)).codRestrict
    _ h), fun z => congrArg Subtype.val (e.apply_symm_apply _)⟩

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The specialised form of a lattice is a base change** of the one of a sublattice of index prime
to `l`, along the map of the `l`-centres. -/
theorem isBaseChange_map (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (hD : Function.Injective (rootSum D))
    -- the sublattice
    (hf : Function.Injective f) (hroot : ∀ i, f (R.root i) = D.root i)
    (hpair : ∀ i x, D.pairing i (f x) = R.pairing i x) {N : ℕ} (hN : N.Coprime l)
    (hM : ∀ y, N • y ∈ f.range)
    -- the `l`-centres
    {Z Z' : Type*} [CommRing Z] [CommRing Z'] [Algebra Z Z']
    [Algebra Z (latticeSpecialization k R ζ)] [Algebra Z (latticeSpecialization k D ζ)]
    [Algebra Z' (latticeSpecialization k D ζ)] [IsScalarTower Z Z' (latticeSpecialization k D ζ)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization k R ζ)))
    (hZR : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p)))
    (hZ' : Function.Injective (algebraMap Z' (latticeSpecialization k D ζ)))
    (hZD : ∀ x, x ∈ (algebraMap Z' (latticeSpecialization k D ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial D hC hg hw (l • p)))
    {j : latticeSpecialization k R ζ →ₐ[Z] latticeSpecialization k D ζ}
    (hj : ∀ u, j u = map f hroot hpair u) : IsBaseChange Z' j.toLinearMap := by
  -- both are free of the same rank
  have hR : Function.Injective (rootSum R) := fun x y h => hD <| by
    rw [← comp_rootSum hroot]
    exact congrArg f h
  have hN0 : (N : ℤ) ≠ 0 := by
    rintro h
    rw [Int.natCast_eq_zero.1 h, Nat.coprime_zero_left] at hN
    omega
  have hrank : finrank ℤ Λ = finrank ℤ M := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf) ?_
    rw [← LinearMap.finrank_range_of_inj (f := f.toIntLinearMap) hf]
    refine LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.lsmul ℤ M N).codRestrict
      (LinearMap.range f.toIntLinearMap) fun y => ?_) ?_
    · obtain ⟨x, hx⟩ := hM y
      exact ⟨x, hx.trans (natCast_zsmul y N).symm⟩
    · exact fun x y h => smul_right_injective M hN0 (congrArg Subtype.val h)
  obtain ⟨h1, h2, h3⟩ := free_and_finite_and_finrank hC hl hodd hd hζ hg hw hR hZ hZR
  obtain ⟨h4, h5, h6⟩ := free_and_finite_and_finrank hC hl hodd hd hζ hg hw hD hZ' hZD
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := D) hC hg hw hD
  have : Nontrivial (latticeSpecialization k D ζ) := ⟨b 0, 0, b.ne_zero 0⟩
  have : Nontrivial Z' := (algebraMap Z' (latticeSpecialization k D ζ)).domain_nontrivial
  have : Nontrivial Z := (algebraMap Z Z').domain_nontrivial
  -- every class of `M` modulo `Λ` has a representative that is divisible by `l`
  obtain ⟨a, c, hac⟩ : IsCoprime (l : ℤ) N := Nat.isCoprime_iff_coprime.2 hN.symm
  have hs (x : M ⧸ f.range) : ((l • a • x.out : M) : M ⧸ f.range) = x := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' x]
    obtain ⟨y, hy⟩ := hM (c • x.out)
    refine (QuotientAddGroup.eq (s := f.range)).2 ⟨y, ?_⟩
    have h := congrArg (· • x.out) hac
    simp only [one_smul] at h
    rw [hy]
    nth_rewrite 3 [← h]
    module
  have hone : specMonomial hC hg hw (0, 0, 0) = 1 := by
    obtain ⟨x, y, -, h⟩ := exists_specMonomial_eq_prod hC hg hw
    have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
      rw [← specHom_K hg, Uq.K_zero, map_one]
    simp [h, h0, List.prod_eq_one]
  let g := j.toLinearMap.liftBaseChange Z'
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨α, rfl⟩ := (bijective_sumMap f hroot hpair ζ hf hs).2 y
    induction α using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add α β hα hβ =>
      obtain ⟨x, hx⟩ := hα
      obtain ⟨y, hy⟩ := hβ
      exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    | single x u =>
      obtain ⟨z, hz⟩ := (hZD (K k D ζ (l • a • x.out))).2 <| Submodule.subset_span
        ⟨(0, a • x.out, 0), by simp [monomial, hone]⟩
      refine ⟨z ⊗ₜ u, ?_⟩
      rw [sumMap_single, LinearMap.liftBaseChange_tmul, Algebra.smul_def, hz, ← hj, ← hz,
        Algebra.commutes]
      rfl
  let e : latticeSpecialization k D ζ ≃ₗ[Z'] Z' ⊗[Z] latticeSpecialization k R ζ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_baseChange, h3, h6, hrank])
  have hi := OrzechProperty.injective_of_surjective_endomorphism (g ∘ₗ e.toLinearMap)
    (hgs.comp e.surjective)
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨?_, hgs⟩) fun u => ?_
  · exact (Function.Injective.of_comp_iff' g e.bijective).1 hi
  · exact (LinearMap.liftBaseChange_tmul Z' _ _ _).trans (one_smul Z' _)

end latticeSpecialization

end QuantumGroup.Uq
