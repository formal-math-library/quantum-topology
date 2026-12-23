import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# Betti numbers of the parts of the affine Grassmannian

For a connected reductive group the part of a level is paved by the Iwahori orbits of the
translations `t^l` of that level. The orbit of `t^l` has dimension the sum, over the positive
roots `α`, of `l(α)` if this is non-negative and of `-l(α) - 1` otherwise. So the cohomology of the
part has in degree `a` one dimension for each translation whose orbit has dimension `a / 2`.

## Main results

* `SatakeTheory.exists_cellStrata_sub`: the cells of a level, with the dimensions of the orbits.
* `SatakeTheory.finrank_closedCohomology_grassmannianPart`: the Betti numbers of the parts.
* `SatakeTheory.finrank_closedCohomology_schubertVariety`: the Betti numbers of Schubert varieties.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open HopfAlgebra TopologicalSpace

namespace SatakeTheory

open MatrixRealisation

/-- The pairs of an index and a natural number below a bound, where zero is allowed for some indices
only. -/
theorem ncard_setOf_lt_of_pos {ι : Type*} [Fintype ι] (f : ι → ℤ) (p : ι → Prop)
    [DecidablePred p] :
    {q : ι × ℕ | (q.2 : ℤ) < f q.1 ∧ (0 < (q.2 : ℤ) ∨ (q.2 : ℤ) = 0 ∧ p q.1)}.ncard =
      ∑ i, if p i then (f i).toNat else (f i - 1).toNat := by
  classical
  let t : ι → Finset ℕ := fun i =>
    if p i then Finset.range (f i).toNat else Finset.Ico 1 (f i).toNat
  have h : {q : ι × ℕ | (q.2 : ℤ) < f q.1 ∧ (0 < (q.2 : ℤ) ∨ (q.2 : ℤ) = 0 ∧ p q.1)} =
      (Equiv.sigmaEquivProd ι ℕ) '' (Finset.univ.sigma t : Set (Σ _ : ι, ℕ)) := by
    ext ⟨i, n⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_sigma, Set.mem_sigma_iff,
      Equiv.sigmaEquivProd_apply, Prod.mk.injEq, Sigma.exists, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨i, n, ⟨Finset.mem_univ _, ?_⟩, rfl, rfl⟩
      by_cases hp : p i
      · simp only [t, hp, if_true, Finset.mem_range]
        omega
      · simp only [t, hp, if_false, Finset.mem_Ico]
        have : 0 < (n : ℤ) := h2.resolve_right fun h => hp h.2
        omega
    · rintro ⟨j, m, ⟨-, h⟩, rfl, rfl⟩
      by_cases hp : p j
      · simp only [t, hp, if_true, Finset.mem_range] at h
        exact ⟨by omega, by simp only [hp, and_true]; omega⟩
      · simp only [t, hp, if_false, Finset.mem_Ico] at h
        exact ⟨by omega, Or.inl (by omega)⟩
  rw [h, Set.ncard_image_of_injective _ (Equiv.injective _), Set.ncard_coe_finset,
    Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p i
  · simp [t, hp]
  · simp only [t, hp, if_false, Nat.card_Ico]
    omega

/-- A sum over all roots of truncated values of a linear form, over the positive ones alone. -/
theorem sum_toNat_eq_sum_pos {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsReduced] (b : P.Base) [DecidablePred b.IsPos] (l : M →+ ℤ) :
    ((∑ i, if b.IsPos i then (l (P.root i)).toNat else (l (P.root i) - 1).toNat : ℕ) : ℤ) =
      ∑ i with b.IsPos i, if l (P.root i) < 0 then -l (P.root i) - 1 else l (P.root i) := by
  let _ := P.indexNeg
  have hneg : ∀ i, P.root (-i) = -P.root i := fun i => by simp
  rw [← Finset.sum_filter_add_sum_filter_not _ b.IsPos, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have h : ∑ i with ¬ b.IsPos i, (((if b.IsPos i then (l (P.root i)).toNat
      else (l (P.root i) - 1).toNat : ℕ)) : ℤ) =
      ∑ i with b.IsPos i, (((-l (P.root i) - 1).toNat : ℕ) : ℤ) := by
    refine Finset.sum_nbij' (fun i => -i) (fun i => -i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := (RootPairing.Base.IsPos.neg_iff_not b i).2 (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
    · intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      exact (RootPairing.Base.IsPos.neg_iff_not b i).1 h (Finset.mem_filter.1 hi).2
    · exact fun i _ => neg_neg i
    · exact fun i _ => neg_neg i
    · intro i hi
      rw [if_neg (Finset.mem_filter.1 hi).2, hneg, map_neg, neg_neg]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos (Finset.mem_filter.1 hi).2]
  split_ifs <;> omega

attribute [local instance] zariskiTopologyPoints sectionsAlgebra SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

/-- The dimension of the Iwahori orbit of the translation `t^l`. -/
def iwahoriDim (l : X →+ ℤ) : ℤ :=
  ∑ᶠ α ∈ P.positiveRoots, if l α < 0 then -l α - 1 else l α

include hG in
/-- **The cells of a level, with the dimensions of the orbits**: as `exists_cellStrata`, where the
codimension of the cell of `t^l` is the dimension of the ambient along it less that of the Iwahori
orbit of `t^l`. -/
theorem exists_cellStrata_sub (N : ℕ) :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (m d : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} → ℕ),
      (∀ a, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) (m a)) ∧
      (∀ a, S.stratum a ⊆ dimensionLocus (ρ.latticeAmbient N k) (d a)) ∧
      (∀ a, (d a : ℤ) - m a = iwahoriDim P a.1) ∧
      (∃ T, S.closedUnion T = grassmannianPart ρ N ∧ ∀ a, a ∈ T) ∧
      ∀ μ, P.IsDominant μ → (ρ.schubertPoints P N μ).Nonempty →
        ∃ T, S.closedUnion T = ρ.schubertVariety P N μ ∧
          ∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit μ) := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  have := Fintype.ofFinite ι
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨hfin, o, S, m, hcell, hsub, hcount, -, -, hunion⟩ :=
    exists_iwahoriStrata_le (N := N) (b := b) hG P ρ hev htor F hroot hsurj Fw
  refine ⟨hfin, o, S, m,
    fun a => Fintype.card (Σ j, LatticeSlot Fw a.1 N j × OtherSlot Fw a.1 N j), hcell,
    fun a => (hsub a).trans (cellOpen_le_dimensionLocus P ρ Fw a.1 N), fun a => ?_, ?_,
    fun μ hμ hne => ?_⟩
  · beta_reduce
    rw [← hcount a, Nat.cast_add, add_sub_cancel_left]
    refine (congrArg (Nat.cast (R := ℤ)) (ncard_setOf_lt_of_pos (fun i => a.1 (D.P.root i))
      b.IsPos)).trans ((sum_toNat_eq_sum_pos b a.1).trans ?_)
    rw [iwahoriDim, hpos, finsum_mem_image D.P.root.injective.injOn,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · obtain ⟨T, hT, hmem⟩ := hunion Set.univ isClosed_univ fun _ _ _ _ => Set.subset_univ _
    exact ⟨T, hT, fun a => (hmem a).2 trivial⟩
  · rw [schubertVariety_eq_closure_levelPoints hG P ρ hne]
    exact hunion _ isClosed_closure fun l x hx hxs =>
      mem_closure_arcOrbit_of_mem_cell (b := b) hG P hev htor hμ hx hxs

include hG in
/-- **The Betti numbers of the part of a level**: in degree `a` one dimension for each translation
of that level whose Iwahori orbit has dimension `a / 2`. -/
theorem finrank_closedCohomology_grassmannianPart (N a : ℕ) :
    FiniteDimensional k
      (Paired.closedCohomology (ρ.latticeAmbient N k) (isClosed_grassmannianPart ρ N) a) ∧
    Module.finrank k
      (Paired.closedCohomology (ρ.latticeAmbient N k) (isClosed_grassmannianPart ρ N) a) =
      {l : X →+ ℤ | ρ.IsBounded N (P.loopPoint l) ∧ (a : ℤ) = 2 * iwahoriDim P l}.ncard := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨hfin, o, S, m, d, hcell, hdim, hsub, ⟨T, hT, hmem⟩, -⟩ := exists_cellStrata_sub hG P ρ N
  have h : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z), S.closedUnion T = Z →
      FiniteDimensional k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) ∧
      Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) =
        Nat.card {b // b ∈ T ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
    rintro Z hZ rfl
    exact finrank_closedCohomology_cells S hcell hdim T a
  refine (h _ hT).imp_right fun h => h.trans ?_
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun b => ⟨b.1.1, b.1.2, by rw [← hsub]; exact b.2.2⟩
      invFun := fun l => ⟨⟨l.1, l.2.1⟩, hmem _, by rw [hsub]; exact l.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hG in
/-- **The Betti numbers of a Schubert variety**: in degree `a` one dimension for each translation
in the closure of its orbit whose Iwahori orbit has dimension `a / 2`. -/
theorem finrank_closedCohomology_schubertVariety {N : ℕ} {μ : X →+ ℤ} (hμ : P.IsDominant μ)
    (hne : (ρ.schubertPoints P N μ).Nonempty) (hZ : IsClosed (ρ.schubertVariety P N μ)) (a : ℕ) :
    FiniteDimensional k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) ∧
    Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) =
      {l : X →+ ℤ | P.grassmannianPoint l ∈ closure (P.arcOrbit μ) ∧
        (a : ℤ) = 2 * iwahoriDim P l}.ncard := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨hfin, o, S, m, d, hcell, hdim, hsub, -, hS⟩ := exists_cellStrata_sub hG P ρ N
  obtain ⟨T, hT, hmem⟩ := hS μ hμ hne
  have h : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z), S.closedUnion T = Z →
      FiniteDimensional k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) ∧
      Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) =
        Nat.card {b // b ∈ T ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
    rintro Z hZ rfl
    exact finrank_closedCohomology_cells S hcell hdim T a
  refine (h _ hT).imp_right fun h => h.trans ?_
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun b => ⟨b.1.1, (hmem _).1 b.2.1, by rw [← hsub]; exact b.2.2⟩
      invFun := fun l => ⟨⟨l.1, by
        obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P hne l.2.1
        exact ρ.isBounded_of_class_eq hG P he hg⟩, (hmem _).2 l.2.1, by rw [hsub]; exact l.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SatakeTheory

end
