import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverComparison
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PositiveBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Reidemeister
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# Turaev torsion has at most one value

The value does not depend on the covering, the spider and its lift, the order and orientations of
the cells, or the positive basis of the homology. Without an Euler structure and a homology
orientation, two values of the Reidemeister torsion differ by a sign and the image of a class.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology BasedChainComplex Module

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)] {x : X} {P : MaximalAbelianCover X x}

namespace CellularChainComplex

variable (K K' : CellularChainComplex P)

/-- The real cellular complex has an even number of cells when the Euler characteristic is zero. -/
theorem even_sum_rank (h : ∑ᶠ a : Σ n, Cell X n, cellSign a = 0) :
    Even (∑ i ∈ Finset.range (K.complex.length + 1), K.complex.rank i) := by
  have : _root_.Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp ‹_›
  have := Fintype.ofFinite (Σ n, Cell X n)
  have hp := congrArg Multiplicative.toAdd
    (K.prod_cells fun _ => Multiplicative.ofAdd (1 : ZMod 2))
  simp only [finprod_eq_prod_of_fintype, toAdd_prod, toAdd_ofAdd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hp
  have hc : (Fintype.card (Σ n, Cell X n) : ZMod 2) = 0 := by
    have := congrArg (fun m : ℤ => (m : ZMod 2)) h
    simpa [cellSign, finsum_eq_sum_of_fintype, show (-1 : ZMod 2) = 1 by decide] using this
  rw [hc] at hp
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  exact hp.symm

omit [RelCWComplex.Finite (Set.univ : Set X)] in
/-- A positive basis pulled back along the permutation and signs of the cells is positive. -/
theorem isPositiveBasis_pullback {ω : HomologyOrientation X}
    (hd : ∀ i k j, K'.complex.differential i (K.indexEquiv K' i k) (K.indexEquiv K' (i + 1) j)
      = ((K.indexSign K' i k * K.indexSign K' (i + 1) j : ℤˣ) : ℤ) • K.complex.differential i k j)
    {hb' : K'.realComplex.HomologyBasis} (hp : K'.IsPositiveBasis ω hb') :
    K.IsPositiveBasis ω fun i => ((hb' i).map
        (homologyEquiv _ (d_monomialEquiv_baseChange
          (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom hd)
          i).symm).reindex
      (finCongr (betti_eq_of_equiv _ (d_monomialEquiv_baseChange
          (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom hd) i)) := by
  set f := (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom
  set he := d_monomialEquiv_baseChange f hd
  have hbetti : ∀ i, K'.realComplex.betti i = K.realComplex.betti i :=
    fun i => betti_eq_of_equiv _ he i
  obtain ⟨hN, b, hω, hb⟩ := hp
  have hsum : ∀ {D : BasedChainComplex ℝ} (L : ℕ), D.length ≤ L →
      ∑ i : Fin (D.length + 1), D.betti i = ∑ i ∈ Finset.range (L + 1), D.betti i := by
    intro D L hL
    rw [Fin.sum_univ_eq_sum_range D.betti]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    have h1 := D.rank_eq i
    rw [D.rank_eq_zero i (by simp at hi; omega)] at h1
    omega
  have hN' : ∑ i : Fin (K.realComplex.length + 1), K.realComplex.betti i
      = Module.finrank ℝ (TotalRealHomology X) := by
    rw [← hN, hsum _ (le_max_left _ K'.realComplex.length), hsum _ (le_max_right K.realComplex.length _)]
    exact Finset.sum_congr rfl fun i _ => (hbetti i).symm
  refine ⟨hN', b, hω, fun i j => ?_⟩
  have hi : (i : ℕ) ≤ K'.realComplex.length :=
    K'.realComplex.le_length_of_betti (Fin.cast (hbetti i).symm j)
  obtain ⟨z, c, hz, hr, hbc⟩ := hb ⟨i, Nat.lt_succ_of_le hi⟩ (Fin.cast (hbetti i).symm j)
  refine ⟨(cyclesEquiv _ he i).symm z, c, ?_, ?_, ?_⟩
  · apply (homologyEquiv _ he i).injective
    refine (homologyEquiv_homologyMk _ he i _).trans ?_
    refine (congrArg _ ((cyclesEquiv _ he i).apply_symm_apply z)).trans (hz.trans ?_)
    erw [Basis.reindex_apply, Basis.map_apply]
    exact ((homologyEquiv _ he i).apply_symm_apply _).symm
  · apply (represents_monomialEquiv_iff K K' _ _ _).1
    refine Eq.mpr (congrArg (fun v => K'.Represents i v c) ?_) hr
    exact (coe_cyclesEquiv _ he i _).symm.trans
      (congrArg Subtype.val ((cyclesEquiv _ he i).apply_symm_apply z))
  · refine Eq.trans (congrArg b (Fin.ext ?_)) hbc
    simp only [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hbetti k).symm

end CellularChainComplex

open CellularChainComplex in
/-- The torsion of an Euler structure and a homology orientation has at most one value. -/
theorem IsTuraevTorsion.unique [ConnectedSpace X] {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t t' : F}
    (ht : IsTuraevTorsion φ e ω t) (ht' : IsTuraevTorsion φ e ω t') : t = t' := by
  have := locallyPathConnectedSpace_of_finite X
  obtain ⟨P, x₀, s, K, hse, hc, hval⟩ := ht
  obtain ⟨P', x₀', s', K₁, hse', hc', hval'⟩ := ht'
  -- move the second complex to the first covering and the first spider
  obtain ⟨ψ, hψ0, hψ, hψeq⟩ := MaximalAbelianCover.exists_map P' P x₀' x₀
  obtain ⟨K', hK', hvK⟩ := exists_translate_spider (P := P) (x₀ := x₀)
    (K := K₁.mapCover ψ hψ hψeq) s' s
    (fun i j => by
      refine (congrArg ψ (hc' i j)).trans ((MaximalAbelianCover.map_monodromy P' P hψ _ _).trans ?_)
      congr 2
      exact Subtype.ext hψ0) hval'
  have := P.pathConnected
  have : PathConnectedSpace X :=
    P.isQuotientCoveringMap.surjective.pathConnectedSpace P.isQuotientCoveringMap.continuous
  rw [EulerSpider.loopProduct_eq_one (hse.trans hse'.symm), map_one, map_one, one_mul] at hvK
  have hd := differential_indexEquiv K K' fun i k => by
    rw [hc i k, hK' i]
    exact congrArg (fun a : Σ n, Cell X n =>
      (P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc a) x₀ : P.Total))
      (Sigma.ext rfl (heq_of_eq (K.order_indexEquiv K' i k)))
  have hiff := isAcyclic_baseChange_iff_of_monomial hd φ
  rcases hval with ⟨hn, rfl⟩ | ⟨hac, hb, hp, rfl⟩
  · rcases hvK with ⟨-, rfl⟩ | ⟨hac', -⟩
    · rfl
    · exact absurd (hiff.2 hac') hn
  · rcases hvK with ⟨hn', -⟩ | ⟨hac', hb', hp', rfl⟩
    · exact absurd (hiff.1 hac) hn'
    refine (sign_mul_torsion_eq_of_monomial hd
      (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom φ
      (K.even_sum_rank s.sum_neg_one_pow) hb hb' ?_ hac hac').symm
    refine lt_of_lt_of_eq (K.prod_det_pos hp (K.isPositiveBasis_pullback K' hd hp'))
      (Finset.prod_congr rfl fun i _ => congrArg (hb i).det (funext fun j => ?_))
    erw [Basis.reindex_apply, Basis.map_apply]

open CellularChainComplex in
/-- Two values of the Reidemeister torsion differ by a sign and the image of a class. -/
theorem IsReidemeisterTorsion.exists_eq_smul {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F} {t t' : F}
    (ht : IsReidemeisterTorsion φ t) (ht' : IsReidemeisterTorsion φ t') :
    ∃ (ε : ℤˣ) (g : Abelianization (FundamentalGroup X x)),
      t' = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ _ g) * t := by
  have := locallyPathConnectedSpace_of_finite X
  obtain ⟨P, K, hval⟩ := ht
  obtain ⟨P', K₁, hval'⟩ := ht'
  have := P.pathConnected
  have := P'.pathConnected
  obtain ⟨x₀, hx₀⟩ := P.isQuotientCoveringMap.surjective x
  obtain ⟨x₀', hx₀'⟩ := P'.isQuotientCoveringMap.surjective x
  -- move the second complex to the first covering
  obtain ⟨ψ, -, hψ, hψeq⟩ := MaximalAbelianCover.exists_map P' P ⟨x₀', hx₀'⟩ ⟨x₀, hx₀⟩
  let K₂ := K₁.mapCover ψ hψ hψeq
  -- translate its lifts to the centres of the first one
  have hw : ∀ i l, ∃ g : Abelianization (FundamentalGroup X x),
      g • (K₂.lift i l).center = (K.lift i ((K.indexEquiv K₂ i).symm l)).center := fun i l => by
    refine MulAction.mem_orbit_iff.1 (P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 ?_)
    refine ((K.lift i _).proj_map _).trans (Eq.trans ?_ ((K₂.lift i l).proj_map _).symm)
    rw [← K.order_indexEquiv K₂ i, Equiv.apply_symm_apply]
  choose w hw using hw
  let K₃ := K₂.translateLifts w
  have hd := differential_indexEquiv K K₃ fun i k =>
    (hw i (K.indexEquiv K₂ i k)).trans
      (congrArg (fun k => (K.lift i k).center) ((K.indexEquiv K₂ i).symm_apply_apply k))
  let χ : Abelianization (FundamentalGroup X x) →* Fˣ :=
    (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits
  have hval₃ := BasedChainComplex.value_scale (C := K₂.complex.baseChange φ)
    (D := K₃.complex.baseChange φ) (u := fun i j => χ (w i j)) (by
      unfold BasedChainComplex.baseChange BasedChainComplex.scale K₃
        CellularChainComplex.translateLifts
      congr
      funext i
      ext l j
      simp [← map_inv, χ]) hval'
  let g := ∏ i ∈ Finset.range (K₂.complex.length + 1), (∏ j, w i j) ^ ((-1 : ℤ) ^ i)
  have hg : (∏ i ∈ Finset.range (K₂.complex.length + 1),
      (∏ j, (χ (w i j) : F)) ^ ((-1 : ℤ) ^ i)) = (χ g : F) := by
    simp only [g, map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  replace hval₃ : (¬ (K₃.complex.baseChange φ).IsAcyclic ∧ (χ g : F) * t' = 0) ∨
      ∃ h : (K₃.complex.baseChange φ).IsAcyclic, (χ g : F) * t' = h.torsion :=
    hg ▸ hval₃
  rcases hval with ⟨hn, rfl⟩ | ⟨hac, rfl⟩
  · rcases hval₃ with ⟨-, h0⟩ | ⟨hac', -⟩
    · exact ⟨1, 1, by rw [mul_zero]; exact (mul_eq_zero.1 h0).resolve_left (χ g).ne_zero⟩
    · exact absurd ((isAcyclic_baseChange_iff_of_monomial hd φ).2 hac') hn
  · rcases hval₃ with ⟨hn', -⟩ | ⟨hac', h'⟩
    · exact absurd ((isAcyclic_baseChange_iff_of_monomial hd φ).1 hac) hn'
    have he := d_monomialEquiv_baseChange φ hd
    have hm : hac'.torsion
        = ((monomialSign (K.indexEquiv K₃) (K.indexSign K₃)
            (max K.complex.length K₃.complex.length) : ℤ) : F) * hac.torsion := by
      rw [IsAcyclic.torsion, IsAcyclic.torsion, ← hac'.homologyBasis_eq (mapHomologyBasis _ he _)]
      exact torsion_monomial he _ (C := K.complex.baseChange φ) (D := K₃.complex.baseChange φ)
        (le_max_left _ _) (le_max_right _ _)
    refine ⟨monomialSign (K.indexEquiv K₃) (K.indexSign K₃)
      (max K.complex.length K₃.complex.length), g⁻¹, ?_⟩
    rw [mul_right_comm, ← hm, ← h', mul_right_comm]
    show t' = φ (MonoidAlgebra.of ℤ _ g) * φ (MonoidAlgebra.of ℤ _ g⁻¹) * t'
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]

end Canon

end
