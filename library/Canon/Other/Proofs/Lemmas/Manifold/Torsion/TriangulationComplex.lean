import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ClosedCellLifts
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells

/-!
# The cellular complex of simplicial cells over the maximal abelian covering

When the cells are simplices and their lifts are taken along arcs from a base point, the cellular
complex is, up to the signs of the cells, the simplicial complex twisted by the loops made of two
arcs and a path in the larger simplex. So at every character its torsion is, up to sign, that of
the twisted complex of faces.

## Main results

* `Canon.CellularChainComplex.differential_eq_of_sign`
* `Canon.IsSimplicialCells.isSquareZero_twist`
* `Canon.CellularChainComplex.exists_sign_torsion_eq_twist`
-/

noncomputable section

open Set Topology

namespace Canon.CellularChainComplex

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- With signs `m` of the cells that turn the simplicial incidence numbers into the cellular ones,
the differential is the simplicial one times these and the orientations, twisted by loops. -/
theorem differential_eq_of_sign (hs : IsSimplicialCells h face) (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀)
    {m : ∀ n, Cell X n → ℤˣ}
    (hinc : ∀ n (a : Cell X (n + 1)) (b : Cell X n), cellIncidence a b =
      (m n b : ℤ) * (m (n + 1) a : ℤ) * simplexIncidence (face n b) (face (n + 1) a))
    (i : ℕ) (k : Fin (K.complex.rank i)) (j : Fin (K.complex.rank (i + 1))) :
    (simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j)) = 0 →
        K.complex.differential i k j = 0) ∧
      ∀ γ : Path (cellCenter (i + 1) (K.order (i + 1) j)) (cellCenter i (K.order i k)),
        range γ ⊆ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) →
          K.complex.differential i k j = MonoidAlgebra.single
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨i + 1, K.order (i + 1) j⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨i, K.order i k⟩).symm)))
            (((K.orientation i k * m i (K.order i k) : ℤˣ) : ℤ) *
              ((K.orientation (i + 1) j * m (i + 1) (K.order (i + 1) j) : ℤˣ) : ℤ) *
              simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j))) := by
  have hpath : ∀ γ : Path (cellCenter (i + 1) (K.order (i + 1) j)) (cellCenter i (K.order i k)),
      range γ ⊆ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) →
        K.complex.differential i k j = MonoidAlgebra.single
          (Abelianization.of (FundamentalGroup.fromPath
            (((arc ⟨i + 1, K.order (i + 1) j⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
              (arc ⟨i, K.order i k⟩).symm)))
          (((K.orientation i k * m i (K.order i k) : ℤˣ) : ℤ) *
            ((K.orientation (i + 1) j * m (i + 1) (K.order (i + 1) j) : ℤˣ) : ℤ) *
            simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j))) :=
    fun γ hγ => by
      rw [K.differential_eq_single_of_path x₀ arc hlift (hs.isSimplyConnected_closedCell _) γ hγ,
        hinc]
      congr 1
      push_cast
      ring
  refine ⟨fun h0 => ?_, hpath⟩
  by_cases hmem : cellCenter i (K.order i k) ∈ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j)
  · obtain ⟨v, hv, e⟩ := hmem
    rw [hpath ((CellLift.cellRay _ ⟨v, hv⟩).cast rfl e.symm)
      (CellLift.range_cellRay_subset _), h0, mul_zero]
    exact MonoidAlgebra.single_zero _
  · exact K.differential_eq_zero_of_notMem hmem

/-- The differential of simplicial cells is the simplicial one up to the signs of the cells,
twisted by loops. -/
theorem exists_sign_differential_eq (hs : IsSimplicialCells h face) (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀) :
    ∃ ε : ∀ i, Fin (K.complex.rank i) → ℤˣ, ∀ i k j,
      (simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j)) = 0 →
        K.complex.differential i k j = 0) ∧
      ∀ γ : Path (cellCenter (i + 1) (K.order (i + 1) j)) (cellCenter i (K.order i k)),
        range γ ⊆ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) →
          K.complex.differential i k j = MonoidAlgebra.single
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨i + 1, K.order (i + 1) j⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨i, K.order i k⟩).symm)))
            ((ε i k : ℤ) * (ε (i + 1) j : ℤ) *
              simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j))) := by
  obtain ⟨m, -, hinc⟩ := hs.exists_sign_cellCongr_simplexOf
  exact ⟨_, K.differential_eq_of_sign hs x₀ arc hlift hinc⟩

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Weights that agree on each facet with the value of its loop, taken with the simplicial
incidence numbers, square to zero. -/
theorem _root_.Canon.IsSimplicialCells.isSquareZero_twist
    [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    {R : Type*} [CommRing R]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* R)
    (w : (Σ n, Cell X n) → (Σ n, Cell X n) → Rˣ)
    (hw : ∀ n (b : Cell X n) (a : Cell X (n + 1)), face n b ⊆ face (n + 1) a →
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          (w ⟨n, b⟩ ⟨n + 1, a⟩ : R) = φ (MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm))))) :
    BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2)) w :
        (Σ n, Cell X n) → (Σ n, Cell X n) → R) := by
  have hdim : ∀ r s : Σ n, Cell X n, simplexIncidence (face r.1 r.2) (face s.1 s.2) ≠ 0 →
      s.1 = r.1 + 1 ∧ face r.1 r.2 ⊆ face s.1 s.2 := fun r s h0 => by
    obtain ⟨v, hv, e⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    refine ⟨?_, e ▸ Finset.erase_subset _ _⟩
    have := Finset.card_erase_add_one hv
    rw [e, hs.card_face, hs.card_face] at this
    omega
  -- along a chain of two facets the product is the value of the loop through the larger cell
  have key : ∀ {n} (r : Cell X n) (t : Cell X (n + 1)) (s : Cell X (n + 1 + 1)),
      face n r ⊆ face (n + 1) t → face (n + 1) t ⊆ face (n + 1 + 1) s →
        ∀ γ : Path (cellCenter (n + 1 + 1) s) (cellCenter n r),
          range γ ⊆ RelCWComplex.closedCell (n + 1 + 1) s →
          (w ⟨n, r⟩ ⟨n + 1, t⟩ : R) * w ⟨n + 1, t⟩ ⟨n + 1 + 1, s⟩ = φ (MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1 + 1, s⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, r⟩).symm)))) := by
    intro n r t s hrt hts γ hγ
    obtain ⟨v, hv, ev⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2 hrt
    obtain ⟨u, hu, eu⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2 hts
    set γ₁ := (CellLift.cellRay t ⟨v, hv⟩).cast rfl ev.symm
    set γ₂ := (CellLift.cellRay s ⟨u, hu⟩).cast rfl eu.symm
    have h1 : range γ₁ ⊆ RelCWComplex.closedCell (n + 1) t := CellLift.range_cellRay_subset _
    have h2 : range γ₂ ⊆ RelCWComplex.closedCell (n + 1 + 1) s := CellLift.range_cellRay_subset _
    have hts' : RelCWComplex.closedCell (n + 1) t ⊆ RelCWComplex.closedCell (n + 1 + 1) s :=
      fun p hp => (hs.injective.mem_set_image).1 (hs.image_closedCell s ▸
        closedSimplex_mono hts ((hs.image_closedCell t).le (mem_image_of_mem h hp)))
    have hδ : range (γ₂.trans γ₁) ⊆ RelCWComplex.closedCell (n + 1 + 1) s := by
      rw [Path.trans_range]
      exact union_subset h2 (h1.trans hts')
    rw [hw n r t hrt γ₁ h1, hw (n + 1) t s hts γ₂ h2, ← map_mul, ← map_mul, ← map_mul,
      FundamentalGroup.mul_def,
      PathClass.eq_of_range_subset (hs.isSimplyConnected_closedCell s) hγ hδ,
      Path.Homotopic.Quotient.mk_trans]
    have e : ∀ {a b c : X} (A : Path.Homotopic.Quotient x a) (B : Path.Homotopic.Quotient x b)
        (C : Path.Homotopic.Quotient x c) (p : Path.Homotopic.Quotient a b)
        (q : Path.Homotopic.Quotient b c),
        ((A.trans p).trans B.symm).trans ((B.trans q).trans C.symm) =
          (A.trans (p.trans q)).trans C.symm := fun A B C p q => by
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc B.symm B, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    exact congrArg (fun z => φ (MonoidAlgebra.of ℤ _
      (Abelianization.of (FundamentalGroup.fromPath z)))) (e _ _ _ _ _)
  refine BasedChainComplex.IsSquareZero.twist
    (fun r s hdeg => ?_) fun r t t' s hrt hts hrt' hts' => Units.ext ?_
  · rw [Finset.sum_filter_of_ne fun t _ ht => (hdim r t (left_ne_zero_of_mul ht)).1]
    exact hs.simplexIncidence_cells_sum_mul r s
  · obtain ⟨n, r⟩ := r
    obtain ⟨m, t⟩ := t
    obtain ⟨m', t'⟩ := t'
    obtain ⟨l, s⟩ := s
    obtain ⟨hm, hrt⟩ := hdim _ _ hrt
    obtain ⟨hl, hts⟩ := hdim _ _ hts
    obtain ⟨hm', hrt'⟩ := hdim _ _ hrt'
    obtain ⟨-, hts'⟩ := hdim _ _ hts'
    dsimp only at hm hl hm' hrt hts hrt' hts'
    subst hm hm' hl
    obtain ⟨v, hv, ev⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2 (hrt.trans hts)
    have hr : range ((CellLift.cellRay s ⟨v, hv⟩).cast rfl ev.symm) ⊆
        RelCWComplex.closedCell (n + 1 + 1) s := CellLift.range_cellRay_subset _
    rw [Units.val_mul, Units.val_mul, key r t s hrt hts _ hr, key r t' s hrt' hts' _ hr]

/-- At every character, with any weights that agree on each facet with the value of its loop, the
complex is acyclic exactly when the twisted complex of faces is, and then their torsions agree up
to sign. -/
theorem exists_sign_torsion_eq_twist [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀)
    {F : Type} [Field F] (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
    (w : (Σ n, Cell X n) → (Σ n, Cell X n) → Fˣ)
    (hw : ∀ n (b : Cell X n) (a : Cell X (n + 1)), face n b ⊆ face (n + 1) a →
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          (w ⟨n, b⟩ ⟨n + 1, a⟩ : F) = φ (MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm)))))
    (ha : BasedChainComplex.IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (BasedChainComplex.twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2)) w)) :
    ((K.complex.baseChange φ).IsAcyclic ↔ (BasedChainComplex.ofFaces _ _ ha).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hK : (K.complex.baseChange φ).IsAcyclic)
        (hF : (BasedChainComplex.ofFaces _ _ ha).IsAcyclic),
        hF.torsion = ((ε : ℤ) : F) * hK.torsion := by
  obtain ⟨ε, hε⟩ := K.exists_sign_differential_eq hs x₀ arc hlift
  let π : ∀ i, Fin (K.complex.rank i) ≃
      Fin (Fintype.card {s : Σ n, Cell X n // s.1 = i}) := fun i =>
    (K.order i).trans ((Equiv.sigmaSubtype i).symm.trans
      (BasedChainComplex.faceEquiv (fun a : Σ n, Cell X n => a.1) i).symm)
  let c : ∀ i, Fin (K.complex.rank i) → Fˣ := fun i k =>
    Units.map (Int.castRingHom F : ℤ →* F) (ε i k)
  have hπ : ∀ i k, (BasedChainComplex.faceEquiv (fun a : Σ n, Cell X n => a.1) i (π i k)).1 =
      ⟨i, K.order i k⟩ := fun i k =>
    congrArg Subtype.val ((BasedChainComplex.faceEquiv _ i).apply_symm_apply _)
  have hdiff : ∀ i k j, (BasedChainComplex.ofFaces _ _ ha).differential i (π i k) (π (i + 1) j) *
      (c (i + 1) j : F) = c i k * (K.complex.baseChange φ).differential i k j := fun i k j => by
    obtain ⟨h0, hγ⟩ := hε i k j
    erw [BasedChainComplex.ofFaces_differential]
    change _ = (c i k : F) * φ (K.complex.differential i k j)
    simp only [BasedChainComplex.twist]
    erw [hπ i k, hπ (i + 1) j]
    by_cases hd : simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j)) = 0
    · rw [h0 hd, map_zero, mul_zero]
      simp [hd]
    obtain ⟨v, -, hv⟩ := exists_erase_of_simplexIncidence_ne_zero hd
    have hsub : face i (K.order i k) ⊆ face (i + 1) (K.order (i + 1) j) :=
      hv ▸ Finset.erase_subset _ _
    obtain ⟨u, hu, e'⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2 hsub
    have hr : range ((CellLift.cellRay (K.order (i + 1) j) ⟨u, hu⟩).cast rfl e'.symm) ⊆
        RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) := CellLift.range_cellRay_subset _
    rw [hγ _ hr, show ∀ g (z : ℤ), MonoidAlgebra.single g z =
        z • MonoidAlgebra.of ℤ (Abelianization (FundamentalGroup X x)) g from fun g z => by
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one],
      map_zsmul, zsmul_eq_mul, ← hw i (K.order i k) (K.order (i + 1) j) hsub _ hr]
    have hε2 : ((ε i k : ℤ) : F) * (ε i k : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp only [c, Units.coe_map, Int.coe_castRingHom, MonoidHom.coe_coe, Int.cast_mul]
    linear_combination (-(((ε (i + 1) j : ℤ) : F) *
      (simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j)) : F) *
        (w ⟨i, K.order i k⟩ ⟨i + 1, K.order (i + 1) j⟩ : F))) * hε2
  obtain ⟨hiff, e, he⟩ := BasedChainComplex.exists_sign_torsion_eq_prod_units
    (C := K.complex.baseChange φ) (D := BasedChainComplex.ofFaces _ _ ha) π c hdiff le_rfl
  refine ⟨hiff, e * ∏ i ∈ Finset.range (K.complex.length + 1), ∏ k, ε i k, fun hK hF => ?_⟩
  rw [he hK hF, Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (congrArg (· ^ _) (show ∏ k, ((c i k : Fˣ) : F) = (((∏ k, ε i k : ℤˣ) : ℤ) : F) by
    simp [c, Units.coe_prod])).trans ?_
  rcases Int.units_eq_one_or (∏ k, ε i k) with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤ (i + 1) with h2 | h2 <;> simp [h1, h2]

end Canon.CellularChainComplex
