import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlockFaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SubcomplexTorsion

/-!
# The signed torsion of a block of simplicial cells

Let the cellular complex of simplicial cells be cut in blocks by a set of cells. Over the reals
the block of these cells is, up to an order and signs of the cells, the complex of their faces, and
at a character that takes the loops of their facets to the values of exponents changed by the
coboundary of `c`, the sign of its sign-refined real torsion times its torsion is that of the
faces twisted by the exponents, times the value at the alternating sum of `c`. The sign is exact:
the only condition is that the bases of the real homology correspond with positive determinant
under the signs of the cells.

## Main results

* `Canon.BasedChainComplex.IsAcyclic.even_sum_rank`
* `Canon.CellularChainComplex.exists_sign_mul_torsion_block_eq`
-/

noncomputable section

open Set Topology Matrix
open Canon.BasedChainComplex

namespace Canon

/-- An acyclic complex has an even number of basis vectors. -/
theorem BasedChainComplex.IsAcyclic.even_sum_rank {F : Type*} [Field F] {C : BasedChainComplex F}
    (h : C.IsAcyclic) : Even (∑ i ∈ Finset.range (C.length + 1), C.rank i) := by
  have h₀ : C.boundaryRank C.length = 0 :=
    BasedChainComplex.boundaryRank_eq_zero C (L := C.length) le_rfl le_rfl
  simpa [h₀, betti_eq_zero h] using even_boundaryRank_add C C.length

namespace CellularChainComplex

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- The block of the cells in `p` and the complex of these faces have the same sign of the real
torsion times torsion, up to the value at the alternating sum of the gauge. -/
theorem exists_sign_mul_torsion_block_eq [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀)
    {A Q : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))}
    (π : ∀ i, Fin (K.complex.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
    {Y : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1)))
      (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))}
    (hπ : ∀ i, (K.complex.differential i).submatrix (π i).symm (π (i + 1)).symm =
      fromBlocks (A.differential i) (Y i) 0 (Q.differential i))
    (p : (Σ n, Cell X n) → Prop) [Fintype (Subtype p)]
    (hp : ∀ i k, (π i k).isRight ↔ p ⟨i, K.order i k⟩) {m : ∀ n, Cell X n → ℤˣ}
    (hm : ∀ n (a : Cell X (n + 1)) (b : Cell X n), cellIncidence a b =
      (m n b : ℤ) * (m (n + 1) a : ℤ) * simplexIncidence (face n b) (face (n + 1) a)) :
    let d : Subtype p → Subtype p → ℤ := fun r s =>
      simplexIncidence (face r.1.1 r.1.2) (face s.1.1 s.1.2)
    let ε : ∀ i, Fin (Q.rank i) → ℤˣ := fun i k =>
      K.orientation i ((π i).symm (.inr k)) * m i (K.order i ((π i).symm (.inr k)))
    let aug : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℝ :=
      (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom
    ∃ (hR : IsSquareZero (fun a : Subtype p => a.1.1) fun r s => (d r s : ℝ))
      (π' : ∀ i, Fin ((Q.baseChange aug).rank i) ≃ Fin ((ofFaces _ _ hR).rank i))
      (he : ∀ i y, (ofFaces _ _ hR).d i (monomialEquiv π' ε (i + 1) y) =
        monomialEquiv π' ε i ((Q.baseChange aug).d i y)),
      (∀ i k, (faceEquiv (fun a : Subtype p => a.1.1) i (π' i k)).1.1 =
        ⟨i, K.order i ((π i).symm (.inr k))⟩) ∧
      ∀ {F : Type} [Field F] (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
        {G : Type} [AddCommGroup G] (E : AddChar G Fˣ) (e : (Σ n, Cell X n) → (Σ n, Cell X n) → G)
        (c : (Σ n, Cell X n) → G),
        (∀ n (b : Cell X n) (a : Cell X (n + 1)), p ⟨n, b⟩ → p ⟨n + 1, a⟩ →
          face n b ⊆ face (n + 1) a → ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
            range γ ⊆ RelCWComplex.closedCell (n + 1) a →
              φ (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
                (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                  (arc ⟨n, b⟩).symm)))) =
              (E (e ⟨n, b⟩ ⟨n + 1, a⟩ + c ⟨n + 1, a⟩ - c ⟨n, b⟩) : F)) →
        ∀ h₀ : IsSquareZero (fun a : Subtype p => a.1.1)
          (twist d fun r s => E (e r.1 s.1) : Subtype p → Subtype p → F),
          ((Q.baseChange φ).IsAcyclic ↔ (ofFaces _ _ h₀).IsAcyclic) ∧
          ∀ (hbQ : (Q.baseChange aug).HomologyBasis) (hb' : (ofFaces _ _ hR).HomologyBasis),
            0 < ∏ i ∈ Finset.range (Q.length + 1),
              (mapHomologyBasis _ he hbQ i).det (hb' i) →
            ∀ (hQ : (Q.baseChange φ).IsAcyclic) (hF : (ofFaces _ _ h₀).IsAcyclic),
              ((SignType.sign ((Q.baseChange aug).signRefinedTorsion hbQ) : ℤ) : F) * hQ.torsion =
                (E (∑ s : Subtype p, (-1 : ℤ) ^ s.1.1 • c s.1) : F) *
                  (((SignType.sign ((ofFaces _ _ hR).signRefinedTorsion hb') : ℤ) : F) *
                    hF.torsion) := by
  intro d ε aug
  obtain ⟨g, hga, π', hg, hpos', hd⟩ :=
    K.exists_monomial_block_twist hs x₀ arc hlift π hπ p hp hm
  have hone : (fun r s => (d r s : ℝ)) = fun r s : Subtype p => aug (twist
      (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1 s.1) := by
    rw [hs.map_twist_eq arc hg aug (w := 1) fun n b a _ _ _ γ _ => by simp [aug]]
    simp [twist, d]
  have hR : IsSquareZero (fun a : Subtype p => a.1.1) fun r s => (d r s : ℝ) :=
    hone ▸ hga.map aug
  have hdR : ∀ i k j, (ofFaces _ _ hR).differential i (π' i k) (π' (i + 1) j) =
      ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • (Q.baseChange aug).differential i k j := fun i k j =>
    (congrFun₂ hone _ _).trans ((congrArg aug (hd i k j)).trans (map_zsmul aug _ _))
  refine ⟨hR, π', d_monomialEquiv (D := ofFaces _ _ hR) hdR, hpos',
    fun {F} _ φ {G} _ E e c hloop h₀ => ?_⟩
  have hφ : (fun r s : Subtype p => φ (twist
      (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1 s.1)) =
      twist d fun r s => E (e r.1 s.1 + c s.1 - c r.1) :=
    hs.map_twist_eq arc hg φ (w := fun r s => E (e r s + c s - c r)) fun n b a hb ha hsub γ hγ =>
      (hloop n b a hb ha hsub γ hγ).symm
  have h₁ : IsSquareZero (fun a : Subtype p => a.1.1)
      (twist d fun r s => E (e r.1 s.1 + c s.1 - c r.1) : Subtype p → Subtype p → F) :=
    hφ ▸ hga.map φ
  have hcongr : ∀ (b : Subtype p → Subtype p → F)
      (hb : IsSquareZero (fun a : Subtype p => a.1.1) b), b = (fun r s => φ (twist
        (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1 s.1)) →
      ((((ofFaces _ _ hga).baseChange φ).IsAcyclic ↔ (ofFaces _ _ hb).IsAcyclic) ∧
        ∀ (h : ((ofFaces _ _ hga).baseChange φ).IsAcyclic) (h' : (ofFaces _ _ hb).IsAcyclic),
          h.torsion = h'.torsion) := by
    rintro b hb rfl
    exact ⟨Iff.rfl, fun _ _ => rfl⟩
  obtain ⟨hiff₁, ht₁⟩ := hcongr _ h₁ hφ.symm
  obtain ⟨hiff₂, ht₂⟩ := torsion_ofFaces_lift E (fun r s : Subtype p => e r.1 s.1)
    (fun s => c s.1) h₀ h₁
  have hiff₀ := isAcyclic_baseChange_iff_of_monomial hd φ
  refine ⟨hiff₀.trans (hiff₁.trans hiff₂.symm), fun hbQ hb' hpos hQ hF => ?_⟩
  have hD := hiff₀.1 hQ
  have key : ∀ (a : Subtype p → Subtype p → ℝ) (ha : IsSquareZero (fun a : Subtype p => a.1.1) a),
      a = (fun r s => aug (twist
        (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1 s.1)) →
      ∀ (he : ∀ i (y : (Q.baseChange aug).Chains (i + 1)), (ofFaces _ _ ha).d i
          (monomialEquiv (C := Q.baseChange aug) (D := ofFaces _ _ ha) π' ε (i + 1) y) =
          monomialEquiv (C := Q.baseChange aug) (D := ofFaces _ _ ha) π' ε i
            ((Q.baseChange aug).d i y))
        (hb' : (ofFaces _ _ ha).HomologyBasis),
        0 < ∏ i ∈ Finset.range (Q.length + 1), (mapHomologyBasis _ he hbQ i).det (hb' i) →
          ((SignType.sign ((ofFaces _ _ ha).signRefinedTorsion hb') : ℤ) : F) * hD.torsion =
            ((SignType.sign ((Q.baseChange aug).signRefinedTorsion hbQ) : ℤ) : F) * hQ.torsion := by
    rintro a ha rfl he hb' hpos
    refine sign_mul_torsion_eq_of_monomial hd aug φ hQ.even_sum_rank hbQ hb'
      (lt_of_lt_of_eq hpos (Finset.prod_congr rfl fun i _ => ?_)) hQ hD
    simp only [BasedChainComplex.mapHomologyBasis]
    rw [Module.Basis.det_reindex, Module.Basis.det_map]
    rfl
  rw [← key _ hR hone _ hb' hpos, ht₁ hD (hiff₁.1 hD), ht₂ hF (hiff₁.1 hD), mul_left_comm]

end CellularChainComplex

end Canon

end
