import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangulationComplex

/-!
# A block of the cellular complex of simplicial cells

When the cellular complex of simplicial cells is cut in blocks by a set of cells, the block of the
cells in the set is, over the group ring and up to the signs of the cells, the complex of these
faces twisted by the loops of their facets. So at every character it is the complex of the faces
twisted by the values of these loops, with one and the same change of bases.

## Main results

* `Canon.CellularChainComplex.exists_monomial_block_twist`
-/

noncomputable section

open Set Topology Matrix
open Canon.BasedChainComplex (IsSquareZero twist ofFaces faceEquiv)

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V} {x : X}

/-- The loop of a facet does not depend on the path in the larger cell. -/
theorem IsSimplicialCells.exists_facetLoop (hs : IsSimplicialCells h face)
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (r s : Σ n, Cell X n) :
    ∃ z : Abelianization (FundamentalGroup X x), ∀ n (b : Cell X n) (a : Cell X (n + 1)),
      r = ⟨n, b⟩ → s = ⟨n + 1, a⟩ → ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          Abelianization.of (FundamentalGroup.fromPath
            (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
              (arc ⟨n, b⟩).symm)) = z := by
  by_cases hex : ∃ n, ∃ (b : Cell X n) (a : Cell X (n + 1)),
      r = ⟨n, b⟩ ∧ s = ⟨n + 1, a⟩ ∧ ∃ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a
  · obtain ⟨n, b, a, rfl, rfl, γ₀, h₀⟩ := hex
    refine ⟨Abelianization.of (FundamentalGroup.fromPath
      (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ₀)).trans (arc ⟨n, b⟩).symm)),
      fun n' b' a' hb ha γ hγ => ?_⟩
    cases hb
    cases ha
    rw [PathClass.eq_of_range_subset (hs.isSimplyConnected_closedCell a) hγ h₀]
  · exact ⟨1, fun n b a hb ha γ hγ => (hex ⟨n, b, a, hb, ha, γ, hγ⟩).elim⟩

/-- A character takes the incidence numbers twisted by the loops of their facets to those twisted
by the values of the loops. -/
theorem IsSimplicialCells.map_twist_eq (hs : IsSimplicialCells h face)
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    {p : (Σ n, Cell X n) → Prop}
    {g : (Σ n, Cell X n) → (Σ n, Cell X n) →
      (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))ˣ}
    (hg : ∀ n (b : Cell X n) (a : Cell X (n + 1)),
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          ((g ⟨n, b⟩ ⟨n + 1, a⟩ : _ˣ) : MonoidAlgebra ℤ _) = MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm))))
    {R : Type*} [CommRing R]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* R)
    {w : (Σ n, Cell X n) → (Σ n, Cell X n) → Rˣ}
    (hw : ∀ n (b : Cell X n) (a : Cell X (n + 1)), p ⟨n, b⟩ → p ⟨n + 1, a⟩ →
      face n b ⊆ face (n + 1) a →
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          (w ⟨n, b⟩ ⟨n + 1, a⟩ : R) = φ (MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm))))) :
    (fun r s : Subtype p => φ (twist
      (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1 s.1)) =
    fun r s => twist (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) w
      r.1 s.1 := by
  refine funext₂ fun r s => ?_
  obtain ⟨⟨n, b⟩, hb⟩ := r
  obtain ⟨⟨l, a⟩, ha⟩ := s
  simp only [twist, map_mul, map_intCast]
  by_cases h0 : simplexIncidence (face n b) (face l a) = 0
  · simp [h0]
  obtain ⟨v, hv, e⟩ := exists_erase_of_simplexIncidence_ne_zero h0
  obtain rfl : l = n + 1 := by
    have := Finset.card_erase_add_one hv
    rw [e, hs.card_face, hs.card_face] at this
    omega
  have hsub : face n b ⊆ face (n + 1) a := e ▸ Finset.erase_subset _ _
  obtain ⟨u, hu, e'⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2 hsub
  have hr : range ((CellLift.cellRay a ⟨u, hu⟩).cast rfl e'.symm) ⊆
      RelCWComplex.closedCell (n + 1) a := CellLift.range_cellRay_subset _
  rw [hg n b a _ hr, hw n b a hb ha hsub _ hr]

namespace CellularChainComplex

variable [RelCWComplex.Finite (univ : Set X)] {P : MaximalAbelianCover X x}
  (K : CellularChainComplex P)

/-- The block of the cells in `p` is, over the group ring and up to the signs of the cells, the
complex of these faces twisted by the loops of their facets. -/
theorem exists_monomial_block_twist [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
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
    ∃ (g : (Σ n, Cell X n) → (Σ n, Cell X n) →
        (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))ˣ)
      (hga : IsSquareZero (fun a : Subtype p => a.1.1) fun r s =>
        (twist (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1
          s.1 : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))))
      (π' : ∀ i, Fin (Q.rank i) ≃ Fin ((ofFaces _ _ hga).rank i)),
      (∀ n (b : Cell X n) (a : Cell X (n + 1)),
        ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
          range γ ⊆ RelCWComplex.closedCell (n + 1) a →
            ((g ⟨n, b⟩ ⟨n + 1, a⟩ : _ˣ) : MonoidAlgebra ℤ _) = MonoidAlgebra.of ℤ _
              (Abelianization.of (FundamentalGroup.fromPath
                (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                  (arc ⟨n, b⟩).symm)))) ∧
      (∀ i k, (faceEquiv (fun a : Subtype p => a.1.1) i (π' i k)).1.1 =
        ⟨i, K.order i ((π i).symm (.inr k))⟩) ∧
      ∀ i k j, (ofFaces _ _ hga).differential i (π' i k) (π' (i + 1) j) =
        ((K.orientation i ((π i).symm (.inr k)) * m i (K.order i ((π i).symm (.inr k))) *
          (K.orientation (i + 1) ((π (i + 1)).symm (.inr j)) *
            m (i + 1) (K.order (i + 1) ((π (i + 1)).symm (.inr j)))) : ℤˣ) : ℤ) •
          Q.differential i k j := by
  classical
  choose z hz using hs.exists_facetLoop arc
  let g : (Σ n, Cell X n) → (Σ n, Cell X n) →
      (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))ˣ := fun r s =>
    (MonoidAlgebra.of ℤ _).toHomUnits (z r s)
  have hg : ∀ n (b : Cell X n) (a : Cell X (n + 1)),
      ∀ γ : Path (cellCenter (n + 1) a) (cellCenter n b),
        range γ ⊆ RelCWComplex.closedCell (n + 1) a →
          ((g ⟨n, b⟩ ⟨n + 1, a⟩ : _ˣ) : MonoidAlgebra ℤ _) = MonoidAlgebra.of ℤ _
            (Abelianization.of (FundamentalGroup.fromPath
              (((arc ⟨n + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                (arc ⟨n, b⟩).symm))) := fun n b a γ hγ => by
    rw [hz ⟨n, b⟩ ⟨n + 1, a⟩ n b a rfl rfl γ hγ]
    rfl
  obtain ⟨ε, hεdef⟩ : ∃ ε : ∀ i, Fin (K.complex.rank i) → ℤˣ,
      ∀ i k, ε i k = K.orientation i k * m i (K.order i k) := ⟨_, fun _ _ => rfl⟩
  have hε := K.differential_eq_of_sign hs x₀ arc hlift hm
  have hK : ∀ i k j, twist (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2)
      (face s.1 s.2)) g ⟨i, K.order i k⟩ ⟨i + 1, K.order (i + 1) j⟩ =
        ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • K.complex.differential i k j := fun i k j => by
    obtain ⟨h0, hγ⟩ := hε i k j
    simp only [← hεdef] at hγ
    by_cases hd : simplexIncidence (face i (K.order i k)) (face (i + 1) (K.order (i + 1) j)) = 0
    · simp [twist, hd, h0 hd]
    obtain ⟨v, -, hv⟩ := exists_erase_of_simplexIncidence_ne_zero hd
    obtain ⟨u, hu, e'⟩ := (hs.cellCenter_mem_closedCell_iff _ _).2
      (hv ▸ Finset.erase_subset _ _ :
        face i (K.order i k) ⊆ face (i + 1) (K.order (i + 1) j))
    have hr : range ((CellLift.cellRay (K.order (i + 1) j) ⟨u, hu⟩).cast rfl e'.symm) ⊆
        RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) := CellLift.range_cellRay_subset _
    rw [twist, hγ _ hr, hg _ _ _ _ hr, ← zsmul_eq_mul, MonoidAlgebra.of_apply,
      MonoidAlgebra.smul_single', MonoidAlgebra.smul_single']
    congr 1
    rcases Int.units_eq_one_or (ε i k) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε (i + 1) j) with h2 | h2 <;> simp [h1, h2]
  have hga : IsSquareZero (fun a : Subtype p => a.1.1) fun r s =>
      (twist (fun r s : Σ n, Cell X n => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g r.1
        s.1 : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) := by
    refine (hs.isSquareZero_twist arc (RingHom.id _) g fun n b a _ γ hγ => hg n b a γ hγ).restrict
      fun r t s hr _ hrt _ => ?_
    obtain ⟨n, b⟩ := r
    obtain ⟨l, a⟩ := t
    obtain ⟨v, hv, e⟩ := exists_erase_of_simplexIncidence_ne_zero
      (fun h0 => hrt (by simp [twist, h0]) : simplexIncidence (face n b) (face l a) ≠ 0)
    obtain rfl : l = n + 1 := by
      have := Finset.card_erase_add_one hv
      rw [e, hs.card_face, hs.card_face] at this
      omega
    obtain ⟨k, rfl⟩ := (K.order n).surjective b
    obtain ⟨j, rfl⟩ := (K.order (n + 1)).surjective a
    by_contra hj
    obtain ⟨k', hk'⟩ := Sum.isRight_iff.1 ((hp n k).2 hr)
    obtain ⟨j', hj'⟩ := Sum.isLeft_iff.1
      (Sum.not_isRight.1 fun hR => hj ((hp (n + 1) j).1 hR))
    refine hrt ((hK n k j).trans ?_)
    have h0 := congrFun (congrFun (hπ n) (.inr k')) (.inl j')
    rw [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply, ← hk', ← hj',
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
    rw [h0, smul_zero]
  let cell : ∀ i, Fin (Q.rank i) → {s : Subtype p // s.1.1 = i} := fun i k =>
    ⟨⟨⟨i, K.order i ((π i).symm (.inr k))⟩, (hp i _).1 (by simp)⟩, rfl⟩
  have hcell : ∀ i, Function.Bijective (cell i) := fun i => by
    refine ⟨fun k l e => ?_, ?_⟩
    · have h := congrArg (fun s : {s : Subtype p // s.1.1 = i} => s.1.1) e
      simp only [cell, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact Sum.inr_injective ((π i).symm.injective ((K.order i).injective h))
    · rintro ⟨⟨⟨n, a⟩, hn⟩, rfl⟩
      obtain ⟨k, rfl⟩ := (K.order n).surjective a
      obtain ⟨l, hl⟩ := Sum.isRight_iff.1 ((hp n k).2 hn)
      exact ⟨l, Subtype.ext (Subtype.ext (by simp [cell, ← hl]))⟩
  let π' : ∀ i, Fin (Q.rank i) ≃ Fin ((ofFaces _ _ hga).rank i) := fun i =>
    (Equiv.ofBijective _ (hcell i)).trans (faceEquiv (fun a : Subtype p => a.1.1) i).symm
  have hπ' : ∀ i k, (faceEquiv (fun a : Subtype p => a.1.1) i (π' i k)).1.1 =
      ⟨i, K.order i ((π i).symm (.inr k))⟩ := fun i k =>
    congrArg (fun s : {s : Subtype p // s.1.1 = i} => s.1.1)
      ((faceEquiv _ i).apply_symm_apply _)
  refine ⟨g, hga, π', hg, hπ', fun i k j => ?_⟩
  simp only [← hεdef]
  erw [BasedChainComplex.ofFaces_differential]
  erw [hπ' i k, hπ' (i + 1) j]
  rw [hK]
  exact congrArg _ (congrFun (congrFun (hπ i) (.inr k)) (.inr j))

end CellularChainComplex

end Canon

end
