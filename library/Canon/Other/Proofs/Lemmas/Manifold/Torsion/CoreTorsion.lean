import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.GluedSpider
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingCut
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Invariance
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Translation
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# Turaev torsion of a space cut along glued circles

For a spider glued along the edges of circles that form a subcomplex, the circles contribute
`(-1) ^ m / ∏ (φ core - 1)`, and the torsion of the Euler structure of the spider is that times
the contribution of the cells off the circles, with the sign of the cut.

## Main results

* `Canon.CellularChainComplex.sign_mul_torsion_cores`
* `Canon.CellularChainComplex.isTuraevTorsion_of_linkingCut`
-/

noncomputable section

open CategoryTheory Matrix Metric Module Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X} {P : MaximalAbelianCover X x}
  {F : Type*} [Field F]

namespace CellularChainComplex

open BasedChainComplex

/-- The augmentation of an integral group ring, followed by the inclusion in the reals. -/
abbrev realAugmentation {G : Type} [CommGroup G] : MonoidAlgebra ℤ G →+* ℝ :=
  (MonoidAlgebra.lift ℤ ℝ G 1).toRingHom

variable (K : CellularChainComplex P) (s : EulerSpider X x) {x₀ : P.proj ⁻¹' {x}}
  (hc : ∀ i j, (K.lift i j).center =
    P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀)
  {A Q : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))}
  (π : ∀ i, Fin (K.complex.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
  {Y : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1)))
    (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))}
  (hπ : ∀ i, (K.complex.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (Y i) 0 (Q.differential i))

include hc hπ in
/-- The boundary of an edge of the circles: its head translated by the class there, minus its
tail, both with the sign of the edge. -/
theorem differential_zero_cores (tail : Fin (A.rank 1) ≃ Fin (A.rank 0))
    (σ : Equiv.Perm (Fin (A.rank 1))) (u : Fin (A.rank 1) → ℤˣ)
    (hh : ∀ e, cellMap 1 (K.order 1 ((π 1).symm (.inl e))) (cubeEnd (u e)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail (σ e))))))
    (ht : ∀ e, cellMap 1 (K.order 1 ((π 1).symm (.inl e))) (cubeEnd (-u e)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail e)))))
    (hg : ∀ e, s.IsGlued (ht e)) (hor : ∀ v, K.orientation 0 ((π 0).symm (.inl v)) = 1)
    (v : Fin (A.rank 0)) (e : Fin (A.rank 1)) : A.differential 0 v e =
      (if tail (σ e) = v then (((K.orientation 1 ((π 1).symm (.inl e)) * u e : ℤˣ) : ℤ) :
          MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) *
            MonoidAlgebra.of ℤ _ (s.endClass (hh e)) else 0) -
        if tail e = v then (((K.orientation 1 ((π 1).symm (.inl e)) * u e : ℤˣ) : ℤ) :
          MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) else 0 := by
  classical
  have h := congrFun (congrFun (hπ 0) (.inl v)) (.inl e)
  rw [fromBlocks_apply₁₁, submatrix_apply] at h
  have hinj : ∀ w : Fin (A.rank 0),
      (π 0).symm (Sum.inl w) = (π 0).symm (Sum.inl v) ↔ w = v := fun w => by simp
  rw [← h, differential_zero_apply K s hc (hh e) (ht e), EulerSpider.endClass_of_isGlued (hg e),
    hor, one_mul, map_one, zsmul_eq_mul, mul_sub, mul_ite, mul_ite, mul_zero, mul_one]
  exact congrArg₂ (· - ·) (if_congr (hinj _) rfl rfl) (if_congr (hinj _) rfl rfl)

include hc hπ in
/-- The circles along which the spider is glued: acyclic when no class of a circle has image `1`,
and then the sign of the real torsion times the twisted torsion is `(-1) ^ m / ∏ (φ core - 1)`. -/
theorem sign_mul_torsion_cores (hA : ∀ i, 2 ≤ i → A.rank i = 0)
    (tail : Fin (A.rank 1) ≃ Fin (A.rank 0)) (σ : Equiv.Perm (Fin (A.rank 1))) {m : ℕ}
    (c : Fin (A.rank 1) → Fin m) (hσ : ∀ e e', σ.SameCycle e e' ↔ c e = c e')
    (last : Fin m → Fin (A.rank 1)) (hlast : ∀ k, c (last k) = k) (u : Fin (A.rank 1) → ℤˣ)
    (hh : ∀ e, cellMap 1 (K.order 1 ((π 1).symm (.inl e))) (cubeEnd (u e)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail (σ e))))))
    (ht : ∀ e, cellMap 1 (K.order 1 ((π 1).symm (.inl e))) (cubeEnd (-u e)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail e)))))
    (hg : ∀ e, s.IsGlued (ht e)) (hor : ∀ v, K.orientation 0 ((π 0).symm (.inl v)) = 1)
    (hb : (A.baseChange realAugmentation).HomologyBasis)
    (hb₀ : ∀ (j : Fin ((A.baseChange realAugmentation).betti 0)) (k : Fin m), (j : ℕ) = k →
      hb 0 j = (A.baseChange realAugmentation).homologyMk 0
        ⟨Pi.single (tail (σ (last k))) 1, trivial⟩)
    (hb₁ : ∀ (j : Fin ((A.baseChange realAugmentation).betti 1)) (k : Fin m), (j : ℕ) = k →
      ∃ z : (A.baseChange realAugmentation).cycles 1,
        (A.baseChange realAugmentation).homologyMk 1 z = hb 1 j ∧
        ∀ e, (z : (A.baseChange realAugmentation).Chains 1) e = if c e = k then
          (((K.orientation 1 ((π 1).symm (.inl e)) * u e : ℤˣ) : ℤ) : ℝ)⁻¹ else 0)
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F) :
    ((A.baseChange φ).IsAcyclic ↔ ∀ k,
        φ (MonoidAlgebra.of ℤ _ (∏ e : {e // c e = k}, s.endClass (hh e))) ≠ 1) ∧
      ∀ h : (A.baseChange φ).IsAcyclic,
        ((SignType.sign ((A.baseChange realAugmentation).signRefinedTorsion hb) : ℤ) : F) *
          h.torsion = (-1) ^ m *
            (∏ k, (φ (MonoidAlgebra.of ℤ _ (∏ e : {e // c e = k}, s.endClass (hh e))) - 1))⁻¹ := by
  classical
  set η : Fin (A.rank 1) → ℤˣ := fun e => K.orientation 1 ((π 1).symm (.inl e)) * u e with hη
  let a : Fin (A.rank 1) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) :=
    fun e => ((η e : ℤ) : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
  let b : Fin (A.rank 1) → (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) := fun e =>
    ((η e : ℤ) : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) *
      MonoidAlgebra.of ℤ _ (s.endClass (hh e))
  have hd : ∀ v e, A.differential 0 v e =
      (if tail (σ e) = v then b e else 0) - if tail e = v then a e else 0 :=
    K.differential_zero_cores s hc π hπ tail σ u hh ht hg hor
  have hρa : ∀ e, realAugmentation (a e)
      = ((η e : ℤ) : ℝ) := fun e => map_intCast _ _
  have hρb : ∀ e, realAugmentation (b e)
      = ((η e : ℤ) : ℝ) := fun e => by
    simp only [b, map_mul, map_intCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.lift_of, MonoidHom.one_apply, mul_one]
  obtain ⟨hiff, hval⟩ := sign_mul_torsion_of_cycles (C := A) hA tail σ c hσ last hlast a b hd
    realAugmentation
    (fun e => ((η e : ℤ) : ℝ)) (fun e => intCast_units_ne_zero _) hρa hρb hb hb₀ hb₁ φ
  set T : Fin m → F := fun k =>
    φ (MonoidAlgebra.of ℤ _ (∏ e : {e // c e = k}, s.endClass (hh e))) with hT
  let E : Fin m → ℤˣ := fun k => ∏ e : {e // c e = k}, η e
  have hEa : ∀ k, ∏ e : {e // c e = k}, φ (a e) = ((E k : ℤ) : F) := fun k => by
    simp [E, a, Units.coe_prod]
  have hEb : ∀ k, ∏ e : {e // c e = k}, φ (b e) = ((E k : ℤ) : F) * T k := fun k => by
    simp only [E, T, b, map_mul, map_intCast, Finset.prod_mul_distrib, Units.coe_prod,
      Int.cast_prod, map_prod]
  have hne : ∀ k, ∏ e : {e // c e = k}, φ (b e) ≠ ∏ e : {e // c e = k}, φ (a e) ↔ T k ≠ 1 :=
    fun k => by
      rw [hEa, hEb, Ne, mul_eq_left₀ (intCast_units_ne_zero _)]
  refine ⟨hiff.trans (forall_congr' hne), fun h => ?_⟩
  rw [hval h]
  have hprod : ∏ k, (∏ e : {e // c e = k}, φ (b e) - ∏ e : {e // c e = k}, φ (a e)) =
      (((∏ e, η e : ℤˣ) : ℤ) : F) * ∏ k, (T k - 1) := by
    rw [← Fintype.prod_fiberwise c η, Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [hEa, hEb, mul_sub, mul_one]
  have hsign : SignType.sign (∏ e, ((η e : ℤ) : ℝ)) = SignType.sign ((∏ e, η e : ℤˣ) : ℤ) := by
    rw [Units.coe_prod]
    rcases Int.units_eq_one_or (∏ e, η e) with h1 | h1 <;>
      · have := congrArg (fun v : ℤˣ => ((v : ℤ) : ℝ)) h1
        rw [Units.coe_prod, Int.cast_prod] at this
        have hz := congrArg Units.val h1
        rw [Units.coe_prod] at hz
        rw [this, hz]
        simp
  rw [hprod, hsign, mul_inv, mul_assoc]
  congr 1
  rcases Int.units_eq_one_or (∏ e, η e) with h1 | h1 <;> simp [h1, T]

include hc hπ in
/-- The torsion of the Euler structure of a spider from the two parts of a cut with the sign of
the cut: the sub-complex has the signed torsion `a`, the quotient `z`. -/
theorem isTuraevTorsion_of_linkingCut [ConnectedSpace X] (hCL : K.complex.length ≤ 3)
    (hAL : A.length ≤ 3) (hQL : Q.length ≤ 3) {ω : HomologyOrientation X}
    {hbA : (A.baseChange realAugmentation).HomologyBasis}
    {hbQ : (Q.baseChange realAugmentation).HomologyBasis}
    {hbC : K.realComplex.HomologyBasis} (hp : K.IsPositiveBasis ω hbC) {p : ℕ}
    (hpos : 0 < (-1) ^ p * ((extensionSign π 3 : ℤ) : ℝ) *
      K.realComplex.signRefinedTorsion hbC *
        ((A.baseChange realAugmentation).signRefinedTorsion hbA *
          (Q.baseChange realAugmentation).signRefinedTorsion hbQ))
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F) {a z : F}
    (hA : (A.baseChange φ).IsAcyclic)
    (ha : ((SignType.sign ((A.baseChange realAugmentation).signRefinedTorsion hbA) : ℤ) : F) *
      hA.torsion = a)
    (hz : (¬(Q.baseChange φ).IsAcyclic ∧ z = 0) ∨ ∃ hQ : (Q.baseChange φ).IsAcyclic,
      ((SignType.sign ((Q.baseChange realAugmentation).signRefinedTorsion hbQ) : ℤ) : F) *
        hQ.torsion = z) :
    IsTuraevTorsion φ s.eulerStructure ω ((-1) ^ p * a * z) := by
  refine ⟨P, x₀, s, K, rfl, hc, ?_⟩
  have hiff : (K.complex.baseChange φ).IsAcyclic ↔ (Q.baseChange φ).IsAcyclic :=
    isAcyclic_iff_of_sub (C := K.complex.baseChange φ) (A := A.baseChange φ)
      (B := Q.baseChange φ) π (blockForm_baseChange π hπ φ) hA
  rcases hz with ⟨hQ, rfl⟩ | ⟨hQ, rfl⟩
  · exact Or.inl ⟨fun h => hQ (hiff.1 h), mul_zero _⟩
  · refine Or.inr ⟨hiff.2 hQ, hbC, hp, ?_⟩
    rw [← ha]
    exact (sign_mul_torsion_of_linkingCut π hπ hCL hAL hQL
      realAugmentation φ (hbC := hbC) hpos hA hQ
      (hiff.2 hQ)).symm

end CellularChainComplex

end Canon

end
