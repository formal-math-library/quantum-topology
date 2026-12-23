import Canon.Lemmas.MainEquivalence.Irregular.WhittakerPoints
import Canon.Lemmas.SatakeCategory.DualGroup.FixedSimples

/-!
# Orbits of the arcs of `N` as bundles

Let `μ` be positive on the simple roots.  The loops in `t ^ (-μ) N(O) t ^ μ` modulo `N(O)` form an
affine space.  Translation by `t ^ μ` makes it the orbit of `t ^ μ` under `N(O)`, and the value at
`t = 0` makes this orbit a bundle over `N` whose fibre is the orbit under the arcs that are `1` at
`t = 0`.  So there are coordinates in which a loop is a constant one times a point of the fibre.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_orbitLoop`: the points of a group of loops in `N`.
* `SatakeTheory.MainEquivalence.exists_orbitPoint_algEquiv`: the bundle.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra MvPolynomial
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {R : Type u} [CommRing R]

/-- The lowest term of a parameter. -/
theorem orbitParameter_zero {m : ι → ℤ} {ν : Y} {i : {i // b.IsPos i}}
    (h : 0 < (m i + D.P.root' i ν).toNat) :
    D.orbitParameter b m ν R (· = 0) i = HahnSeries.single (-m i) (MvPolynomial.X ⟨i, 0, h⟩) := by
  rw [orbitParameter, Finset.sum_eq_single ⟨0, h⟩ (fun j _ hj ↦ if_neg fun h' ↦ hj (Fin.ext h'))
    (by simp)]
  simp

variable [Algebra k R]

/-- Translations scale the parameters by powers of `t`. -/
theorem tpow_rootProduct (μ : Y) (r : {i // b.IsPos i} → LaurentSeries R) :
    constantLoop k H (.of k R) (D.tpow (.ofAdd μ)) * D.rootProduct b r *
        (constantLoop k H (.of k R) (D.tpow (.ofAdd μ)))⁻¹ =
      D.rootProduct b fun i ↦ HahnSeries.single (D.P.root' i μ) 1 * r i := by
  have h : constantLoop k H (.of k R) (D.tpow (.ofAdd μ)) = D.tor
      (((mapCoeffAlgHom (Algebra.ofId k R) : LaurentSeries k →* LaurentSeries R)).comp
        (cocharacterPoint (D.P.toLinearMap.flip μ) (LaurentSeries.unitT k))) := D.map_tor _ _
  rw [h, tor_rootProduct]
  refine congrArg _ (funext fun i ↦ congrArg (· * r i) ?_)
  change mapCoeffAlgHom (Algebra.ofId k R)
    (((LaurentSeries.unitT k) ^ D.P.root' i μ : (LaurentSeries k)ˣ) : LaurentSeries k) = _
  rw [LaurentSeries.coe_unitT_zpow]
  exact (mapCoeff_single _ _ _).trans (congrArg _ (map_one _))

/-- The values of the other terms. -/
theorem x_orbitParameter_mem_monomials_of_ne {m : ι → ℤ} {ν : Y}
    (f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] k) (i : {i // b.IsPos i}) :
    D.x i.1 (mapCoeffAlgHom f (D.orbitParameter b m ν R (· ≠ 0) i)) ∈
      D.monomials {p ∈ D.orbitRoots b m ν | -m p.1 < p.2} := by
  rw [mapCoeff_orbitParameter]
  refine Finset.sum_induction _ (fun r ↦ D.x i.1 r ∈ D.monomials _) (fun r r' h h' ↦ ?_) ?_
    fun j _ ↦ ?_
  · rw [D.x_add]
    exact mul_mem h h'
  · rw [D.x_zero]
    exact one_mem _
  · split_ifs with hj
    · have h : ((i : ι), (j : ℤ) - m i) ∈ {p ∈ D.orbitRoots b m ν | -m p.1 < p.2} :=
        ⟨(D.orbitIndexEquiv b m ν ⟨i, j⟩).2, by dsimp; omega⟩
      exact monomialRoot_le_monomials h ⟨_, rfl⟩
    · rw [D.x_zero]
      exact one_mem _

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

/-- Two changes of coordinates that are inverse to each other up to arcs. -/
private theorem comp_aux {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {f : A →ₐ[k] B}
    {h : B →ₐ[k] A} {t u v : LoopGroup k H A} {t' u' w : LoopGroup k H B}
    (ht : pointsMap k H (mapCoeffAlgHom h) t' = t)
    (hu : pointsMap k H (mapCoeffAlgHom h) u' = t * u * t⁻¹)
    (hf : (pointsMap k H (mapCoeffAlgHom f) (u * v))⁻¹ * (t'⁻¹ * (u' * w)) ∈
      (ArcGroup.toLoopGroup k H B).range)
    (hh : (pointsMap k H (mapCoeffAlgHom h) w)⁻¹ * (t * v) ∈ (ArcGroup.toLoopGroup k H A).range) :
    (pointsMap k H (mapCoeffAlgHom (h.comp f)) (u * v))⁻¹ * (u * v) ∈
      (ArcGroup.toLoopGroup k H A).range := by
  have h1 := mul_mem (map_mem_range_toLoopGroup hf h) hh
  simp only [map_mul, map_inv, ht, hu, pointsMap_pointsMap,
    ← LaurentSeries.mapCoeffAlgHom_comp] at h1 ⊢
  convert h1 using 1
  group

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {S : Type u} [CommRing S] [Algebra k S]

include hroot hev htor hpos in
/-- **The points of a group of loops in `N`** over reduced algebras of finite type. -/
theorem existsUnique_orbitLoop {m : ι → ℤ}
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    [Algebra.FiniteType k A] [IsReduced A] {g : LoopGroup k H A}
    (hg : ∀ ψ : A →ₐ[k] k, pointsMap k H (mapCoeffAlgHom ψ) g ∈ D.monomials (D.orbitRoots b m 0)) :
    ∃! f : MvPolynomial (D.OrbitIndex b m 0) S →ₐ[S] A,
      (pointsMap k H (mapCoeffAlgHom (f.restrictScalars k)) (D.orbitLoop b m 0 S))⁻¹ * g ∈
        (ArcGroup.toLoopGroup k H A).range := by
  have h : D.orbitPoint b m 0 S = D.orbitLoop b m 0 S := by
    rw [CellDatum.orbitPoint, ofAdd_zero, map_one]
    exact (congrArg _ (map_one _)).trans (mul_one _)
  rw [← h]
  exact existsUnique_orbitPoint D F hroot hev htor b hpos 0 hm fun ψ ↦
    ⟨_, hg ψ, by simp [one_mem]⟩

variable (S) [Algebra.Smooth k S] {μ : X →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)

include hroot hev htor hpos hμ in
/-- **The orbit of `t ^ μ` under the arcs of `N`** is a bundle over `N`. -/
theorem exists_orbitPoint_algEquiv :
    ∃ σ : MvPolynomial (D.OrbitIndex b (fun i ↦ D.P.root' i μ) 0) S ≃ₐ[S]
      MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) (MvPolynomial {i // b.IsPos i} S),
      σ (D.orbitCharacter b (fun i ↦ D.P.root' i μ) 0 S) = MvPolynomial.C (∑ i : b.support,
          MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩) ∧
        (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial _ S) _))
            (D.rootProduct b fun i ↦ HahnSeries.C (MvPolynomial.X i)) *
          D.orbitPoint b (fun _ ↦ -1) μ _)⁻¹ *
        pointsMap k H (mapCoeffAlgHom (σ.toAlgHom.restrictScalars k))
          (constantLoop k H (.of k (MvPolynomial _ S)) (D.tpow (.ofAdd μ)) *
            D.orbitLoop b (fun i ↦ D.P.root' i μ) 0 S) ∈ (ArcGroup.toLoopGroup k H _).range := by
  let e (i : ι) : ℤ := D.P.root' i μ
  have he' (i : {i // b.IsPos i}) : 0 < e i := b.root'_pos_of_isPos hμ i.2
  have he (i : {i // b.IsPos i}) : 0 < (e i + D.P.root' i 0).toNat := by
    simpa using he' i
  let S' := MvPolynomial {i // b.IsPos i} S
  let A := MvPolynomial (D.OrbitIndex b e 0) S
  let B := MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S'
  let z : S' →ₐ[S] A := aeval fun i ↦ MvPolynomial.X ⟨i, 0, he i⟩
  let := z.toRingHom.toAlgebra
  have : IsScalarTower S S' A := IsScalarTower.of_algebraMap_eq fun c ↦ (z.commutes c).symm
  have : IsScalarTower k S' A := .to₁₃₄ k S S' A
  have hred (R : Type u) [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
      [Algebra.Smooth S R] : Algebra.FiniteType k R ∧ IsReduced R := by
    have : Algebra.Smooth k R := Algebra.Smooth.comp k S R
    exact ⟨inferInstance, Algebra.Smooth.isReduced_of_field k⟩
  have : Algebra.Smooth S A := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth S S' := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth S' B := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth S B := Algebra.Smooth.comp S S' B
  obtain ⟨_, _⟩ := hred A
  obtain ⟨_, _⟩ := hred B
  let T (R : Type u) [CommRing R] [Algebra k R] : LoopGroup k H R :=
    constantLoop k H (.of k R) (D.tpow (.ofAdd μ))
  have hT {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
      (f : R →ₐ[k] R') : pointsMap k H (mapCoeffAlgHom f) (T R) = T R' :=
    map_constantLoop k H (CommAlgCat.ofHom f) _
  have hT' : T k = D.tpow (.ofAdd μ) := constantLoop_self k H _
  let W := D.orbitPoint b (fun _ ↦ -1) μ S'
  let V₀ := D.rootProduct b (D.orbitParameter b e 0 S (· = 0))
  let V₁ := D.rootProduct b (D.orbitParameter b e 0 S (· ≠ 0))
  let n₀ : LoopGroup k H B := pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k S' B))
    (D.rootProduct b fun i ↦ HahnSeries.C (MvPolynomial.X i))
  obtain ⟨h, hh, -⟩ : ∃! h : B →ₐ[S'] A,
      (pointsMap k H (mapCoeffAlgHom (h.restrictScalars k)) W)⁻¹ * (T A * V₁) ∈
        (ArcGroup.toLoopGroup k H A).range := by
    refine existsUnique_orbitPoint D F hroot hev htor b hpos μ (fun _ _ _ _ ↦ by omega) fun ψ ↦
      ⟨T k * pointsMap k H (mapCoeffAlgHom ψ) V₁ * (T k)⁻¹, ?_, ?_⟩
    · rw [hT']
      refine CellDatum.tpow_monomials (A := {p ∈ D.orbitRoots b e 0 | -e p.1 < p.2})
        (B := D.orbitRoots b (fun _ ↦ -1) μ) (fun p hp ↦ ⟨hp.1.1, ?_, ?_⟩) ?_
      · have := hp.2
        dsimp [e] at *
        omega
      · have := hp.1.2.2
        simp at *
        omega
      · rw [CellDatum.map_rootProduct]
        exact D.rootProduct_mem b (D.x_orbitParameter_mem_monomials_of_ne b ψ)
    · rw [map_mul, hT, ← hT']
      simp [mul_assoc, one_mem]
  have hm (i j l : ι) (hl : D.P.root l = D.P.root i + D.P.root j) : e i + e j ≤ e l := by
    rw [show e l = e i + e j by simp only [e, RootPairing.root', hl, map_add]; rfl]
  obtain ⟨f, hf, -⟩ := existsUnique_orbitLoop (S := S) D F hroot hev htor b hpos hm
    (g := (T B)⁻¹ * (n₀ * W)) fun ψ ↦ by
    let C : Set (ι × ℤ) := {p | b.IsPos p.1 ∧ 0 ≤ p.2 ∧ p.2 < e p.1}
    have h0 : pointsMap k H (mapCoeffAlgHom ψ) n₀ ∈ D.monomials C := by
      rw [pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp, CellDatum.map_rootProduct]
      refine D.rootProduct_mem b fun i ↦ ?_
      have h : (i.1, (0 : ℤ)) ∈ C := ⟨i.2, le_rfl, he' i⟩
      exact CellDatum.monomialRoot_le_monomials h
        ⟨_, congrArg _ (CellDatum.mapCoeff_single _ _ _).symm⟩
    have h1 : pointsMap k H (mapCoeffAlgHom ψ) (D.orbitLoop b (fun _ ↦ -1) μ S') ∈
        D.monomials C :=
      (iSup₂_le fun p hp ↦ CellDatum.monomialRoot_le_monomials
        ⟨hp.1, (by have := hp.2.1; dsimp at this; omega), hp.2.2⟩ : D.monomials _ ≤ D.monomials C)
        (D.map_orbitLoop_mem_monomials b ψ)
    have h2 := CellDatum.tpow_monomials (y := -μ) (B := D.orbitRoots b e 0) (fun p hp ↦ ?_)
      (mul_mem h0 h1)
    · rw [ofAdd_neg, map_inv, inv_inv, ← hT'] at h2
      rw [show W = D.orbitLoop b (fun _ ↦ -1) μ S' * T B from rfl, map_mul, map_inv, map_mul,
        map_mul, hT]
      simpa only [mul_assoc] using h2
    · refine ⟨hp.1, ?_, ?_⟩
      · have := hp.2.1
        simp [e]
        omega
      · have := hp.2.2
        simp [e] at *
        omega
  have hn₀ : pointsMap k H (mapCoeffAlgHom (h.restrictScalars k)) n₀ = T A * V₀ * (T A)⁻¹ := by
    rw [D.tpow_rootProduct, pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp,
      CellDatum.map_rootProduct]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [D.orbitParameter_zero b (he i), HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    exact (CellDatum.mapCoeff_single ((h.restrictScalars k).comp (IsScalarTower.toAlgHom k S' B)) 0
      (MvPolynomial.X i)).trans (congrArg _ ((h.commutes _).trans (aeval_X _ _)))
  have hfh : (h.restrictScalars S).comp f = AlgHom.id S A := by
    refine (existsUnique_orbitLoop (S := S) D F hroot hev htor b hpos hm
      (D.map_orbitLoop_mem_monomials b)).unique ?_ ?_
    · have h1 := comp_aux (f := f.restrictScalars k) (h := h.restrictScalars k) (u := V₀) (v := V₁)
        (hT _) hn₀ hf hh
      rw [CellDatum.orbitLoop]
      exact h1
    · rw [show (AlgHom.id S A).restrictScalars k = AlgHom.id k A from rfl,
        LaurentSeries.mapCoeffAlgHom_id]
      exact (congrArg _ (inv_mul_cancel _)).mpr (one_mem _)
  have hh' : Function.Injective h := by
    let ε : D.OrbitIndex b e 0 ≃ D.OrbitIndex b (fun _ ↦ -1) μ ⊕ {i // b.IsPos i} :=
      (Equiv.sigmaCongrRight fun i ↦ (finCongr (by
        have := he' i
        simp [e] at *
        omega)).trans finSumFinEquiv.symm).trans ((Equiv.sigmaSumDistrib _ _).trans
          (Equiv.sumCongr (.refl _) (Equiv.sigmaUnique _ fun _ ↦ Fin 1)))
    let E : A ≃ₐ[S] B := (renameEquiv S ε).trans (sumAlgEquiv S _ _)
    have := Algebra.FiniteType.isNoetherianRing k A
    have h1 := FDComod.injective_of_surjective_endomorphism
      ((h.restrictScalars S).comp E.toAlgHom).toRingHom
      (Function.Surjective.comp (g := h) (fun a ↦ ⟨f a, AlgHom.congr_fun hfh a⟩) E.surjective)
    exact fun x y hxy ↦ E.symm.injective (h1 (by simpa using hxy))
  have hhf : f.comp (h.restrictScalars S) = AlgHom.id S B :=
    AlgHom.ext fun x ↦ hh' (AlgHom.congr_fun hfh (h x))
  refine ⟨AlgEquiv.ofAlgHom f (h.restrictScalars S) hhf hfh, ?_, ?_⟩
  · refine hh' ((AlgHom.congr_fun hfh _).trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      ((map_sum z _ _).symm.trans (h.commutes _).symm)))
    rw [D.orbitParameter_zero b (he _), HahnSeries.coeff_single_same, aeval_X]
  · have h1 := inv_mem hf
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_assoc, ← hT (f.restrictScalars k),
      ← map_mul] at h1
    exact h1

end SatakeTheory.MainEquivalence
