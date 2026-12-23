/-
Étale coordinates at a point of a chart of the family of flags.
-/
import Canon.Lemmas.RingTheory.EtaleFractions
import Canon.Lemmas.StatementNotions.GenusOne.CellEmbedding
import Canon.Lemmas.StatementNotions.GenusOne.LineCoordinates
import Canon.Lemmas.StatementNotions.GenusOne.SmoothOverTorus

/-!
# Étale coordinates at a point of a chart

Points of the group together with a line that they keep, the image of a highest line, form a smooth
variety.  At each of its points it has étale coordinates: those of the big cell, after translations
by constants.

## Main results

* `HopfAlgebra.exists_isUnit_sum`: a constant that moves a line into the big cell.
* `HopfAlgebra.CellDatum.exists_formallyEtale`: the coordinates.
-/

noncomputable section

open IsLocalRing RootPairing
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

/-- A combination of independent functions on a group with coefficients in a local ring is a unit at
some point. -/
theorem exists_isUnit_sum {k H T : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [IsReduced H] [CommRing T] [IsLocalRing T] [Algebra k T] {d : ℕ}
    {c : Fin d → H} (hc : LinearIndependent k c) {ξ : Fin d → T} {i : Fin d} (hi : IsUnit (ξ i)) :
    ∃ γ : Points k H k, IsUnit (∑ p, algebraMap k T (γ.toAlgHom (c p)) * ξ p) := by
  let K := ResidueField T
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k K, φ (residue T (ξ i)) ≠ 0 := by
    by_contra! h
    exact (residue_ne_zero_iff_isUnit _).2 hi ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  have hf : ∑ p, φ (residue T (ξ p)) • c p ≠ 0 := fun h =>
    hφ (Fintype.linearIndependent_iff.1 hc _ h i)
  obtain ⟨δ, hδ⟩ : ∃ δ : H →ₐ[k] k, δ (∑ p, φ (residue T (ξ p)) • c p) ≠ 0 := by
    by_contra! h
    exact hf (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k h).eq_zero
  refine ⟨Points.ofAlgHom k H δ, (residue_ne_zero_iff_isUnit _).1 fun h => hδ ?_⟩
  have h1 : residue T (∑ p, algebraMap k T (δ (c p)) * ξ p) = ∑ p, δ (c p) • residue T (ξ p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Algebra.smul_def]
    rfl
  rw [Points.toAlgHom_ofAlgHom, h1] at h
  have h2 := congrArg φ h
  rw [map_sum, map_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

namespace CellDatum

variable {k H ι X Y : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {F : RootDecomposition D.torus D.P}
  {b : D.P.Base} {n : ℕ} {V : WeightRep D.torus n} {q : Fin n}

/-- **Étale coordinates at a point of a chart.** -/
theorem exists_formallyEtale [IsAlgClosed k] [Algebra.FiniteType k H] [Finite ι] [Module.Finite ℤ X]
    (hF : D.root = F.rootCurve) (r : X →+ ℤ)
    (hq : ∀ i, b.IsPos i → ∀ p, F.rootMat V i p q = 0)
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hr : ∀ i, ¬ b.IsPos i → 0 < r (D.P.root i))
    {l₁ l₂ : List ι} (hl : D.lneg = l₁ ++ l₂) (h₁ : ∀ i ∈ l₁, D.P.coroot' i (V.χ q) ≠ 0)
    (h₂ : ∀ i ∈ l₂, D.P.coroot' i (V.χ q) = 0)
    {R T L : Type u} [CommRing R] [Algebra H R] [Algebra.FormallyEtale H R]
    [Algebra.EssFiniteType H R] [CommRing T] [IsLocalRing T] [Algebra k T] [Algebra H T]
    [IsScalarTower k H T] [Algebra R T] [IsScalarTower H R T] [Field L] [Algebra k L] [Algebra T L]
    [IsScalarTower k T L] [FaithfulSMul T L] [FaithfulSMul H T]
    {g y : Points k H L} (hy : y ∈ D.borel b L) (hgy : Function.Injective (g * y).toAlgHom)
    (hpt : ∀ f, (g * y * g⁻¹).toAlgHom f = algebraMap T L (algebraMap H T f))
    {ξ : Fin n → T} {s : L} (hξ : ∀ p, algebraMap T L (ξ p) = s * V.mat g p q)
    {i₁ : Fin n} (hξ₁ : ξ i₁ = 1)
    {γ : Points k H k} (hγ : IsUnit (∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * ξ p))
    (hT : ∀ y : T, ∃ u ∈ Algebra.adjoin R (Set.range ξ), ∃ v ∈ Algebra.adjoin R (Set.range ξ),
      IsUnit v ∧ y * v = u) :
    ∃ (t : Multiplicative X →* T) (a : ι → T),
      (cellEval (k := k) t a).toRingHom.FormallyEtale ∧
      ∀ {d : H} {μ : X}, D.IsParabolicCharacter b μ d →
        (∀ i, D.P.coroot' i (V.χ q) = 0 → D.P.coroot' i μ = 0) →
          ∃ z : k, y.toAlgHom d = algebraMap k L z * algebraMap T L (t (ofAdd μ)) := by
  have hTL : Function.Injective (algebraMap T L) := FaithfulSMul.algebraMap_injective T L
  obtain ⟨δ, t, a, hpta, ⟨c, hc, hcol⟩, hchar⟩ := exists_eq_conj hF hq hb r hr hl h₁ h₂
    (IsScalarTower.toAlgHom k T L) hTL hy hgy
    (pt := Points.ofAlgHom k H (IsScalarTower.toAlgHom k H T))
    (Points.toAlgHom_injective (AlgHom.ext fun f => (hpt f).symm)) hξ hγ
  refine ⟨t, a, ?_, fun hd hμ => ⟨_, hchar hd.1 hd.2 hμ⟩⟩
  -- the general point with these coordinates
  let t₀ : Multiplicative X →* MvPolynomial ι (AddMonoidAlgebra k X) :=
    (MvPolynomial.C (σ := ι) (R := AddMonoidAlgebra k X)).toMonoidHom.comp (AddMonoidAlgebra.of k X)
  let a₀ : ι → MvPolynomial ι (AddMonoidAlgebra k X) := MvPolynomial.X
  let φ : MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] T := cellEval t a
  let n₀ := pointsMap k H (Algebra.ofId k (MvPolynomial ι (AddMonoidAlgebra k X))) γ *
    D.rootProd l₁ a₀
  let pt₀ := n₀ * (pointsMap k H (Algebra.ofId k (MvPolynomial ι (AddMonoidAlgebra k X))) δ *
    (D.rootProd l₂ a₀ * D.borelPt t₀ a₀)) * n₀⁻¹
  have hφt : (φ : _ →* T).comp t₀ = t := MonoidHom.ext fun x =>
    (cellEval_C t a _).trans (by simp)
  have hφa : (fun i => φ (a₀ i)) = a := funext fun i => cellEval_X t a i
  have hconst (γ : Points k H k) : pointsMap k H φ (pointsMap k H (Algebra.ofId k _) γ) =
      pointsMap k H (Algebra.ofId k T) γ := by
    rw [pointsMap_pointsMap]
    exact congrArg (fun φ => pointsMap k H φ γ) (Subsingleton.elim _ _)
  have hn₀ : pointsMap k H φ n₀ = pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a := by
    rw [map_mul, hconst, map_rootProd, hφa]
  have hm₀ : pointsMap k H φ (pointsMap k H (Algebra.ofId k _) δ *
      (D.rootProd l₂ a₀ * D.borelPt t₀ a₀)) =
        pointsMap k H (Algebra.ofId k T) δ * (D.rootProd l₂ a * D.borelPt t a) := by
    rw [map_mul, map_mul, hconst, map_rootProd, map_borelPt, hφa, hφt]
  have hmap : pointsMap k H φ pt₀ = Points.ofAlgHom k H (IsScalarTower.toAlgHom k H T) := by
    rw [hpta, map_mul, map_mul, map_inv, hn₀, hm₀]
  -- the algebra over the coordinates
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  have : Algebra.FiniteType k (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    .trans (S := AddMonoidAlgebra k X) inferInstance inferInstance
  have : Algebra.FormallySmooth k (AddMonoidAlgebra k X) := .addMonoidAlgebra k X
  have : Algebra.FormallySmooth k (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    .comp k (AddMonoidAlgebra k X) _
  have hφpt : φ.comp pt₀.toAlgHom = IsScalarTower.toAlgHom k H T := by
    rw [← Points.toAlgHom_pointsMap, hmap, Points.toAlgHom_ofAlgHom]
  have hφ : Function.Injective φ := D.cell.injective_of_comp (h := pt₀.toAlgHom) (by
    rw [hφpt]
    exact FaithfulSMul.algebraMap_injective H T)
  let := φ.toRingHom.toAlgebra
  let := pt₀.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower H (MvPolynomial ι (AddMonoidAlgebra k X)) T :=
    .of_algebraMap_eq fun f => (AlgHom.congr_fun hφpt f).symm
  have : FaithfulSMul (MvPolynomial ι (AddMonoidAlgebra k X)) T :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  -- the coordinates of the line
  let m (p : Fin n) : T := V.mat (pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a) p q
  have hm (p : Fin n) : algebraMap (MvPolynomial ι (AddMonoidAlgebra k X)) T (V.mat n₀ p q) = m p :=
    congrArg (fun g => V.mat g p q) hn₀
  have hsum : ∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * m p = 1 := by
    have h1 := mat_rootProd_self (V := V) hF r (fun i hi => hr i fun h => (D.mem_lneg_iff i).1
      (hl ▸ List.mem_append_left _ hi) ((hb i).2 h)) a q
    have h2 : D.rootProd l₁ a = pointsMap k H (Algebra.ofId k T) γ⁻¹ *
        (pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [h2, V.mat_mul, Matrix.mul_apply] at h1
    exact h1
  have hξm (p : Fin n) :
      ξ p = (∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * ξ p) * m p := hTL (by
    have h1 : algebraMap T L (∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * ξ p) = s * c := by
      rw [← mul_one (s * c), ← map_one (algebraMap T L), ← hsum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, map_mul, hξ, hcol]
      change _ * (s * (algebraMap T L (m p) * c)) = _
      ring
    rw [map_mul, h1, hξ, hcol]
    change s * (algebraMap T L (m p) * c) = _
    ring)
  have h1 := hξm i₁
  rw [hξ₁] at h1
  refine Algebra.FormallyEtale.of_adjoin k (H := H) (R := R) (L := L) (ξ := ξ)
    (fun p => ⟨V.mat n₀ p q, V.mat n₀ i₁ q, ?_, ?_⟩) hT
  · rw [hm]
    exact .of_mul_eq_one_right _ h1.symm
  · rw [hm, hm, hξm p, mul_right_comm, ← h1, one_mul]

end CellDatum

end HopfAlgebra
