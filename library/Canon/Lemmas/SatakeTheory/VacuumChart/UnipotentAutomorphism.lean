import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.LanglandsStatement.Satake.CellTriangular
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLine

/-!
# Two reductions to a torus in one Borel subgroup

Two reductions of a torsor to one torsor of a torus that differ by a point of the unipotent radical
are moved to each other by an automorphism. It changes rows of a weight by rows of smaller degrees.

## Main result

* `SatakeTheory.CoarseFunctor.exists_unipotent`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor BorelTorus PointDerivation adjointCoact antipode IsReductive Points)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Frame

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing B]
  [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U) {n : ℕ}
  {c : Fin n → Fin n → H}

/-- A row whose entries have no parts of other weights is a sum of rows of the given weights. -/
private theorem mem_iSup_weightRows (hc : FDComod.IsComatrix (k := k) c) {p : Λ → Prop}
    {v : T.rows c} (hv : ∀ χ, ¬p χ → ∀ j,
      weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)) = 0) :
    v ∈ ⨆ (χ : Λ) (_ : p χ), weightRows r c χ := by
  classical
  choose w hw hwv using exists_weightRows_part r hc v
  choose s hs using fun j ↦ exists_sum_weightPart U.coaction (r.toAlgHom ((v : Fin n → T) j))
  have : v = ∑ χ ∈ Finset.univ.biUnion s, w χ := (r.bijective_mapRows hc).1 <| by
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine ((hs j _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ j))).symm.trans ?_)
    exact Finset.sum_congr rfl fun χ _ ↦ (hwv χ j).symm
  rw [this]
  refine Submodule.sum_mem _ fun χ _ ↦ ?_
  by_cases hχ : p χ
  · exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ (hw χ))
  · have h₀ : w χ = 0 := (r.bijective_mapRows hc).1 <| by
      refine Subtype.ext (funext fun j ↦ ((hwv χ j).trans (hv χ hχ j)).trans ?_)
      rw [map_zero]
      rfl
    rw [h₀]
    exact zero_mem _

variable (F : FDComod.WeightFrame π c)

/-- The values of a row on a basis of weight vectors. -/
private def frameRow (v : T.rows c) (b : Fin n) : U :=
  ∑ j, F.basis j b • r.toAlgHom ((v : Fin n → T) j)

/-- A row in terms of its values on a basis. -/
private theorem sum_inv_smul_frameRow (v : T.rows c) (j : Fin n) :
    ∑ b, F.inv b j • frameRow r F v b = r.toAlgHom ((v : Fin n → T) j) := by
  have h (i : Fin n) : ∑ b, F.inv b j * F.basis i b = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← F.mul_inv, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  simp only [frameRow, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h]

/-- The values on a basis of weight vectors have these weights. -/
private theorem frameRow_mem (v : T.rows c) (b : Fin n) :
    frameRow r F v b ∈ torusWeight U (F.weight b) := by
  have hv (j) : U.coaction.coact (r.toAlgHom ((v : Fin n → T) j)) =
      ∑ i, r.toAlgHom ((v : Fin n → T) i) ⊗ₜ π (c i j) :=
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows v).2 j
  have h (a : Fin n) : ∑ i, ∑ j, (F.inv a i * F.basis j b) • π (c i j) =
      if a = b then AddMonoidAlgebra.single (F.weight a) 1 else 0 := by
    rw [← F.torus_apply]
    simp only [map_sum, map_smul]
  change U.coaction.coact (∑ j, F.basis j b • r.toAlgHom ((v : Fin n → T) j)) = _
  simp only [map_sum, map_smul, hv]
  calc
    _ = ∑ i, r.toAlgHom ((v : Fin n → T) i) ⊗ₜ[k] ∑ j, F.basis j b • π (c i j) := by
      simp only [Finset.smul_sum, tmul_sum, tmul_smul]
      exact Finset.sum_comm
    _ = ∑ a, frameRow r F v a ⊗ₜ[k] ∑ i, ∑ j, (F.inv a i * F.basis j b) • π (c i j) := by
      simp only [← sum_inv_smul_frameRow r F v, sum_tmul, smul_tmul, smul_smul, tmul_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
      simp only [h]
      rw [Finset.sum_eq_single b (fun a _ ha ↦ by rw [if_neg ha, tmul_zero]) (by simp), if_pos rfl]

include F in
/-- The part of a weight of a row, in terms of its values on a basis. -/
private theorem weightPart_eq_zero_of_frameRow {v : T.rows c} {χ : Λ}
    (hv : ∀ b, F.weight b = χ → frameRow r F v b = 0) (j : Fin n) :
    weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)) = 0 := by
  rw [← sum_inv_smul_frameRow r F v, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [map_smul]
  by_cases hb : F.weight b = χ
  · rw [hv b hb, map_zero, smul_zero]
  · rw [weightPart_eq_zero hb (frameRow_mem r F v b), smul_zero]

/-- A row of a weight has no values on vectors of other weights. -/
private theorem frameRow_eq_zero {v : T.rows c} {ψ : Λ} (hv : v ∈ weightRows r c ψ) {b : Fin n}
    (hb : F.weight b ≠ ψ) : frameRow r F v b = 0 := by
  refine (weightPart_eq_self (χ := ψ) ?_).symm.trans (weightPart_eq_zero hb (frameRow_mem r F v b))
  exact Submodule.sum_mem _ fun j _ ↦ by
    rw [← algebraMap_smul B]
    exact Submodule.smul_mem _ _ (hv j)

end Frame

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ}

section Radical

open scoped Matrix

variable {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} {r : HomAlong P.torus (AlgHom.id k B) T U}
  {g : H →ₐ[k] U} (hg : ∀ f ∈ P.radical, g f = 0) {n : ℕ} {c : Fin n → Fin n → H}

omit [Algebra.FiniteType k H] in
include hG hg in
/-- Rows that differ by a point of the unipotent radical differ by rows of smaller degrees. -/
private theorem sub_mem_iSup_weightRows (hc : FDComod.IsComatrix (k := k) c) {deg : Λ →+ ℤ}
    (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α) {ψ : Λ} {v w : T.rows c} (hv : v ∈ weightRows r c ψ)
    (h : ∀ j, ∑ i, r.toAlgHom ((w : Fin n → T) i) * g (c i j) = r.toAlgHom ((v : Fin n → T) j)) :
    w - v ∈ ⨆ (φ : Λ) (_ : deg φ < deg ψ), weightRows r c φ := by
  obtain ⟨F⟩ := FDComod.exists_weightFrame P.torus hc
  let u : Points k H U := .ofAlgHom k H g
  have hu := (F.isRaising_pointMatrix hG hc hdeg (u := u) hg).2
  have hrow (x : T.rows c) : frameRow r F x =
      (fun j ↦ r.toAlgHom ((x : Fin n → T) j)) ᵥ* F.basis.map (algebraMap k U) :=
    funext fun b ↦ Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def _ _).trans (mul_comm _ _)
  have hw : frameRow r F w ᵥ* F.pointMatrix u = frameRow r F v := by
    have h₁ : (fun j ↦ r.toAlgHom ((w : Fin n → T) j)) ᵥ* (Matrix.of c).map u.val.ofConv =
        fun j ↦ r.toAlgHom ((v : Fin n → T) j) := funext h
    rw [hrow, hrow, ← h₁, FDComod.WeightFrame.pointMatrix, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.mul_inv_map, Matrix.one_mul, Matrix.vecMul_vecMul]
  replace hw : frameRow r F w = frameRow r F v ᵥ* F.pointMatrix u⁻¹ := by
    rw [← hw, Matrix.vecMul_vecMul, F.pointMatrix_mul_inv hc, Matrix.vecMul_one]
  refine mem_iSup_weightRows r hc fun χ hχ ↦ weightPart_eq_zero_of_frameRow r F fun b hb ↦ ?_
  have hsub : frameRow r F (w - v) b = frameRow r F w b - frameRow r F v b := by
    simp [frameRow, smul_sub]
  rw [hsub, hw, sub_eq_zero, ← congrFun (Matrix.vecMul_one (frameRow r F v)) b]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : F.weight a = ψ
  · have hab : deg (F.weight a) ≤ deg (F.weight b) := by rw [ha, hb]; exact not_lt.1 hχ
    rw [hu a b hab]
  · rw [frameRow_eq_zero r F hv ha, zero_mul, zero_mul]

end Radical

variable {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
  {r₀ r₁ : FamilyAlong P.torus T U} {g : H →ₐ[k] U.P} (hg : ∀ f ∈ P.radical, g f = 0)
  (h : ∀ x, r₁.hom.toAlgHom x = Algebra.TensorProduct.lift r₀.hom.toAlgHom g (fun _ _ ↦ .all _ _)
    (T.P.coaction.coact x)) {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hg h hdeg hd in
/-- **Two reductions to a torus that differ by a point of the unipotent radical** are moved to each
other by an automorphism, which changes rows of a weight by rows of smaller degrees. -/
theorem exists_unipotent : ∃ a : TwoChartTorsor.Hom (AlgHom.id k k) T T,
    (∀ x, r₁.hom.toAlgHom (a.map x) = r₀.hom.toAlgHom x) ∧
      ∀ ψ, ∀ v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
        a.homOverlap.mapRows v - v ∈ ⨆ (φ : Λ) (_ : deg φ < deg ψ), weightRows r₀.hom _ φ := by
  obtain ⟨_, _, hc₀, htop₀⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  obtain ⟨N, c, σ, hc, hσ, htop⟩ := HopfAlgebra.exists_isSelfPairing_adjoin_eq_top hc₀ htop₀
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨a, ha⟩ := r₀.exists_hom r₁ hσ hc hμ htop (TwoChartTorsor.Hom.id U)
  have ha (x) : r₁.hom.toAlgHom (a.map x) = r₀.hom.toAlgHom x := DFunLike.congr_fun ha.comp x
  refine ⟨a, ha, fun ψ v hv ↦ sub_mem_iSup_weightRows hG hg
    (isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hd).transpose_antipode hdeg hv
      fun j ↦ ?_⟩
  refine Eq.trans ?_ ((h _).symm.trans (ha _))
  refine Eq.trans ?_ (congrArg _ ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1
    (a.homOverlap.mapRows v).2 j).symm)
  simp

end SatakeTheory.CoarseFunctor
