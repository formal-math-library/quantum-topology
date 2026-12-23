import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightBasis

/-!
# Rows of weights lift along surjective changes of the base

## Main results

* `SatakeTheory.CoarseFunctor.map_mem_weightRows`: maps of torsors keep weights.
* `SatakeTheory.CoarseFunctor.exists_mem_weightRows`: rows of weights lift.
* `SatakeTheory.CoarseFunctor.exists_rows_span`: rows that span the first cohomology lift.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} {r : HomAlong π (AlgHom.id k B) T U}
  {T' : AffineTorsor k H B'} {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
  {r' : HomAlong π (AlgHom.id k B') T' U'} {n : ℕ} {c : Fin n → Fin n → H}

/-- Maps of torsors keep the weights of rows. -/
theorem map_mem_weightRows {f : AffineTorsor.Hom ψ T T'} {u : AffineTorsor.Hom ψ U U'}
    (h : r'.toAlgHom.comp f.toAlgHom = u.toAlgHom.comp r.toAlgHom) {χ : Λ} {v : T.rows c}
    (hv : v ∈ weightRows r c χ) : f.mapRows v ∈ weightRows r' c χ := fun j ↦ by
  have h₁ : r'.toAlgHom (f.toAlgHom ((v : Fin n → T) j)) =
      u.toAlgHom (r.toAlgHom ((v : Fin n → T) j)) := DFunLike.congr_fun h _
  show r'.toAlgHom (f.toAlgHom ((v : Fin n → T) j)) ∈ torusWeight U' χ
  rw [h₁]
  refine (u.isEquivariant.apply _).symm.trans ?_
  rw [show U.coaction.coact (r.toAlgHom ((v : Fin n → T) j)) = _ from hv j]
  rfl

/-- **Rows of weights lift** along surjective changes of the base. -/
theorem exists_mem_weightRows (hψ : Function.Surjective ψ) (hc : FDComod.IsComatrix (k := k) c)
    {f : AffineTorsor.Hom ψ T T'} {u : AffineTorsor.Hom ψ U U'}
    (h : r'.toAlgHom.comp f.toAlgHom = u.toAlgHom.comp r.toAlgHom) {χ : Λ} {v' : T'.rows c}
    (hv' : v' ∈ weightRows r' c χ) : ∃ v ∈ weightRows r c χ, f.mapRows v = v' := by
  obtain ⟨x, hx⟩ := surjective_mapRows hψ (LanglandsSpectral.isComatrix_comp π hc) u (r'.mapRows v')
  have hx' := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2
  obtain ⟨v, hv⟩ := (r.bijective_mapRows hc).2 ⟨fun j ↦ weightPart U.coaction χ
    ((x : Fin n → U) j), (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
      rw [← (isEquivariant_weightPart U.coaction χ).apply, hx' j, map_sum]
      rfl⟩
  have hv (j) : r.toAlgHom ((v : Fin n → T) j) = weightPart U.coaction χ ((x : Fin n → U) j) :=
    congrFun (congrArg Subtype.val hv) j
  refine ⟨v, fun j ↦ by rw [hv]; exact coact_weightPart _ _ _,
    (r'.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ ?_))⟩
  refine (DFunLike.congr_fun h _).trans ((congrArg u.toAlgHom (hv j)).trans ?_)
  refine ((u.isEquivariant).reynolds_apply _ _).trans ?_
  refine (congrArg (weightPart U'.coaction χ) (congrFun (congrArg Subtype.val hx) j)).trans ?_
  exact weightPart_eq_self (hv' j)

/-- **Rows that span the first cohomology lift**: rows of positive weights are completed by rows of
other weights to rows that span it in the weights not zero, and lift to all parameters. The new rows
have classes that are not zero. -/
theorem exists_rows_span {C : TwoChartCurve k} {z : B →ₐ[k] k} {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} {r : FamilyAlong π T U}
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    {r₀ : FamilyAlong π T₀ U₀} {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (h : r.Commutes r₀ p u) (hc : FDComod.IsComatrix (k := k) c) (l : Λ →+ ℤ) {q : ℤ}
    (hdvd : ∀ ψ : Λ, weightRows r₀.hom c ψ ≠ ⊥ → q ∣ l ψ) {m : ℕ} {χ : Fin m → Λ}
    {v : Fin m → T₀.P.rows c} (hv : ∀ i, v i ∈ weightRows r₀.hom c (χ i))
    (hspan : ∀ ψ : Λ, 0 < l ψ → ∀ w ∈ weightRows r₀.hom c ψ, ∃ a : Fin m → k,
      w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0)) :
    ∃ (s : ℕ) (χ' : Fin s → Λ) (x : Fin (m + s) → T.P.rows c),
      (∀ i, χ' i ≠ 0 ∧ ¬ 0 < l (χ' i) ∧ q ∣ l (χ' i)) ∧
      (∀ i, x i ∈ weightRows r.hom c (Fin.append χ χ' i)) ∧
      (∀ i, p.homOverlap.mapRows (x (.castAdd s i)) = v i) ∧
      (∀ i, p.homOverlap.mapRows (x (.natAdd m i)) ∉ LinearMap.range (T₀.cech c 0)) ∧
      ∀ ψ : Λ, ψ ≠ 0 → ∀ w ∈ weightRows r₀.hom c ψ, ∃ a : Fin (m + s) → k,
        w - ∑ i, a i • p.homOverlap.mapRows (x i) ∈ LinearMap.range (T₀.cech c 0) := by
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k B x, z.commutes x⟩
  obtain ⟨s, χ', v', hχ', hv', hspan'⟩ := exists_weightBasis r₀ hc fun ψ ↦
    ψ ≠ 0 ∧ ¬ 0 < l ψ ∧ q ∣ l ψ
  choose x hx hpx using fun i ↦ exists_mem_weightRows (TwoChartTorsor.surjective_map_id hz _) hc
    (f := p.homOverlap) (u := u.homOverlap) h.comp (χ := Fin.append χ χ' i)
      (v' := Fin.append v v' i) (by
        induction i using Fin.addCases with
        | left i => simpa using hv i
        | right i => simpa using hv' i)
  refine ⟨s, χ', x, hχ', hx, fun i ↦ (hpx _).trans (Fin.append_left _ _ i), fun i h ↦ ?_,
    fun ψ hψ w hw ↦ ?_⟩
  · rw [hpx, Fin.append_right] at h
    exact notMem_range_cech r₀ hc hχ' hv' hspan' i h
  simp only [hpx, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  by_cases hl : 0 < l ψ
  · obtain ⟨a, ha⟩ := hspan ψ hl w hw
    exact ⟨Fin.append a 0, by simpa using ha⟩
  by_cases hb : weightRows r₀.hom c ψ = ⊥
  · rw [hb, Submodule.mem_bot] at hw
    exact ⟨0, by simp [hw]⟩
  · obtain ⟨a, ⟨-, ha⟩, -⟩ := hspan' ψ ⟨hψ, hl, hdvd ψ hb⟩ w hw
    exact ⟨Fin.append 0 a, by simpa using ha⟩

end SatakeTheory.CoarseFunctor
