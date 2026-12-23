import Canon.Lemmas.SatakeTheory.VacuumChart.BundleChart
import Canon.Lemmas.SatakeTheory.VacuumChart.FamilyChart

/-!
# Charts of the gerbe of square roots around products of exponentials

A torsor induced from a torus torsor, twisted by the exponentials of rows of the adjoint bundle that
belong to roots, is a family of bundles over an affine space. The gerbe of square roots of a line on
the stack of bundles has a smooth chart around it. The coordinates of positive weight are those of
the affine space.

## Main results

* `SatakeTheory.CoarseFunctor.exists_gerbeChart`
-/

noncomputable section

universe u

open TensorProduct CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

/-- A sum over a subset, in another indexing. -/
theorem Fintype.sum_eq_sum_equiv {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    {p : ι → Prop} (e : {i // p i} ≃ κ) {f : ι → M} (hf : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ j, f (e.symm j) :=
  (Fintype.sum_of_injective (fun j ↦ (e.symm j).1) (Subtype.val_injective.comp e.symm.injective)
    _ _ (fun i hi ↦ hf i fun h ↦ hi ⟨e ⟨i, h⟩, congrArg _ (e.symm_apply_apply _)⟩)
      fun _ ↦ rfl).symm

namespace DerivedGeometry.ClassicalPrestack.AffineSpaceChart

/-- A chart around an isomorphic affine space. -/
@[simps slice weight coordinates point]
def postcomp {k : Type u} [Field k] {Y : ClassicalPrestack k} {a a' : Y.obj} {n : ℕ}
    (S : AffineSpaceChart Y a n) (m : a ⟶ a') (hm : Function.Bijective (Y.p.map m).hom) :
    AffineSpaceChart Y a' n where
  __ := S
  slice := S.slice ≫ m
  ker_slice := by
    rw [← S.ker_slice, Functor.map_comp]
    exact RingHom.ker_comp_of_injective (f := (Y.p.map m).hom.toRingHom) _ hm.1
  bijective_aeval := by
    convert hm.comp S.bijective_aeval
    ext x
    simp only [Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, Function.comp_apply]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval _ _).symm x

end DerivedGeometry.ClassicalPrestack.AffineSpaceChart

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (D : TwoChartCover X.hom)
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- **Charts of the prestack of families are charts of the gerbe of square roots of a line**, with
actions of the multiplicative group that commute. -/
theorem exists_gerbeSliceChart {a : SquareRootPoint L} (A : Restriction (H := H) D a.point) {n : ℕ}
    (S : AffineSpaceChart (chartFamilies H D.toTwoChartCurve) A.obj n) {ι : Type*} [Finite ι]
    {s : ι → Scaling S.point} (hs : ∀ i j, (s i).Commutes (s j)) {ν : ι → Fin n → ℤ}
    (hν : ∀ j i, S.coordinates.coord i ∈ (s j).functionWeight (ν j i)) :
    ∃ (S' : AffineSpaceChart (squareRootGerbe L) a n) (s' : ι → Scaling S'.point)
      (B : Restriction (H := H) D S'.point.point) (m : S.point ⟶ B.obj),
      S'.weight = S.weight ∧ m ≫ B.arrow A S'.slice.point = S.slice ∧
      (∀ i, ((chartFamilies H D.toTwoChartCurve).p.map m).hom (S.coordinates.coord i) =
        S'.coordinates.coord i) ∧
      ∀ j i, S'.coordinates.coord i ∈ (s' j).functionWeight (2 * ν j i) := by
  obtain ⟨S₁, B, m₁, hw₁, hc₁, hS₁, τ, hτ, hτ'⟩ := exists_bundleSliceChart D A S
  obtain ⟨S', s', m, hw, hS, hc, hs'⟩ := S₁.exists_squareRootGerbe (a := a)
    (fun i j ↦ hτ' (s i) (s j) (hs i j)) fun j i ↦ hτ (s j) i _ (hν j i)
  let B' := restriction D S'.point.point
  exact ⟨S', s', B', m₁ ≫ B.arrow B' m, hw.trans hw₁, (Category.assoc _ _ _).trans
    ((congrArg (m₁ ≫ ·) ((B.arrow_comp B' A m S'.slice.point).symm.trans
      (congrArg (B.arrow A) hS))).trans hS₁), fun i ↦ (congrArg _ (hc₁ i)).trans (hc i), hs'⟩

variable [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [IsAddTorsionFree Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {T₀ : TwoChartTorsor H D.toTwoChartCurve k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k} (r₀ : FamilyAlong P.torus T₀ U₀)
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **Charts around products of exponentials.** The coordinates of a chart around the family belong
to roots or have weight zero for the torus: those of positive weight are the coordinates of the
affine space, and at the origin the coordinate fields have classes of these weights, independent for
those of positive weight. The multiplicative group acts through any finite number of cocharacters.
-/
theorem exists_gerbeChart {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α ∧ 2 ∣ deg α)
    {ι : Type*} [Finite ι] (l' : ι → Λ →+ ℤ) {r : ℕ} {χ : Fin r → Λ}
    (hχ : ∀ i, -χ i ∈ P.positiveRoots) (hχ₀ : ∀ i, χ i ≠ 0)
    {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H D.toTwoChartCurve (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ T')
    {η : Fin r → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a))
    {a : SquareRootPoint L} (W : Restriction (H := H) D a.point)
    (h : (⟨.of k (MvPolynomial (Fin r) k), T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ :
      ChartFamily H D.toTwoChartCurve) ⟶ W.obj) (hh : Function.Bijective h.base.hom) :
    ∃ (m : ℕ) (S : AffineSpaceChart (squareRootGerbe L) a m) (σ : ι → Scaling S.point)
        (A : Restriction (H := H) D S.point.point)
        (κ : Fin m → T₀.P.rows fun i j ↦ antipode k (d j i)) (ω : Fin m → Λ),
      (∀ value : Fin r → k, ∃ value' : Fin m → k,
        (∀ l, value' l ≠ 0 → ∃ i, ω l = χ i ∧ value i ≠ 0) ∧
        (∀ i, value i ≠ 0 → ∃ l, ω l = χ i ∧ value' l ≠ 0) ∧
          ∑ i, value i • h.base.hom (.X i) =
            ∑ l, value' l • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord l)) ∧
      (∀ {R : CommAlgCat k} (f : a.point.algebra ⟶ R),
        (∀ l, f.hom (((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord l)) = 0) ↔
          ∀ i, f.hom (h.base.hom (.X i)) = 0) ∧
      (∀ {z : a.point.algebra →ₐ[k] k} (_ : ∀ i, z (h.base.hom (.X i)) = 0)
        (p : TwoChartTorsor.Hom z W.family T₀), (∀ x, p.map (h.map.map (j.map x)) = x) →
          AreRowsAt hd S.coordinates (p.comp (A.hom W S.slice.point)) κ) ∧
      (∀ i, κ i ∈ weightRows r₀.hom _ (ω i)) ∧
      (∀ i, ω i ≠ 0 → κ i ∉ LinearMap.range (T₀.cech _ 0)) ∧ (∀ i, 2 * S.weight i = -deg (ω i)) ∧
      (∀ j i, S.coordinates.coord i ∈ (σ j).functionWeight (2 * l' j (ω i))) ∧
      (∀ ν : Λ →+ ℤ, HasReductionDegrees P.torus ν U₀ (w := A.obj)
        (Ideal.span (S.coordinates.coord '' {i | ν (ω i) ≠ 0}))) ∧
      ∀ x : Fin m → k, (∀ i, S.weight i ≤ 0 → x i = 0) →
        ∑ i, x i • κ i ∈ LinearMap.range (T₀.cech _ 0) → x = 0 := by
  classical
  -- the tactics below are faster without the long statement
  refine by_contra fun hne ↦ ?_
  have hdc := (FDComod.isComatrix_of_coact (M := adjointComodule k H) hd).transpose_antipode
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  have hroots {ψ : Λ} (hψ : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ ≠ ⊥) :=
    mem_positiveRoots_of_weightRows_ne_bot hG r₀.hom hd hψ
  obtain ⟨m, S, σ, κ, ω, ⟨e, he⟩, hκ, hω, hω₀, hweight, hν, hcomm, hσ⟩ := exists_familyChart D hG r₀
    hd (-deg) l' (q := 2) two_pos
    (fun ψ hψ ↦ by
      rcases hroots hψ with rfl | h | h
      · simp
      · simpa using (hdeg _ h).2
      · simpa using (hdeg _ h).2)
    (fun i ↦ by simpa using (hdeg _ (hχ i)).1) (fun i ↦ by simpa using (hdeg _ (hχ i)).2) hχ₀ hv
    (fun ψ hψ w hw ↦ by
      by_cases hb : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
      · rw [hb, Submodule.mem_bot] at hw
        exact ⟨0, by simp [hw]⟩
      rcases hroots hb with rfl | h | h
      · simp at hψ
      · have := hdeg _ h
        simp at hψ
        omega
      · obtain ⟨a, ha, -⟩ := hbasis ψ h w hw
        exact ⟨a, ha.2⟩)
    (notMem_range_cech r₀ hdc (p := fun ψ ↦ -ψ ∈ P.positiveRoots) hχ hv hbasis) j hη
  obtain ⟨S', σ', A, g, hS', hg, hc, hσ'⟩ := exists_gerbeSliceChart D W (S.postcomp
    (Y := chartFamilies H D.toTwoChartCurve) h hh) hcomm hσ
  have hcoord (l) : ((squareRootGerbe L).p.map S'.slice).hom (S'.coordinates.coord l) =
      h.base.hom (((chartFamilies H D.toTwoChartCurve).p.map S.slice).hom
        (S.coordinates.coord l)) :=
    (congrArg S'.slice.point.map.hom (hc l).symm).trans
      (congrArg (fun f ↦ f.base.hom (S.coordinates.coord l)) hg)
  have hpos (l) (hl : 0 < S.weight l) :
      ((squareRootGerbe L).p.map S'.slice).hom (S'.coordinates.coord l) =
        h.base.hom (.X (e ⟨l, hl⟩)) :=
    (hcoord l).trans (congrArg _ (he ⟨l, hl⟩).1)
  refine hne ⟨m, S', σ', A, κ, ω, fun value ↦ ?_, fun f ↦ ⟨fun hf i ↦ ?_, fun hf l ↦ ?_⟩,
    fun hz p hp ↦ ?_, hω, hω₀, fun i ↦ ?_, hσ', fun ν ↦ (hν ν).map g ?_, fun x hx hmem ↦ ?_⟩
  · refine ⟨fun l ↦ if hl : 0 < S.weight l then value (e ⟨l, hl⟩) else 0, fun l h ↦ ?_,
      fun i hi ↦ ⟨e.symm i, ?_, ?_⟩, ?_⟩
    · by_cases hl : 0 < S.weight l
      · exact ⟨e ⟨l, hl⟩, (he ⟨l, hl⟩).2.1, by simpa [hl] using h⟩
      · exact absurd (dif_neg hl) h
    · rw [(he _).2.1, e.apply_symm_apply]
    · simpa [(e.symm i).2] using hi
    · refine ((Fintype.sum_eq_sum_equiv e fun l hl ↦
        (congrArg (· • _) (dif_neg hl)).trans (zero_smul k _)).trans
          (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
      simp only [dif_pos (e.symm i).2, hpos _ (e.symm i).2, Subtype.coe_eta, e.apply_symm_apply]
  · have h₁ := hpos _ (e.symm i).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at h₁
    exact h₁ ▸ hf _
  · by_cases hl : 0 < S.weight l
    · exact (congrArg f.hom (hpos l hl)).trans (hf _)
    · refine (congrArg f.hom (S'.ker_slice.ge (Ideal.subset_span ⟨l, ?_, rfl⟩))).trans (map_zero _)
      exact (congrFun hS' l).trans_le (not_lt.1 hl)
  · exact (hκ hz (p.comp h.map) hp).map g.map hc fun a ↦
      congrArg p.map (congrArg (fun f ↦ f.map.map a) hg)
  · rw [congrFun hS' i]
    exact hweight i
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨j, hj, (hc j).symm⟩
  · have hx' (i) (hi : ¬ 0 < S.weight i) : x i = 0 := hx i (by rw [hS']; exact not_lt.1 hi)
    have h₁ := eq_zero_of_sum_mem_range_cech r₀ hdc (p := fun ψ ↦ -ψ ∈ P.positiveRoots) hχ hv hbasis
      (a := fun i ↦ x (e.symm i)) (by
        refine Set.mem_of_eq_of_mem ?_ hmem
        refine ((Fintype.sum_eq_sum_equiv e fun l hl ↦ by rw [hx' l hl, zero_smul]).trans
          (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
        rw [(he _).2.2, e.apply_symm_apply])
    refine funext fun l ↦ ?_
    by_cases hl : 0 < S.weight l
    · simpa using congrFun h₁ (e ⟨l, hl⟩)
    · exact hx' l hl

end SatakeTheory.CoarseFunctor
