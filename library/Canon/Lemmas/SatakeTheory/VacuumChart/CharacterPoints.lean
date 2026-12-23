import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCharacters
import Canon.Lemmas.ClassicalLanglands.Koszul.LeftInverse
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitKoszul

/-!
# Covectors at the origin of a chart around an affine space

If the last twisted cohomology of the restriction of a module to the affine space is not zero for
one linear form in the coordinates of weight one, then the module has, at the origin, the covectors
of all linear forms in these coordinates.

## Main result

* `DerivedGeometry.ClassicalPrestack.SliceChart.exists_isCharacteristic_of_not_exactAt`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DifferentialFrame.WeightedCoordinates
open scoped ModuleCat

/-- The Koszul complex is exact in the last degree if the values of the operators generate the
module. -/
private theorem Koszul.exactAt_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    {f : Fin n → Module.End A M} (hf : ∀ i j, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (f j) =
      ModuleCat.ofHom (f j) ≫ ModuleCat.ofHom (f i))
    (h : ∀ x, ∃ b : Fin n → M, ∑ i, f i (b i) = x) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (f i)) hf).ExactAt 0 := by
  refine (exactAt_koszulComplex_iff _ _).2 fun c hc _ => ?_
  obtain ⟨b, hb⟩ := h (c .univ)
  obtain ⟨b, hb'⟩ := exists_deriv_univ_eq f b
  refine ⟨fun t => if t.card + 1 = n then b t else 0, funext fun t => (deriv_apply _ _ t).trans ?_⟩
  by_cases ht : t.card = n
  · obtain rfl : t = .univ := (Finset.card_eq_iff_eq_univ t).1 (by simpa using ht)
    rw [← hb, ← hb', deriv_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos ((Finset.card_erase_add_one hi).trans ht)]
    rfl
  · rw [hc t (by omega)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg (by rwa [Finset.card_erase_add_one hi]), map_zero, smul_zero]

namespace DerivedGeometry.ClassicalPrestack.SliceChart

attribute [local instance] TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ}
  {S : SliceChart Y a n} {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0)
  {K : Type u} [Field K] [Algebra k K]
  {M : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))} (α : K →ₐ[k] End M)

/-- **The covectors of all characters at the origin** of a chart. -/
theorem exists_isCharacteristic_of_not_exactAt
    (hE : AddSubgroup.closure {x : M |
      ∃ μ : ℤ, S.scale • (S.weightedCoordinates hc).euler • x = μ • x} = ⊤)
    (h : ¬ (S.sliceKoszul hc M).ExactAt 0) {c' : Fin n → k} (hc' : ∀ i, S.weight i ≠ 1 → c' i = 0) :
    ∃ (L : Type u) (_ : Field L) (q : K ⊗[k] Y.p.obj S.point →+* L),
      S.coordinates.IsCharacteristic α q (fun l => q (algebraMap k _ (c' l))) ∧
        ∀ l, q (1 ⊗ₜ S.coordinates.coord l) = 0 := by
  have := S.smooth
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  have : IsNoetherianRing (K ⊗[k] Y.p.obj S.point) := Algebra.FiniteType.isNoetherianRing K _
  let _ : Algebra ℚ K := Algebra.compHom K (algebraMap ℚ k)
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  have := isScalarTower_coefficients (k := k) (D := differentialOperators k (Y.p.obj S.point))
    (K := K) (M := M)
  let W := S.weightedCoordinates hc
  have h1 : ⨆ i, LinearMap.range ((W.withCoefficients K).toEnd M i) ≠ ⊤ := fun h1 =>
    h (Koszul.exactAt_zero _ fun x => by
      obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 (h1 ▸ Submodule.mem_top)
      choose b hb using hf
      refine ⟨b, (Finset.sum_congr rfl fun i _ => ?_).trans
        ((Finsupp.sum_fintype f (fun _ y => y) fun _ => rfl).symm.trans hfx)⟩
      exact (W.withCoefficients_operator_smul i (b i)).symm.trans (hb i))
  obtain ⟨P, hP, hP'⟩ := exists_mem_characteristicPrimes
    (W.iSup_eigenspace_withCoefficients S.scale_pos.ne' hE) h1
    (W' := (S.weightedCoordinates hc').withCoefficients K) rfl rfl
  by_contra! h0
  refine DifferentialFrame.forall_characteristicPrimes_iff (Q := fun P => ¬ ∀ i,
    ((S.weightedCoordinates hc').withCoefficients K).symbol i ∈ P.asIdeal ∧
      ((S.weightedCoordinates hc').withCoefficients K).partnerSymbol i ∈ P.asIdeal).2
        (fun L _ q η hη h2 => ?_) P hP hP'
  have h3 (l : Fin n) : η l = q (algebraMap k _ (c' l)) ∧ q (1 ⊗ₜ S.coordinates.coord l) = 0 := by
    have h4 := (symbol_mem_iff hc' q η l).1 (h2 l).1
    have h5 := (partnerSymbol_mem_iff hc' q η l).1 (h2 l).2
    split_ifs at h4 h5 with hl
    · exact ⟨h4, h5⟩
    · rw [hc' l (by omega), map_zero, map_zero]
      exact ⟨h5, h4⟩
  obtain rfl : η = fun l => q (algebraMap k _ (c' l)) := funext fun l => (h3 l).1
  obtain ⟨l, hl⟩ := h0 L _ q hη
  exact hl (h3 l).2

end DerivedGeometry.ClassicalPrestack.SliceChart

end
