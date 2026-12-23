import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSectionChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriChart

/-!
# A field of jets on a chart moving the translation over a cell

Polynomial matrices on an affine space whose values are those of jets come from a map of the
algebra of jets, as the entries and the inverse determinant generate it and polynomials are
determined by their values. So on the chart of `t^l` there is a polynomial field of jets which at
each point of a coordinate subspace of translates `h t^l` is the jet of such an `h`: that of the
coordinates projected to the subspace.

## Main results

* `SatakeTheory.exists_algHom_jetPoint`: the map of algebras.
* `SatakeTheory.exists_jetField`: the field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement MvPolynomial
  LanglandsStatement.MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- A polynomial without zeros over an algebraically closed field is a unit. -/
theorem isUnit_of_forall_eval_ne_zero {σ : Type*} [Finite σ] {f : MvPolynomial σ k}
    (h : ∀ y, eval y f ≠ 0) : IsUnit f := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical
    (K := k)]
  have hempty : zeroLocus k (Ideal.span {f}) = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    h y ((congrFun (aeval_eq_eval y) f).symm.trans (hy f (Ideal.subset_span rfl)))
  rw [hempty, vanishingIdeal_empty]

/-- **Polynomial matrices with the values of jets are those of a map of algebras.** -/
theorem exists_algHom_jetPoint {σ : Type*} [Finite σ] {M : ℕ}
    (C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M) (MvPolynomial σ k))
    (η : (σ → k) → ArcGroup k H k)
    (hC : ∀ y j, (C j).map (eval y) = (ρ.jetMatrix j M).map (ArcGroup.jetPoint (η y) (2 * M))) :
    ∃ ψ : JetAlgebra k H (2 * M) →ₐ[k] MvPolynomial σ k,
      ∀ y, (aeval y).comp ψ = ArcGroup.jetPoint (η y) (2 * M) := by
  let E : MvPolynomial σ k →ₐ[k] (σ → k) → k := AlgHom.pi fun y => aeval y
  let Θ : JetAlgebra k H (2 * M) →ₐ[k] (σ → k) → k :=
    AlgHom.pi fun y => ArcGroup.jetPoint (η y) (2 * M)
  have hE : Function.Injective E := fun p q h => funext fun y => by
    simpa [E, aeval_eq_eval] using congrFun h y
  have hentry : ∀ j p q, Θ (ρ.jetMatrix j M p q) = E (C j p q) := fun j p q => funext fun y => by
    have h := congrFun (congrFun (hC y j) p) q
    simpa [E, Θ, aeval_eq_eval] using h.symm
  have hmem : ∀ x, Θ x ∈ E.range := fun x => by
    suffices LanglandsSatake.jetEntries ρ M ≤ E.range.comap Θ from
      this ((LanglandsSatake.jetEntries_eq_top ρ M).ge (Algebra.mem_top (x := x)))
    refine Algebra.adjoin_le (Set.iUnion_subset fun j => ?_)
    rintro _ (⟨p, rfl⟩ | rfl)
    · exact ⟨C j p.1 p.2, (hentry j p.1 p.2).symm⟩
    · have hdet : Θ (ρ.jetMatrix j M).det = E (C j).det := by
        rw [AlgHom.map_det, AlgHom.map_det]
        exact congrArg Matrix.det (Matrix.ext fun p q => hentry j p q)
      have hu := LanglandsSatake.isUnit_det_jetMatrix ρ M j
      obtain ⟨v, hv⟩ : IsUnit (C j).det := by
        refine isUnit_of_forall_eval_ne_zero fun y h0 => ?_
        have e : Θ (ρ.jetMatrix j M).det y ≠ 0 := ((hu.map Θ).map (Pi.evalRingHom _ y)).ne_zero
        rw [hdet] at e
        exact e (by simpa [E, aeval_eq_eval] using h0)
      refine ⟨(v⁻¹ : (MvPolynomial σ k)ˣ), ?_⟩
      refine (hu.map Θ).mul_left_cancel ?_
      show _ * E _ = _ * Θ _
      rw [← map_mul Θ, Ring.mul_inverse_cancel _ hu, map_one, hdet, ← hv, ← map_mul, Units.mul_inv,
        map_one]
  refine ⟨(AlgEquiv.ofInjective E hE).symm.toAlgHom.comp (Θ.codRestrict E.range hmem), fun y => ?_⟩
  refine AlgHom.ext fun x => ?_
  have h := congrArg Subtype.val ((AlgEquiv.ofInjective E hE).apply_symm_apply ⟨Θ x, hmem x⟩)
  exact congrFun h y

variable [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ} {P : BorelTorus k H X} (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {l : X →+ ℤ}
  {N : ℕ}

/-- The coordinates of a point of the chart are unique. -/
theorem cellChartPoint_injective : Function.Injective (cellChartPoint N Fw l) := fun y y' h => by
  funext v
  by_contra hne
  have h₁ := cellChartPoint_mem_basicOpen_iff Fw l N y (MvPolynomial.X v - MvPolynomial.C (y v))
  have h₂ := cellChartPoint_mem_basicOpen_iff Fw l N y' (MvPolynomial.X v - MvPolynomial.C (y v))
  rw [← h, h₁] at h₂
  simp [sub_eq_zero, Ne.symm hne] at h₂

omit [CharZero k] in
/-- A point of the chart is closed, as it is rational. -/
theorem isClosed_cellChartPoint (y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k) :
    IsClosed ({cellChartPoint N Fw l y} : Set (ρ.latticeAmbient N k).left) := by
  have := ρ.smooth_latticeAmbient N k
  rw [cellChartPoint, ← ρ.aeval_closedPoint]
  let q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ ρ.latticeAmbient N k :=
    Over.homMk (Spec.map (CommRingCat.ofHom
      (aeval (R := k) (y ∘ cellVariables Fw l N)).toRingHom) ≫
        ρ.frameChart N k (cellColumns_injective Fw l N) (cellFrame Fw N)) ?_
  · exact LanglandsSatake.closedPoint_mem_closedPoints q
  rw [Category.assoc, frameChart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun r => Spec.map (CommRingCat.ofHom r))
    (aeval (R := k) (y ∘ cellVariables Fw l N)).comp_algebraMap

variable {σ : Type*}
  (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k)
  (T : Set σ)

/-- **The field of jets**: at each point of a coordinate subspace of translates `h t^l` it is the
jet of such an `h`. -/
theorem exists_jetField (hb : ρ.IsBounded N (P.loopPoint l))
    (hloop : ∀ z ∈ coordinateLocus Fw l N φ T, IsClosed ({z} : Set (ρ.latticeAmbient N k).left) →
      ∃ h : ArcGroup k H k,
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops ∧
        (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops ∧
        z = ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l)) :
    ∃ ψ : JetAlgebra k H (2 * N) →ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k,
      ∀ y, cellChartPoint N Fw l y ∈ coordinateLocus Fw l N φ T → ∃ h : ArcGroup k H k,
        cellChartPoint N Fw l y =
            ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) ∧
          (aeval y).comp ψ = ArcGroup.jetPoint h (2 * N) := by
  classical
  obtain ⟨C, hC⟩ := exists_jetMatrix_polynomial Fw l hb N
  let V := Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j
  let π : MvPolynomial V k →ₐ[k] MvPolynomial V k := (φ.toAlgHom.comp
    (aeval fun i => if i ∈ T then (0 : MvPolynomial σ k) else MvPolynomial.X i)).comp
      φ.symm.toAlgHom
  let proj : (V → k) → V → k := fun y v => eval y (π (MvPolynomial.X v))
  have hπ : ∀ y f, eval y (π f) = eval (proj y) f := fun y f => by
    have h : (aeval y).comp π = aeval (proj y) := algHom_ext fun v => by simp [proj, aeval_eq_eval]
    simpa [aeval_eq_eval] using DFunLike.congr_fun h f
  have hcoord : ∀ y i, eval (proj y) (φ (MvPolynomial.X i)) =
      if i ∈ T then 0 else eval y (φ (MvPolynomial.X i)) := fun y i => by
    rw [← hπ]
    by_cases hi : i ∈ T <;> simp [π, hi]
  have hmem : ∀ y, cellChartPoint N Fw l (proj y) ∈ coordinateLocus Fw l N φ T := fun y =>
    (cellChartPoint_mem_coordinateLocus_iff Fw l N φ T _).2 fun i hi => by rw [hcoord, if_pos hi]
  have hfix : ∀ y, cellChartPoint N Fw l y ∈ coordinateLocus Fw l N φ T → proj y = y :=
      fun y hy => by
    rw [cellChartPoint_mem_coordinateLocus_iff] at hy
    have h : (aeval (proj y)).comp φ.toAlgHom = (aeval y).comp φ.toAlgHom := algHom_ext fun i => by
      by_cases hi : i ∈ T <;> simp [aeval_eq_eval, hcoord, hi, hy]
    funext v
    simpa using DFunLike.congr_fun h (φ.symm (MvPolynomial.X v))
  have harc : ∀ y, ∃ h : ArcGroup k H k, cellChartPoint N Fw l (proj y) =
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) ∧
      ∀ j, ((C j).map π).map (eval y) = (ρ.jetMatrix j N).map (ArcGroup.jetPoint h (2 * N)) := by
    intro y
    obtain ⟨h, hh, hh', hz⟩ := hloop _ (hmem y) (isClosed_cellChartPoint Fw (proj y))
    obtain ⟨y', hy', hjet⟩ := hC h hh hh'
    obtain rfl : proj y = y' := cellChartPoint_injective Fw (hz.trans hy')
    refine ⟨h, hz, fun j => ?_⟩
    rw [← hjet j, Matrix.map_map]
    exact congrArg _ (funext fun f => hπ y f)
  choose η hη₁ hη₂ using harc
  obtain ⟨ψ, hψ⟩ := exists_algHom_jetPoint ρ (fun j => (C j).map π) η fun y j => hη₂ y j
  exact ⟨ψ, fun y hy => ⟨η y, (congrArg (cellChartPoint N Fw l) (hfix y hy).symm).trans (hη₁ y),
    hψ y⟩⟩

end SatakePackage.SatakeTheory

end
