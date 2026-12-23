import Canon.Lemmas.MainEquivalence.Regular.RegularForm
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.MainEquivalence.FrameDifferential

/-!
# Expansions of the linear maps of covectors

In a rational frame a covector of the stack of bundles is a linear map `φ` on the tangent vectors of
the group over the rational functions. Its expansion at a point, in a frame on the disc, is an
integral linear form whose value is the value of the covector at the point.

## Main results

* `HopfAlgebra.exists_coadjointValue_eq`: linear forms are coadjoint vectors.
* `SatakeTheory.MainEquivalence.IsDifferential.exists_linearForm`: the residues of the expansion.
* `SatakeTheory.MainEquivalence.IsDifferential.exists_expansion`: the expansion in a frame on a disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement HopfAlgebra KaehlerDifferential Opposite
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries PowerSeries TensorProduct

namespace HopfAlgebra

/-- Linear forms on the Lie algebra are coadjoint vectors. -/
theorem exists_coadjointValue_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {T : Type*} [CommRing T] [Algebra k T]
    (L : PointDerivation k H →ₗ[k] T) :
    ∃ s : T ⊗[k] Module.Dual k (PointDerivation k H), coadjointValue s = L := by
  let b := Module.finBasis k (PointDerivation k H)
  refine ⟨∑ i, L (b i) ⊗ₜ b.coord i, b.ext fun i => ?_⟩
  simp [coadjointValue, Finsupp.single_apply]

end HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- The linear form of a covector vanishes on power series. -/
theorem loopForm_integral {E : BunPoint X (hopfGroup k H)} (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (v : tangentSpace k H E.algebra⟦X⟧) :
    loopForm r ξ (integral v) = 0 :=
  (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).loopForm_integral ξ v

variable {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {ι : Type*} {Λ Y : Type u} [AddCommGroup Λ] [Fintype ι] [AddCommGroup Y] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] (D : CellDatum k H ι Λ Y)
  {s : RationalFrame X ⟨.of k k, T⟩}
  {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
  {φ₀ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] FunctionField X}

include D

/-- **The residues of the expansion of a covector** are its values on deformations by loops. -/
theorem IsDifferential.exists_linearForm (hG : HopfAlgebra.IsReductive k H)
    (hφ : IsDifferential s ξ φ)
    (hφ₀ : ∀ v, φ₀ v • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = φ v)
    {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k} (hg : IsLoop s r g) :
    ∃ φ' : tangentSpace k H k⸨X⸩ →ₗ[k⸨X⸩] k⸨X⸩,
      (∀ v, φ' (tangentBaseChange (FunctionField.expansion ht) v) =
        FunctionField.expansion ht (φ₀ v)) ∧
      ∀ w, loopForm r ξ (tangentAdjoint g w) = (φ' w).coeff (-1) := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v₀, hv₀⟩ := hG.exists_forall_eq_trace_mul (D := D) hV φ₀
  let φ' : tangentSpace k H k⸨X⸩ →ₗ[k⸨X⸩] k⸨X⸩ := Matrix.traceLinearMap _ k⸨X⸩ k⸨X⸩ ∘ₗ
    LinearMap.mulLeft k⸨X⸩ (V.tangentMat (tangentBaseChange (FunctionField.expansion ht) v₀)) ∘ₗ
      V.tangentMat
  have hφ' (v) : φ' (tangentBaseChange (FunctionField.expansion ht) v) =
      FunctionField.expansion ht (φ₀ v) :=
    (V.trace_tangentBaseChange_mul _ v₀ v).trans (congrArg _ (hv₀ v).symm)
  refine ⟨φ', hφ', fun w => ?_⟩
  have key (a : k⸨X⸩) : loopForm r ξ (tangentAdjoint g (a • w)) = (a * φ' w).coeff (-1) := by
    have hw : w ∈ Submodule.span k⸨X⸩ (Set.range fun v : tangentSpace k H k =>
        tangentBaseChange (Algebra.ofId k k⸨X⸩) v) := by
      rw [D.span_tangentBaseChange]
      exact Submodule.mem_top
    induction hw using Submodule.span_induction generalizing a with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      have hψ : Algebra.ofId k k⸨X⸩ = (FunctionField.expansion ht).comp (Algebra.ofId k _) :=
        Subsingleton.elim _ _
      have hv := hφ hg _ _ (hφ₀ (tangentBaseChange (Algebra.ofId k _) v)) a
      rw [← hφ', tangentBaseChange_comp, ← hψ] at hv
      exact hv
    | zero => simp
    | add w w' _ _ h h' =>
      rw [smul_add, map_add, map_add, h, h', map_add, mul_add, HahnSeries.coeff_add]
    | smul b w _ h => rw [smul_smul, h, map_smul, smul_eq_mul, mul_assoc]
  simpa using key 1

/-- **The expansion of a covector** in a frame on a disc is an integral linear form. Its value at
the point is the value of the covector. -/
theorem IsDifferential.exists_expansion (hG : HopfAlgebra.IsReductive k H)
    (hφ : IsDifferential s ξ φ)
    (hφ₀ : ∀ v, φ₀ v • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = φ v)
    (r : DiscFrame ht ⟨.of k k, T⟩) :
    ∃ (g : LoopGroup k H k) (φ' : tangentSpace k H k⸨X⸩ →ₗ[k⸨X⸩] k⸨X⸩)
      (f : tangentSpace k H k → k⟦X⟧),
      (∀ v, φ' (tangentBaseChange (FunctionField.expansion ht) v) =
        FunctionField.expansion ht (φ₀ v)) ∧
      (∀ v, φ' (tangentAdjoint g (tangentBaseChange (Algebra.ofId k k⸨X⸩) v)) = f v) ∧
      ∀ v : tangentSpace k H k, (f v).constantCoeff = loopForm r ξ (pole v) := by
  obtain ⟨g, hg, -⟩ := existsUnique_isLoop s r
  obtain ⟨φ', hφ', h⟩ := hφ.exists_linearForm D hG hφ₀ hg
  have key (v : tangentSpace k H k) (a : k⸨X⸩) :
      loopForm r ξ (a • tangentBaseChange (Algebra.ofId k k⸨X⸩) v) =
        (a * φ' (tangentAdjoint g⁻¹ (tangentBaseChange (Algebra.ofId k k⸨X⸩) v))).coeff (-1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← h, ← tangentAdjoint_mul_apply, mul_inv_cancel,
      tangentAdjoint_one]
    rfl
  have hint (v : tangentSpace k H k) : ∃ f : k⟦X⟧, LaurentSeries.ofPowerSeriesAlgHom k k f =
      φ' (tangentAdjoint g⁻¹ (tangentBaseChange (Algebra.ofId k k⸨X⸩) v)) := by
    refine LaurentSeries.mem_degreeGE_zero_iff.1 fun m hm => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = -1 - l := ⟨(-1 - m).toNat, by omega⟩
    have h1 := key v (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ l))
    have hl : (-1 : ℤ) = -1 - l + l := by ring
    rw [← integral_smul_ofId, loopForm_integral, HahnSeries.ofPowerSeries_X_pow, hl,
      HahnSeries.coeff_single_mul_add, one_mul] at h1
    exact h1.symm
  choose f hf using hint
  refine ⟨g⁻¹, φ', f, hφ', fun v => (hf v).symm, fun v => ?_⟩
  have h1 := key v (HahnSeries.single (-1) 1)
  have h2 := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := (f v : k⸨X⸩)) (a := 0) (b := -1)
  have h3 : (f v : k⸨X⸩).coeff 0 = (f v).constantCoeff := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (f v) 0
  rw [← hf] at h1
  rw [← h3]
  refine (one_mul _).symm.trans (h2.symm.trans (h1.symm.trans ?_))
  rw [pole, integral, tangentBaseChange_comp]
  congr!

end SatakeTheory.MainEquivalence
