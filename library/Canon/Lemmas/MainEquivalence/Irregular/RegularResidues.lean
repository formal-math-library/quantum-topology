import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Irregular.OtherPoints
import Canon.Lemmas.MainEquivalence.Irregular.RegularValues
import Canon.Lemmas.MainEquivalence.Regular.ResiduePower
import Canon.MainEquivalence.FramedLoops

/-!
# Covectors with a simple pole and a regular nilpotent residue

Let a covector of the stack of bundles be nilpotent at all points of the curve.  If at one point, in
a frame on the punctured disc, it has a simple pole whose residue is regular nilpotent, then it is
regular at some point of the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_isRegularAt_of_residue`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsStatement MonoidalCategory Opposite
  TensorProduct
open scoped LaurentSeries PowerSeries

/-- The vectors of a triangular frame at the negatives of simple roots are root vectors. -/
theorem HopfAlgebra.TriangularFrame.exists_smul_rootTangent_eq {k H ι Λ Y : Type u} [Field k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Y]
    [Finite ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base} (F : TriangularFrame D.torus b)
    {F₀ : RootDecomposition D.torus D.P} (hF : D.root = F₀.rootCurve) (i : b.support) :
    ∃ c : k, c • (D.isRootHom (D.P.reflectionPerm i i)).rootTangent k = toTangent (F.f i) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F₀.mem_span_rootVec
    (i := D.P.reflectionPerm i i) fun l ↦ by simpa using F.lie_torus_f l i)
  exact ⟨c, by rw [← D.toTangent_rootVec hF, ← map_smul, hc]⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : IsReductive k H) {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ]
  [AddCommGroup Y] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {b b' : D.P.Base}
  {L : Type u} [Field L] [Algebra k L]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The linear form of a covector is linear over the parameters. -/
theorem loopForm_smul {E : BunPoint X (hopfGroup k H)} (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (a : E.algebra)
    (v : tangentSpace k H E.algebra⸨X⸩) :
    loopForm r ξ ((HahnSeries.C a : E.algebra⸨X⸩) • v) = a * loopForm r ξ v :=
  (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).loopForm_smul ξ a v

include hG in
/-- A covector that is nilpotent at a point is zero there if the group is a torus. -/
theorem IsNilpotentAt.isRegularAt_of_isEmpty [IsEmpty ι] (h : IsNilpotentAt ht ξ)
    (r : DiscFrame ht ⟨.of k L, T⟩) : IsRegularAt D b' ht ξ := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue (D := D) hV (loopForm_smul r ξ)
    (loopForm_integral r ξ)
  let w := tangentBaseChange (constantAlgHom k L) v
  have hw (u) : loopForm r ξ (pole u) = Matrix.trace (V.tangentMat w * V.tangentMat u) := by
    rw [hv, V.tangentMat_pole]
    exact LaurentSeries.coeff_neg_one_trace_mul _ _
  obtain ⟨m, hm⟩ := h.isNilpotent hG hV hw
  obtain ⟨c, a, hca⟩ := D.exists_bigCellTangent_eq w
  rw [← hca, V.tangentMat_bigCellTangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.diagonal_pow, Matrix.diagonal_eq_zero] at hm
  have h0 : V.tangentMat w = 0 := by
    rw [← hca, V.tangentMat_bigCellTangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Matrix.diagonal_eq_zero]
    exact funext fun i ↦ IsReduced.eq_zero _ ⟨m, congrFun hm i⟩
  exact ⟨r, fun u _ ↦ by rw [hw, h0, zero_mul, Matrix.trace_zero], fun i ↦ isEmptyElim i⟩

variable [IsAlgClosed L] [Module.Free ℤ Λ] [D.P.IsReduced] {F₀ : RootDecomposition D.torus D.P}
  (hF : D.root = F₀.rootCurve) (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)

include hG hF hb hb' in
/-- **Covectors with a simple pole and a regular nilpotent residue** in another frame are regular at
some point of the curve, if they are nilpotent everywhere. -/
theorem exists_isRegularAt_of_residue {F : TriangularFrame D.torus b'}
    (hξ : ∀ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s), IsNilpotentAt hs ξ)
    (r : DiscFrame ht ⟨.of k L, T⟩) (h : LoopGroup k H L)
    (h0 : ∀ (v : PointDerivation k H) s, 0 < s ∨ toTangent v ∈ D.borelTangent b' k →
      loopForm r ξ (tangentAdjoint h (loopVector L v s)) = 0)
    (h1 : ∀ i, loopForm r ξ (tangentAdjoint h (loopVector L (F.f i) 0)) ≠ 0) :
    ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s),
        IsRegularAt D b' hs ξ := by
  obtain hι | hι := isEmpty_or_nonempty ι
  · exact ⟨x, t, ht, (hξ x t ht).isRegularAt_of_isEmpty hG r⟩
  obtain ⟨T'⟩ := F₀.nonempty_regularityTest b
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue (D := D) T'.adjoin_eq_top (loopForm_smul r ξ)
    (loopForm_integral r ξ)
  have hpow : T'.rep.tangentMat (integral v) ^ T'.exponent ≠ 0 := by
    refine T'.pow_ne_zero_of_residue hG hb' h (fun w s hw ↦ ?_) fun i hi h2 ↦ ?_
    · exact (hv _).symm.trans (h0 (PointDerivation.mk (w : H →ₗ[k] k) w.2) s hw)
    · let := D.P.indexNeg
      have hi' : b'.height (-i) = 1 := by
        rw [b'.height_reflectionPerm_self, RootPairing.Base.height_eq_neg hb', hi, neg_neg]
      obtain ⟨c, hc⟩ := F.exists_smul_rootTangent_eq hF ⟨_, b'.mem_support_of_height_eq_one hi'⟩
      have hii : D.P.reflectionPerm (-i) (-i) = i := neg_neg i
      have hL : algebraMap k L⸨X⸩ c = HahnSeries.C (algebraMap k L c) := by
        rw [← HahnSeries.ofPowerSeries_C (Γ := ℤ), ← PowerSeries.algebraMap_apply]
        exact ((LaurentSeries.ofPowerSeriesAlgHom k L).commutes c).symm
      refine h1 ⟨_, b'.mem_support_of_height_eq_one hi'⟩ ?_
      rw [loopVector, ← hc, hii, tangentBaseChange_smul, Algebra.ofId_apply, hL, Int.natCast_zero,
        ← HahnSeries.C_apply, map_one, one_smul, map_smul, loopForm_smul r ξ, hv, h2, mul_zero]
  obtain ⟨y, s, hs, r', v', hv', hm⟩ := exists_pow_ne_zero hG T'.adjoin_eq_top hv hpow
  exact ⟨y, s, hs, (hξ y s hs).isRegularAt hG hF hb' hb T' hv' hm⟩

end SatakeTheory.MainEquivalence

end
