import Canon.Lemmas.MainEquivalence.DeepBundles.SplitTower

/-!
# Towers of open parts that begin with the bundles of given degrees

Let the bounds for the degrees of the fundamental representations be deep.  The bundles with these
bounds are an open part of the stack of bundles on a curve.  From there one reaches the whole stack
in countably many steps, each of which adds the zero sections of contracting charts.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_tower`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicSet CurveField DerivedGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open PositiveGradedBialgebra SatakeTheory.Parabolic
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include R hψ hδ

/-- **The bundles with given bounds for their degrees** begin a tower of open parts, if the bounds
are deep. -/
theorem _root_.HopfAlgebra.CellDatum.exists_forall_tower :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      ∃ U : ℕ → ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))),
        (∀ e, U 0 e ↔ ∀ i, (restriction C e).family.LineDegreeLE (V i).c δ (genus k F) (θ i)) ∧
        (∀ m, (bunStack X _).IsOpenPart (U m)) ∧
        (∀ m, ∃ r, (bunStack X _).IsSplitStep r (U m) (U (m + 1))) ∧
        ∀ e, Algebra.FiniteType k e.algebra → ∃ m, U m e := by
  classical
  have hH := R.isReductive b
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₀
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₁
  have hδ₀ : 0 < δ := Int.natCast_pos.1 (hδ ▸ (poleDivisor_spec hψ.transcendental).2.2)
  obtain ⟨r, κ, χ, hκ, hκχ, hχ₀, hχ₁, hχ⟩ := CellDatum.exists_characters (D := D) R
  choose l hl using exists_leviCoweight b
  choose N₁ h₁ using fun J ↦
    CellDatum.exists_isSplitStep R V hψ hδ (hl J).1 (hl J).2 hκ hκχ (C := C)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range N₁
  obtain ⟨N₂, h₂⟩ := DeepSequence.exists_forall_not_part_iff V hκ hH hψ hδ hκχ (C := C)
  obtain ⟨N₃, h₃⟩ := DeepSequence.exists_forall_exists_part V hκ hH hψ hδ hκχ (C := C)
  obtain ⟨N₄, h₄⟩ := CellDatum.exists_forall_lineDegreeLE_iff (C := C.toTwoChartCurve) hψ hδ V
  obtain ⟨q, -⟩ := CellDatum.exists_deepSequence V hδ₀ hχ hχ₀ hχ₁ (max M (max N₂ (max N₃ N₄)))
  have hq {N : ℚ} (hN : N ≤ max M (max N₂ (max N₃ N₄))) (m) (hm : m ∈ q.S) (i) :=
    hN.trans (q.deep m hm i)
  refine ⟨max q.limit N₄, fun θ hθ ↦ ?_⟩
  let S := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  let W : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :=
    fun e ↦ ∀ i, (restriction C e).family.LineDegreeLE (V i).c δ (genus k F) (θ i)
  let P (m : ℕ) := q.part V κ δ (genus k F) C m
  let U (m : ℕ) := S.unionPart fun b : Bool ↦ bif b then W else P m
  have hW : S.IsOpenPart W := ClassicalPrestack.isOpenPart_iInf fun i ↦
    isOpenPart_cohomologyLE (V i).isComatrix _ _ C
  have hP (m) : S.IsOpenPart (P m) := q.isOpenPart_part V hκ m
  have hU (m) : S.IsOpenPart (U m) := ClassicalPrestack.isOpenPart_unionPart fun
    | true => hW
    | false => hP m
  have hUm {m} {e} (he : IsField (BunPoint.algebra e)) : U m e ↔ W e ∨ P m e := by
    refine ⟨fun h ↦ ?_, fun h y f _ ↦ h.elim (fun h ↦ ⟨true, hW.of_hom f h⟩)
      fun h ↦ ⟨false, (hP m).of_hom f h⟩⟩
    obtain ⟨_ | _, h⟩ := h e (𝟙 e) he
    exacts [.inr h, .inl h]
  have ht {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (he : Function.Bijective (algebraMap k e.algebra)) : ∃ t : b.support → ℤ, ∀ ζ : b.support → ℤ,
        (∀ i, N₄ ≤ ∑ j, CellDatum.weightMatrix V i j * ζ j) →
          ((∀ i, (restriction C e).family.LineDegreeLE (V i).c δ (genus k F) (ζ i)) ↔ t ≤ ζ) ∧
          (t ≤ ζ → ∀ i, ((restriction C e).family.LineDegreeLE (V i).c δ (genus k F) (ζ i - 1) ↔
            t i ≤ ζ i - 1)) := by
    obtain ⟨T, s, β, hβ, hred, hT⟩ := CellDatum.exists_reducedForm hH V C hψ he
    refine ⟨fun i ↦ β.degree ((V i).weight 0), fun ζ hζ ↦ ?_⟩
    obtain ⟨h, h'⟩ := h₄ ζ hζ T s β hβ hred
    exact ⟨(forall_congr' fun i ↦ (hT (V i).isComatrix _ _).symm).trans h,
      fun h i ↦ (hT (V i).isComatrix _ _).symm.trans (h' h i)⟩
  have htriv {U U' : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
      (hle : U ≤ U') (h : ∀ e, Function.Bijective (algebraMap k e.algebra) → U' e → U e) :
      S.IsSplitStep 0 U U' :=
    ⟨hle, ∅, by simp, fun e he h₁ h₂ ↦ absurd (h e he h₁) h₂, by simp⟩
  have hk {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (he : Function.Bijective (algebraMap k e.algebra)) : IsField e.algebra :=
    (RingEquiv.ofBijective _ he).symm.toMulEquiv.isField (Field.toIsField k)
  refine ⟨fun m ↦ m.casesOn W U, fun _ ↦ .rfl, fun | 0 => hW | m + 1 => hU m, ?_, fun e he ↦ ?_⟩
  · rintro (_ | m)
    · refine ⟨0, htriv (fun e h y f _ ↦ ⟨true, hW.of_hom f h⟩) fun e he h ↦ ?_⟩
      obtain h | h := (hUm (hk he)).1 h
      · exact h
      · obtain ⟨l, -, hl, -⟩ := (q.part_iff V hκ (hk he)).1 h
        exact absurd hl (Nat.not_lt_zero l)
    have hle : U m ≤ U (m + 1) := fun e h y f hy ↦ by
      obtain ⟨_ | _, h⟩ := h y f hy
      exacts [⟨false, q.part_le_succ V m y h⟩, ⟨true, h⟩]
    by_cases hm : m ∈ q.S ∧ ¬ q.θ m ≤ θ
    · obtain ⟨r', hr'⟩ := CellDatum.exists_isBoundedPart_degreePart (X := X) (C := C) (b := b) R hψ
        hH (l (q.J m)) (S := D.degreeSet V χ (genus k F) (q.J m) (q.θ m) (q.d m))
          ((CellDatum.finite_degrees V hχ (genus k F) (q.θ m) (q.d m)).subset
            fun μ hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.2⟩)
      have hd {e} (h : D.HasDegreesLE V κ δ (genus k F) (q.θ m) (q.d m) (restriction C e).family) :
          P (m + 1) e := fun y f _ ↦ ⟨⟨m, hm.1, m.lt_succ_self⟩,
            (CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _).of_hom f h⟩
      refine ⟨r', h₁ (q.J m) (q.θ m) (q.d m) (fun i ↦ (hM ⟨_, rfl⟩).trans (hq (by simp) m hm.1 i))
        hr' (hU m) hle (fun e h y f _ ↦ ⟨false, (hP _).of_hom f (hd h)⟩) fun e he h ↦ ?_⟩
      have h₅ := h₂ { q with deep := hq (by simp) } hm.1 he
      change ¬ U m e ↔ _
      rw [hUm (hk he)]
      replace h := (hUm (hk he)).1 h
      refine ⟨fun h' ↦ (h₅ (h.resolve_left fun h ↦ h' (.inl h))).1 fun h ↦ h' (.inr h),
        fun h' ↦ not_or.2 ⟨fun h₆ ↦ hm.2 ?_, (h₅ (hd h'.1)).2 h'⟩⟩
      obtain ⟨t, ht⟩ := ht he
      have h₇ := ht _ (hq (by simp) m hm.1)
      have h₈ := h₇.1.1 h'.1.weight_le
      refine q.le_of_deep m hm.1 t h₈ (fun j hj ↦ ?_) θ ((ht θ fun i ↦
        (le_max_right _ _).trans (hθ i)).1.1 h₆) fun i ↦ (le_max_left _ _).trans (hθ i)
      have h₉ := mt (h₇.2 h₈ j).2 (h'.2 j hj)
      have : t j ≤ q.θ m j := h₈ j
      omega
    · refine ⟨0, htriv hle fun e he h ↦ ?_⟩
      refine (hUm (hk he)).2 (((hUm (hk he)).1 h).elim .inl fun h ↦ ?_)
      obtain ⟨i, hi, him, hd⟩ := (q.part_iff V hκ (hk he)).1 h
      obtain him | rfl := Nat.lt_succ_iff_lt_or_eq.1 him
      · exact .inr ((q.part_iff V hκ (hk he)).2 ⟨i, hi, him, hd⟩)
      obtain ⟨t, ht⟩ := ht he
      exact .inl ((ht θ fun i ↦ (le_max_right _ _).trans (hθ i)).1.2
        (((ht _ (hq (by simp) i hi)).1.1 hd.weight_le).trans (not_not.1 fun h ↦ hm ⟨hi, h⟩)))
  · obtain ⟨m, hm⟩ := h₃ { q with deep := hq (by simp) } e he
    exact ⟨m + 1, fun y f _ ↦ ⟨false, (hP m).of_hom f hm⟩⟩

end MainEquivalence

end
