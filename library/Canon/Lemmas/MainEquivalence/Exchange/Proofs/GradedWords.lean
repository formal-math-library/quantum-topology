import Canon.Lemmas.MainEquivalence.Exchange.Proofs.DeepWords
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts

/-!
# Words of graded representations are carried by bundles of deep types

Let `M` be a maximal Levi subgroup and consider words of graded representations of the dual group.
The left adjoint of a Langlands functor of `M` takes the words of their highest parts to
half-twisted crystals.  With more and more factors of one central weight these crystals are carried
by the bundles of deep types.

## Main results

* `MainEquivalence.HighestPart.apply_eq_of_weightSpace_ne_bot`: the weights of highest parts.
* `SatakeTheory.MainEquivalence.eventually_isCarriedOver_mul`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField ClassicalLanglands ClassicalLanglands.BunG Simplicial
open DerivedGeometry DerivedGeometry.Prestack HopfAlgebra HopfAlgebra.BorelTorus LanglandsSpectral
open LanglandsStatement LanglandsTheory LanglandsTheory.BunPicard MonoidalCategory TensorProduct
open SatakeTheory.CoarseFunctor SatakeTheory.Parabolic SatakeTheory.Tori FDComod
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open Filter _root_.MainEquivalence

namespace MainEquivalence

/-- **The weights of highest parts** have the value of the degree. -/
theorem HighestPart.apply_eq_of_weightSpace_ne_bot {k H L Y : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] [AddCommGroup Y] {l : Y →+ ℤ}
    {φ : H →ₐc[k] AddMonoidAlgebra k Y} {j : H →ₐc[k] L} {φ' : L →ₐc[k] AddMonoidAlgebra k Y}
    (hφ : φ'.comp j = φ) (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) j)
    {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory}
    {b : ℤ} (hV : HasWeight (degreeCocharacter k H) b V.obj) {ν : Y}
    (h : weightSpace φ' (D.functor.obj V) ν ≠ ⊥) : l ν = b := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).1 h
  have h₁ := D.hasWeight_functor (ζ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ')
    (by rw [← hφ]; rfl) hV v
  have h₂ := act_weightFunctional_eq _ _ (mem_weightSpace_comp (l := l) hv) b
  rw [act_weightFunctional_eq _ _ h₁, if_pos rfl] at h₂
  by_contra h₃
  exact hv₀ (h₂.trans (if_neg h₃))

/-- **The weights of the highest part** of a tensor product. -/
theorem HighestPart.hasWeightsLE_tensor {k H L Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing L] [HopfAlgebra k L] [AddCommGroup Y] {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}
    {j : H →ₐc[k] L} {φ : L →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ} (D : HighestPart ψ j)
    {U U' : (levelRepresentations ψ).FullSubcategory} {u u' : ℤ}
    (h : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) u (D.functor.obj U).toComod)
    (h' : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) u'
      (D.functor.obj U').toComod) :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (u + u')
      (D.functor.obj (U ⊗ U')).toComod := by
  refine hasWeightsLE_comp_iff.2 fun ν hν ↦ (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  have e := Functor.Monoidal.μIso D.functor U U'
  have h₁ := SatakeCategory.map_mem_weightSpace φ e.inv hv
  by_contra hv₀
  have h₂ : weightSpace φ (FDComod.tensorObj (D.functor.obj U) (D.functor.obj U')) ν ≠ ⊥ := fun h₂ ↦
    hv₀ ((linearEquivOfIso e).symm.map_eq_zero_iff.1 ((Submodule.eq_bot_iff _).1 h₂ _ h₁))
  obtain ⟨χ, χ', h₃, h₄, rfl⟩ := SatakeCategory.exists_add_eq_of_weightSpace_tensorObj _ h₂
  have h₅ := not_lt.1 fun h₅ ↦ h₃ (hasWeightsLE_comp_iff.1 h χ h₅)
  have h₆ := not_lt.1 fun h₆ ↦ h₄ (hasWeightsLE_comp_iff.1 h' χ' h₆)
  rw [map_add] at hν
  omega

/-- **Bounds for the weights** of a representation, the values at one element if they are equal. -/
theorem exists_forall_hasWeightsLE {k L Λ : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    [AddCommGroup Λ] {φ : L →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ Λ)} (V : FDComod.{u, u} k L)
    {y₀ : Λ} (hy₀ : y₀ ≠ -y₀) {b : ℤ} (hV : ∀ ν, weightSpace φ V ν ≠ ⊥ → ν y₀ = b) :
    ∃ u : Λ → ℤ, u y₀ = b ∧ u (-y₀) = -b ∧ ∀ y, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp φ) (u y) V.toComod := by
  have key (y : Λ) : ∃ u, (y = y₀ → u = b) ∧ (y = -y₀ → u = -b) ∧ HasWeightsLE
      ((AddMonoidAlgebra.mapDomainBialgHom k (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp φ) u
        V.toComod := by
    obtain rfl | h₁ := eq_or_ne y y₀
    · refine ⟨b, fun _ ↦ rfl, fun h ↦ absurd h hy₀, hasWeightsLE_comp_iff.2 fun ν hν ↦ ?_⟩
      exact by_contra fun h ↦ hν.ne' (hV ν h)
    · obtain rfl | h₂ := eq_or_ne y (-y₀)
      · refine ⟨-b, fun h ↦ absurd h h₁, fun _ ↦ rfl, hasWeightsLE_comp_iff.2 fun ν hν ↦ ?_⟩
        refine by_contra fun h ↦ hν.ne' ?_
        exact (map_neg ν y₀).trans (congrArg _ (hV ν h))
      · obtain ⟨N, hN⟩ := ((finite_setOf_weightSpace_ne_bot φ V).image fun ν ↦ ν y).bddAbove
        refine ⟨N, fun h ↦ absurd h h₁, fun h ↦ absurd h h₂, hasWeightsLE_comp_iff.2 fun ν hν ↦ ?_⟩
        exact by_contra fun h ↦ hν.not_ge (hN ⟨ν, h, rfl⟩)
  choose u h₁ h₂ h₃ using key
  exact ⟨u, h₁ _ rfl, h₂ _ rfl, h₃⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {q : Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {j₀ : b.support} (hμ₀ : μ (D.P.root j₀) < 0)
  (hμ : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0)
  (hH : IsReductive k H) {P : BorelTorus k H Λ}
  (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  -- the Levi subgroup and its Langlands functor
  [Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom)]
  [ConnectedSpace (PrimeSpectrum (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom))]
  {P' : Pinning k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom) Λ}
  (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
  (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
  {B : Type u} [CommRing B] [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)]
  (hB : IsReductive k B) {Pd' : Pinning k B (Module.Dual ℤ Λ)} (hdual' : P'.IsDual Pd')
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {L' : StackLine
    (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom)))}
  (hL' : IsDetLine L')
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction D.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus ηM S')
  {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
  (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
  {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ HoHalfTwisted L'}
  (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
    (isStableCategory_qcoh (localSystems X BM)) c')

variable (θ : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀) {κ : Fin 0 → H} {χ : Fin 0 → Λ}
  -- highest parts of graded representations of the dual group
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {φ : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ Λ)} {j : Hd →ₐc[k] B}
  (hφ : Pd'.torus.comp j = φ) {l : Module.Dual ℤ Λ →+ ℤ}
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) j) {p s : ℤ} (hp : p ≠ 0)
  (hl : ∀ ν : Module.Dual ℤ Λ, ν (p • (V j₀).weight 0) = s * l ν) {G : _}
  (hG : IsRealisation ηM G)
  -- a word and a sheaf
  {x : point k ⟶ schemeDeRham X} (a : LabelWord x (levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory) {r : ℤ}
  {t : Fin a.length → ℤ} {w : ℕ} (hr : HasWeight (degreeCocharacter k Hd) r a.labels.1.obj)
  (ht : ∀ i, HasWeight (degreeCocharacter k Hd) (t i) (a.labels.2 i).obj)
  (h : r + ∑ i, t i = w * l μ) {M : sheafColours (localSystems X BM)} {d : Module.Dual ℤ Λ} {N : ℕ}
  (hd : ∀ y, d y = q y - N * μ y)
  (hM : IsCarriedOver (ofBorelDegree P'.toBorelTorus {d}) (e'.obj ((ofSheafColours _).obj M)))

include hψ hδ hμ₀ hμ hH hD hb hP' hN' hB hdual' hηM hL' hS' hc₁ hc₂ adj' hφ hp hl hr ht h hd hM

/-- **Words of highest parts** with a label at `x` that grows are carried by bundles of deep
types. -/
theorem eventually_isCarriedOver_labels {m : ℕ} {T : ℕ → (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory}
    (hT : ∀ (n : ℕ) y u, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) u
        (D₀.functor.obj a.labels.1).toComod → HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) ((m + n) * μ y + u)
            (D₀.functor.obj (T n)).toComod) :
    ∀ᶠ n in atTop, IsCarriedOver (θ.levi C δ (genus k F) (N + (w + m + n)) κ χ)
      (e'.obj ((ofSheafColours _).obj (({ a with labels := (T n, a.labels.2) } :
        LabelWord x _).sheaf (D₀.functor ⋙ hG.sheaves) ⊗ M))) := by
  have hy₀ : p • (V j₀).weight 0 ≠ -(p • (V j₀).weight 0) := fun h ↦ by
    have h' := congrArg (D.P.coroot' j₀) h
    rw [map_neg, map_zsmul, self_eq_neg] at h'
    exact mul_ne_zero hp (V j₀).coroot'_pos.ne' h'
  have key {U} {b : ℤ} (hU : HasWeight (degreeCocharacter k Hd) b U.obj) :=
    exists_forall_hasWeightsLE (φ := Pd'.torus) (D₀.functor.obj U) hy₀ (b := s * b)
      fun ν hν ↦ by rw [hl, D₀.apply_eq_of_weightSpace_ne_bot hφ hU hν]
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := key hr
  choose v hv₁ hv₂ hv₃ using fun i ↦ key (ht i)
  have h₁ : s * r + ∑ i, s * t i + m * μ (p • (V j₀).weight 0) =
      (w + m : ℕ) * (p * μ ((V j₀).weight 0)) := by
    rw [← Finset.mul_sum, ← mul_add, h, mul_left_comm, ← hl, map_zsmul, smul_eq_mul]
    push_cast
    ring
  refine eventually_isCarriedOver_word hψ hδ hμ₀ hμ (κ := κ) (χ := χ) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) hH hD hb hP' hN' hB hdual' hηM hL' hS' hc₁ hc₂ adj' θ (R := D₀.functor.obj)
    (E := D₀.functor ⋙ hG.sheaves) (fun U ↦ hG.isRepresentationClass_sheaves _)
    (a := fun n ↦ { a with labels := (T n, a.labels.2) }) (c := fun y ↦ u y + ∑ i, v i y + m * μ y)
    (fun n y ↦ ⟨(m + n) * μ y + u y, fun i ↦ v i y, hT n y _ (hu₃ y), fun i ↦ hv₃ i y, by
      simp only [LinearMap.toAddMonoidHom_coe]; ring⟩) hp ?_ ?_ (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) hd hM
  · rw [hu₁, Finset.sum_congr rfl fun i _ ↦ hv₁ i, h₁]
    rfl
  · rw [hu₂, Finset.sum_congr rfl fun i _ ↦ hv₂ i, Finset.sum_neg_distrib, map_neg, mul_neg,
      ← neg_add, ← neg_add, h₁]
    rfl

/-- **Words with more and more factors** of one central weight are carried by bundles of deep
types. -/
theorem eventually_isCarriedOver_mul
    {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory}
    (hV₀ : ∀ ν, weightSpace Pd'.torus (D₀.functor.obj V₀) ν ≠ ⊥ → ν = μ) {W₀ : ℕ →
      (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory}
    (hW₀ : ∀ n ν, weightSpace Pd'.torus (D₀.functor.obj (W₀ n)) ν ≠ ⊥ → ν = n • μ) :
    ∀ᶠ n in atTop, IsCarriedOver (θ.levi C δ (genus k F) (N + (w + n)) κ χ)
        (e'.obj ((ofSheafColours _).obj (((LabelWord.mul (W₀ n)).obj a).sheaf
          (D₀.functor ⋙ hG.sheaves) ⊗ M))) ∧
      IsCarriedOver (θ.levi C δ (genus k F) (N + (w + n + 1)) κ χ)
        (e'.obj ((ofSheafColours _).obj (((LabelWord.mul V₀).obj
          ((LabelWord.mul (W₀ n)).obj a)).sheaf (D₀.functor ⋙ hG.sheaves) ⊗ M))) := by
  have h₀ (n : ℕ) (y : Λ) : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) (n * μ y)
        (D₀.functor.obj (W₀ n)).toComod := by
    refine hasWeightsLE_comp_iff.2 fun ν hν ↦ by_contra fun h ↦ hν.ne' ?_
    rw [hW₀ n ν h]
    exact nsmul_eq_mul n (μ y)
  have h₁ (y : Λ) : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) (μ y)
        (D₀.functor.obj V₀).toComod := by
    refine hasWeightsLE_comp_iff.2 fun ν hν ↦ by_contra fun h ↦ hν.ne' ?_
    rw [hV₀ ν h]
    rfl
  have key (m : ℕ) (T : ℕ → _) := eventually_isCarriedOver_labels (κ := κ) (χ := χ) hψ hδ hμ₀ hμ hH
    hD hb hP' hN' hB hdual' hηM hL' hS' hc₁ hc₂ adj' θ hφ D₀ hp hl hG a hr ht h hd hM
    (m := m) (T := T)
  refine (key 0 (fun n ↦ W₀ n ⊗ a.labels.1) fun n y u hu ↦ ?_).and
    ((key 1 (fun n ↦ V₀ ⊗ W₀ n ⊗ a.labels.1) fun n y u hu ↦ ?_).mono fun n hn ↦ ?_)
  · rw [Nat.cast_zero, zero_add]
    exact D₀.hasWeightsLE_tensor (h₀ n y) hu
  · rw [Nat.cast_one, add_mul, one_mul, add_assoc]
    exact D₀.hasWeightsLE_tensor (h₁ y) (D₀.hasWeightsLE_tensor (h₀ n y) hu)
  · rw [add_right_comm w]
    exact hn

end SatakeTheory.MainEquivalence

end
