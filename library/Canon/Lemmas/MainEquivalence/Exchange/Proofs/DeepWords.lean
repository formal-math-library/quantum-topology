import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DeepCarriers
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedWords
import Canon.MainEquivalence.DeepTypes

/-!
# Longer and longer words are carried by bundles of deep types

The left adjoint of a Langlands functor of a maximal Levi subgroup takes the products of a sheaf
with words of labels to half-twisted crystals.  If the words get more and more labels of one weight,
these crystals are carried by the bundles of deep types.

## Main result

* `SatakeTheory.MainEquivalence.eventually_isCarriedOver_word`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField ClassicalLanglands ClassicalLanglands.BunG Simplicial
open DerivedGeometry DerivedGeometry.Prestack HopfAlgebra HopfAlgebra.BorelTorus LanglandsSpectral
open LanglandsStatement LanglandsTheory LanglandsTheory.BunPicard MonoidalCategory TensorProduct
open SatakeTheory.CoarseFunctor SatakeTheory.Parabolic SatakeTheory.Tori
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open Filter _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {q μ : Λ →+ ℤ} {j₀ : b.support} (hμ₀ : μ (D.P.root j₀) < 0)
  (hμ : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
  (hH : IsReductive k H) {P : BorelTorus k H Λ}
  (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  -- the Levi subgroup and its Langlands functor
  [Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction D.torus) μ)]
  [ConnectedSpace (PrimeSpectrum (H ⧸ fixedIdeal (innerAction D.torus) μ))]
  {P' : Pinning k (H ⧸ fixedIdeal (innerAction D.torus) μ) Λ}
  (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
  (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
  {B : Type u} [CommRing B] [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)]
  (hB : IsReductive k B) {Pd' : Pinning k B (Module.Dual ℤ Λ)} (hdual' : P'.IsDual Pd')
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {L' : StackLine (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction D.torus) μ)))}
  (hL' : IsDetLine L')
  {S' : representationFamily X BM ⟶
    (automorphicFamily k (H ⧸ fixedIdeal (innerAction D.torus) μ) X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus ηM S')
  {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
  (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
  {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ HoHalfTwisted L'}
  (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
    (isStableCategory_qcoh (localSystems X BM)) c')

include hψ hδ hμ₀ hμ hκ hκχ hH hD hb hP' hN' hB hdual' hηM hL' hS' hc₁ hc₂ adj' in
/-- **Products with longer and longer words** are carried by bundles of deep types.  The word `a m`
has the weight `w + m`, in units of `μ`. -/
theorem eventually_isCarriedOver_word (θ : CellDatum.DeepTypes V q μ j₀)
    -- words
    {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    {E : 𝒱 ⥤ sheafColours BM} {R : 𝒱 → FDComod.{u, u} k B}
    (hR : ∀ U, IsRepresentationClass ηM (degreeZero (R U)) (toSkeleton (E.obj U)))
    {a : ℕ → LabelWord x 𝒱} {c : Λ → ℤ} (ha : ∀ (m : ℕ) (y : Λ),
      ∃ (u : ℤ) (w : Fin (a m).length → ℤ),
        HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) u (R (a m).labels.1).toComod ∧
        (∀ j, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ y).toAddMonoidHom).comp Pd'.torus) (w j)
            (R ((a m).labels.2 j)).toComod) ∧ u + ∑ j, w j = c y + m * μ y)
    {w : ℕ} {p : ℤ} (hp : p ≠ 0) (hc : c (p • (V j₀).weight 0) = w * (p * μ ((V j₀).weight 0)))
    (hc' : c (-(p • (V j₀).weight 0)) = -(w * (p * μ ((V j₀).weight 0))))
    (hcχ : ∀ i, c (p • χ i) = w * (p * μ (χ i)))
    (hcχ' : ∀ i, c (-(p • χ i)) = -(w * (p * μ (χ i))))
    -- a sheaf
    {M : sheafColours (localSystems X BM)} {d : Module.Dual ℤ Λ} {N : ℕ}
    (hd : ∀ y, d y = q y - N * μ y)
    (hM : IsCarriedOver (ofBorelDegree P'.toBorelTorus {d}) (e'.obj ((ofSheafColours _).obj M))) :
    ∀ᶠ m in atTop, IsCarriedOver (θ.levi C δ (genus k F) (N + (w + m)) κ χ)
      (e'.obj ((ofSheafColours _).obj ((a m).sheaf E ⊗ M))) := by
  obtain ⟨_, _, _, _, Q, -, -, -, _, -⟩ := P.exists_cellDatum hH
  have key := CellDatum.eventually_ofBorelDegree_le V hψ hδ (J := {j₀}) (l := μ) (by simpa)
    (fun j hj ↦ hμ j hj) hκ hκχ hH hD hb hP' hN' (X := X) (C := C) (d := q.toIntLinearMap)
    (g := θ.room) (by simpa using θ.room_self) (by simpa using θ.eventually_le_room)
    θ.eventually_le_sum (c := fun y ↦ c y + N * μ y) (w := N + w) hp (by simp [hc]; ring)
    (by simp [hc']; ring) (fun i ↦ by simp [hcχ]; ring) (fun i ↦ by simp [hcχ']; ring)
  have h₀ : Tendsto (fun m ↦ N + (w + m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Nat.le_add_left m w).trans (Nat.le_add_left _ N)) tendsto_id
  refine (h₀.eventually key).mono fun m h ↦ ?_
  refine (isCarriedOver_word (hD ▸ isReductive_fixed Q μ) hB hdual' hηM hS' hL' hc₁ hc₂ adj' (a m)
    (hR _) (fun j ↦ hR _) ?_ hM).mono (h m (by push_cast; ring))
  rintro d' rfl d' h' y
  obtain ⟨u, w, h₁, h₂, h₃⟩ := ha m y
  have h₄ := h' (Module.Dual.eval ℤ Λ y).toAddMonoidHom u w h₁ h₂
  rw [h₃] at h₄
  have h₅ : q y - N * μ y ≤ d' y + (c y + m * μ y) := (hd y).ge.trans h₄
  change q y ≤ _
  linarith

end SatakeTheory.MainEquivalence

end
