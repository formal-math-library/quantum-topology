import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.DeepCoweights.ProportionalWeights
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.GradedWords
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleParts

/-!
# Words with the multiples of a highest weight are carried by deep bundles

The Langlands functor of a maximal Levi subgroup and the words of highest parts of graded
representations: if a label at a point gets more and more factors of the highest weight of a cell
function, the words go to half-twisted crystals that are carried by the bundles of deep types.

## Main result

* `SatakeTheory.MainEquivalence.eventually_isCarriedOver`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open DerivedGeometry.Prestack FDComod Filter HopfAlgebra LanglandsTheory LanglandsSpectral
open LanglandsStatement MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Parabolic
open SatakeTheory.Tori TensorProduct _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  -- the parabolic subgroup of the dual group
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {x : point k ⟶ schemeDeRham X}
  -- the Levi subgroup of `G`
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  -- the character of `P`
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ} (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
  -- deep types
  {t : ℤ} {I F : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
  {b : C₀.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
    leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
  (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
    μ.toAddMonoidHom j₀)
  -- the Langlands functor of the Levi subgroup
  {L' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))} (hL' : IsDetLine L')
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
  (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
  {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L')}
  (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
    (isStableCategory_qcoh (localSystems X BM)) c')
  {G' : _} (hR' : IsRealisation ηM G')
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  -- representations of highest weights `n μ`
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
  (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)
  {W₀ : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory}
  (hW₀ : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj) [∀ n, Simple (W₀ n).obj]
  (hW₁ : ∀ n, Pd.IsHighestWeight
    ((corestrict (graphHom (.id k Hd) 1).toCoalgHom).obj (W₀ n).obj) (n • μ))
  -- a word
  (a : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory) {b₀ : ℤ} {c₀ : Fin a.length → ℤ} {w : ℕ}
  (ha : HasWeight (degreeCocharacter k Hd) b₀ a.labels.1.obj)
  (ha' : ∀ j, HasWeight (degreeCocharacter k Hd) (c₀ j) (a.labels.2 j).obj)
  (hw : b₀ + ∑ j, c₀ j = w * m)

include hGd hdual hD hηM hdual' hPd' hlr h₀ h hlμ hd hdμ hψ hδ R hj₀ hj₀' hb hL' hS' hc₁ hc₂ adj'
  hV₀ i₀ hW₀ hW₁ ha ha' hw

/-- **Words with the multiples of a highest weight** are carried by the bundles of the Levi subgroup
that have a deep type. -/
theorem eventually_isCarriedOver (N : ℕ) {M : sheafColours (localSystems X BM)}
    (hM : IsCarriedOver (ofBorelDegree (leviPinning hG P hμ).toBorelTorus {startDegree P t - N • μ})
      (e'.obj ((ofSheafColours _).obj M))) : ∀ᶠ n in atTop,
    IsCarriedOver (β.leviPart (X := X) C δ (genus k F) (N + (w + n)) hC₀)
      (e'.obj ((ofSheafColours _).obj (((LabelWord.mul (W₀ n)).obj a).sheaf
        (D₀.functor ⋙ hR'.sheaves) ⊗ M))) ∧
    IsCarriedOver (β.leviPart (X := X) C δ (genus k F) (N + (w + n + 1)) hC₀)
      (e'.obj ((ofSheafColours _).obj (((LabelWord.mul V₀).obj ((LabelWord.mul (W₀ n)).obj a)).sheaf
        (D₀.functor ⋙ hR'.sheaves) ⊗ M))) := by
  obtain ⟨P₀, tor, root, lneg, lpos, h1, h2, h3, h4, h5, h6⟩ := C₀
  obtain rfl : tor = P.torus := hC₀
  have := hG.1
  have := hD.connectedSpace
  have hl : Pd.IsDominant l := Pd.toBorelTorus.isDominant_of_forall_simpleRoots hGd fun β hβ ↦ by
    obtain rfl | hβ' := eq_or_ne β α
    exacts [h₀.le, (h β hβ hβ').ge]
  obtain ⟨p, q, hp, hq, hpq⟩ := (V j₀).exists_mul_apply_weight_eq hG hGd hdual hμ hl hlr hlμ R hj₀
    hj₀'
  have hm := D₀.apply_eq_of_iso_characterObj hD hdμ hg hV₀ i₀
  have hχ : Pd'.torus (ι (π d)) = AddMonoidAlgebra.single μ 1 :=
    (DFunLike.congr_fun hPd' d).trans hdμ
  refine eventually_isCarriedOver_mul (D := ⟨P₀, P.torus, root, lneg, lpos, h1, h2, h3, h4, h5, h6⟩)
    (P := R.toBorelTorus P.isMaximalTorus b) (P' := leviPinning hG P hμ) (κ := Fin.elim0)
    (χ := Fin.elim0) (p := p) (s := -q) (d := startDegree P t - N • μ) hψ hδ hj₀
    (fun j hj ↦ hj₀' j j.2 fun h ↦ hj (Subtype.ext h)) hG rfl
    (RootDecomposition.positiveRoots_eq (F := R) (P := R.toBorelTorus P.isMaximalTorus b) rfl)
    (fun _ ↦ rfl) (fun _ ha ↦ (congrArg BorelTorus.radical hb).le (Ideal.mem_map_of_mem _ ha))
    (hD.isReductive hGd) hdual' hηM hL' hS' hc₁ hc₂ adj' β hPd' D₀ hp.ne' (fun ν ↦ ?_) hR' a ha ha'
    (by rw [hw, hm]) (fun y ↦ ?_) hM (fun ν ↦ eq_of_iso_characterObj i₀ hχ) fun n ν hν ↦ ?_
  · rw [map_zsmul, smul_eq_mul, hpq, neg_mul]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul]
    rfl
  · obtain ⟨i⟩ := D₀.nonempty_iso_characterObj hGd hl hD hd hdμ hg (hm ▸ hW₀ n) (hW₁ n)
    refine eq_of_iso_characterObj i ?_ hν
    rw [map_pow, hχ, AddMonoidAlgebra.single_pow, one_pow]

end SatakeTheory.MainEquivalence

end
