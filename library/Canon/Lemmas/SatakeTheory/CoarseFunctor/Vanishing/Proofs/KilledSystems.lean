import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.HeartValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.DualCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CurveCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TorsorSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SystemSheaves

/-!
# Framed sheaves that two colours kill come from local systems

Let `x` be a point of a smooth projective curve and `V` a representation of a reductive group that
generates its functions.  The colours with poles at `x` of the trivial representation and of `V`
have coefficients at `x`.  Suppose that internal homomorphisms to a framed sheaf from a cofibre of
the coefficients outside the gaps of the curve, and from a cofibre of finitely many coefficients of
`V`, are zero.  Then the sections over frames of the sheaf come from a sheaf on the stack of local
systems.

## Main result

* `SatakeTheory.CoarseFunctor.exists_system_of_isZero`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated SSet Simplicial MonoidalCategory HopfAlgebra
  AlgebraicGeometry LaurentSeries DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  ClassicalLanglands.CurveBridge
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)
open scoped PowerSeries TensorProduct

namespace SatakeTheory.CoarseFunctor

attribute [local instance 2000] HahnSeries.instAlgebra
attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  commShiftToColours isTriangulated_toColours commShiftLeftColours isTriangulatedLeftColours
  Hom.monoid Hom.commMonoid smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Framed sheaves that two cofibres of coefficients kill come from local systems.** -/
theorem exists_system_of_isZero
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hE : ExtendsReductionPoints E)
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (hE' : TakesExternalProducts E) {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSmoothProjectiveCurve X.hom] [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left]
    {hX : smoothSeparatedFiniteType k X} {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x₀))]
    {x : (Prestack.algebraPoints X).sections}
    (hx : toPoint _ ≫ curvePoint x = (schemeDeRham k).map x₀)
    -- the crystals of operators with poles at the point
    {W : X.left.Opens} {hW : IsAffineOpen W} {hxW : ratPointImage x₀ ∈ W} {s : Γ(X.left, W)}
    {hs : IsUniformizerAt x₀ (X.left.presheaf.germ W _ hxW s)}
    {D : PoleVectors (pullbackColourMap hm (curvePoint x))}
    (hD : IsSpanning fun j : ℕ => D.coef (0 : ℕ) (j - (0 : ℕ)))
    (hD₀ : ∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
      IsPowerBasis hW (crystalOf E ⟨X, hX⟩ ⋙ hoPull (curvePoint x)) (seriesAt hs) s fun j =>
        pointVector hm e (D.coef 0 j) ≫ (hoPull (curvePoint x)).map
          ((crystalOf E ⟨X, hX⟩).map (extendUnit hW (operatorModule X))))
    (hsteps : ∀ {t} {u : 𝟙_ _ ⟶ (pullbackColourMap hm (curvePoint x)).obj t},
      (pullbackColourMap hm (curvePoint x)).IsUniversalArrowTo u → D.HasSteps u)
    (hfun : ∀ f ∈ regularExpansions hs {ratPointImage x₀}ᶜ, ∃ e : ℕ,
      (∀ i < (-e : ℤ), f.coeff i = 0) ∧ D.HasOperator (fun i j => f.coeff (i - j)) e)
    (hfield : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
      θ * derivative k b ∈ regularExpansions hs {ratPointImage x₀}ᶜ) → ∃ e : ℕ,
        (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧ D.HasOperator (fun i j => j * θ.coeff (i - j + 1)) e)
    -- two charts at the point with étale coordinates
    {C : TwoChartCover X.hom} (hC₀ : ratPointImage x₀ ∈ C.U₀) (hC₁ : ratPointImage x₀ ∈ C.U₁)
    {y₀ : Γ(X.left, C.U₀)} {y₁ : Γ(X.left, C.U₁)}
    (hy₀ : (Polynomial.eval₂RingHom (constants X.hom C.U₀) y₀).Etale)
    (hy₁ : (Polynomial.eval₂RingHom (constants X.hom C.U₁) y₁).Etale)
    {m : ℕ} (hpos : 0 < m) {v : Fin 2 → k⟦X⟧ˣ}
    (hv : ∀ j, HasFractions D (![C.U₀, C.U₁] j) m (v j))
    (hv' : ∀ {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {d : ℕ}
      (c : Fin d → Fin d → H)
      (T : Subalgebra (functionsOver R (regularExpansions hs {ratPointImage x₀}ᶜ)) (R⸨X⸩ ⊗[k] H))
      (j : Fin 2) (N : ℕ), Monotone (fun i => (stageCoeffs c T (m * (N + i))).map
          (rowMap R (seriesRow (PowerSeries.map (algebraMap k R) (v j ^ (N + i) : k⟦X⟧ˣ))))) ∧
        ⨆ i, (stageCoeffs c T (m * (N + i))).map
          (rowMap R (seriesRow (PowerSeries.map (algebraMap k R) (v j ^ (N + i) : k⟦X⟧ˣ)))) =
            chartRows hs C c T j)
    -- the gaps
    {M₁ : ℕ} {I₁ : Finset (Fin 1 × Set.Ico (-M₁ : ℤ) M₁)}
    (hgap : ∀ w : k⸨X⸩, ∃ f ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
      ∀ m ∉ chartDegrees I₁ 0, f.coeff m = w.coeff m)
    (hdual : ∀ l : k⸨X⸩, (∀ m ∉ chartDegrees I₁ 0, l.coeff m = 0) →
      (∀ b ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
        ∀ f ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
          (l * (b * derivative k f)).coeff (-1) = 0) → l = 0)
    -- the sheaves of the representations
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {B : Prestack k}
    {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
    {V : RepresentationVectors (pullbackColourMap hm (frame η)) k H}
    (hb : ∀ (V₀ : FDComod.{u, u} k H) {r : ℕ} (b : Module.Basis (Fin r) k V₀) N, Function.Bijective
      fun (g : (pullbackColourMap hm (frame η)).obj (V.obj V₀) ⟶ N) i =>
        V.vector V₀ (b.coord i) ≫ g)
    (hV : ∀ V₀ : FDComod k H, ∃ V₁, Nonempty (ExactPairing V₀ V₁) ∧
      IsRepresentationClass η (degreeZero V₁) (toSkeleton (V.obj V₀))) (hVc : HasFrameColumns V)
    {d : ℕ} {V₀ : FDComod.{u, u} k H} {β : Module.Basis (Fin d) k V₀} [Nontrivial V₀]
    (hdet : (Matrix.of (V₀.coeff β)).det = 1)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => V₀.coeff β p.1 p.2) = ⊤)
    [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))]
    {K₁ K : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))}
    {A : PolarColours k H (StableHomotopy
      (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))}
    (hA : A = framedPolar (x := x) (frame η) (pointSlice.leftFibrations_points B _)
      (r := tupleEntry (0 : Fin 1)) (z := curvePoint x) rfl (default : Labels.{u} 0) V D)
    (hK₁ : A.IsCofibre (PolarFunctors.unitBasis k H) I₁ K₁) {n : ℕ}
    {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} (hK : A.IsCofibre β I K)
    {N : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))}
    (hN₁ : IsZero ((ihom K₁).obj N)) (hN : IsZero ((ihom K).obj N))
    {Q : (QCoh (ranSpread X B) : SSet.{u + 1}) _⦋0⦌} (hQ : IsSectionsOverFrames x η N (hoObj Q)) :
    ∃ (M : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge ((underlyingPullback (ranEvaluation X B)).app _ Q)
        ((underlyingPullback (prod.fst (localSystems X B) (ranSpace X))).app _ M)),
      ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X B) (edgeHo θ) Z) := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  have : (pullbackColourMap hm (curvePoint x)).IsRightAdjoint := isRightAdjoint_colourPullback hm
    (FramedFamily.isUniversallyLeftAdjointable_curvePoint (x := x) rfl).1
  have hu₀ := (Adjunction.ofIsRightAdjoint
    (pullbackColourMap hm (curvePoint x))).isUniversalArrowTo_unit (𝟙_ _)
  have hst {V₀ : FDComod.{u, u} k H} {d : ℕ} (β : Module.Basis (Fin d) k V₀) : A.HasSteps β :=
    hA ▸ hasSteps_framedPolar (frame η) (pointSlice.leftFibrations_points B _) rfl _ hu₀
      (hsteps hu₀) β (hb V₀ β)
  obtain ⟨R, _, _, f, T, -, hT, hTθ, hpow⟩ := A.exists_torsor hs hμ hgap hdual
    (fun f h => (hfun f h).imp fun e h => ⟨h.1, hA ▸ hasOperator_framedPolar _ _ _ _ _ h.2⟩)
    (fun f h => (hfield f h).imp fun e h => ⟨h.1, hA ▸ hasOperator_framedPolar _ _ _ _ _ h.2⟩) β
    hdet hgen (hst _) (hst β) hK₁ hK (fun N => IsZero ((ihom K₁).obj N) ∧ IsZero ((ihom K).obj N))
    fun _ => Iff.rfl
  obtain ⟨u⟩ := FramedFamily.nonempty_hom_framedBundles x hη
  obtain ⟨V₁, ⟨e⟩, hV₁⟩ := hV V₀
  have hθ (b : ℕ) := nonempty_spreadFunctor_iso (hm := hm) (X := X) (B := B) (J := Labels.{u} b)
    (v := fun _ => toSkeleton (V.obj V₀)) (O := fun _ => V.obj V₀) (fun _ => rfl)
    (l := (List.finRange (b + 1)).map ULift.up) ((List.nodup_finRange _).map ULift.up_injective)
    fun i => List.mem_map.2 ⟨i.1, List.mem_finRange _, rfl⟩
  let θ (b : ℕ) := (hθ b).some
  let φ₀ := Polynomial.aeval (R := k) (A := C.toTwoChartCurve.A₀) y₀
  let φ₁ := Polynomial.aeval (R := k) (A := C.toTwoChartCurve.A₁) y₁
  obtain ⟨F, hF₀, hF₁⟩ := exists_dualFields C.toTwoChartCurve φ₀ φ₁ hy₀ hy₁
  obtain ⟨S, w, φ, f₀, hw, hf₀, hES⟩ := exists_torsorSystem hE hL hx hW hs D hD₀ hη V hVc β
    (mem_bundleClasses_of_isRepresentationClass hη hV₁) θ u hμ hgen hC₀ hC₁ (φ₀ := φ₀) (φ₁ := φ₁)
    hy₀ hy₁ hF₀ hF₁ hT hTθ
  let u' := u ≫ (framedBundles x η).map (FramedFamily.toAll _)
  let N' (n : ℤ) : ObjectProperty.FullSubcategory
      fun N => IsZero ((ihom K₁).obj N) ∧ IsZero ((ihom K).obj N) :=
    ⟨N⟦n⟧, ((isStableUnderShift_isZero_ihom K₁).1 n).1 _ hN₁,
      ((isStableUnderShift_isZero_ihom K).1 n).1 _ hN⟩
  let α (n : ℤ) : R →ₐ[k] End (N⟦n⟧) :=
    { centreAction (f : R →+* CatCenter _) (N' n) with
      commutes' := fun r => by
        change ((f (algebraMap k R r)).app (N' n)).hom = _
        rw [f.commutes]
        rfl }
  let α' (n : ℤ) : R →ₐ[k] End ((hoPull u').obj (N⟦n⟧)) :=
    ((hoPull u').mapEndAlgHom (N⟦n⟧)).comp (α n)
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨P, _, _, hP₁, hP₂, hP⟩ := exists_isTriangulated_systems X hη hL
  refine (hP _).1 ?_
  have := hP₁ (ULift.{u} ℕ)
  have := hP₂ (ULift.{u} ℕ)
  have : Nontrivial V₁ := by
    obtain ⟨b', -⟩ := exists_dualCoefficients β e
    have := β.index_nonempty
    exact b'.repr.toEquiv.nontrivial
  have hz (b : ℕ) := diagonal_tupleEntry (x := x) b
  have hU (j : Fin 2) : ratPointImage x₀ ∈ ![C.U₀, C.U₁] j ∧ IsAffineOpen (![C.U₀, C.U₁] j) := by
    fin_cases j
    exacts [⟨hC₀, C.isAffineOpen₀⟩, ⟨hC₁, C.isAffineOpen₁⟩]
  choose y hy using fun (b : ℕ) (i : Fin (b + 1) → Fin 2) => exists_comp_powerChart_eq
    (U := fun a => ![C.U₀, C.U₁] (i a)) (fun a => (hU (i a)).1) hx (hz b)
  have : NeZero d := ⟨fun h => by subst h; exact not_subsingleton V₀ β.repr.toEquiv.subsingleton⟩
  choose κ₀ hκ₀ using fun n : ℤ => exists_framedValues u (u' := u') rfl hη D V β θ (α n) (α' n)
    (fun _ => rfl) (hQ.shift n) (fun m hm l => hA ▸ hpow m hm l (N' n)) hpos hv (hv' (V₀.coeff β) T)
  refine prop_of_chartValues hH hη hL (adjoin_coeffSpan_of_exactPairing β e hgen) hV₁ θ
    (framedTuple_spreadProj u) (framedTuple_entryValue u)
    (v₀ := fun i => frameVector V (framedPoint u) (β.coord i))
    (isSpanning_frameVector V _ fun Q => hb V₀ β Q) hD hz (fun b t ht => ?_) hy hw hf₀ φ
    (fun α _ h₁ _ h₂ h₃ b _ _ _ h₄ h₅ j => hES α h₁ h₂ h₃ b h₄ h₅ j _ (hy b j)) P
    (fun M' K' g hg => ?_) α' κ₀ fun n b κ hκ A a ha j => hκ₀ n b κ hκ A a ha j _ (hy b j)
  · obtain ⟨U, e, -, a, -, h₂, h₃, h₄⟩ := exists_powerCharts hE hE' (X := ⟨X, hX⟩)
      (V := ![C.U₀, C.U₁]) (fun j => (hU j).2)
      (fun p => (TopologicalSpace.Opens.mem_sup.1 (C.sup_eq_top.ge
        (TopologicalSpace.Opens.mem_top p))).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
      (fun j => (hU j).1) hx (hD₀.elim fun e _ => ⟨e.symm⟩) (hz b) ht
    exact ⟨U, e, a, h₂, h₃, h₄⟩
  · have := (isStableCategory_qcoh ((localSystems X B).prod (ranSpace X))).quasicategory
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    exact (hP M'.as.as).2 ⟨K'.as.as, e, hg⟩

end SatakeTheory.CoarseFunctor

end
