import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.InfinitesimalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AdjointableCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TaylorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorTorsor

/-!
# The local system of a torsor and its forms

Let `x` be a point of a smooth projective curve and `T` a torsor on the complement of `x` that
vector fields preserve.  Then `T` gives a family of local systems on the curve over the spectrum of
the ring of `T`, with a frame at `x`.  Over an affine neighbourhood of `x` the forms on products of
the bundle of a representation with the crystal of differential operators are given by their values
at `x`, the Taylor coefficients of the sections of the bundle.

## Main results

* `SatakeTheory.CoarseFunctor.hasFormValues_of_expansion`: one affine neighbourhood.
* `SatakeTheory.CoarseFunctor.exists_systemForms`: the family of local systems.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat Opposite Simplicial SSet LanglandsStatement LanglandsSpectral SatakeTheory.Tori
  LanglandsSpectral.RankOne HopfAlgebra LaurentSeries RightComodule
open CartesianMonoidalCategory (toUnit)
open ClassicalLanglands (LocalSystemPoint)
open ClassicalLanglands.Picard (TwoChartCover)
open DeRhamCrystal (parameters)
open LanglandsTheory.CrystalPoint (finiteTypePoints openDeRham schemePrestack
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)
open scoped TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The de Rham prestack of an open subset is a subobject. -/
theorem mono_openDeRham {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (U : X.left.Opens) : Mono (openDeRham U) := by
  have := LanglandsTheory.CrystalPoint.mono_schemePoints_openι U
  have : Mono (Hom.points (openDeRham U)) :=
    mono_points_functorDeRham ((Scheme.schemePoints (CommRingCat.of k)).map (openι U))
  exact (ObjectProperty.ι _ ⋙ Over.forget _).mono_of_mono_map this

/-- Vector bundles have duals. -/
theorem exists_exactPairing_of_mem_bundleClasses {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B : Prestack k}
    {O : ColoursQCoh hm B} (hO : toSkeleton O ∈ bundleClasses B) :
    ∃ O' : ColoursQCoh hm B, Nonempty (ExactPairing O O') ∧ toSkeleton O ∈ connectiveClasses B ∧
      toSkeleton O' ∈ connectiveClasses B := by
  obtain ⟨h, o, o', ⟨e⟩, ho, ho'⟩ := hO
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
  exact ⟨o', ⟨@exactPairingCongrLeft _ _ _ _ _ _ e i.symm⟩, h, ho'⟩

attribute [local instance] preadditiveColours linearColours smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [X.left.IsSeparated] [Smooth X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {hX : smoothSeparatedFiniteType k X}

/-- The generator of the operators on an affine open subset, for the crystals of operators with
poles. -/
theorem exists_taylorChart (hE : ExtendsReductionPoints E)
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    {z : point k ⟶ (schemePrestack X).deRham} (hx : toPoint _ ≫ z = (schemeDeRham k).map x₀)
    {W₁ : X.left.Opens} (h₁ : IsAffineOpen W₁) {hx₁ : ratPointImage x₀ ∈ W₁} {s : Γ(X.left, W₁)}
    (hs : IsUniformizerAt x₀ (X.left.presheaf.germ W₁ _ hx₁ s))
    (D : PoleVectors (pullbackColourMap hm z))
    (hD : ∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
      IsPowerBasis h₁ (crystalOf E ⟨X, hX⟩ ⋙ hoPull z) (seriesAt hs) s fun j =>
        pointVector hm e (D.coef 0 j) ≫
          (hoPull z).map ((crystalOf E ⟨X, hX⟩).map (extendUnit h₁ (operatorModule X))))
    {W : X.left.Opens} (hW : IsAffineOpen W) (hxW : ratPointImage x₀ ∈ W) {p : ReductionPoint X}
    (ψ : Γ(X.left, W) ≃+* p.1.obj) {c : parameters p.1.obj ⟶ X}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec)
    (hp : ReductionPoint.reductionInclusion p.1.obj ≫ c = p.2)
    {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {d : U ⟶ (schemePrestack (openOver W)).deRham}
    (hd : (dgPointsMap (d ≫ openDeRham W)).app _ y =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm p)) :
    ∃ (K : StableHomotopy (isStableCategory_qcoh (schemePrestack X).deRham))
      (i : (toColours hm _).obj K ≅ D.obj 0)
      (a : unitObject U ⟶ (hoPull (d ≫ openDeRham W)).obj K),
      (∀ L, Function.Bijective fun v : (hoPull (openDeRham W)).obj K ⟶ L =>
        a ≫ (hoPullComp (f := d) (g := openDeRham W) rfl).inv.app _ ≫ (hoPull d).map v) ∧
      ∀ {q : ReductionPoint X} (m : p ⟶ q) (t : q.1.obj) (N : ℕ)
        (_ : ∀ f, m.1.hom.hom (ψ f) = ∑ j ∈ Finset.range N,
          (hs.expansion (X.left.presheaf.germ W _ hxW f)).coeff j • t ^ j)
        {V : Prestack k} {v : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (_ : IsStronglyInitial v)
        (hv : IsOverResolution v q.1.obj) {g : V ⟶ U} {e : Edge y ((dgPointsMap g).app _ v)}
        (_ : (dgPoints.algebra U).app (op ⦋1⦌) e.edge = (resolvedPoints k).app (op ⦋1⦌)
          (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge)
        (hg : g ≫ d ≫ openDeRham W = toPoint V ≫ z) (τ : End (unitObject V))
        (_ : functionAt hv τ = t), restrictSection hg a = ∑ j ∈ Finset.range N,
          (τ ^ j) ≫ restrictSection (g := toPoint V) rfl (pointVector hm i (D.coef 0 j)) := by
  have hO (Y) : Nonempty ((crystalOf E Y).obj (DModule.structureSheaf Y.obj) ≅
      unitObject (schemePrestack Y.obj).deRham) := by
    obtain ⟨Φ, Λ, hΦ, -, h⟩ := hE
    obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h Y
    exact nonempty_structureSheaf_iso hΦ hs hl e
  obtain ⟨i, hi⟩ := hD
  obtain ⟨a, ha⟩ := exists_taylorArrow hE hL hO (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x₀) hx h₁
    (hx₁ := hx₁) hs (δ := fun j => pointVector hm i (D.coef 0 j)) hi hW hxW ψ hc hp hy hd
  exact ⟨_, i, a, ha⟩

/-- **Forms over an affine neighbourhood** of the point. -/
theorem hasFormValues_of_expansion [Algebra.FiniteType k H]
    -- the crystal of differential operators
    (hE : ExtendsReductionPoints E)
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    {z : point k ⟶ (schemePrestack X).deRham} (hx : toPoint _ ≫ z = (schemeDeRham k).map x₀)
    {W₁ : X.left.Opens} (h₁ : IsAffineOpen W₁) {hx₁ : ratPointImage x₀ ∈ W₁} {s : Γ(X.left, W₁)}
    (hs : IsUniformizerAt x₀ (X.left.presheaf.germ W₁ _ hx₁ s))
    (D : PoleVectors (pullbackColourMap hm z))
    (hD : ∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
      IsPowerBasis h₁ (crystalOf E ⟨X, hX⟩ ⋙ hoPull z) (seriesAt hs) s fun j =>
        pointVector hm e (D.coef 0 j) ≫
          (hoPull z).map ((crystalOf E ⟨X, hX⟩).map (extendUnit h₁ (operatorModule X))))
    -- the family of local systems
    {S : Prestack k} {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {x' : parameters (CommAlgCat.of k k) ⟶ X}
    (hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x₀.left)
    {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A (chartPoint k x')).torsor}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints (k := k) A.toBunPoint.algebra P) {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {φ : A.toBunPoint.algebra ≃ₐ[k] End (unitObject S)}
    (hφ : ∀ {q : ReductionPoint X} (_ : chartPoint k x' ⟶ q) {Y : Prestack k}
      {c : Y ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q c y v) (r : A.toBunPoint.algebra),
        functionAt hv.isOverResolution (pullFunction (prod.fst S Y) (φ r)) =
          ((includeLeft X A.toBunPoint.algebra).app q).hom r)
    {f : S ⟶ localSystems X B} {z₀ : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : IsStronglyInitial z₀) (hz : (dgPointsMap z).app (op ⦋0⦌) z₀ =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm (chartPoint k x')))
    {g : point k ⟶ B} (hf : toPoint S ≫ g = f ≫ atPoint _ z ≫ universalMap X B)
    (hf' : prod.snd S (point k) ≫ g = prod.map f z ≫ universalMap X B)
    -- the bundle of a representation and its vectors
    {n : ℕ} {c : Fin n → Fin n → H} {K : StableHomotopy (isStableCategory_qcoh B)}
    {O : ColoursQCoh hm B} (hO : toSkeleton O ∈ bundleClasses B) (i : (toColours hm B).obj K ≅ O)
    {ξ : Fin n → (𝟙_ _ ⟶ (pullbackColourMap hm g).obj O)}
    (γ : ChartColumns A (fun l i => antipode k (c i l)) P f K)
    (hγ : ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P (chartPoint k x') z z₀ v) (j : Fin n),
      (γ.column hv (pullSection (prod.snd S (point k)) (pointVector hm i (ξ j)) ≫
        (hoPullComp hf').hom.app K)).1 = fun l => t₀.toAlgHom (c j l))
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    -- the neighbourhood
    {W : X.left.Opens} (hW : IsAffineOpen W) (hxW : ratPointImage x₀ ∈ W) {A₀ : Type u}
    [CommRing A₀] [Algebra k A₀] [Algebra.FiniteType k A₀] [IsReduced A₀]
    (ψ : Γ(X.left, W) ≃+* A₀) {c' : parameters (CommAlgCat.of k A₀) ⟶ X}
    (hc' : c'.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec)
    {θ : A₀ →ₐ[k] k⸨X⸩} (hθ : ∀ f, θ (ψ f) =
      HahnSeries.ofPowerSeries ℤ k (hs.expansion (X.left.presheaf.germ W _ hxW f)))
    {h : k⸨X⸩} {δ : Derivation k (pointRestriction A (chartPoint A₀ c')).torsor.A
      (pointRestriction A (chartPoint A₀ c')).torsor.A}
    {ε : (pointRestriction A (chartPoint A₀ c')).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}
    (hε : IsTorsorExpansion (P := (pointRestriction A (chartPoint A₀ c')).torsor) θ h δ ε)
    (hε' : HasTaylorExpansion A t₀ θ ε) {B₁ S₁ : Subalgebra k k⸨X⸩} (hBS : B₁ ≤ S₁)
    {T : Subalgebra (functionsOver A.toBunPoint.algebra B₁) (A.toBunPoint.algebra⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T) (hr : Set.range ε = chartFunctions S₁ T)
    {o : point k ⟶ (schemePrestack (openOver W)).deRham} (ho : o ≫ openDeRham W = z) :
    HasFormValues (colourPullbacks hm) (toPoint_comp_eq_system ho hf) (toPoint_comp_eq_snd ho) ξ
      (fun n : ℕ => D.coef 0 n) (fun r => colourFunction hm S (φ r))
      ((regularSections S₁ c T).map (taylorCoeff A.toBunPoint.algebra n) :
        Set (Fin n × ℕ → A.toBunPoint.algebra)) := by
  obtain ⟨O', ⟨_⟩, hO₁, hO'⟩ := exists_exactPairing_of_mem_bundleClasses hO
  obtain ⟨_, hU⟩ := isOpenImmersion_chartPoint hW ψ hc'
  have : IsReduced (chartPoint A₀ c').1.obj := inferInstanceAs (IsReduced A₀)
  obtain ⟨Y, y, d, hy, hd, hd₁, hd₂⟩ := exists_chartAt hU
  obtain ⟨K₀, i₀, a, ha, ha'⟩ := exists_taylorChart hE hL hx h₁ hs D hD hW hxW
    (p := chartPoint A₀ c') ψ (c := c') hc' rfl hy hd
  have : @Mono _ _ _ (LanglandsStatement.schemeDeRham X) (openDeRham W) := mono_openDeRham W
  have hco (f) (j : ℕ) : (θ (ψ f)).coeff (j : ℤ) =
      (hs.expansion (X.left.presheaf.germ W _ hxW f)).coeff j :=
    (congrArg (fun p => HahnSeries.coeff p (j : ℤ)) (hθ f)).trans
      (HahnSeries.ofPowerSeries_apply_coeff _ j)
  have hm' {q : ReductionPoint X} (m : chartPoint A₀ c' ⟶ q) (t : q.1.obj) (N : ℕ) :
      (∀ f, m.1.hom.hom f = ∑ j ∈ Finset.range N, (θ f).coeff j • t ^ j) ↔
        ∀ f, m.1.hom.hom (ψ f) = ∑ j ∈ Finset.range N,
          (hs.expansion (X.left.presheaf.germ W _ hxW f)).coeff j • t ^ j := by
    refine ψ.surjective.forall.trans (forall_congr' fun f => ?_)
    simp only [hco]
  refine γ.hasFormValues hμ hc hgen hP hw hφ hz₀ hz hO₁ hO' i hf hf'
    (fun hv j => (congrArg (fun m => (γ.column hv (_ ≫ m)).1)
      (eq_of_heq (hoPullComp_hom_app_heq _ hf' K))).trans (hγ hv j)) hd₁ hd₂ hy hd ho (e := θ)
    (ψ.surjective.forall.2 fun f m hm => (congrArg (fun p => HahnSeries.coeff p m) (hθ f)).trans
      ((PowerSeries.coeff_coe _ _).trans (if_pos hm))) (fun N => ?_) hε' hε hBS hT hr i₀ ha
    fun m t N _ h => ha' m t N ((hm' m t N).1 h)
  obtain ⟨q, l, m, t, h, h', h''⟩ :=
    exists_infinitesimalPoint hs hW hxW (p := chartPoint A₀ c') ψ hc' rfl hx' N
  exact ⟨q, l, m, t, h, h', (hm' m t N).2 h''⟩

/-- **The local system of a torsor and its forms.** -/
theorem exists_systemForms {x : (Prestack.algebraPoints X).sections}
    {η : classifyingPoints k H ⟶ B.obj} [Algebra.FinitePresentation k H]
    [AlgebraicGeometry.IsIntegral X.left]
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x₀))]
    -- the crystal of differential operators
    (hE : ExtendsReductionPoints E)
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (hx : toPoint _ ≫ curvePoint x = (schemeDeRham k).map x₀)
    {W₁ : X.left.Opens} (h₁ : IsAffineOpen W₁) {hx₁ : ratPointImage x₀ ∈ W₁} {s : Γ(X.left, W₁)}
    (hs : IsUniformizerAt x₀ (X.left.presheaf.germ W₁ _ hx₁ s))
    (D : PoleVectors (pullbackColourMap hm (curvePoint x)))
    (hD : ∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
      IsPowerBasis h₁ (crystalOf E ⟨X, hX⟩ ⋙ hoPull (curvePoint x)) (seriesAt hs) s fun j =>
        pointVector hm e (D.coef 0 j) ≫ (hoPull (curvePoint x)).map
          ((crystalOf E ⟨X, hX⟩).map (extendUnit h₁ (operatorModule X))))
    -- the bundles of the representations
    (hη : IsClassifyingStack k H η) (V : RepresentationVectors (pullbackColourMap hm (frame η)) k H)
    (hV : HasFrameColumns V) {d : ℕ} {V₀ : FDComod.{u, u} k H} (β : Module.Basis (Fin d) k V₀)
    (hV₀ : toSkeleton (V.obj V₀) ∈ bundleClasses B)
    (u : point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x)))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => V₀.coeff β p.1 p.2) = ⊤)
    -- two charts at the point with étale coordinates
    {C : TwoChartCover X.hom} (hC₀ : ratPointImage x₀ ∈ C.U₀) (hC₁ : ratPointImage x₀ ∈ C.U₁)
    {F : C.toTwoChartCurve.CoordinateFields} {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀}
    {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁} (hφ₀ : φ₀.toRingHom.Etale)
    (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1)
    -- the torsor
    {R : Type u} [CommRing R] [Algebra k R]
    {T : Subalgebra (functionsOver R (regularExpansions hs {ratPointImage x₀}ᶜ)) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T) (hTθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
      θ * derivative k b ∈ regularExpansions hs {ratPointImage x₀}ᶜ) → ∀ z ∈ T,
        ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
          R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) :
    ∃ (S : Prestack k) (w : (dgPoints S : SSet.{u + 1}) _⦋0⦌) (φ : R ≃ₐ[k] End (unitObject S))
      (f : S ⟶ localSystems X B)
      (hf : toPoint S ≫ framedPoint u ≫ frame η = f ≫ atPoint _ (curvePoint x) ≫ universalMap X B),
      IsStronglyInitial w ∧
      f ≫ atPoint _ (FramedFamily.constantPoint (Labels.{u} 0) x) ≫
        restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ framedTuple u ∧
      ∀ (j : Fin 2) {y : point k ⟶ (schemePrestack (openOver (![C.U₀, C.U₁] j))).deRham}
        (hy : y ≫ openDeRham (![C.U₀, C.U₁] j) = curvePoint x),
        HasFormValues (colourPullbacks hm) (toPoint_comp_eq_system hy hf) (toPoint_comp_eq_snd hy)
          (fun i => frameVector V (framedPoint u) (β.coord i)) (fun n : ℕ => D.coef 0 n)
          (fun r => colourFunction hm S (φ r))
          (chartRows hs C (V₀.coeff β) T j : Set (Fin d × ℕ → R)) := by
  have := C.toTwoChartCurve.finiteType₀
  have := C.toTwoChartCurve.finiteType₁
  have hc := FDComod.isComatrix_coeff V₀ β
  obtain ⟨P', cn, t₀, δ₀, δ₁, g₀, g₁, ε₀, ε₁, hε₀, hε₁, hr₀, hr₁, ht₀, ht₁⟩ :=
    exists_localSystem_expansion hs hμ hC₀ hC₁ hφ₀ hφ₁ hF₀ hF₁ hc hgen hT hTθ
  let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
    ⟨⟨CommAlgCat.of k R, P'⟩, cn⟩
  have hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left)
      (toUnit (parameters (CommAlgCat.of k k)) ≫ x₀).left x₀.left := by
    have h : (toUnit (parameters (CommAlgCat.of k k))).left = 𝟙 (Spec (CommRingCat.of k)) :=
      (Category.comp_id _).symm.trans ((Over.w (toUnit _)).trans (Spec.map_id _))
    exact (congrArg (· ≫ x₀.left) h).trans (Category.id_comp _)
  obtain ⟨z, hz, hzq⟩ := exists_isStronglyInitial_rationalPoint hx hx'
  obtain ⟨f, P, hf', hf₀, hP, hγ⟩ := exists_framedColumns hη hV A
    (HomInitial.isStronglyInitial_identity _) (Spec.proj_identityPoint _) u hz
    (d := curvePoint x) rfl hzq t₀
  obtain ⟨φ, hφ⟩ := hP.exists_functions (chartPoint k (toUnit _ ≫ x₀))
  obtain ⟨w, hw, -⟩ := hP.exists_fst
  obtain ⟨γ, hγ⟩ := hγ V₀ β ((toColours hm B).objObjPreimageIso (V.obj V₀))
  have hw := hw (chartPoint k (toUnit _ ≫ x₀))
  have hf := toPoint_framedPoint hf₀
  refine ⟨_, _, φ, f, hf, hw, hf₀, fun j y hy => ?_⟩
  have hB (U : X.left.Opens) : regularExpansions hs {ratPointImage x₀}ᶜ ≤
      regularExpansions hs ((U : Set X.left) \ {ratPointImage x₀}) :=
    regularExpansions_anti hs fun _ h => h.2
  have hι {U : X.left.Opens} (hU : IsAffineOpen U) : hU.fromSpec =
      Spec.map (CommRingCat.ofHom (RingEquiv.refl Γ(X.left, U)).toRingHom) ≫ hU.fromSpec :=
    ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)).symm
  fin_cases j
  · have : Nonempty C.U₀ := ⟨⟨_, hC₀⟩⟩
    let ψ : Γ(X.left, C.U₀) ≃+* C.toTwoChartCurve.A₀ := RingEquiv.refl _
    exact hasFormValues_of_expansion hE hL hx h₁ hs D hD hx' hP hw hφ hz hzq hf hf' hV₀ _ γ hγ hμ
      hc hgen C.isAffineOpen₀ hC₀ ψ (c' := C.ι₀) (hι _) (fun f => (overlapExpansion_i₀ hs C f).trans
        (laurentExpansion_germToFunctionField hs hC₀ f)) hε₀ ht₀ (hB _) hT hr₀ hy
  · have : Nonempty C.U₁ := ⟨⟨_, hC₁⟩⟩
    let ψ : Γ(X.left, C.U₁) ≃+* C.toTwoChartCurve.A₁ := RingEquiv.refl _
    exact hasFormValues_of_expansion hE hL hx h₁ hs D hD hx' hP hw hφ hz hzq hf hf' hV₀ _ γ hγ hμ
      hc hgen C.isAffineOpen₁ hC₁ ψ (c' := C.ι₁) (hι _) (fun f => (overlapExpansion_i₁ hs C f).trans
        (laurentExpansion_germToFunctionField hs hC₁ f)) hε₁ ht₁ (hB _) hT hr₁ hy

end SatakeTheory.CoarseFunctor

end
