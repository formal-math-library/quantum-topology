import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.IsomorphismPaths
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicChart
import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicSlices
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Slices of the stack of bundles near a deep stratum

The bundles for a reductive group whose degrees are bounded by a deep type `θ`, and reach the bound
at the simple roots in `J`, come from unique bundles of type `θ` for a Levi subgroup. Near such a
bundle the bundles for the parabolic subgroup over a small chart of the stack of bundles for the
Levi subgroup are a slice of the stack of bundles, whose zero section is the complement of the part
below the stratum.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.nonempty_hom`
* `HopfAlgebra.CellDatum.exists_sliceChart_of_hasLeviType`
* `HopfAlgebra.CellDatum.exists_sliceChart`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands.BunG HopfAlgebra LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open MainEquivalence SatakeTheory.Parabolic TensorProduct

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra

section Induced

variable {k : Type u} [Field k] {X M P G : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P]
  [GrpObj G] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {i : M ⟶ P} [IsMonHom i]
  {p : P ⟶ G} [IsMonHom p] {j : M ⟶ G} [IsMonHom j]

/-- Points over the ground field that are induced in two steps are induced. -/
private theorem nonempty_hom_inducedFunctor (w : i ≫ p = j) {V : BunPoint X M}
    (hV : Function.Bijective (algebraMap k V.algebra)) {x : BunPoint X G}
    (hx : Function.Bijective (algebraMap k x.algebra))
    (t : (inducedFunctor X p).obj ((inducedFunctor X i).obj V) ⟶ x) :
    Nonempty (x ⟶ (inducedFunctor X j).obj V) := by
  have h : t.map.hom ∘ algebraMap k V.algebra = algebraMap k x.algebra :=
    funext t.map.hom.commutes
  obtain ⟨t'⟩ := nonempty_hom_of_bijective t ((Function.Bijective.of_comp_iff _ hV).1 (h ▸ hx))
  obtain ⟨u, -⟩ := exists_hom_inducedFunctor w V
  exact ⟨t' ≫ u⟩

variable [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {r : P ⟶ M}
  [IsMonHom r]

/-- The universal bundles near a bundle that comes from the subgroup. -/
private theorem nonempty_hom_of_isInitial (w : i ≫ r = 𝟙 M) {a V : BunPoint X M}
    {E : StructuredArrow a (inducedFunctor X r)} (hE : Limits.IsInitial E) (v : a ⟶ V)
    {x : BunPoint X G} (t : (inducedFunctor X p).obj ((inducedFunctor X i).obj V) ⟶ x) :
    Nonempty ((inducedFunctor X p).obj E.right ⟶ x) := by
  obtain ⟨u, -⟩ := exists_hom_inducedFunctor_self w V
  exact ⟨(inducedFunctor X p).map (hE.to (StructuredArrow.mk (v ≫ u))).right ≫ t⟩

/-- The point that is induced from the subgroup. -/
private theorem exists_inducedPoint (w : i ≫ r = 𝟙 M) (w' : i ≫ p = j) {W : BunPoint X M}
    (hW : Function.Bijective (algebraMap k W.algebra)) :
    ∃ e : BunPoint X P, Function.Bijective (algebraMap k e.algebra) ∧
      Nonempty (W ⟶ (inducedFunctor X r).obj e) ∧
      Nonempty ((inducedFunctor X j).obj W ⟶ (inducedFunctor X p).obj e) ∧
      Nonempty ((inducedFunctor X i).obj W ⟶ e) := by
  obtain ⟨u, -⟩ := exists_hom_inducedFunctor_self w W
  obtain ⟨v, hv⟩ := exists_hom_inducedFunctor w' W
  exact ⟨(inducedFunctor X i).obj W, hW, ⟨u⟩, nonempty_hom_of_bijective v
    (hv ▸ Function.bijective_id), ⟨𝟙 _⟩⟩

omit [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] in
/-- Universal bundles that form a contracting chart are a slice. -/
private theorem exists_sliceChart_bunStackMap {U : ObjectProperty (BunPoint X G)} {a : BunPoint X M}
    {E : StructuredArrow a (inducedFunctor X r)} (hE : Limits.IsInitial E)
    {c : (bunStack X P).ContractingChart} (e : E.right ≅ c.point) {t : a.algebra →ₐ[k] c.base}
    (ht : Function.Bijective t)
    (hc : ∀ s, c.coordinates (((bunStack X P).p.map e.hom).hom (E.hom.map.hom s)) =
      MvPolynomial.C (t s))
    (_ : IsDomain ((bunStack X M).p.obj a)) {n : ℕ}
    (x : CoordinateSystem k ((bunStack X M).p.obj a) (Fin n))
    (hl : (bunStack X G).HasInfinitesimalLifting ((inducedFunctor X p).obj c.point))
    (hU : ∀ {y : BunPoint X P} (f : c.point ⟶ y),
      U ((inducedFunctor X p).obj y) ↔ c.zeroIdeal.map ((bunStack X P).p.map f).hom = ⊤) :
    ∃ S : ClassicalPrestack.SliceChart (bunStackMap X p) (bunStackMap X r) U,
      S.base = a ∧ S.chart = c :=
  have h : ClassicalPrestack.algebraMapOver (q := bunStackMap X r) E = E.hom.map :=
    Category.comp_id _
  ClassicalPrestack.exists_sliceChart_of_isInitial (p := bunStackMap X p)
    (q := bunStackMap X r) hE e ht (fun s ↦ (congrArg
      (fun m ↦ c.coordinates (((bunStack X P).p.map e.hom).hom (m.hom s))) h).trans (hc s)) x hl hU

end Induced

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include R hψ hδ hJ hJ'

/-- **The Levi bundle of a deep bundle is unique**, over the ground field. -/
theorem HasLeviType.nonempty_hom {θ : b.support → ℤ}
    {W W' : BunPoint X (leviGroup (innerAction D.torus) l)}
    (hW : HasLeviType V J δ (genus k F) θ (restriction C W).family)
    (hW' : HasLeviType V J δ (genus k F) θ (restriction C W').family)
    (hk : Function.Bijective (algebraMap k W.algebra))
    (hk' : Function.Bijective (algebraMap k W'.algebra))
    (t : (inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W ⟶
      (inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W') : Nonempty (W' ⟶ W) := by
  let e : k ≃ₐ[k] W'.algebra := .ofBijective (Algebra.ofId k W'.algebra) hk'
  have : Algebra.FiniteType k
      ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W').algebra :=
    .equiv inferInstance e
  have : IsReduced ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W').algebra :=
    isReduced_of_injective e.symm e.symm.injective
  have h := exists_contractedPair R V hJ hJ' hψ hδ hW hW' t (𝟙 _)
  obtain ⟨P, Q, -, i, -, f', -, a₀, g, -⟩ := h
  have hg : g.map.hom ∘ algebraMap k W.algebra = i.symm ∘ algebraMap k W'.algebra :=
    funext fun x ↦ (g.map.hom.commutes x).trans (i.symm.commutes x).symm
  obtain ⟨q⟩ := nonempty_hom_of_bijective g
    ((Function.Bijective.of_comp_iff _ hk).1 (hg ▸ i.symm.bijective.comp hk'))
  exact ⟨f' ≫ a₀ ≫ q⟩

/-- The bundles that come from deep Levi bundles lie on the stratum. -/
private theorem exists_forall_not_lineDegreeLE :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {W : BunPoint X (leviGroup (innerAction D.torus) l)},
        Function.Bijective (algebraMap k W.algebra) →
        HasLeviType V J δ (genus k F) θ (restriction C W).family →
        (∀ i, (restriction C ((inducedFunctor X (leviInclusion _ l)).obj W)).family.LineDegreeLE
          (V i).c δ (genus k F) (θ i)) → ∀ j ∈ J,
        ¬ (restriction C ((inducedFunctor X (leviInclusion _ l)).obj W)).family.LineDegreeLE
          (V j).c δ (genus k F) (θ j - 1) := by
  have h₀ := exists_forall_leviPoint_iff V hψ hδ hJ hJ' R
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ hθ W hk hW hle j hj hlt ↦ ?_⟩
  have h := exists_inducedPoint (leviToParabolic_parabolicToLevi (innerAction D.torus) l)
    (leviToParabolic_parabolicInclusion (innerAction D.torus) l) hk
  obtain ⟨e, he, ⟨u⟩, ⟨v⟩, hWe⟩ := h
  let A := restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj e)
  let B := restriction C ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj e)
  exact (hN θ hθ A B he (hW.of_hom hJ hJ' ((restriction C W).hom A u)) fun i ↦
    (hle i).of_hom (V i).isComatrix _ ((restriction C _).hom B v)).2 ⟨W, hWe⟩ j hj
      (hlt.of_hom (V j).isComatrix _ ((restriction C _).hom B v))

include hκ

/-- The points of a chart of the stack of bundles for the parabolic subgroup that are not on its
zero section are those below the stratum. -/
private theorem exists_forall_iff_map_eq_top :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
      (bunStack X _).IsOpenPart U →
      (∀ e, Function.Bijective (algebraMap k e.algebra) →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
          ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
      ∀ {a : BunPoint X (leviGroup (innerAction D.torus) l)},
      HasLeviType V J δ (genus k F) θ (restriction C a).family → ∀ {E : Reductions a}
        {c : (bunStack X (parabolicGroup (innerAction D.torus) l)).ContractingChart}
        (g : E.right ≅ c.point),
        (∀ (e : BunPoint X (parabolicGroup (innerAction D.torus) l)) (f : E.right ⟶ e),
          Function.Bijective (algebraMap k e.algebra) →
          (c.zeroIdeal.map ((bunStack X _).p.map (g.inv ≫ f)).hom ≠ ⊤ ↔
            ∃ W, Nonempty ((inducedFunctor X (leviToParabolic _ l)).obj W ⟶ e))) →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
          ((inducedFunctor X (parabolicInclusion _ l)).obj c.point)).family →
        ∀ {y : BunPoint X (parabolicGroup (innerAction D.torus) l)} (f : c.point ⟶ y),
          U ((inducedFunctor X (parabolicInclusion _ l)).obj y) ↔
            c.zeroIdeal.map ((bunStack X _).p.map f).hom = ⊤ := by
  have h₀ := exists_forall_leviPoint_iff V hψ hδ hJ hJ' R
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ d hθ U hU hUθ a ha E c g hg hc y f ↦ c.iff_of_forall_point
    (hU.inverseImage (bunStackMap X (parabolicInclusion _ l))) (fun y f hy ↦ ?_) f⟩
  have hyd := (isOpenPart_hasDegreesLE V hκ (genus k F) θ d).of_hom
    ((inducedFunctor X (parabolicInclusion _ l)).map f) hc
  let A := restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj y)
  have hA : HasLeviType V J δ (genus k F) θ A.family :=
    ha.of_hom hJ hJ' ((restriction C a).hom A
      (E.hom ≫ (inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).map (g.hom ≫ f)))
  have h := (hg y (g.hom ≫ f) hy).symm.trans (iff_of_eq (congrArg
    (fun m ↦ c.zeroIdeal.map ((bunStack X _).p.map m).hom ≠ ⊤) (g.inv_hom_id_assoc f)))
  exact not_iff_not.1 ((hUθ _ hy hyd).trans ((hN θ hθ A (restriction C _) hy hA hyd.1).trans h))

include hκχ

/-- **Slices of the stack of bundles near a deep Levi bundle.** Let `U` be the part below the
stratum of type `θ`. Near each bundle of type `θ` for the Levi subgroup there is a slice of the
stack of bundles whose zero section is the complement of `U`. Its base has type `θ`, and a given
line has a generator on it. -/
theorem exists_sliceChart_of_hasLeviType :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
        {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U →
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        ∀ W : BunPoint X (leviGroup (innerAction D.torus) l),
          Function.Bijective (algebraMap k W.algebra) →
          HasLeviType V J δ (genus k F) θ (restriction C W).family →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
            ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family →
          ∃ S : ClassicalPrestack.SliceChart
              (bunStackMap X (parabolicInclusion (innerAction D.torus) l))
              (bunStackMap X (parabolicToLevi (innerAction D.torus) l)) U,
            (∃ ω : ((L.pullback (bunStackMap X (parabolicInclusion _ l))).pullback
              (bunStackMap X (leviToParabolic (innerAction D.torus) l))).module S.base,
              Submodule.span ((bunStack X (leviGroup (innerAction D.torus) l)).p.obj S.base)
                {ω} = ⊤) ∧
            HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
            (bunStack X (leviGroup (innerAction D.torus) l)).HasInfinitesimalLifting S.base ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
              ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
                S.chart.point)).family ∧
            Nonempty (S.base ⟶ W) := by
  have h₁ := exists_leviPoint V hψ hδ hJ hJ' (R.isReductive b) hκ hκχ
  have h₂ := exists_forall_iff_map_eq_top R V hψ hδ hJ hJ' hκ
  have h₃ := exists_forall_not_lineDegreeLE R V hψ hδ hJ hJ'
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  obtain ⟨N₃, hN₃⟩ := h₃
  refine ⟨max N₁ (max N₂ N₃), fun θ d hθ L U hU hUθ W hk hWT hWd ↦ ?_⟩
  have hθ₂ (i) := (le_max_right _ _).trans (hθ i)
  have h₁ := hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) _ hk hWd
    (hN₃ θ (fun i ↦ (le_max_right _ _).trans (hθ₂ i)) hk hWT hWd.1)
  obtain ⟨V₁, A, hV₁, ⟨t⟩, -, hA, hcoh⟩ := h₁
  have hVT := hA.of_hom hJ hJ' (A.hom (restriction C V₁) (𝟙 V₁))
  have h₁ := nonempty_hom_inducedFunctor
    (leviToParabolic_parabolicInclusion (innerAction D.torus) l) hV₁ hk t
  obtain ⟨t'⟩ := h₁
  have h₁ := hWT.nonempty_hom R V hψ hδ hJ hJ' hVT hk hV₁ t'
  obtain ⟨ρ⟩ := h₁
  have h₁ := exists_smooth_chart (isReductive_fixed R l) V₁ hV₁
  obtain ⟨a₀, ha₀, ha₀', ⟨v₀⟩⟩ := h₁
  obtain ⟨n, w, y, hw⟩ := exists_homogeneous_basis (innerAction D.torus)
  have hc (j) : adjointCoact k H (w j) = ∑ i, w i ⊗ₜ FDComod.coeff (adjointComodule k H) w i j :=
    FDComod.coact_basis (adjointComodule k H) w j
  have h₁ := exists_contractingChart (R.isReductive b) v₀ hV₁ A hw hc
    (fun s hs ↦ (hcoh hw hc s hs).1) fun s hs ↦ (hcoh hw hc s hs).2
  obtain ⟨s₁, hs₁, hchart₁⟩ := h₁
  have h₂ := exists_contractingChart_parabolic v₀ hV₁ A hw hc fun s hs ↦ (hcoh hw hc s hs).2
  obtain ⟨s₂, hs₂, hchart₂⟩ := h₂
  have hW := isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d
  have hVW := hW.of_hom t' hWd
  have hT := isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C
  have hs : IsUnit (v₀.map.hom (s₁ * s₂)) := map_mul v₀.map.hom s₁ s₂ ▸ hs₁.mul hs₂
  have h₃ := ha₀'.exists_span_eq_top (X := bunStack X (leviGroup (innerAction D.torus) l)) ha₀ hV₁
    hT (hW.inverseImage (bunStackMap X (leviInclusion (innerAction D.torus) l))) hVT hVW v₀ hs
    ((L.pullback (bunStackMap X (parabolicInclusion _ l))).pullback
      (bunStackMap X (leviToParabolic (innerAction D.torus) l)))
  obtain ⟨a, p, ha, ha', hTa, hWa, _, ⟨m, ⟨z⟩⟩, hp, hω, ⟨v⟩⟩ := h₃
  have hp' : IsUnit (p.map.hom s₁) ∧ IsUnit (p.map.hom s₂) :=
    IsUnit.mul_iff.1 (map_mul p.map.hom s₁ s₂ ▸ hp)
  have h₄ := hchart₁ p hp'.1 ha ha'
  obtain ⟨E₁, d₁, g₁, q₁, ⟨hE₁⟩, hq₁, hgq₁, hlast₁⟩ := h₄
  have h₅ := exists_zeroSection hE₁ g₁ hq₁ hgq₁ fun f he hW ↦ (hlast₁ _ f he).2 hW
  obtain ⟨m₁, hm₁, hm₁'⟩ := h₅
  have hWd := hW.of_zeroSection hm₁ hm₁'.le hWa
  have h₆ := hchart₂ p hp'.2 ha ha'
  obtain ⟨E, c, g, q, ⟨hE⟩, hq, hgq, hlast⟩ := h₆
  have h₇ := ClassicalPrestack.nonempty_iso_of_isInitial
    (p := bunStackMap X (parabolicInclusion (innerAction D.torus) l))
    (q := bunStackMap X (parabolicToLevi (innerAction D.torus) l)) hE hE₁ g g₁
  obtain ⟨ε⟩ := h₇
  have hWc := hW.of_hom ε.inv hWd
  have h₈ := exists_sliceChart_bunStackMap hE g hq hgq ‹_› z
    (ClassicalPrestack.hasInfinitesimalLifting_of_iso ε.symm d₁.hasInfinitesimalLifting)
    (hN₂ θ d (fun i ↦ (le_max_left _ _).trans (hθ₂ i)) hU hUθ hTa g hlast hWc)
  obtain ⟨S, rfl, rfl⟩ := h₈
  exact ⟨S, hω, hTa, ha', hWc, ⟨v ≫ ρ⟩⟩

/-- **Slices of the stack of bundles near a deep stratum.** Let `U` be the part below the stratum.
The bundles of the stratum lie on slices of the stack of bundles whose zero section is the
complement of `U`. The base of the slice has type `θ`, a given line has a generator on it, and it
reaches the bundle for the Levi subgroup that the given bundle comes from. -/
theorem exists_sliceChart :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
        {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U →
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        ∀ x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k x.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C x).family → ¬ U x →
          ∃ S : ClassicalPrestack.SliceChart
              (bunStackMap X (parabolicInclusion (innerAction D.torus) l))
              (bunStackMap X (parabolicToLevi (innerAction D.torus) l)) U,
            (∃ ω : ((L.pullback (bunStackMap X (parabolicInclusion _ l))).pullback
              (bunStackMap X (leviToParabolic (innerAction D.torus) l))).module S.base,
              Submodule.span ((bunStack X (leviGroup (innerAction D.torus) l)).p.obj S.base)
                {ω} = ⊤) ∧
            HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
              ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
                S.chart.point)).family ∧
            Nonempty ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
              S.chart.point ⟶ x) ∧
            (bunStack X (leviGroup (innerAction D.torus) l)).HasInfinitesimalLifting S.base ∧
            ∃ V₁ : BunPoint X (leviGroup (innerAction D.torus) l),
              Function.Bijective (algebraMap k V₁.algebra) ∧ Nonempty (S.base ⟶ V₁) ∧
              Nonempty ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj
                ((inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj V₁) ⟶ x) := by
  have h₁ := exists_leviPoint V hψ hδ hJ hJ' (R.isReductive b) hκ hκχ
  have h₂ := exists_sliceChart_of_hasLeviType R V hψ hδ hJ hJ' hκ hκχ
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun θ d hθ L U hU hUθ x hx hxd hUx ↦ ?_⟩
  have h₁ := hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) x hx hxd ((hUθ x hx hxd).1 hUx)
  obtain ⟨W, A, hW, ⟨t⟩, -, hA, -⟩ := h₁
  have h₁ := nonempty_hom_inducedFunctor
    (leviToParabolic_parabolicInclusion (innerAction D.torus) l) hW hx t
  obtain ⟨t'⟩ := h₁
  have h₂ := hN₂ θ d (fun i ↦ (le_max_right _ _).trans (hθ i)) L hU hUθ W hW
    (hA.of_hom hJ hJ' (A.hom (restriction C W) (𝟙 W)))
    ((isOpenPart_hasDegreesLE V hκ (genus k F) θ d).of_hom t' hxd)
  obtain ⟨S, hω, hS, hS', hSd, ⟨v⟩⟩ := h₂
  have h₃ := nonempty_hom_of_isInitial (leviToParabolic_parabolicToLevi _ l) S.isInitial v t
  exact ⟨S, hω, hS, hSd, h₃, hS', W, hW, ⟨v⟩, ⟨t⟩⟩

end HopfAlgebra.CellDatum

end
