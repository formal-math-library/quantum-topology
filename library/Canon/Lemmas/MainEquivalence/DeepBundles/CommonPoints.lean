import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.DeepBundles.IsomorphismPaths
import Canon.Lemmas.MainEquivalence.DeepBundles.ReducedCoproducts
import Canon.MainEquivalence.SplitStep

/-!
# Common points of the zero sections of two charts

Let two contracting charts of the stack of bundles have as zero sections the bundles induced from
two Levi bundles `M` and `M'` of one type.  Their common points are the isomorphisms of the induced
bundles, and these contract to the isomorphisms of `M` and `M'`.

## Main results

* `HopfAlgebra.CellDatum.exists_commonPoint`: the common points and their dimension.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField DerivedGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open PositiveGradedBialgebra SatakeTheory.Parabolic MainEquivalence

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra ClassicalPrestack.ContractingChart.CommonPoint.commRing

variable {k H X ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {F : Type u} [Field F] [Algebra k F] [IsCurveField k F] {Z : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {θ : b.support → ℤ} {M M' : BunPoint Z (leviGroup (innerAction D.torus) l)}
  (hM : CellDatum.HasLeviType V J δ (genus k F) θ (restriction C M).family)
  (hM' : CellDatum.HasLeviType V J δ (genus k F) θ (restriction C M').family)

include R hJ hJ' hψ hδ hM hM'

/-- **Common points of two zero sections**: for charts whose zero sections are induced from Levi
bundles of one type there are common points, and their core is at most as large as the isomorphisms
of the Levi bundles. -/
theorem HopfAlgebra.CellDatum.exists_commonPoint [Algebra.FiniteType k M.algebra]
    [Algebra.FiniteType k M'.algebra] {y : BunPoint Z (leviGroup (innerAction D.torus) l)}
    [Algebra.FiniteType k y.algebra] (u : M ⟶ y) (u' : M' ⟶ y)
    (hy : ∀ {z} (f : M ⟶ z) (g : M' ⟶ z), ∃! t, u ≫ t = f ∧ u' ≫ t = g)
    {c c' : (bunStack Z ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart}
    (m : c.point ⟶ (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj M)
    (hm : Function.Surjective m.map.hom) (hc : RingHom.ker m.map.hom = c.zeroIdeal)
    (m' : c'.point ⟶ (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj M')
    (hm' : Function.Surjective m'.map.hom) (hc' : RingHom.ker m'.map.hom = c'.zeroIdeal) :
    ∃ p : c.CommonPoint c', ringKrullDim p.core ≤ ringKrullDim y.algebra := by
  let S := bunStack Z ((Spec (.of H)).asOver (Spec (.of k)))
  let I := inducedFunctor Z (leviInclusion (innerAction D.torus) l)
  have : Algebra.FinitePresentation k H := .of_finiteType.1 inferInstance
  obtain ⟨y₀, u₀, v₀, hr₀, hf₀, hd₀, h₀⟩ := BunPoint.exists_reduced_coproduct u u' hy
  obtain ⟨y₁, s, s', hs, hsf⟩ := BunPoint.exists_coproduct (I.obj M) (I.obj M')
  obtain ⟨y₂, w, w', hr, hf, -, h⟩ := BunPoint.exists_reduced_coproduct s s' hs
  have : IsReduced y₂.algebra := hr
  have : Algebra.FiniteType k y₂.algebra :=
    have : Algebra.FiniteType k (I.obj M).algebra := ‹Algebra.FiniteType k M.algebra›
    have : Algebra.FiniteType k (I.obj M').algebra := ‹Algebra.FiniteType k M'.algebra›
    hf (BunPoint.finiteType_of_productMap hsf)
  obtain ⟨P, Q, j, i, f, f', a₁, a₀, g, h₁, h₁', h₂, hj, hj', he₁, he₀⟩ :=
    exists_contractedPair R V hJ hJ' hψ hδ hM hM' w w'
  have hP : IsReduced P.algebra :=
    have : IsReduced (Polynomial y₂.algebra) :=
      ⟨fun _ hp ↦ Polynomial.ext fun i ↦ (Polynomial.isNilpotent_iff.1 hp i).eq_zero⟩
    isReduced_of_injective j j.injective
  have hQ : IsReduced Q.algebra := isReduced_of_injective i i.injective
  obtain ⟨π, ⟨hπ, hπ'⟩, -⟩ := h f (I.map f') hP
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := h₀ g (f' ≫ a₀) hQ
  obtain ⟨σ, ⟨hσ, hσ'⟩, -⟩ := h (I.map u₀) (I.map v₀) hr₀
  have e₁ : π ≫ a₁ = 𝟙 _ := (h w w' hr).unique
    ⟨by rw [← Category.assoc, hπ, h₁], by rw [← Category.assoc, hπ', h₁']⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  have e₀ : π ≫ I.map a₀ = σ ≫ I.map n := (h (I.map g) (I.map (f' ≫ a₀)) hQ).unique
    ⟨by rw [← Category.assoc, hπ, h₂], by rw [← Category.assoc, hπ', I.map_comp]⟩
    ⟨by rw [← Category.assoc, hσ, ← I.map_comp, hn],
      by rw [← Category.assoc, hσ', ← I.map_comp, hn']⟩
  refine ⟨{
    point := y₂
    isReduced := hr
    finiteType := ‹_›
    fst := m ≫ w
    snd := m' ≫ w'
    map_fst := fun x hx ↦ (congrArg w.map.hom (hc.ge hx)).trans (map_zero _)
    map_snd := fun x hx ↦ (congrArg w'.map.hom (hc'.ge hx)).trans (map_zero _)
    existsUnique_hom := fun {x} r r' hx hr hr' ↦ by
      obtain ⟨r₁, h₁, hu⟩ :=
        ClassicalPrestack.existsUnique_comp_eq_of_ker_le (X := S) hm (hc.le.trans hr)
      obtain ⟨r₁', h₁', hu'⟩ :=
        ClassicalPrestack.existsUnique_comp_eq_of_ker_le (X := S) hm' (hc'.le.trans hr')
      obtain ⟨φ, ⟨hφ, hφ'⟩, hφu⟩ := h r₁ r₁' hx
      exact ⟨φ, ⟨(Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hφ).trans h₁),
        (Category.assoc _ _ _).trans ((congrArg (m' ≫ ·) hφ').trans h₁')⟩, fun φ' ⟨h₂, h₂'⟩ ↦
        hφu _ ⟨hu _ ((Category.assoc _ _ _).symm.trans h₂),
          hu' _ ((Category.assoc _ _ _).symm.trans h₂')⟩⟩
    path := j.toAlgHom.comp π.map.hom
    path_fst := fun a ↦ (congrArg (fun f ↦ j (f.map.hom (m.map.hom a))) hπ).trans (hj _)
    path_snd := fun a ↦ (congrArg (fun f ↦ j (f.map.hom (m'.map.hom a))) hπ').trans (hj' _)
    eval_one_path := fun a ↦ (he₁ _).symm.trans (congrArg (fun f ↦ f.map.hom a) e₁)
    core := y₀.algebra
    core_finiteType := hf₀ ‹_›
    proj := σ.map.hom
    incl := i.toAlgHom.comp n.map.hom
    eval_zero_path := fun a ↦ (he₀ _).symm.trans (congrArg (fun f ↦ i (f.map.hom a)) e₀) }, hd₀⟩

end
