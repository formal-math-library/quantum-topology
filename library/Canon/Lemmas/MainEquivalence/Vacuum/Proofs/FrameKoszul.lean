import Canon.Lemmas.MainEquivalence.Chart.PositiveSections
import Canon.Lemmas.MainEquivalence.Higgs.Proofs.ConstantDerivations
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.LeastPairs
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumKoszul

/-!
# Coefficients of a half-twisted crystal at split pairs of least degree

A frame of a torus bundle on a curve and linear forms at the simple roots give a split pair and a
covector of the stack of bundles. The bundles along cocycles of the positive roots are a slice of a
chart of the gerbe of square roots with weighted coordinates. If the covector belongs to a
half-twisted crystal with nilpotent covectors and the pair has the least degree, the Koszul
complexes of the modules of the crystal on this chart have cohomology in one degree, and are not all
exact. So the coefficient of the crystal for these linear forms is not zero.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.exists_weightedCoordinates`: the chart.
* `LanglandsStatement.TorusFrame.RootCocycles.not_isZero_coefficient`: the coefficient.
* `LanglandsStatement.TorusFrame.RootCocycles.exists_not_isZero_coefficient_truncGELE`: the
  coefficients of the truncations of the crystal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Module RightComodule Limits Opposite
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open DerivedGeometry.ClassicalPrestack ClassicalLanglands.BunG.TwoChartTorsor BunUnipotent
open HopfAlgebra.AffineTorsor (translateLeft unit)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory SatakeTheory.MainEquivalence
open Multiplicative (ofAdd)

namespace SatakeTheory.CoarseFunctor.ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {C : ClassicalLanglands.Picard.TwoChartCurve k} {T₀ : TwoChartTorsor H C k} {R : Type u}
  [CommRing R] [Algebra k R] {d n : ℕ} {V : ExponentialChart T₀ R d n} {e : Module.End k T₀.P}

/-- The exponentials of derivations of positive weight raise the weights. -/
theorem paramExp_sub_one_mem_raising (he : e ∈ verticalDerivations T₀.P)
    (hV : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a)) {a : Fin n → k}
    (ha : ∀ i, V.weight i ≤ 0 → a i = 0) :
    (paramExp V.toPoint V.derivation a).toAlgHom.toLinearMap - 1 ∈ e.raising 1 := by
  have h := expWord_sub_mem_raising (e := e) he le_rfl
    (L := (List.ofFn fun i ↦ (a i, V.pointDerivation i)).map
      fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2)) fun p hp ↦ by
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hp
    obtain ⟨i, rfl⟩ := hp
    by_cases hi : V.weight i ≤ 0
    · exact .inl (by simp [ha i hi])
    · exact .inr ⟨_, by omega, pointDerivation_mem hV he i⟩
  have h' := add_mem (Module.End.raising_anti (by omega) h.2) h.1
  rwa [sub_add_cancel] at h'

end SatakeTheory.CoarseFunctor.ExponentialChart

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F}
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (c : w.RootCocycles D) {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)} (hG : IsReductive k H) (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)
  (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf α ξ →
    ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
      IsNilpotentAt ht ξ)
  {p : RootPair X D b}
  (hp : ∀ {T} {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X _)},
    IsSplitCovector p ξ → IsCovectorOf α ξ)
  (hmin : ∀ q ∈ splitPairs D b α, p.degree (-b.twoRho) ≤ q.degree (-b.twoRho))
  {l : ι → Dual k w.curve.A} (hl : w.IsPair l p)
  (hl₀ : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
  (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)

include hG hD hev hb hnil hp hmin hl hl₀ hl₁ in
/-- **Weighted coordinates for the coefficients of a crystal** at a split pair of least degree. -/
theorem exists_weightedCoordinates :
    ∃ (v : SquareRootPoint L) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj v)) (m s : ℕ)
      (z : CoordinateSystem k ((squareRootGerbe L).p.obj v) (Fin m))
      (W : z.differentialFrame.WeightedCoordinates k),
      (squareRootGerbe L).HasInfinitesimalLifting v ∧
      (Finset.univ.filter fun i ↦ 0 < W.weight i).card = c.number ∧
      s = ∑ j with 0 < b.height j, finrank k (LinearMap.ker (lineDifference
        (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
          (w.point (ofAdd (D.P.root j))))) ∧
      (∀ i j : ℤ, j ≠ -s →
        (weightedKoszul W ((chartModule v).obj (((ofHalfTwisted L).obj N)⟦i⟧))).ExactAt j) ∧
      (∃ i : ℤ, ¬ (weightedKoszul W
        ((chartModule v).obj (((ofHalfTwisted L).obj N)⟦i⟧))).ExactAt (-s)) ∧
      ∀ A : w.GluedAtlas D c.index c.value L, ∃ g : v ⟶ A.rootPoint,
        Function.Surjective ((squareRootGerbe L).p.map g).hom ∧
        RingHom.ker ((squareRootGerbe L).p.map g).hom.toRingHom =
          Ideal.span (W.coord '' {i | W.weight i ≤ 0}) ∧
        -∑ i, W.value i • ((squareRootGerbe L).p.map g).hom (W.coord i) = A.character l := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨-, R, hR⟩ := _root_.MainEquivalence.exists_rootVectors hG hb
  have hpos := R.positiveRoots_eq hR
  -- the bundle with its grading and its covector
  obtain ⟨T₀, F₀, r, e₀, e₁, e, τ₀, τ₁, he, her, hT, he'⟩ :=
    exists_gradedFamily D hG hD w.point (-D.level b)
  obtain ⟨f, hf⟩ := exists_rootForm D (T₀.ι₀.mapTrivialisation τ₀) l
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor T₀
  have hl₂ (j : ι) : l j ≠ 0 ↔ b.height j = 1 := (hl₁ j).trans
    ⟨b.height_one_of_mem_support, b.mem_support_of_height_eq_one⟩
  have hf₀ := sup_extensions_le_ker hf hT hl₀
  have hf₁ : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker (-f) := by
    rwa [LinearMap.ker_neg]
  have hξ (κ : T₀.P.vertical) (η : Module.End k T₀.P) (h : ∀ a, κ.1 a = -η a) :
      f η = (_root_.MainEquivalence.formOfDual hf₁).toFun κ := by
    refine (congrArg f (LinearMap.ext fun a ↦ ?_)).trans
      (map_neg f (_root_.MainEquivalence.verticalEnd κ))
    exact (neg_eq_iff_eq_neg.2 (h a)).symm
  have h := hp (hl.isSplitCovector (fun j ↦ (hl₁ j).1) hT hf hμ hτ hξ)
  -- the chart
  let η (j : Fin c.number) : nilpotentDerivations T₀.P :=
    ⟨_, cellDerivation_single_mem D (T₀.ι₀.mapTrivialisation τ₀) (c.index j) (-1 ⊗ₜ c.value j)⟩
  obtain ⟨R, _, _, _, _, d, n, V, s, t, J, hV, hη, hn⟩ := c.exists_isAdapted hG hD hb hpos L r he
    her hT he' (η := η) (fun _ ↦ rfl) hl₀ hl₂ hf
  have hν (j : ι) : (-D.level b) (D.P.root j) = -(2 * b.height j) :=
    congrArg Neg.neg (D.level_root b j)
  have hf₂ (m : ℤ) (hm : m ≠ 2) : weightDerivations T₀.P e m ≤ LinearMap.ker f :=
    weightDerivations_le_ker_of_rootForm hf he' (fun j hj ↦ by rw [hν, (hl₂ j).1 hj]; rfl) hm
  have hv (i) (hi : V.weights i ≠ 1) : V.values f i = 0 :=
    ExponentialChart.values_eq_zero hV.map_action hf₂ he.isGrading.mem hi
  have hfv i κ (hκ : IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ) : f κ = V.values f i :=
    V.apply_eq_values hV.map_action hf₂ hμ he hf₀ hκ
  have hclean := isClean_chartModule V hμ he hf₀ hf₂ hV α (fun a ha τ q₀ q₁ h ξ m hξ hm hmf ↦
    exists_mem_extensions_commutator_of_degree_le hT he' hl₂ hf hμ hG (hD ▸ P.torus_surjective) hev
      hl hmin (V.paramExp_sub_one_mem_raising he.isGrading.mem hV.map_action ha) h hξ
        (hnil _ (Field.toIsField k) _ hξ) hm hmf)
    (fun E hE ξ hξ ↦ hξ.toFun_id_eq_zero hG hnil hE) hv hfv
  have hw (i : Fin c.number) : 0 < V.weight (i.castAdd n) := by
    obtain ⟨j, hj, h⟩ := hpos ▸ c.root_mem i
    exact (hη i).2 ▸ D.P.root.injective h ▸ hj
  have hcard : (Finset.univ.filter fun i ↦ 0 < V.weights i).card = c.number := by
    rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add]
    simp [-Finset.sum_boole, hw, fun i ↦ (hn i).not_gt]
  have (j : ι) := w.finiteDimensional_ker_lineDifference (D.P.root j)
  refine ⟨V.rootPoint, inferInstance, _, s, _, V.rootWeighted _ hv, V.hasInfinitesimalLifting hμ,
    hcard, (hV.finrank_eq hμ).symm.trans (finrank_positive_sections D hT hν he.isGrading he'),
    fun i j hj ↦ exactAt_weightedKoszul α hclean hj,
    exists_not_exactAt_weightedKoszul α hclean hμ hfv hτ hξ h, fun A ↦ ?_⟩
  obtain ⟨g, hg, hk, hgx⟩ := c.exists_hom_rootPoint A.bijective_aeval A.isGluedBy (η := η)
    (fun R _ _ T₁ q x ↦ isGluedBy_twist D hT c.index c.value (fun _ ↦ rfl) T₁ q x) V (fun i a ↦ by
      rw [← (hη i).1, V.pointDerivation_map]) hw (fun i ↦ (hn i).le) hv
      (M := A.root) (hM := A.invertible) (s := A.square) (hs := A.square_surjective)
  refine ⟨g, hg, hk, hgx.trans ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← neg_smul, hf, Finset.sum_eq_single (c.index t) (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp
  rfl

include hG hD hev hb hnil hp hmin hl hl₀ hl₁ in
/-- **The coefficient of a half-twisted crystal at a split pair of least degree** is not zero. -/
theorem not_isZero_coefficient (A : w.GluedAtlas D c.index c.value L) :
    ¬ IsZero ((A.coefficient l).obj N) := by
  obtain ⟨v, _, m, s, z, W, -, -, -, hW, ⟨n, hn⟩, h⟩ :=
    c.exists_weightedCoordinates hG hD hev hb hnil hp hmin hl hl₀ hl₁
  obtain ⟨g, hg, hk, hgx⟩ := h A
  exact fun h ↦ hn ((isZero_homology_coefficient_iff hg hk hgx hW n).1
    ((DerivedCategory.homologyFunctor _ _).map_isZero h))

include hG hD hev hb hnil hp hmin hl hl₀ hl₁ in
/-- **The coefficients of the truncations** are not all zero in the degree that the sections of the
lines of the positive roots give. -/
theorem exists_not_isZero_coefficient_truncGELE (A : w.GluedAtlas D c.index c.value L) :
    ∃ j : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor _ (j + c.number -
      (∑ i with 0 < b.height i, finrank k (LinearMap.ker (lineDifference
        (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
          (w.point (ofAdd (D.P.root i)))))))).obj
      ((A.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N))) := by
  obtain ⟨v, _, m, s, z, W, hv, hm, hs, -, ⟨n, hn⟩, h⟩ :=
    c.exists_weightedCoordinates hG hD hev hb hnil hp hmin hl hl₀ hl₁
  obtain ⟨g, hg, hk, hgx⟩ := h A
  refine ⟨n, ?_⟩
  rw [← hs, sub_eq_add_neg]
  exact (isZero_homology_coefficient_truncGELE_iff (a := A.rootPoint)
    (isReadOn_halfTwistedTStructure hG L) hv N n hg hk hgx hm (-s)).not.2 hn

end LanglandsStatement.TorusFrame.RootCocycles
