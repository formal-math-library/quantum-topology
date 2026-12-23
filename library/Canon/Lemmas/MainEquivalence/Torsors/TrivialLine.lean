import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor
import Canon.Lemmas.MainEquivalence.Regular.UnipotentRadical
import Canon.Lemmas.MainEquivalence.Torsors.ChartSections
import Canon.Lemmas.MainEquivalence.Torsors.RhoFrames

/-!
# Bundles joined to the trivial bundle

The bundles of `Bun_N` for the torus bundle `ρ(ω)` are glued on two charts of the curve by products
of root elements.  Multiples of the arguments of the root elements join them to the trivial bundle,
through bundles with sections over the discs around points that do not move.

## Main results

* `HopfAlgebra.CellDatum.exists_line_of_mem_elementary`: products of root elements.
* `MainEquivalence.hasTrivialLine_groupPoint`: the family of bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  ClassicalLanglands.BunG HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement Polynomial
  TensorProduct
open LanglandsSpectral (trivialSection trivialSection_algebraMap)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- **Products of root elements are joined to one** by an affine line. -/
theorem exists_line_of_mem_elementary {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {j : B →ₐ[k] B'} {π₀ π₁ : B' →ₐ[k] B} (h₁ : π₁.comp j = AlgHom.id k B) {t : B'}
    (ht₀ : π₀ t = 0) (ht₁ : π₁ t = 1) {g : Points k H B} (hg : g ∈ D.elementary B) :
    ∃ G, pointsMap k H π₀ G = 1 ∧ pointsMap k H π₁ G = g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, r, rfl⟩ := hg
    refine ⟨D.x i (t * j r), ?_, ?_⟩
    · rw [D.map_x, map_mul, ht₀, zero_mul, D.x_zero]
    · rw [D.map_x, map_mul, ht₁, one_mul]
      exact congrArg _ (DFunLike.congr_fun h₁ r)
  | one => exact ⟨1, map_one _, map_one _⟩
  | mul g g' _ _ h h' =>
    obtain ⟨G, h₀, rfl⟩ := h
    obtain ⟨G', h₀', rfl⟩ := h'
    exact ⟨G * G', by rw [map_mul, h₀, h₀', mul_one], map_mul _ _ _⟩
  | inv g _ h =>
    obtain ⟨G, h₀, rfl⟩ := h
    exact ⟨G⁻¹, by rw [map_inv, h₀, inv_one], map_inv _ _⟩

end HopfAlgebra.CellDatum

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}

/-- **The bundles of `Bun_N` are glued by products of root elements**, for the torus bundle
`ρ(ω)`. -/
theorem exists_isGluedBy_elementary (hH : IsReductive k H) {θ : X.left.Modules}
    (hθ : θ.IsLocallyFreeOfRank 1) (hF : IsRhoTorsor P.toBorelTorus θ F)
    (a : BunUnipotentPoint P.toBorelTorus X F) :
    ∃ (ι Y : Type u) (_ : AddCommGroup Y) (D : CellDatum k H ι Λ Y) (w : TorusFrame F)
      (γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)), γ ∈ D.elementary _ ∧ w.IsGluedBy a γ := by
  classical
  obtain ⟨w, s, hs⟩ := exists_torusFrame_of_isRhoTorsor hθ hF
  obtain ⟨ι, _, D, b, -, hD, -, -, -, hev, -, -, -, hb, hpos⟩ := P.toBorelTorus.exists_cellDatum hH
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hH
  have hinj := P.toBorelTorus.productHom_injective (P.toBorelTorus.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  obtain ⟨n, e₀, e₁, ht⟩ := exists_transition_point hA hinj hr w.twoCharts a.fixed
  let K := a.borel.algebra
  let c : w.curve.A ⊗[k] K →ₐ[k] K ⊗[k] w.curve.A :=
    (Algebra.TensorProduct.comm k w.curve.A K).toAlgHom
  let δ : Points k H (w.curve.A ⊗[k] K) := subgroupPoints P.toBorelTorus.radical n *
    torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) ((Algebra.TensorProduct.includeLeft :
      w.curve.A →ₐ[k] w.curve.A ⊗[k] K).toMonoidHom.comp w.point)
  have hl : ∑ᶠ l ∈ P.positiveCoroots, l ∈
      AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom) := by
    refine finsum_mem_induction (p := (· ∈ AddSubgroup.closure _)) (zero_mem _)
      (fun _ _ => add_mem) fun l hl => AddSubgroup.subset_closure ?_
    obtain ⟨_, hα, hl⟩ := hl
    obtain ⟨i, -, rfl⟩ := hpos ▸ hα
    exact ⟨i, BorelTorus.IsCoroot.unique P.toBorelTorus (hb.isCoroot i) hl⟩
  have hle : D.rootSubgroup {i | b.IsPos i} ≤ D.elementary (w.curve.A ⊗[k] K) :=
    Subgroup.closure_mono fun _ ⟨i, _, r, h⟩ => ⟨i, r, h⟩
  have hδ : δ ∈ D.elementary _ := by
    refine mul_mem (hle (D.subgroupPoints_radical_mem hH hD hpos n)) ?_
    have h := D.tor_mem_elementary_of_mem_closure hl (Units.map
      (Algebra.TensorProduct.includeLeft : w.curve.A →ₐ[k] w.curve.A ⊗[k] K).toMonoidHom s)
    rw [CellDatum.tor, hD] at h
    convert h using 2
    rw [hs]
    exact MonoidHom.ext fun χ => congrArg Units.val (map_zpow (Units.map
      (Algebra.TensorProduct.includeLeft : w.curve.A →ₐ[k] w.curve.A ⊗[k] K).toMonoidHom) s _)
  refine ⟨ι, Λ →+ ℤ, inferInstance, D, w, pointsMap k H c δ, D.pointsMap_mem_elementary c hδ,
    TorusFrame.isGluedBy_of_isTransition ?_ ht⟩
  rw [pointsMap_pointsMap_apply]
  exact Units.ext (WithConv.ext (AlgHom.ext fun x =>
    (Algebra.TensorProduct.comm k w.curve.A K).symm_apply_apply _))

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A bundle with a section is glued by one. -/
theorem isGluedBy_one [Algebra.FinitePresentation k H] {C : Picard.TwoChartCover X.hom}
    {b : BunPoint X (hopfGroup k H)} (r : Restriction C b)
    {s : X ⊗ testScheme b.algebra ⟶ b.torsor.tot} (hs : s ≫ b.torsor.proj = 𝟙 _) :
    r.family.IsGluedBy 1 := by
  refine r.isRealisation.isGluedBy (e₀ := C.chart₀ b.algebra ≫ s) (e₁ := C.chart₁ b.algebra ≫ s)
    ((Category.assoc _ _ _).trans ((congrArg _ hs).trans (Category.comp_id _)))
    ((Category.assoc _ _ _).trans ((congrArg _ hs).trans (Category.comp_id _))) ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s)
    (C.isPullback_chart b.algebra).w.symm).trans (Category.assoc _ _ _))).trans ?_
  exact ((congrArg (CartesianMonoidalCategory.lift _ · ≫ _) algHomEquivSpec_one).trans
    (b.torsor.action.act_one_point _)).symm

open scoped Polynomial in
/-- **The bundles of `Bun_N` are joined to the trivial bundle**, for the torus bundle `ρ(ω)`, by a
family over the affine line with sections over the discs around points that do not move. -/
theorem hasTrivialLine_groupPoint (hH : IsReductive k H) {θ : X.left.Modules}
    (hθ : θ.IsLocallyFreeOfRank 1) (hF : IsRhoTorsor P.toBorelTorus θ F)
    (a : BunUnipotentPoint P.toBorelTorus X F) : HasTrivialLine a.groupPoint := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨ι, Y, _, D, w, γ, hγ, hg⟩ := exists_isGluedBy_elementary hH hθ hF a
  let A := a.borel.algebra
  let ev (t : A) : A[X] →ₐ[k] A := (aeval t).restrictScalars k
  let π (t : A) : A[X] ⊗[k] w.curve.A →ₐ[k] A ⊗[k] w.curve.A :=
    Algebra.TensorProduct.map (ev t) (AlgHom.id k _)
  let j : A ⊗[k] w.curve.A →ₐ[k] A[X] ⊗[k] w.curve.A :=
    Algebra.TensorProduct.map ((Algebra.ofId A A[X]).restrictScalars k) (AlgHom.id k _)
  have hj : (π 1).comp j = AlgHom.id k _ :=
    Algebra.TensorProduct.ext' fun x y => by simp [π, j, ev]
  obtain ⟨G, h₀, h₁⟩ := D.exists_line_of_mem_elementary (π₀ := π 0) hj (t := .X ⊗ₜ 1)
    (by simp [π, ev]) (by simp [π, ev, Algebra.TensorProduct.one_def]) hγ
  obtain ⟨T, hT⟩ := TwoChartTorsor.exists_isGluedBy G
  obtain ⟨Q, q₀, q₁, hQ⟩ := exists_isRealisation_torsor T
  let B : Restriction w.cover ⟨.of k A[X], Q⟩ := ⟨T, q₀, q₁, hQ⟩
  let S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A) := SchemeTorsor.trivial _ _
  let s : X ⊗ testScheme A ⟶ S.tot := CartesianMonoidalCategory.lift (𝟙 _) (toUnit _ ≫ MonObj.one)
  let r := restriction w.cover a.groupPoint
  let r' := restriction w.cover ⟨A, S⟩
  obtain ⟨m₁⟩ := hT.nonempty_hom_of_eq (hg.isGluedBy_family r) h₁
  obtain ⟨m₀⟩ := hT.nonempty_hom_of_eq (isGluedBy_one r' (s := s) (lift_fst _ _)) h₀
  obtain ⟨u₁, -⟩ := B.exists_hom_eq r (f := CommAlgCat.ofHom (ev 1)) m₁
  obtain ⟨u₀, -⟩ := B.exists_hom_eq r' (f := CommAlgCat.ofHom (ev 0)) m₀
  obtain ⟨τ₀, τ₁, -⟩ := hT
  have hs {B' : Type u} [CommRing B'] [Algebra k B'] {U : AffineTorsor k H B'}
      (τ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) U) {q : U.torsor.tot ⟶ Q.tot}
      {i : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X ⊗ testScheme (.of k A[X])}
      (h : q ≫ Q.proj = U.torsor.proj ≫ i) :
      (algHomEquivSpec (trivialSection τ) ≫ q) ≫ Q.proj = i := by
    have e : (trivialSection τ).comp U.baseMap = AlgHom.id k B' :=
      AlgHom.ext (trivialSection_algebraMap τ)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) ?_).trans (Category.id_comp i))))
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ e).trans algHomEquivSpec_id)
  exact ⟨Q, hasConstantSections_of_charts (P := ⟨.of k A[X], Q⟩) w.cover
    (hs τ₀ hQ.isBaseChange₀.isPullback.w) (hs τ₁ hQ.isBaseChange₁.isPullback.w), ⟨u₁⟩, s ≫ u₀.hom,
      (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) u₀.isPullback.w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans
          (Category.id_comp _))))⟩

end MainEquivalence

end
