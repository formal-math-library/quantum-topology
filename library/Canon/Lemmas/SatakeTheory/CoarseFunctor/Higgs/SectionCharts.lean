import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.AffineComplement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors

/-!
# Sections of a bundle over affine opens of a curve over a field

The complement of a constant point of the curve is affine.  A bundle on the curve over an
algebraically closed field has a section over an affine open, in which the rational points of the
curve are dense.

## Main results

* `SatakeTheory.CoarseFunctor.isAffine_pointCover_off`
* `SatakeTheory.CoarseFunctor.exists_sectionChart`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom]

/-- The complement of a constant point of the curve over an algebra is affine. -/
theorem isAffine_pointCover_off {V : X.left.Opens} (hV : IsAffineOpen V) {s : Γ(X.left, V)}
    (hs : IsCoordinate X.hom s) {A : CommAlgCat.{u} k} {x : testScheme A ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (x₀ : testScheme (CommAlgCat.of k k) ⟶ X)
    (h : x = testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x₀) :
    IsAffine (pointCover hx hV hs).off.left := by
  have := CurveBridge.isIntegral X.hom
  have : IsAffine (graphsComplement fun _ : {q // q ∈ (onePoint x).points} => x₀).left := by
    let _ : Unique {q // q ∈ (onePoint x).points} :=
      { default := ⟨x, Finset.mem_singleton_self x⟩
        uniq := fun q => Subtype.ext (Finset.mem_singleton.1 q.2) }
    exact isAffine_graphsComplement _
  obtain ⟨O, _, _, j, -, -, hj⟩ :=
    exists_offPointCharts fun _ : {q // q ∈ (onePoint x).points} => x₀
  obtain ⟨i, hi, -⟩ := hj A (PointFibre.pointTuple (onePoint x)) fun q =>
    (Finset.mem_singleton.1 q.2).trans h
  have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
  have h' := IsAffine.of_isIso (inv i.left)
  exact h'

/-- **Rational points are dense**: the constant points over a field leave finitely many points. -/
theorem exists_constantPoint (F : Type u) [Field F] [Algebra k F] {V : X.left.Opens}
    (hV : (V : Set X.left).Nonempty) {S : Set (X ⊗ testScheme (.of k F)).left} (hS : S.Finite) :
    ∃ x₀ : testScheme (CommAlgCat.of k k) ⟶ X, (∀ p, x₀.left p ∈ V) ∧
      ∀ p, (lift (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x₀) (𝟙 _)).left p ∉ S := by
  have := CurveBridge.isIntegral X.hom
  let _ := AlgebraicSet.functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have := CurveField.infinite_place (k := k) (K := X.left.functionField)
  have : Infinite (closedPoints X.left) := .of_injective _ (placeEquiv X.hom).symm.injective
  let x (c : closedPoints X.left) : testScheme (CommAlgCat.of k k) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom c.1 c.2)
      ((pointOfClosedPoint_comp X.hom c.1 c.2).trans PointFibre.testScheme_hom_self.symm)
  have hx (c) (p) : (x c).left p = c.1 := pointOfClosedPoint_apply X.hom c.1 c.2 p
  let y (c : closedPoints X.left) :=
    lift (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x c) (𝟙 _)
  have hy (c) (p) : (fst X (testScheme (.of k F))).left ((y c).left p) = c.1 :=
    (congrArg (fun f : testScheme (.of k F) ⟶ X => f.left p) (lift_fst _ _)).trans (hx c _)
  have hV' : {c : closedPoints X.left | c.1 ∉ V}.Finite :=
    ((finite_compl_of_nonempty X.hom V hV).subset fun c hc => ⟨trivial, hc⟩).preimage
      Subtype.val_injective.injOn
  have hS' : {c : closedPoints X.left | ∃ p, (y c).left p ∈ S}.Finite := by
    refine ((hS.image (fst X (testScheme (.of k F))).left).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro c ⟨p, hp⟩
    exact ⟨_, hp, hy c p⟩
  obtain ⟨c, hc⟩ := (hV'.union hS').exists_notMem
  rw [Set.mem_union, not_or] at hc
  exact ⟨x c, fun p => (hx c p).symm ▸ not_not.1 hc.1, fun p hp => hc.2 ⟨p, hp⟩⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]

/-- **A bundle has a section over an affine open** of the curve over a field, with a coordinate from
the ground field, and rational points of the curve are dense in it, also off finitely many
points. -/
theorem exists_sectionChart
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (.of k F)))
    (hG : IsReductive k H) :
    ∃ (V : X.left.Opens) (_ : IsAffineOpen V) (s : Γ(X.left, V)) (_ : IsCoordinate X.hom s)
      (B : CommAlgCat.{u} k) (_ : IsDomain B) (f : CommAlgCat.of k F ⟶ B) (x : testScheme B ⟶ X)
      (_ : ⊤ ≤ x.left ⁻¹ᵁ V) (_ : IsOpenImmersion (lift x (testHom f)).left)
      (t : testScheme B ⟶ E.tot), t ≫ E.proj = lift x (testHom f) ∧
      ∀ b : B, b ≠ 0 → ∀ S : Set (X ⊗ testScheme (.of k F)).left, S.Finite →
        ∃ (x₀ : testScheme (CommAlgCat.of k k) ⟶ X) (y : B ⟶ .of k F), f ≫ y = 𝟙 _ ∧
          testHom y ≫ x = testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x₀ ∧ y.hom b ≠ 0 ∧
            ∀ p, (testHom y ≫ lift x (testHom f)).left p ∉ S := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨J, _, z, σ, hσ⟩ := exists_section_off_points hG E
  obtain ⟨V, hxV, hV, s, hs⟩ := exists_isCoordinate X.hom (genericPoint X.left)
  let Y := X ⊗ testScheme (.of k F)
  let g : Y.left ⟶ Spec (.of F) := (snd X (testScheme (.of k F))).left
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have hg : IsSmoothProjectiveCurve g := C.isSmoothProjectiveCurve_snd F
  have := CurveBridge.isIntegral g
  -- the points outside of the open over which the section is defined
  have hz : {q : Y.left | q ∉ graphsComplementOpens z}.Finite := by
    have : Finite ((Spec (.of F)).asOver (Spec (.of k))).left :=
      inferInstanceAs (Finite (PrimeSpectrum F))
    refine (Set.finite_iUnion fun i => Set.finite_range (pullback.lift (z i).left (𝟙 _)
      ((Over.w (z i)).trans (Category.id_comp _).symm))).subset fun q hq => ?_
    have h := mt (mem_graphsComplementOpens z q).2 hq
    push Not at h
    exact Set.mem_iUnion.2 h
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_constantPoint F ⟨_, hxV⟩ hz
  let q : Y.left := (lift (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x₀) (𝟙 _)).left
    (IsLocalRing.closedPoint F)
  have hq : q ∈ (fst X (testScheme (.of k F))).left ⁻¹ᵁ V ⊓ graphsComplementOpens z := by
    refine ⟨?_, not_not.1 (hx₀' _)⟩
    have h : (fst X (testScheme (.of k F))).left q = x₀.left ((testHom _).left _) :=
      congrArg (fun f : testScheme (.of k F) ⟶ X => f.left _) (lift_fst _ _)
    exact (congrArg (· ∈ V) h).mpr (hx₀ _)
  obtain ⟨U, hU, hqU, hUW⟩ := exists_isAffineOpen_mem_and_subset hq
  have : Nonempty U := ⟨⟨q, hqU⟩⟩
  let B := chartRing Y U
  have hB : IsDomain B := inferInstanceAs (IsDomain Γ(Y.left, U))
  let i : testScheme B ⟶ Y := affineChart hU
  obtain ⟨f, hf⟩ : ∃ f : CommAlgCat.of k F ⟶ B, testHom f = i ≫ snd X (testScheme (.of k F)) := by
    obtain ⟨φ, hφ⟩ := (algSpec.fullyFaithful.map_bijective _ _).2
      (i ≫ snd X (testScheme (.of k F)))
    exact ⟨φ.unop, hφ⟩
  have hi : lift (i ≫ fst X (testScheme (.of k F))) (testHom f) = i := by
    rw [hf]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  have hiU (p) : i.left p ∈ U := hU.range_fromSpec.le ⟨p, rfl⟩
  obtain ⟨l, hl⟩ := exists_lift_graphsComplement (x := z) i fun p => (hUW (hiU p)).2
  refine ⟨V, hV, s, hs, B, hB, f, i ≫ fst X (testScheme (.of k F)), fun p _ => (hUW (hiU p)).1,
    ?_, l ≫ σ, ?_, fun b hb S hS => ?_⟩
  · rw [hi]
    exact isOpenImmersion_affineChart hU
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hσ).trans (hl.trans hi.symm))
  -- rational points in the open on which a function is not zero
  have hb' : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)).Nonempty :=
    ⟨⊥, fun h => hb (Submodule.mem_bot B |>.1 h)⟩
  have : IsOpenImmersion i.left := isOpenImmersion_affineChart hU
  have hS' := (CurveBridge.finite_compl_of_nonempty g (i.left ''ᵁ PrimeSpectrum.basicOpen b)
    (hb'.image _)).union hS
  obtain ⟨x₁, -, hx₁⟩ := exists_constantPoint F ⟨_, hxV⟩ hS'
  let c : testScheme (.of k F) ⟶ Y :=
    lift (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x₁) (𝟙 _)
  have hc (p) : ∃ p' ∈ PrimeSpectrum.basicOpen b, i.left p' = c.left p :=
    not_not.1 fun h => hx₁ p (.inl ⟨trivial, h⟩)
  obtain ⟨y, hy⟩ := exists_affineChart_factor hU c fun p => by
    obtain ⟨p', -, h⟩ := hc p
    exact h ▸ hiU p'
  have hy' : testHom y ≫ i = c := hy
  refine ⟨x₁, y, ?_, ?_, fun h => ?_, fun p => ?_⟩
  · have h : testHom (f ≫ y) = testHom (𝟙 (CommAlgCat.of k F)) := by
      rw [PuncturedDiscData.testHom_comp, hf, reassoc_of% hy', PuncturedDiscData.testHom_id]
      exact lift_snd _ _
    exact Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h)
  · rw [reassoc_of% hy']
    exact lift_fst _ _
  · obtain ⟨p', hp', h'⟩ := hc (IsLocalRing.closedPoint F)
    have h1 : i.left ((testHom y).left (IsLocalRing.closedPoint F)) = i.left p' :=
      (congrArg (fun f : testScheme (.of k F) ⟶ Y => f.left _) hy').trans h'.symm
    rw [← i.left.isOpenEmbedding.injective h1] at hp'
    exact hp' (show y.hom b ∈ (IsLocalRing.closedPoint F).asIdeal from h ▸ zero_mem _)
  · rw [hi, hy']
    exact fun h => hx₁ p (.inr h)

end SatakeTheory.CoarseFunctor

end
