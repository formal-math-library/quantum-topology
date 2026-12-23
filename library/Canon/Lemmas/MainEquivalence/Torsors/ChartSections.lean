import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.MainEquivalence.Torsors.ConstantDiscs
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction
import Canon.Lemmas.SatakeTheory.Factorisation.DiscCover
import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces

/-!
# Bundles with sections over two charts

The disc around points of a curve that do not move is cut by an open subset of the curve into the
discs around the points in it and around the others.  So a family of bundles that has sections over
two charts of the curve has sections over all such discs.

## Main results

* `MainEquivalence.exists_isPieces_constantDisc`: the two pieces of a disc.
* `MainEquivalence.hasConstantSections_of_charts`: sections over discs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SatakeTheory SatakeTheory.Factorisation
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A disc over the curve times the spectrum of an algebra, as a point of the curve. -/
theorem comp_fst_eq_discCurvePoint {D : PuncturedDiscData X} {R : CommAlgCat.{u} k}
    {φ : R ⟶ D.algebra}
    {u : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme R} (hu : IsDiscToCurve D φ u) :
    u ≫ CartesianMonoidalCategory.fst X _ = discCurvePoint D := by
  have h := (exists_isDiscToCurve D).choose_spec.comp_testHom φ
  rw [Category.comp_id] at h
  rw [LanglandsSpectral.discToCurve_eq hu h, Category.assoc,
    CartesianMonoidalCategory.whiskerLeft_fst]
  rfl

/-- Maps that agree at the residue field of a point agree at the point. -/
private theorem apply_eq {S Y : Scheme.{u}} {f g : S ⟶ Y} {z : S}
    (e : S.fromSpecResidueField z ≫ f = S.fromSpecResidueField z ≫ 𝟙 S ≫ g) : f z = g z := by
  let y : Spec (S.residueField z) := IsLocalRing.closedPoint (S.residueField z)
  have h := congr($e y)
  rwa [Category.id_comp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at h

/-- **A disc around constant points is cut by an open subset** of the curve. -/
theorem exists_isPieces_constantDisc {D : PuncturedDiscData X}
    (hD : ∀ q ∈ D.points, ∃ x, ∀ t, q.left t = x) (U : X.left.Opens) :
    ∃ (E : Bool → PuncturedDiscData X) (f : ∀ b, D ⟶ E b),
      IsPieces (fun b => functionsTestHom X (f b)) ∧ (∀ q ∈ (E true).points, ⊤ ≤ q.left ⁻¹ᵁ U) ∧
        ∀ q ∈ (E false).points, ∀ t, q.left t ∉ U := by
  classical
  obtain ⟨R, s, p, hp⟩ := D
  choose x hx using hD
  let c (q : testScheme R ⟶ X) : Bool := decide (∀ t, q.left t ∈ U)
  let t (b : Bool) : Finset (testScheme R ⟶ X) := s.filter (c · = b)
  let v (b : Bool) : Finset (testScheme R ⟶ X) := p.filter (c · = b)
  have hv (b) : v b ⊆ t b := Finset.filter_subset_filter _ hp
  have hc (q) (hq : q ∈ t true) : ⊤ ≤ q.left ⁻¹ᵁ U := fun z _ =>
    of_decide_eq_true (Finset.mem_filter.1 hq).2 z
  have hc' (q) (hq : q ∈ t false) (z) : q.left z ∉ U := fun h => by
    obtain ⟨hs, hn⟩ := Finset.mem_filter.1 hq
    exact of_decide_eq_false hn fun z' => by rwa [hx q hs, ← hx q hs z]
  have hs (q) : q ∈ s ↔ ∃ b, q ∈ t b := by simp [t]
  have hne {a b : Bool} (hab : a ≠ b) {q q'} (hq : q ∈ t a) (hq' : q' ∈ t b) (z) :
      q.left z ≠ q'.left z := fun e => by
    cases a <;> cases b
    · exact hab rfl
    · exact hc' q hq z (e ▸ hc q' hq' (Set.mem_univ z))
    · exact hc' q' hq' z (e ▸ hc q hq (Set.mem_univ z))
    · exact hab rfl
  let f (b : Bool) : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, t b, v b, hv b⟩ :=
    { map := 𝟙 R
      exists_eq := fun q hq => ⟨q, Finset.mem_of_mem_filter _ hq, by
        rw [PuncturedDiscData.testHom_id, Category.id_comp]⟩
      mem_punctured := fun q hq => by
        rw [PuncturedDiscData.testHom_id, Category.id_comp]
        by_cases h : c q = b
        · exact Or.inl (Finset.mem_filter.2 ⟨hq, h⟩)
        · exact Or.inr fun z i e => hne h (Finset.mem_filter.2 ⟨hp hq, rfl⟩) i.2 z (apply_eq e) }
  have hoff' (a b : Bool) (hab : a ≠ b) (q) (hq : q ∈ t a) (q') (hq' : q' ∈ t b) :
      LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) q'.left :=
    fun z i e => hne hab.symm hq' hq z (apply_eq e)
  refine ⟨fun b => ⟨R, t b, v b, hv b⟩, f, ⟨fun b => ?_, fun z => ?_, fun {a b z z'} e => ?_⟩, hc,
    hc'⟩
  · exact isOpenImmersion_puncturedPiece hs hoff' f (fun _ => rfl) b
  · exact exists_mem_puncturedPiece hs hoff' (fun b => Finset.filter_subset _ _) f (fun _ => rfl) z
  · exact eq_of_puncturedPiece_eq hs hoff' f (fun _ => rfl) e

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {P : BunPoint X G}

/-- A section over a chart gives sections over discs in it. -/
private theorem exists_section {A : Type u} [CommRing A] [Algebra k A]
    {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion ι.left] {U : X.left.Opens}
    (hU : (U : Set X.left) ⊆ Set.range ι.left)
    {e : (Spec (.of (P.algebra ⊗[k] A))).asOver (Spec (.of k)) ⟶ P.torsor.tot}
    (he : e ≫ P.torsor.proj = prodChart ι P.algebra) {D : PuncturedDiscData X}
    (hD : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ U) {φ : P.algebra ⟶ D.algebra}
    {u : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme P.algebra}
    (hu : IsDiscToCurve D φ u) : ∃ s, s ≫ P.torsor.proj = u := by
  have hr : Set.range (discCurvePoint D).left ⊆ Set.range ι.left := by
    rintro _ ⟨t, rfl⟩
    exact hU (le_preimage_discCurvePoint hD (Set.mem_univ t))
  let l : testScheme (functionsFunctor.obj D) ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift ι.left (discCurvePoint D).left hr) (by
      rw [← Over.w ι, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hl : l ≫ ι = discCurvePoint D := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  have hp := isPullback_prodChart ι P.algebra
  have h := (comp_fst_eq_discCurvePoint hu).trans hl.symm
  exact ⟨hp.lift u l h ≫ e, by rw [Category.assoc, he]; exact hp.lift_fst u l h⟩

/-- **Bundles with sections over two charts** have sections over discs around constant points. -/
theorem hasConstantSections_of_charts (C : TwoChartCover X.hom)
    {e₀ : (Spec (.of (P.algebra ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ P.torsor.tot}
    (h₀ : e₀ ≫ P.torsor.proj = C.chart₀ P.algebra)
    {e₁ : (Spec (.of (P.algebra ⊗[k] C.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶ P.torsor.tot}
    (h₁ : e₁ ≫ P.torsor.proj = C.chart₁ P.algebra) : HasConstantSections P :=
  fun {D} hD φ u hu => by
  obtain ⟨E, f, hp, ht, hf⟩ := exists_isPieces_constantDisc hD C.U₀
  have := C.isOpenPair_ι.left
  have := C.isOpenPair_ι.right
  have hs (b : Bool) : ∃ s, s ≫ P.torsor.proj = functionsTestHom X (f b) ≫ u := by
    cases b
    · refine exists_section (U := C.U₁) C.isAffineOpen₁.range_fromSpec.ge h₁
        (fun q hq t _ => ?_) (hu.functionsTestHom_comp (f false))
      exact (C.sup_eq_top.ge (Set.mem_univ (q.left t))).resolve_left (hf q hq t)
    · exact exists_section (U := C.U₀) C.isAffineOpen₀.range_fromSpec.ge h₀ ht
        (hu.functionsTestHom_comp (f true))
  choose s hs using hs
  obtain ⟨g, hg⟩ := hp.exists_desc s
  exact ⟨g, hp.hom_ext fun b => by rw [← Category.assoc, hg, hs]⟩

end MainEquivalence

end
