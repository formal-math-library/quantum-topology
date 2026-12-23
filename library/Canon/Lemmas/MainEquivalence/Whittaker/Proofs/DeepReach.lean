import Canon.Lemmas.MainEquivalence.Levels.BundleCharts
import Canon.Lemmas.MainEquivalence.Levels.LevelFrames
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepVersal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint

/-!
# Deep families reach every family

Every family of bundles with sections on the disc at a rational point is, smooth locally on its
base and up to arcs that are the unit to a given order, an inverse image of a deep family with a
square root of a given line.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsRootedPoint.surjective_comap`: square roots exist smooth
  locally.
* `SatakeTheory.MainEquivalence.exists_isDeep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement Opposite SatakeTheory.CoarseFunctor
open scoped MonObj PowerSeries

/-- **Square roots exist smooth locally**: the point with a universal generator of a root covers. -/
theorem SatakeTheory.CoarseFunctor.Presentation.IsRootedPoint.surjective_comap {k : Type u}
    [CommRing k] {X : ClassicalPrestack k} {L : StackLine X} {a : X.obj} {b : SquareRootPoint L}
    {m : a ⟶ b.point} {δ : b.root} (h : Presentation.IsRootedPoint m δ) :
    Function.Surjective (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  intro p
  obtain ⟨x, φ, hφ⟩ := exists_dual_apply_notMem (M := L.module a) p
  let K := p.asIdeal.ResidueField
  obtain ⟨a', n, e, hn⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) K))
  have hgen : Submodule.span (X.p.obj a') {L.map n x} = ⊤ :=
    span_singleton_eq_top (σ := (X.p.map n).hom.toRingHom) _ (L.map_smul _) (L.span_range_map _) x φ
      (by
        rw [hn]
        exact (isUnit_iff_ne_zero.2 fun h => hφ (Ideal.algebraMap_residueField_eq_zero.1 h)).map
          e.hom.hom.toRingHom)
  obtain ⟨g, ⟨hg, -⟩, -⟩ := h.existsUnique (Q := .ofGenerator a' _ hgen) n (1 : X.p.obj a')
    Ideal.span_singleton_one
  let g' : b.point ⟶ a' := g.point
  have e₁ : X.p.map m ≫ X.p.map g' ≫ e.inv =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) K) := by
    rw [← Functor.map_comp_assoc, show m ≫ g' = n from hg, hn, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have e₂ : PrimeSpectrum.comap (algebraMap (X.p.obj a) K) ⊥ = p :=
    PrimeSpectrum.ext (Ideal.ext fun r => Ideal.algebraMap_residueField_eq_zero)
  exact ⟨PrimeSpectrum.comap (X.p.map g' ≫ e.inv).hom.toRingHom (⊥ : PrimeSpectrum K),
    (congrArg (fun z => PrimeSpectrum.comap z.hom.toRingHom (⊥ : PrimeSpectrum K)) e₁).trans e₂⟩

/-- The inverse image along a morphism is its target. -/
theorem ClassicalLanglands.OffPoint.exists_hom_push {k : Type u} [Field k]
    {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X} {P Q : OffPoint G C}
    {g g' : C.meet.obj (op Q.algebra) ⟶ G} (q : P ⟶ Q.move g) (h : g' = g) :
    ∃ e : Q.move g' ⟶ P.push q.map, e.map = 𝟙 Q.algebra := by
  subst h
  exact ⟨factor q (P.toPush q.map) (𝟙 _) (Category.comp_id _).symm, rfl⟩

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- **Every family is smooth locally an inverse image of a deep one**, up to arcs that are `1`
modulo `t ^ m`. -/
theorem exists_isDeep (hG : HopfAlgebra.IsReductive k H) (m : ℕ)
    (Q : OffPoint (hopfGroup k H) (pointCover ht)) :
    ∃ (P : OffPoint (hopfGroup k H) (pointCover ht)) (A : CommAlgCat.{u} k) (i : Q.algebra ⟶ A)
      (j : P.algebra ⟶ A) (c : ArcGroup k H A), Algebra.Smooth k P.algebra ∧ IsDeep L ht m P ∧
      i.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap i.hom.toRingHom) ∧
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : A⟦X⟧) ^ m})) c = 1 ∧
      (∃ e : (Q.push i).move (loopSection k H _ (ArcGroup.toLoopGroup k H A c)) ⟶ P.push j,
        e.map = 𝟙 A) ∧ Nonempty (RegluedRoot L P (𝟙 P.algebra) (loopSection k H _ 1)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨F⟩ := Glueing.nonempty Q
  obtain ⟨a, c, p, r, ha, ha', hp, hp'⟩ := exists_smooth_bunChart hG F.toBun
  -- a chart with a root, and the family over it
  obtain ⟨b, n, δ, hδ, hn⟩ := Presentation.exists_isRootedPoint L a
  obtain ⟨d, n', δ', hδ', hn'⟩ := Presentation.exists_isRootedPoint L c
  obtain ⟨g, -, -⟩ := hδ.existsUnique (r ≫ n') δ' hδ'.span_eq_top
  have : Algebra.Smooth k ((bunStack X (hopfGroup k H)).p.obj a) := ha
  have hb : Algebra.Smooth k ((bunStack X (hopfGroup k H)).p.obj b.point) := smooth_of_hom n hn
  have hb' := hasInfinitesimalLifting_of_smooth ha' n hn
  obtain ⟨P, M, v, hv, -, hP, hreach⟩ := exists_isVersal_glueing ht hb' m.succ_ne_zero
  -- the given family over the covering
  let A := d.point.algebra
  let l : F.toBun ⟶ d.point := p ≫ n'
  let i : Q.algebra ⟶ A := l.map
  obtain ⟨F'⟩ := Glueing.nonempty (Q.push i)
  obtain ⟨χ, -, -⟩ := (bunStack X (hopfGroup k H)).exists_factor l (F.hom F' (Q.toPush i)) (𝟙 A)
    (Category.comp_id _).symm
  obtain ⟨h, hh, q, -⟩ := hreach F' (g.point ≫ χ)
  obtain ⟨z, hz, hz'⟩ := exists_eq_of_mem_levelArcs m.le_succ hh
  refine ⟨P, A, i, q.map, z, ?_, isDeep_of_isVersal L ht ?_ m.le_succ hP, ?_, ?_, hz', ?_, ?_⟩
  · exact smooth_of_hom (V := bunStack X (hopfGroup k H)) v hv
  · exact isUnit_iff_ne_zero.2 two_ne_zero
  · exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hp).2.comp hn'
  · exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hp').2.comp hδ'.surjective_comap
  · exact OffPoint.exists_hom_push q ((loopSection_toLoopGroup k H A z).trans
      (congrArg (puncturedDiscInclusion k A ≫ ·) hz))
  · obtain ⟨b', β, e, hβ⟩ := b.exists_lift_iso v.map
    obtain ⟨ψ, hψ, -⟩ := (bunStack X (hopfGroup k H)).exists_factor v β.point e.hom hβ
    obtain ⟨D⟩ := Glueing.nonempty ((P.push (𝟙 P.algebra)).move (loopSection k H P.algebra 1))
    let o : P.push (𝟙 P.algebra) ⟶ P :=
      OffPoint.factor (P.toPush (𝟙 P.algebra)) (𝟙 P) (𝟙 P.algebra) (Category.comp_id _).symm
    refine ⟨⟨b', D, D.hom M (OffPoint.moveTo o ?_) ≫ ψ, ?_⟩⟩
    · rw [show loopSection k H P.algebra 1 = 1 from algHomEquivSpec_one]
      exact MonObj.comp_one _
    · have : IsIso ψ.map := by
        rw [show ψ.map = e.hom from hψ]
        exact e.isIso_hom
      exact inferInstanceAs (IsIso (𝟙 P.algebra ≫ ψ.map))

end SatakeTheory.MainEquivalence

end
