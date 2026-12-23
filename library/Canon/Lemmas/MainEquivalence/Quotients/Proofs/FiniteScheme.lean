import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Crystals on finite schemes

A finite scheme over an algebraically closed field has finitely many points, all of them rational.
The crystals on it are the families of crystals on these points.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_pi'_schemeInverse`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsTheory

namespace SatakeTheory.MainEquivalence

/-- A map from the spectrum of a ring to a finite discrete space is given by complete orthogonal
idempotents. -/
theorem exists_idempotents_of_discreteTopology {R Z I : Type*} [CommRing R] [TopologicalSpace Z]
    [DiscreteTopology Z] [Fintype I] {p : PrimeSpectrum R → Z} (hp : Continuous p) (x : I ≃ Z) :
    ∃ e : I → R, CompleteOrthogonalIdempotents e ∧ ∀ i q, e i ∉ q.asIdeal ↔ p q = x i := by
  choose e he hq using fun i =>
    PrimeSpectrum.isClopen_iff.1 ((isClopen_discrete {x i}).preimage hp)
  have hm (i q) : e i ∉ q.asIdeal ↔ p q = x i := (Set.ext_iff.1 (hq i) q).symm
  exact ⟨e, .of_existsUnique_notMem he fun q => ⟨x.symm (p q), (hm _ q).2 (by simp), fun i hi => by
    simp [(hm i q).1 hi]⟩, hm⟩

/-- A finite scheme over an algebraically closed field has finitely many points, all rational. -/
theorem exists_points_of_isFinite {K : Type u} [Field K] [IsAlgClosed K] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (CommRingCat.of K)) [IsFinite f] :
    ∃ (n : ℕ) (e : Fin n ≃ Z) (x : Fin n → (Spec (CommRingCat.of K) ⟶ Z)),
      DiscreteTopology Z ∧ (∀ i, x i ≫ f = 𝟙 _) ∧ (∀ i q, x i q = e i) ∧
        ∀ x', x' ≫ f = 𝟙 _ → ∃ i, x i = x' := by
  have : IsLocallyArtinian Z := .of_locallyQuasiFinite f
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  have : Finite Z := finite_of_compact_of_discrete
  let e := (Finite.equivFin Z).symm
  refine ⟨_, e, fun i => pointOfClosedPoint f (e i) (isClosed_discrete _), inferInstance,
    fun i => pointOfClosedPoint_comp _ _ _, fun i q => pointOfClosedPoint_apply _ _ _ _,
    fun x' hx' => ⟨e.symm (x' (IsLocalRing.closedPoint K)), ext_of_apply_closedPoint_eq f
      (pointOfClosedPoint_comp _ _ _) hx' ?_⟩⟩
  exact (pointOfClosedPoint_apply _ _ _ _).trans (e.apply_symm_apply _)

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals on a finite scheme over an algebraically closed field** are families of crystals on
its finitely many points. -/
theorem exists_isEquivalence_pi'_schemeInverse {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {Z : Over (Spec (CommRingCat.of k))}
    (b : Z ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))) [IsFinite b.left] :
    ∃ (n : ℕ) (x : Fin n → (_ ⟶ Z)), (∀ i, x i ≫ b = 𝟙 _) ∧
      (∀ x', x' ≫ b = 𝟙 _ → ∃ i, x i = x') ∧
        (Functor.pi' fun i => schemeInverse (x i)).IsEquivalence := by
  let B := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let f : Z.left ⟶ Spec (CommRingCat.of K) := b.left
  have : IsFinite f := ‹IsFinite b.left›
  obtain ⟨n, e, x', _, hx, hxe, hx'⟩ := exists_points_of_isFinite f
  let x : Fin n → (B ⟶ Z) := fun i => Over.homMk (x' i) ((congrArg (x' i ≫ ·) (Over.w b).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B.hom) (hx i)).trans (Category.id_comp _))))
  have hx (i) : x i ≫ b = 𝟙 B := Over.OverMorphism.ext (hx i)
  refine ⟨n, x, hx, fun x'' h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hx' x''.left (congrArg CommaMorphism.left h)
    exact ⟨i, Over.OverMorphism.ext hi⟩
  have hcl : ∀ i, IsClosedImmersion (x i).left := fun i => by
    have : IsClosedImmersion ((x i).left ≫ b.left) := by
      rw [← Over.comp_left, hx, Over.id_left]
      infer_instance
    exact IsClosedImmersion.of_comp (x i).left b.left
  let P := Scheme.schemePoints (CommRingCat.of k)
  refine Tori.isEquivalence_pi'_sheafPullback (k := k)
    (fun i => ClassicalPrestack.ofFunctorMap (P.map (x i)))
    (fun i z z' _ _ => bijective_map_ofFunctorMap _ (fun A a b h => ?_) z z')
    (fun i j z z' _ hz ⟨φ⟩ => ?_) (fun a ha => ?_)
  · have := hcl i
    have : Mono (x i) := Over.mono_of_mono_left _
    exact (cancel_mono (x i)).1 h
  · have : Nontrivial z'.1 := hz
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum z'.1) := inferInstance
    have h := congrArg (fun g : (algSpec (CommRingCat.of k)).obj (op z'.1) ⟶ Z => g.left q) φ.2
    exact e.injective ((hxe i _).symm.trans (h.trans (hxe j _)))
  · let p : (algSpec (CommRingCat.of k)).obj (op a.1) ⟶ Z := a.2
    obtain ⟨ε, hε, hm⟩ := exists_idempotents_of_discreteTopology
      (R := a.1) (p := fun q => p.left q) p.left.continuous e
    refine ⟨n, ε, hε, fun l c φ hc hl => ?_⟩
    have : AlgebraicGeometry.IsReduced
        (unop ((algSpec (CommRingCat.of k)).rightOp.obj c.1)).left :=
      have : _root_.IsReduced c.1 := hc
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of c.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (x l) c.2 (by
      rintro _ ⟨q, rfl⟩
      have h := congrArg (fun g : (algSpec (CommRingCat.of k)).obj (op c.1) ⟶ Z => g.left q) φ.2
      refine ⟨IsLocalRing.closedPoint K, (hxe l _).trans (Eq.trans ?_ h)⟩
      refine ((hm l (PrimeSpectrum.comap φ.1.hom.toRingHom q)).1 fun hq => ?_).symm
      exact (Ideal.ne_top_iff_one _).1 q.2.ne_top (hl ▸ hq))
    exact ⟨l, (P.obj B).elementsMk c.1 t, ⟨eqToHom (Sigma.ext rfl (heq_of_eq ht))⟩⟩

end SatakeTheory.MainEquivalence

end
