import Canon.Lemmas.MainEquivalence.Hecke.ChangedMaps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopDegrees
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Crystals that vanish over open parts, and loops

Let a half-twisted crystal vanish over an open part of the stack of bundles.  It vanishes at the
bundles that loops make of a given one if the open part contains the bundles over the ground field
whose degrees differ from those of the given one by no more than the poles of the loops.

## Main results

* `SatakeTheory.MainEquivalence.IsChangedBy.ofBorelDegree`: bundles over the ground field.
* `SatakeTheory.MainEquivalence.vanishesAtChanges_of_isOpenPart`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement ClassicalLanglands MonoidalCategory
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (map_eq_top_of_forall_point)
open _root_.MainEquivalence (HasBorelDegree ofBorelDegree)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H] [Algebra.FiniteType k H]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

include hG

/-- **The degrees of bundles over the ground field** that loops make of a bundle of given degree. -/
theorem IsChangedBy.ofBorelDegree {P Q : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
    {σ : PointSection P x} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {ψ : P.algebra ⟶ Q.algebra}
    {g : LoopGroup k H Q.algebra} (h : IsChangedBy hV hs hx σ ψ g)
    (hQ : Function.Bijective (algebraMap k Q.algebra)) {d : Λ →+ ℤ} (hP : HasBorelDegree T P d)
    (hg : ∀ {U : FDComod.{u, u} k H} [Simple U] {χ : Λ}, T.IsHighestWeight U χ →
      ∀ (ξ : U →ₗ[k] k) (v : U), ∀ i < -l χ,
        (PositiveGradedBialgebra.pointHom g (FDComod.coeffMap U ξ v)).coeff i = 0) :
    ofBorelDegree T {d' | ∀ {U : FDComod.{u, u} k H} [Simple U] {χ y : Λ},
      T.IsHighestWeight U χ → FDComod.weightSpace T.torus U y ≠ ⊥ → d' y ≤ d y + l χ} Q := by
  let e : Q.algebra ≅ .of k k :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k _) hQ).symm
  have : Algebra.FiniteType k Q.algebra := .of_surjective (Algebra.ofId k _) hQ.2
  obtain ⟨E, m, e', d', hE, hm, hd', hle⟩ := h.exists_hasBorelDegree hG e.hom hP (b := l)
    fun hU ξ v i hi => (congrArg e.hom.hom (hg hU ξ v i hi)).trans (map_zero e.hom.hom)
  obtain ⟨n, -, -⟩ := (bunStack X (hopfGroup k H)).exists_factor m (𝟙 Q) (e' ≫ e.inv)
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hm).trans e.hom_inv_id)).symm)
  exact ⟨E, d'.toIntLinearMap, hle, hE, hd', ⟨n⟩⟩

/-- **Crystals that vanish over an open part** do so at the bundles changed by loops if the open
part contains the bundles over the ground field of the degrees that these can have. -/
theorem vanishesAtChanges_of_isOpenPart {L : StackLine (bunStack X (hopfGroup k H))}
    {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X} {σ : PointSection P.point x}
    {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {U U' : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : (bunStack X (hopfGroup k H)).IsOpenPart U)
    (hU' : (bunStack X (hopfGroup k H)).IsOpenPart U')
    (h : ∀ W : BunPoint X (hopfGroup k H), Function.Bijective (algebraMap k W.algebra) → U W →
      ∃ d : Module.Dual ℤ Λ, HasBorelDegree T W d.toAddMonoidHom ∧
        ofBorelDegree T {d' | ∀ {V : FDComod.{u, u} k H} [Simple V] {χ y : Λ},
          T.IsHighestWeight V χ → FDComod.weightSpace T.torus V y ≠ ⊥ → d' y ≤ d y + l χ} ≤ U')
    (hP : U P.point) (hF : ZeroOver {y | U' (SquareRootPoint.point y)} ((ofHalfTwisted L).obj F)) :
    VanishesAtChanges T l σ hV hs hx F where
  isZero {w _ ψ g} hc {K _ _ _} e hg := by
    let q : w.point.algebra ⟶ .of k (w.point.algebra ⧸ RingHom.ker e.hom) :=
      CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
    let E : BunPoint X (hopfGroup k H) := ⟨_, w.point.torsor.pullback (X ◁ testHom q)⟩
    let m : w.point ⟶ E := { map := q, torsor := .ofPullback _ _ }
    suffices hE : U' E from isZero_schemeInverse_chartRestriction (fun f h => hU'.of_hom f h) hF m
      hE (CommAlgCat.ofHom (Ideal.kerLiftAlg e.hom))
    have : Algebra.FiniteType k ((bunStack X (hopfGroup k H)).p.obj E) :=
      inferInstanceAs (Algebra.FiniteType k (w.point.algebra ⧸ RingHom.ker e.hom))
    obtain ⟨J, hJ⟩ := hU'.exists_ideal E
    refine (hJ E (𝟙 E)).2 (map_eq_top_of_forall_point (J := ⊤) (fun y f hy _ => (hJ y f).1 ?_) (𝟙 E)
      (Ideal.map_top _))
    let B : BunPoint X (hopfGroup k H) :=
      ⟨y.algebra, P.point.torsor.pullback (X ◁ testHom (ψ ≫ q ≫ f.map))⟩
    let u : P.point ⟶ B := { map := ψ ≫ q ≫ f.map, torsor := .ofPullback _ _ }
    have hx' : ⊤ ≤ (testHom u.map ≫ x).left ⁻¹ᵁ V := fun _ _ => hx trivial
    obtain ⟨d, hd, hle⟩ := h B hy (hU.of_hom u hP)
    exact hle _ ((hc.map u (m ≫ f) rfl hx' (ψ' := 𝟙 _) (Category.comp_id _)).ofBorelDegree hG hy hd
      fun hχ ξ v i hi => (congrArg f.map.hom (Ideal.Quotient.eq_zero_iff_mem.2
        (RingHom.mem_ker.2 (hg hχ ξ v i hi)))).trans (map_zero f.map.hom))

end SatakeTheory.MainEquivalence

end
