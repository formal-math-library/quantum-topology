import Canon.Lemmas.MainEquivalence.CasselmanShalika.BorelArcs
import Canon.Lemmas.MainEquivalence.Hecke.InducedClass
import Canon.Lemmas.MainEquivalence.HighestParts.SplitPoints
import Canon.Lemmas.MainEquivalence.Push.Frames
import Canon.Lemmas.MainEquivalence.Push.UniversalPush

/-!
# Bundles for the Borel subgroup with a push are points of Whittaker orbits

Let the section of a type for the maximal torus have its zeros at points of a curve whose graphs do
not meet, with multiplicities `n i`, and let the cocharacter `ν` of the contraction of the Borel
subgroup be regular and dominant. Then there is a universal bundle for the Borel subgroup with this
type and a given push. It is a modification of the push at the points, and its classes for the whole
group are the universal points of the Whittaker orbits of `n i • ν`. All modifications for the whole
group with classes in these orbits come from such bundles.

## Main results

* `SatakeTheory.MainEquivalence.exists_universal_pushes`: **the universal bundle.**
* `SatakeTheory.MainEquivalence.exists_pushes_of_hasClass`: modifications with classes in the orbits.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OpenWindow HopfAlgebra.BorelTorus TensorProduct
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- Loops of a closed subgroup have one class if they differ by an arc of the group. -/
theorem loopTorsorClass_eq_iff_of_surjective {k H H' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FinitePresentation k H']
    {κ : H →ₐc[k] H'} (hκ : Function.Surjective κ) {A : CommAlgCat.{u} k}
    {g g' : LoopGroup k H' A} :
    loopTorsorClass k H' A g = loopTorsorClass k H' A g' ↔
      (Points.comap κ g)⁻¹ * Points.comap κ g' ∈ (ArcGroup.toLoopGroup k H A).range := by
  rw [OneLabel.loopTorsorClass_eq_iff, ← map_inv, ← map_mul, OneLabel.comap_mem_range_iff hκ]
  exact exists_congr fun a => eq_inv_mul_iff_mul_eq.symm

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

variable (P) in
/-- The closed immersion of the Borel subgroup, on functions. -/
abbrev borelMap : H →ₐc[k] H ⧸ P.borel :=
  Bialgebra.Quotient.mkBialgHom (R := k) P.borel

variable (P) in
/-- The cocharacter of the Borel subgroup, on functions. -/
abbrev borelCocharacter (ν : Λ →+ ℤ) : H ⧸ P.borel →ₐc[k] AddMonoidAlgebra k ℤ :=
  (AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction

variable {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {ν : Λ →+ ℤ}

section Loops

include hev htor

theorem comap_constantLoop (A : CommAlgCat.{u} k) (m : ℕ) : Points.comap (borelMap P)
    (constantLoop k (H ⧸ P.borel) A
      (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m)) =
        constantLoop k H A (P.loopPoint (m • ν)) := by
  have h : Points.comap (borelMap P)
      (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν)) = P.loopPoint ν := rfl
  have h' : Points.comap (borelMap P)
      (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m) =
        P.loopPoint (m • ν) := by
    rw [map_pow, h, P.loopPoint_eq_tpow hev htor, P.loopPoint_eq_tpow hev htor, ofAdd_nsmul,
      map_pow]
  rw [← h']
  rfl

variable {b : D.P.Base} {m : ℕ} {S : Type u} [CommRing S] [Algebra k S] {A : CommAlgCat.{u} k}
  {h : ArcGroup k (H ⧸ P.borel)
    (MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i (m • ν)) (0 : Λ →+ ℤ)) S)}
  (hh : Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) _ h) *
    constantLoop k H (.of k _) (P.loopPoint (m • ν + 0)) =
      constantLoop k H (.of k _) (P.loopPoint (m • ν)) * D.orbitPoint b _ 0 S)

include hh

/-- The universal points of the orbits are those of arcs of the Borel subgroup. -/
theorem comap_map_arc
    (q : MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i (m • ν)) (0 : Λ →+ ℤ)) S →ₐ[k] A) :
    Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A
      (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom q) h) * constantLoop k (H ⧸ P.borel) A
        (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m)) =
      constantLoop k H A (P.loopPoint (m • ν)) *
        pointsMap k H (mapCoeffAlgHom q) (D.orbitPoint b _ 0 S) := by
  have e := congrArg (pointsMap k H (mapCoeffAlgHom q)) hh
  rw [map_mul, map_mul, add_zero] at e
  rw [map_mul, comap_constantLoop hev htor]
  have h₁ : pointsMap k H (mapCoeffAlgHom q) (constantLoop k H (.of k _) (P.loopPoint (m • ν))) =
      constantLoop k H A (P.loopPoint (m • ν)) := map_constantLoop k H (CommAlgCat.ofHom q) _
  have h₂ : ArcGroup.toLoopGroup k (H ⧸ P.borel) A
      (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom q) h) =
        pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom q) (ArcGroup.toLoopGroup k (H ⧸ P.borel) _ h) :=
    congr($((arcGroupToLoopGroup k (H ⧸ P.borel)).naturality (CommAlgCat.ofHom q)) h)
  rw [h₁] at e
  rw [h₂]
  exact e

variable [Algebra.Smooth k H]

/-- Arcs of the Borel subgroup times `t ^ (m ν)` have the class of a universal point if they differ
from it by an arc of the group. -/
theorem loopTorsorClass_map_arc_eq_iff
    (q : MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i (m • ν)) (0 : Λ →+ ℤ)) S →ₐ[k] A)
    (h' : ArcGroup k (H ⧸ P.borel) A) :
    loopTorsorClass k (H ⧸ P.borel) A (ArcGroup.toLoopGroup k (H ⧸ P.borel) A
      (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom q) h) * constantLoop k (H ⧸ P.borel) A
        (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m)) =
      loopTorsorClass k (H ⧸ P.borel) A (ArcGroup.toLoopGroup k (H ⧸ P.borel) A h' *
        constantLoop k (H ⧸ P.borel) A
          (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m)) ↔
    (constantLoop k H (.of k A) (P.loopPoint (m • ν)) *
        pointsMap k H (mapCoeffAlgHom q) (D.orbitPoint b _ 0 S))⁻¹ *
          (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A h') *
            constantLoop k H (.of k A) (P.loopPoint (m • ν + 0))) ∈
              (ArcGroup.toLoopGroup k H A).range := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  rw [loopTorsorClass_eq_iff_of_surjective (κ := borelMap P) Ideal.Quotient.mk_surjective,
    comap_map_arc hev htor hh, map_mul, comap_constantLoop hev htor, add_zero]
  rfl

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The classes of a modification for the Borel subgroup, in the whole group. -/
theorem hasClass_induced_of_arc {B : BunPoint X P.borelGroup} {F : FramedPoint B} {I : Type u}
    [Fintype I]
    {q : MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i (m • ν)) (0 : Λ →+ ℤ)) S →ₐ[k] A}
    {y : I → (testScheme B.algebra ⟶ X)} {M : Modification A y B.torsor}
    (hM : F.HasClass M (loopTorsorClass k (H ⧸ P.borel) A (ArcGroup.toLoopGroup k (H ⧸ P.borel) A
      (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom q) h) * constantLoop k (H ⧸ P.borel) A
        (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ m)))) :
    (F.induced P.borelInclusion).HasClass (M.induced P.borelInclusion) (loopTorsorClass k H A
      (constantLoop k H A (P.loopPoint (m • ν)) * pointsMap k H (mapCoeffAlgHom q)
        (D.orbitLoop b (fun i => D.P.root' i (m • ν)) 0 S))) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have h₁ := hM.induced (r := borelMap P)
  rw [comap_map_arc hev htor hh] at h₁
  have h₂ : D.orbitPoint b (fun i => D.P.root' i (m • ν)) 0 S =
      D.orbitLoop b (fun i => D.P.root' i (m • ν)) 0 S := by
    rw [CellDatum.orbitPoint, ofAdd_zero, map_one]
    exact (congrArg _ (map_one _)).trans (mul_one _)
  rw [h₂] at h₁
  exact h₁

end Loops

variable [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type u} [Fintype I]

include hev htor in
/-- A modification for the whole group with classes of arcs of the Borel subgroup is induced. -/
theorem isPush_induced_of_hasClass {B : BunPoint X P.borelGroup} {F : I → FramedPoint B}
    (hF : AreApart fun i => (F i).point) {n : I → ℕ} {A : CommAlgCat.{u} k}
    {M : Modification A (fun i => (F i).point) B.torsor}
    {N : Modification A (fun i => (F i).point) (inducedAlong P.borelInclusion B.torsor)}
    (hb : N.map = M.map) {h : I → ArcGroup k (H ⧸ P.borel) A}
    (hM : ∀ i, (F i).HasClass M (loopTorsorClass k (H ⧸ P.borel) A
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) A (h i) * constantLoop k (H ⧸ P.borel) A
        (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ n i))))
    (hN : ∀ i, ((F i).induced P.borelInclusion).HasClass N (loopTorsorClass k H A
      (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A (h i)) *
        constantLoop k H A (P.loopPoint (n i • ν))))) :
    N.IsPush (AlgHom.id k A) (M.induced P.borelInclusion) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine (isPush_iff_class_eq (F := fun i => (F i).induced P.borelInclusion) hF hN
    (fun i => (hM i).induced (r := borelMap P)) (𝟙 A)).2 ⟨(AlgHom.id_comp _).trans hb, fun i => ?_⟩
  rw [map_mul, comap_constantLoop hev htor]
  exact congr($((torsorGrassmannian (hopfGroup k H)).map_id A) _)

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {c : Contraction P.borelGroup}
  {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' (groupMap r))
  (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
    P.torusRestriction))
  {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} [IsIso t.base]
  {E₀ : BundlesOfType X (groupMap r) V₀} (F : I → FramedPoint E₀.right)
  (hF : AreApart fun i => (F i).point) {n : I → ℕ}
  (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).HasZeros
    fun i : Σ i, Fin (n i) => (F i.1).point)
  (hs : ∀ i, (F i).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
    (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)) (n i))

include hev htor hc' hc hcν hF hz hs

/-- **Modifications for the whole group** whose classes are those of arcs of the Borel subgroup
times `t ^ (n i • ν)` come from bundles with the given push. -/
theorem exists_pushes_of_hasClass {A : CommAlgCat.{u} k}
    (N : Modification A (fun i => (F i).point) (inducedAlong P.borelInclusion E₀.right.torsor))
    (hN : ∀ i, ∃ h : ArcGroup k (H ⧸ P.borel) A, ((F i).induced P.borelInclusion).HasClass N
      (loopTorsorClass k H A (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) A h) *
          constantLoop k H A (P.loopPoint (n i • ν))))) :
    ∃ (z : (t.pushes c E₀).Elements)
      (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) z.2.base.hom))
        (E₀.right.torsor.pullback (offToBase _ z.2.base.hom)) z.1.right.torsor)
      (f : A ≅ z.1.right.algebra), z.2.map.IsOffMap _ a ∧ N.IsPush f.hom.hom
        ((⟨z.2.base.hom, z.1.right.torsor, a⟩ : Modification _ (fun i => (F i).point)
          E₀.right.torsor).induced P.borelInclusion) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  choose h hh using hN
  obtain ⟨S, τ, p, a, hp, ha, hcl⟩ := exists_push_of_arcs hc' hc F hF hz hs hcν N.map h
  refine ⟨(t.pushes c E₀).elementsMk (StructuredArrow.mk τ) p, a, Iso.refl _, @ha, ?_⟩
  exact isPush_induced_of_hasClass hev htor hF (congrArg (fun f => f.hom) hp).symm hcl hh

variable [CharZero k] [Finite ι] [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  (hν : ∀ j ∈ b.support, 0 < D.P.root' j ν) (hn : ∀ i, 0 < n i)

include hroot hlpos hpos hH hr hν hn

/-- **The universal bundle for the Borel subgroup with a given push** at points apart is a tuple of
universal points of Whittaker orbits. -/
theorem exists_universal_pushes :
    ∃ (z : (t.pushes c E₀).Elements)
      (e : CommAlgCat.of k (MvPolynomial (Σ i, D.OrbitIndex b (fun j => D.P.root' j (n i • ν))
        (0 : Λ →+ ℤ)) E₀.right.algebra) ≅ z.1.right.algebra)
      (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) z.2.base.hom))
        (E₀.right.torsor.pullback (offToBase _ z.2.base.hom)) z.1.right.torsor),
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k E₀.right.algebra _) ≫ e.hom = z.2.base ∧
      (∀ z' : (t.pushes c E₀).Elements, Algebra.FiniteType k z'.1.right.algebra →
        _root_.IsReduced z'.1.right.algebra → Nonempty (Unique (z ⟶ z'))) ∧
      z.2.map.IsOffMap _ a ∧
      ∀ i, ((F i).induced P.borelInclusion).HasClass
        ((⟨z.2.base.hom, z.1.right.torsor, a⟩ : Modification _ (fun i => (F i).point)
          E₀.right.torsor).induced P.borelInclusion)
        (loopTorsorClass k H _ (constantLoop k H _ (P.loopPoint (n i • ν)) *
          pointsMap k H (mapCoeffAlgHom (e.hom.hom.comp
            ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k)))
              (D.orbitLoop b (fun j => D.P.root' j (n i • ν)) 0 E₀.right.algebra))) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  choose h hh using fun i =>
    exists_arc_orbitPoint R hev htor hpos (n i • ν) 0 E₀.right.algebra
  obtain ⟨S, τ, p, a, hp, ha, hcl, hu⟩ := exists_universal_push_of_arcs hc' hc F hF hz hs hcν h
    (fun {A} φ _ _ i h' => by
      let : Algebra E₀.right.algebra A := φ.toRingHom.toAlgebra
      have : IsScalarTower k E₀.right.algebra A := .of_algebraMap_eq' φ.comp_algebraMap.symm
      obtain ⟨f, hf, hfu⟩ := existsUnique_orbitPoint_of_arc R hroot hev htor hlpos hpos
        (ν := n i • ν) (κ := 0)
        (fun j hj => (nsmul_pos (hν j hj) (hn i).ne').trans_eq (map_nsmul _ _ _).symm)
        (fun j _ => (map_zero (D.P.root' j)).ge) (S := E₀.right.algebra) (A := A) h'
      have key := loopTorsorClass_map_arc_eq_iff hev htor (hh i) (h' := h')
      refine ⟨f.restrictScalars k, ⟨AlgHom.ext f.commutes, (key _).2 hf⟩, fun f' ⟨h₁, h₂⟩ => ?_⟩
      exact congrArg (AlgHom.restrictScalars k) (hfu { f' with commutes' := DFunLike.congr_fun h₁ }
        ((key f').1 h₂))) fun {E} p i =>
      nonempty_pointSection_of_push hH hr hc' p (F i) ((hs i).push p.map_comp_base)
  refine ⟨(t.pushes c E₀).elementsMk (StructuredArrow.mk τ) p, Iso.refl _, a,
    (Category.comp_id _).trans hp.symm, @hu, @ha, fun i => ?_⟩
  exact hasClass_induced_of_arc hev htor (hh i) (hcl i)

end SatakeTheory.MainEquivalence
