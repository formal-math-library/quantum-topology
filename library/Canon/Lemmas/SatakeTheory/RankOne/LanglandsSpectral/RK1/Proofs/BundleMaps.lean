import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointValue
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FamilyTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.RigidifiedTerminal

/-!
# Maps of line bundles with connection and their values at a rational point

Let `A` and `A'` be bundles with connection of rank one on a smooth projective curve and `p` a
rational point.  A map from the trivial torsor to the torsor of `A` at `p` over the inclusion of
the parameters is the same as a point of `A` over the section along `p`.  Maps `A ⟶ A'` over one
map of parameters that agree at `p` are equal, and every map can be changed by a translation into
one that carries given trivialisations at `p` into each other.

## Main results

* `LanglandsSpectral.exists_point_of_morphism`
* `LanglandsSpectral.hom_eq_of_rationalPoint`
* `LanglandsSpectral.exists_hom_carrying_points`
* `LanglandsSpectral.exists_hom_carrying_trivialisations`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal SatakeTheory.RankOne.LanglandsStatement
open HopfAlgebra SatakeTheory.RankOne.HopfAlgebra HopfAlgebra.AffineTorsor
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {A A' : LocalSystemPoint X (multiplicativeGroup k)}

/-- A map to the torsor at the rational point over the inclusion gives a point over the section. -/
theorem exists_point_of_morphism
    (E : (trivialTorsorsFunctor k (LaurentPolynomial k)).obj A.toBunPoint.algebra ⟶
      (connectionTorsors k (LaurentPolynomial k) X).obj (A, rationalPoint p))
    (hE : E.base = CommAlgCat.ofHom (groundInclusion A.toBunPoint.algebra)) :
    ∃ (e : Hom (groundInclusion A.toBunPoint.algebra)
        (AffineTorsor.trivial k (LaurentPolynomial k) A.toBunPoint.algebra)
        (rationalRestriction p A).torsor)
      (σ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot),
      σ ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra) ∧
      CarriesPoint p A e σ ∧ e.toAlgHom = E.map.toAlgHom := by
  let e : Hom (groundInclusion A.toBunPoint.algebra)
      (AffineTorsor.trivial k (LaurentPolynomial k) A.toBunPoint.algebra)
      (rationalRestriction p A).torsor :=
    ⟨E.map.toAlgHom, E.map.isEquivariant, fun b => (E.map.map_algebraMap b).trans (congrArg
      (fun z : A.toBunPoint.algebra ⟶ pointValues (rationalPoint p) A.toBunPoint.algebra =>
        algebraMap (pointValues (rationalPoint p) A.toBunPoint.algebra)
          (rationalRestriction p A).torsor.A (z.hom b)) hE)⟩
  obtain ⟨σ, hσ, hc⟩ := exists_point p A e
  exact ⟨e, σ, hσ, hc, rfl⟩

omit [CharZero k] in
/-- Maps of bundles with one map of parameters that agree at a point over the section are
equal. -/
theorem hom_eq_of_point {m m' : A ⟶ A'} (hmap : m.toBunHom.map = m'.toBunHom.map)
    {σ : parameters A'.toBunPoint.algebra ⟶ A'.toBunPoint.torsor.tot}
    (hσ : σ ≫ A'.toBunPoint.torsor.proj = sectionAlong p (parameters A'.toBunPoint.algebra))
    (h : σ ≫ m.toBunHom.torsor.hom = σ ≫ m'.toBunHom.torsor.hom) : m = m' := by
  obtain ⟨⟨g, t⟩, hc⟩ := m
  obtain ⟨⟨g', t'⟩, hc'⟩ := m'
  obtain rfl : g = g' := hmap
  obtain rfl : t = t' :=
    SchemeTorsor.rigidifiedMap_eq hσ (surjective_app_snd_left p _ ⊤) h
  rfl

/-- **Maps agreeing at the rational point are equal**, if the target is trivial there. -/
theorem hom_eq_of_rationalPoint {m m' : A ⟶ A'} (hmap : m.toBunHom.map = m'.toBunHom.map)
    (E' : (trivialTorsorsFunctor k (LaurentPolynomial k)).obj A'.toBunPoint.algebra ⟶
      (connectionTorsors k (LaurentPolynomial k) X).obj (A', rationalPoint p))
    (hE' : E'.base = CommAlgCat.ofHom (groundInclusion A'.toBunPoint.algebra))
    (h : (transportedMap m (𝟙 (rationalPoint p))).toAlgHom =
      (transportedMap m' (𝟙 (rationalPoint p))).toAlgHom) : m = m' := by
  obtain ⟨-, σ, hσ, ⟨s, -, -, hs⟩, -⟩ := exists_point_of_morphism p E' hE'
  have := isIso_groundInclusion (k := k) A'.toBunPoint.algebra
  refine hom_eq_of_point p hmap hσ
    ((cancel_epi (algHomEquivSpec (groundInclusion A'.toBunPoint.algebra))).1 ?_)
  have key : ∀ n : A ⟶ A', algHomEquivSpec (groundInclusion A'.toBunPoint.algebra) ≫ σ ≫
      n.toBunHom.torsor.hom = algHomEquivSpec s ≫
        algHomEquivSpec (transportedMap n (𝟙 (rationalPoint p))).toAlgHom ≫
          (rationalRestriction p A).point := fun n =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.toBunHom.torsor.hom) hs.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec s ≫ ·)
        (transportedMap_rationalPoint p n).symm)))
  exact (key m).trans ((congrArg (fun t => algHomEquivSpec s ≫ algHomEquivSpec t ≫
    (rationalRestriction p A).point) h).trans (key m').symm)

omit [IsAlgClosed k] [CharZero k] in
/-- **Every map can be translated into one carrying given points over the section into each
other.** -/
theorem exists_hom_carrying_points (m : A ⟶ A')
    {σ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra))
    {σ' : parameters A'.toBunPoint.algebra ⟶ A'.toBunPoint.torsor.tot}
    (hσ' : σ' ≫ A'.toBunPoint.torsor.proj = sectionAlong p (parameters A'.toBunPoint.algebra)) :
    ∃ m' : A ⟶ A', m'.toBunHom.map = m.toBunHom.map ∧
      σ' ≫ m'.toBunHom.torsor.hom =
        (algSpec (CommRingCat.of k)).map m.toBunHom.map.op ≫ σ := by
  let h := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op
  have hp : (σ' ≫ m.toBunHom.torsor.hom) ≫ A.toBunPoint.torsor.proj =
      (h ≫ σ) ≫ A.toBunPoint.torsor.proj := by
    refine ((Category.assoc _ _ _).trans
      (congrArg (σ' ≫ ·) m.toBunHom.torsor.isPullback.w)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X ◁ h) hσ')).trans ?_
    exact (SchemeTorsor.sectionAlong_whiskerLeft p h).trans
      ((congrArg (h ≫ ·) hσ).symm.trans (Category.assoc _ _ _).symm)
  obtain ⟨g, hg⟩ := SchemeTorsor.exists_act_eq A.toBunPoint.torsor hp
  obtain ⟨a, ha⟩ := SchemeTorsor.exists_translation A'.toBunPoint.torsor
    (snd X (parameters A'.toBunPoint.algebra) ≫ g) (whiskerLeft_id X _)
  have w : X ◁ 𝟙 (parameters A'.toBunPoint.algebra) ≫ X ◁ h = X ◁ h :=
    (MonoidalCategory.whiskerLeft_comp X _ h).symm.trans (congrArg (X ◁ ·) (Category.id_comp h))
  refine ⟨⟨⟨m.toBunHom.map, a.compOver m.toBunHom.torsor w⟩,
    (SchemeTorsor.commutes_translation g ha A'.connection).compOver m.comm w
      ((congrArg (firstOver X ◁ ·) (Category.id_comp h).symm).trans
        (MonoidalCategory.whiskerLeft_comp _ _ h)) _ _⟩, rfl, ?_⟩
  change σ' ≫ a.hom ≫ m.toBunHom.torsor.hom = _
  rw [ha, Category.assoc, m.toBunHom.torsor.act_hom, comp_lift_assoc, comp_lift_assoc,
    lift_fst_assoc, lift_snd, Category.comp_id, reassoc_of% hσ']
  refine Eq.trans ?_ hg
  refine congrArg (· ≫ A.toBunPoint.torsor.act) (congrArg (lift _) ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
    (CartesianMonoidalCategory.lift_snd _ _))).trans (Category.id_comp g)

/-- **Every map can be translated into one carrying given trivialisations at the rational point
into each other.** -/
theorem exists_hom_carrying_trivialisations (m : A ⟶ A')
    (E : (trivialTorsorsFunctor k (LaurentPolynomial k)).obj A.toBunPoint.algebra ⟶
      (connectionTorsors k (LaurentPolynomial k) X).obj (A, rationalPoint p))
    (hE : E.base = CommAlgCat.ofHom (groundInclusion A.toBunPoint.algebra))
    (E' : (trivialTorsorsFunctor k (LaurentPolynomial k)).obj A'.toBunPoint.algebra ⟶
      (connectionTorsors k (LaurentPolynomial k) X).obj (A', rationalPoint p))
    (hE' : E'.base = CommAlgCat.ofHom (groundInclusion A'.toBunPoint.algebra)) :
    ∃ m' : A ⟶ A', m'.toBunHom.map = m.toBunHom.map ∧
      E ≫ (connectionTorsors k (LaurentPolynomial k) X).map
          ((m', 𝟙 (rationalPoint p)) : (A, rationalPoint p) ⟶ (A', rationalPoint p)) =
        (trivialTorsorsFunctor k (LaurentPolynomial k)).map m.toBunHom.map ≫ E' := by
  obtain ⟨e, σ, hσ, hc, he⟩ := exists_point_of_morphism p E hE
  obtain ⟨e', σ', hσ', hc', he'⟩ := exists_point_of_morphism p E' hE'
  obtain ⟨m', hmap, hm⟩ := exists_hom_carrying_points p m hσ hσ'
  refine ⟨m', hmap, LocallyTrivialTorsor.Hom.ext ?_ ?_⟩
  · change E.base ≫ CommAlgCat.ofHom _ = m.toBunHom.map ≫ E'.base
    rw [hE, hE', hmap]
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft _ _)
  · have key := carriesPoint_naturality p m' (σ := σ) (σ' := σ') (by rw [hm, hmap]) hc hc'
    rw [he, he'] at key
    rw [← hmap]
    exact key

end SatakeTheory.RankOne.LanglandsSpectral
