import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.BundleMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Sections

/-!
# Sections of torsors on the classical points and the rational point

The classical points are all indices of the points of finite type and the rational point `p`, so a
section of torsors there over an algebra `R` is the family of torsors of a bundle with connection
over `R`, and its triviality at `p` is a trivialisation of the bundle at `p`.  For rank one on a
smooth projective curve maps of such sections that agree at `p` are equal, and every map can be
changed into one that is the identity at `p`.

## Main results

* `LanglandsSpectral.exists_bundle_of_indexSection`
* `LanglandsSpectral.indexSectionHom_eq`
* `LanglandsSpectral.exists_indexSectionHom_id_at_point`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

private def constProdHom {C D : Type*} [Category* C] [Category* D] {A B : C} (m : A ⟶ B) :
    Functor.prod' ((Functor.const D).obj A) (𝟭 D) ⟶
      Functor.prod' ((Functor.const D).obj B) (𝟭 D) where
  app x := (m, 𝟙 x)
  naturality _ _ _ := by ext <;> simp

private theorem isEquivalence_elementsMap {C : Type*} [Category* C] {F G : C ⥤ Type u} (α : F ⟶ G)
    [IsIso α] : (CategoryOfElements.map α).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (CategoryOfElements.map α) (CategoryOfElements.map (inv α))
    (eqToIso (InfinityCat.elementsMap_comp_eq_id α (inv α) (IsIso.hom_inv_id α)).symm)
    (eqToIso (InfinityCat.elementsMap_comp_eq_id (inv α) α
      (IsIso.inv_hom_id α)))).isEquivalence_functor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The classical points among the indices. -/
abbrev indexPoints : ReductionPoint X ⥤ Index (discreteReduction k) p :=
  toFinitePoints X ⋙ someFunctor (discreteReduction k) p

omit [CharZero k] in
/-- The classical points are all indices. -/
instance isEquivalence_indexPoints : (indexPoints p).IsEquivalence := by
  have : (toFinitePoints X).IsEquivalence := isEquivalence_elementsMap _
  have := isEquivalence_someFunctor (discreteReduction k) p
  exact inferInstanceAs ((toFinitePoints X ⋙ someFunctor (discreteReduction k) p).IsEquivalence)

private theorem comp_comp_eq {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] {F : A ⥤ B} {G : B ⥤ C} {P : C ⥤ D} {Q : D ⥤ E} {S : B ⥤ D}
    {T : A ⥤ E} (h : G ⋙ P = S) (hT : F ⋙ S ⋙ Q = T) : (F ⋙ G) ⋙ P ⋙ Q = T := by
  subst h
  exact hT

variable (R : CommAlgCat.{u} k)

omit [CharZero k] in
/-- Their values are the tensor products. -/
theorem indexPoints_values :
    indexPoints p ⋙ values (discreteReduction k) p R =
      Functor.prod' ((Functor.const _).obj R) (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  comp_comp_eq (someFunctor_pushed (discreteReduction k) p R) rfl

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

omit [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The rational point is the index of the rational point. -/
theorem exists_iso_ratIndex :
    Nonempty (ratIndex (discreteReduction k) p ≅ (indexPoints p).obj (rationalPoint p)) := by
  refine ⟨InducedCategory.isoMk (eqToIso (Sigma.ext rfl (heq_of_eq ?_)))⟩
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _))).symm

omit [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The values along maps from the index to the classical point are the inclusion. -/
theorem values_map_ratIndex
    (u : ratIndex (discreteReduction k) p ⟶ (indexPoints p).obj (rationalPoint p)) :
    (values (discreteReduction k) p R).map u = CommAlgCat.ofHom (groundInclusion R) := by
  have hu : u.hom.1.hom.hom = AlgHom.id k k := Subsingleton.elim (α := k →ₐ[k] k) _ _
  refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
  show (Algebra.TensorProduct.map (AlgHom.id k R) u.hom.1.hom.hom)
    ((Algebra.TensorProduct.rid k k R).symm r) = r ⊗ₜ 1
  rw [hu]
  exact (DFunLike.congr_fun Algebra.TensorProduct.map_id _).trans
    (Algebra.TensorProduct.rid_symm_apply k k r)

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The torsors of one bundle at the classical points. -/
abbrev bundleSection (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  Functor.prod' ((Functor.const _).obj A) (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X

variable {R}

/-- Composing with identifications of the ends. -/
theorem eqToHom_conj {C : Type*} [Category C] {a a' b b' : C} (h : a = a') (h' : a' = a)
    (g : b = b') (g' : b' = b) (φ : a ⟶ b) :
    eqToHom h ≫ (eqToHom h' ≫ φ ≫ eqToHom g) ≫ eqToHom g' = φ := by
  subst h g
  simp

omit [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k]
    [Algebra.FiniteType k H] in
/-- The inverse of an isomorphism over an identification is over the inverse one. -/
theorem map_inv_eq_eqToHom {a b : LocallyTrivialTorsor k H} (i : a ≅ b)
    {q : a.base = b.base} (h : (LocallyTrivialTorsor.forget k H).map i.hom = eqToHom q) :
    (LocallyTrivialTorsor.forget k H).map i.inv = eqToHom q.symm :=
  congrArg Iso.inv (show (LocallyTrivialTorsor.forget k H).mapIso i = eqToIso q from Iso.ext h)

omit [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k]
    [Algebra.FiniteType k H] in
/-- Composites of morphisms over identifications are over identifications. -/
theorem map_comp_eq_eqToHom {a b c : LocallyTrivialTorsor k H} {f : a ⟶ b} {g : b ⟶ c}
    {q : a.base = b.base} {r : b.base = c.base}
    (hf : (LocallyTrivialTorsor.forget k H).map f = eqToHom q)
    (hg : (LocallyTrivialTorsor.forget k H).map g = eqToHom r) :
    (LocallyTrivialTorsor.forget k H).map (f ≫ g) = eqToHom (q.trans r) := by
  rw [Functor.map_comp, hf, hg]
  exact eqToHom_trans q r

/-- **A section with trivial value at the rational point is that of a bundle trivialised there.** -/
theorem exists_bundle_of_indexSection
    (s : Index (discreteReduction k) p ⥤ LocallyTrivialTorsor k H)
    (hs : s ⋙ LocallyTrivialTorsor.forget k H = values (discreteReduction k) p R)
    (h : s.obj (ratIndex (discreteReduction k) p) = ProjectiveLine.trivialPoint H R)
    (u : ratIndex (discreteReduction k) p ⟶ (indexPoints p).obj (rationalPoint p)) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R))
      (c : P.ConnectionAlongFst) (η : bundleSection ⟨⟨R, P⟩, c⟩ ≅ indexPoints p ⋙ s)
      (E : (trivialTorsorsFunctor k H).obj R ⟶
        (connectionTorsors k H X).obj (⟨⟨R, P⟩, c⟩, rationalPoint p)),
      (∀ x, (LocallyTrivialTorsor.forget k H).map (η.hom.app x) =
        eqToHom (Functor.congr_obj ((congrArg (indexPoints p ⋙ ·) hs).trans
          (indexPoints_values p R)) x).symm) ∧
      E.base = CommAlgCat.ofHom (groundInclusion R) ∧
      E ≫ η.hom.app (rationalPoint p) = eqToHom h.symm ≫ s.map u := by
  have hS : (indexPoints p ⋙ s) ⋙ LocallyTrivialTorsor.forget k H = _ :=
    (congrArg (indexPoints p ⋙ ·) hs).trans (indexPoints_values p R)
  obtain ⟨⟨⟨R', P⟩, c⟩, hA, η, hη⟩ := exists_connectionTorsors_iso R (indexPoints p ⋙ s) hS
  obtain rfl : R' = R := hA
  let h₀ : (trivialTorsorsFunctor k H).obj R' = s.obj (ratIndex (discreteReduction k) p) := h.symm
  refine ⟨P, c, η, eqToHom h₀ ≫ s.map u ≫ η.inv.app (rationalPoint p), hη, ?_, ?_⟩
  · have e₁ : (LocallyTrivialTorsor.forget k H).map (eqToHom h₀) =
        eqToHom (congrArg (LocallyTrivialTorsor.forget k H).obj h₀) := eqToHom_map _ _
    have e₂ := Functor.congr_hom hs u
    have e₃ : (LocallyTrivialTorsor.forget k H).map (η.inv.app (rationalPoint p)) =
        eqToHom (Functor.congr_obj hS (rationalPoint p)) :=
      map_inv_eq_eqToHom (η.app (rationalPoint p)) (hη _)
    exact ((congrArg₂ (fun a b => a ≫ b) e₁ (congrArg₂ (fun a b => a ≫ b) e₂ e₃)).trans
      (eqToHom_conj _ _ _ _ _)).trans (values_map_ratIndex p R' u)
  · refine (Category.assoc _ _ _).trans (congrArg (eqToHom h₀ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (s.map u ≫ ·) (η.inv_hom_id_app _)).trans (Category.comp_id _))

/-- A transformation of the torsors of two bundles over the identity is that of a map. -/
theorem exists_hom_of_bundleSectionHom
    {P P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
    {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
    (θ : bundleSection ⟨⟨R, P⟩, c⟩ ⟶ bundleSection ⟨⟨R, P'⟩, c'⟩)
    (hθ : ∀ x, (LocallyTrivialTorsor.forget k H).map (θ.app x) = 𝟙 _) :
    ∃ m : (⟨⟨R, P⟩, c⟩ : LocalSystemPoint X _) ⟶ ⟨⟨R, P'⟩, c'⟩,
      m.toBunHom.map = 𝟙 R ∧ ∀ x, (connectionTorsors k H X).map
        ((m, 𝟙 x) : ((⟨⟨R, P⟩, c⟩ : LocalSystemPoint X _), x) ⟶ (⟨⟨R, P'⟩, c'⟩, x)) = θ.app x := by
  let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, P⟩, c⟩
  let A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, P'⟩, c'⟩
  have hb : ∀ z : ReductionPoint X, (θ.app z).base =
      CommAlgCat.ofHom (Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom (AlgHom.id k z.1.obj)) :=
    fun z => (hθ z).trans (CommAlgCat.hom_ext Algebra.TensorProduct.map_id.symm)
  let φ : ∀ z : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom (AlgHom.id k z.1.obj))
      (pointRestriction A z).torsor (pointRestriction A' z).torsor := fun z =>
    ⟨(θ.app z).map.toAlgHom, (θ.app z).map.isEquivariant, fun b =>
      ((θ.app z).map.map_algebraMap b).trans (congrArg
        (fun ψ : pointValues z R ⟶ pointValues z R =>
          algebraMap (pointValues z R) (pointRestriction A' z).torsor.A (ψ.hom b)) (hb z))⟩
  have hφ : IsNaturalFamily (A := A) (A' := A') (𝟙 R) φ := fun z z' f =>
    congrArg (fun ψ => ψ.map.toAlgHom) (θ.naturality f)
  obtain ⟨m, hm, hmθ⟩ := hφ.exists_hom
  refine ⟨m, hm, fun x => LocallyTrivialTorsor.Hom.ext ?_ (hmθ x)⟩
  exact (congrArg (fun e : R ⟶ R =>
    CommAlgCat.ofHom (Algebra.TensorProduct.map e.hom (AlgHom.id k x.1.obj))) hm).trans (hb x).symm

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (R : CommAlgCat.{u} k)
  (s s' : Index (discreteReduction k) p ⥤ LocallyTrivialTorsor k (LaurentPolynomial k))
  (hs : s ⋙ LocallyTrivialTorsor.forget k _ = values (discreteReduction k) p R)
  (hs' : s' ⋙ LocallyTrivialTorsor.forget k _ = values (discreteReduction k) p R)
  (h : s.obj (ratIndex (discreteReduction k) p) =
    ProjectiveLine.trivialPoint (LaurentPolynomial k) R)
  (h' : s'.obj (ratIndex (discreteReduction k) p) =
    ProjectiveLine.trivialPoint (LaurentPolynomial k) R)

include hs hs' h h' in
/-- **Maps of sections that agree at the rational point are equal.** -/
theorem indexSectionHom_eq (f g : s ⟶ s')
    (hf : ∀ i, (LocallyTrivialTorsor.forget k _).map (f.app i) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm))
    (hg : ∀ i, (LocallyTrivialTorsor.forget k _).map (g.app i) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm))
    (hfg : f.app (ratIndex (discreteReduction k) p) = g.app (ratIndex (discreteReduction k) p)) :
    f = g := by
  obtain ⟨u⟩ := exists_iso_ratIndex p
  obtain ⟨P, c, η, E, hη, hE, -⟩ := exists_bundle_of_indexSection p s hs h u.hom
  obtain ⟨P', c', η', E', hη', hE', -⟩ := exists_bundle_of_indexSection p s' hs' h' u.hom
  have hθ : ∀ (a : s ⟶ s'), (∀ i, (LocallyTrivialTorsor.forget k _).map (a.app i) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) →
      ∀ x, (LocallyTrivialTorsor.forget k _).map
        ((η.hom ≫ Functor.whiskerLeft (indexPoints p) a ≫ η'.inv).app x) = 𝟙 _ := by
    intro a ha x
    exact (map_comp_eq_eqToHom (hη x) (map_comp_eq_eqToHom (ha _)
      (map_inv_eq_eqToHom (η'.app x) (hη' x)))).trans rfl
  obtain ⟨mf, hmf, hmf'⟩ := exists_hom_of_bundleSectionHom _ (hθ f hf)
  obtain ⟨mg, hmg, hmg'⟩ := exists_hom_of_bundleSectionHom _ (hθ g hg)
  have hF : f.app ((indexPoints p).obj (rationalPoint p)) =
      g.app ((indexPoints p).obj (rationalPoint p)) := by
    rw [← cancel_epi (s.map u.hom), f.naturality, g.naturality, hfg]
  have e : mf = mg := by
    refine hom_eq_of_rationalPoint p (hmf.trans hmg.symm) E' hE' ?_
    refine congrArg (fun m => m.map.toAlgHom) ((hmf' (rationalPoint p)).trans
      (Eq.trans ?_ (hmg' (rationalPoint p)).symm))
    exact congrArg (fun z => η.hom.app (rationalPoint p) ≫ z ≫ η'.inv.app (rationalPoint p)) hF
  subst e
  have key : Functor.whiskerLeft (indexPoints p) f = Functor.whiskerLeft (indexPoints p) g := by
    have h₁ : η.hom ≫ Functor.whiskerLeft (indexPoints p) f ≫ η'.inv =
        η.hom ≫ Functor.whiskerLeft (indexPoints p) g ≫ η'.inv :=
      NatTrans.ext (funext fun x => (hmf' x).symm.trans (hmg' x))
    exact (cancel_mono η'.inv).1 ((cancel_epi η.hom).1 h₁)
  exact ((Functor.whiskeringLeft _ _ _).obj (indexPoints p)).map_injective key

include hs hs' h h' in
/-- **A map of sections can be changed into one that is the identity at the rational point.** -/
theorem exists_indexSectionHom_id_at_point (f : s ⟶ s')
    (hf : ∀ i, (LocallyTrivialTorsor.forget k _).map (f.app i) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) :
    ∃ g : s ⟶ s', (∀ i, (LocallyTrivialTorsor.forget k _).map (g.app i) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs' i).symm)) ∧
      g.app (ratIndex (discreteReduction k) p) = eqToHom (h.trans h'.symm) := by
  obtain ⟨u⟩ := exists_iso_ratIndex p
  obtain ⟨P, c, η, E, hη, hE, hEu⟩ := exists_bundle_of_indexSection p s hs h u.hom
  obtain ⟨P', c', η', E', hη', hE', hEu'⟩ := exists_bundle_of_indexSection p s' hs' h' u.hom
  have hθ : ∀ x, (LocallyTrivialTorsor.forget k _).map
      ((η.hom ≫ Functor.whiskerLeft (indexPoints p) f ≫ η'.inv).app x) = 𝟙 _ := by
    intro x
    exact (map_comp_eq_eqToHom (hη x) (map_comp_eq_eqToHom (hf _)
      (map_inv_eq_eqToHom (η'.app x) (hη' x)))).trans rfl
  obtain ⟨m₀, hm₀, -⟩ := exists_hom_of_bundleSectionHom _ hθ
  obtain ⟨m, hm, hmE⟩ := exists_hom_carrying_trivialisations p m₀ E hE E' hE'
  rw [hm₀] at hm hmE
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hmE
  let θ : bundleSection (⟨⟨R, P⟩, c⟩ : LocalSystemPoint X (multiplicativeGroup k)) ⟶
      bundleSection ⟨⟨R, P'⟩, c'⟩ := Functor.whiskerRight (constProdHom m) (connectionTorsors k _ X)
  let W := (Functor.whiskeringLeft _ _ (LocallyTrivialTorsor k (LaurentPolynomial k))).obj
    (indexPoints p)
  obtain ⟨g, hg⟩ : ∃ g : s ⟶ s', W.map g = η.inv ≫ θ ≫ η'.hom :=
    W.map_surjective _
  refine ⟨g, fun i => ?_, ?_⟩
  · let W' := (Functor.whiskeringLeft _ _ (CommAlgCat.{u} k)).obj (indexPoints p)
    have key : Functor.whiskerRight g (LocallyTrivialTorsor.forget k _) =
        eqToHom (hs.trans hs'.symm) := by
      refine W'.map_injective (NatTrans.ext (funext fun x => ?_))
      have hθx : (LocallyTrivialTorsor.forget k _).map (θ.app x) = 𝟙 _ :=
        CommAlgCat.hom_ext ((congrArg (fun e : R ⟶ R =>
          Algebra.TensorProduct.map e.hom (AlgHom.id k x.1.obj)) hm).trans
            Algebra.TensorProduct.map_id)
      change (LocallyTrivialTorsor.forget k _).map ((W.map g).app x) =
        (eqToHom (hs.trans hs'.symm)).app ((indexPoints p).obj x)
      rw [hg, eqToHom_app]
      exact (map_comp_eq_eqToHom (map_inv_eq_eqToHom (η.app x) (hη x))
        (map_comp_eq_eqToHom (hθx.trans (eqToHom_refl _ rfl).symm) (hη' x))).trans rfl
    exact (congrArg (fun n => NatTrans.app n i) key).trans (eqToHom_app _ i)
  · have h₁ : (eqToHom h.symm ≫ s.map u.hom) ≫ (W.map g).app (rationalPoint p) =
        eqToHom h'.symm ≫ s'.map u.hom := by
      have gen : ∀ {a b d e : LocallyTrivialTorsor k (LaurentPolynomial k)} (E : a ⟶ b) (i : b ≅ e)
          (φ : b ⟶ d), (E ≫ i.hom) ≫ i.inv ≫ φ = E ≫ φ := by simp
      exact (congrArg (· ≫ (W.map g).app (rationalPoint p)) hEu.symm).trans
        ((congrArg (fun n => (E ≫ η.hom.app (rationalPoint p)) ≫ NatTrans.app n (rationalPoint p))
          hg).trans ((gen E (η.app (rationalPoint p)) _).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ η'.hom.app (rationalPoint p)) hmE).trans hEu'))))
    have h₂ : (eqToHom h.symm ≫ g.app _) ≫ s'.map u.hom = eqToHom h'.symm ≫ s'.map u.hom := by
      rw [Category.assoc, ← g.naturality, ← Category.assoc]
      exact h₁
    rw [cancel_mono, eqToHom_comp_iff, eqToHom_trans] at h₂
    exact h₂

end SatakeTheory.RankOne.LanglandsSpectral
