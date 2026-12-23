import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GenericLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldsOfModels
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.LocalRoots

/-!
# Crystals on the Grassmannian are seen at fields

A point of the Beilinson–Drinfeld Grassmannian with a square root of its relative determinant comes,
smooth locally, from one over an algebra of finite type: its chain of bundles does, and over a
neighbourhood the relative determinant is free, so that it has a root.  So a crystal on the
Grassmannian is zero if every point over a field has an extension under which it vanishes.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `MainEquivalence.holdsSmoothLocally_hasModel`: points of finite type.
* `MainEquivalence.isSeenAtFields_grassmannianRoots`: crystals on the Grassmannian.
* `MainEquivalence.isSeenAtFields_grassmannianFibre`: crystals on its fibre at a rational point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral LanglandsTheory
open LanglandsTheory.GrassmannianModels
open SatakeTheory.OneLabel (HoldsSmoothLocally)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- Near a prime the chain of a point of the Grassmannian comes, with its trivialisation, from a
point over an algebra of finite type. -/
theorem exists_chainHom_near (hH : IsReductive k H) (A : RootedGrassmannianPoint k H X n)
    (p : PrimeSpectrum A.point.chain.algebra) :
    ∃ g : A.point.chain.algebra, g ∉ p.asIdeal ∧
      ∀ {B : RootedGrassmannianPoint k H X n} (φ : A ⟶ B),
      IsUnit (φ.hom.chain.map.hom g) → ∃ (a : RootedGrassmannianPoint k H X n)
        (f : ChainPoint.Hom a.point.chain B.point.chain)
        (ho : f.operation = eqToHom (a.operation_eq.trans B.operation_eq.symm)),
        Algebra.FiniteType k a.point.chain.algebra ∧ FrameMaps.RespectsFrames f ho := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨S, C, F, hop, hal, hS, hF₁, -, hF⟩ := exists_chain_model hμ A
  have hC : (colour C.operation).isHecke = true := hop ▸ A.isHecke
  obtain ⟨s, hs, hs'⟩ := exists_frame_of_frameDescends F (L := Set.univ) (L' := Set.univ)
    (ChainPoint.startNode hC) (ChainPoint.startNode A.isHecke) (t := A.frame) hF
    (lift_nodes_of_eqToHom hop hF₁ hC A.isHecke).1.symm
  have : Subsingleton (RootSet C.operation) := hop ▸ TrivialGroupChain.subsingleton_rootSet A
  obtain ⟨g, hg, h⟩ := SatakeTheory.exists_rooted_near hH C
    (PrimeSpectrum.comap F.map.hom.toRingHom p)
  refine ⟨F.map.hom g, hg, fun {B} φ hu => ?_⟩
  obtain ⟨Q, hQ, m, f, hm, hf, e, hfin⟩ : ∃ (Q : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (hQ : Q.operation = A.point.chain.operation) (m : ChainPoint.Hom C Q)
      (f : ChainPoint.Hom Q B.point.chain), IsUnit (m.map.hom g) ∧
        f.operation = eqToHom (hQ.trans (A.operation_eq.trans B.operation_eq.symm)) ∧
          m.comp f = F.comp φ.hom.chain ∧ Algebra.FiniteType k Q.algebra := by
    let ι : C.algebra ⟶ CommAlgCat.of k (Localization.Away g) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k C.algebra (Localization.Away g))
    have hι : IsUnit (ι.hom g) := IsLocalization.Away.algebraMap_isUnit g
    have hz (y : Submonoid.powers g) : IsUnit ((F.map ≫ φ.hom.chain.map).hom y) := by
      obtain ⟨_, j, rfl⟩ := y
      rw [map_pow]
      exact hu.pow j
    have hψ : ι ≫ CommAlgCat.ofHom (IsLocalization.liftAlgHom hz) = F.map ≫ φ.hom.chain.map :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.lift_eq _ _)
    obtain ⟨f, ⟨hf₁, hf₂, hf₃⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
      (LanglandsSpectral.ChainPoint.toPush C F.operation ι) (F.comp φ.hom.chain)
      φ.hom.chain.operation _ rfl hψ
    have : Algebra.FiniteType k C.algebra := by
      rw [hal]
      exact (Subalgebra.fg_iff_finiteType S).1 hS
    have hfin : Algebra.FiniteType k (Localization.Away g) :=
      .trans ‹_› (IsLocalization.finiteType_of_monoid_fg (.powers g) _)
    exact ⟨LanglandsSpectral.ChainPoint.push C F.operation ι, rfl,
      LanglandsSpectral.ChainPoint.toPush C F.operation ι, f, hι, hf₁.trans φ.operation_eq, hf₃,
      hfin⟩
  have : Subsingleton (RootSet Q.operation) := hQ ▸ TrivialGroupChain.subsingleton_rootSet A
  obtain ⟨w, rfl⟩ := h m hm
  have ha := hQ.trans A.operation_eq
  have hw : (colour w.chain.operation).isHecke = true := hQ ▸ A.isHecke
  have h₀ := start_le_lift hC A.isHecke (hop ▸ A.not_precedes) F.operation
  have h₁ := start_le_lift hC hw (hop ▸ A.not_precedes) m.operation
  have h₂ := start_le_lift hw B.isHecke (hQ ▸ A.not_precedes) f.operation
  have key {l : ChainPoint.Hom C B.point.chain} (hl : l = F.comp φ.hom.chain)
      (h : (ChainPoint.startNode hC).around Set.univ ≤
        ((ChainPoint.startNode B.isHecke).around Set.univ).lift l.operation) :
      B.frame ≫ (ChainPoint.pushTorsor l h).hom =
        functionsTestHom X (ChainPoint.pushDiscHom l h.1) ≫ s := by
    subst hl
    refine (congrArg (B.frame ≫ ·) (ChainPoint.pushTorsor_comp F φ.hom.chain h₀
      (start_le_lift A.isHecke B.isHecke A.not_precedes _) h).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ.frame_eq).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs' h₀)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) ?_)
    exact ChainPoint.functionsTestHom_comp _ _ _ rfl
  have h₃ := start_le_lift hC B.isHecke (hop ▸ A.not_precedes) (m.comp f).operation
  obtain ⟨t, ht, ht'⟩ := exists_section_lift (ChainPoint.functionsTestHom_comp _ _ _ rfl)
    (ChainPoint.pushTorsor m h₁) (ChainPoint.pushTorsor f h₂) B.frame B.frame_proj s hs
    ((congrArg (B.frame ≫ ·) (ChainPoint.pushTorsor_comp m f h₁ h₂ h₃)).trans (key e h₃))
  exact ⟨⟨w, ha, t, ht⟩, f, hf, hfin, ht'⟩

/-- **Points of the Grassmannian come from points of finite type** smooth locally. -/
theorem holdsSmoothLocally_hasModel (hH : IsReductive k H) :
    HoldsSmoothLocally fun b : (grassmannianGerbe k H X n).obj =>
      ∃ a : (grassmannianGerbe k H X n).obj,
        Algebra.FiniteType k ((grassmannianGerbe k H X n).p.obj a) ∧ Nonempty (a ⟶ b) := by
  intro A p
  obtain ⟨g, hg, h⟩ := exists_chainHom_near hH A.obj p
  obtain ⟨B, φ, hu, hφ, q, rfl⟩ := SatakeTheory.exists_map_isUnit A p hg
  obtain ⟨a, f, ho, ha, hf⟩ := h φ.hom hu
  let a' : (grassmannianGerbe k H X n).obj := ⟨a, Grassmannian.hasBaseChanges_point hH a⟩
  obtain ⟨C, m, l, -, hm, r, rfl⟩ :=
    exists_smooth_grassmannianHom hH (BasedFunctor.id _) (a := a') (c := B) f ho hf q
  refine ⟨C, φ ≫ m, ⟨a', ha, ⟨l⟩⟩, ?_, r, ?_⟩
  · rw [(grassmannianGerbe k H X n).p.map_comp]
    exact hφ.comp hm
  · rw [(grassmannianGerbe k H X n).p.map_comp]
    rfl

/-- **Crystals on the Grassmannian are seen at fields.** -/
theorem isSeenAtFields_grassmannianRoots (hH : IsReductive k H) (n : ℕ) :
    IsSeenAtFields (grassmannianGerbe k H X n) :=
  isSeenAtFields_of_models (holdsSmoothLocally_hasModel hH)

/-- **Crystals on the affine Grassmannian are seen at fields.** -/
theorem isSeenAtFields_grassmannianFibre (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (hH : IsReductive k H) : IsSeenAtFields (grassmannianGerbeAt (H := H) x) := by
  refine isSeenAtFields_of_models fun b p => ?_
  obtain ⟨c, m, ⟨a, ha, ⟨f⟩⟩, hm⟩ := (holdsSmoothLocally_hasModel hH).comp
    (grassmannianGerbeAt.inclusion x) (fun {_ _} m ⟨a, ha, ⟨f⟩⟩ => ⟨a, ha, ⟨f ≫ m⟩⟩) b p
  let W := grassmannianGerbe k H X 0
  obtain ⟨y, -, l, -, hy, hl, -⟩ := SatakeTheory.MainEquivalence.exists_factor_subalgebra f
    (B := (W.p.map f).hom.range) ((Subalgebra.fg_iff_finiteType _).2
      (.of_surjective _ (W.p.map f).hom.rangeRestrict_surjective)) le_rfl
  have hx : RootedGrassmannianPoint.IsAt x y := fun j => by
    obtain ⟨i, -, rfl⟩ := (UnitLocus.le_lift_eqToHom _ l.hom.operation_eq y.obj.isHecke
      c.obj.obj.isHecke).2.2.2 (Set.mem_univ j)
    refine eq_of_testHom_comp_eq_of_injective l.hom.hom.chain.map hl
      ((l.hom.hom.chain.points_eq i).symm.trans ((c.property i).trans ?_))
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  exact ⟨c, m, ⟨⟨y, hx⟩, hy, ⟨ObjectProperty.homMk l⟩⟩, hm⟩

end MainEquivalence
