import Canon.Lemmas.MainEquivalence.Isogeny.FieldClasses
import Canon.Lemmas.MainEquivalence.Isogeny.CommutingPoints
import Canon.Lemmas.MainEquivalence.Isogeny.SplitArcs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianEmbedding

/-!
# Maps of induced chains over algebraically closed fields

Over an algebraically closed field all bundles on the disc at a point have sections.  So a map of
the chains of modifications induced along a homomorphism comes from a map of the given chains if
arcs lift.  If they do so up to arcs that commute with the image, this holds up to automorphisms of
the source.

## Main results

* `MainEquivalence.exists_section_of_isAlgClosed`: sections over discs.
* `MainEquivalence.exists_map_eq_of_isAlgClosed`: maps of induced chains.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral FactorisationOperation
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.ChainMoves (Disc discMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (isogenyHom isIntegralHom_isogenyHom)
open LanglandsTheory (aroundAll exists_section_after_smooth_cover exists_mapOver_of_section)
open scoped MonObj

namespace MainEquivalence

section Torsors

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
  {P' : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Y}
  {Q' : SchemeTorsor (hopfGroup k H₁) Y'} {Q : SchemeTorsor (hopfGroup k H₂) Y'}

/-- A map of induced torsors with sections comes from the torsors if it takes the section of one to
that of the other moved by a point of the first group. -/
theorem exists_mapOver_along_eq (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P)
    {t : Y' ⟶ Q'.tot} (ht : t ≫ Q'.proj = 𝟙 Y') {u : Y' ⟶ P'.tot} (hu : u ≫ P'.proj = f)
    {n : MapOver f Q P} {b : Y' ⟶ hopfGroup k H₁}
    (h : (t ≫ v.hom) ≫ n.hom = lift (u ≫ w.hom) (b ≫ isogenyHom φ) ≫ P.act) :
    ∃ m : MapOver f Q' P', m.hom ≫ w.hom = v.hom ≫ n.hom := by
  obtain ⟨m, hm⟩ := exists_mapOver_of_section (P := P') (f := f) t ht (lift u b ≫ P'.act)
    (by rw [Category.assoc, P'.act_proj, lift_fst_assoc, hu])
  refine ⟨m, comp_hom_eq_of_section v w ht (h.trans ?_)⟩
  rw [hm, Category.assoc (lift u b)]
  refine Eq.trans ?_ (congrArg (lift u b ≫ ·) w.act_hom).symm
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

/-- A map of induced torsors with sections comes from the torsors, up to a point that commutes with
the image, if the points of the second group split. -/
theorem exists_mapOver_twistAlong_eq (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P)
    (hφ : ∀ a : Y' ⟶ hopfGroup k H₂, ∃ (b : Y' ⟶ hopfGroup k H₁) (z : Y' ⟶ hopfGroup k H₂),
      (b ≫ isogenyHom φ) * z = a ∧ CommutesWithImage φ z)
    {t : Y' ⟶ Q'.tot} (ht : t ≫ Q'.proj = 𝟙 Y') {u : Y' ⟶ P'.tot} (hu : u ≫ P'.proj = f)
    (n : MapOver f Q P) : ∃ z : Y' ⟶ hopfGroup k H₂, CommutesWithImage φ z ∧
      ∀ {z' : Y ⟶ hopfGroup k H₂} (hz : CommutesWithImage φ z'), f ≫ z' = z →
        ∃ m : MapOver f Q' P', m.hom ≫ (twistAlong w hz).hom = v.hom ≫ n.hom := by
  have e : ((t ≫ v.hom) ≫ n.hom) ≫ P.proj = (u ≫ w.hom) ≫ P.proj := by
    rw [Category.assoc, n.isPullback.w, Category.assoc, reassoc_of% v.hom_proj, reassoc_of% ht,
      Category.assoc, w.hom_proj, hu]
  obtain ⟨b, z, hb, hz⟩ := hφ (P.isPullback.lift _ _ e ≫ snd _ _)
  refine ⟨z, hz, fun {z'} hz' h => exists_mapOver_along_eq v (twistAlong w hz') ht hu (b := b) ?_⟩
  have h₁ : (t ≫ v.hom) ≫ n.hom = lift (u ≫ w.hom) ((b ≫ isogenyHom φ) * z) ≫ P.act := by
    refine (P.isPullback.lift_fst _ _ e).symm.trans (congrArg (· ≫ P.act) ?_)
    rw [hb]
    exact CartesianMonoidalCategory.hom_ext _ _
      ((P.isPullback.lift_snd _ _ _).trans (lift_fst _ _).symm) (lift_snd _ _).symm
  have h₂ := hz (𝟙 _) b
  rw [Category.id_comp] at h₂
  rw [h₁, ← h₂.eq, P.action.act_mul]
  refine congrArg (fun x => lift x (b ≫ isogenyHom φ) ≫ P.act) ?_
  change _ = u ≫ lift w.hom (P'.proj ≫ z') ≫ P.act
  rw [comp_lift_assoc, ← Category.assoc u P'.proj, hu, h]

end Torsors

/-- The discs at the nodes of a chain map to the disc around all points of another one if the points
are the same. -/
theorem exists_discMaps {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, w} X G}
    (g : ChainPoint.Hom A B) (hg : IsIso g.map) (hl : Function.Surjective (labelMap g.operation))
    (c : ChainNode B.operation) :
    ∃ p : ∀ n : ChainNode A.operation, Disc A n ⟶ Disc B (aroundAll c ∅),
      (∀ {n n' : ChainNode A.operation} (h : n ≤ n'), discMap h ≫ p n = p n') ∧
        functionsTestHom X (ChainPoint.liftDiscHom g.operation g.map g.points_eq
          (aroundAll c ∅)) ≫ p ((aroundAll c ∅).lift g.operation) = 𝟙 _ := by
  let D := (aroundAll c ∅).disc B.points
  have hD : D.punctured = ∅ := by simp [D, ChainNode.pointsAt]
  let p (n : ChainNode A.operation) : D ⟶ n.disc A.points :=
    { map := inv g.map
      exists_eq := fun q hq => by
        obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        obtain ⟨i, rfl⟩ := hl j
        refine ⟨B.points i, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩, ?_⟩
        rw [g.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
          PuncturedDiscData.testHom_id, Category.id_comp]
      mem_punctured := fun q hq => by
        simp [hD] at hq }
  exact ⟨fun n => functionsTestHom X (p n), fun h =>
    ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _),
    (ChainPoint.functionsTestHom_comp _ _ (𝟙 D) (IsIso.inv_hom_id g.map)).trans
      (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Bundles on discs have sections** over algebraically closed fields. -/
theorem exists_section_of_isAlgClosed {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (e : D.algebra ≅ CommAlgCat.of k K)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))) :
    ∃ s : testScheme (functionsFunctor.obj D) ⟶ P.tot, s ≫ P.proj = 𝟙 _ := by
  obtain ⟨W, j, hj, hj', h⟩ := exists_section_after_smooth_cover D hD P
  have : Nontrivial D.algebra := (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
  obtain ⟨p, -⟩ := hj' (Classical.arbitrary (PrimeSpectrum D.algebra))
  have : Nontrivial W := p.nontrivial
  obtain ⟨q, hq⟩ := exists_retraction_of_isAlgClosed e j hj
  obtain ⟨s, hs⟩ := h D (𝟙 _) hD q hq
  refine ⟨s, hs.trans ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact CategoryTheory.Functor.map_id (algSpec (CommRingCat.of k)) _

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : InducedBundles φ A} {S : InducedBundles φ B}

/-- **Maps of induced chains come from the chains** over algebraically closed fields, up to
automorphisms. -/
theorem exists_map_eq_of_isAlgClosed [Algebra.Smooth k H₁] (hφ : SplitsArcs φ X)
    (hi : IsIntegralHom (isogenyHom φ).left) {c : ChainNode B.operation}
    (hone : ((aroundAll c ∅).disc B.points).points.card = 1) (e : B.algebra ≅ CommAlgCat.of k K)
    (g : ChainPoint.Hom T.chain S.chain) (hg : IsIso g.map)
    (hl : Function.Surjective (labelMap g.operation)) :
    ∃ (m : ChainPoint.Hom A B) (a : ChainPoint.Hom T.chain T.chain), a.operation = 𝟙 _ ∧
      a.map = 𝟙 _ ∧ a.comp (InducedBundles.map T S m) = g := by
  have : _root_.IsReduced B.algebra :=
    isReduced_of_injective _ (CommAlgCat.algEquivOfIso e).injective
  have hD : ((aroundAll c ∅).disc B.points).punctured = ∅ := by simp [ChainNode.pointsAt]
  obtain ⟨p, hp, hd⟩ := exists_discMaps g hg hl c
  let d := functionsTestHom X
    (ChainPoint.liftDiscHom (A := A) (B := B) g.operation g.map g.points_eq (aroundAll c ∅))
  let n := (aroundAll c ∅).lift g.operation
  obtain ⟨t, ht⟩ := exists_section_of_isAlgClosed hD e (B.torsor (aroundAll c ∅))
  obtain ⟨u, hu⟩ := exists_section_of_isAlgClosed hD e ((A.torsor n).pullback d)
  obtain ⟨z, hz, h⟩ := exists_mapOver_twistAlong_eq (S.along (aroundAll c ∅)) (T.along n)
    (hφ hD hone e) ht
      (u := u ≫ (MapOver.ofPullback _ _).hom) ((Category.assoc _ _ _).trans
        ((congrArg (u ≫ ·) (MapOver.ofPullback _ d).isPullback.w).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) hu).trans (Category.id_comp d)))))
            (g.torsor (aroundAll c ∅))
  have hp' (n : ChainNode A.operation) : CommutesWithImage φ (p n ≫ z) := fun t c => by
    rw [← Category.assoc]
    exact hz _ c
  let T' := T.twist hp' fun h => by rw [← Category.assoc, hp h]
  obtain ⟨m, hm⟩ := h (hp' n) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z) hd).trans (Category.id_comp z)))
  obtain ⟨f, hf, -⟩ := InducedBundles.exists_map_eq (T := T') (S := S) (g := g) hi hm
  refine ⟨f, InducedBundles.map T' T (ChainPoint.Hom.id A), rfl, rfl, ?_⟩
  exact (InducedBundles.map_comp T' T S (ChainPoint.Hom.id A) f).symm.trans
    ((congrArg (InducedBundles.map T' S) (Category.id_comp (X := A) (Y := B) f)).trans hf)

end MainEquivalence
