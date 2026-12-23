import Canon.LanglandsStatement.Hecke.LocalLine
import Canon.LanglandsStatement.Hecke.RunPoint
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap

/-!
# The relative determinant of the modification made by a run

A run of a chain on discs makes a modification on the disc around a tuple that lists its labels.
The relative determinant of this point of the local Hecke stack is that of the run, naturally in the
chain.

## Main definitions and results

* `SatakeTheory.HeckeTransport.pointDet`: the identification, with `eq_pointDet_iff`.
* `SatakeTheory.HeckeTransport.detMap_pointDet`: it commutes with morphisms of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory
open LanglandsStatement LanglandsStatement.RelativeDet LanglandsStatement.ChainPoint
open LanglandsSpectral SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation (Label labelMap)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.HeckeTransport

section Torsors

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {V V' Y₀ Y₁ Y' : Over S} {Q : SchemeTorsor G V}
  {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {ρ₀ : V ⟶ Y₀} {ρ₁ : V ⟶ Y₁} {t₀ : Y' ⟶ Y₀}
  {t₁ : Y' ⟶ Y₁} {v : V' ⟶ V} {j : V' ⟶ Y'} (r₀ : SchemeTorsor.MapOver ρ₀ Q P₀)
  (r₁ : SchemeTorsor.MapOver ρ₁ Q P₁) (w₀ : j ≫ t₀ = v ≫ ρ₀) (w₁ : j ≫ t₁ = v ≫ ρ₁)

/-- Two torsors restricted along a map remain restrictions of one torsor. -/
theorem exists_offMap : ∃ t : SchemeTorsor.MapOver v ((P₀.pullback t₀).pullback j) Q,
    t.hom ≫ r₀.hom = (SchemeTorsor.MapOver.ofPullback (P₀.pullback t₀) j).hom ≫
      (SchemeTorsor.MapOver.ofPullback P₀ t₀).hom ∧
    t.hom ≫ r₁.hom = ((SchemeTorsor.MapOver.ofIso ((r₀.restrict j w₀).isoPullback.symm ≪≫
      (r₁.restrict j w₁).isoPullback)).compOver (.ofPullback (P₁.pullback t₁) j)
        (Category.id_comp j)).hom ≫ (SchemeTorsor.MapOver.ofPullback P₁ t₁).hom := by
  let e := r₀.restrict j w₀
  let e' := r₁.restrict j w₁
  have h₁ : e.isoPullback.inv.hom ≫ e.hom = SchemeTorsor.pullbackFst _ _ := by
    rw [← e.isoPullback_hom_fst, ← Category.assoc, ← SchemeTorsor.comp_hom,
      e.isoPullback.inv_hom_id, SchemeTorsor.id_hom, Category.id_comp]
  refine ⟨(SchemeTorsor.MapOver.ofIso e.isoPullback.symm).compOver (.ofPullback Q v)
    (Category.id_comp v), ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (e.isoPullback.inv.hom ≫ ·)
      (r₀.restrict_hom_fst j w₀).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)
  · refine (Category.assoc _ _ _).trans ((congrArg (e.isoPullback.inv.hom ≫ ·)
      (r₁.restrict_hom_fst j w₁).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((Category.assoc _ _ _).trans
      (congrArg (e.isoPullback.inv.hom ≫ ·) e'.isoPullback_hom_fst)).symm

end Torsors

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {D D' : PuncturedDiscData X}
  {f : D ⟶ punctureAll D} {f' : D' ⟶ punctureAll D'}
  {P₀ P₁ : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {Q : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D)))}
  {e₀ : SchemeTorsor.MapOver (functionsTestHom X f) Q P₀}
  {e₁ : SchemeTorsor.MapOver (functionsTestHom X f) Q P₁}
  {Γ : Submodule (PuncturedDiscData.functionsFunctor.obj D : Type u)
    (DiscSections D P₀ × DiscSections D P₁)}
  (hΓ : ∀ p, p ∈ Γ ↔ DiscSections.pullback f e₀ p.1 = DiscSections.pullback f e₁ p.2)
  {g : D ⟶ D'} {gq : punctureAll D ⟶ punctureAll D'}
  (w : functionsTestHom X f' ≫ functionsTestHom X g = functionsTestHom X gq ≫ functionsTestHom X f)
  {Γ' : Submodule (PuncturedDiscData.functionsFunctor.obj D' : Type u)
    (DiscSections D' (P₀.pullback (functionsTestHom X g)) ×
      DiscSections D' (P₁.pullback (functionsTestHom X g)))}
  (hΓ' : ∀ p, p ∈ Γ' ↔ DiscSections.pullback f' (SchemeTorsor.MapOver.ofPullback
      (P₀.pullback (functionsTestHom X g)) (functionsTestHom X f')) p.1 =
    DiscSections.pullback f' ((SchemeTorsor.MapOver.ofIso ((e₀.restrict _ w).isoPullback.symm ≪≫
      (e₁.restrict _ w).isoPullback)).compOver (.ofPullback (P₁.pullback (functionsTestHom X g)) _)
        (Category.id_comp _)) p.2)

include hΓ hΓ'

/-- Agreeing pairs of adjoint sections restrict to agreeing pairs when both bundles are restricted
to another disc. -/
theorem restrict_mem_pairs {p : DiscSections D P₀ × DiscSections D P₁} (hp : p ∈ Γ) :
    (DiscSections.pullback g (.ofPullback P₀ (functionsTestHom X g)) p.1,
      DiscSections.pullback g (.ofPullback P₁ (functionsTestHom X g)) p.2) ∈ Γ' := by
  obtain ⟨t, h₀, h₁⟩ := exists_offMap e₀ e₁ w w
  exact pullback_mem_pairs hΓ hΓ' _ _ t h₀ h₁ hp

end Discs

section Carried

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type} [Finite ι]
  {A A' : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation} {D' : RootSet A'.operation}
  {B C : LocalHeckePoint X (hopfGroup k H) ι} {g : A.discOn D.labels ⟶ tupleDisc B.points ∅}
  (t₀ : SchemeTorsor.MapOver (functionsTestHom X g) B.source (A.torsor (D.before.around D.labels)))
  (t₁ : SchemeTorsor.MapOver (functionsTestHom X g) B.target (A.torsor (D.after.around D.labels)))

/-- Maps of the bundles before and after a run carry an element of its relative determinant to one
of a modification. -/
def IsCarried (a : A.RunDet D) (b : B.relativeDet) : Prop :=
  IsPushedBy (DiscSections.pullbackₛₗ g t₀) (DiscSections.pullbackₛₗ g t₁) a.1
    (LocalHeckePoint.relativeDet.family b)

variable {t₀ t₁} {a : A.RunDet D} {b : B.relativeDet} {c : C.relativeDet}
  {g' : A.discOn D.labels ⟶ tupleDisc C.points ∅}
  {s₀ : SchemeTorsor.MapOver (functionsTestHom X g') C.source (A.torsor (D.before.around D.labels))}
  {s₁ : SchemeTorsor.MapOver (functionsTestHom X g') C.target (A.torsor (D.after.around D.labels))}

/-- Elements are carried on along morphisms of modifications. -/
theorem IsCarried.comp (h : IsCarried t₀ t₁ a b) {m : LocalHeckePoint.Hom B C}
    (h' : LocalHeckePoint.IsDetPushed m b c) (hg : g'.map = g.map ≫ m.map)
    (h₀ : m.source.hom ≫ t₀.hom = s₀.hom) (h₁ : m.target.hom ≫ t₁.hom = s₁.hom) :
    IsCarried s₀ s₁ a c :=
  have e₀ (v) : DiscSections.pullbackₛₗ g' s₀ v =
      LocalHeckePoint.sourceSections m (DiscSections.pullbackₛₗ g t₀ v) :=
    (DiscSections.pullback_pullback t₀ m.source s₀ h₀ v).symm
  have e₁ (v) : DiscSections.pullbackₛₗ g' s₁ v =
      LocalHeckePoint.targetSections m (DiscSections.pullbackₛₗ g t₁ v) :=
    (DiscSections.pullback_pullback t₁ m.target s₁ h₁ v).symm
  IsPushedBy.comp (fun r => congrArg (fun f => f.hom r) hg) e₀ e₁ h h'

/-- Elements carried along a morphism of chains are carried on to modifications. -/
theorem IsCarried.of_isRunPushed {f : ChainPoint.Hom A A'} {h : RootSet.IsComap f.operation D D'}
    {a' : A'.RunDet D'} (ha : IsRunPushed f h a a') {q : A'.discOn D'.labels ⟶ tupleDisc C.points ∅}
    {r₀ : SchemeTorsor.MapOver (functionsTestHom X q) C.source
      (A'.torsor (D'.before.around D'.labels))}
    {r₁ : SchemeTorsor.MapOver (functionsTestHom X q) C.target
      (A'.torsor (D'.after.around D'.labels))} (hc : IsCarried r₀ r₁ a' c)
    (hg : g'.map = f.map ≫ q.map)
    (h₀ : ∀ v, DiscSections.pullback g' s₀ v = DiscSections.pullback q r₀ (pushBefore f h v))
    (h₁ : ∀ v, DiscSections.pullback g' s₁ v = DiscSections.pullback q r₁ (pushAfter f h v)) :
    IsCarried s₀ s₁ a c :=
  have e₀ (v) : DiscSections.pullbackₛₗ g' s₀ v =
    DiscSections.pullbackₛₗ q r₀ (pushBefore f h v) := h₀ v
  have e₁ (v) : DiscSections.pullbackₛₗ g' s₁ v =
    DiscSections.pullbackₛₗ q r₁ (pushAfter f h v) := h₁ v
  IsPushedBy.comp (fun r => congrArg (fun f => f.hom r) hg) e₀ e₁ ha hc

end Carried

section Line

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι]
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
  {B : LocalHeckePoint X (hopfGroup k H) ι} {g : A.discOn D.labels ⟶ tupleDisc B.points ∅}
  {t₀ : SchemeTorsor.MapOver (functionsTestHom X g) B.source (A.torsor (D.before.around D.labels))}
  {t₁ : SchemeTorsor.MapOver (functionsTestHom X g) B.target (A.torsor (D.after.around D.labels))}
  (hm : ∀ p ∈ A.agreeing D.agreesOff_before_after,
    (DiscSections.pullback g t₀ p.1, DiscSections.pullback g t₁ p.2) ∈ B.agreeing)
  (hg : ∀ p ∈ (A.discOn D.labels).points, testHom g.map ≫ p ∈ (tupleDisc B.points ∅).points)

include hH hm hg in
/-- The relative determinant of a run maps to that of its modification. -/
theorem exists_pointDet : ∃ p : A.RunDet D →ₛₗ[g.map.hom.toRingHom] B.relativeDet,
    Submodule.span B.algebra (Set.range p) = ⊤ ∧ ∀ (a : A.RunDet D) (b : B.relativeDet),
      IsCarried t₀ t₁ a b ↔ b = p a := by
  have h₀ := eq_zero_of_mem_agreeing hH A D.agreesOff_before_after
  have h₁ := eq_zero_of_mem_pairs hH (D := tupleDisc B.points ∅) (by simp)
    (f := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅)) rfl
    (e₀ := SchemeTorsor.MapOver.ofPullback B.source (tuplePuncture B.points))
    (e₁ := B.restrictTarget) (Γ := B.agreeing) fun _ => Iff.rfl
  have hs := exists_stage_le_pairs hH (D := tupleDisc B.points ∅) (by simp)
    (f := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅)) rfl
    (e₀ := SchemeTorsor.MapOver.ofPullback B.source (tuplePuncture B.points))
    (e₁ := B.restrictTarget) (Γ := B.agreeing) fun _ => Iff.rfl
  have h : letI := g.map.hom.toRingHom.toAlgebra
      IsParamChange (PuncturedDiscData.functionsFunctor.map g).hom.toRingHom
        (DiscSections.pullbackₛₗ g t₀) (DiscSections.pullbackₛₗ g t₁) (A.graphsSumIdeal D.labels)
        B.graphsOnDisc (A.agreeing D.agreesOff_before_after) B.agreeing :=
    letI := g.map.hom.toRingHom.toAlgebra
    { map_algebraMap := fun r => PuncturedDiscData.functionsFunctor_baseHom g r
      exists_pow_le := exists_pow_graphsFunctionsIdeal_le g hg
      exists_quotient_change := fun e => exists_quotient_change_functions g (discOn_punctured A)
        (by simp) hg e
      isBaseChangeMap₀ := isBaseChangeMap_pullback t₀
      isBaseChangeMap₁ := isBaseChangeMap_pullback t₁
      mem := fun p hp => hm p hp
      injective₀ := h₀.1
      injective₁ := h₀.2
      injective₀' := h₁.1
      injective₁' := h₁.2
      directed := exists_stage_le_agreeing hH A D.agreesOff_before_after
      directed' := fun s t => hs (ofStage exists_pow_graphs_le s) (ofStage exists_pow_graphs_le t) }
  exact RelativeDet.exists_pushMap h (GraphUnion.graphsSumIdeal_le A _)
    (GraphUnion.exists_graphsUnionIdeal_pow_le A _) exists_pow_graphs_le
    (exists_stage_le_lattice hH A D.agreesOff_before_after)
    (fun L => (hs L L).imp fun _ h => h.1) (nonempty_stage_agreeing hH A D.agreesOff_before_after)

end Line

section RunPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) {l : ι → Label A.operation}
  (hl : Set.range l = D.labels)

omit [Algebra.FiniteType k H] in
theorem puncture_tupleHom {N N' : ChainNode A.operation} (h : Set.range l = N.support)
    (hs : l '' ∅ = N.punctured) (h' : Set.range l = N'.support) (hs' : l '' Set.univ = N'.punctured)
    (hN : N ≤ N') : tuplePuncture (A.points ∘ l) ≫ functionsTestHom X (A.tupleHom h hs) =
      functionsTestHom X (A.tupleHom h' hs') ≫
        functionsTestHom X (ChainNode.discHom A.disjoint hN) :=
  (functionsTestHom_comp (A.tupleHom h hs) (tupleDiscHom _ _ (Set.subset_univ ∅))
    (A.tupleHom h hs ≫ tupleDiscHom _ _ (Set.subset_univ ∅)) rfl).trans
      (functionsTestHom_comp (ChainNode.discHom A.disjoint hN) (A.tupleHom h' hs') _ rfl).symm

/-- The restriction from the disc of a run to the disc around a tuple that lists its labels. -/
def runTupleHom : A.discOn D.labels ⟶ tupleDisc (A.runPoint D l hl).points ∅ :=
  A.tupleHom (N := D.before) hl (Set.image_empty l)

/-- The map of the bundles before a run. -/
def runSource : SchemeTorsor.MapOver (functionsTestHom X (runTupleHom A D hl))
    (A.runPoint D l hl).source (A.torsor (D.before.around D.labels)) :=
  .ofPullback (A.torsor D.before) _

/-- The map of the bundles after a run. -/
def runTarget : SchemeTorsor.MapOver (functionsTestHom X (runTupleHom A D hl))
    (A.runPoint D l hl).target (A.torsor (D.after.around D.labels)) :=
  .ofPullback (A.torsor D.after) _

theorem mem_agreeing_runPoint {p : A.SectionsOn D.labels D.before × A.SectionsOn D.labels D.after}
    (hp : p ∈ A.agreeing D.agreesOff_before_after) :
    (DiscSections.pullback (runTupleHom A D hl) (runSource A D hl) p.1,
      DiscSections.pullback (runTupleHom A D hl) (runTarget A D hl) p.2) ∈
        (A.runPoint D l hl).agreeing := by
  have w := puncture_tupleHom A (N := D.before) (N' := D.after.offPoints D.labels) hl
    (Set.image_empty l) hl (Set.image_univ.trans hl) D.agreesOff_before_after.around_le
  exact restrict_mem_pairs (D := A.discOn D.labels) (D' := tupleDisc (A.points ∘ l) ∅)
    (f := ChainNode.discHom A.disjoint (D.after.around_le_offPoints D.labels))
    (f' := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅))
    (e₀ := A.restrict D.agreesOff_before_after.around_le)
    (e₁ := A.restrict (D.after.around_le_offPoints D.labels))
    (Γ := A.agreeing D.agreesOff_before_after) (fun _ => Iff.rfl)
    (g := runTupleHom A D hl)
    (gq := A.tupleHom (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl)) w
    (Γ' := (A.runPoint D l hl).agreeing) (fun _ => Iff.rfl) hp

end RunPoint

section Squares

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Restriction of adjoint sections to another disc commutes with maps of bundles. -/
theorem pullback_restrict {D D' E E' : PuncturedDiscData X} {d : D ⟶ D'} {g : D ⟶ E} {g' : D' ⟶ E'}
    {q : E ⟶ E'}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    (u : SchemeTorsor.MapOver (functionsTestHom X d) P' P)
    (w : functionsTestHom X q ≫ functionsTestHom X g =
      functionsTestHom X g' ≫ functionsTestHom X d) (s : DiscSections D P) :
    DiscSections.pullback q (u.restrict (functionsTestHom X q) w)
        (DiscSections.pullback g (.ofPullback P (functionsTestHom X g)) s) =
      DiscSections.pullback g' (.ofPullback P' (functionsTestHom X g'))
        (DiscSections.pullback d u s) := by
  let e := (u.restrict (functionsTestHom X q) w).compOver (.ofPullback P (functionsTestHom X g))
    (functionsTestHom_comp g q (g ≫ q) rfl)
  exact (DiscSections.pullback_pullback (.ofPullback P (functionsTestHom X g)) _ e rfl s).trans
    (DiscSections.pullback_pullback u (.ofPullback P' (functionsTestHom X g')) e
      (u.restrict_hom_fst _ w).symm s).symm

variable {ι : Type} [Finite ι] {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  {D : RootSet A.operation} {E : RootSet B.operation} {l : ι → Label A.operation}
  {l' : ι → Label B.operation} (hl : Set.range l = D.labels) (hl' : Set.range l' = E.labels)
  (h : RootSet.IsComap f.operation D E) (e : ∀ i, l i = labelMap f.operation (l' i))

/-- The maps of adjoint sections at nodes of a morphism of chains restrict to the discs around the
tuples. -/
theorem pullback_tupleMap {N : ChainNode A.operation} {N' : ChainNode B.operation}
    (hN : N ≤ N'.lift f.operation) (hs : Set.range l = N.support) (hp : l '' ∅ = N.punctured)
    (hs' : Set.range l' = N'.support) (hp' : l' '' ∅ = N'.punctured)
    (hq : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i))
    (d : N.disc A.points ⟶ N'.disc B.points) (hd : d.map = f.map)
    (s : DiscSections (N.disc A.points) (A.torsor N)) :
    DiscSections.pullback (tupleDiscHom (x := A.points ∘ l) (x' := B.points ∘ l') f.map hq
        subset_rfl) (tupleMap f hN hs hp hs' hp' hq)
        (DiscSections.pullback (A.tupleHom hs hp) (.ofPullback (A.torsor N) _) s) =
      DiscSections.pullback (B.tupleHom hs' hp') (.ofPullback (B.torsor N') _)
        (DiscSections.pullback d (nodePush f hN d hd) s) := by
  obtain rfl : d = nodeDiscHom f hN :=
    PuncturedDiscData.Hom.ext (hd.trans (nodeDiscHom_map f hN).symm)
  exact pullback_restrict (g := A.tupleHom hs hp) (g' := B.tupleHom hs' hp') _
    (tupleDiscMap_tupleHom f hs hp hs' hp' (nodeDiscHom_map f hN) hq) s

theorem sourceSections_runMap (s : A.SectionsOn D.labels D.before) :
    LocalHeckePoint.sourceSections (runMap f hl hl' h e)
        (DiscSections.pullback (runTupleHom A D hl) (runSource A D hl) s) =
      DiscSections.pullback (runTupleHom B E hl') (runSource B E hl') (pushBefore f h s) :=
  pullback_tupleMap f (N := D.before) (N' := E.before) h.before_le_lift hl (Set.image_empty l)
    hl' (Set.image_empty l') (points_comp_eq f e) (pushDiscHom f h.before_le_lift.1) rfl s

theorem targetSections_runMap (s : A.SectionsOn D.labels D.after) :
    LocalHeckePoint.targetSections (runMap f hl hl' h e)
        (DiscSections.pullback (runTupleHom A D hl) (runTarget A D hl) s) =
      DiscSections.pullback (runTupleHom B E hl') (runTarget B E hl') (pushAfter f h s) :=
  pullback_tupleMap f (N := D.after) (N' := E.after) h.after_le_lift hl (Set.image_empty l)
    hl' (Set.image_empty l') (points_comp_eq f e) (pushDiscHom f h.after_le_lift.1) rfl s

end Squares

section Det

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) {l : ι → Label A.operation}
  (hl : Set.range l = D.labels)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
theorem mem_points_runPoint {p : testScheme A.algebra ⟶ X} (hp : p ∈ (A.discOn D.labels).points) :
    testHom (runTupleHom A D hl).map ≫ p ∈ (tupleDisc (A.runPoint D l hl).points ∅).points := by
  obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
  obtain ⟨i, rfl⟩ := hl.ge hj
  exact (Set.Finite.mem_toFinset _).2 ⟨i, trivial,
    ((congrArg (· ≫ A.points (l i)) (PuncturedDiscData.testHom_id A.algebra)).trans
      (Category.id_comp _)).symm⟩

/-- The relative determinant of a run maps to that of its modification. -/
def pointDetData : {p : A.RunDet D →ₛₗ[(runTupleHom A D hl).map.hom.toRingHom]
      (A.runPoint D l hl).relativeDet //
    Submodule.span (A.runPoint D l hl).algebra (Set.range p) = ⊤ ∧
      ∀ (a : A.RunDet D) (b : (A.runPoint D l hl).relativeDet),
        IsCarried (runSource A D hl) (runTarget A D hl) a b ↔ b = p a} :=
  Classical.indefiniteDescription _ (exists_pointDet hH (B := A.runPoint D l hl)
    (fun _ hp => mem_agreeing_runPoint A D hl hp) fun _ hp => mem_points_runPoint A D hl hp)

/-- **The relative determinant of a run as that of its modification.** -/
def pointDet : A.RunDet D →ₛₗ[(runTupleHom A D hl).map.hom.toRingHom]
    (A.runPoint D l hl).relativeDet :=
  (pointDetData hH A D hl).1

theorem span_range_pointDet :
    Submodule.span (A.runPoint D l hl).algebra (Set.range (pointDet hH A D hl)) = ⊤ :=
  (pointDetData hH A D hl).2.1

theorem eq_pointDet_iff {a : A.RunDet D} {b : (A.runPoint D l hl).relativeDet} :
    b = pointDet hH A D hl a ↔ IsCarried (runSource A D hl) (runTarget A D hl) a b :=
  ((pointDetData hH A D hl).2.2 a b).symm

variable {A D}

/-- **These are natural in the chain.** -/
theorem detMap_pointDet {B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {E : RootSet B.operation} {l' : ι → Label B.operation} (hl' : Set.range l' = E.labels)
    (h : RootSet.IsComap f.operation D E) (e : ∀ i, l i = labelMap f.operation (l' i))
    {a : A.RunDet D} {b : B.RunDet E} (hab : IsRunPushed f h a b) :
    LocalHeckePoint.detMap hH (runMap f hl hl' h e) (pointDet hH A D hl a) =
      pointDet hH B E hl' b := by
  let m := runMap f hl hl' h e
  let g : A.discOn D.labels ⟶ tupleDisc (B.runPoint E l' hl').points ∅ :=
    runTupleHom A D hl ≫ tupleDiscHom m.map m.points_eq subset_rfl
  let s₀ : SchemeTorsor.MapOver (functionsTestHom X g) (B.runPoint E l' hl').source
      (A.torsor (D.before.around D.labels)) :=
    m.source.compOver (runSource A D hl) (functionsTestHom_comp _ _ g rfl)
  let s₁ : SchemeTorsor.MapOver (functionsTestHom X g) (B.runPoint E l' hl').target
      (A.torsor (D.after.around D.labels)) :=
    m.target.compOver (runTarget A D hl) (functionsTestHom_comp _ _ g rfl)
  have h₀ (v) : DiscSections.pullback g s₀ v =
      DiscSections.pullback (runTupleHom B E hl') (runSource B E hl') (pushBefore f h v) :=
    (DiscSections.pullback_pullback _ m.source s₀ rfl v).symm.trans
      (sourceSections_runMap f hl hl' h e v)
  have h₁ (v) : DiscSections.pullback g s₁ v =
      DiscSections.pullback (runTupleHom B E hl') (runTarget B E hl') (pushAfter f h v) :=
    (DiscSections.pullback_pullback _ m.target s₁ rfl v).symm.trans
      (targetSections_runMap f hl hl' h e v)
  obtain ⟨p, -, hp⟩ := exists_pointDet hH (B := B.runPoint E l' hl') (g := g) (t₀ := s₀) (t₁ := s₁)
    (fun v hv => by
      have hv' := push_mem_agreeing f (labels_eq_image h) (h := D.agreesOff_before_after)
        (h' := E.agreesOff_before_after) h.before_le_lift h.after_le_lift hv
      have := mem_agreeing_runPoint B E hl' hv'
      rw [h₀, h₁]
      exact this)
    fun v hv => by
      obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hv
      obtain ⟨i, rfl⟩ := hl.ge hj
      exact (Set.Finite.mem_toFinset _).2 ⟨i, trivial, (points_comp_eq f e i).trans
        (congrArg (fun φ => testHom φ ≫ A.points (l i)) (Category.id_comp f.map).symm)⟩
  refine ((hp _ _).1 (IsCarried.comp ((eq_pointDet_iff hH A D hl).1 rfl)
    ((LocalHeckePoint.eq_detMap_iff hH m).1 rfl) rfl rfl rfl)).trans ((hp _ _).1 ?_).symm
  exact IsCarried.of_isRunPushed hab ((eq_pointDet_iff hH B E hl').1 rfl) rfl h₀ h₁

end Det

end SatakeTheory.HeckeTransport

end
