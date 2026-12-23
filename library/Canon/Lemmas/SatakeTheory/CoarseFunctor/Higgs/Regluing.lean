import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density
import Canon.Lemmas.LanglandsStatement.Hecke.GlueExists

/-!
# Torsors glued from an open and a disc

Let a scheme be covered by an open and a disc with gluing charts.  A torsor on the open with a frame
on the punctured disc extends to the scheme, with a frame on the disc.  Glued torsors map to each
other whenever the torsors on the open do, if the frames on the punctured disc correspond up to a
point of the group on the disc.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover`: a cover of a scheme by an open and a disc.
* `SatakeTheory.CoarseFunctor.DiscCover.Glued`: the glued torsor.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.nonempty_glued`: it exists.
* `SatakeTheory.CoarseFunctor.DiscCover.Glued.exists_map`: maps of glued torsors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor LanglandsStatement
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- Translations on a torsor commute with maps of torsors. -/
@[reassoc]
theorem act_lift_mapOver {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (m : MapOver f Q P) {T : Over B} (p : T ⟶ Q.tot) (g : T ⟶ G) :
    (lift p g ≫ Q.act) ≫ m.hom = lift (p ≫ m.hom) g ≫ P.act := by
  rw [Category.assoc, m.act_hom, comp_lift_assoc]
  simp

/-- Translations preserve the fibres. -/
@[reassoc]
theorem act_lift_proj (P : SchemeTorsor G Y) {T : Over B} (p : T ⟶ P.tot) (g : T ⟶ G) :
    (lift p g ≫ P.act) ≫ P.proj = p ≫ P.proj := by
  rw [Category.assoc, P.act_proj]
  simp

/-- Translations of a point by points of the group, over the product. -/
theorem act_ofPoint (P : SchemeTorsor G Y) (s : Y' ⟶ P.tot) :
    lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
      lift (fst Y' G ≫ s) (snd Y' G) ≫ P.act =
    lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ s) (snd Y' G) ≫ P.act) (snd (Y' ⊗ G) G) ≫ P.act := by
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, P.action.act_mul, comp_lift_assoc, Category.assoc]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- A point of a torsor gives a map of the trivial torsor to it. -/
def ofPoint (P : SchemeTorsor G Y) {f : Y' ⟶ Y} (s : Y' ⟶ P.tot) (hs : s ≫ P.proj = f) :
    MapOver f (trivial G Y') P where
  hom := lift (fst Y' G ≫ s) (snd Y' G) ≫ P.act
  isPullback := isPullback_of_equivariant _
    ((P.act_lift_proj _ _).trans ((Category.assoc _ _ _).trans (congrArg _ hs))) (P.act_ofPoint s)
  act_hom := P.act_ofPoint s

variable (G Y') in
/-- The unit section of the trivial torsor. -/
def unitSection : Y' ⟶ (trivial G Y').tot :=
  lift (𝟙 Y') 1

/-- The unit section lies over the identity. -/
theorem comp_unitSection_proj {T : Over B} (t : T ⟶ Y') :
    (t ≫ unitSection G Y') ≫ (trivial G Y').proj = t := by
  rw [Category.assoc]
  exact (congrArg (t ≫ ·) (lift_fst _ _)).trans (Category.comp_id _)

/-- The unit section goes to the point. -/
theorem unitSection_ofPoint (P : SchemeTorsor G Y) {f : Y' ⟶ Y} (s : Y' ⟶ P.tot)
    (hs : s ≫ P.proj = f) : unitSection G Y' ≫ (P.ofPoint s hs).hom = s := by
  have h : lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ s) (snd Y' G) ≫ P.act = s := by
    rw [comp_lift_assoc, lift_fst_assoc, Category.id_comp, lift_snd, P.action.act_one_point]
  exact h

/-- Every point of the trivial torsor is a translate of the unit section. -/
theorem unitSection_act :
    lift (fst Y' G ≫ unitSection G Y') (snd Y' G) ≫ (trivial G Y').act = 𝟙 (Y' ⊗ G) := by
  have h : lift (fst Y' G ≫ lift (𝟙 Y') 1) (snd Y' G) ≫
      lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) =
        𝟙 (Y' ⊗ G) := by
    refine (comp_lift _ _ _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · rw [lift_snd, MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.assoc, lift_snd,
        MonObj.comp_one, one_mul, Category.id_comp]
  exact h

/-- A map of the trivial torsor is determined by the value on the unit section. -/
theorem hom_eq_of_unitSection {P : SchemeTorsor G Y} {m m' : (trivial G Y').tot ⟶ P.tot}
    (hm : (trivial G Y').act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ P.act)
    (hm' : (trivial G Y').act ≫ m' = lift (fst _ _ ≫ m') (snd _ _) ≫ P.act)
    (h : unitSection G Y' ≫ m = unitSection G Y' ≫ m') : m = m' := by
  have key {q : (trivial G Y').tot ⟶ P.tot}
      (hq : (trivial G Y').act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) :
      q = lift (fst Y' G ≫ unitSection G Y' ≫ q) (snd Y' G) ≫ P.act := by
    have h1 := lift (fst Y' G ≫ unitSection G Y') (snd Y' G) ≫= hq
    rw [← Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc] at h1
    refine Eq.trans ?_ h1
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ q) unitSection_act.symm)
  rw [key hm, key hm', h]

end AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A quasi-compact scheme over an affine scheme is quasi-compact. -/
instance {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom] (R : CommAlgCat.{u} k) :
    CompactSpace (X ⊗ testScheme R).left := by
  have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme R).hom)

/-- **A cover of a scheme by an open and a disc** with gluing charts. -/
structure DiscCover (Y : Over (Spec (CommRingCat.of k))) where
  /-- The open. -/
  off : Over (Spec (CommRingCat.of k))
  /-- The disc. -/
  disc : Over (Spec (CommRingCat.of k))
  /-- The punctured disc. -/
  punctured : Over (Spec (CommRingCat.of k))
  /-- The inclusion of the open. -/
  offι : off ⟶ Y
  /-- The map of the disc. -/
  discι : disc ⟶ Y
  /-- The punctured disc lies in the open. -/
  toOff : punctured ⟶ off
  /-- The punctured disc lies in the disc. -/
  toDisc : punctured ⟶ disc
  isPullback : IsPullback toOff toDisc offι discι
  hasGlueCharts : HasGlueCharts offι discι

namespace DiscCover

/-- A map of covers over a map of schemes. -/
structure Hom (f : Y' ⟶ Y) (C' : DiscCover Y') (C : DiscCover Y) where
  /-- The map of opens. -/
  off : C'.off ⟶ C.off
  /-- The map of discs. -/
  disc : C'.disc ⟶ C.disc
  /-- The map of punctured discs. -/
  punctured : C'.punctured ⟶ C.punctured
  off_comp : off ≫ C.offι = C'.offι ≫ f
  disc_comp : disc ≫ C.discι = C'.discι ≫ f
  punctured_comp_toOff : punctured ≫ C.toOff = C'.toOff ≫ off
  punctured_comp_toDisc : punctured ≫ C.toDisc = C'.toDisc ≫ disc

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (C : DiscCover Y)
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off) (τ : C.punctured ⟶ P.tot)

/-- **The torsor glued along a frame** on the punctured disc: it is the given one on the open, and
the frame extends to the disc. -/
structure Glued where
  /-- The torsor. -/
  torsor : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y
  /-- The identification on the open. -/
  off : MapOver C.offι P torsor
  /-- The frame on the disc. -/
  frame : C.disc ⟶ torsor.tot
  frame_proj : frame ≫ torsor.proj = C.discι
  comp_off : τ ≫ off.hom = C.toDisc ≫ frame

variable {C P τ}

/-- An affine group scheme over a field is flat. -/
theorem flat_hopfGroup : Flat ((Spec (.of H)).asOver (Spec (.of k))).hom := by
  refine (HasRingHomProperty.Spec_iff (P := @Flat)).2 ?_
  exact RingHom.flat_algebraMap_iff.2 Module.Flat.of_free

variable [Algebra.FinitePresentation k H]

omit [HopfAlgebra k H] in
/-- The spectrum of a finitely presented algebra is locally finitely presented. -/
theorem locallyOfFinitePresentation_hopfGroup [Algebra k H] [Algebra.FinitePresentation k H] :
    LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom := by
  refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 ?_
  exact RingHom.finitePresentation_algebraMap.2 inferInstance

/-- **Gluing along frames**. -/
theorem nonempty_glued [CompactSpace Y.left] (hτ : τ ≫ P.proj = C.toOff) :
    Nonempty (C.Glued P τ) := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  let G := (Spec (.of H)).asOver (Spec (.of k))
  obtain ⟨N, a, b, hab⟩ := C.hasGlueCharts.canGlue C.isPullback (ofPoint _ τ hτ)
    (ofPoint (trivial G C.disc) (C.toDisc ≫ unitSection G C.disc) (comp_unitSection_proj _))
  refine ⟨⟨N, a, unitSection G C.disc ≫ b.hom, ?_, ?_⟩⟩
  · rw [Category.assoc, b.isPullback.w, ← Category.assoc]
    exact (congrArg (· ≫ C.discι) (lift_fst _ _)).trans (Category.id_comp _)
  · have h := unitSection G C.punctured ≫= hab
    rw [← Category.assoc, unitSection_ofPoint, ← Category.assoc, unitSection_ofPoint] at h
    exact h.trans (Category.assoc _ _ _)

variable {f : Y' ⟶ Y} {C' : DiscCover Y'} (φ : Hom f C' C)
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {τ' : C'.punctured ⟶ P'.tot}

/-- **Maps of glued torsors**: a map of the torsors on the opens extends if it takes the frame to a
translate of the other one by a point of the group on the disc. -/
theorem Glued.exists_map (E : C.Glued P τ) (E' : C'.Glued P' τ') (m : MapOver φ.off P' P)
    (c : C'.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hm : τ' ≫ m.hom = lift (φ.punctured ≫ τ) (C'.toDisc ≫ c) ≫ P.act)
    (hτ' : τ' ≫ P'.proj = C'.toOff) :
    ∃ n : MapOver f E'.torsor E.torsor, E'.off.hom ≫ n.hom = m.hom ≫ E.off.hom ∧
      E'.frame ≫ n.hom = lift (φ.disc ≫ E.frame) c ≫ E.torsor.act := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  let G := (Spec (.of H)).asOver (Spec (.of k))
  have hf : (lift (φ.disc ≫ E.frame) c ≫ E.torsor.act) ≫ E.torsor.proj = C'.discι ≫ f := by
    rw [act_lift_proj, Category.assoc, E.frame_proj, φ.disc_comp]
  let eP := ofPoint _ τ' hτ'
  let eQ := ofPoint (trivial G C'.disc) (C'.toDisc ≫ unitSection G C'.disc)
    (comp_unitSection_proj _)
  let b := ofPoint _ E'.frame E'.frame_proj
  let b₀ := ofPoint _ (lift (φ.disc ≫ E.frame) c ≫ E.torsor.act) hf
  let a₀ := m.compOver E.off φ.off_comp
  have hb {Z : Over (Spec (.of k))} {Q : SchemeTorsor G Z} {g : C'.disc ⟶ Z} (s : C'.disc ⟶ Q.tot)
      (hs : s ≫ Q.proj = g) : unitSection G C'.punctured ≫ eQ.hom ≫ (ofPoint Q s hs).hom =
        C'.toDisc ≫ s := by
    rw [← Category.assoc, unitSection_ofPoint, Category.assoc, unitSection_ofPoint]
  obtain ⟨n, hn, hn'⟩ := C'.hasGlueCharts.exists_mapOver C'.isPullback eP eQ E'.off b
    (hom_eq_of_unitSection (eP.comp E'.off).act_hom (eQ.comp b).act_hom (by
      rw [hb, ← Category.assoc, unitSection_ofPoint]
      exact E'.comp_off)) rfl rfl a₀ b₀
    (hom_eq_of_unitSection (eP.comp a₀).act_hom (eQ.comp b₀).act_hom (by
      rw [hb, ← Category.assoc, unitSection_ofPoint]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.off.hom) hm).trans ?_)
      rw [act_lift_mapOver, Category.assoc, E.comp_off, ← Category.assoc φ.punctured,
        φ.punctured_comp_toDisc, comp_lift_assoc, Category.assoc]))
  refine ⟨n, hn, ?_⟩
  have h := unitSection G C'.disc ≫= hn'
  rwa [← Category.assoc, unitSection_ofPoint, unitSection_ofPoint] at h

omit [Algebra.FinitePresentation k H] in
/-- Maps of glued torsors are determined on the open. -/
theorem Glued.map_ext (E' : C'.Glued P' τ') {Y₀ : Over (Spec (.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₀} {g : Y' ⟶ Y₀}
    {n n' : MapOver g E'.torsor Q} (h : E'.off.hom ≫ n.hom = E'.off.hom ≫ n'.hom) : n = n' :=
  LanglandsSpectral.mapOver_eq_of_hasGlueCharts C'.hasGlueCharts E'.off h

end DiscCover

end SatakeTheory.CoarseFunctor

end
