import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.MainEquivalence.Hecke.LoopClasses
import Canon.Lemmas.MainEquivalence.Hecke.VersalSections
import Canon.Lemmas.MainEquivalence.Higgs.DiscFrames
import Canon.Lemmas.MainEquivalence.Push.Frames
import Canon.Lemmas.MainEquivalence.Push.InducedPoints
import Canon.Lemmas.MainEquivalence.Push.LineDiscFrames
import Canon.MainEquivalence.MovedCovector

/-!
# The push of a bundle at a point is glued by a power of the cocharacter

Let a bundle have a push along a section of a line whose only zero is a rational point, of order
`n`. The bundles induced from both have frames on the disc at this point. With them the push is the
bundle changed by the loop `t ^ (-n λ)`, for the cocharacter `λ` of the push.

## Main results

* `MainEquivalence.PushMap.exists_inducedMap`: the bundles off the zeros of the section.
* `MainEquivalence.PushMap.exists_offPoint_hom`: the push of a bundle with frames.
* `MainEquivalence.TypePush.Push.exists_offPoint_hom`: bundles of a constant type.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.MainEquivalence
open AffineGrassmannian (tPow)
open SatakeTheory.PointFibre (ratPoint)
open scoped MonObj TensorProduct

namespace ClassicalLanglands.OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}

/-- The trivial loop does not move the point. -/
theorem exists_hom_move_one (P : OffPoint G C) {g : C.meet.obj (op P.algebra) ⟶ G} (hg : g = 1) :
    ∃ m : P ⟶ P.move g, m.map = 𝟙 P.algebra := by
  subst hg
  exact ⟨{
    map := 𝟙 P.algebra
    torsor := (𝟙 P : P ⟶ P).torsor
    point := (congrArg (· ≫ (𝟙 P : P ⟶ P).torsor.hom)
      (P.torsor.action.act_one_point P.point)).trans (𝟙 P : P ⟶ P).point }, rfl⟩

end ClassicalLanglands.OffPoint

namespace MainEquivalence

/-- The bundle induced from the push, off the zeros of the section. -/
theorem PushMap.exists_inducedMap {k : Type u} [CommRing k] {P G : Over (Spec (CommRingCat.of k))}
    [GrpObj P] [GrpObj G] {c : Contraction P} {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y Y₀ V : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀}
    {F : SchemeTorsor P Y₀} (m : PushMap c s E q F) {v : V ⟶ Y}
    (hs : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k) {v₀ : V ⟶ Y₀}
    (hv : v ≫ q = v₀) : ∃ b : MapOver v₀ ((inducedAlong j E).pullback v) (inducedAlong j F),
      ∀ {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ (E.prod L).tot) (u : T ⟶ lineUnits k)
        (y : T ⟶ ((inducedAlong j E).pullback v).tot),
        z ≫ E.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k →
        y ≫ (inducedAlong j E).pullbackFst v = z ≫ E.prodFst L ≫ toInducedAlong j E →
        y ≫ b.hom = lift (z ≫ m.hom ≫ toInducedAlong j F) (u ≫ c.cocharacter ≫ j) ≫
          (inducedAlong j F).act := by
  subst hv
  obtain ⟨o, ho, -⟩ := m.existsUnique_isOffMap hs
  refine ⟨inducedRestriction j ((o.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)).compOver
    (.ofPullback F (v ≫ q)) (Category.id_comp _)), fun {T} z u y hu hy => ?_⟩
  have hz : (z ≫ E.prodFst L) ≫ E.proj = (y ≫ ((inducedAlong j E).pullback v).proj) ≫ v := by
    have h := congrArg (· ≫ (inducedAlong j E).proj) hy
    simp only [Category.assoc, toInducedAlong_proj, SchemeTorsor.pullbackFst_proj] at h
    rw [Category.assoc, ← h, Category.assoc]
  let p := (E.isPullback_pullbackFst v).lift _ _ hz
  have hp : p ≫ E.pullbackFst v = z ≫ E.prodFst L := IsPullback.lift_fst _ _ _ _
  have hp' : p ≫ (E.pullback v).proj = y ≫ ((inducedAlong j E).pullback v).proj :=
    IsPullback.lift_snd _ _ _ _
  rw [comp_inducedRestriction_hom j _ (y := p) (by rw [hy, reassoc_of% hp]) hp'.symm]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toInducedAlong j F)
    (ho.comp_lift_hom hu hp)).trans ?_)
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    Category.assoc, Category.assoc]

section Frames

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P] {c : Contraction P} {j : P ⟶ hopfGroup k H}
  [IsMonHom j] {A A₀ : CommAlgCat.{u} k} {φ : A₀ ⟶ A}
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine L}
  {E : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A))}
  {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}

/-- **The push of a bundle with a frame is the bundle changed by a power of the cocharacter**, if
the section is a power of the coordinate on the disc and is invertible off the point. -/
theorem PushMap.exists_offPoint_hom (m : PushMap c s E (X ◁ (algSpec (.of k)).map φ.op) F)
    {ν : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter ≫ j = groupMap ν)
    (hs : ∃ u, L.pullbackFst ((pointCover ht).offMap.app (op A)) ≫ s.toFun =
      u ≫ lineUnitsInclusion k) {z : discOver k A ⟶ (E.prod L).tot} {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries A) (z ≫ E.prodSnd L ≫ s.toFun) = PowerSeries.X ^ n)
    {d : DiscFrame ht (⟨A, inducedAlong j E⟩ : BunPoint X (hopfGroup k H))}
    {d' : DiscFrame ht (⟨A₀, inducedAlong j F⟩ : BunPoint X (hopfGroup k H))}
    (h : z ≫ E.prodFst L ≫ toInducedAlong j E = d.hom)
    (h' : discOverMap φ ≫ d'.hom = z ≫ m.hom ≫ toInducedAlong j F) :
    ∃ a : d'.offPoint ⟶ d.offPoint.move
      (loopSection k H A (constantLoop k H A (tPow k H ν ^ n)⁻¹)), a.map = φ := by
  rw [show constantLoop k H A (tPow k H ν ^ n)⁻¹ = (constantLoop k H A _)⁻¹ from
    map_inv ((loopGroupPresheaf k H).map _).hom _, loopSection_inv]
  obtain ⟨w, hw, hwν⟩ := exists_coordinatePower H A n
  obtain ⟨b, hb⟩ := m.exists_inducedMap (j := j) hs ((pointCover ht).offMap.naturality φ.op).symm
  let l := loopSection k H A (constantLoop k H A (tPow k H ν ^ n))
  have hp : d.offPoint.point ≫ (inducedAlong j E).pullbackFst _ =
    puncturedDiscInclusion k A ≫ d.hom := IsPullback.lift_fst _ _ _ _
  -- the image of the frame is that of the push, moved by the loop
  have key : d.offPoint.point ≫ b.hom =
      lift (puncturedDiscInclusion k A ≫ discOverMap φ ≫ d'.hom) l ≫ (inducedAlong j F).act := by
    refine (hb (puncturedDiscInclusion k A ≫ z) w _ ((Category.assoc _ _ _).trans (hw _ hn))
      (hp.trans ?_)).trans (congrArg (· ≫ (inducedAlong j F).act) (congrArg₂ lift ?_ ?_))
    · exact (congrArg (puncturedDiscInclusion k A ≫ ·) h.symm).trans (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans (congrArg (puncturedDiscInclusion k A ≫ ·) h'.symm)
    · exact (congrArg (w ≫ ·) hν).trans (hwν ν)
  refine OffPoint.exists_hom_move (C := pointCover ht) (hs := d'.hom_proj) (hr := d.hom_proj) φ b ?_
  refine Eq.trans ?_ ((pointCover ht).toDisc.naturality_assoc φ.op d'.hom).symm
  change (lift d.offPoint.point l⁻¹ ≫ _) ≫ b.hom = _
  rw [Category.assoc, b.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, key]
  exact ((inducedAlong j F).action.act_mul _ _ _).symm.trans
    ((congrArg (fun g => lift _ g ≫ (inducedAlong j F).act) (mul_inv_cancel l)).trans
      ((inducedAlong j F).action.act_one_point _))

end Frames

section Types

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {y : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
  (hH : IsReductive k H) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

include hH hr

/-- **Frames of a bundle of a constant type and of a line** on the disc at the only zero of a
section of the line. -/
theorem BundlesOfType.exists_frame
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {s : SectionOfLine L} {n : ℕ} (hs : s.HasZeros fun _ : Fin n => y)
    (E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩) :
    ∃ z : discOver k E.right.algebra ⟶
        (E.right.torsor.prod (L.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot,
      z ≫ E.right.torsor.prodFst _ ≫ E.right.torsor.proj = discMapOver ht E.right.algebra ∧
      lineMonoidEquiv (A := PowerSeries E.right.algebra) (z ≫ E.right.torsor.prodSnd _ ≫
        (s.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun) = PowerSeries.X ^ n := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  have : Algebra.Smooth k (AddMonoidAlgebra k Λ) := HopfAlgebra.smooth_of_charZero
  obtain ⟨v⟩ := nonempty_discFrame_field (H := AddMonoidAlgebra k Λ) ht T
  obtain ⟨l, hl, hl'⟩ := hs.exists_discFrame ht
  have hd := discOverMap_discMapOver ht E.hom.map
  -- the frame of the bundle, from one of its type
  obtain ⟨e, he, -⟩ := exists_radical_lift (A := .of k (PowerSeries E.right.algebra)) hA hinj hr
    ((inducesTorusTorsor_iff hinj hr).2 ⟨E.toType_proj, E.act_toType⟩)
    (discMapOver ht E.right.algebra) (discOverMap E.hom.map ≫ v.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) v.hom_proj).trans hd))
  -- the frame of the line
  let m := (L.isPullback_pullbackFst _).lift (discOverMap E.hom.map ≫ l)
    (discMapOver ht E.right.algebra) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans hd))
  let z := (E.right.torsor.isPullback_prodFst (L.pullback _)).lift e m
    (he.trans (IsPullback.lift_snd _ _ _ _).symm)
  refine ⟨z, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (IsPullback.lift_fst _ _ _ _)).trans he), ?_⟩
  have h : z ≫ E.right.torsor.prodSnd _ ≫
      (s.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun =
        discOverMap E.hom.map ≫ l ≫ s.toFun :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsPullback.lift_snd _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.toFun)
        (IsPullback.lift_fst _ _ _ _)).trans (Category.assoc _ _ _))))
  exact (congrArg lineMonoidEquiv h).trans ((lineMonoidEquiv_comp _ _).trans
    ((congrArg (PowerSeries.mapAlgHom E.hom.map.hom) hl').trans ((map_pow _ _ n).trans
      (congrArg (· ^ n) (PowerSeries.map_X _)))))

/-- **The push of a bundle of a constant type is glued by a power of the cocharacter**, at the only
zero of the section. -/
theorem TypePush.Push.exists_offPoint_hom [Algebra.FinitePresentation k H]
    {c : Contraction P.borelGroup} {κ : Λ →+ ℤ} (hc : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.torusRestriction))
    {c' : Contraction P.torusGroup} {V : BunPoint X P.torusGroup} {p : TypePush c' ⟨.of k k, T⟩ V}
    {n : ℕ} (hp : p.sec.HasZeros fun _ : Fin n => y)
    {E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} {F : BundlesOfType X (groupMap r) V}
    (q : p.Push c E F) [IsIso q.base] :
    ∃ (d : DiscFrame ht ((inducedFunctor X P.borelInclusion).obj E.right))
      (d' : DiscFrame ht ((inducedFunctor X P.borelInclusion).obj F.right))
      (a : d'.offPoint ⟶ d.offPoint.move (loopSection k H E.right.algebra
        (constantLoop k H E.right.algebra (P.loopPoint κ ^ n)⁻¹))), a.map = q.base := by
  have h := E.exists_frame ht hH hr hp
  obtain ⟨z, hz, hn⟩ := h
  let w := z ≫ q.map.hom ≫ toInducedAlong P.borelInclusion F.right.torsor
  have hw : w ≫ (inducedAlong P.borelInclusion F.right.torsor).proj =
      discOverMap q.base ≫ discMapOver ht F.right.algebra := by
    refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (q.map.hom ≫ ·) (toInducedAlong_proj _ _)).trans q.map.hom_proj))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
      (discOverMap_discMapOver ht q.base).symm)
    exact (congrArg (z ≫ ·) (SchemeTorsor.prod_proj _ _)).trans hz
  let i : E.right.algebra ⟶ F.right.algebra := inv q.base
  have hi : discOverMap i ≫ discOverMap q.base = 𝟙 _ :=
    (discOverMap_comp _ _).symm.trans ((congrArg discOverMap (IsIso.hom_inv_id q.base)).trans
      (discOverMap_id _))
  have hi' : discOverMap q.base ≫ discOverMap i = 𝟙 _ :=
    (discOverMap_comp _ _).symm.trans ((congrArg discOverMap (IsIso.inv_hom_id q.base)).trans
      (discOverMap_id _))
  let d : DiscFrame ht ((inducedFunctor X P.borelInclusion).obj E.right) :=
    ⟨z ≫ E.right.torsor.prodFst _ ≫ toInducedAlong P.borelInclusion E.right.torsor,
      (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (toInducedAlong_proj _ _)))).trans hz)⟩
  let d' : DiscFrame ht ((inducedFunctor X P.borelInclusion).obj F.right) :=
    ⟨discOverMap i ≫ w, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans (Category.id_comp _))))⟩
  have hν : c.cocharacter ≫ P.borelInclusion = groupMap (P.cocharacterHom κ) :=
    (congrArg (· ≫ P.borelInclusion) hc).trans (algHomEquivSpec_comp _ _).symm
  exact ⟨d, d', PushMap.exists_offPoint_hom (j := P.borelInclusion) (H := H) q.map hν
    (hp.exists_units_off ht E.hom.map) hn rfl
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hi').trans (Category.id_comp w)))⟩

end Types

end MainEquivalence

end
