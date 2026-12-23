import Canon.Lemmas.MainEquivalence.Hecke.ClassTuples
import Canon.Lemmas.MainEquivalence.Hecke.LoopClasses
import Canon.Lemmas.MainEquivalence.Push.ModificationPush
import Canon.Lemmas.MainEquivalence.Push.OffZeros

/-!
# Classes of the bundles with a given push

The bundles with a given push along a section of a line are modifications of it at the zeros of the
section. Let the zeros be points whose graphs do not meet, with multiplicities `n i`, and let `ν` be
the cocharacter of the contraction. Then the classes of these modifications are those of the loops
`h ν (t) ^ n i` for arcs `h`, and all modifications with such classes occur.

## Main results

* `MainEquivalence.PushMap.IsOffMap.lift_loopSection_iff`: loops between frames of both bundles.
* `SatakeTheory.MainEquivalence.hasClass_of_isPush`: the class of a modification with a frame.
* `SatakeTheory.MainEquivalence.exists_hasClass_of_isOffMap`: the classes.
* `SatakeTheory.MainEquivalence.exists_pushMap_of_hasClass`: **all such modifications occur.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G Y V : Over B} [GrpObj G] {E T : SchemeTorsor G Y}
  {N : SchemeTorsor G V} {v : V ⟶ Y}

/-- A map to `E` factors through an inverse image of `T` that maps to `E`. -/
theorem exists_comp_pullbackFst (b : MapOver v (T.pullback (v ≫ 𝟙 Y)) E) (o : MapOver v N E) :
    ∃ (a₀ : MapOver (𝟙 V) N (T.pullback (v ≫ 𝟙 Y))) (a : MapOver v N T),
      a₀.hom ≫ b.hom = o.hom ∧ a₀.hom ≫ T.pullbackFst (v ≫ 𝟙 Y) = a.hom :=
  ⟨b.lift o (𝟙 V) (Category.id_comp v), (b.lift o (𝟙 V) (Category.id_comp v)).compOver
    (.ofPullback T (v ≫ 𝟙 Y)) ((Category.id_comp _).trans (Category.comp_id v)),
      lift_hom_fst _ _ _ _, rfl⟩

/-- The base point of a point that a translation takes to the restriction of `ρ`. -/
theorem comp_proj_comp_of_act (o : MapOver v N E) {D D' : Over B} {t : D' ⟶ N.tot} {g : D' ⟶ G}
    {j : D' ⟶ D} {ρ : D ⟶ E.tot}
    (h : CartesianMonoidalCategory.lift (t ≫ o.hom) g ≫ E.act = j ≫ ρ) :
    (t ≫ N.proj) ≫ v = j ≫ ρ ≫ E.proj := by
  rw [← Category.assoc j, ← h, Category.assoc _ E.act, E.act_proj, lift_fst_assoc, Category.assoc,
    Category.assoc, o.isPullback.w]

end AlgebraicGeometry.SchemeTorsor.MapOver

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {c : Contraction (hopfGroup k H)} {Y Y₀ V : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor (hopfGroup k H) Y}
  {q : Y ⟶ Y₀} {Q : SchemeTorsor (hopfGroup k H) Y₀} {m : PushMap c s E q Q} {v : V ⟶ Y}
  {o : MapOver v (Q.pullback (v ≫ q)) E}

/-- **Loops between frames** of a bundle and of its push differ by a power of the cocharacter. -/
theorem PushMap.IsOffMap.lift_loopSection_iff (hm : m.IsOffMap v o)
    {ν : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν) {A : CommAlgCat.{u} k}
    {x : discOver k A ⟶ (E.prod L).tot} {n : ℕ}
    (hx : lineMonoidEquiv (A := PowerSeries A) (x ≫ E.prodSnd L ≫ s.toFun) = PowerSeries.X ^ n)
    {t : puncturedDiscOver k A ⟶ (Q.pullback (v ≫ q)).tot}
    (ht : (t ≫ (Q.pullback (v ≫ q)).proj) ≫ v =
      puncturedDiscInclusion k A ≫ x ≫ (E.prod L).proj) (g : LoopGroup k H A) :
    lift (t ≫ Q.pullbackFst (v ≫ q)) (loopSection k H A g) ≫ Q.act =
        puncturedDiscInclusion k A ≫ x ≫ m.hom ↔
      lift (t ≫ o.hom) (loopSection k H A
          (g * constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n))) ≫ E.act =
        puncturedDiscInclusion k A ≫ x ≫ E.prodFst L := by
  obtain ⟨u, hu, huν⟩ := exists_coordinatePower H A n
  obtain ⟨p, hp, hp₁, hp₂⟩ := hm.exists_point (x := puncturedDiscInclusion k A ≫ x)
    (by rw [Category.assoc]; exact hu _ hx) (ht.trans (Category.assoc _ _ _).symm)
  let r := lift t (loopSection k H A (g * constantLoop k H A
    (AffineGrassmannian.tPow k H ν ^ n))) ≫ (Q.pullback (v ≫ q)).act
  have h₁ : r ≫ Q.pullbackFst (v ≫ q) =
      lift (lift (t ≫ Q.pullbackFst (v ≫ q)) (loopSection k H A g) ≫ Q.act)
        (u ≫ c.cocharacter) ≫ Q.act := by
    rw [hν, huν, lift_loopSection_mul]
    exact (Tori.lift_act_mapOver (MapOver.ofPullback Q (v ≫ q)) t _).symm
  have h₂ := Tori.lift_act_mapOver o t (loopSection k H A (g * constantLoop k H A
    (AffineGrassmannian.tPow k H ν ^ n)))
  have h₃ : r ≫ (Q.pullback (v ≫ q)).proj = p ≫ (Q.pullback (v ≫ q)).proj := by
    rw [hp, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc]
  refine ⟨fun h => ?_, fun h => SchemeTorsor.point_eq_of_act_eq (g := u ≫ c.cocharacter) ?_⟩
  · have e : r = p := (Q.isPullback_pullbackFst (v ≫ q)).hom_ext
      (by rw [h₁, h, hp₁, Category.assoc]) h₃
    rw [h₂, ← Category.assoc, ← hp₂]
    exact congrArg (· ≫ o.hom) e
  · have e : r = p := o.isPullback.hom_ext (h₂.symm.trans (h.trans
      ((Category.assoc _ _ _).symm.trans hp₂.symm))) h₃
    rw [← h₁, e, hp₁, Category.assoc]

/-- Loops between frames of a bundle and of its push, for an inverse image of the bundle. -/
theorem PushMap.IsOffMap.exists_lift_loopSection (hm : m.IsOffMap v o)
    {ν : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν) {A : CommAlgCat.{u} k}
    {Y' V' : Over (Spec (CommRingCat.of k))} {b : Y' ⟶ Y} {v' : V' ⟶ Y'} {w : V' ⟶ V}
    {E' : SchemeTorsor (hopfGroup k H) Y'} {N : SchemeTorsor (hopfGroup k H) V'}
    (o' : MapOver v' N E') (j : MapOver w N (Q.pullback (v ≫ q))) (e : MapOver b E' E)
    (he : o'.hom ≫ e.hom = j.hom ≫ o.hom) {p : N.tot ⟶ Q.tot}
    (hp : j.hom ≫ Q.pullbackFst (v ≫ q) = p) {t : puncturedDiscOver k A ⟶ N.tot}
    {z : discOver k A ⟶ Y'} (ht : (t ≫ N.proj) ≫ v' = puncturedDiscInclusion k A ≫ z)
    {x : discOver k A ⟶ (E.prod L).tot} (hx : x ≫ (E.prod L).proj = z ≫ b) {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries A) (x ≫ E.prodSnd L ≫ s.toFun) = PowerSeries.X ^ n)
    {g : LoopGroup k H A} (hg : lift (t ≫ p) (loopSection k H A g) ≫ Q.act =
      puncturedDiscInclusion k A ≫ x ≫ m.hom) :
    ∃ τ : discOver k A ⟶ E'.tot, τ ≫ E'.proj = z ∧
      lift (t ≫ o'.hom) (loopSection k H A
          (g * constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n))) ≫ E'.act =
        puncturedDiscInclusion k A ≫ τ := by
  have hz : (t ≫ o'.hom) ≫ E'.proj = puncturedDiscInclusion k A ≫ z := by
    rw [Category.assoc, o'.isPullback.w, ← Category.assoc, ht]
  have h₁ : (x ≫ E.prodFst L) ≫ E.proj = z ≫ b := by
    rw [← hx, SchemeTorsor.prod_proj, Category.assoc]
  have h₂ : (t ≫ o'.hom) ≫ e.hom = (t ≫ j.hom) ≫ o.hom := by
    rw [Category.assoc, he, Category.assoc]
  have h₃ : ((t ≫ j.hom) ≫ (Q.pullback (v ≫ q)).proj) ≫ v =
      puncturedDiscInclusion k A ≫ x ≫ (E.prod L).proj := by
    rw [hx, ← Category.assoc _ z, ← hz, Category.assoc _ _ b, ← e.isPullback.w,
      ← Category.assoc _ e.hom, h₂, Category.assoc _ o.hom, o.isPullback.w, Category.assoc]
  refine ⟨e.isPullback.lift _ _ h₁, e.isPullback.lift_snd _ _ h₁, e.isPullback.hom_ext ?_ ?_⟩
  · rw [← Tori.lift_act_mapOver, h₂, Category.assoc (puncturedDiscInclusion k A),
      e.isPullback.lift_fst _ _ h₁]
    exact (hm.lift_loopSection_iff hν hn h₃ g).1 (by rwa [Category.assoc, hp])
  · rw [Category.assoc, E'.act_proj, lift_fst_assoc, hz, Category.assoc,
      e.isPullback.lift_snd _ _ h₁]

/-- A frame of a bundle, moved by a power of the cocharacter, is one of the push over the same
base. -/
theorem PushMap.IsOffMap.exists_frame {T : SchemeTorsor (hopfGroup k H) Y}
    {m : PushMap c s E (𝟙 Y) T} {b : MapOver v (T.pullback (v ≫ 𝟙 Y)) E} (hb : m.IsOffMap v b)
    {ν : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν) {A : CommAlgCat.{u} k}
    {N : SchemeTorsor (hopfGroup k H) V} {o : MapOver v N E} {a : MapOver v N T}
    {a₀ : MapOver (𝟙 V) N (T.pullback (v ≫ 𝟙 Y))} (h₀ : a₀.hom ≫ b.hom = o.hom)
    (ha : a₀.hom ≫ T.pullbackFst (v ≫ 𝟙 Y) = a.hom) {t : puncturedDiscOver k A ⟶ N.tot}
    {ρ : discOver k A ⟶ E.tot} {l : discOver k A ⟶ L.tot} (hl : ρ ≫ E.proj = l ≫ L.proj) {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries A) (l ≫ s.toFun) = PowerSeries.X ^ n)
    {g : LoopGroup k H A} (h : lift (t ≫ o.hom) (loopSection k H A
      (g * constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n))) ≫ E.act =
        puncturedDiscInclusion k A ≫ ρ) :
    ∃ τ : discOver k A ⟶ T.tot, τ ≫ T.proj = ρ ≫ E.proj ∧
      lift (t ≫ a.hom) (loopSection k H A g) ≫ T.act = puncturedDiscInclusion k A ≫ τ := by
  let x := (E.isPullback_prodFst L).lift ρ l hl
  have hx₁ : x ≫ E.prodFst L = ρ := IsPullback.lift_fst ..
  have hx₂ : x ≫ E.prodSnd L = l := IsPullback.lift_snd ..
  have hx : x ≫ (E.prod L).proj = ρ ≫ E.proj := by rw [SchemeTorsor.prod_proj, reassoc_of% hx₁]
  refine ⟨x ≫ m.hom, by rw [Category.assoc, m.hom_proj, Category.comp_id, hx], ?_⟩
  rw [← ha, ← Category.assoc]
  refine (hb.lift_loopSection_iff hν (x := x) (n := n) (t := t ≫ a₀.hom) ?_ ?_ g).2 ?_
  · rw [reassoc_of% hx₂, hn]
  · rw [hx, ← o.comp_proj_comp_of_act h, Category.assoc t, a₀.isPullback.w, Category.comp_id]
  · rw [hx₁, Category.assoc, h₀, h]

/-- A frame of a torsor is one of its inverse image. -/
theorem exists_frame_pullback {N : SchemeTorsor (hopfGroup k H) V} {a : MapOver v N (Q.pullback q)}
    {p : N.tot ⟶ Q.tot} (ha : a.hom ≫ Q.pullbackFst q = p) {A : CommAlgCat.{u} k}
    {t : puncturedDiscOver k A ⟶ N.tot} {f : discOver k A ⟶ Q.tot}
    (ht : t ≫ p = puncturedDiscInclusion k A ≫ f) {z : discOver k A ⟶ Y} (hf : f ≫ Q.proj = z ≫ q)
    (hz : (t ≫ N.proj) ≫ v = puncturedDiscInclusion k A ≫ z) :
    ∃ τ : discOver k A ⟶ (Q.pullback q).tot, τ ≫ (Q.pullback q).proj = z ∧
      lift (t ≫ a.hom) (loopSection k H A 1) ≫ (Q.pullback q).act =
        puncturedDiscInclusion k A ≫ τ := by
  have h := Q.isPullback_pullbackFst q
  refine ⟨h.lift f z hf, h.lift_snd _ _ _, (lift_loopSection_one _ (t ≫ a.hom)).trans
    (h.hom_ext ?_ ?_)⟩
  · rw [Category.assoc, Category.assoc, h.lift_fst, ha, ht]
  · rw [Category.assoc, Category.assoc, a.isPullback.w, h.lift_snd, ← hz, Category.assoc]

/-- A push over the same base and a map of it to a torsor give a push. -/
theorem PushMap.IsOffMap.exists_of_hom {T : SchemeTorsor (hopfGroup k H) Y}
    {m : PushMap c s E (𝟙 Y) T} {b : MapOver v (T.pullback (v ≫ 𝟙 Y)) E} (hb : m.IsOffMap v b)
    {a₀ : MapOver (𝟙 V) (Q.pullback (v ≫ q)) (T.pullback (v ≫ 𝟙 Y))}
    (h₀ : a₀.hom ≫ b.hom = o.hom) {a : MapOver v (Q.pullback (v ≫ q)) T}
    (ha : a₀.hom ≫ T.pullbackFst (v ≫ 𝟙 Y) = a.hom)
    {a' : MapOver v (Q.pullback (v ≫ q)) (Q.pullback q)}
    (ha' : a'.hom ≫ Q.pullbackFst q = Q.pullbackFst (v ≫ q)) {i : Y ⟶ Y} (hi : i = 𝟙 Y)
    {m₁ : MapOver i T (Q.pullback q)} {j : (Q.pullback (v ≫ q)).tot ⟶ (Q.pullback (v ≫ q)).tot}
    (hj : j = 𝟙 _) (hm₁ : a.hom ≫ m₁.hom = j ≫ a'.hom) :
    ∃ m' : PushMap c s E q Q, m'.IsOffMap v o := by
  subst hi hj
  let m₂ : MapOver q T Q := m₁.compOver (.ofPullback Q q) (Category.id_comp q)
  have hm₂ : a.hom ≫ m₂.hom = Q.pullbackFst (v ≫ q) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hm₁, Category.id_comp]
    exact ha'
  refine ⟨{ m.comp m₂ with hom_proj := (m.comp m₂).hom_proj.trans (by rw [Category.id_comp]) },
    fun {S} x u r h₁ h₂ h₃ => ?_⟩
  rw [← h₀, ← Category.assoc]
  refine hb x u (r ≫ a₀.hom) h₁ (m₂.isPullback.hom_ext ?_ ?_) ?_
  · rw [Category.assoc r, ha, Category.assoc r, hm₂, h₂, ← Tori.lift_act_mapOver]
    exact congrArg (lift · _ ≫ Q.act) (Category.assoc _ _ _).symm
  · rw [Category.assoc r, ha, Category.assoc r, a.isPullback.w, h₃, Category.assoc, T.act_proj,
      lift_fst_assoc, Category.assoc, m.hom_proj, Category.comp_id]
  · rw [← h₃, Category.assoc, ← Category.assoc a₀.hom, a₀.isPullback.w]
    simp

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {A : CommAlgCat.{u} k}

/-- The frame of a framed point on the disc of series. -/
theorem FramedPoint.exists_seriesFrame (F : FramedPoint P) (φ : P.algebra →ₐ[k] A) :
    ∃ f : discOver k A ⟶ P.torsor.tot, puncturedDiscInclusion k A ≫ f =
        seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ F.band φ ∧
      f ≫ P.torsor.proj = (seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫
        pointDiscι (movedPoint F.point φ)) ≫ X ◁ algHomEquivSpec φ := by
  refine ⟨seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫
    functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ) rfl) ≫ F.frame.hom, ?_, ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (seriesOff_comp F.isAffineOpen F.isCoordinate (F.isDiscIn φ)).symm)).trans
        (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, PointSection.discMap_comp _ rfl F.frame.isDiscToCurve
      (isDiscToCurve_pointDiscι _), Category.assoc]
    rfl

variable {c : Contraction (hopfGroup k H)} {L : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)}
  {s : SectionOfLine L}

/-- An arc takes the frame of a push to the image of a frame of the bundle and the line. -/
theorem FramedPoint.HasOrder.exists_arc {F : FramedPoint P} {φ : P.algebra →ₐ[k] A} {n : ℕ}
    (hs : F.HasOrder φ s n) {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    (m : PushMap c s E (X ◁ algHomEquivSpec φ) P.torsor)
    (σ : PointSection (⟨A, E⟩ : BunPoint X (hopfGroup k H)) (movedPoint F.point φ)) :
    ∃ (g : ArcGroup k H A) (x : discOver k A ⟶ (E.prod L).tot),
      x ≫ (E.prod L).proj = seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫
        pointDiscι (movedPoint F.point φ) ∧
      lineMonoidEquiv (A := PowerSeries A) (x ≫ E.prodSnd L ≫ s.toFun) = PowerSeries.X ^ n ∧
      lift (seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ F.band φ)
          (loopSection k H A (ArcGroup.toLoopGroup k H A g)) ≫ P.torsor.act =
        puncturedDiscInclusion k A ≫ x ≫ m.hom := by
  obtain ⟨l, hl, hn⟩ := hs
  obtain ⟨f, hf, hf'⟩ := F.exists_seriesFrame φ
  let on := seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ)
  have hτ : (on ≫ σ.hom) ≫ E.proj = on ≫ pointDiscι (movedPoint F.point φ) :=
    (Category.assoc _ _ _).trans (congrArg (on ≫ ·)
      (discToCurve_eq σ.isDiscToCurve (isDiscToCurve_pointDiscι _)))
  let x : discOver k A ⟶ (E.prod L).tot :=
    (E.isPullback_prodFst L).lift (on ≫ σ.hom) l (hτ.trans hl.symm)
  have hx₂ : x ≫ E.prodSnd L = l := IsPullback.lift_snd _ _ _ _
  have hx : x ≫ (E.prod L).proj = on ≫ pointDiscι (movedPoint F.point φ) := by
    rw [SchemeTorsor.prod_proj, ← Category.assoc, (E.isPullback_prodFst L).lift_fst, hτ]
  have hm : (x ≫ m.hom) ≫ P.torsor.proj =
      (on ≫ pointDiscι (movedPoint F.point φ)) ≫ X ◁ algHomEquivSpec φ := by
    rw [← hx, Category.assoc, m.hom_proj, Category.assoc]
  obtain ⟨a, ha⟩ := P.torsor.exists_lift_comp_act_eq (hf'.trans hm.symm)
  refine ⟨Points.ofAlgHom k H (algHomEquivSpec.symm a), x, hx, by rw [← Category.assoc, hx₂, hn],
    ?_⟩
  rw [← ha, ← hf, comp_lift_assoc]
  exact congrArg (lift _ · ≫ P.torsor.act) ((loopSection_toLoopGroup k H A _).trans
    (congrArg (puncturedDiscInclusion k A ≫ ·) (algHomEquivSpec.apply_symm_apply a)))

variable [Algebra.FinitePresentation k H] {I : Type u} [Fintype I] (F : I → FramedPoint P)
  (hF : AreApart fun i => (F i).point) {ν : H →ₐc[k] AddMonoidAlgebra k ℤ}
  (hν : c.cocharacter = groupMap ν)

include hF hν

/-- **The class of a modification** with a frame that the push takes to a translate of the given
one. -/
theorem hasClass_of_isPush {B : CommAlgCat.{u} k} {φ₀ : P.algebra →ₐ[k] A}
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    {o : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ₀))
      (P.torsor.pullback (offToBase _ φ₀)) S}
    {M' : Modification B (fun i => (F i).point) P.torsor} {φ : A →ₐ[k] B}
    (hM : Modification.IsPush φ ⟨φ₀, S, o⟩ M') {m : PushMap c s S (X ◁ algHomEquivSpec φ₀) P.torsor}
    (hm : m.IsOffMap (graphsComplementι (paramTuple (fun i => (F i).point) φ₀)) o) (i : I)
    {x : discOver k B ⟶ (S.prod L).tot} (hx : x ≫ (S.prod L).proj =
      (seriesOn (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn M'.map) ≫
        pointDiscι (movedPoint (F i).point M'.map)) ≫ X ◁ algHomEquivSpec φ) {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries B) (x ≫ S.prodSnd L ≫ s.toFun) =
      PowerSeries.X ^ n) {g : LoopGroup k H B}
    (hg : lift (seriesOff (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn M'.map) ≫
        (F i).band M'.map) (loopSection k H B g) ≫ P.torsor.act =
      puncturedDiscInclusion k B ≫ x ≫ m.hom) :
    (F i).HasClass M' (loopTorsorClass k H B
      (g * constantLoop k H B (AffineGrassmannian.tPow k H ν ^ n))) := by
  obtain ⟨hφ, e, he⟩ := hM
  obtain ⟨-, ⟨t, q, d, ht, h₀, -⟩, -⟩ := existsUnique_hasClass F hF M' i
  let on := seriesOn (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn M'.map)
  let off := seriesOff (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn M'.map)
  have ht' : ((off ≫ t) ≫ (P.torsor.pullback (offToBase (fun i => (F i).point) M'.map)).proj) ≫
      graphsComplementι (paramTuple (fun i => (F i).point) M'.map) =
        puncturedDiscInclusion k B ≫ on ≫ pointDiscι (movedPoint (F i).point M'.map) := by
    rw [← Category.assoc _ on, ← seriesOff_comp (F i).isAffineOpen (F i).isCoordinate
      ((F i).isDiscIn M'.map), Category.assoc off, Category.assoc off, Category.assoc off,
      comp_proj_comp M'.off d h₀]
  have ht₁ : (off ≫ t) ≫ P.torsor.pullbackFst (offToBase (fun i => (F i).point) M'.map) =
      off ≫ (F i).band M'.map := (Category.assoc _ _ _).trans (congrArg (off ≫ ·) ht)
  obtain ⟨τ, hτ, h⟩ := hm.exists_lift_loopSection hν (A := B) M'.off (offMap _ P.torsor hφ) e he
    (offMap_hom_fst hφ) ht' hx hn ((congrArg (lift · _ ≫ P.torsor.act) ht₁).trans hg)
  exact (F i).hasClass_loopTorsorClass_iff.2 ⟨off ≫ t, τ, ht₁, hτ, h⟩

variable {M : Modification A (fun i => (F i).point) P.torsor} {n : I → ℕ}
  (hs : ∀ i, (F i).HasOrder M.map s (n i))

include hs

/-- **The classes of a bundle with its push** are those of arcs times powers of the cocharacter. -/
theorem exists_hasClass_of_isOffMap
    {m : PushMap c s M.source (X ◁ algHomEquivSpec M.map) P.torsor}
    (hm : m.IsOffMap (graphsComplementι (paramTuple (fun i => (F i).point) M.map)) M.off) (i : I)
    (σ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H))
      (movedPoint (F i).point M.map)) :
    ∃ h : ArcGroup k H A, (F i).HasClass M (loopTorsorClass k H A
      (ArcGroup.toLoopGroup k H A h *
        constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i))) := by
  obtain ⟨h, x, hx, hn, hh⟩ := (hs i).exists_arc m σ
  exact ⟨h, hasClass_of_isPush F hF hν (.refl M) hm i (hx.trans ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) Modification.whiskerLeft_algHomEquivSpec_id.symm))) hn hh⟩

/-- **Modifications with such classes have the push**, if the section is invertible off the
points. -/
theorem exists_pushMap_of_hasClass
    (hs' : ∃ u, L.pullbackFst (graphsComplementι (paramTuple (fun i => (F i).point) M.map)) ≫
      s.toFun = u ≫ lineUnitsInclusion k)
    (h : ∀ i, ∃ h : ArcGroup k H A, (F i).HasClass M (loopTorsorClass k H A
      (ArcGroup.toLoopGroup k H A h *
        constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i)))) :
    ∃ m : PushMap c s M.source (X ◁ algHomEquivSpec M.map) P.torsor,
      m.IsOffMap (graphsComplementι (paramTuple (fun i => (F i).point) M.map)) M.off := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c s M.source)
  obtain ⟨b, hb, -⟩ := PushMap.existsUnique_isOffMap τ hs'
  obtain ⟨a₀, a, h₀, ha⟩ := b.exists_comp_pullbackFst M.off
  obtain ⟨a', ha'⟩ := SchemeTorsor.exists_pullback_mapOver P.torsor
    (rfl : _ = offToBase (fun i => (F i).point) M.map)
  let MT : Modification A (fun i => (F i).point) P.torsor := ⟨M.map, T, a⟩
  let MN : Modification A (fun i => (F i).point) P.torsor :=
    ⟨M.map, P.torsor.pullback (X ◁ algHomEquivSpec M.map), a'⟩
  have key (i : I) (c') (hc' : (F i).HasClass MT c') : (F i).HasClass MN c' := by
    obtain ⟨l, hl, hn⟩ := hs i
    obtain ⟨f, hf, hf'⟩ := (F i).exists_seriesFrame M.map
    obtain ⟨h, hi⟩ := h i
    obtain ⟨t, ρ, ht, hρ, hi⟩ := (F i).hasClass_loopTorsorClass_iff.1 hi
    have hv := M.off.comp_proj_comp_of_act hi
    obtain ⟨σ, hσ, e₁⟩ := exists_frame_pullback (Q := P.torsor) (a := MN.off) ha' (ht.trans hf.symm)
      (hf'.trans (congrArg (· ≫ X ◁ algHomEquivSpec M.map) hρ.symm)) hv
    obtain ⟨σ', hσ', e₂⟩ := hb.exists_frame hν (a := MT.off) h₀ ha (hρ.trans hl.symm) hn hi
    rw [(existsUnique_hasClass F hF MT i).unique hc' ((F i).hasClass_loopTorsorClass_iff.2
      ⟨t, σ', ht, hσ'.trans hρ, e₂⟩), ← one_mul (ArcGroup.toLoopGroup k H A h), loopTorsorClass_mul]
    exact (F i).hasClass_loopTorsorClass_iff.2 ⟨t, σ, ht, hσ.trans hρ, e₁⟩
  obtain ⟨h₁, m₁, hm₁⟩ := isPush_id_of_hasClass hF (M := MN) (M' := MT) rfl key
  exact hb.exists_of_hom h₀ ha ha' Modification.whiskerLeft_algHomEquivSpec_id
    (Modification.offMap_id h₁) hm₁

end SatakeTheory.MainEquivalence

end
