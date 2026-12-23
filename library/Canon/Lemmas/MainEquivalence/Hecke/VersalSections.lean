import Canon.Lemmas.MainEquivalence.Hecke.ChangedSections
import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Levels.RelativeCharts
import Canon.Lemmas.MainEquivalence.Uniformisation.VersalCharts
import Canon.MainEquivalence.ChangedBundle

/-!
# Versal sections on the disc at a moving point

Let a bundle over an algebra have a section on the disc at a point of the curve, which moves over an
affine scheme `Spec C`.  The section is versal if the family is versal for bundles with a section,
up to arcs that are `1` to a given order.  Versal families of bundles have such sections over smooth
coverings.  Loops over an algebra `B` change the bundle over the product with `Spec B`, and if their
level is small, then the new bundles are versal, relative to `B` and `C`.

## Main definition

* `SatakeTheory.MainEquivalence.PointSection.IsVersal`

## Main results

* `SatakeTheory.MainEquivalence.PointSection.exists_hom_seriesPart`: modifications as bundles changed
  by loops.
* `SatakeTheory.MainEquivalence.PointSection.IsVersal.hasRelativeLifting`: the bundles changed by
  loops.
* `SatakeTheory.MainEquivalence.exists_versalSection`: versal sections exist.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral Opposite SatakeTheory.OpenWindow
open DerivedGeometry.ClassicalPrestack (HasRelativeLifting)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)
open SchemeTorsor (MapOver)
open scoped TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Z U U' : Over B} {P : SchemeTorsor G Z}
  {S : SchemeTorsor G Y} {i : U ⟶ Y} {f : U ⟶ Z}

/-- Let a torsor agree with the inverse image of another one on a part of its base. Then on a
smaller part it maps to that one. -/
theorem exists_mapOver_of_part [Mono i] (m : MapOver i (P.pullback f) S) (u : U' ⟶ U)
    {i' : U' ⟶ Y} (h : u ≫ i = i') {f' : U' ⟶ Z} (h' : u ≫ f = f') :
    ∃ t : MapOver f' (S.pullback i') P,
      ∀ {T : Over B} (z : T ⟶ (S.pullback i').tot) (q : T ⟶ (P.pullback f).tot),
        z ≫ S.pullbackFst i' = q ≫ m.hom → z ≫ t.hom = q ≫ P.pullbackFst f := by
  let a := (MapOver.ofPullback S i).lift m (𝟙 U) (Category.id_comp i)
  let c := (MapOver.ofPullback S i).lift (.ofPullback S i') u h
  have ha : a.hom ≫ S.pullbackFst i = m.hom := MapOver.lift_hom_fst _ _ _ _
  have hc : c.hom ≫ S.pullbackFst i = S.pullbackFst i' := MapOver.lift_hom_fst _ _ _ _
  let b := a.toIso rfl
  have hb : a.hom ≫ b.inv.hom = 𝟙 _ := by
    rw [← MapOver.toIso_hom_hom a rfl, ← comp_hom, b.hom_inv_id, id_hom]
  refine ⟨(c.comp (.ofIso b.symm)).compOver (.ofPullback P f) (by rw [Category.comp_id, h']),
    fun {T} z q hz => ?_⟩
  have h₁ : z ≫ c.hom = q ≫ a.hom := by
    refine (S.isPullback_pullbackFst i).hom_ext ?_ ?_
    · rw [Category.assoc, hc, Category.assoc, ha, hz]
    · rw [← cancel_mono i]
      have h₂ := congrArg (· ≫ S.proj) hz
      simp only [Category.assoc, S.pullbackFst_proj, m.isPullback.w] at h₂
      rw [Category.assoc, Category.assoc, reassoc_of% c.isPullback.w, h, h₂, Category.assoc,
        Category.assoc, reassoc_of% a.isPullback.w]
  show z ≫ (c.hom ≫ b.inv.hom) ≫ P.pullbackFst f = _
  rw [Category.assoc, ← Category.assoc z, h₁, Category.assoc, ← Category.assoc a.hom, hb,
    Category.id_comp]

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.OffPoint

open AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscFamily Φ X} {A A' : J}
  {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A)))}
  {s : C.disc.obj (op A) ⟶ E.tot} {hs : s ≫ E.proj = C.discMap.app (op A)}
  {S : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A')))}
  {r : C.disc.obj (op A') ⟶ S.tot} {hr : r ≫ S.proj = C.discMap.app (op A')}

/-- Maps to a bundle changed by a loop. -/
theorem exists_hom_move (f : A ⟶ A') {c : C.meet.obj (op A') ⟶ G}
    (t : MapOver (C.off.map f.op ≫ C.offMap.app (op A)) (S.pullback (C.offMap.app (op A'))) E)
    (h : (lift (framePoint S r hr) c ≫ (S.pullback (C.offMap.app (op A'))).act) ≫ t.hom =
      C.meet.map f.op ≫ C.toDisc.app (op A) ≫ s) :
    ∃ e : ofTorsor E s hs ⟶ (ofTorsor S r hr).move c, e.map = f := by
  let T := (MapOver.ofPullback E (C.offMap.app (op A))).lift t (C.off.map f.op) rfl
  have hT : T.hom ≫ E.pullbackFst _ = t.hom := MapOver.lift_hom_fst _ _ _ _
  refine ⟨⟨f, T, (E.isPullback_pullbackFst _).hom_ext ?_ ?_⟩, rfl⟩
  · rw [Category.assoc, hT, h, Category.assoc, framePoint_fst]
  · rw [Category.assoc, T.isPullback.w, ← Category.assoc, ((ofTorsor S r hr).move c).point_proj,
      Category.assoc, framePoint_proj]
    exact (C.toOff.naturality f.op).symm

end ClassicalLanglands.OffPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : CommAlgCat.{u} k} {ν : testScheme C ⟶ X} {V : X.left.Opens}
  (hν : ⊤ ≤ ν.left ⁻¹ᵁ V) {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace PointSection

variable {P : BunPoint X (hopfGroup k H)} {η : C ⟶ P.algebra}
  (σ : PointSection P (pointUnder ν (Under.mk η)))

/-- The section on the disc of series. -/
def seriesFrame : discOver k P.algebra ⟶ P.torsor.tot :=
  seriesOn hV hs ((pointsUnder hν).obj (Under.mk η)).isDiscIn ≫ σ.hom

theorem seriesFrame_proj : σ.seriesFrame hν hV hs ≫ P.torsor.proj =
    movingι hV hs ((pointsUnder hν).obj (Under.mk η)) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (discToCurve_eq σ.isDiscToCurve (isDiscToCurve_pointDiscι _)))

variable (I : Type u) [Fintype I] [Nonempty I]

/-- The bundle off the point. -/
abbrev seriesPart : OffPoint (hopfGroup k H) (discsUnder hν hV hs I) :=
  .ofTorsor (A := Under.mk η) P.torsor (σ.seriesFrame hν hV hs) (σ.seriesFrame_proj hν hV hs)

variable [Algebra.FinitePresentation k H] {I} {y : I → (testScheme P.algebra ⟶ X)}
  (hy : ∀ i, y i = pointUnder ν (Under.mk η)) {A : CommAlgCat.{u} k} {M : Modification A y P.torsor}
  {g : LoopGroup k H A}

/-- **A modification with the class of a loop** is the bundle changed by the loop. -/
theorem exists_hom_seriesPart
    (hc : σ.modificationClass hy hV hs (fun _ _ => hν trivial) M = loopTorsorClass k H A g) :
    ∃ (r : discOver k A ⟶ M.source.tot) (hr : r ≫ M.source.proj =
      movingι hV hs ((pointsUnder hν).obj (Under.mk (η ≫ CommAlgCat.ofHom M.map))))
      (e : σ.seriesPart hν hV hs I ⟶ (OffPoint.ofTorsor (C := discsUnder hν hV hs I)
        (A := Under.mk (η ≫ CommAlgCat.ofHom M.map)) M.source r hr).move (loopSection k H A g⁻¹)),
      e.map = Under.homMk (CommAlgCat.ofHom M.map) rfl := by
  let φ : P.algebra ⟶ A := CommAlgCat.ofHom M.map
  let B : Under C := Under.mk (η ≫ φ)
  let f : Under.mk η ⟶ B := Under.homMk φ rfl
  have hB : movedPoint (pointUnder ν (Under.mk η)) M.map = pointUnder ν B :=
    (pointUnder_eq ν f).symm
  have hyB (i : I) : paramTuple y M.map i = pointUnder ν B :=
    (paramTuple_eq_movedPoint hy M.map i).trans hB
  obtain ⟨r, hr, hr'⟩ := σ.exists_series_of_class hV hs hy (fun _ _ => hν trivial) hc
  have hr : r ≫ M.source.proj = movingι hV hs ((pointsUnder hν).obj B) := by
    have h {x : testScheme A ⟶ X} (h : x = pointUnder ν B) (hx : IsDiscIn V (pointDisc x)) :
        seriesOn hV hs hx ≫ pointDiscι x = movingι hV hs ((pointsUnder hν).obj B) := by
      subst h
      rfl
    exact hr.trans (h hB _)
  let u : graphsComplement (fun _ : I => pointUnder ν B) ⟶ graphsComplement (paramTuple y M.map) :=
    graphsComplementMap (𝟙 _) _ _ fun i => (hyB i).symm.trans (Category.id_comp _).symm
  have hu : u ≫ graphsComplementι (paramTuple y M.map) =
      graphsComplementι fun _ : I => pointUnder ν B := by
    rw [graphsComplementMap_ι, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hu' : u ≫ offToBase y M.map = (discsUnder hν hV hs I).off.map f.op ≫
      (discsUnder hν hV hs I).offMap.app (op (Under.mk η)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom φ) hu).trans
      (graphsComplementMap_ι (testHom φ) _ _ fun _ => pointUnder_eq ν f).symm)
  obtain ⟨t, ht⟩ := SchemeTorsor.exists_mapOver_of_part M.off u hu hu'
  refine ⟨r, hr, OffPoint.exists_hom_move (C := discsUnder hν hV hs I) f t ?_⟩
  have hx : IsDiscIn V (pointDisc (movedPoint (pointUnder ν (Under.mk η)) M.map)) :=
    isDiscIn_pointDisc fun _ _ => hν trivial
  refine (ht _ (seriesOff hV hs hx ≫ σ.bandSection hy M.map) ?_).trans ?_
  · refine (SchemeTorsor.lift_act_comp_hom (.ofPullback M.source _) _ _).trans
      (Eq.trans ?_ (hr'.trans (Category.assoc _ _ _).symm))
    exact congrArg (fun z => lift z (loopSection k H A g⁻¹) ≫ M.source.act)
      (OffPoint.framePoint_fst (C := discsUnder hν hV hs I) (A := B) M.source r hr)
  · exact (Category.assoc _ _ _).trans
      (σ.seriesOff_bandSection_fst hV hs hy (fun _ _ => hν trivial) M.map)

/-- A section on the disc at a point that moves over `Spec C` is *versal* to the order `m` if the
family of bundles with it is versal for bundles with a section, up to arcs that are `1` modulo
`t ^ m`. -/
def IsVersal (m : ℕ) : Prop :=
  (σ.seriesPart hν hV hs PUnit).IsVersal (thickenings C) fun A =>
    levelArcs (hopfGroup k H) m A.right

variable {σ hν hV hs} in
/-- **The bundles that loops make of a family with a versal section** are versal, relative to the
loops and to `C`. -/
theorem IsVersal.hasRelativeLifting [Algebra.Smooth k H] {m : ℕ} (hσ : σ.IsVersal hν hV hs m)
    {ρ : MatrixRealisation k H} {N : ℕ} (hm : 2 * N ≤ m) {Q : BunPoint X (hopfGroup k H)}
    {ψ : P.algebra ⟶ Q.algebra} {B : CommAlgCat.{u} k} {β : B ⟶ Q.algebra} {g : LoopGroup k H B}
    (hg : OneLabel.HasLevel ρ N g)
    (h : (Algebra.TensorProduct.productMap β.hom ψ.hom).toRingHom.FormallySmooth)
    (hc : IsChangedBy hV hs (x := pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) σ ψ
      ((loopGroupPresheaf k H).map β g)) :
    HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := Q) (B := .of k (B ⊗[k] C))
      (CommAlgCat.ofHom (Algebra.TensorProduct.productMap β.hom (η ≫ ψ).hom)) := by
  obtain ⟨A, S⟩ := Q
  change P.algebra ⟶ A at ψ
  change B ⟶ A at β
  obtain ⟨(M : Modification A (fun _ => pointUnder ν (Under.mk η)) P.torsor), hM,
    (hS : M.source = S), hc⟩ := hc
  subst hS
  obtain rfl : CommAlgCat.ofHom M.map = ψ := CommAlgCat.hom_ext hM
  obtain ⟨r, hr, e, he⟩ := σ.exists_hom_seriesPart hν hV hs (fun _ => rfl) hc
  have hβ : (Algebra.TensorProduct.productMap β.hom e.map.right.hom).toRingHom.FormallySmooth := by
    rw [he]
    exact h
  have hg' : OneLabel.HasLevel ρ N g⁻¹ := ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩
  refine hasRelativeLifting_of_isVersal (D := discsUnder hν hV hs PUnit)
    (A := Under.mk (η ≫ CommAlgCat.ofHom M.map)) (S := M.source) (r := r) (hr := hr) hσ e hβ ?_
    (fun T b => loopSection k H T.right ((loopGroupPresheaf k H).map b g⁻¹)) ?_ ?_ ?_
  · exact fun T T₀ f hf Q s₀ hs₀ => Q.exists_lift_disc_point hf.1
      (f.right.hom.toRingHom.isNilpotent_ker hf.2) (𝟙 _) (hs₀.trans (Category.comp_id _).symm)
  · exact congrArg (loopSection k H A) (map_inv ((loopGroupPresheaf k H).map β).hom g)
  · exact fun T T' f b => puncturedDiscOverMap_loopSection k H f.right _
  · exact fun T b h hh => exists_conj_levelArcs (hg'.map b.hom) hm hh

end PointSection

/-- **Versal families of bundles** have versal sections over smooth coverings. -/
theorem exists_versalSection [Algebra.Smooth k H] {E : BunPoint X (hopfGroup k H)}
    {η : C ⟶ E.algebra} (hη : HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := E) η)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (n : E ⟶ Q)
      (σ : PointSection Q (pointUnder ν (Under.mk (η ≫ n.map)))),
      n.map.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap n.map.hom.toRingHom) ∧
        σ.IsVersal hν hV hs m := by
  obtain ⟨Q, n, r, hr, hn, hn', h⟩ := exists_versal_level hν hV hs hη PUnit hm
  have hD := ((pointsUnder hν).obj (Under.mk (η ≫ n.map))).isDiscIn
  let σ : PointSection Q (pointUnder ν (Under.mk (η ≫ n.map))) :=
    { hom := inv (seriesOn hV hs hD) ≫ r
      isDiscToCurve := by
        rw [Category.assoc, hr, movingι, IsIso.inv_hom_id_assoc]
        exact isDiscToCurve_pointDiscι _ }
  have hσ : σ.seriesFrame hν hV hs = r := IsIso.hom_inv_id_assoc _ _
  have h' {r' : discOver k Q.algebra ⟶ Q.torsor.tot} (e : r' = r) (hr') :
      (OffPoint.ofTorsor (C := discsUnder hν hV hs PUnit) (A := Under.mk (η ≫ n.map)) Q.torsor r'
        hr').IsVersal (thickenings C) fun A => levelArcs (hopfGroup k H) m A.right := by
    subst e
    exact h
  exact ⟨Q, n, σ, hn, hn', h' hσ _⟩

end SatakeTheory.MainEquivalence

end
