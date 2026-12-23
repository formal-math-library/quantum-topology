import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedRoots
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GerbeSplitCharts
import Canon.Lemmas.MainEquivalence.UniversalPoints.Proofs.ChartPush
import Canon.Lemmas.MainEquivalence.UniversalPoints.SlicePoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SquareRoots

/-!
# Carried crystals on slices

Let the points of a prestack `P` over charts of `M` be slices of `B` whose zero section is the
complement of an open part of `B`, and let a half-twisted crystal on `B` have no arrows to those
that vanish over the open part. The direct image of its inverse image, from `P` to `M`, is zero.

## Main results

* `SatakeTheory.MainEquivalence.isZero_obj_of_sliceChart`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

/-- A set that spans a module over an equal algebra spans it. -/
theorem LanglandsStatement.span_eq_top_of_transportModule {k : Type u} [CommRing k]
    {R S : CommAlgCat.{u} k} (h : R = S) (M : ModuleCat.{u} S) {s : Set M}
    (hs : Submodule.span R (show Set (transportModule h M) from s) = ⊤) :
    Submodule.span S s = ⊤ := by
  subst h
  exact span_transportModule_eq_top rfl (transportModule rfl M) hs

/-- The universal points of a gerbe of square roots over the chart of a slice are a base change of
the projection of the slice. -/
theorem DerivedGeometry.ClassicalPrestack.SliceChart.exists_isPushout {k : Type u} [Field k]
    {B P M : ClassicalPrestack k} {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory} {U : ObjectProperty B.obj} {N : StackLine M}
    (S : SliceChart p q U) {x : (squareRootGerbe N).obj} (v : S.base ⟶ SquareRootPoint.point x)
    {b : StructuredArrow x (squareRootGerbeMap q (.refl (N.pullback q))).toFunctor}
    (hb : IsInitial b) :
    ∃ (f : S.chart.point ⟶ SquareRootPoint.point b.right)
      (κ : CommAlgCat.of k S.chart.base ⟶ (squareRootGerbe N).p.obj x),
      IsPushout (CommAlgCat.ofHom S.chart.projection) κ (P.p.map f) (algebraMapOver b) := by
  obtain ⟨b₀, hb₀, e, f, hf, hC, hX⟩ := S.exists_isInitial v
  obtain ⟨c, hc, i, hi⟩ := exists_isInitial_squareRootGerbe x hb₀
  let j := hc.uniqueUpToIso hb
  let j' : b₀.right ≅ SquareRootPoint.point b.right :=
    i ≪≫ (squareRootGerbeProj (N.pullback q)).toFunctor.mapIso ((StructuredArrow.proj _ _).mapIso j)
  have hj : b₀.hom ≫ q.map j'.hom = SquareRootPoint.Hom.point b.hom := by
    rw [show j'.hom = i.hom ≫ SquareRootPoint.Hom.point j.hom.right from rfl, q.map_comp,
      ← Category.assoc, hi]
    exact congrArg SquareRootPoint.Hom.point (StructuredArrow.w j.hom)
  have hv : algebraMapOver (.mk S.hom) ≫ P.p.map f = M.p.map v ≫ algebraMapOver b₀ :=
    (algebraMapOver_comp_map (b := .mk S.hom) (a := .mk (v ≫ b₀.hom)) f hf).trans ((congrArg
      (· ≫ eqToHom (q.w_obj _)) (M.p.map_comp v b₀.hom)).trans (Category.assoc _ _ _))
  let κ : CommAlgCat.of k S.chart.base ⟶ M.p.obj (SquareRootPoint.point x) :=
    CommAlgCat.ofHom ((M.p.map v).hom.comp S.equiv.symm.toAlgHom)
  have hκ (a) : (P.p.map f).hom (S.chart.coordinates.symm (MvPolynomial.C a)) =
      (algebraMapOver b₀).hom (κ.hom a) := by
    obtain ⟨a, rfl⟩ := S.equiv.surjective a
    rw [← S.coordinates_hom, AlgEquiv.symm_apply_apply]
    exact (ConcreteCategory.congr_hom hv a).trans (congrArg
      (fun a => (algebraMapOver b₀).hom ((M.p.map v).hom a)) (S.equiv.symm_apply_apply a).symm)
  have h : IsPushout (CommAlgCat.ofHom S.chart.projection) κ (P.p.map f) (algebraMapOver b₀) :=
    CommAlgCat.isPushout_of_coordinates S.chart.coordinates e hC hκ hX
  exact ⟨f ≫ j'.hom, κ, h.of_iso (.refl _) (.refl _) (.refl _) (P.p.mapIso j')
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((P.p.map_comp _ _).symm.trans (Category.id_comp _).symm)
    ((algebraMapOver_comp_map (a := .mk (SquareRootPoint.Hom.point b.hom)) j'.hom hj).trans
      (Category.id_comp _).symm)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B P : ClassicalPrestack k} {L : StackLine B}
  {U : ObjectProperty B.obj}

/-- Half-twisted crystals without arrows to those that vanish over an open part are carried by the
open part. -/
theorem isCarriedBy_restrictPointsι (hU : ∀ {x y : B.obj}, (x ⟶ y) → U x → U y)
    {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : ∀ Z, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj Z) →
      ∀ f : A ⟶ Z, f = 0) :
    IsCarriedBy (restrictPointsι (squareRootGerbe L) (fun y => U (SquareRootPoint.point y))
      fun f => hU (SquareRootPoint.Hom.point f)) ((ofHalfTwisted L).obj A) := fun _ hZ =>
  eq_zero_of_halfTwisted L hA fun y hy => (zeroOver_pullback_iff (O := Set.univ)).1
    (isZero_iff_zeroOver_univ.1 hZ) y ⟨trivial, ⟨_, hy⟩, rfl⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hL : ∀ (t : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)],
    (squareRootGerbe L).HasInfinitesimalLifting t → ∀ x : (squareRootGerbe L).obj,
      ∃ (d : (squareRootGerbe L).obj) (m : x ⟶ d) (n : t ⟶ d),
        ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
          m ≫ s = f ∧ n ≫ s = g)

include hL

/-- **Carried crystals on slices**: let the image of a contracting chart of `P` be a chart of `B`
whose zero section is the complement of an open part. At a square root over a base change of the
chart the direct image along its projection is zero. -/
theorem isZero_directImage_pullbackCrystals (hU : ∀ {x y : B.obj}, (x ⟶ y) → U x → U y)
    {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : ∀ Z, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj Z) →
      ∀ f : A ⟶ Z, f = 0)
    {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {K : StackLine P} (e : K.Iso (L.pullback p))
    (c : P.ContractingChart) [IsDomain c.base] {m : ℕ} (d : CoordinateSystem k c.base (Fin m))
    (hc : B.HasInfinitesimalLifting (p.obj c.point))
    (hz : ∀ {y : P.obj} (f : c.point ⟶ y), U (p.obj y) ↔ c.zeroIdeal.map (P.p.map f).hom = ⊤)
    {ω : K.module c.point} (hω : Submodule.span (P.p.obj c.point) {ω} = ⊤)
    {r : (squareRootGerbe K).obj} [Algebra.Smooth k ((squareRootGerbe K).p.obj r)]
    (i : c.point ⟶ (squareRootGerbeProj K).toFunctor.obj r) {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {κ : CommAlgCat.of k c.base ⟶ S} {f : S ⟶ (squareRootGerbe K).p.obj r}
    (h : IsPushout (CommAlgCat.ofHom c.projection) κ (P.p.map i) f) :
    IsZero ((directImage f.hom).obj ((chartComplex r).obj
      ((pullbackCrystals (squareRootGerbeMap p e)).obj ((ofHalfTwisted L).obj A)))) := by
  have hω' : Submodule.span (P.p.obj c.point) {e.app c.point ω} = ⊤ := by
    rw [← Set.image_singleton, ← LinearEquiv.coe_coe, ← Submodule.map_span, hω, Submodule.map_top,
      LinearEquiv.range]
  -- the algebras of `P` are those of `B`
  obtain ⟨⟨C, _, π⟩, _, _⟩ := P
  obtain ⟨(p : C ⥤ B.obj), hp⟩ := p
  have hp' : p ⋙ B.p = π := hp
  subst hp'
  let p' : BasedFunctor { obj := C, p := p ⋙ B.p } B.toBasedCategory := ⟨p, hp⟩
  let c' : B.ContractingChart :=
    { base := c.base
      smooth := c.smooth
      n := c.n
      weight := c.weight
      weight_pos := c.weight_pos
      point := p.obj c.point
      coordinates := c.coordinates
      hasInfinitesimalLifting := hc
      exists_scaling := by
        obtain ⟨y, e, f, g, h⟩ := c.exists_scaling
        exact ⟨p.obj y, e, p.map f, p.map g, h⟩ }
  let r' : (squareRootGerbe L).obj := (squareRootGerbeMap p' e).obj r
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj r') :=
    inferInstanceAs (Algebra.Smooth k ((squareRootGerbe K).p.obj r))
  obtain ⟨j⟩ := nonempty_hoPull_chartComplex_iso (squareRootGerbeMap p' e) (x := r) (y := r')
    (𝟙 r') (φ := 𝟙 ((squareRootGerbe L).p.obj r')) (hφ := IsHomLift.id rfl)
  obtain ⟨j'⟩ := (isInverseImageAlong_derivedPullback
    (AlgHom.id k ((squareRootGerbe L).p.obj r'))).nonempty_id_iso
  refine IsZero.of_iso ?_ ((directImage f.hom).mapIso ((j ≪≫ Functor.isoWhiskerLeft _ j' ≪≫
    Functor.rightUnitor _).app ((ofHalfTwisted L).obj A)))
  refine isZero_directImage_squareRoot (r := r') hL c' d
    (span_eq_top_of_transportModule rfl (L.module (p.obj c.point)) hω') _ (fun w y m n => ?_)
    (isCarriedBy_restrictPointsι hU hA) (p.map i) h
  obtain ⟨a, g, θ, hθ⟩ := exists_lift_map p' c.point n
  rw [← hθ, map_comp_eq]
  exact (congrArg (Ideal.map _) ((hz g).1 (hU θ.inv (hU m w.property)))).trans (Ideal.map_top _)

/-- **Carried crystals have direct image zero on slices.** -/
theorem isZero_obj_of_sliceChart {M : ClassicalPrestack k}
    {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
    {N : StackLine M} (e : StackLine.Iso (N.pullback q) (L.pullback p)) (hU : B.IsOpenPart U)
    (hM : ∀ x : M.obj, ∃ S : SliceChart p q U,
      (∃ ω : N.module S.base, Submodule.span (M.p.obj S.base) {ω} = ⊤) ∧ Nonempty (S.base ⟶ x))
    {R : StableHomotopy (isStableCategory_qcoh (squareRootGerbe (N.pullback q)).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (squareRootGerbe N).deRham)}
    (adj : pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q))) ⊣ R)
    {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : ∀ Z, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj Z) →
      ∀ f : A ⟶ Z, f = 0) :
    IsZero (R.obj ((pullbackCrystals (squareRootGerbeMap p e)).obj ((ofHalfTwisted L).obj A))) := by
  let ι := {S : SliceChart p q U // ∃ ω : N.module S.base, Submodule.span (M.p.obj S.base) {ω} = ⊤}
  choose v m δ hδ hm using fun S : ι => Presentation.exists_isRootedPoint N S.1.base
  have (S : ι) : Algebra.Smooth k ((squareRootGerbe N).p.obj (v S)) := by
    have := S.1.chart.smooth
    have : Algebra.Smooth k (M.p.obj S.1.base) := .of_equiv S.1.equiv.symm
    exact smooth_of_hom (V := M) (m S) (hm S)
  refine isZero_obj_of_directImage (fun x => ?_) adj v (fun x _ P => ?_) fun S b _ hb => ?_
  · obtain ⟨S, -, ⟨v⟩⟩ := hM (SquareRootPoint.point x)
    obtain ⟨b, hb, -⟩ := S.exists_isInitial v
    obtain ⟨c, hc, -⟩ := exists_isInitial_squareRootGerbe x hb
    obtain ⟨f, κ, h⟩ := S.exists_isPushout v hc
    exact ⟨c, ⟨hc⟩, smooth_of_isPushout h.flip S.chart.smooth_projection⟩
  · obtain ⟨S, hS, hv⟩ := hM (SquareRootPoint.point x)
    obtain ⟨c, n, hn, hp, S', hS'⟩ := isLocallyReached_of_isRootedPoint (x := x) hδ (fun P =>
      ⟨_, 𝟙 _, M.p.map_id _ ▸ .id _, ⟨P, by rw [M.p.map_id]; rfl⟩, ⟨S, hS⟩, hv⟩) P
    exact ⟨S', c, n, hS', hn, hp⟩
  · obtain ⟨ω, hω⟩ := S.2
    obtain ⟨f, κ, h⟩ := S.1.exists_isPushout (m S) hb
    have := S.1.isDomain
    exact isZero_directImage_pullbackCrystals hL hU.of_hom hA e S.1.chart S.1.system.2
      S.1.hasInfinitesimalLifting S.1.iff_map_eq_top
      (span_transportModule_eq_top (q.w_obj _).symm (N.module _)
        (span_singleton_map_eq_top N hω S.1.hom)) (r := b.right) f h

end SatakeTheory.MainEquivalence

end
