import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceBundles
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceCone
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# Bundles that loops make, under the bundles with canonical roots

Let a bundle on a curve have a frame on the disc at a rational point.  Under a loop there is a slice
of canonical points of the affine Grassmannian, and each changes the bundle into one with a root.
The bundle that the loop itself makes is a cone over them.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.pointClass_modifiedChain`: the class of the chain of a point.
* `SatakeTheory.MainEquivalence.exists_isSliceCone_glueing`: the cone.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry SSet
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.Tori
open SatakeTheory.PointFibre (ratPoint pointClass)

namespace SatakeTheory

/-- Maps to the bundle of a point take the class of the loop to that of the point. -/
theorem OpenWindow.NaturalClass.map_loop_of_hom {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {P : ClassicalPrestack k}
    (c : NaturalClass H P) (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a)
    {l : FramedChain k H 1} {a : P.obj} (y : FramedChain.Hom l (c.framedAt h a)) :
    (torsorGrassmannian (hopfGroup k H)).map y.base (loopTorsorClass k H _ (l.loop 0)) =
      c.cls a := by
  obtain ⟨s, hs⟩ := y.isArc 0
  rw [← (h a).choose_spec]
  refine (OneLabel.map_loopTorsorClass y.base _).trans (loopTorsorClass_eq_iff.2 ⟨s, ?_⟩).symm
  rw [hs, DiscChange.loops_ofUnit_one]
  exact mul_inv_cancel_left _ _

namespace MainEquivalence

section Equalities

/-- A based transformation lies over equalities of algebras. -/
theorem exists_map_app {k : Type u} [Field k] {Y Z : ClassicalPrestack k}
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (α : F ⟶ G) (a : Y.obj) :
    ∃ h, Z.p.map (α.app a) = eqToHom h := by
  have := α.isHomLift' a
  refine ⟨(F.w_obj a).trans (G.w_obj a).symm,
    (IsHomLift.fac' Z.p (𝟙 (Y.p.obj a)) (α.app a)).trans ?_⟩
  simp

/-- A map of fibre products over an equality of algebras has such components. -/
theorem exists_map_snd {k : Type u} [Field k] {X Y Z : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {P Q : ClassicalPrestack.FiberProductPoint F G} (m : P ⟶ Q)
    (h : ∃ h, X.p.map m.fst = eqToHom h) : ∃ h, Y.p.map m.snd = eqToHom h := by
  obtain ⟨h, hm⟩ := h
  have := ClassicalPrestack.FiberProductPoint.isHomLift_snd m
  refine ⟨P.base_eq.trans (h.trans Q.base_eq.symm),
    (IsHomLift.fac' Y.p (X.p.map m.fst) m.snd).trans ?_⟩
  simp [hm]

/-- A class that is that of a loop after equalities of algebras. -/
theorem eq_loopTorsorClass {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {B E A D : CommAlgCat.{u} k} {y : B ⟶ E} (h₁ : E = A)
    {i : A ⟶ D} (hi : ∃ h, i = eqToHom h) {j : D ⟶ E} (hj : ∃ h, j = eqToHom h)
    {g : LoopGroup k H B} {c : (torsorGrassmannian (hopfGroup k H)).obj D}
    (h : (torsorGrassmannian (hopfGroup k H)).map j c =
      (torsorGrassmannian (hopfGroup k H)).map y (loopTorsorClass k H _ g)) :
    c = loopTorsorClass k H _ ((loopGroupPresheaf k H).map i
      ((loopGroupPresheaf k H).map (y ≫ eqToHom h₁) g)) := by
  obtain ⟨h₂, rfl⟩ := hi
  obtain ⟨h₃, rfl⟩ := hj
  subst h₁ h₂
  have e₁ : (torsorGrassmannian (hopfGroup k H)).map (𝟙 E) c = c := Functor.map_id_apply _ _ _
  refine (e₁.symm.trans h).trans ((OneLabel.map_loopTorsorClass y g).trans ?_)
  simp
  rfl

theorem comp_eq_of_eqToHom {C : Type*} [Category* C] {P Q R A E T : C} {p : P ⟶ Q} {y : R ⟶ E}
    {q : P ⟶ A} {i : A ⟶ T} {j : Q ⟶ T} (h₀ : Q = R) (h : E = A) (hi : ∃ h, i = eqToHom h)
    (hj : ∃ h', j = eqToHom h₀ ≫ y ≫ eqToHom h') (e : q ≫ i = p ≫ j) :
    (p ≫ eqToHom h₀) ≫ y ≫ eqToHom h = q := by
  obtain ⟨h₁, rfl⟩ := hi
  obtain ⟨h₂, rfl⟩ := hj
  subst h₀ h h₁
  simpa using e.symm

/-- The maps of algebras of the points of a slice are natural. -/
theorem map_slice_comp_map {k : Type u} [Field k] {Y V W : ClassicalPrestack k}
    (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory) (R : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {v : V.obj} {a b : (sliceTotal G v).obj} (f : a ⟶ b) :
    (V.p.map a.2 ≫ eqToHom ((G.w_obj a.1).trans (R.w_obj a.1).symm)) ≫ W.p.map (R.map f.1) =
      V.p.map b.2 ≫ eqToHom ((G.w_obj b.1).trans (R.w_obj b.1).symm) := by
  have h₁ := Functor.congr_hom G.w f.1
  have h₂ := Functor.congr_hom R.w f.1
  have h₃ : V.p.map a.2 ≫ V.p.map (G.map f.1) = V.p.map b.2 :=
    (V.p.map_comp _ _).symm.trans (congrArg V.p.map f.2)
  simp only [Functor.comp_map] at h₁ h₂
  rw [← h₃, h₁, h₂]
  simp

end Equalities

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

section Label

variable {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {b : (squareRootGerbe L).obj}

section Point

variable (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (a : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).obj)

omit [Algebra.FinitePresentation k H] in
/-- The chain of a point has its class, up to an equality of algebras. -/
theorem exists_map_fibreClass : ∃ j : (grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).p.obj
      ((toGrassmannianFibre hG σ hH hL).obj ((modifiedChain hH 𝒜 F hG σ hL).obj a)) ⟶
        (grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).p.obj
          ((canonicalFibreι hH 𝒜 F (x ⟨e 0⟩)).obj a.fst),
      (∃ h, j = eqToHom h) ∧ (torsorGrassmannian (hopfGroup k H)).map j ((fibreClass ht).cls
        ((toGrassmannianFibre hG σ hH hL).obj ((modifiedChain hH 𝒜 F hG σ hL).obj a))) =
          (fibreClass ht).cls ((canonicalFibreι hH 𝒜 F (x ⟨e 0⟩)).obj a.fst) := by
  obtain ⟨η⟩ := nonempty_modifiedChain_hom hH 𝒜 F hG σ hL
  have h₁ := exists_map_app η a
  have h₂ := exists_map_snd (η.app a) h₁
  exact ⟨(grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).p.map (η.app a).snd, h₂,
    (fibreClass ht).map_cls (η.app a).snd⟩

/-- **The chain of a point over a loop** has the class of the loop. -/
theorem pointClass_modifiedChain {l : FramedChain k H 1}
    (y : FramedChain.Hom l ((canonicalLoops hH 𝒜 F ht).obj a.fst))
    (h : ((canonicalLoops hH 𝒜 F ht).obj a.fst).base =
      (curveChain ((modifiedChain hH 𝒜 F hG σ hL).obj a)).algebra) :
    pointClass (fibrePoint hG σ ((modifiedChain hH 𝒜 F hG σ hL).obj a)) ht
        (colourDisc_points hG ((modifiedChain hH 𝒜 F hG σ hL).obj a).1) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map
        (toDiscAlgebra (discCross hG ((modifiedChain hH 𝒜 F hG σ hL).obj a) σ))
          ((loopGroupPresheaf k H).map (y.base ≫ eqToHom h) (l.loop 0))) := by
  obtain ⟨j, hj, h₁⟩ := exists_map_fibreClass (ht := ht) hH 𝒜 F hG hL σ a
  have h₂ := (chartedClass hH 𝒜 F ht).map_loop_of_hom
    (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht) y
  exact eq_loopTorsorClass h (exists_map_crossDisc hG _) hj (h₁.trans h₂.symm)

/-- The map of algebras of a point over a loop. -/
theorem loopBase_comp {v : ((framedChains k H 1).prod (sliceBase b)).obj}
    (m : v ⟶ (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b)).obj a)
    (h : ((canonicalLoops hH 𝒜 F ht).obj a.fst).base =
      (curveChain ((modifiedChain hH 𝒜 F hG σ hL).obj a)).algebra) :
    loopBase v ≫ m.fst.base ≫ eqToHom h = startHom ((modifiedChain hH 𝒜 F hG σ hL).obj a) := by
  obtain ⟨η⟩ := nonempty_modifiedChain_hom hH 𝒜 F hG σ hL
  have h₁ := exists_map_app η a
  have h₂ := ClassicalPrestack.FiberProductPoint.isHomLift_snd m
  have h₃ : ((modifiedChain hH 𝒜 F hG σ hL).obj a).2 ≫ (η.app a).fst.1 = v.snd.2 ≫ m.snd.1 :=
    (η.app a).fst.2.trans m.snd.2.symm
  have h₄ := ((squareRootGerbe L).p.map_comp _ _).symm.trans
    ((congrArg (squareRootGerbe L).p.map h₃).trans ((squareRootGerbe L).p.map_comp _ _))
  have h₅ := IsHomLift.fac' (sliceBase b).p ((framedChains k H 1).p.map m.fst) m.snd
  exact comp_eq_of_eqToHom v.base_eq h h₁ ⟨_, h₅⟩ h₄

end Point

/-- The bundle that a loop makes of one with a frame is a cone, for any label. -/
theorem exists_isSliceCone_glueing_of_label (r : DiscFrame ht ((squareRootGerbeProj L).obj b))
    (v : ((framedChains k H 1).prod (sliceBase b)).obj)
    (F₀ : Glueing ((r.offPoint.push (loopBase v)).move (loopSection k H _ (v.fst.loop 0)))) :
    ∃ t, IsSliceCone (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))
      ((modifiedRoot hH 𝒜 F hG r.discSection hL).comp (squareRootGerbeProj L)) v F₀.toBun
        (𝟙 v.fst.base) t := by
  let G := timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b)
  let R := (modifiedRoot hH 𝒜 F hG r.discSection hL).comp (squareRootGerbeProj L)
  have key (a : (sliceTotal G v).obj) := exists_isSliceMap hG r
    ((modifiedChain hH 𝒜 F hG r.discSection hL).obj a.1)
    (a.2.fst.base ≫ eqToHom ((G.w_obj a.1).trans (R.w_obj a.1).symm))
    (loopBase_comp hH 𝒜 F hG hL r.discSection a.1 a.2 _)
    (pointClass_modifiedChain hH 𝒜 F hG hL r.discSection a.1 a.2.fst _) F₀
  choose t h using key
  refine ⟨t, fun a => (Category.id_comp _).trans (h a).map_eq, fun {a b} f => ?_⟩
  exact IsSliceMap.comp_eq hG ((modifiedChain hH 𝒜 F hG r.discSection hL).map f.1) (h a) (h b)
    (map_slice_comp_map G R f)

end Label

variable {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **The bundle that a loop makes of one with a frame** is a cone over those that the canonical
points of the slice under the loop make of it. -/
theorem exists_isSliceCone_glueing {b : (squareRootGerbe L).obj}
    (r : DiscFrame ht ((squareRootGerbeProj L).obj b))
    (v : ((framedChains k H 1).prod (sliceBase b)).obj)
    (F₀ : Glueing ((r.offPoint.push (loopBase v)).move (loopSection k H _ (v.fst.loop 0)))) :
    ∃ t, IsSliceCone (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))
      ((modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) r.discSection hL).comp
        (squareRootGerbeProj L)) v F₀.toBun (𝟙 v.fst.base) t :=
  exists_isSliceCone_glueing_of_label (e := (id : Fin (0 + 1) → Fin (0 + 1))) (x := x) (ht := ht)
    hH 𝒜 F hG hL r v F₀

end MainEquivalence

end SatakeTheory

end
