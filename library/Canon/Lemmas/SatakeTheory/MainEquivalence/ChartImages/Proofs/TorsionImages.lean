import Canon.Lemmas.CategoryTheory.Triangulated.LocalCones
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.DirectImage
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ImageSummand
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.TorsionSubmodule

/-!
# Direct images of torsion

Let `w` be a chart of the gerbe of square roots, let `E` be the crystal of an injective module on
`w`, and let `I` be an ideal of functions that comes from the gerbe.  The direct image of the
torsion of `E` is zero on the charts that avoid the zeros of `I`, and the quotient of the direct
image of `E` by it receives no maps from the half-twisted crystals whose cohomology on `w` is
torsion.

## Main results

* `SatakeTheory.MainEquivalence.exists_retract_directImage`: direct images change base.
* `SatakeTheory.MainEquivalence.exists_triangle_directImage`: the quotient by the torsion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open Limits Triangulated Pretriangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- Couniversal maps along a functor and along its composite with a fully faithful functor. -/
private theorem bijective_map_comp_iff {C P D : Type*} [Category* C] [Category* P] [Category* D]
    {r : C ⥤ P} {e : P ⥤ D} [e.Full] [e.Faithful] {s : C ⥤ D} (i : r ⋙ e ≅ s) {M : C} {K : P}
    {T : D} (j : e.obj K ≅ T) {ε : r.obj M ⟶ K} {ε' : s.obj M ⟶ T}
    (h : e.map ε ≫ j.hom = i.hom.app M ≫ ε') (Q : C) :
    (Function.Bijective fun φ : Q ⟶ M => r.map φ ≫ ε) ↔
      Function.Bijective fun φ : Q ⟶ M => s.map φ ≫ ε' := by
  have h₁ : (fun φ : Q ⟶ M => s.map φ ≫ ε') =
      (fun v : r.obj Q ⟶ K => i.inv.app Q ≫ e.map v ≫ j.hom) ∘ fun φ => r.map φ ≫ ε := by
    funext φ
    have h₂ : e.map (r.map φ) ≫ i.hom.app M = i.hom.app Q ≫ s.map φ := i.hom.naturality φ
    simp [h, reassoc_of% h₂]
  have h₂ : Function.Bijective fun v : r.obj Q ⟶ K => i.inv.app Q ≫ e.map v ≫ j.hom :=
    ((i.app Q).homCongr j).bijective.comp ⟨e.map_injective, e.map_surjective⟩
  rw [h₁, Function.Bijective.of_comp_iff' h₂]

/-- Maps to the values of a right adjoint. -/
private theorem bijective_comp_map_iff {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {X Y : D} (f : X ⟶ Y) (Z : C) :
    (Function.Bijective fun u : Z ⟶ R.obj X => u ≫ R.map f) ↔
      Function.Bijective fun v : L.obj Z ⟶ X => v ≫ f := by
  have h : (fun v : L.obj Z ⟶ X => v ≫ f) =
      (adj.homEquiv Z Y).symm ∘ (fun u : Z ⟶ R.obj X => u ≫ R.map f) ∘ adj.homEquiv Z X := by
    funext v
    simp [← adj.homEquiv_naturality_right]
  rw [h, Function.Bijective.of_comp_iff' (Equiv.bijective _),
    Function.Bijective.of_comp_iff _ (Equiv.bijective _)]

/-- Summands of zero objects. -/
private theorem isZero_of_retract {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C}
    (r : Retract X Y) (h : IsZero Y) : IsZero X :=
  IsZero.of_mono r.i h

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section

variable {X : ClassicalPrestack k} {b : X.obj} [Algebra.Smooth k (X.p.obj b)]

/-- Direct images of complexes of modules are direct images of their crystals. -/
private theorem exists_couniversal_crystal
    {T : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj b)))}
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} {ε : (chartComplex b).obj M ⟶ T}
    (hε : ∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex b).map φ ≫ ε) :
    ∃ ε' : (chartRestriction b).obj M ⟶ (crystal k (X.p.obj b)).obj T,
      ∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartRestriction b).map φ ≫ ε' := by
  let c : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj b))) ⥤ PointCrystals b :=
    crystal k (X.p.obj b)
  have hc : c.IsEquivalence := isEquivalence_crystal k (X.p.obj b)
  let j : (toComplex b).obj (c.obj T) ≅ T := (c.asEquivalence.unitIso.app T).symm
  let i : chartRestriction b ⋙ toComplex b ≅ chartComplex b := Iso.refl _
  obtain ⟨ε', hε'⟩ := (toComplex b).map_surjective (i.hom.app M ≫ ε ≫ j.inv)
  exact ⟨ε', fun Q => (bijective_map_comp_iff (e := toComplex b) i j (by
    rw [hε', Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id]) Q).2 (hε Q)⟩

/-- The derived inverse image of a torsion module is zero along the maps that avoid the support. -/
theorem isZero_derivedPullback_single {c : X.obj} [Algebra.Smooth k (X.p.obj c)]
    {I : Ideal (X.p.obj b)} {T : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    (hT : ∀ x : T, ∃ q : ℕ, ∀ f ∈ I ^ q,
      (mulOperator f : differentialOperators k (X.p.obj b)) • x = 0)
    {n : b ⟶ c} (h : I.map (X.p.map n).hom = ⊤) :
    IsZero ((derivedPullback (X.p.map n).hom).obj ((DerivedCategory.singleFunctor _ 0).obj T)) := by
  let W := (chartOperators b).objPreimage ((DerivedCategory.singleFunctor _ 0).obj T)
  let j : (chartOperators b).obj W ≅ (DerivedCategory.singleFunctor _ 0).obj T :=
    (chartOperators b).objObjPreimageIso _
  obtain ⟨e⟩ := nonempty_chartPull_iso n
  refine ((chartOperators c).map_isZero (isZero_chartPull_of_map_eq_top (I := I) (fun i x => ?_)
    h)).of_iso ((derivedPullback (X.p.map n).hom).mapIso j.symm ≪≫ e.app W)
  obtain ⟨q, hq⟩ := DerivedCategory.exists_forall_smul_eq_zero j
    (S := fun q => {b | ∃ f ∈ I ^ q, mulOperator f = b})
      (fun y => (hT y).imp fun q hq _ ⟨f, hf, h⟩ => h ▸ hq f hf) i x
  exact ⟨q, fun f hf => hq _ ⟨f, hf, rfl⟩⟩

end

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {w : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]

/-- The direct image of a complex of modules from a chart is a summand of a couniversal crystal on
the gerbe, which changes base. -/
theorem exists_retract_directImage (hH : HopfAlgebra.IsReductive k H)
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {g : PointCrystals w ⥤ HoHalfTwisted L}
    (adj : onChart L w ⊣ g)
    (T : DerivedCategory (ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj w)))) :
    ∃ (M : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))
      (ε : (chartComplex w).obj M ⟶ T),
      (∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex w).map φ ≫ ε) ∧
      Nonempty (Retract ((onGerbe L).obj (g.obj ((crystal k _).obj T))) M) ∧
      ∀ {v b : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj v)]
        [Algebra.Smooth k ((squareRootGerbe L).p.obj b)] {m : v ⟶ b} {n : w ⟶ b},
          (∀ {y} (f : v ⟶ y) (g : w ⟶ y), ∃! t : b ⟶ y, m ≫ t = f ∧ n ≫ t = g) →
          IsZero ((derivedPullback ((squareRootGerbe L).p.map n).hom).obj T) →
          IsZero ((chartRestriction v).obj M) := by
  obtain ⟨M, ε, hε, hM⟩ := exists_directImage (exists_smooth_coproduct_of_lifting hH L hw) T
  obtain ⟨ε', hε'⟩ := exists_couniversal_crystal hε
  refine ⟨M, ε, hε, nonempty_retract_directImage adj ε' hε', fun {v b _ _ m n} hmn hz => ?_⟩
  have h := hM hmn ((chartComplex v).obj M) ⟨fun u v => hz.eq_of_tgt _ _⟩
  have h' : IsZero ((chartComplex v).obj M) := (IsZero.iff_id_eq_zero _).2 (h.elim _ _)
  exact IsZero.of_full_of_faithful_of_isZero (toComplex v) _ h'

/-- Direct images of torsion modules are zero on the charts that avoid the support. -/
theorem isZero_onChart_directImage (hH : HopfAlgebra.IsReductive k H)
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {g : PointCrystals w ⥤ HoHalfTwisted L}
    (adj : onChart L w ⊣ g) {v : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj v)] {I : Ideal ((squareRootGerbe L).p.obj w)}
    (hI : ∀ ⦃c⦄ (m : w ⟶ c), Nonempty (v ⟶ c) → I.map ((squareRootGerbe L).p.map m).hom = ⊤)
    {T : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj w))}
    (hT : ∀ x : T, ∃ q : ℕ, ∀ f ∈ I ^ q,
      (mulOperator f : differentialOperators k ((squareRootGerbe L).p.obj w)) • x = 0) :
    IsZero ((onChart L v).obj (g.obj ((crystal k _).obj
      ((DerivedCategory.singleFunctor _ 0).obj T)))) := by
  obtain ⟨M, ε, -, ⟨r⟩, hM⟩ := exists_retract_directImage hH hw adj
    ((DerivedCategory.singleFunctor _ 0).obj T)
  obtain ⟨b, m, n, hm, hmn⟩ := exists_smooth_coproduct_of_lifting hH L hw v
  have := ClassicalPrestack.smooth_of_smooth_map hm
  exact isZero_of_retract (r.map (chartRestriction v))
    (hM hmn (isZero_derivedPullback_single hT (hI n ⟨m⟩)))

variable {d : ℤ} {t : TStructure (HoHalfTwisted L)}

/-- Direct images of the torsion of injective modules are bounded. -/
theorem le_directImage_torsion (hH : HopfAlgebra.IsReductive k H)
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) (hd : HasBoundedImages w d)
    (ht : ∀ n N, t.le n N ↔ ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))
    {g : PointCrystals w ⥤ HoHalfTwisted L} (adj : onChart L w ⊣ g)
    {I : Ideal ((squareRootGerbe L).p.obj w)} (hI : IsInvariantIdeal w I)
    {J T : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj w))} (ι : T ⟶ J)
    (hJ : Injective J) (hι : Mono ι) (h : ∀ x : J, x ∈ Set.range ι.hom ↔ ∃ n, ∀ f ∈ I ^ n,
      (mulOperator f : differentialOperators k ((squareRootGerbe L).p.obj w)) • x = 0) :
    t.le d (g.obj ((crystal k _).obj ((DerivedCategory.singleFunctor _ 0).obj T))) := by
  obtain ⟨M, ε, hε, ⟨r⟩, -⟩ := exists_retract_directImage hH hw adj
    ((DerivedCategory.singleFunctor _ 0).obj T)
  exact (ht _ _).2 fun v _ hv m hm => isZero_of_retract (r.map (chartCohomology v m))
    (hd I hI ι hJ hι h ε hε v hv m hm)

/-- Direct images of injective modules are bounded. -/
theorem le_directImage_injective (hH : HopfAlgebra.IsReductive k H)
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) (hd : HasBoundedImages w d)
    (ht : ∀ n N, t.le n N ↔ ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))
    {g : PointCrystals w ⥤ HoHalfTwisted L} (adj : onChart L w ⊣ g) {E : PointCrystals w}
    (hE : IsInjectiveCrystal w E) : t.le d (g.obj E) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := hE
  have hι : Mono (𝟙 J) := inferInstance
  have hI : IsInvariantIdeal w ⊥ := fun _ m n => by rw [Ideal.map_bot, Ideal.map_bot]
  refine (t.le d).prop_of_iso (g.mapIso e.symm) (le_directImage_torsion hH hw hd ht adj hI (𝟙 J)
    hJ hι fun x => ⟨fun _ => ⟨1, fun f hf => ?_⟩, fun _ => ⟨x, rfl⟩⟩)
  rw [pow_one, Ideal.mem_bot] at hf
  rw [hf, map_zero, zero_smul]

/-- **The torsion of a direct image.**  The direct image of an injective module is an extension of
an object that receives no maps from the half-twisted crystals with torsion cohomology on the chart
by the direct image of the torsion. -/
theorem exists_triangle_directImage (hH : HopfAlgebra.IsReductive k H)
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) (hd : HasBoundedImages w d)
    (ht : ∀ n N, t.le n N ↔ ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))
    {g : PointCrystals w ⥤ HoHalfTwisted L} (adj : onChart L w ⊣ g) {E : PointCrystals w}
    (hE : IsInjectiveCrystal w E) {I : Ideal ((squareRootGerbe L).p.obj w)}
    (hI : IsInvariantIdeal w I) {P : ObjectProperty (HoHalfTwisted L)} [P.IsStableUnderShift ℤ]
    (hP : ∀ Z, P Z → ∀ (n : ℤ) (x : (chartCohomology w n).obj ((onGerbe L).obj Z)), ∃ q : ℕ,
      ∀ b ∈ I ^ q,
        (mulOperator b : differentialOperators k ((squareRootGerbe L).p.obj w)) • x = 0) :
    ∃ (K F : HoHalfTwisted L) (f : K ⟶ g.obj E) (p : g.obj E ⟶ F) (q : F ⟶ K⟦(1 : ℤ)⟧),
      (∀ (v : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj v)],
        (∀ ⦃c⦄ (m : w ⟶ c), Nonempty (v ⟶ c) → I.map ((squareRootGerbe L).p.map m).hom = ⊤) →
          IsZero ((onChart L v).obj K)) ∧
        P.rightOrthogonal F ∧ t.le d F ∧ Triangle.mk f p q ∈ distTriang (HoHalfTwisted L) := by
  have hE' := le_directImage_injective hH hw hd ht adj hE
  obtain ⟨J, hJ, ⟨e⟩⟩ := hE
  obtain ⟨T, ι, hι, hT, hN⟩ := exists_torsion_injective I J
  let c : DerivedCategory (ModuleCat.{u} (differentialOperators k
      ((squareRootGerbe L).p.obj w))) ⥤ PointCrystals w := crystal k _
  have hc : c.IsEquivalence := isEquivalence_crystal k _
  let φ : c.obj ((DerivedCategory.singleFunctor _ 0).obj T) ⟶ E :=
    c.map ((DerivedCategory.singleFunctor _ 0).map ι) ≫ e.inv
  obtain ⟨F, p, q, hF⟩ := distinguished_cocone_triangle (g.map φ)
  have hK := le_directImage_torsion hH hw hd ht adj hI ι hJ hι hT
  refine ⟨_, F, g.map φ, p, q, ?_, ?_, ?_, hF⟩
  · refine fun v _ hv => isZero_onChart_directImage hH hw adj hv fun x => ?_
    refine ((hT (ι x)).1 ⟨x, rfl⟩).imp fun q hq f hf => (ModuleCat.mono_iff_injective ι).1 hι ?_
    exact (map_smul ι.hom _ _).trans ((hq f hf).trans (map_zero ι.hom).symm)
  · refine ObjectProperty.rightOrthogonal_of_bijective hF fun Z hZ =>
      (bijective_comp_map_iff adj φ Z).2 ?_
    have h := e.symm.homToEquiv.bijective.comp
      ((bijective_comp_map_iff c.asEquivalence.symm.toAdjunction
        ((DerivedCategory.singleFunctor _ 0).map ι) ((onChart L w).obj Z)).2 (hN _ (hP Z hZ)))
    exact (congrArg Function.Bijective (funext fun u : (onChart L w).obj Z ⟶ _ =>
      Category.assoc u _ _)).mp h
  · exact (t.isLE₂ _ (rot_of_distTriang _ hF) d ⟨hE'⟩
      ⟨t.le_monotone (sub_le_self d zero_le_one) _
        (t.le_shift d 1 (d - 1) (add_sub_cancel 1 d) _ hK)⟩).le

end SatakeTheory.MainEquivalence

end
