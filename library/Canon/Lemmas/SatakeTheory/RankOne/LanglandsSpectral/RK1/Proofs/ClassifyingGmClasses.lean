import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointUnit

/-!
# The class of degree two of the classifying stack of `𝔾ₘ`

On the de Rham prestack of `pt/𝔾ₘ` the unit has the endomorphisms and no negative self-extensions
of the point, and there is a non-zero class of degree two over the point generating all others.
On a product with `pt/𝔾ₘ` the classes killed on the atlas are the scalar multiples of one class,
so every map from the square of `pt/𝔾ₘ` pulls the class back to a combination of its pullbacks
along the two projections.

See more: Drinfeld and Gaitsgory, *On some finiteness questions for algebraic stacks*, Section 7.

## Main results

* `LanglandsSpectral.RK1.exists_pointedClass`: the class, for a pointed prestack;
* `LanglandsSpectral.RK1.exists_classifyingGmClass_operations`: the maps of the square.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne ClassicalLanglands
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral _root_.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

/-- The trivial point of `pt/𝔾ₘ` with its automorphisms and reach, as data about a variable
prestack, whose projection is then never unfolded. -/
theorem exists_trivialPointGm_data (k : CommRingCat.{u}) :
    ∃ (X : ClassicalPrestack k)
      (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory),
      X = classifyingGm k ∧ HEq G₀ (trivialPointGm k) ∧
      (∃ e : ∀ R : (ClassicalPrestack.base k).obj,
          {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
            ((Scheme.schemePoints k).obj (gmSpec k)).obj ((ClassicalPrestack.base k).p.obj R),
        ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
          (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R')
          (hg' : X.p.map g' = 𝟙 _), G₀.map m ≫ g' = g ≫ G₀.map m →
            e R' ⟨g', hg'⟩ = ((Scheme.schemePoints k).obj (gmSpec k)).map
              ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩)) ∧
      ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
        ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b),
          Nonempty (G₀.obj z ⟶ b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
            p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) :=
  ⟨classifyingGm k, trivialPointGm k, rfl, HEq.rfl, ⟨autTrivialPointGmEquiv,
      fun {_ _} m g hg g' hg' h =>
    autTrivialPointGmEquiv_natural m g hg g' hg' h⟩, exists_smooth_reach_trivialPointGm⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Classes on the final prestack come from the point. -/
theorem exists_eq_point_class_base {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (e : unitSheaf (ClassicalPrestack.base k).deRham ⟶
      (hoPullback (toPoint (ClassicalPrestack.base k).deRham)).obj L) :
    ∃ v : unitSheaf (Prestack.point k) ⟶ L,
      e = eqToHom (hoPullback_obj_unitSheaf _).symm ≫ (hoPullback (toPoint _)).map v := by
  have : (hoPullback (toPoint (ClassicalPrestack.base k).deRham)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_base k)
  obtain ⟨v, hv⟩ := (hoPullback (toPoint (ClassicalPrestack.base k).deRham)).map_surjective
    (eqToHom (hoPullback_obj_unitSheaf _) ≫ e)
  exact ⟨v, by rw [hv]; simp⟩

/-- Classes of non-zero degree on the final prestack vanish. -/
theorem eq_zero_of_class_base {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} {n : ℤ}
    (hn : n ≠ 0) (i : L ≅ (unitSheaf (Prestack.point k))⟦n⟧)
    (e : unitSheaf (ClassicalPrestack.base k).deRham ⟶
      (hoPullback (toPoint (ClassicalPrestack.base k).deRham)).obj L) : e = 0 := by
  obtain ⟨v, rfl⟩ := exists_eq_point_class_base e
  have := additive_hoPullback (toPoint (ClassicalPrestack.base k).deRham)
  rw [(cancel_mono i.hom).1 ((eq_zero_of_hom_unit_shift_point k n hn (v ≫ i.hom)).trans
    zero_comp.symm), Functor.map_zero, comp_zero]

/-- The endomorphisms of the unit of the final prestack are the scalars. -/
theorem exists_eq_scalarEnd_base
    (φ : unitSheaf (ClassicalPrestack.base k).deRham ⟶
      unitSheaf (ClassicalPrestack.base k).deRham) :
    ∃ v, φ = scalarEnd (ClassicalPrestack.base k).deRham v := by
  obtain ⟨v, hv⟩ := exists_eq_point_class_base (φ ≫ eqToHom (hoPullback_obj_unitSheaf _).symm)
  exact ⟨v, by rw [scalarEnd, ← reassoc_of% hv]; simp⟩

/-- **The class of the atlas `S ⟶ S × X`** of a point reaching `X` whose automorphisms are `𝔾ₘ`. -/
theorem exists_prodPointClass (S : ClassicalPrestack k) {X : ClassicalPrestack k}
    (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
        ((ClassicalPrestack.base k).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
      (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
      G₀.map m ≫ g' = g ≫ G₀.map m →
        e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
          (gmSpec (CommRingCat.of k))).map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
    (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hneg : ∀ j : ℤ, j < 0 → ∀ e : unitSheaf S.deRham ⟶
      (hoPullback (toPoint S.deRham)).obj ((unitSheaf (Prestack.point k))⟦j⟧), e = 0)
    (hend : ∀ φ : unitSheaf S.deRham ⟶ unitSheaf S.deRham, ∃ v, φ = scalarEnd S.deRham v)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} (i : L ≅
      (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) :
    (∀ j : ℤ, j < 0 → ∀ e : unitSheaf (S.prod X).deRham ⟶
      (hoPullback (toPoint (S.prod X).deRham)).obj ((unitSheaf (Prestack.point k))⟦j⟧), e = 0) ∧
    (∀ φ : unitSheaf (S.prod X).deRham ⟶ unitSheaf (S.prod X).deRham,
      ∃ v, φ = scalarEnd (S.prod X).deRham v) ∧
    ∃ c : unitSheaf (S.prod X).deRham ⟶ (hoPullback (toPoint (S.prod X).deRham)).obj L,
      pointClassPullback (ClassicalPrestack.deRhamMap (prodAtlas S G₀)) c = 0 ∧
      (∀ e, pointClassPullback (ClassicalPrestack.deRhamMap (prodAtlas S G₀)) e = 0 →
        ∃ v, e = scalarEnd (S.prod X).deRham v ≫ c) ∧
      ((∀ θ : unitSheaf S.deRham ⟶ (unitSheaf S.deRham)⟦(1 : ℤ)⟧, θ = 0) →
        ∀ φ : unitSheaf (S.prod X).deRham ⟶ unitSheaf (S.prod X).deRham,
          φ ≫ c = 0 → φ = 0) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := LanglandsSpectral.exists_pushforward_deRhamGm k hq
  let A := ClassicalPrestack.deRhamMap (prodAtlas S G₀)
  let P := (S.prod X).deRham
  let F := hoPullback A
  have hFu : F.obj (unitSheaf P) = unitSheaf S.deRham := hoPullback_obj_unitSheaf A
  obtain ⟨t₂⟩ := nonempty_iso_hoPullback_shift (toPoint P) 2
  obtain ⟨hbij, hdown, c, hc, hgen, hfree⟩ := exists_atlasClass hq S G₀
    e he hG₀ adjq hGq
    (fun {F₀} hF₀ {R₀} adj₀ => LanglandsSpectral.exists_splitting_unit_deRhamGm k hq
      (suspensionShiftIso (isStableCategory_qcoh (Prestack.point k))) (fun _ => Iff.rfl) hF₀ adj₀)
    (a := unitSheaf P) (F := F) rfl
    (fun j hj θ => by
      obtain ⟨r⟩ := nonempty_iso_hoPullback_shift (toPoint S.deRham) j
      have h := hneg j hj (eqToHom hFu.symm ≫ θ ≫ (eqToHom hFu)⟦j⟧' ≫ r.inv)
      rwa [← cancel_epi (eqToHom hFu.symm), comp_zero,
        ← cancel_mono ((eqToHom hFu)⟦j⟧' ≫ r.inv), zero_comp, Category.assoc])
    (L := (hoPullback (toPoint P)).obj L) ((hoPullback (toPoint P)).mapIso i ≪≫ t₂)
  have hzero : ∀ e, pointClassPullback A e = 0 ↔
      F.map (e : unitSheaf P ⟶ (hoPullback (toPoint P)).obj L) = 0 := fun e => by
    refine ⟨fun h => (cancel_mono (eqToHom (hoPullback_obj_base
      (toPoint_ext (A ≫ toPoint P) (toPoint S.deRham)) L))).1
        ((cancel_epi (eqToHom hFu.symm)).1 ?_), fun h => ?_⟩
    · rw [zero_comp, comp_zero]
      exact h
    · exact (congrArg (eqToHom hFu.symm ≫ ·) (congrArg (· ≫ _) h)).trans
        ((congrArg (eqToHom hFu.symm ≫ ·) zero_comp).trans comp_zero)
  refine ⟨fun j hj e => ?_, ?_, c, (hzero c).2 hc, fun e he => ?_, fun h1 => hfree fun θ => ?_⟩
  · obtain ⟨r⟩ := nonempty_iso_hoPullback_shift (toPoint P) j
    rw [← cancel_mono r.hom, zero_comp]
    exact hdown j hj _
  case refine_2 =>
    intro φ
    obtain ⟨v, hv⟩ := hend (eqToHom hFu.symm ≫ F.map φ ≫ eqToHom hFu)
    refine ⟨v, hbij.1 ?_⟩
    rw [← cancel_epi (eqToHom hFu.symm), ← cancel_mono (eqToHom hFu), Category.assoc,
      Category.assoc, hv]
    exact (map_scalarEnd A v).symm
  case refine_3 =>
    obtain ⟨φ, rfl⟩ := hgen e ((hzero e).1 he)
    obtain ⟨v, hv⟩ := hend (eqToHom hFu.symm ≫ F.map φ ≫ eqToHom hFu)
    refine ⟨v, congrArg (· ≫ c) (hbij.1 ?_)⟩
    rw [← cancel_epi (eqToHom hFu.symm), ← cancel_mono (eqToHom hFu), Category.assoc,
      Category.assoc, hv]
    exact (map_scalarEnd A v).symm
  case refine_4 =>
    rw [← cancel_epi (eqToHom hFu.symm), ← cancel_mono ((shiftFunctor _ (1 : ℤ)).map (eqToHom hFu)),
      Category.assoc, comp_zero, zero_comp]
    exact h1 _

omit [CharZero k] in
/-- The product with the final prestack is the prestack. -/
theorem exists_baseProd_inverse (X : ClassicalPrestack k) :
    ∃ j : X.toBasedCategory ⥤ᵇ ((ClassicalPrestack.base k).prod X).toBasedCategory,
      j.comp (ClassicalPrestack.fiberProductSnd (ClassicalPrestack.base k).toFinal X.toFinal) =
          BasedFunctor.id _ ∧
        Nonempty (BasedFunctor.id ((ClassicalPrestack.base k).prod X).toBasedCategory ⟶
          (ClassicalPrestack.fiberProductSnd (ClassicalPrestack.base k).toFinal X.toFinal).comp
            j) := by
  refine ⟨ClassicalPrestack.prodLift X.toFinal (BasedFunctor.id _), rfl, ⟨?_⟩⟩
  exact
    { toNatTrans :=
        { app := fun P =>
            { fst := eqToHom P.base_eq.symm
              snd := 𝟙 _
              w := by
                have hP := prod_iso_hom P
                change eqToHom P.base_eq.symm ≫ eqToHom (rfl : X.p.obj P.snd = X.p.obj P.snd) =
                  P.iso.hom ≫ X.p.map (𝟙 P.snd)
                rw [hP, X.p.map_id, eqToHom_refl]
                exact (Category.comp_id _).trans (Category.comp_id _).symm }
          naturality := fun P Q m => ClassicalPrestack.FiberProductPoint.Hom.ext
            (by
              change m.fst ≫ eqToHom Q.base_eq.symm = eqToHom P.base_eq.symm ≫ X.p.map m.snd
              have key : ∀ {A B C D : CommAlgCat.{u} k} (h : A = B) (h' : B = A) (g : A ⟶ C)
                  (h'' : C = D), g ≫ eqToHom h'' = eqToHom h ≫ eqToHom h' ≫ g ≫ eqToHom h'' := by
                rintro A B C D rfl h' g rfl
                simp
              rw [RK1.prod_map_snd m]
              exact key _ _ _ _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) }
      isHomLift' := fun P => IsHomLift.of_fac' _ _ _ rfl P.base_eq
        ((Category.id_comp _).trans (Category.id_comp _)).symm }

section Pointed

variable {X : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e₀ : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
    G₀.map m ≫ g' = g ≫ G₀.map m →
      e₀ R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map ((ClassicalPrestack.base k).p.map m) (e₀ R ⟨g, hg⟩))
  (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include e₀ he hG₀ in
/-- **The class of a pointed prestack**: the unit has no negative self-extensions, its endomorphisms
are the scalars, and one non-zero class of degree two generates all. -/
theorem exists_pointedClass {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) :
    (∀ j : ℤ, j < 0 → ∀ e : unitSheaf X.deRham ⟶
      (hoPullback (toPoint X.deRham)).obj ((unitSheaf (Prestack.point k))⟦j⟧), e = 0) ∧
    (∀ φ : unitSheaf X.deRham ⟶ unitSheaf X.deRham, ∃ v, φ = scalarEnd X.deRham v) ∧
    ∃ c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L,
      c ≠ 0 ∧ ∀ e, ∃ v, e = scalarEnd X.deRham v ≫ c := by
  obtain ⟨hneg, hend, c, -, hgen, hfree⟩ := exists_prodPointClass (ClassicalPrestack.base k) G₀ e₀
      he hG₀
    (fun j hj e => eq_zero_of_class_base hj.ne (Iso.refl _) e) exists_eq_scalarEnd_base i
  obtain ⟨j, hj, ⟨α⟩⟩ := exists_baseProd_inverse X
  let q := ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd
      (ClassicalPrestack.base k).toFinal X.toFinal)
  have hjq : ∀ {L' : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
      (e : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L'),
      pointClassPullback (ClassicalPrestack.deRhamMap j) (pointClassPullback q e) = e := fun e => by
    rw [pointClassPullback_comp]
    exact (congrArg (fun f => pointClassPullback (ClassicalPrestack.deRhamMap f) e) hj).trans
      (pointClassPullback_id e)
  refine ⟨fun n hn e => ?_, fun φ => ?_, pointClassPullback (ClassicalPrestack.deRhamMap j) c,
    fun h => ?_, fun e => ?_⟩
  · rw [← hjq e, hneg n hn (pointClassPullback q e), pointClassPullback_zero]
  · obtain ⟨v, hv⟩ := hend (pointClassPullback q (φ ≫ unitClass _) ≫
      eqToHom (hoPullback_obj_unitSheaf _))
    refine ⟨v, (cancel_mono (unitClass X.deRham)).1 ?_⟩
    have h : pointClassPullback q (φ ≫ unitClass _) =
        pointClassPullback q (scalarEnd _ v ≫ unitClass _) := by
      rw [pointClassPullback_scalarEnd_comp, pointClassPullback_unitClass, ← hv]
      simp
    rw [← hjq (φ ≫ unitClass _), h, hjq]
  · have hc : c = 0 := by
      refine (pointClassPullback_id c).symm.trans ?_
      refine (pointClassPullback_eq_of_iso α c).trans ?_
      exact (pointClassPullback_comp q (ClassicalPrestack.deRhamMap j) c).symm.trans
        ((congrArg (pointClassPullback q) h).trans (pointClassPullback_zero q))
    have h1 : 𝟙 (unitSheaf ((ClassicalPrestack.base k).prod X).deRham) = 0 :=
      hfree (fun θ => by
        obtain ⟨r⟩ := nonempty_iso_hoPullback_shift
          (toPoint (ClassicalPrestack.base k).deRham) 1
        rw [← cancel_mono r.inv, zero_comp]
        exact eq_zero_of_class_base one_ne_zero (Iso.refl _) _) _
        (by rw [Category.id_comp, hc])
    let t := toPoint (ClassicalPrestack.base k).deRham
    let A := ClassicalPrestack.deRhamMap (prodAtlas (ClassicalPrestack.base k) G₀)
    have := additive_hoPullback A
    have := additive_hoPullback t
    have h2 : 𝟙 (unitSheaf (ClassicalPrestack.base k).deRham) = 0 := by
      have := congrArg (fun x => eqToHom (hoPullback_obj_unitSheaf A).symm ≫ (hoPullback A).map x ≫
        eqToHom (hoPullback_obj_unitSheaf A)) h1
      simpa using this
    have : (hoPullback t).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_base k)
    refine id_unit_ne_zero_point k ((hoPullback t).map_injective ?_)
    rw [(hoPullback t).map_zero, (hoPullback t).map_id,
      ← cancel_epi (eqToHom (hoPullback_obj_unitSheaf t).symm),
      ← cancel_mono (eqToHom (hoPullback_obj_unitSheaf t))]
    simpa using h2
  · obtain ⟨v, hv⟩ := hgen (pointClassPullback q e) (eq_zero_of_class_base two_ne_zero i _)
    exact ⟨v, by rw [← hjq e, hv, pointClassPullback_scalarEnd_comp]⟩

include e₀ he hG₀ in
/-- **Operations**: every map of the square pulls the class back to a combination of its pullbacks
along the projections. -/
theorem exists_pointedClass_operations {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) :
    ∃ c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L,
      c ≠ 0 ∧ (∀ e, ∃ v, e = scalarEnd X.deRham v ≫ c) ∧
        ∀ μ : (X.prod X).toBasedCategory ⥤ᵇ X.toBasedCategory, ∃ a b,
          pointClassPullback (ClassicalPrestack.deRhamMap μ) c =
            scalarEnd (X.prod X).deRham a ≫ pointClassPullback (ClassicalPrestack.deRhamMap
                (ClassicalPrestack.fiberProductFst X.toFinal X.toFinal)) c +
              scalarEnd (X.prod X).deRham b ≫ pointClassPullback (ClassicalPrestack.deRhamMap
                (ClassicalPrestack.fiberProductSnd X.toFinal X.toFinal)) c := by
  obtain ⟨hneg, hend, c, hc, hall⟩ := exists_pointedClass G₀ e₀ he hG₀ i
  refine ⟨c, hc, hall, fun μ => ?_⟩
  obtain ⟨-, -, d, -, hgen, -⟩ := exists_prodPointClass X G₀ e₀ he hG₀ hneg hend i
  let A := ClassicalPrestack.deRhamMap (prodAtlas X G₀)
  let B := ClassicalPrestack.deRhamMap
    (ClassicalPrestack.prodLift (X.toFinal.comp G₀) (BasedFunctor.id _))
  let p := ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst X.toFinal X.toFinal)
  let q := ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd X.toFinal X.toFinal)
  let m := ClassicalPrestack.deRhamMap μ
  -- the class dies at the trivial point, so along every constant map
  have hconst : pointClassPullback (ClassicalPrestack.deRhamMap (X.toFinal.comp G₀)) c = 0 := by
    refine (pointClassPullback_comp (ClassicalPrestack.deRhamMap X.toFinal)
      (ClassicalPrestack.deRhamMap G₀) c).symm.trans ?_
    rw [eq_zero_of_class_base two_ne_zero i (pointClassPullback _ c), pointClassPullback_zero]
  have hAp : pointClassPullback A (pointClassPullback p c) = c :=
    (pointClassPullback_comp A p c).trans (pointClassPullback_id c)
  have hAq : pointClassPullback A (pointClassPullback q c) = 0 :=
    (pointClassPullback_comp A q c).trans hconst
  have hBq : pointClassPullback B (pointClassPullback q c) = c :=
    (pointClassPullback_comp B q c).trans (pointClassPullback_id c)
  obtain ⟨a, ha⟩ := hall (pointClassPullback A (pointClassPullback m c))
  obtain ⟨v, hv⟩ := hgen (pointClassPullback m c - scalarEnd _ a ≫ pointClassPullback p c)
    (by rw [pointClassPullback_sub, pointClassPullback_scalarEnd_comp, hAp, ← ha, sub_self])
  obtain ⟨w, hw⟩ := hgen (pointClassPullback q c) hAq
  have hw0 : w ≠ 0 := by
    rintro rfl
    refine hc (hBq.symm.trans ?_)
    have := additive_hoPullback (toPoint (X.prod X).deRham)
    rw [hw]
    simp [scalarEnd, pointClassPullback_zero]
  have := isIso_of_ne_zero_point k w hw0
  refine ⟨a, v ≫ inv w, ?_⟩
  have hb : scalarEnd (X.prod X).deRham (v ≫ inv w) ≫ pointClassPullback q c =
      scalarEnd (X.prod X).deRham v ≫ d := by
    rw [hw]
    simp [scalarEnd]
  rw [← sub_eq_iff_eq_add']
  exact hv.trans hb.symm

end Pointed

/-- **The class of degree two of `pt/𝔾ₘ`**: non-zero and generating, and every map of the square
pulls it back to a combination of its pullbacks along the projections. -/
theorem exists_classifyingGmClass_operations
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) :
    ∃ c : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
        (hoPullback (toPoint
          (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))))).obj L,
      c ≠ 0 ∧ (∀ e, ∃ v, e = scalarEnd
          (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) v ≫ c) ∧
        ∀ μ : (ClassicalPrestack.prod (classifyingGm (CommRingCat.of k))
            (classifyingGm (CommRingCat.of k))).toBasedCategory ⥤ᵇ
            (classifyingGm (CommRingCat.of k) : ClassicalPrestack k).toBasedCategory, ∃ a b,
          pointClassPullback (ClassicalPrestack.deRhamMap (k := k) μ) c =
            scalarEnd (ClassicalPrestack.deRham (k := k)
              (ClassicalPrestack.prod (classifyingGm (CommRingCat.of k))
                (classifyingGm (CommRingCat.of k)))) a ≫
              pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
                (ClassicalPrestack.fiberProductFst
                  (ClassicalPrestack.toFinal (classifyingGm (CommRingCat.of k)))
                  (ClassicalPrestack.toFinal (classifyingGm (CommRingCat.of k))))) c +
            scalarEnd (ClassicalPrestack.deRham (k := k)
              (ClassicalPrestack.prod (classifyingGm (CommRingCat.of k))
                (classifyingGm (CommRingCat.of k)))) b ≫
              pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
                (ClassicalPrestack.fiberProductSnd
                  (ClassicalPrestack.toFinal (classifyingGm (CommRingCat.of k)))
                  (ClassicalPrestack.toFinal (classifyingGm (CommRingCat.of k))))) c := by
  obtain ⟨X, G₀, hX, hG, ⟨e, he⟩, hr⟩ := exists_trivialPointGm_data (CommRingCat.of k)
  have key := exists_pointedClass_operations (k := k) (X := X) G₀ e he hr i
  subst hX
  cases hG
  exact key

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
