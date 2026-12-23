import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AddedAutomorphisms
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.ElementsCone
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Inverse images of crystals along a homotopy that is constant over fields

A homotopy between two maps of prestacks in groupoids is a map from the affine line over the source.
Suppose it is constant, up to isomorphism, on the affine line over each geometric point of the
source.  Then the inverse image of a crystal along the homotopy comes from the source, so inverse
images of crystals along the two maps are isomorphic.

## Main definitions

* `SatakeTheory.MainEquivalence.lineSlice`: the affine line over the maps out of a point.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hom_of_cones`: transformations of maps under a point.
* `SatakeTheory.MainEquivalence.isZero_of_lineSlice`: crystals on the affine line over a prestack
  vanish if they do so over its geometric points.
* `SatakeTheory.MainEquivalence.nonempty_sheafPullback_elementsConstant_iso`: inverse images at the
  two ends of a homotopy.
-/

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.Prestack (sheafPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsPrestack elementsProj)
open SatakeTheory.CoarseFunctor (KeepsCounits)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Categories

/-- Functors to the essential image of `q` do not tell retractions of `q` apart. -/
theorem nonempty_comp_iso_of_isIso_counit {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {q : C ⥤ B} {R : B ⥤ C} (adj : q ⊣ R) (h : ∀ S, IsIso (adj.counit.app (F.obj S)))
    {σ τ : B ⥤ C} (hσ : q ⋙ σ ≅ 𝟭 C) (hτ : q ⋙ τ ≅ 𝟭 C) : Nonempty (F ⋙ σ ≅ F ⋙ τ) := by
  have : IsIso (Functor.whiskerLeft F adj.counit) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun S => h S
  let i {ρ : B ⥤ C} (e : q ⋙ ρ ≅ 𝟭 C) : F ⋙ R ≅ F ⋙ ρ :=
    (Functor.isoWhiskerLeft (F ⋙ R) e).symm ≪≫
      Functor.isoWhiskerRight (asIso (Functor.whiskerLeft F adj.counit)) ρ
  exact ⟨(i hσ).symm ≪≫ i hτ⟩

/-- A couniversal arrow becomes invertible under a functor that keeps it and takes its target to a
value of a fully faithful functor. -/
theorem isIso_map_of_keepsCounits {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] {P : C ⥤ D} {A : D ⥤ D'} {S : C ⥤ C'} {P' : C' ⥤ D'} [P'.Full] [P'.Faithful]
    {θ : P ⋙ A ≅ S ⋙ P'} {M : C} {W : D} {V : C'} {ε : P.obj M ⟶ W} (h : KeepsCounits θ W)
    (hε : ∀ N, Function.Bijective fun f : N ⟶ M => P.map f ≫ ε) (e : A.obj W ≅ P'.obj V) :
    IsIso (A.map ε) := by
  have : IsIso (θ.inv.app M ≫ A.map ε) := isIso_of_couniversal (A := 𝟭 D') (S := 𝟭 C') (P := P')
    (P' := P') e (Iso.refl _) fun N => by simpa using h ε hε N
  exact IsIso.of_isIso_comp_left (θ.inv.app M) _

end Categories

variable {k : Type u} [Field k] {T W : ClassicalPrestack k}

/-- Every point extends to the polynomials over its algebra. -/
theorem exists_isFreeExtension_map (t : T.obj) : ∃ (t' : T.obj) (m : t ⟶ t') (x : T.p.obj t'),
    BunUnipotent.IsFreeExtension (T.p.map m) (fun _ : Fin 1 => x) ∧
      (T.p.map m).hom.toRingHom.FinitePresentation := by
  obtain ⟨B, j, x, hj, hf⟩ := BunUnipotent.exists_isFreeExtension (T.p.obj t) 1
  have h : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
  exact exists_hom_of_map (P := fun {B} j => ∃ x : B, BunUnipotent.IsFreeExtension j
    (fun _ : Fin 1 => x) ∧ j.hom.toRingHom.FinitePresentation) ⟨x 0, h ▸ hj, hf⟩

/-- Maps out of a free extension. -/
theorem existsUnique_hom_of_isFreeExtension {t t' : T.obj} {m : t ⟶ t'} {x : T.p.obj t'}
    (hx : BunUnipotent.IsFreeExtension (T.p.map m) fun _ : Fin 1 => x) {s : T.obj} (f : t ⟶ s)
    (y : T.p.obj s) : ∃! g : t' ⟶ s, m ≫ g = f ∧ (T.p.map g).hom x = y := by
  obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := hx _ (T.p.map f) fun _ => y
  obtain ⟨g, hg, hg'⟩ := T.exists_factor m f h h₁.symm
  refine ⟨g, ⟨hg', hg ▸ h₂ 0⟩, fun g' ⟨e, e'⟩ => T.hom_ext_of_factor m ?_ (e.trans hg'.symm)⟩
  rw [hg]
  exact h₃ _ ⟨by rw [← T.p.map_comp, e], fun _ => e'⟩

/-- **Transformations of maps under a point**: the values of two maps of prestacks have compatible
maps from one point, over the same maps of algebras. -/
theorem nonempty_hom_of_cones {P : ClassicalPrestack k}
    {F G : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {c : W.obj} {R : CommAlgCat.{u} k}
    {f : ∀ z : P.obj, R ⟶ P.p.obj z} {a : ∀ z, c ⟶ F.obj z} {b : ∀ z, c ⟶ G.obj z}
    (ha : ∀ {z z' : P.obj} (m : z ⟶ z'), a z ≫ F.map m = a z')
    (hb : ∀ {z z' : P.obj} (m : z ⟶ z'), b z ≫ G.map m = b z')
    (ha' : ∀ z, W.p.IsHomLift (f z) (a z)) (hb' : ∀ z, W.p.IsHomLift (f z) (b z)) :
    Nonempty (F ⟶ G) := by
  have h (z : P.obj) : W.p.map (b z) =
      W.p.map (a z) ≫ eqToHom ((F.w_obj z).trans (G.w_obj z).symm) := by
    rw [IsHomLift.fac' W.p (f z) (a z), IsHomLift.fac' W.p (f z) (b z)]
    simp
  choose ψ hψ hψ' using fun z => W.exists_factor (a z) (b z) _ (h z)
  refine ⟨{
    app := ψ
    naturality := fun z z' m => W.hom_ext_of_factor (a z) ?_ ?_
    isHomLift' := fun z => IsHomLift.of_fac' _ _ _ (F.w_obj z) (G.w_obj z) (by simp [hψ]) }⟩
  · have e := Functor.congr_hom F.w m
    have e' := Functor.congr_hom G.w m
    simp only [Functor.comp_map] at e e'
    simp [hψ, e, e']
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ha m)).trans ((hψ' z').trans
      ((hb m).symm.trans ((congrArg (· ≫ _) (hψ' z).symm).trans (Category.assoc _ _ _)))))

/-- The affine line over the maps out of a point, in the affine line. -/
abbrev lineSlice (t : T.obj) : (elementsPrestack (sliceBase t)
      ((sliceBase t).p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
    (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory :=
  elementsTransport (elementsProj T (coyoneda.obj (op t)))
    (𝟙 ((sliceBase t).p ⋙ forget (CommAlgCat.{u} k)))

/-- Points under a point of the affine line over `t` lie over the maps out of `t`. -/
theorem reached_lineSlice {y z : (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).obj}
    (m : y ⟶ z) : Tori.reached (lineSlice y.1) z :=
  ⟨⟨⟨z.1, m.1⟩, z.2⟩, ⟨𝟙 z⟩⟩

/-- **Homotopies that are constant over a point** are so over the maps out of it. -/
theorem nonempty_lineSlice_comp_hom (F : (elementsPrestack T
      (T.p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ W.toBasedCategory)
    {t t' : T.obj} {m : t ⟶ t'} {x : T.p.obj t'}
    (hx : BunUnipotent.IsFreeExtension (T.p.map m) fun _ : Fin 1 => x)
    {φ : F.obj ⟨t', x⟩ ⟶ F.obj ⟨t', (0 : T.p.obj t')⟩} (hφ : W.p.IsHomLift (𝟙 (T.p.obj t')) φ) :
    Nonempty ((lineSlice t).comp F ⟶ (elementsProj (sliceBase t) _).comp
      ((elementsProj T (coyoneda.obj (op t))).comp ((elementsConstant T 0).comp F))) := by
  let E := elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))
  let L := elementsPrestack (sliceBase t) ((sliceBase t).p ⋙ forget (CommAlgCat.{u} k))
  choose g hg hu using fun z : L.obj => existsUnique_hom_of_isFreeExtension hx z.1.2 z.2
  have hg' {z z' : L.obj} (f : z ⟶ z') : g z ≫ f.1.1 = g z' := hu z' _
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.1.1) (hg z).1).trans f.1.2),
      by rw [T.p.map_comp]; exact (congrArg (T.p.map f.1.1).hom (hg z).2).trans f.2⟩
  let σ (s : T.obj) : E.obj := (elementsConstant T 0).obj s
  have hσ : (⟨t', (0 : T.p.obj t')⟩ : E.obj) = σ t' :=
    congrArg (Sigma.mk t') (map_zero (algebraMap k (T.p.obj t'))).symm
  let ξ : E.obj := ⟨t', x⟩
  let a₀ (z : L.obj) : ξ ⟶ (lineSlice t).obj z := ⟨g z, (hg z).2⟩
  let b₀ (z : L.obj) : σ t' ⟶ σ z.1.1 := (elementsConstant T 0).map (g z)
  refine nonempty_hom_of_cones (P := L) (c := F.obj ξ) (f := fun z => T.p.map (g z))
    (a := fun z => F.map (a₀ z)) (b := fun z => (φ ≫ eqToHom (congrArg F.obj hσ)) ≫ F.map (b₀ z))
    (fun {z z'} f => ?_) (fun {z z'} f => ?_) (fun z => ?_) fun z => ?_
  · exact (F.map_comp _ _).symm.trans (congrArg F.map (CategoryOfElements.ext _ _ _ (hg' f)))
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (F.map_comp _ _).symm.trans (congrArg F.map (CategoryOfElements.ext _ _ _ (hg' f)))
  · exact F.preserves_isHomLift (E.p.map (a₀ z)) (a₀ z)
  · have := F.preserves_isHomLift (E.p.map (b₀ z)) (b₀ z)
    have h := (IsHomLift.eqToHom_comp_lift_iff W.p (𝟙 (T.p.obj t')) φ (congrArg F.obj hσ)).2 hφ
    exact @IsHomLift.comp_lift_id_left' _ _ _ _ W.p _ _ _ (E.p.obj (σ t'))
      (φ ≫ eqToHom (congrArg F.obj hσ)) h _ _ (E.p.map (b₀ z)) (F.map (b₀ z)) this

variable [CharZero k] (hT : ∀ t : T.obj, IsReduced (T.p.obj t) →
  ∃ v : T.obj, Nonempty (v ⟶ t) ∧ Algebra.FiniteType k (T.p.obj v))

include hT

/-- **A crystal on the affine line** over a prestack is zero if it is so over geometric points. -/
theorem isZero_of_lineSlice
    {C : Crystals (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k)))}
    (hC : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {t : T.obj}
      (_ : T.p.obj t ≅ CommAlgCat.of k K), IsZero ((crystalPullback (lineSlice t)).obj C)) :
    IsZero C := by
  let E := elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n =>
    zeroOver_of_smoothPoints (W := E) (S := Set.univ) (O := {b | Subsingleton (E.p.obj b)})
      (S' := {b | Subsingleton (E.p.obj b)}) (O' := Set.univ) (fun a ha => ?_) (fun a _ => ?_)
      (fun a _ => ?_) (fun a _ _ _ => ?_) y ⟨trivial, trivial⟩ n
  · obtain ⟨v, ⟨f⟩, hv⟩ := hT a.1 ha
    obtain ⟨v', m, x, hx, hm⟩ := exists_isFreeExtension_map v
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_hom_of_isFreeExtension hx f a.2
    have hv' := (RingHom.FiniteType.of_finitePresentation hm).comp
      (RingHom.finiteType_algebraMap.2 hv)
    exact ⟨⟨v', x⟩, RingHom.finiteType_algebraMap.1 ((T.p.map m).hom.comp_algebraMap ▸ hv'),
      ⟨⟨g, hg⟩⟩⟩
  · exact ⟨∅, fun b φ _ => ⟨by simp, by
      rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
      exact (Submodule.subsingleton_iff _).symm.trans subsingleton_iff_bot_eq_top.symm⟩⟩
  · exact ⟨{1}, fun b φ _ => ⟨subsingleton_iff_zero_eq_one.symm.trans (by simp [eq_comm]),
      by simp⟩⟩
  · have : IsDomain (T.p.obj a.1) := ‹_›
    let Q := FractionRing (T.p.obj a.1)
    let K := AlgebraicClosure Q
    obtain ⟨b, m, e, hm⟩ := E.exists_lift_iso a (S := .of k K)
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (T.p.obj a.1) K))
    refine ⟨b, m, (CommAlgCat.algEquivOfIso e).injective.nontrivial, ?_, ?_⟩
    · rw [hm]
      refine (CommAlgCat.algEquivOfIso e).injective.comp (f := algebraMap (T.p.obj a.1) K) ?_
      rw [IsScalarTower.algebraMap_eq (T.p.obj a.1) Q K]
      exact (algebraMap Q K).injective.comp (IsFractionRing.injective _ _)
    · refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun z j => ?_
      refine (homologyVanishes_crystalPullback_iff (pointsTo b) C z j).2
        (zeroOver_reached (hC e.symm) _ ?_ j)
      rw [LanglandsTheory.classicalPointAt_dgPointsMap]
      exact reached_lineSlice (pointLiftHom b _)

/-- **Homotopies that are constant over geometric points** do not move inverse images of
crystals. -/
theorem nonempty_sheafPullback_elementsConstant_iso
    (F : (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
      W.toBasedCategory)
    (hF : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {t t' : T.obj} (m : t ⟶ t')
      (_ : T.p.obj t ≅ CommAlgCat.of k K) (x : T.p.obj t'),
        BunUnipotent.IsFreeExtension (T.p.map m) (fun _ : Fin 1 => x) →
          ∃ φ : F.obj ⟨t', x⟩ ⟶ F.obj ⟨t', (0 : T.p.obj t')⟩, W.p.IsHomLift (𝟙 (T.p.obj t')) φ) :
    Nonempty (sheafPullback (deRhamMap ((elementsConstant T 1).comp F)) ≅
      sheafPullback (deRhamMap ((elementsConstant T 0).comp F))) := by
  let q := elementsProj T (T.p ⋙ forget (CommAlgCat.{u} k))
  have hq := ClassicalPrestack.hasSmoothElements_forget T
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_rightAdjoint_elementsProj hq
  have hc (c : k) : pullbackCrystals q ⋙ pullbackCrystals (elementsConstant T c) = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  have hF' (c : k) : pullbackCrystals F ⋙ pullbackCrystals (elementsConstant T c) =
      sheafPullback (deRhamMap ((elementsConstant T c).comp F)) := pullbackCrystals_comp rfl
  rw [← hF', ← hF']
  refine nonempty_comp_iso_of_isIso_counit adj (fun S => ?_) (eqToIso (hc 1)) (eqToIso (hc 0))
  let N := (pullbackCrystals F).obj S
  obtain ⟨C, g, δ, hC⟩ := distinguished_cocone_triangle (adj.counit.app N)
  refine (Triangle.isZero₃_iff_isIso₁ _ hC).1 (isZero_of_lineSlice hT fun {K} _ _ _ {t} i => ?_)
  -- over a geometric point the inverse image comes from the maps out of this point
  obtain ⟨t', m, x, hx, -⟩ := exists_isFreeExtension_map t
  obtain ⟨φ, hφ⟩ := hF m i x hx
  obtain ⟨α⟩ := nonempty_lineSlice_comp_hom F hx hφ
  let L := elementsPrestack (sliceBase t) ((sliceBase t).p ⋙ forget (CommAlgCat.{u} k))
  have := Prestack.quasicategory_qcoh L.deRham
  have := Prestack.quasicategory_qcoh W.deRham
  obtain ⟨j⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  let A := pullbackCrystals (lineSlice t)
  let q' := elementsProj (sliceBase t) ((sliceBase t).p ⋙ forget (CommAlgCat.{u} k))
  let G := (elementsProj T (coyoneda.obj (op t))).comp ((elementsConstant T 0).comp F)
  obtain ⟨_, _⟩ : ∃ _ : A.CommShift ℤ, A.IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _⟩ : (pullbackCrystals q').Full ∧ (pullbackCrystals q').Faithful :=
    full_and_faithful_sheafPullback_elementsProj_forget (sliceBase t)
  refine (Triangle.isZero₃_iff_isIso₁ _ (A.map_distinguished _ hC)).2 ?_
  exact isIso_map_of_keepsCounits (P' := pullbackCrystals q') (V := (pullbackCrystals G).obj S)
    (keepsCounits_elementsTransport hq (elementsProj T (coyoneda.obj (op t))) (Iso.refl _) N)
    (fun M => (adj.homEquiv M N).symm.bijective)
    (eqToIso (Functor.congr_obj (pullbackCrystals_comp (K := (lineSlice t).comp F) rfl) S) ≪≫
      j.app S ≪≫ (eqToIso (Functor.congr_obj (pullbackCrystals_comp (K := q'.comp G) rfl) S)).symm)

end SatakeTheory.MainEquivalence

end
