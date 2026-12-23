import Canon.Lemmas.MainEquivalence.Crystals.Proofs.Contraction
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ElementsPush
import Canon.Lemmas.MainEquivalence.StackBundles.LineQuadrics
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointElements
import Canon.MainEquivalence.AddedAutomorphisms

/-!
# Crystals and contractible groups of automorphisms

Let a functor `N` of groups act trivially on the points of a prestack in groupoids.  If the groups
contract to the identity along the affine line, crystals do not change when `N` is added to the
automorphisms of the points.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pullbackCrystals_toWithAutomorphisms`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isPullback_dgPointsMap_of_points isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (N : X.obj ⥤ GrpCat.{u})

/-- Forgetting added automorphisms. -/
def forgetAutomorphisms : (withAutomorphisms N).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := AddedPoint.forget N
  w := rfl

/-- Points with an element of their algebra, with added automorphisms. -/
abbrev elementsWithAutomorphisms :
    (elementsPrestack X (X.p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
      (elementsPrestack (withAutomorphisms N)
        ((withAutomorphisms N).p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory :=
  elementsTransport (toWithAutomorphisms N) (𝟙 (X.p ⋙ forget (CommAlgCat.{u} k)))

variable {N} (c : ∀ b, X.p.obj b → N.obj b →* N.obj b)
  (hc : ∀ {a b : X.obj} (f : a ⟶ b) (t : X.p.obj a) (n : N.obj a),
    N.map f (c a t n) = c b ((X.p.map f).hom t) (N.map f n))

include hc in
/-- The contraction of the added automorphisms. -/
def contractAutomorphisms : (elementsPrestack (withAutomorphisms N)
      ((withAutomorphisms N).p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
        (withAutomorphisms N).toBasedCategory where
  obj a := a.1
  map {_ b} f := ⟨f.1.point, c b.1.point b.2 f.1.elem⟩
  map_id b := AddedPoint.Hom.ext rfl (map_one (c b.1.point b.2))
  map_comp {a b d} f g := AddedPoint.Hom.ext rfl (by
    refine (map_mul (c d.1.point d.2) _ _).trans (congrArg (c d.1.point d.2 g.1.elem * ·) ?_)
    exact ((hc g.1.point b.2 f.1.elem).trans
      (congrArg (fun t => c d.1.point t (N.map g.1.point f.1.elem)) g.2)).symm)
  w := rfl

/-- At `0` the contraction forgets the added automorphisms. -/
theorem constant_zero_comp_contract (h₀ : ∀ b n, c b 0 n = 1) :
    ((elementsConstant (withAutomorphisms N) 0).comp (contractAutomorphisms c hc)).toFunctor =
      ((forgetAutomorphisms N).comp (toWithAutomorphisms N)).toFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  refine AddedPoint.Hom.ext rfl ?_
  exact (congrArg (c b.point · f.elem) (map_zero (algebraMap k (X.p.obj b.point)))).trans (h₀ _ _)

/-- At `1` the contraction is the identity. -/
theorem constant_one_comp_contract (h₁ : ∀ b n, c b 1 n = n) :
    ((elementsConstant (withAutomorphisms N) 1).comp (contractAutomorphisms c hc)).toFunctor =
      𝟭 (withAutomorphisms N).obj := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  refine AddedPoint.Hom.ext rfl ?_
  exact (congrArg (c b.point · f.elem) (map_one (algebraMap k (X.p.obj b.point)))).trans (h₁ _ _)

theorem contract_comp_forget :
    ((contractAutomorphisms c hc).comp (forgetAutomorphisms N)).toFunctor =
      ((elementsProj (withAutomorphisms N) ((withAutomorphisms N).p ⋙ forget (CommAlgCat.{u} k))
        ).comp (forgetAutomorphisms N)).toFunctor :=
  rfl

/-- The contraction on the points without added automorphisms. -/
theorem elements_comp_contract :
    ((elementsWithAutomorphisms N).comp (contractAutomorphisms c hc)).toFunctor = ((elementsProj X
      (X.p ⋙ forget (CommAlgCat.{u} k))).comp (toWithAutomorphisms N)).toFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  exact AddedPoint.Hom.ext rfl (map_one (c b.1 b.2))

end Maps

/-- A couniversal arrow is invertible if it stays couniversal, with a value of a fully faithful
functor as its target, under a functor that detects isomorphisms. -/
theorem isIso_of_couniversal {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] {P : C ⥤ D} {A : D ⥤ D'} {S : C ⥤ C'} {P' : C' ⥤ D'} [P'.Full] [P'.Faithful]
    [A.ReflectsIsomorphisms] {M : C} {W : D} {V : C'} {ε : P.obj M ⟶ W} (e : A.obj W ≅ P'.obj V)
    (i : P'.obj (S.obj M) ≅ A.obj (P.obj M))
    (h : ∀ N, Function.Bijective fun φ : N ⟶ S.obj M => P'.map φ ≫ i.hom ≫ A.map ε) : IsIso ε := by
  obtain ⟨ψ, hψ⟩ := P'.map_surjective (i.hom ≫ A.map ε ≫ e.hom)
  have := isIso_of_yoneda_map_bijective ψ fun N => by
    refine (Function.Bijective.of_comp_iff' ⟨P'.map_injective, P'.map_surjective⟩ _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr
      (((Iso.homCongr (Iso.refl _) e).bijective.comp (h N)))
    simp [hψ]
  have h₁ : A.map ε = i.inv ≫ P'.map ψ ≫ e.inv := by simp [hψ]
  have : IsIso (A.map ε) := by
    rw [h₁]
    infer_instance
  exact isIso_of_reflects_iso ε A

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Pullback along a morphism that is surjective on points detects isomorphisms. -/
theorem reflectsIsomorphisms_pullbackCrystals_of_surjective {Y : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (hF : Function.Surjective F.obj) :
    (pullbackCrystals F).ReflectsIsomorphisms := by
  have := (isStableCategory_qcoh X.deRham).quasicategory
  have := (isStableCategory_qcoh Y.deRham).quasicategory
  refine (ClassicalPrestack.isConservative_dmodPullback_of_reached F fun x hx p => ?_
    ).reflectsIsomorphisms_hoFunctor
  obtain ⟨y, rfl⟩ := hF x
  have h : (X.p.map (𝟙 (F.obj y))).hom.toRingHom = .id _ :=
    congrArg (fun f : X.p.obj _ ⟶ X.p.obj _ => f.hom.toRingHom) (X.p.map_id _)
  exact ⟨y, F.obj y, 𝟙 _, ⟨𝟙 _⟩, h ▸ .id _, p, h ▸ rfl⟩

/-- **Crystals do not see a contractible group of automorphisms.** -/
theorem isEquivalence_pullbackCrystals_toWithAutomorphisms {N : X.obj ⥤ GrpCat.{u}}
    (c : ∀ b, X.p.obj b → N.obj b →* N.obj b)
    (hc : ∀ {a b : X.obj} (f : a ⟶ b) (t : X.p.obj a) (n : N.obj a),
      N.map f (c a t n) = c b ((X.p.map f).hom t) (N.map f n))
    (h₀ : ∀ b n, c b 0 n = 1) (h₁ : ∀ b n, c b 1 n = n) :
    (pullbackCrystals (toWithAutomorphisms N)).IsEquivalence := by
  let Z := withAutomorphisms N
  let H := contractAutomorphisms c hc
  let σ := toWithAutomorphisms N
  let ρ := forgetAutomorphisms N
  let P := elementsProj Z (Z.p ⋙ forget (CommAlgCat.{u} k))
  let P' := elementsProj X (X.p ⋙ forget (CommAlgCat.{u} k))
  let A := elementsWithAutomorphisms N
  have : (pullbackCrystals P).Full := (full_and_faithful_sheafPullback_elementsProj_forget Z).1
  obtain ⟨_, _⟩ : (pullbackCrystals P').Full ∧ (pullbackCrystals P').Faithful :=
    full_and_faithful_sheafPullback_elementsProj_forget X
  have hρσ : pullbackCrystals ρ ⋙ pullbackCrystals σ = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  have hH₀ : pullbackCrystals H ⋙ pullbackCrystals (elementsConstant Z 0) =
      pullbackCrystals σ ⋙ pullbackCrystals ρ :=
    (pullbackCrystals_comp (constant_zero_comp_contract c hc h₀)).trans
      (pullbackCrystals_comp (K := ρ.comp σ) rfl).symm
  have hH₁ : pullbackCrystals H ⋙ pullbackCrystals (elementsConstant Z 1) = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) (constant_one_comp_contract c hc h₁)).trans
      (pullbackCrystals_eq_id rfl)
  have hP (t : k) : pullbackCrystals P ⋙ pullbackCrystals (elementsConstant Z t) = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  have hHρ : pullbackCrystals ρ ⋙ pullbackCrystals H = pullbackCrystals ρ ⋙ pullbackCrystals P :=
    (pullbackCrystals_comp (contract_comp_forget c hc)).trans
      (pullbackCrystals_comp (K := P.comp ρ) rfl).symm
  obtain ⟨_, _⟩ : (pullbackCrystals ρ).Full ∧ (pullbackCrystals ρ).Faithful :=
    Functor.full_and_faithful_of_homotopy (G := pullbackCrystals ρ) (S := pullbackCrystals σ)
      (H := pullbackCrystals H) (P := pullbackCrystals P)
      (E₀ := pullbackCrystals (elementsConstant Z 0))
      (E₁ := pullbackCrystals (elementsConstant Z 1)) (eqToIso hρσ) (eqToIso hHρ) (eqToIso hH₀)
        (eqToIso (hP 0)) (eqToIso hH₁) (eqToIso (hP 1))
  have hA : pullbackCrystals H ⋙ pullbackCrystals A = pullbackCrystals σ ⋙ pullbackCrystals P' :=
    (pullbackCrystals_comp (elements_comp_contract c hc)).trans
      (pullbackCrystals_comp (K := P'.comp σ) rfl).symm
  have : (pullbackCrystals A).ReflectsIsomorphisms :=
    reflectsIsomorphisms_pullbackCrystals_of_surjective A fun x => ⟨⟨x.1.point, x.2⟩, rfl⟩
  have w : deRhamMap A ≫ deRhamMap P = deRhamMap P' ≫ deRhamMap σ :=
    (LanglandsTheory.Hecke.deRhamMap_comp _ _).symm.trans ((deRhamMap_congr
      (F := A.comp P) (G := P'.comp σ) rfl).trans (LanglandsTheory.Hecke.deRhamMap_comp _ _))
  have := quasicategory_dgAlgebra k
  have hsq := isPullback_dgPointsMap_of_points
    (isPullback_points_deRhamMap (t := A) (a := P') (b := P) (s := σ)
      (isPullback_nerveMap_elementsMap (T := σ.toFunctor) (F := Z.p ⋙ forget (CommAlgCat.{u} k))
        (Iso.refl (X.p ⋙ forget (CommAlgCat.{u} k)))) w) w
  have hPA : pullbackCrystals P ⋙ pullbackCrystals A = pullbackCrystals σ ⋙ pullbackCrystals P' :=
    (pullbackCrystals_comp (K := A.comp P) rfl).trans
      (pullbackCrystals_comp (K := P'.comp σ) rfl).symm
  have : (pullbackCrystals ρ).EssSurj := ⟨fun K => by
    obtain ⟨M, ε, hε⟩ : ∃ (M : StableHomotopy (isStableCategory_qcoh Z.deRham))
        (ε : (pullbackCrystals P).obj M ⟶ (pullbackCrystals H).obj K), ∀ N, Function.Bijective
          fun φ : N ⟶ (pullbackCrystals σ).obj M => (pullbackCrystals P').map φ ≫
            eqToHom (Functor.congr_obj hPA.symm M) ≫ (pullbackCrystals A).map ε := by
      obtain ⟨M, ε, -, hε⟩ := CoarseFunctor.exists_couniversal_of_leftFibration
        (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))
        (hasPointwisePushforward_elementsProj (hasSmoothElements_forget Z)) hsq w
        ((pullbackCrystals H).obj K)
      exact ⟨M, ε, hε⟩
    let e : (pullbackCrystals A).obj ((pullbackCrystals H).obj K) ≅
      (pullbackCrystals P').obj ((pullbackCrystals σ).obj K) := eqToIso (Functor.congr_obj hA K)
    have : IsIso ε := isIso_of_couniversal e (eqToIso (Functor.congr_obj hPA.symm M)) hε
    let E (t : k) := pullbackCrystals (elementsConstant Z t)
    let i (t : k) : M ≅ (E t).obj ((pullbackCrystals H).obj K) :=
      (eqToIso (Functor.congr_obj (hP t) M)).symm ≪≫ (E t).mapIso (asIso ε)
    exact ⟨(pullbackCrystals σ).obj K, ⟨(eqToIso (Functor.congr_obj hH₀ K)).symm ≪≫ (i 0).symm ≪≫
      i 1 ≪≫ eqToIso (Functor.congr_obj hH₁ K)⟩⟩⟩
  have : (pullbackCrystals ρ).IsEquivalence := {}
  have : (pullbackCrystals ρ ⋙ pullbackCrystals σ).IsEquivalence := by
    rw [hρσ]
    infer_instance
  exact Functor.isEquivalence_of_comp_left (pullbackCrystals ρ) (pullbackCrystals σ)

end SatakeTheory.MainEquivalence

end
