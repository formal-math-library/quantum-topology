import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ArrowLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineInvariance
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.OpenParts

/-!
# Crystals on the complement of the diagonal of the projective line

The complement of the diagonal in the square of the projective line is a family of affine lines over
the first factor, so crystals on the projective line have the same maps there.

## Main results

* `SatakeTheory.Transforms.isIso_of_diagonal`: direct images from the diagonal.
* `SatakeTheory.Transforms.bijective_map_whiskerLeft_diagonal`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (projectiveLine Spec Scheme IsOpenImmersion IsClosedImmersion IsSeparated
  LocallyOfFiniteType QuasiCompact IsAffineHom)
open AlgebraicGeometry.projectiveLine (chart chart_hom)

namespace SatakeTheory.Transforms

/-- Squares over an isomorphism of products. -/
theorem IsProduct.isCartesian_of_comp {k : Type u} [CommRing k] {E E' D X Y : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {s' : E'.toBasedCategory ⥤ᵇ X.toBasedCategory} {t' : E'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsProduct s t) (h' : IsProduct s' t') {f : E.toBasedCategory ⥤ᵇ E'.toBasedCategory}
    (hs : f.comp s' = s) (ht : f.comp t' = t) (i : D.toBasedCategory ⥤ᵇ E.toBasedCategory) :
    IsCartesian i (BasedFunctor.id _) f (i.comp f) := by
  have hf : pointsMap f = (IsPullback.isoIsPullback _ _ h h').hom := IsPullback.hom_ext h'
    ((congrArg ClassicalPrestack.pointsMap hs).trans
      (IsPullback.isoIsPullback_hom_fst _ _ h h').symm)
    ((congrArg ClassicalPrestack.pointsMap ht).trans
      (IsPullback.isoIsPullback_hom_snd _ _ h h').symm)
  have : IsIso (pointsMap f) := hf ▸ inferInstance
  have : IsIso (pointsMap (BasedFunctor.id D.toBasedCategory)) := inferInstanceAs (IsIso (𝟙 _))
  exact IsPullback.of_vert_isIso ⟨rfl⟩

variable {k : Type u} [Field k]

/-- The square of a map with identities. -/
theorem isCartesian_schemeMap_id {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    IsCartesian (schemeMap f) (BasedFunctor.id _) (BasedFunctor.id _) (schemeMap f) :=
  schemeMap_id X ▸ schemeMap_id Y ▸ isCartesian_schemeMap (IsPullback.of_vert_isIso ⟨by simp⟩)

/-- Rational points of separated schemes are closed. -/
theorem isClosedImmersion_left {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    (b : Over.mk (𝟙 (Spec (.of k))) ⟶ Y) : IsClosedImmersion b.left :=
  have : IsClosedImmersion (b.left ≫ Y.hom) := Over.w b ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  .of_comp _ Y.hom

/-- Maps from the affine line to separated schemes are affine. -/
theorem isAffineHom_left {Y : Over (Spec (.of k))} [IsSeparated Y.hom] (j : affineLine k ⟶ Y) :
    IsAffineHom j.left :=
  have : IsAffineHom (j.left ≫ Y.hom) := Over.w j ▸ inferInstanceAs (IsAffineHom (Spec.map _))
  .of_comp _ Y.hom

variable [CharZero k]

open Crystals

/-- **Direct images from the diagonal.** -/
theorem isIso_of_diagonal {X : Over (Spec (.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {Q : ClassicalPrestack k}
    {p₁ p₂ : Q.toBasedCategory ⥤ᵇ (schemePoints X).toBasedCategory} (hQ : IsProduct p₁ p₂)
    {δ : (schemePoints X).toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h₁ : δ.comp p₁ = BasedFunctor.id _) (h₂ : δ.comp p₂ = BasedFunctor.id _)
    {M : Crystals (schemePoints X)} {D : Crystals Q} {d : M ⟶ (pull δ).obj D}
    (hd : (pull δ).IsUniversalArrowTo d) : IsIso d ∧ ∀ {V : Over (Spec (.of k))}
      {v : (schemePoints V).toBasedCategory ⥤ᵇ Q.toBasedCategory} {a b : V ⟶ X},
        v.comp p₁ = schemeMap a → v.comp p₂ = schemeMap b →
          (∀ {W : Scheme.{u}} (t : W ⟶ V.left), t ≫ a.left = t ≫ b.left → IsEmpty W) →
            IsZero ((pull v).obj D) := by
  let E : Over (Spec (.of k)) := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
  let p : E ⟶ X := Over.homMk (pullback.fst X.hom X.hom)
  let q : E ⟶ X := Over.homMk (pullback.snd X.hom X.hom) pullback.condition.symm
  have hE : IsPullback p.left q.left X.hom X.hom := IsPullback.of_hasPullback _ _
  let Δ : X ⟶ E := Over.homMk (pullback.diagonal X.hom)
  have : IsClosedImmersion Δ.left := inferInstanceAs (IsClosedImmersion (pullback.diagonal X.hom))
  let U : E.left.Opens :=
    ⟨(Set.range Δ.left)ᶜ, Δ.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let j : Over.mk (U.ι ≫ E.hom) ⟶ E := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hr : Set.range j.left = (Set.range Δ.left)ᶜ := Scheme.Opens.range_ι U
  obtain ⟨f, hfp, hfq⟩ := (isProduct_schemeMap hE).exists_lift p₁ p₂
  obtain ⟨jW, hjp, hjq⟩ := hQ.exists_lift (schemeMap (j ≫ p)) (schemeMap (j ≫ q))
  have : IsSeparated E.hom := inferInstanceAs (IsSeparated (pullback.fst X.hom X.hom ≫ X.hom))
  have : LocallyOfFiniteType E.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom))
  have : QuasiCompact E.hom := inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom))
  have hj : jW.comp f = schemeMap j := (isProduct_schemeMap hE).hom_ext
    ((congrArg jW.comp hfp).trans (hjp.trans (schemeMap_comp j p).symm))
    ((congrArg jW.comp hfq).trans (hjq.trans (schemeMap_comp j q).symm))
  have hΔp : Δ ≫ p = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_fst X.hom)
  have hΔq : Δ ≫ q = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_snd X.hom)
  have hδ : δ.comp f = schemeMap Δ := (isProduct_schemeMap hE).hom_ext
    ((congrArg δ.comp hfp).trans (h₁.trans ((congrArg schemeMap hΔp).symm.trans
      (schemeMap_comp Δ p).symm)))
    ((congrArg δ.comp hfq).trans (h₂.trans ((congrArg schemeMap hΔq).symm.trans
      (schemeMap_comp Δ q).symm)))
  obtain ⟨hd', hz⟩ := isIso_of_isClosedImmersion j Δ (compl_eq_comm.1 hr.symm).symm
    (hj ▸ hQ.isCartesian_of_comp (isProduct_schemeMap hE) hfp hfq jW)
    (hδ ▸ hQ.isCartesian_of_comp (isProduct_schemeMap hE) hfp hfq δ) hd
  refine ⟨hd', fun {V v a b} ha hb hV => ?_⟩
  let u : V ⟶ E := Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w a))
  have hu : IsEmpty ↥(pullback u.left Δ.left) := by
    refine hV (pullback.fst u.left Δ.left) ?_
    have h := pullback.condition (f := u.left) (g := Δ.left)
    have ha : u.left ≫ p.left = a.left := pullback.lift_fst _ _ _
    have hb : u.left ≫ q.left = b.left := pullback.lift_snd _ _ _
    rw [← ha, ← hb, reassoc_of% h, reassoc_of% h]
    exact congrArg (_ ≫ ·) (congrArg Over.Hom.left (hΔp.trans hΔq.symm))
  have hu' : Set.range u.left ⊆ Set.range j.left :=
    hr ▸ Set.subset_compl_iff_disjoint_right.2 (Scheme.isEmpty_pullback_iff.1 hu)
  have hl := IsOpenImmersion.lift_fac j.left u.left hu'
  let w : V ⟶ Over.mk (U.ι ≫ E.hom) := Over.homMk (IsOpenImmersion.lift j.left u.left hu')
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.hom) hl).trans (Over.w u)))
  have hwp : w ≫ j ≫ p = a := Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ p.left) hl).trans (pullback.lift_fst _ _ _)))
  have hwq : w ≫ j ≫ q = b := Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q.left) hl).trans (pullback.lift_snd _ _ _)))
  have hv : v = (schemeMap w).comp jW := hQ.hom_ext
    (ha.trans ((congrArg schemeMap hwp).symm.trans ((schemeMap_comp w _).symm.trans
      (congrArg (schemeMap w).comp hjp.symm))))
    (hb.trans ((congrArg schemeMap hwq).symm.trans ((schemeMap_comp w _).symm.trans
      (congrArg (schemeMap w).comp hjq.symm))))
  rw [hv, pull_comp]
  exact (pull (schemeMap w)).map_isZero hz

variable {Q : ClassicalPrestack k}
  {p₁ p₂ : Q.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}
  (hQ : IsProduct p₁ p₂)
  {δ : (schemePoints (projectiveLine k)).toBasedCategory ⥤ᵇ Q.toBasedCategory}
  (h₁ : δ.comp p₁ = BasedFunctor.id _) (h₂ : δ.comp p₂ = BasedFunctor.id _)

include hQ h₁ h₂

/-- The square without the diagonal and a fibre is an affine plane. -/
theorem exists_affinePlane (b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k) :
    ∃ (j : affineLine k ⟶ projectiveLine k) (V : Over (Spec (.of k))) (s t : V ⟶ affineLine k)
      (r : V ⟶ projectiveLine k) (v : (schemePoints V).toBasedCategory ⥤ᵇ Q.toBasedCategory),
      IsOpenImmersion j.left ∧ Set.range b.left = (Set.range j.left)ᶜ ∧
      IsPullback s.left t.left (affineLine k).hom (affineLine k).hom ∧
      v.comp p₁ = schemeMap (s ≫ j) ∧ v.comp p₂ = schemeMap r ∧
      (∀ {W : Scheme.{u}} (q : W ⟶ V.left), q ≫ (s ≫ j).left = q ≫ r.left → IsEmpty W) ∧
      ∀ {N : Crystals (schemePoints (projectiveLine k))} {C : Crystals Q},
        IsZero ((pull (schemeMap b)).obj N) → IsZero ((pull δ).obj C) → ∀ M : Crystals Q,
          Function.Bijective ((pull v).map : (M ⟶ (pull p₁).obj N ⊗ C) → _) := by
  obtain ⟨j, g, hj, hjr, hg, hgf, hgr⟩ := exists_affineLine_graph k b
  let P := projectiveLine k
  let A := affineLine k
  let E : Over (Spec (.of k)) := Over.mk (pullback.fst A.hom P.hom ≫ A.hom)
  let s₁ : E ⟶ A := Over.homMk (pullback.fst A.hom P.hom)
  let t₁ : E ⟶ P := Over.homMk (pullback.snd A.hom P.hom) pullback.condition.symm
  let V : Over (Spec (.of k)) := Over.mk (pullback.fst A.hom A.hom ≫ A.hom)
  let s : V ⟶ A := Over.homMk (pullback.fst A.hom A.hom)
  let t : V ⟶ A := Over.homMk (pullback.snd A.hom A.hom) pullback.condition.symm
  let g' : V ⟶ E := Over.homMk g (by
    change g ≫ pullback.fst A.hom P.hom ≫ A.hom = _
    rw [reassoc_of% hgf]
    rfl)
  have hE : IsPullback s₁.left t₁.left A.hom P.hom := IsPullback.of_hasPullback _ _
  have : IsOpenImmersion g'.left := hg
  have : IsSeparated s₁.left := inferInstanceAs (IsSeparated (pullback.fst A.hom P.hom))
  have : LocallyOfFiniteType A.hom := locallyOfFiniteType_algSpec_mvPolynomial 1
  have : IsAffineHom A.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsSeparated E.hom := inferInstanceAs (IsSeparated (pullback.fst A.hom P.hom ≫ A.hom))
  have : LocallyOfFiniteType E.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.hom P.hom ≫ A.hom))
  have : QuasiCompact E.hom := inferInstanceAs (QuasiCompact (pullback.fst A.hom P.hom ≫ A.hom))
  have := isAffineHom_left j
  have := isClosedImmersion_left b
  have : IsAffineHom g'.left :=
    have : IsAffineHom (g'.left ≫ s₁.left) :=
      hgf ▸ inferInstanceAs (IsAffineHom (pullback.fst A.hom A.hom))
    .of_comp _ s₁.left
  let γ : A ⟶ E := Over.homMk (pullback.lift (𝟙 A.left) j.left
    ((Category.id_comp _).trans (Over.w j).symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _))
  have hγ₁ : γ ≫ s₁ = 𝟙 A := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hγ₂ : γ ≫ t₁ = j := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hg₁ : g' ≫ s₁ = s := Over.OverMorphism.ext hgf
  have : IsClosedImmersion γ.left :=
    have : IsClosedImmersion (γ.left ≫ s₁.left) :=
      (show γ.left ≫ s₁.left = 𝟙 _ from congrArg Over.Hom.left hγ₁) ▸
        inferInstanceAs (IsClosedImmersion (𝟙 _))
    .of_comp _ s₁.left
  obtain ⟨w, hw₁, hw₂⟩ := hQ.exists_lift (schemeMap (s₁ ≫ j)) (schemeMap t₁)
  refine ⟨j, V, s, t, g' ≫ t₁, (schemeMap g').comp w, hj, (compl_eq_comm.1 hjr.symm).symm,
    IsPullback.of_hasPullback _ _, (congrArg (schemeMap g').comp hw₁).trans ((schemeMap_comp g'
      _).trans (congrArg schemeMap ((reassoc_of% hg₁) j))), (congrArg (schemeMap g').comp hw₂).trans
        (schemeMap_comp g' _), fun {W} q hq => ⟨fun x => ?_⟩, fun {N C} hN hC M => ?_⟩
  · have h : q ≫ g'.left = (q ≫ s.left) ≫ γ.left := by
      refine hE.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hgf).trans
          ((Category.comp_id _).symm.trans ((congrArg ((q ≫ s.left) ≫ ·)
            (congrArg Over.Hom.left hγ₁)).symm.trans (Category.assoc _ _ _).symm)))
      · exact (Category.assoc _ _ _).trans (hq.symm.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg ((q ≫ s.left) ≫ ·) (congrArg Over.Hom.left hγ₂)).symm.trans
            (Category.assoc _ _ _).symm)))
    exact hgr.subset ⟨q x, rfl⟩ ⟨(q ≫ s.left) x, (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : W ⟶ E.left => f x) h).symm.trans (Scheme.Hom.comp_apply _ _ _))⟩
  let K := (pull p₁).obj N ⊗ C
  -- the fibre over the point
  let π : P ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk P.hom
  obtain ⟨i, hi₁, hi₂⟩ := hQ.exists_lift (schemeMap (π ≫ b)) (schemeMap (𝟙 P))
  have hU : IsCartesian w (schemeMap s₁) p₁ (schemeMap j) :=
    IsProduct.isCartesian hQ.flip (isProduct_schemeMap hE.flip) hw₂
      (hw₁.trans (schemeMap_comp _ _).symm)
  have hZ : IsCartesian i (schemeMap π) p₁ (schemeMap b) :=
    IsProduct.isCartesian hQ.flip (isProduct_schemeMap (p := 𝟙 P) (q := π)
      (have : IsIso (𝟙 P : P ⟶ P).left := inferInstanceAs (IsIso (𝟙 _))
       have : IsIso (Over.mk (𝟙 (Spec (.of k)))).hom := inferInstanceAs (IsIso (𝟙 _))
       .of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)) hi₂
      (hi₁.trans (schemeMap_comp _ _).symm)
  have hz₁ : IsZero ((pull i).obj K) := by
    refine ((tensorRight _).map_isZero ?_).of_iso (Functor.Monoidal.μIso (pull i) _ C).symm
    have h : pull p₁ ⋙ pull i = pull (schemeMap b) ⋙ pull (schemeMap π) := by
      rw [← pull_comp, ← pull_comp, hi₁, schemeMap_comp]
    exact (congrArg (fun F => IsZero (F.obj N)) h).mpr ((pull _).map_isZero hN)
  -- the graph
  have hz₂ : IsZero ((pull (schemeMap γ)).obj ((pull w).obj K)) := by
    have h : (schemeMap γ).comp w = (schemeMap j).comp δ := hQ.hom_ext
      ((congrArg (schemeMap γ).comp hw₁).trans ((schemeMap_comp γ _).trans ((congrArg schemeMap
        ((reassoc_of% hγ₁) j)).trans (congrArg (schemeMap j).comp h₁).symm)))
      ((congrArg (schemeMap γ).comp hw₂).trans ((schemeMap_comp γ _).trans ((congrArg schemeMap
        hγ₂).trans (congrArg (schemeMap j).comp h₂).symm)))
    have h' : pull w ⋙ pull (schemeMap γ) = pull δ ⋙ pull (schemeMap j) := by
      rw [← pull_comp, ← pull_comp, h]
    exact (congrArg (fun F => IsZero (F.obj K)) h').mpr ((pull _).map_isZero
      (((tensorLeft _).map_isZero hC).of_iso (Functor.Monoidal.μIso (pull δ) _ C).symm))
  exact (congrArg (fun F : _ ⥤ _ => Function.Bijective (F.map : (M ⟶ K) → _))
    (pull_comp (schemeMap g') w)).mpr ((bijective_map_pull_of_isZero g' γ
      (compl_eq_comm.1 hgr.symm).symm (isCartesian_schemeMap_id g') (isCartesian_schemeMap_id γ)
      hz₂ _).comp (bijective_map_pull_of_isZero j b (compl_eq_comm.1 hjr.symm).symm hU hZ hz₁ M))

/-- Maps over the complement of the diagonal to crystals that vanish at a rational point. -/
theorem bijective_of_isZero_pull {C : Crystals Q} (hC : IsZero ((pull δ).obj C))
    {c : 𝟙_ (Crystals Q) ⟶ C} (hc : ∀ {V : Over (Spec (.of k))}
      {v : (schemePoints V).toBasedCategory ⥤ᵇ Q.toBasedCategory} {a b : V ⟶ projectiveLine k},
        v.comp p₁ = schemeMap a → v.comp p₂ = schemeMap b →
          (∀ {W : Scheme.{u}} (t : W ⟶ V.left), t ≫ a.left = t ≫ b.left → IsEmpty W) →
            IsIso ((pull v).map c))
    (b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k)
    {N : Crystals (schemePoints (projectiveLine k))} (hN : IsZero ((pull (schemeMap b)).obj N))
    (M : Crystals (schemePoints (projectiveLine k))) : Function.Bijective fun φ : M ⟶ N =>
      (pull p₁).map φ ≫ (ρ_ _).inv ≫ (pull p₁).obj N ◁ c := by
  obtain ⟨j, V, s, t, r, v, hj, hjb, hst, hv₁, hv₂, hV, hbij⟩ := exists_affinePlane hQ h₁ h₂ b
  have := isAffineHom_left j
  have := isClosedImmersion_left b
  have hcv : IsIso ((pull v).map c) := hc hv₁ hv₂ hV
  have key : pull p₁ ⋙ pull v = pull (schemeMap j) ⋙ pull (schemeMap s) := by
    rw [← pull_comp, ← pull_comp, hv₁, schemeMap_comp]
  have hb : Function.Bijective ((pull p₁ ⋙ pull v).map : (M ⟶ N) → _) := by
    rw [key]
    obtain ⟨_, _⟩ := (isProduct_schemeMap hst).full_and_faithful_pull
    exact ((Functor.FullyFaithful.ofFullyFaithful (pull (schemeMap s))).map_bijective _ _).comp
      (bijective_map_pull_of_isZero j b hjb (isCartesian_schemeMap_id j)
        (isCartesian_schemeMap_id b) hN M)
  let f := (ρ_ ((pull p₁).obj N)).inv ≫ (pull p₁).obj N ◁ c
  have hf : IsIso ((pull v).map f) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  refine (Function.Bijective.of_comp_iff' (hbij hN hC _) _).1 ?_
  have h : (pull v).map ∘ (fun φ : M ⟶ N => (pull p₁).map φ ≫ f) =
      (asIso ((pull v).map f)).homToEquiv ∘ (pull p₁ ⋙ pull v).map :=
    funext fun φ => (pull v).map_comp _ f
  exact h ▸ (Equiv.bijective _).comp hb

/-- **Maps over the complement of the diagonal.** -/
theorem bijective_map_whiskerLeft_diagonal {T : Triangle (Crystals Q)} (hT : T ∈ distTriang _)
    (e : 𝟙_ (Crystals Q) ≅ T.obj₂)
    {d : 𝟙_ (Crystals (schemePoints (projectiveLine k))) ⟶ (pull δ).obj T.obj₁}
    (hd : (pull δ).IsUniversalArrowTo d)
    (hκ : d ≫ (pull δ).map T.mor₁ = ε (pull δ) ≫ (pull δ).map e.hom)
    (G' G : Crystals (schemePoints (projectiveLine k))) : Function.Bijective fun φ : G' ⟶ G =>
      (pull p₁).map φ ≫ (ρ_ _).inv ≫ (pull p₁).obj G ◁ (e.hom ≫ T.mor₂) := by
  obtain ⟨_, hz⟩ := isIso_of_diagonal hQ h₁ h₂ hd
  have hC : IsZero ((pull δ).obj T.obj₃) := by
    have : IsIso (d ≫ (pull δ).map T.mor₁) := hκ ▸ inferInstance
    have : IsIso ((pull δ).map T.mor₁) := IsIso.of_isIso_comp_left d _
    exact (Triangle.isZero₃_iff_isIso₁ _ ((pull δ).map_distinguished T hT)).2 this
  let t (N : Crystals (schemePoints (projectiveLine k))) :
      (G' ⟶ (𝟭 _).obj N) →+ ((pull p₁).obj G' ⟶ (pull p₁ ⋙ tensorRight T.obj₃).obj N) :=
    { toFun := fun φ => (pull p₁).map φ ≫ (ρ_ _).inv ≫ (pull p₁).obj N ◁ (e.hom ≫ T.mor₂)
      map_zero' := by rw [Functor.map_zero, zero_comp]
      map_add' := fun _ _ => by rw [Functor.map_add, Preadditive.add_comp] }
  have ht {N N' : Crystals (schemePoints (projectiveLine k))} (f : N ⟶ N') (x : G' ⟶ (𝟭 _).obj N) :
      t N' (x ≫ (𝟭 _).map f) = t N x ≫ (pull p₁ ⋙ tensorRight T.obj₃).map f := by
    change (pull p₁).map (x ≫ f) ≫ (ρ_ _).inv ≫ (pull p₁).obj N' ◁ (e.hom ≫ T.mor₂) =
      ((pull p₁).map x ≫ (ρ_ _).inv ≫ (pull p₁).obj N ◁ (e.hom ≫ T.mor₂)) ≫ (pull p₁).map f ▷ _
    rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, whisker_exchange,
      rightUnitor_inv_naturality_assoc]
  have key (b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k)
      {N : Crystals (schemePoints (projectiveLine k))} (hN : IsZero ((pull (schemeMap b)).obj N)) :
      Function.Bijective (t N) :=
    bijective_of_isZero_pull hQ h₁ h₂ hC (fun {V v a b} ha hb hV => by
      have : IsIso ((pull v).map T.mor₂) :=
        (Triangle.isZero₁_iff_isIso₂ _ ((pull v).map_distinguished T hT)).1 (hz ha hb hV)
      rw [Functor.map_comp]
      infer_instance) b hN G'
  -- two rational points
  let o : Over.mk (𝟙 (Spec (.of k))) ⟶ affineLine k :=
    Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval 0)))
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext fun x => MvPolynomial.eval_C x))).trans (Spec.map_id _)))
  let b := o ≫ (Over.homMk (chart k 0) (chart_hom k 0) : affineLine k ⟶ projectiveLine k)
  obtain ⟨j, _, hj, hjr, -⟩ := exists_affineLine_graph k b
  have := isAffineHom_left j
  have := isClosedImmersion_left b
  have hj' := isCartesian_schemeMap_id j
  obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_pull hj'
  obtain ⟨K, f, g, hK⟩ := distinguished_cocone_triangle₁ (adj.unit.app G)
  have hK' : IsZero ((pull (schemeMap (o ≫ j))).obj K) := by
    rw [← schemeMap_comp, pull_comp]
    exact (pull (schemeMap o)).map_isZero ((Triangle.isZero₁_iff_isIso₂ _
      ((pull (schemeMap j)).map_distinguished _ hK)).2
        (inferInstanceAs (IsIso ((pull (schemeMap j)).map (adj.unit.app G)))))
  have hR : IsZero ((pull (schemeMap b)).obj (R.obj ((pull (schemeMap j)).obj G))) := by
    have := (hasDirectImages_schemeMap b).isRightAdjoint_pull
    let adj' := Adjunction.ofIsRightAdjoint (pull (schemeMap b))
    exact isZero_obj_right adj adj' (fun M => (isIso_of_isClosedImmersion j b
      (compl_eq_comm.1 hjr.symm).symm hj' (isCartesian_schemeMap_id b)
        (adj'.isUniversalArrowTo_unit M)).2) _
  exact CoarseFunctor.bijective_obj₂ ht hK
    (key b (isZero_obj_shift (pull (schemeMap b)) hR (-1))).2 (key _ hK') (key b hR)
    (key _ (isZero_obj_shift (pull (schemeMap (o ≫ j))) hK' 1)).1

end SatakeTheory.Transforms

end
