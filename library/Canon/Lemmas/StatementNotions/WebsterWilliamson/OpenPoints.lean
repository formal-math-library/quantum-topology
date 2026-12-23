import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open subschemes and functions on points with values in algebras

## Main results

* `WebsterWilliamson.exists_opens`: a natural function on the points of a scheme is different from
  zero on an open subset.
* `WebsterWilliamson.exists_open_iso`: the points where a natural function is invertible are those
  of an open subscheme.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace WebsterWilliamson

variable {R : CommRingCat.{0}} {X : Over (Spec R)}

/-- Points of spectra with the same image in a scheme come from a common spectrum. -/
theorem exists_algSpec_pullback {A B : CommAlgCat.{0} R} (s : (algSpec R).obj (op A) ⟶ X)
    (t : (algSpec R).obj (op B) ⟶ X) (a : PrimeSpectrum A) (b : PrimeSpectrum B)
    (h : s.left a = t.left b) :
    ∃ (C : CommAlgCat.{0} R) (f : A ⟶ C) (g : B ⟶ C) (c : PrimeSpectrum C),
      (algSpec R).map f.op ≫ s = (algSpec R).map g.op ≫ t ∧
        c.comap f.hom.toRingHom = a ∧ c.comap g.hom.toRingHom = b := by
  obtain ⟨w, hw, hw'⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := s.left) (g := t.left) a b h
  let 𝒰 := (pullback s.left t.left).affineCover
  obtain ⟨z, hz⟩ := 𝒰.covers w
  let T : Over (Spec R) := Over.mk
    (𝒰.f (𝒰.idx w) ≫ pullback.fst s.left t.left ≫ ((algSpec R).obj (op A)).hom)
  obtain ⟨⟨C⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X (𝒰.idx w))) :
    IsAffine T.left)
  let p : T ⟶ (algSpec R).obj (op A) :=
    Over.homMk (𝒰.f (𝒰.idx w) ≫ pullback.fst s.left t.left) (Category.assoc _ _ _)
  let q : T ⟶ (algSpec R).obj (op B) :=
    Over.homMk (𝒰.f (𝒰.idx w) ≫ pullback.snd s.left t.left) (by
      rw [Category.assoc, ← Over.w t, ← pullback.condition_assoc, Over.w]
      rfl)
  have hpq : p ≫ s = q ≫ t := Over.OverMorphism.ext (by simp [p, q, pullback.condition])
  obtain ⟨f, hf⟩ := (algSpec R).map_surjective (e.hom ≫ p)
  obtain ⟨g, hg⟩ := (algSpec R).map_surjective (e.hom ≫ q)
  have he : e.hom.left (e.inv.left z) = z := congr(($(e.inv_hom_id)).left z)
  refine ⟨C, f.unop, g.unop, e.inv.left z, ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ s) hf).trans (((Category.assoc _ _ _).trans
      ((congrArg (e.hom ≫ ·) hpq).trans (Category.assoc _ _ _).symm)).trans
        (congrArg (· ≫ t) hg.symm))
  · refine congr(($hf).left (e.inv.left z)).trans ?_
    exact (congrArg p.left he).trans ((congrArg (pullback.fst s.left t.left) hz).trans hw)
  · refine congr(($hg).left (e.inv.left z)).trans ?_
    exact (congrArg q.left he).trans ((congrArg (pullback.snd s.left t.left) hz).trans hw')

/-- Every point of a scheme lies on an affine open subscheme. -/
theorem exists_algSpec_isOpenImmersion (x : X.left) :
    ∃ (A : CommAlgCat.{0} R) (s : (algSpec R).obj (op A) ⟶ X) (a : PrimeSpectrum A),
      IsOpenImmersion s.left ∧ s.left a = x := by
  let 𝒰 := X.left.affineCover
  obtain ⟨z, hz⟩ := 𝒰.covers x
  let T : Over (Spec R) := Over.mk (𝒰.f (𝒰.idx x) ≫ X.hom)
  obtain ⟨⟨A⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X (𝒰.idx x))) :
    IsAffine T.left)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have he : e.hom.left (e.inv.left z) = z := congr(($(e.inv_hom_id)).left z)
  let u : T ⟶ X := Over.homMk (𝒰.f (𝒰.idx x))
  exact ⟨A, e.hom ≫ u, e.inv.left z,
    inferInstanceAs (IsOpenImmersion (e.hom.left ≫ 𝒰.f (𝒰.idx x))),
    (congrArg (𝒰.f (𝒰.idx x)) he).trans hz⟩

/-- A natural function on the points of a scheme is different from zero on an open subset. -/
theorem exists_opens (c : ∀ A : CommAlgCat.{0} R, ((algSpec R).obj (op A) ⟶ X) → A)
    (hc : ∀ (A B : CommAlgCat.{0} R) (f : A ⟶ B) (t : (algSpec R).obj (op A) ⟶ X),
      c B ((algSpec R).map f.op ≫ t) = f (c A t)) :
    ∃ U : X.left.Opens, ∀ (A : CommAlgCat.{0} R) (t : (algSpec R).obj (op A) ⟶ X)
      (a : PrimeSpectrum A), t.left a ∈ U ↔ c A t ∉ a.asIdeal := by
  let U : Set X.left := {x | ∃ (A : CommAlgCat.{0} R) (t : (algSpec R).obj (op A) ⟶ X)
    (a : PrimeSpectrum A), t.left a = x ∧ c A t ∉ a.asIdeal}
  have h (A : CommAlgCat.{0} R) (t : (algSpec R).obj (op A) ⟶ X) (a : PrimeSpectrum A) :
      t.left a ∈ U ↔ c A t ∉ a.asIdeal := by
    refine ⟨fun ⟨B, s, b, h₁, h₂⟩ h₃ ↦ h₂ ?_, fun h ↦ ⟨A, t, a, rfl, h⟩⟩
    obtain ⟨C, f, g, z, h₄, rfl, rfl⟩ := exists_algSpec_pullback s t b a h₁
    have h₅ := congrArg (c C) h₄
    rw [hc, hc] at h₅
    exact (congrArg (· ∈ z.asIdeal) h₅).mpr h₃
  refine ⟨⟨U, isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_⟩, h⟩
  obtain ⟨A, s, a, _, rfl⟩ := exists_algSpec_isOpenImmersion x
  refine ⟨s.left '' (PrimeSpectrum.basicOpen (c A s) : Set (PrimeSpectrum A)), ?_,
    s.left.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen _).2, ⟨a, (h A s a).1 hx, rfl⟩⟩
  rintro _ ⟨b, hb, rfl⟩
  exact (h A s b).2 hb

/-- Subfunctors with the same values are isomorphic. -/
theorem nonempty_iso_of_range_eq {C : Type*} [Category C] {P P' Q : C ⥤ Type} (i : P ⟶ Q)
    (i' : P' ⟶ Q) (hi : ∀ A, Function.Injective (i.app A))
    (hi' : ∀ A, Function.Injective (i'.app A))
    (h : ∀ A, Set.range (i.app A) = Set.range (i'.app A)) : Nonempty (P ≅ P') := by
  let e (A) : P.obj A ≃ P'.obj A := (Equiv.ofInjective _ (hi A)).trans
    ((Equiv.setCongr (h A)).trans (Equiv.ofInjective _ (hi' A)).symm)
  have he (A) (x : P.obj A) : i'.app A (e A x) = i.app A x :=
    congrArg Subtype.val ((Equiv.ofInjective _ (hi' A)).apply_symm_apply _)
  refine ⟨NatIso.ofComponents (fun A ↦ (e A).toIso) fun {A B} f ↦ ?_⟩
  ext x
  refine hi' B ((he B _).trans ?_)
  exact congr($(i.naturality f) x).trans ((congrArg (Q.map f) (he A x).symm).trans
    congr($(i'.naturality f) (e A x)).symm)

/-- The points where a natural function is invertible are those of an open subscheme. -/
theorem exists_open_iso {P P' : CommAlgCat.{0} R ⥤ Type}
    (e : P ≅ (algSpec R).rightOp ⋙ yoneda.obj X) (i : P' ⟶ P)
    (hi : ∀ A, Function.Injective (i.app A)) (c : ∀ A : CommAlgCat.{0} R, P.obj A → A)
    (hc : ∀ (A B : CommAlgCat.{0} R) (f : A ⟶ B) (x : P.obj A), c B (P.map f x) = f (c A x))
    (hi' : ∀ A x, x ∈ Set.range (i.app A) ↔ IsUnit (c A x)) : ∃ U : X.left.Opens,
      Nonempty (P' ≅ (algSpec R).rightOp ⋙ yoneda.obj (Over.mk (U.ι ≫ X.hom))) := by
  obtain ⟨U, hU⟩ := exists_opens (X := X) (fun A t ↦ c A (e.inv.app A t)) fun A B f t ↦
    (congrArg (c B) congr($(e.inv.naturality f) t)).trans (hc A B f _)
  refine ⟨U, nonempty_iso_of_range_eq (i ≫ e.hom)
    (Functor.whiskerLeft _ (yoneda.map (Over.homMk U.ι))) ?_ ?_ ?_⟩
  · exact fun A ↦ (e.app A).toEquiv.injective.comp (hi A)
  · exact fun A s t h ↦ Over.OverMorphism.ext ((cancel_mono U.ι).1 congr(($h).left))
  · refine fun A ↦ Set.ext fun (t : (algSpec R).obj (op A) ⟶ X) ↦ ?_
    have h₁ : t ∈ Set.range ((i ≫ e.hom).app A) ↔ IsUnit (c A (e.inv.app A t)) := by
      rw [← hi']
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, congr($(e.hom_inv_id_app A) (i.app A x)).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (congrArg (e.hom.app A) hx).trans congr($(e.inv_hom_id_app A) t)⟩
    have h₂ : IsUnit (c A (e.inv.app A t)) ↔ ∀ a : PrimeSpectrum A, t.left a ∈ U :=
      ⟨fun h a ↦ (hU A t a).2 fun ha ↦ a.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha h),
        fun h ↦ by_contra fun h' ↦
          let ⟨I, hI, hI'⟩ := exists_max_ideal_of_mem_nonunits h'
          (hU A t ⟨I, hI.isPrime⟩).1 (h _) hI'⟩
    refine h₁.trans (h₂.trans ⟨fun h ↦ ?_, ?_⟩)
    · have h₃ : Set.range t.left ⊆ Set.range U.ι := by
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨_, h a⟩, rfl⟩
      exact ⟨(Over.homMk (IsOpenImmersion.lift U.ι t.left h₃)
        ((IsOpenImmersion.lift_fac_assoc _ _ h₃ _).trans (Over.w t)) :
          (algSpec R).obj (op A) ⟶ Over.mk (U.ι ≫ X.hom)),
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h₃)⟩
    · rintro ⟨s, rfl⟩ a
      exact (s.left a).2

end WebsterWilliamson
