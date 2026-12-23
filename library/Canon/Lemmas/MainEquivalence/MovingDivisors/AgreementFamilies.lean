import Canon.Lemmas.MainEquivalence.MovingDivisors.AffineFamilies

/-!
# Pairs of points of an affine scheme with the same image

Let `ζ` be a map from the affine scheme of `B` to a prestack `P` over the affine scheme of `S`, with
`B` a polynomial algebra over `S`.  If the pairs of points of the affine scheme of `B` with the same
image in `P` are a family of affine spaces, this is a closed part of the family of all pairs.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsSamePoint`: two points with isomorphic images.
* `SatakeTheory.MainEquivalence.exists_closedFamily`: the map of families of affine spaces, with
  `SatakeTheory.MainEquivalence.bijective_closedFamily_map` and
  `SatakeTheory.MainEquivalence.coversLocus_closedFamily`.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y P : ClassicalPrestack k} {S B R : CommAlgCat.{u} k}

/-- Two maps of algebras give isomorphic points of a prestack. -/
def IsSamePoint (ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory) (f g : B ⟶ R) : Prop :=
  ∃ m : ζ.obj ⟨R, f⟩ ⟶ ζ.obj ⟨R, g⟩, P.p.IsHomLift (𝟙 R) m

variable {ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- The same for families of points. -/
theorem isSamePoint_iff {q q' : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory} {a : X.obj} :
    IsSamePoint ζ (fromBase q a) (fromBase q' a) ↔
      ∃ m : (q.comp ζ).obj a ⟶ (q'.comp ζ).obj a, P.p.IsHomLift (𝟙 (X.p.obj a)) m := by
  change _ ↔ ∃ m : ζ.obj (q.obj a) ⟶ ζ.obj (q'.obj a), P.p.IsHomLift (𝟙 (X.p.obj a)) m
  rw [obj_eq_fromBase q a, obj_eq_fromBase q' a]
  rfl

/-- Isomorphic points over larger algebras. -/
theorem IsSamePoint.map {f g : B ⟶ R} (h : IsSamePoint ζ f g) {R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    IsSamePoint ζ (f ≫ φ) (g ≫ φ) := by
  obtain ⟨m, hm⟩ := h
  let α (f : B ⟶ R) := affineHom (f := f) φ rfl
  have hα (f : B ⟶ R) : P.p.IsHomLift φ (ζ.map (α f)) :=
    have : (affineBase B).p.IsHomLift φ (α f) := IsHomLift.map (affineBase B).p (α f)
    ζ.preserves_isHomLift φ (α f)
  have := P.isStronglyCocartesian_of_isHomLift φ (ζ.map (α f))
  have h : P.p.IsHomLift φ (m ≫ ζ.map (α g)) := IsHomLift.comp_lift_id_left' P.p R m φ _
  exact ⟨_, Functor.IsStronglyCocartesian.map_isHomLift P.p φ (ζ.map (α f)) (g := 𝟙 R') (f' := φ)
    (Category.comp_id _).symm (m ≫ ζ.map (α g))⟩

/-- Pairs of isomorphic points are kept by maps of points. -/
theorem isSamePoint_of_hom {q q' : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
    {a b : X.obj} (m : a ⟶ b) (h : IsSamePoint ζ (fromBase q a) (fromBase q' a)) :
    IsSamePoint ζ (fromBase q b) (fromBase q' b) := by
  rw [← fromBase_comp_map q m, ← fromBase_comp_map q' m]
  exact h.map _

/-- Isomorphic points after a map of points. -/
theorem isSamePoint_comp_iff (G : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {q q' : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory} {y : Y.obj} :
    IsSamePoint ζ (fromBase (G.comp q) y) (fromBase (G.comp q') y) ↔
      IsSamePoint ζ (fromBase q (G.obj y)) (fromBase q' (G.obj y)) := by
  rw [fromBase_comp, fromBase_comp]
  exact ⟨fun h => by simpa using h.map (eqToHom (G.w_obj y).symm), fun h => h.map _⟩

section Locus

variable {C : CommAlgCat.{u} k} {a b : B ⟶ C} {r n : ℕ} {y : Fin r → C} (hy : IsFreeExtension a y)
  {f : (affineBase B).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {x : Fin n → B}
  (hx : IsFreeExtension (affineMap f) x)
  (hab : affineMap f ≫ a = affineMap f ≫ b)
  {γ : (affineTower (affineBase B) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
  (hγ : ∀ w, affineMap f ≫ fromBase γ w =
      fromBase ((affineTowerProj (affineBase B) n).comp f) w ∧
    ∀ t, (fromBase γ w).hom (x t) = affineTowerCoord (affineBase B) n w t)

include hy hx hab hγ

/-- A family of affine spaces in another one, given by two maps of algebras. -/
theorem exists_closedFamily :
    ∃ i : (affineTower (affineBase B) r).toBasedCategory ⥤ᵇ
        (affineTower (affineBase B) n).toBasedCategory,
      i.comp (affineTowerProj (affineBase B) n) = affineTowerProj (affineBase B) r ∧
        ∀ e, ∃ h : C ⟶ (affineTower (affineBase B) r).p.obj e,
          a ≫ h = fromBase (affineTowerProj (affineBase B) r) e ∧ b ≫ h = fromBase (i.comp γ) e ∧
            ∀ t, h.hom (y t) = affineTowerCoord (affineBase B) r e t := by
  let U := affineBase B
  obtain ⟨η, hη⟩ := exists_toFreeExtension hy (BasedFunctor.id U.toBasedCategory)
  have hη' (e) : a ≫ fromBase η e = fromBase (affineTowerProj U r) e := (hη e).1
  obtain ⟨i, hi, hc⟩ := exists_affineTower_lift (affineTowerProj U r)
    fun t : Fin n => ⟨fun e => (b ≫ fromBase η e).hom (x t), fun {e e'} m =>
      congrArg (fun φ : C ⟶ _ => (b ≫ φ).hom (x t)) (fromBase_comp_map η m)⟩
  refine ⟨i, hi, fun e => ⟨fromBase η e, hη' e, ?_, (hη e).2⟩⟩
  refine (hx _ _ fun t => (b ≫ fromBase η e).hom (x t)).unique ⟨rfl, fun _ => rfl⟩ ⟨?_, fun t => ?_⟩
  · have h₁ : affineMap f ≫ fromBase (i.comp γ) e =
        fromBase ((i.comp (affineTowerProj U n)).comp f) e := by
      rw [fromBase_comp i γ, ← Category.assoc, (hγ _).1]
      exact (fromBase_comp i ((affineTowerProj U n).comp f) e).symm
    rw [h₁, hi, fromBase_comp_affine, ← hη' e, ← Category.assoc, hab, Category.assoc]
  · rw [fromBase_comp i γ]
    exact (congrArg (eqToHom (i.w_obj e)).hom ((hγ (i.obj e)).2 t)).trans (hc e t)

omit hy hx hab hγ in
/-- It is bijective on maps to reduced points, if the two maps of algebras determine the maps out of
`C` there. -/
theorem bijective_closedFamily_map
    {i : (affineTower (affineBase B) r).toBasedCategory ⥤ᵇ
      (affineTower (affineBase B) n).toBasedCategory}
    (hi : i.comp (affineTowerProj (affineBase B) n) = affineTowerProj (affineBase B) r)
    (h : ∀ e, ∃ h : C ⟶ (affineTower (affineBase B) r).p.obj e,
      a ≫ h = fromBase (affineTowerProj (affineBase B) r) e ∧ b ≫ h = fromBase (i.comp γ) e ∧
        ∀ t, h.hom (y t) = affineTowerCoord (affineBase B) r e t)
    {e e' : (affineTower (affineBase B) r).obj}
    (hC : ∀ h h' : C ⟶ (affineTower (affineBase B) r).p.obj e', a ≫ h = a ≫ h' → b ≫ h = b ≫ h' →
      h = h') : Function.Bijective (i.map : (e ⟶ e') → _) := by
  let U := affineBase B
  have hi' : i.toFunctor ⋙ (affineTowerProj U n).toFunctor = (affineTowerProj U r).toFunctor :=
    congrArg (·.toFunctor) hi
  have : (i.toFunctor ⋙ (affineTowerProj U n).toFunctor).Faithful := hi' ▸ inferInstance
  have := Functor.Faithful.of_comp i.toFunctor (affineTowerProj U n).toFunctor
  refine ⟨i.toFunctor.map_injective, fun m => ?_⟩
  let φ : (affineTower U r).p.obj e ⟶ (affineTower U r).p.obj e' :=
    eqToHom (i.w_obj e).symm ≫ (affineTower U n).p.map m ≫ eqToHom (i.w_obj e')
  obtain ⟨h₁, ha, hb, hy₁⟩ := h e
  obtain ⟨h₂, ha', hb', hy₂⟩ := h e'
  have h₃ : h₁ ≫ φ = h₂ := hC _ _ (by
    rw [ha', ← Category.assoc, ha, ← hi]
    exact fromBase_comp_hom i _ m) (by
    rw [hb', ← Category.assoc, hb]
    exact fromBase_comp_hom i _ m)
  obtain ⟨g, hg⟩ := exists_hom_affineBase (affineTowerProj U r) (φ := φ) (by
    rw [← hi]
    exact fromBase_comp_hom i _ m)
  obtain ⟨f, -, hf⟩ := exists_affineTower_hom φ g hg fun t => by
    rw [← hy₁, ← hy₂, ← h₃]
    rfl
  refine ⟨f, (affineTower U n).p.map_injective ?_⟩
  have h₄ := Functor.congr_hom i.w f
  rw [Functor.comp_map] at h₄
  rw [h₄, hf]
  simp [φ]

omit hy hx hab hγ in
/-- Its values are pairs of points with the same image, if this is so for `C`. -/
theorem isSamePoint_closedFamily
    {i : (affineTower (affineBase B) r).toBasedCategory ⥤ᵇ
      (affineTower (affineBase B) n).toBasedCategory}
    (hi : i.comp (affineTowerProj (affineBase B) n) = affineTowerProj (affineBase B) r)
    (h : ∀ e, ∃ h : C ⟶ (affineTower (affineBase B) r).p.obj e,
      a ≫ h = fromBase (affineTowerProj (affineBase B) r) e ∧ b ≫ h = fromBase (i.comp γ) e ∧
        ∀ t, h.hom (y t) = affineTowerCoord (affineBase B) r e t)
    {P : ClassicalPrestack k} {ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory}
    (hζ : IsSamePoint ζ b a) (e : (affineTower (affineBase B) r).obj) :
    IsSamePoint ζ (fromBase γ (i.obj e))
      (fromBase (affineTowerProj (affineBase B) n) (i.obj e)) := by
  obtain ⟨h₁, ha, hb, -⟩ := h e
  refine (isSamePoint_comp_iff i).1 ?_
  rw [hi, ← hb, ← ha]
  exact hζ.map h₁

omit hx hab in
/-- **It covers the locus where two maps to a prestack agree**, if this is so on algebras. -/
theorem coversLocus_closedFamily
    {i : (affineTower (affineBase B) r).toBasedCategory ⥤ᵇ
      (affineTower (affineBase B) n).toBasedCategory}
    (hi : i.comp (affineTowerProj (affineBase B) n) = affineTowerProj (affineBase B) r)
    (h : ∀ e, ∃ h : C ⟶ (affineTower (affineBase B) r).p.obj e,
      a ≫ h = fromBase (affineTowerProj (affineBase B) r) e ∧ b ≫ h = fromBase (i.comp γ) e ∧
        ∀ t, h.hom (y t) = affineTowerCoord (affineBase B) r e t)
    {P : ClassicalPrestack k} {ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory}
    (hζ : IsSamePoint ζ b a) (hC : ∀ {R : CommAlgCat.{u} k} {f g : B ⟶ R}, IsReduced R →
      IsSamePoint ζ g f → ∃ h : C ⟶ R, a ≫ h = f ∧ b ≫ h = g) :
    CoversLocus i {w | IsSamePoint ζ (fromBase γ w)
      (fromBase (affineTowerProj (affineBase B) n) w)} := by
  let U := affineBase B
  refine ⟨fun e _ => isSamePoint_closedFamily hi h hζ e, fun w hw hred p => ?_⟩
  · obtain ⟨h₀, ha, hb⟩ := hC hred hw
    obtain ⟨e, he, h₁, h₂⟩ := exists_affineTower_of_fromBase (affineTowerProj U n) w
      fun t => h₀.hom (y t)
    obtain ⟨h₃, ha₃, hb₃, hy₃⟩ := h e
    have h₄ : h₃ ≫ eqToHom he = h₀ := (hy _ (a ≫ h₀) fun t => h₀.hom (y t)).unique
      ⟨by rw [← Category.assoc, ha₃, h₁, ha], fun t =>
        (congrArg (eqToHom he).hom (hy₃ t)).trans (h₂ t)⟩ ⟨rfl, fun _ => rfl⟩
    let φ : (affineTower U n).p.obj w ⟶ (affineTower U n).p.obj (i.obj e) :=
      eqToHom (he.symm.trans (i.w_obj e).symm)
    have h₅ (q : (affineTower U n).toBasedCategory ⥤ᵇ U.toBasedCategory) (c : B ⟶ C)
        (hc : c ≫ h₀ = fromBase q w) (hc' : c ≫ h₃ = fromBase (i.comp q) e) :
        fromBase q w ≫ φ = fromBase q (i.obj e) := by
      rw [← hc, ← h₄, ← Category.assoc, hc', fromBase_comp]
      simp [φ]
    obtain ⟨g, hg⟩ := exists_hom_affineBase (affineTowerProj U n) (φ := φ)
      (h₅ _ a ha (ha₃.trans (congrArg (fun q => fromBase q e) hi.symm)))
    obtain ⟨m, -, hm⟩ := exists_affineTower_hom φ g hg fun t => by
      rw [← (hγ w).2 t, ← (hγ (i.obj e)).2 t, ← h₅ γ b hb hb₃]
      rfl
    have hφ : Function.Bijective φ.hom := ConcreteCategory.bijective_of_isIso φ
    exact ⟨e, m, hm ▸ .of_bijective hφ, hm ▸ (PrimeSpectrum.comapEquiv
      (RingEquiv.ofBijective φ.hom.toRingHom hφ)).symm.surjective p⟩

end Locus

end SatakeTheory.MainEquivalence

end
