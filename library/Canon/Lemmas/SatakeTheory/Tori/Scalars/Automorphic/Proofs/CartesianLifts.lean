import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence

/-!
# Cartesian lifts from transports that are equivalences

In a category cofibred in groupoids over operations and algebras let transport along a map of
operations be an equivalence over an algebra.  Then every object over its target has a cartesian
lift over the same algebra.

## Main results

* `SatakeTheory.exists_isStronglyCartesian_of_isEquivalence`
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) (R : CommAlgCat.{u} k)

include hlift hfac in
/-- An object over the target lifts backwards when transport is an equivalence. -/
theorem exists_backLift_of_isEquivalence
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence)
    (b : C) (hb : (p.obj b).1 = σ) (hR : (p.obj b).2 = R) :
    ∃ (a : C) (m : a ⟶ b), IsMapOver p f m ∧ ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
      ∃! χ : a' ⟶ a, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g := by
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (operationTransport p hlift hfac f) R)
  let t := fun a : (operationFibre p hlift hfac ρ).p.Fiber R => transportHom p hlift f a.1
  have ht : ∀ a, IsMapOver p f (t a) := fun a => isMapOver_transportHom hlift f a.1
  have spec : ∀ {a b} (φ : a ⟶ b), t a ≫ (T.map φ).1.1 = φ.1.1 ≫ t b := fun φ =>
    (existsUnique_transportMap p hlift hfac f φ.1).choose_spec.1.2
  let b' : (operationFibre p hlift hfac σ).p.Fiber R := ⟨⟨b, hb⟩, hR⟩
  let a := T.objPreimage b'
  let e : T.obj a ≅ b' := T.objObjPreimageIso b'
  refine ⟨a.1.1, t a ≫ e.hom.1.1, ((ht a).comp (isMapOver_of_fiber hlift hfac e.hom)).congr
    (Category.comp_id f), fun a' g hg => ?_⟩
  obtain ⟨ha', hb', hR', he'⟩ := hg
  let c : (operationFibre p hlift hfac ρ).p.Fiber R := ⟨⟨a', ha'⟩, hR'.trans hR⟩
  -- the map factors through the image
  obtain ⟨γ, ⟨hγ, hγ'⟩, hγu⟩ := IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht c) (l := g)
    (by rw [Category.comp_id]; exact ⟨ha', hb', hR', he'⟩)
  obtain ⟨γ', hγ''⟩ := exists_fiberHom hlift hfac (a := T.obj c) (b := b') hγ
  have key : ∀ φ : c ⟶ a, φ.1.1 ≫ t a ≫ e.hom.1.1 = g ↔ T.map φ ≫ e.hom = γ' := fun φ => by
    have h₁ : t c ≫ (T.map φ ≫ e.hom).1.1 = φ.1.1 ≫ t a ≫ e.hom.1.1 :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.1.1) (spec φ)).trans
        (Category.assoc _ _ _))
    refine ⟨fun h => Subtype.ext (Subtype.ext ?_), fun h => ?_⟩
    · refine (hγu _ ⟨isMapOver_of_fiber hlift hfac (T.map φ ≫ e.hom), h₁.trans h⟩).trans
        hγ''.symm
    · rw [← h₁, h, hγ'', hγ']
  obtain ⟨φ, hφ⟩ := T.map_surjective (γ' ≫ e.inv)
  refine ⟨φ.1.1, ⟨isMapOver_of_fiber hlift hfac φ, (key φ).2 (by rw [hφ]; simp)⟩,
    fun χ ⟨hχ, hχ'⟩ => ?_⟩
  obtain ⟨ψ, rfl⟩ := exists_fiberHom hlift hfac (a := c) (b := a) hχ
  have h' := (key ψ).1 hχ'
  rw [show ψ = φ from T.map_injective (by rw [hφ, ← h']; simp)]

include hlift hfac in
/-- A backward lift is cartesian. -/
theorem isStronglyCartesian_of_backLift {a b : C} {m : a ⟶ b} (hR : (p.obj b).2 = R)
    (hm : IsMapOver p f m) (hu : ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
      ∃! χ : a' ⟶ a, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g) :
    p.IsStronglyCartesian ((f, 𝟙 R) : ((ρ, R) : B × CommAlgCat.{u} k) ⟶ (σ, R)) m := by
  obtain ⟨ha, hb, h, e⟩ := hm
  let F : ((ρ, R) : B × CommAlgCat.{u} k) ⟶ (σ, R) := (f, 𝟙 R)
  have ha' : p.obj a = (ρ, R) := Prod.ext ha (h.trans hR)
  have hb' : p.obj b = (σ, R) := Prod.ext hb hR
  have hF : p.map m = eqToHom ha' ≫ F ≫ eqToHom hb'.symm :=
    e.trans (Prod.ext (by simp [F]) (by simp [F]))
  refine { toIsHomLift := IsHomLift.of_fac' _ _ _ ha' hb' hF, universal_property' := ?_ }
  intro a' g φ' hφ'
  obtain ⟨c, ψ, hψ⟩ := hlift a' g
  have hc : p.obj c = (ρ, R) := IsHomLift.codomain_eq p g ψ
  have eψ : p.map ψ = g ≫ eqToHom hc.symm := by
    simpa using IsHomLift.fac' p g ψ
  have eφ : p.map φ' = g ≫ F ≫ eqToHom hb'.symm := by
    simpa using IsHomLift.fac' p (g ≫ F) φ'
  obtain ⟨θ, ⟨hθ, hθ'⟩, hθu⟩ := hfac ψ φ' (eqToHom hc ≫ F ≫ eqToHom hb'.symm)
    (by rw [eψ, eφ]; simp)
  obtain ⟨χ, ⟨⟨_, _, h₁, hχ⟩, hχ'⟩, hχu⟩ := hu c θ
    ⟨congrArg Prod.fst hc, hb, (congrArg Prod.snd hc).trans hR.symm,
      hθ.trans (Prod.ext (by simp [F]) (by simp [F]))⟩
  have hχ₂ : p.map χ = eqToHom (hc.trans ha'.symm) :=
    hχ.trans (Prod.ext (by simp) (by simp))
  refine ⟨ψ ≫ χ, ⟨IsHomLift.of_fac' _ _ _ rfl ha' ?_, by rw [Category.assoc, hχ', hθ']⟩,
    fun χ' ⟨hl, hc'⟩ => ?_⟩
  · rw [p.map_comp, eψ, hχ₂]
    simp
  · have eχ : p.map χ' = g ≫ eqToHom ha'.symm := by
      simpa using IsHomLift.fac' p g χ'
    obtain ⟨ξ, ⟨hξ, hξ'⟩, -⟩ := hfac ψ χ' (eqToHom (hc.trans ha'.symm)) (by rw [eψ, eχ]; simp)
    have h₂ : ξ ≫ m = θ := hθu _ ⟨by rw [p.map_comp, hξ, hF]; simp, by
      rw [← Category.assoc, hξ', hc']⟩
    rw [← hξ', hχu ξ ⟨⟨congrArg Prod.fst hc, ha, h₁, hξ.trans (Prod.ext (by simp) (by simp))⟩, h₂⟩]

include hlift hfac in
/-- **Objects have cartesian lifts along a map of operations** when transport along it is an
equivalence. -/
theorem exists_isStronglyCartesian_of_isEquivalence
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence)
    (b : C) (hb : (p.obj b).1 = σ) (hR : (p.obj b).2 = R) :
    ∃ (a : C) (m : a ⟶ b),
      p.IsStronglyCartesian ((f, 𝟙 R) : ((ρ, R) : B × CommAlgCat.{u} k) ⟶ (σ, R)) m :=
  have ⟨a, m, hm, hu⟩ := exists_backLift_of_isEquivalence hlift hfac f R h b hb hR
  ⟨a, m, isStronglyCartesian_of_backLift hlift hfac f R hR hm hu⟩

end SatakeTheory

end
