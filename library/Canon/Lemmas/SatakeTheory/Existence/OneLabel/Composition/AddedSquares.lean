import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.AddedBundle
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# One more bundle as a pullback

The points of a prestack with chains of loops, with one more loop each, are a strict fibre product
with the chains with one more bundle.

## Main results

* `SatakeTheory.OneLabel.isPullback_addedBundle`: the fibre product.
* `SatakeTheory.OneLabel.leftFibrations_restrict_some`: adding a bundle is a left fibration.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {I K : Type}
  {T : ClassicalPrestack k} (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (g : K → I)

/-- **One more bundle is a fibre product.** -/
theorem isPullback_addedBundle :
    IsPullback (nerveMap ((addedChain ℓ).comp (LoopChain.restrict (Option.map g))).toFunctor)
      (nerveMap (addedPoint ℓ).toFunctor)
      (nerveMap (LoopChain.restrict (k := k) (H := H) (some : K → Option K)).toFunctor)
      (nerveMap (ℓ.comp (LoopChain.restrict g)).toFunctor) := by
  refine isPullback_nerveMap_of_existsUnique rfl (fun e a h => ?_) fun {x y} f f' h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨rfl, h⟩ := LoopChain.mk.inj h
    replace h := eq_of_heq h
    refine ⟨(⟨a, l none⟩ : AddedBundle ℓ), ⟨?_, rfl⟩, fun (d : AddedBundle ℓ) hd => ?_⟩
    · refine congrArg (LoopChain.mk _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some i => exact (congrFun h i).symm
    · obtain ⟨b, m⟩ := d
      obtain ⟨hd, rfl⟩ := hd
      exact congrArg (AddedBundle.mk b) (congrFun (eq_of_heq (LoopChain.mk.inj hd).2) none)
  · replace h : (LoopChain.restrict (some : K → Option K)).map f = (LoopChain.restrict g).map
        (ℓ.map f') := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have h₁ : LoopChain.Hom.change f = (chainHom ℓ f').change :=
      congrArg (fun c => LoopChain.Hom.change c) h
    have h₂ : LoopChain.Hom.shift f = (chainHom ℓ f').shift :=
      congrArg (fun c => LoopChain.Hom.shift c) h
    refine ⟨(⟨f', ?_⟩ : AddedBundle.Hom x y), ⟨LoopChain.Hom.ext h₁.symm h₂.symm, rfl⟩,
      fun t ht => AddedBundle.Hom.ext ht.2⟩
    have h₃ := LoopChain.Hom.isArc f none
    rw [h₁, h₂] at h₃
    exact h₃

/-- A chain with one more bundle goes wherever the chain goes. -/
def LoopChain.addTo (a : LoopChain k H (Option K)) {S : LoopChain k H K}
    (f : LoopChain.Hom ⟨a.base, a.loop ∘ some⟩ S) : LoopChain k H (Option K) :=
  ⟨S.base, fun o => o.elim (f.shift * f.change.loops H (a.loop none)) S.loop⟩

/-- The morphism to it. -/
def LoopChain.toAddTo (a : LoopChain k H (Option K)) {S : LoopChain k H K}
    (f : LoopChain.Hom ⟨a.base, a.loop ∘ some⟩ S) : a ⟶ a.addTo f :=
  have h (g g' : LoopGroup k H S.base) :
      (g * g')⁻¹ * g * g' ∈ (ArcGroup.toLoopGroup k H S.base).range := by
    rw [mul_assoc, inv_mul_cancel]
    exact one_mem _
  ⟨f.change, f.shift, fun o => match o with
    | none => h _ _
    | some i => f.isArc i⟩

variable (k H K) in
/-- **Adding a bundle** to chains is a left fibration. -/
theorem leftFibrations_restrict_some : SSet.leftFibrations
    (nerveMap (LoopChain.restrict (k := k) (H := H) (some : K → Option K)).toFunctor) := by
  let p := (LoopChain.restrict (k := k) (H := H) (some : K → Option K)).toFunctor
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique p
    (fun a S f => ⟨LoopChain.addTo a f, LoopChain.toAddTo a f,
      IsHomLift.map p (LoopChain.toAddTo a f)⟩)
    fun {a b} φ c g w h => ?_
  have hb := congrArg (fun m => (LoopChain.Hom.change m).base) h.symm
  obtain ⟨χ, hχ, hu⟩ := LoopChain.existsUnique_hom φ (LoopChain.Hom.change w).base g hb
  exact ⟨χ, ⟨(LoopChain.existsUnique_hom (p.map φ) (LoopChain.Hom.change w).base (p.map g)
    hb).unique ⟨hχ.1, (p.map_comp _ _).symm.trans (congrArg p.map hχ.2)⟩ ⟨rfl, h⟩, hχ.2⟩,
      fun χ' h' => hu χ' ⟨congrArg (fun m => (LoopChain.Hom.change m).base) h'.1, h'.2⟩⟩

variable {C : Type}

variable (k H) in
/-- Numbering the bundles anew is an isomorphism on nerves. -/
theorem isIso_nerveMap_restrict (e : K ≃ C) :
    IsIso (nerveMap (LoopChain.restrict (k := k) (H := H) e).toFunctor) :=
  isIso_nerveMap_of_inverse (F' := (LoopChain.restrict e.symm).toFunctor)
    (congrArg (fun φ => (LoopChain.restrict (k := k) (H := H) φ).toFunctor) e.self_comp_symm)
    (congrArg (fun φ => (LoopChain.restrict (k := k) (H := H) φ).toFunctor) e.symm_comp_self)

/-- The square of added bundles, for any numbering of the bundles. -/
theorem addedChain_comp_restrict (e : Option K ≃ C) {f : K → C} (hf : e ∘ some = f)
    {c : C → Option I} (hc : c ∘ e = Option.map g) :
    ((addedChain ℓ).comp (LoopChain.restrict c)).comp (LoopChain.restrict f) =
      (addedPoint ℓ).comp (ℓ.comp (LoopChain.restrict g)) := by
  subst hf
  exact congrArg (fun φ => (addedChain ℓ).comp (LoopChain.restrict (φ ∘ some))) hc

/-- **One more bundle is a fibre product**, for any numbering of the bundles. -/
theorem isPullback_addedBundle_of_equiv (e : Option K ≃ C) {f : K → C} (hf : e ∘ some = f)
    {c : C → Option I} (hc : c ∘ e = Option.map g) :
    IsPullback (nerveMap ((addedChain ℓ).comp (LoopChain.restrict c)).toFunctor)
      (nerveMap (addedPoint ℓ).toFunctor)
      (nerveMap (LoopChain.restrict (k := k) (H := H) f).toFunctor)
      (nerveMap (ℓ.comp (LoopChain.restrict g)).toFunctor) := by
  have := isIso_nerveMap_restrict k H e
  subst hf
  exact isPullback_nerveMap_of_isIso_left (R := (LoopChain.restrict e).toFunctor)
    (isPullback_addedBundle ℓ g)
    (congrArg (fun φ => ((addedChain ℓ).comp (LoopChain.restrict φ)).toFunctor) hc) rfl

variable (k H) in
/-- Adding a bundle is a left fibration, for any numbering of the bundles. -/
theorem leftFibrations_restrict (e : Option K ≃ C) {f : K → C} (hf : e ∘ some = f) :
    SSet.leftFibrations (nerveMap (LoopChain.restrict (k := k) (H := H) f).toFunctor) := by
  have := isIso_nerveMap_restrict k H e
  subst hf
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftHornInclusions.rlp
    (nerveMap (LoopChain.restrict (k := k) (H := H) e).toFunctor) _).2
      (leftFibrations_restrict_some k H K)

variable {D J : Type}

variable (k H) in
/-- The square of chains with one more bundle, for any numberings. -/
theorem restrict_comp_restrict (e : Option K ≃ C) {f : K → C} (hf : e ∘ some = f)
    (e' : Option J ≃ D) {f' : J → D} (hf' : e' ∘ some = f') {g : J → K} {d : D → C}
    (hd : d ∘ e' = e ∘ Option.map g) :
    (LoopChain.restrict (k := k) (H := H) d).comp (LoopChain.restrict f') =
      (LoopChain.restrict f).comp (LoopChain.restrict g) := by
  subst hf hf'
  exact congrArg (fun φ => LoopChain.restrict (φ ∘ some)) hd

variable (k H) in
/-- **Forgetting one more bundle** of chains is a fibre product, for any numberings. -/
theorem isPullback_restrict (e : Option K ≃ C) {f : K → C} (hf : e ∘ some = f) (e' : Option J ≃ D)
    {f' : J → D} (hf' : e' ∘ some = f') {g : J → K} {d : D → C} (hd : d ∘ e' = e ∘ Option.map g) :
    IsPullback (nerveMap (LoopChain.restrict (k := k) (H := H) d).toFunctor)
      (nerveMap (LoopChain.restrict f).toFunctor) (nerveMap (LoopChain.restrict f').toFunctor)
      (nerveMap (LoopChain.restrict g).toFunctor) := by
  let ℓ := BasedFunctor.id (loopPrestack k H K).toBasedCategory
  have h := isPullback_addedBundle_of_equiv ℓ id e hf (c := e.symm)
    (e.symm_comp_self.trans Option.map_id.symm)
  have := h.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 _)))
  refine isPullback_nerveMap_of_isIso
    (R := ((addedChain ℓ).comp (LoopChain.restrict e.symm)).toFunctor)
    (isPullback_addedBundle_of_equiv ℓ g e' hf' (c := e.symm ∘ d) ?_) rfl ?_
  · rw [Function.comp_assoc, hd, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp]
  · exact congrArg BasedFunctor.toFunctor (addedChain_comp_restrict ℓ id e hf
      (e.symm_comp_self.trans Option.map_id.symm))

end SatakeTheory.OneLabel
end
