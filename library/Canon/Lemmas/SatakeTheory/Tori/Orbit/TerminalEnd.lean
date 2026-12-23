import Canon.Lemmas.CategoryTheory.FiberedCategory.CocartesianComparison
import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Sections over a category with a terminal object

Let a category lie over a category with a terminal object.  Two cocartesian sections are isomorphic
as soon as one can single out an isomorphism between their values at each object by the arrow over
the terminal object to which it is transported.

For example, let `W` be a functor out of the fibre over the terminal object, and let `φ` be an arrow
between the images of the two values there.  If `W` is injective on the transports of the arrows
between the values at each object, and some isomorphism of these has the image `φ`, then the
sections are isomorphic.

## Main results

* `SatakeTheory.exists_iso_of_isTerminal`: the first statement.
* `SatakeTheory.exists_iso_of_transformations`: transports are unique up to a natural isomorphism.
* `SatakeTheory.exists_iso_of_fibres`: the second statement.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

open CategoryTheory Functor Limits

namespace SatakeTheory

variable {B : Type u₁} {𝒳 : Type u₂} [Category.{v₁} B] [Category.{v₂} 𝒳] {P : 𝒳 ⥤ B}

/-- **Sections over a category with a terminal object** `t` are isomorphic if over each object
exactly one arrow between their values is transported to a member of a given set `Q` of arrows
over `t`, and it is an isomorphism. -/
theorem exists_iso_of_isTerminal {t : B} (ht : IsTerminal t) {F G : B ⥤ 𝒳}
    (hF : ∀ {b b' : B} (m : b ⟶ b'), P.IsCocartesian m (F.map m))
    (hG : ∀ {b b' : B} (m : b ⟶ b'), P.IsHomLift m (G.map m)) (Q : Set (F.obj t ⟶ G.obj t))
    (hQ : ∀ s ∈ Q, P.IsHomLift (𝟙 t) s)
    (h : ∀ b, ∃ e : F.obj b ≅ G.obj b, P.IsHomLift (𝟙 b) e.hom ∧
      (∃ s ∈ Q, e.hom ≫ G.map (ht.from b) = F.map (ht.from b) ≫ s) ∧
      ∀ e' : F.obj b ⟶ G.obj b, P.IsHomLift (𝟙 b) e' →
        (∃ s ∈ Q, e' ≫ G.map (ht.from b) = F.map (ht.from b) ≫ s) → e' = e.hom) :
    ∃ α : F ≅ G, ∀ b, P.IsHomLift (𝟙 b) (α.hom.app b) := by
  choose e he hs hu using h
  refine ⟨NatIso.ofComponents e fun {b b'} m => ?_, he⟩
  obtain ⟨s, hsQ, hs⟩ := hs b
  have := hQ s hsQ
  let u := IsCocartesian.map P m (F.map m) ((e b).hom ≫ G.map m)
  have hum : F.map m ≫ u = (e b).hom ≫ G.map m := IsCocartesian.fac P m (F.map m) _
  let w := IsCocartesian.map P (ht.from b') (F.map (ht.from b')) (u ≫ G.map (ht.from b'))
  have huw : F.map (ht.from b') ≫ w = u ≫ G.map (ht.from b') := IsCocartesian.fac P _ _ _
  have hw : w = s := by
    refine IsCocartesian.ext P (ht.from b) (F.map (ht.from b)) _ _ ?_
    rw [← hs, ← ht.comp_from m, F.map_comp, G.map_comp, Category.assoc, huw, ← Category.assoc, hum,
      Category.assoc]
  rw [← hum, hu b' u inferInstance ⟨s, hsQ, by rw [← huw, hw]⟩]

section Fibres

variable {b t : B} {r : b ⟶ t} {𝒴 : Type u₃} [Category.{v₃} 𝒴] {J' : 𝒴 ⥤ 𝒳}

/-- The ends of two natural strongly cocartesian arrows are naturally isomorphic. -/
theorem exists_iso_of_transformations (hJ' : P.IsFibreModel t J') {C : Type u₄}
    [Category.{v₄} C] {G : C ⥤ 𝒳} {A A' : C ⥤ 𝒴} (σ : G ⟶ A ⋙ J') (σ' : G ⟶ A' ⋙ J')
    (hσ : ∀ c, P.IsStronglyCocartesian r (σ.app c))
    (hσ' : ∀ c, P.IsStronglyCocartesian r (σ'.app c)) :
    ∃ θ : A ≅ A', ∀ c, σ.app c ≫ J'.map (θ.hom.app c) = σ'.app c := by
  obtain ⟨ν, hν, hνt⟩ := Functor.exists_natIso_of_isStronglyCocartesian P
    ((Functor.const C).map r) (Iso.refl G)
    (fun c => IsHomLift.id (IsHomLift.domain_eq P r (σ.app c))) σ σ' hσ hσ'
    (fun f => hJ'.isHomLift (A.map f)) fun f => hJ'.isHomLift (A'.map f)
  have h (c : C) : ∃ e : A.obj c ≅ A'.obj c, J'.map e.hom = ν.hom.app c := by
    have : P.IsHomLift (𝟙 t) (ν.app c).hom := hνt c
    obtain ⟨f, hf⟩ := hJ'.exists_map_eq (ν.app c).hom this
    obtain ⟨g, hg⟩ := hJ'.exists_map_eq (ν.app c).inv (IsHomLift.lift_id_inv P t (ν.app c))
    exact ⟨⟨f, g, hJ'.map_injective (by rw [J'.map_comp, hf, hg, J'.map_id, Iso.hom_inv_id]),
      hJ'.map_injective (by rw [J'.map_comp, hf, hg, J'.map_id, Iso.inv_hom_id])⟩, hf⟩
  choose e he using h
  refine ⟨NatIso.ofComponents e fun {c c'} k => hJ'.map_injective ?_, fun c => ?_⟩
  · rw [J'.map_comp, J'.map_comp, he, he]
    exact ν.hom.naturality k
  · exact (congrArg (σ.app c ≫ ·) (he c)).trans ((NatTrans.congr_app hν c).trans
      (Category.id_comp _))

/-- An isomorphism between two objects of a fibre that is singled out by the image of its transport
under a functor `W`, in terms of the arrows `f` and `f'` along which these objects are
transported. -/
theorem exists_iso_over_object {𝒜 : Type u₄} [Category.{v₄} 𝒜] {J : 𝒜 ⥤ 𝒳}
    (hJ : P.IsFibreModel b J) (hJ' : P.IsFibreModel t J') {T : 𝒜 ⥤ 𝒴} {τ : J ⟶ T ⋙ J'}
    (hτ : ∀ a, P.IsStronglyCocartesian r (τ.app a)) {a a' : 𝒜} {y y' : 𝒴} (θ : T.obj a ≅ y)
    (θ' : T.obj a' ≅ y') {𝒱 : Type u₅} [Category.{v₅} 𝒱] (W : 𝒴 ⥤ 𝒱) (φ : W.obj y ⟶ W.obj y')
    (hinj : ∀ e e' : a ⟶ a', W.map (T.map e) = W.map (T.map e') → e = e')
    (hφ : ∃ e : a ≅ a', W.map (T.map e.hom) ≫ W.map θ'.hom = W.map θ.hom ≫ φ) {X X' Y Y' : 𝒳}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : Arrow.mk (τ.app a ≫ J'.map θ.hom) = Arrow.mk f)
    (hf' : Arrow.mk (τ.app a' ≫ J'.map θ'.hom) = Arrow.mk f') :
    ∃ e : X ≅ X', P.IsHomLift (𝟙 b) e.hom ∧
      (∃ s : Y ⟶ Y', (∃ z, W.map z = φ ∧ Arrow.mk s = Arrow.mk (J'.map z)) ∧ e.hom ≫ f' = f ≫ s) ∧
      ∀ e' : X ⟶ X', P.IsHomLift (𝟙 b) e' →
        (∃ s : Y ⟶ Y', (∃ z, W.map z = φ ∧ Arrow.mk s = Arrow.mk (J'.map z)) ∧ e' ≫ f' = f ≫ s) →
          e' = e.hom := by
  cases hf
  cases hf'
  obtain ⟨e, he⟩ := hφ
  have key (u : a ⟶ a') : J.map u ≫ τ.app a' ≫ J'.map θ'.hom =
      (τ.app a ≫ J'.map θ.hom) ≫ J'.map (θ.inv ≫ T.map u ≫ θ'.hom) := by
    rw [← Category.assoc, τ.naturality u]
    simp
  refine ⟨J.mapIso e, hJ.isHomLift e.hom, ⟨_, ⟨_, ?_, rfl⟩, key e.hom⟩, ?_⟩
  · rw [W.map_comp, W.map_comp, he, ← Category.assoc, ← W.map_comp, θ.inv_hom_id, W.map_id,
      Category.id_comp]
  · rintro e' he' ⟨s, ⟨z, hz, hs⟩, hs'⟩
    obtain ⟨u, rfl⟩ := hJ.exists_map_eq e' he'
    obtain rfl := Arrow.mk_injective _ _ hs
    have := hJ'.isHomLift (T.map u ≫ θ'.hom)
    have := hJ'.isHomLift (θ.hom ≫ z)
    have h : T.map u ≫ θ'.hom = θ.hom ≫ z := by
      refine hJ'.map_injective (IsCocartesian.ext P r (τ.app a) _ _ ?_)
      rw [J'.map_comp, J'.map_comp, ← Category.assoc, ← Category.assoc, ← hs', ← Category.assoc,
        τ.naturality u]
      rfl
    refine congrArg J.map (hinj _ _ ((cancel_mono (W.map θ'.hom)).1 ?_))
    rw [he, ← W.map_comp, h, W.map_comp, hz]

end Fibres

/-- **Sections from their values in the fibres.**  Two sections over a category with a terminal
object `t` are isomorphic if `W`, a functor out of the fibre over `t`, is injective on the
transports of the arrows between their values, and if some isomorphism of these over each object has
the image `φ`. -/
theorem exists_iso_of_fibres {t : B} (ht : IsTerminal t) {F G : B ⥤ 𝒳}
    (hF : ∀ {b b' : B} (m : b ⟶ b'), P.IsCocartesian m (F.map m))
    (hG : ∀ {b b' : B} (m : b ⟶ b'), P.IsHomLift m (G.map m)) {𝒜 : B → Type u₃}
    [∀ b, Category.{v₃} (𝒜 b)] {J : ∀ b, 𝒜 b ⥤ 𝒳} (hJ : ∀ b, P.IsFibreModel b (J b))
    {T : ∀ b, 𝒜 b ⥤ 𝒜 t} {τ : ∀ b, J b ⟶ T b ⋙ J t}
    (hτ : ∀ b a, P.IsStronglyCocartesian (ht.from b) ((τ b).app a)) {a a' : ∀ b, 𝒜 b}
    (θ : ∀ b, (T b).obj (a b) ≅ a t) (θ' : ∀ b, (T b).obj (a' b) ≅ a' t)
    (hθ : ∀ b, Arrow.mk ((τ b).app (a b) ≫ (J t).map (θ b).hom) = Arrow.mk (F.map (ht.from b)))
    (hθ' : ∀ b, Arrow.mk ((τ b).app (a' b) ≫ (J t).map (θ' b).hom) = Arrow.mk (G.map (ht.from b)))
    {𝒱 : Type u₄} [Category.{v₄} 𝒱] (W : 𝒜 t ⥤ 𝒱) (φ : W.obj (a t) ⟶ W.obj (a' t))
    (hinj : ∀ b (e e' : a b ⟶ a' b), W.map ((T b).map e) = W.map ((T b).map e') → e = e')
    (hφ : ∀ b, ∃ e : a b ≅ a' b,
      W.map ((T b).map e.hom) ≫ W.map (θ' b).hom = W.map (θ b).hom ≫ φ) :
    ∃ α : F ≅ G, ∀ b, P.IsHomLift (𝟙 b) (α.hom.app b) := by
  have h {X Y : 𝒳} {x y : 𝒜 t} (s : X ⟶ Y) (z : x ⟶ y)
      (hs : Arrow.mk s = Arrow.mk ((J t).map z)) : P.IsHomLift (𝟙 t) s := by
    cases hs
    exact (hJ t).isHomLift z
  exact exists_iso_of_isTerminal ht hF hG
    {s | ∃ z, W.map z = φ ∧ Arrow.mk s = Arrow.mk ((J t).map z)} (fun s ⟨z, _, hz⟩ => h s z hz)
    fun b => exists_iso_over_object (hJ b) (hJ t) (hτ b) (θ b) (θ' b) W φ (hinj b) (hφ b) (hθ b)
      (hθ' b)

end SatakeTheory
