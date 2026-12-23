import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionFunctor
import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Comparison of the values of two left adjoints

Let a functor `Φ` carry the right adjoint of `L'` to that of `L`.  Then there are morphisms
`L' V ⟶ Φ (L V)`, natural in `V`, such that composition with them and `Φ` is bijective on the
morphisms out of `L V`.  Where the objects are pairs, such a morphism is invertible as soon as it is
on the second factor.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `CategoryTheory.Adjunction.exists_comparison`: the comparison.
* `CategoryTheory.SegalAction.isIso_of_universal`: its invertibility on pairs.
-/

namespace CategoryTheory

/-- **Left adjoints whose right adjoints correspond** have universal comparison morphisms. -/
theorem Adjunction.exists_comparison {C A B : Type*} [Category* C] [Category* A] [Category* B]
    {L : C ⥤ A} {R : A ⥤ C} (adj : L ⊣ R) {L' : C ⥤ B} {R' : B ⥤ C} (adj' : L' ⊣ R') {Φ : A ⥤ B}
    (κ : Φ ⋙ R' ≅ R) : ∃ w : L' ⟶ L ⋙ Φ, (∀ V, w.app V =
      L'.map (adj.unit.app V ≫ κ.inv.app (L.obj V)) ≫ adj'.counit.app (Φ.obj (L.obj V))) ∧
      ∀ V z, Function.Bijective fun g : L.obj V ⟶ z => w.app V ≫ Φ.map g := by
  refine ⟨{ app := fun V => L'.map (adj.unit.app V ≫ κ.inv.app (L.obj V)) ≫
              adj'.counit.app (Φ.obj (L.obj V))
            naturality := fun V W f => ?_ }, fun V => rfl, fun V z => ?_⟩
  · have h := κ.inv.naturality (L.map f)
    have h' := adj'.counit.naturality (Φ.map (L.map f))
    have h'' := adj.unit.naturality f
    dsimp at h h' h'' ⊢
    rw [Category.assoc, ← h', ← L'.map_comp_assoc, ← L'.map_comp_assoc, Category.assoc, ← h,
      reassoc_of% h'']
  · have h : (fun g : L.obj V ⟶ z =>
        (L'.map (adj.unit.app V ≫ κ.inv.app (L.obj V)) ≫ adj'.counit.app _) ≫ Φ.map g) =
        (adj'.homEquiv V (Φ.obj z)).symm ∘ (κ.app z).symm.homToEquiv ∘ adj.homEquiv V z :=
      funext fun g => by
        have h := κ.inv.naturality g
        have h' := adj'.counit.naturality (Φ.map g)
        dsimp at h h'
        rw [Category.assoc, ← h', ← L'.map_comp_assoc, Category.assoc, ← h]
        simp only [Function.comp_apply, adj'.homEquiv_counit, adj.homEquiv_unit,
          Iso.homToEquiv_apply, Category.assoc, Iso.symm_hom, Iso.app_inv, Functor.comp_obj]
    exact h ▸ (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

open CategoryTheory.IsHomLift in
/-- The comparison lies over identities when units, counits and the correspondence do. -/
theorem Adjunction.isHomLift_comparison {C A B D : Type*} [Category* C] [Category* A] [Category* B]
    [Category* D] {L : C ⥤ A} {R : A ⥤ C} (adj : L ⊣ R) {L' : C ⥤ B} {R' : B ⥤ C} (adj' : L' ⊣ R')
    {Φ : A ⥤ B} (κ : Φ ⋙ R' ≅ R) {p : C ⥤ D} {q : B ⥤ D} (hL : L' ⋙ q = p) {V : C} {d₁ d₂ d₃ : D}
    (h₁ : p.IsHomLift (𝟙 d₁) (adj.unit.app V)) (h₂ : p.IsHomLift (𝟙 d₂) (κ.hom.app (L.obj V)))
    (h₃ : q.IsHomLift (𝟙 d₃) (adj'.counit.app (Φ.obj (L.obj V)))) :
    q.IsHomLift (𝟙 d₁) (L'.map (adj.unit.app V ≫ κ.inv.app (L.obj V)) ≫
      adj'.counit.app (Φ.obj (L.obj V))) := by
  subst hL
  have : (L' ⋙ q).IsHomLift (𝟙 d₂) (κ.app (L.obj V)).hom := h₂
  have : (L' ⋙ q).IsHomLift (𝟙 d₂) (κ.inv.app (L.obj V)) :=
    lift_id_inv (L' ⋙ q) d₂ (κ.app (L.obj V))
  have : (L' ⋙ q).IsHomLift (𝟙 d₁) (adj.unit.app V ≫ κ.inv.app (L.obj V)) :=
    comp_lift_id_right' (L' ⋙ q) (𝟙 d₁) (adj.unit.app V) d₂ (κ.inv.app (L.obj V))
  have := SegalAction.isHomLift_map (q := q) (r := L') (𝟙 d₁)
    (adj.unit.app V ≫ κ.inv.app (L.obj V))
  exact comp_lift_id_right' q _ _ d₃ _

open CategoryTheory.Functor Category in
/-- Strongly cocartesian arrows over the same arrow: a comparison of their ends is invertible if
that of their sources is. -/
theorem isIso_of_isStronglyCocartesian {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮}
    {R S : 𝒮} {f : R ⟶ S} {a b a' b' : 𝒳} {φ : a ⟶ b} {φ' : a' ⟶ b'}
    (hφ : p.IsStronglyCocartesian f φ) (hφ' : p.IsStronglyCocartesian f φ') {u : a ⟶ a'}
    (hu : IsIso u) (hu₀ : p.IsHomLift (𝟙 R) u) {v : b ⟶ b'} (hv : p.IsHomLift (𝟙 S) v)
    (h : φ ≫ v = u ≫ φ') : IsIso v := by
  have := IsStronglyCocartesian.of_isIso p (𝟙 R) u
  have : p.IsStronglyCocartesian (f ≫ 𝟙 S) (φ ≫ v) := by
    rw [h, comp_id, ← id_comp f]
    infer_instance
  have := IsStronglyCocartesian.of_comp p (f := f) (g := 𝟙 S) (φ := φ) (ψ := v)
  exact IsStronglyCocartesian.isIso_of_base_isIso p (𝟙 S) v

/-- What lies over an identity after a morphism over one does so too. -/
theorem Functor.IsHomLift.of_comp_left {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮} {R : 𝒮}
    {a b c : 𝒳} {f : a ⟶ b} {g : b ⟶ c} (hf : p.IsHomLift (𝟙 R) f)
    (h : p.IsHomLift (𝟙 R) (f ≫ g)) : p.IsHomLift (𝟙 R) g := by
  refine IsHomLift.of_fac' p _ _ (IsHomLift.codomain_eq p (𝟙 R) f)
    (IsHomLift.codomain_eq p (𝟙 R) (f ≫ g)) ?_
  have h₁ := IsHomLift.fac' p (𝟙 R) f
  have h₂ := IsHomLift.fac' p (𝟙 R) (f ≫ g)
  rw [p.map_comp, h₁] at h₂
  simp only [Category.id_comp, eqToHom_trans] at h₂ ⊢
  rw [← cancel_epi (eqToHom ((IsHomLift.domain_eq p (𝟙 R) f).trans
    (IsHomLift.codomain_eq p (𝟙 R) f).symm)), h₂, eqToHom_trans]

open CategoryTheory.IsHomLift in
/-- **Universal morphisms in fibres**: one over an identity of the base restricts to the fibres, and
is invertible if it is there. -/
theorem Functor.IsFibreModel.exists_universal {𝒳 𝒴 𝒮 A B : Type*} [Category* 𝒳] [Category* 𝒴]
    [Category* 𝒮] [Category* A] [Category* B] {π : 𝒳 ⥤ 𝒮} {π' : 𝒴 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳}
    {ι' : B ⥤ 𝒴} (hι : π.IsFibreModel R ι) (hι' : π'.IsFibreModel R ι') {Φ : 𝒳 ⥤ 𝒴}
    (hΦ : Φ ⋙ π' = π) {F : A ⥤ B} (hF : F ⋙ ι' = ι ⋙ Φ) {a : A} {b : B}
    {w : ι'.obj b ⟶ Φ.obj (ι.obj a)} (hw₀ : π'.IsHomLift (𝟙 R) w)
    (hw : ∀ z, Function.Bijective fun g : ι.obj a ⟶ z => w ≫ Φ.map g) :
    ∃ m : b ⟶ F.obj a, (∀ z, Function.Bijective fun g : a ⟶ z => m ≫ F.map g) ∧
      (IsIso m ↔ IsIso w) := by
  subst hΦ
  let e := eqToIso hF
  have he (a : A) : π'.IsHomLift (𝟙 R) (e.hom.app a) := by
    have := hι'.isHomLift (𝟙 (F.obj a))
    rw [eqToIso.hom, eqToHom_app]
    exact eqToHom_domain_lift_id _ (domain_eq π' (𝟙 R) (ι'.map (𝟙 (F.obj a))))
  have he' (a : A) : π'.IsHomLift (𝟙 R) (e.inv.app a) := by
    have : π'.IsHomLift (𝟙 R) (e.app a).hom := he a
    exact lift_id_inv π' R (e.app a)
  have h₀ := he' a
  obtain ⟨m, hm⟩ := hι'.exists_map_eq (w ≫ e.inv.app a) inferInstance
  have hmw : ι'.map m ≫ e.hom.app a = w := by simp [hm]
  refine ⟨m, fun z => ⟨fun g g' h => hι.map_injective ((hw _).1 ?_), fun h => ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · have h₁ := e.hom.naturality g
    have h₂ := e.hom.naturality g'
    dsimp at h h₁ h₂ ⊢
    rw [← hmw, Category.assoc, Category.assoc, ← h₁, ← h₂, ← Category.assoc, ← Category.assoc,
      ← ι'.map_comp, ← ι'.map_comp, h]
  · obtain ⟨g, hg⟩ := (hw (ι.obj z)).2 (ι'.map h ≫ e.hom.app z)
    dsimp only at hg
    have h₁ := hι'.isHomLift h
    have h₂ := he z
    have h₃ : π'.IsHomLift (𝟙 R) (Φ.map g) := hw₀.of_comp_left (hg ▸ inferInstance)
    obtain ⟨g', rfl⟩ := hι.exists_map_eq g (SegalAction.isHomLift_of_map (q := π') (r := Φ) _ _)
    refine ⟨g', hι'.map_injective ?_⟩
    have h₄ := e.hom.naturality g'
    dsimp at h₄
    rw [← cancel_mono (e.hom.app z), ι'.map_comp, Category.assoc, h₄, ← Category.assoc, hmw, hg]
  · rw [← hmw]
    infer_instance
  · have h₁ : IsIso (ι'.map m) := hm ▸ inferInstance
    have h₂ := hι'.isHomLift m
    obtain ⟨m', hm'⟩ := hι'.exists_map_eq (CategoryTheory.inv (ι'.map m)) inferInstance
    exact ⟨m', hι'.map_injective (by rw [ι'.map_comp, hm', IsIso.hom_inv_id, ι'.map_id]),
      hι'.map_injective (by rw [ι'.map_comp, hm', IsIso.inv_hom_id, ι'.map_id])⟩

/-- **A universal morphism to an object isomorphic to its source** is invertible if the
endomorphisms of the source commute. -/
theorem Functor.isIso_of_universal_of_comm {A B : Type*} [Category* A] [Category* B] {Φ : A ⥤ B}
    {a : A} {b : B} {w : b ⟶ Φ.obj a} (hw : Function.Surjective fun g : a ⟶ a => w ≫ Φ.map g)
    (i : Φ.obj a ≅ b) (hb : ∀ f g : b ⟶ b, f ≫ g = g ≫ f) : IsIso w := by
  obtain ⟨g, hg⟩ := hw i.inv
  dsimp only at hg
  have h₁ : (w ≫ i.hom) ≫ i.inv ≫ Φ.map g ≫ i.hom = 𝟙 b := by simp [reassoc_of% hg]
  have h₂ := (hb _ _).trans h₁
  have : IsIso (w ≫ i.hom) := ⟨_, h₁, h₂⟩
  exact IsIso.of_isIso_comp_right w i.hom

namespace SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 𝒜 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒴] {q : 𝒜 ⥤ 𝒟}
  {r : 𝒳 ⥤ 𝒜} {r' : 𝒴 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- An arrow between pairs is invertible if its two components are. -/
theorem isIso_of_components (hr : IsTensored q r o T) {d : 𝒟} {t : d ⟶ o} (ht : T t) {x y m : 𝒳}
    {ξ : x ⟶ m} {η : y ⟶ m} (hξ : (r ⋙ q).IsStronglyCocartesian t ξ)
    (hη : (r ⋙ q).IsStronglyCocartesian t η) {g : x ⟶ y} (hg₀ : (r ⋙ q).IsHomLift (𝟙 d) g)
    (hg : g ≫ η = ξ) (hr' : IsIso (r.map g)) : IsIso g := by
  have hg' : q.IsHomLift (𝟙 d) (r.map g) := isHomLift_map _ _
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := hr.existsUnique_lift t ht ξ hξ (𝟙 d) (inv (r.map g)) η inferInstance
    (by rw [id_comp]; infer_instance)
  refine ⟨k, ?_, ?_⟩
  · refine (hr.existsUnique_lift t ht ξ hξ (𝟙 d) (𝟙 _) ξ (IsHomLift.id (domain_eq (r ⋙ q) t ξ))
      (by rw [id_comp]; infer_instance)).unique ⟨?_, ?_⟩ ⟨r.map_id _, id_comp _⟩
    · rw [r.map_comp, hk, IsIso.hom_inv_id]
    · rw [assoc, hk', hg]
  · refine (hr.existsUnique_lift t ht η hη (𝟙 d) (𝟙 _) η (IsHomLift.id (domain_eq (r ⋙ q) t η))
      (by rw [id_comp]; infer_instance)).unique ⟨?_, ?_⟩ ⟨r.map_id _, id_comp _⟩
    · rw [r.map_comp, hk, IsIso.inv_hom_id]
    · rw [assoc, hg, hk']

/-- **A universal morphism between pairs** is invertible if it is on the second factor. -/
theorem isIso_of_universal (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)
    (F : LinearHom q r r') {d : 𝒟} {t : d ⟶ o} (ht : T t) {l l₁ : 𝒳} {b b₁ : 𝒴} {φ : l ⟶ l₁}
    (hφ : (r ⋙ q).IsStronglyCocartesian t φ) {ψ : b ⟶ b₁}
    (hψ : (r' ⋙ q).IsStronglyCocartesian t ψ) {w : b ⟶ F.toFunctor.obj l}
    (hw₀ : (r' ⋙ q).IsHomLift (𝟙 d) w)
    (hw : ∀ z, Function.Bijective fun g : l ⟶ z => w ≫ F.toFunctor.map g)
    {w₁ : b₁ ⟶ F.toFunctor.obj l₁} (hw₁ : IsIso w₁) (hw₁' : (r' ⋙ q).IsHomLift (𝟙 o) w₁)
    (h : ψ ≫ w₁ = w ≫ F.toFunctor.map φ) : IsIso w := by
  have hl : (r ⋙ q).obj l = d := domain_eq (r ⋙ q) t φ
  have hb : (r' ⋙ q).obj b = d := domain_eq (r' ⋙ q) t ψ
  have hFφ := F.map_cocartesian t φ hφ
  -- the pair of the colours of `b` and of the second factor of `l`
  obtain ⟨y, η, i, hη, hi⟩ : ∃ (y : 𝒳) (η : y ⟶ l₁) (i : r.obj y ≅ r'.obj b),
      (r ⋙ q).IsStronglyCocartesian t η ∧ q.IsHomLift (𝟙 d) i.hom :=
    hr.exists_pair t ht (r'.obj b) hb (Fiber.mk (codomain_eq (r ⋙ q) t φ))
  have hy : (r ⋙ q).obj y = d := domain_eq (r ⋙ q) t η
  have hFη := F.map_cocartesian t η hη
  have hFy := F.isHomLift_app y hy
  have hFl := F.isHomLift_app l hl
  have hψ₁ : (r' ⋙ q).IsStronglyCocartesian t (ψ ≫ w₁) := by
    have := IsStronglyCocartesian.of_isIso (r' ⋙ q) (𝟙 o) w₁
    rw [← comp_id t]
    infer_instance
  -- it receives an isomorphism from `b`
  have hiy : q.IsHomLift (𝟙 d) (i.inv ≫ F.overIso.inv.app y) := by
    have h₁ : q.IsHomLift (𝟙 d) i.inv := lift_id_inv q d i
    have : q.IsHomLift (𝟙 d) (F.overIso.app y).hom := hFy
    have h₂ : q.IsHomLift (𝟙 d) (F.overIso.app y).inv := lift_id_inv q d (F.overIso.app y)
    exact comp_lift_id_right q (𝟙 d) i.inv (F.overIso.app y).inv
  obtain ⟨g₀, ⟨hg₁, hg₂⟩, -⟩ := hr'.existsUnique_lift t ht (F.toFunctor.map η) hFη (𝟙 d)
    (i.inv ≫ F.overIso.inv.app y) (ψ ≫ w₁) hiy (by rw [id_comp]; infer_instance)
  have hg₀ : (r' ⋙ q).IsHomLift (𝟙 d) g₀ := by
    have : q.IsHomLift (𝟙 d) (r'.map g₀) := hg₁ ▸ hiy
    exact isHomLift_of_map _ _
  have hg : IsIso g₀ := isIso_of_components hr' ht hψ₁ hFη hg₀ hg₂ (by rw [hg₁]; infer_instance)
  obtain ⟨u, hu⟩ := (hw y).2 g₀
  dsimp only at hu
  have huη : u ≫ η = φ := (hw l₁).1 (by
    dsimp only
    rw [F.toFunctor.map_comp, reassoc_of% hu, hg₂, h])
  -- and an arrow back to `l`
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := hr.existsUnique_lift t ht φ hφ (𝟙 d)
    (i.hom ≫ r'.map w ≫ F.overIso.hom.app l) η
    (have := isHomLift_map (q := q) (r := r') (𝟙 d) w; inferInstance)
    (by rw [id_comp]; infer_instance)
  have hv : g₀ ≫ F.toFunctor.map v = w := by
    refine (hr'.existsUnique_lift t ht (F.toFunctor.map φ) hFφ (𝟙 d) (r'.map w) (ψ ≫ w₁)
      (isHomLift_map _ _) (by rw [id_comp]; infer_instance)).unique ⟨?_, ?_⟩ ⟨rfl, h.symm⟩
    · have h := F.map_eq v
      rw [← cancel_mono (F.overIso.hom.app l), r'.map_comp, assoc, h, hv₁, hg₁]
      simp
    · rw [assoc, ← F.toFunctor.map_comp, hv₂, hg₂]
  have huv : u ≫ v = 𝟙 l := (hw l).1 (by
    dsimp only
    rw [F.toFunctor.map_comp, reassoc_of% hu, hv, F.toFunctor.map_id, comp_id])
  refine ⟨F.toFunctor.map u ≫ inv g₀, ?_, ?_⟩
  · rw [← assoc, hu, IsIso.hom_inv_id]
  · rw [← hv, assoc, IsIso.inv_hom_id_assoc, ← F.toFunctor.map_comp, huv, F.toFunctor.map_id]

end SegalAction

end CategoryTheory
