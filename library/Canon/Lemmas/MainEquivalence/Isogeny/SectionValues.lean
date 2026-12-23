import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Values that depend on sections alone

Let `e : L ⥤ C` be a functor on sheaves and `o` the direct images from a space `Z`.  The maps from
an object `V` to the values `e (o A)` may depend on the sections `Γ A` alone.  Then they can be
lifted with the sections, and they are told apart by what tells the sections apart.

In a square of spaces with base change, let this be so on both sides, for functors `e` and `e'` and
an arrow `s` from one to the other that is universal.  Then the maps to the direct image of a point,
followed by `s`, can be told apart at one point over it.

## Main results

* `SatakeTheory.MainEquivalence.surjective_comp_map_of_sections`
* `SatakeTheory.MainEquivalence.comp_map_eq_of_sections`
* `SatakeTheory.MainEquivalence.comp_app_eq_of_square`
-/

open CategoryTheory Limits SatakeTheory.CoarseFunctor Opposite

namespace SatakeTheory.MainEquivalence

section

variable {Z L P C : Type*} [Category* Z] [Category* L] [Category* P] [Category* C] {q : P ⥤ Z}
  {Γ : Z ⥤ P} {o : Z ⥤ L} {e : L ⥤ C} {V : C} {Φ}

/-- Naturality, on elements. -/
theorem hom_app_comp_map (α : o ⋙ e ⋙ coyoneda.obj (op V) ≅ Γ ⋙ Φ) {A B : Z} (f : A ⟶ B)
    (y : V ⟶ e.obj (o.obj A)) :
    α.hom.app B (y ≫ e.map (o.map f)) = Φ.map (Γ.map f) (α.hom.app A y) :=
  ConcreteCategory.congr_hom (α.hom.naturality f) y

/-- Values that depend on sections alone can be lifted with the sections. -/
theorem surjective_comp_map_of_sections (adj : q ⊣ Γ)
    (α : o ⋙ e ⋙ coyoneda.obj (op V) ≅ Γ ⋙ Φ) {A B : Z} {u : A ⟶ B} {z : q.obj (Γ.obj B) ⟶ A}
    (hz : z ≫ u = adj.counit.app B) :
    Function.Surjective fun x : V ⟶ e.obj (o.obj A) => x ≫ e.map (o.map u) := fun x => by
  have h : adj.homEquiv _ _ z ≫ Γ.map u = 𝟙 _ := by
    rw [← adj.homEquiv_naturality_right, hz, adj.homEquiv_unit, adj.right_triangle_components]
  obtain ⟨y, hy⟩ := ((α.app A).toEquiv.surjective (Φ.map (adj.homEquiv _ _ z) (α.hom.app B x)))
  refine ⟨y, (α.app B).toEquiv.injective ?_⟩
  change α.hom.app B (y ≫ e.map (o.map u)) = α.hom.app B x
  change α.hom.app A y = _ at hy
  rw [hom_app_comp_map, hy, ← ConcreteCategory.comp_apply, ← Φ.map_comp, h]
  simp

/-- Values that depend on sections alone see no more than the sections. -/
theorem comp_map_eq_of_sections [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
    [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] (adj : q ⊣ Γ)
    (α : o ⋙ e ⋙ coyoneda.obj (op V) ≅ Γ ⋙ Φ) {A B B' : Z} {m : A ⟶ B} {n : A ⟶ B'}
    (h : ∀ K (x x' : q.obj K ⟶ A), x ≫ m = x' ≫ m → x ≫ n = x' ≫ n) {y y' : V ⟶ e.obj (o.obj A)}
    (hy : y ≫ e.map (o.map m) = y' ≫ e.map (o.map m)) :
    y ≫ e.map (o.map n) = y' ≫ e.map (o.map n) := by
  obtain ⟨K, i, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle₁ (Γ.map m)
  have hi : i ≫ Γ.map m = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨c, hc⟩ : ∃ c, Γ.map n = Γ.map m ≫ c :=
    Pretriangulated.Triangle.yoneda_exact₂ _ hT (Γ.map n) (by
      have h₁ := h K ((adj.homEquiv _ _).symm i) ((adj.homEquiv _ _).symm 0) (by
        rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, hi,
          zero_comp])
      rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
        zero_comp] at h₁
      exact (adj.homEquiv _ _).symm.injective h₁)
  refine (α.app B').toEquiv.injective ?_
  change α.hom.app B' _ = α.hom.app B' _
  rw [hom_app_comp_map, hom_app_comp_map, hc, Φ.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ← hom_app_comp_map, ← hom_app_comp_map, hy]

end

section

variable {Z L : Type*} [Category* Z] [Category* L] {b : L ⥤ Z} {b₁ : Z ⥤ L}

/-- Couniversal arrows are counits. -/
theorem isIso_homEquiv_of_couniversal (adj : b ⊣ b₁) {N : L} {B : Z} {β : b.obj N ⟶ B}
    (hβ : ∀ V, Function.Bijective fun φ : V ⟶ N => b.map φ ≫ β) : IsIso (adj.homEquiv N B β) :=
  isIso_of_yoneda_map_bijective _ fun V => by
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
      ((adj.homEquiv V B).bijective.comp (hβ V))
    exact adj.homEquiv_naturality_left φ β

end

section

variable {Z S L L' P C C' : Type*} [Category* Z] [Category* S] [Category* L] [Category* L']
  [Category* P] [Category* C] [Category* C'] {r : L ⥤ L'} {b : L ⥤ Z} {b₁ : Z ⥤ L} {f : L' ⥤ S}
  {f₁ : S ⥤ L'} {g : Z ⥤ S} {q : P ⥤ Z} {Γ : Z ⥤ P} {Γ' : S ⥤ P} {J : S ⥤ P} {J₁ : P ⥤ S}
  {p₁ : P ⥤ Z} {F : L' ⥤ P} {e : L ⥤ C} {e' : L' ⥤ C'} {f₂ : C' ⥤ C}

/-- **Maps to the direct image of a point are told apart at one point over it**, after a universal
arrow `s`, if the values of `e` and `e'` depend on sections alone. -/
theorem comp_app_eq_of_square [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
    [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] (adjb : b ⊣ b₁) (adjf : f ⊣ f₁)
    {θ : b ⋙ g ≅ r ⋙ f} (hθ : ∀ V, KeepsCounits θ V) (adjq : q ⊣ Γ) (adjq' : q ⋙ g ⊣ Γ')
    (adjJ : J ⊣ J₁) (adjp : g ⋙ J ⊣ p₁) (i : f ⋙ J ≅ F) (j : q ⋙ g ⋙ J ≅ 𝟭 P) {O : P}
    (hS : ∀ K, Function.Surjective fun x : q.obj K ⟶ q.obj O => g.map x)
    (s : e ⟶ r ⋙ e' ⋙ f₂) (hs : ∀ E, f₂.IsUniversalArrowTo (s.app E)) {A : L} {Φ Φ'}
    (α : b₁ ⋙ e ⋙ coyoneda.obj (op (e.obj A)) ≅ Γ ⋙ Φ)
    (α' : f₁ ⋙ e' ⋙ coyoneda.obj (op (e'.obj (r.obj A))) ≅ Γ' ⋙ Φ')
    {W : L'} {w : F.obj W ⟶ O} (hW : ∀ V, Function.Bijective fun φ : V ⟶ W => F.map φ ≫ w)
    {N : L} {v : r.obj N ⟶ W} (hN : ∀ V, Function.Bijective fun φ : V ⟶ N => r.map φ ≫ v)
    {x x' : e.obj A ⟶ e.obj N}
    (hx : x ≫ s.app N ≫ f₂.map (e'.map v) = x' ≫ s.app N ≫ f₂.map (e'.map v)) :
    x ≫ s.app N = x' ≫ s.app N := by
  obtain ⟨δ, ε, hδ⟩ : ∃ (δ : Z) (ε : J.obj (g.obj δ) ⟶ O), ∀ V,
      Function.Bijective fun φ : V ⟶ δ => J.map (g.map φ) ≫ ε :=
    ⟨p₁.obj O, adjp.counit.app O, fun V => (adjp.homEquiv V O).symm.bijective⟩
  have hs' {V V' : L} (f : V ⟶ V') : e.map f ≫ s.app V' = s.app V ≫ f₂.map (e'.map (r.map f)) :=
    s.naturality f
  have hi {V V' : L'} (f' : V ⟶ V') : J.map (f.map f') ≫ i.hom.app V' = i.hom.app V ≫ F.map f' :=
    i.hom.naturality f'
  let j' (V : P) : J.obj (g.obj (q.obj V)) ≅ V := j.app V
  have hj {V V' : P} (f : V ⟶ V') : J.map (g.map (q.map f)) ≫ (j' V').hom = (j' V).hom ≫ f :=
    j.hom.naturality f
  have hθ' {V V' : L} (f' : V ⟶ V') :
      g.map (b.map f') ≫ θ.hom.app V' = θ.hom.app V ≫ f.map (r.map f') := θ.hom.naturality f'
  -- `N` is the direct image of `δ`
  obtain ⟨β, hβ⟩ := (hδ (b.obj N)).2
    (J.map (θ.hom.app N) ≫ i.hom.app (r.obj N) ≫ F.map v ≫ w)
  dsimp only at hβ
  have hβ' : ∀ V, Function.Bijective fun φ : V ⟶ N => b.map φ ≫ β := fun V => by
    refine ((hδ (b.obj V)).of_comp_iff' _).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
      ((J.mapIso (θ.app V) ≪≫ i.app _).homFromEquiv.symm.bijective.comp
        ((hW (r.obj V)).comp (hN V)))
    have h₁ := J.congr_map (hθ' φ)
    simp only [J.map_comp] at h₁
    simp [hβ, reassoc_of% h₁, reassoc_of% hi]
  have hn := isIso_homEquiv_of_couniversal adjb hβ'
  have hn' : b.map (adjb.homEquiv N δ β) ≫ adjb.counit.app δ = β := by
    simp [Adjunction.homEquiv_unit]
  generalize adjb.homEquiv N δ β = n at hn hn'
  -- the section over the point
  obtain ⟨u, hu⟩ := (hδ (q.obj O)).2 (j' O).hom
  dsimp only at hu
  have hz : q.map ((j' _).inv ≫ J.map (g.map (adjq.counit.app δ)) ≫ ε) ≫ u = adjq.counit.app δ :=
    (hδ _).1 (by simp [hu, reassoc_of% hj, hj])
  have hl := surjective_comp_map_of_sections adjq α hz
  obtain ⟨x₀, hx₀⟩ := hl (x ≫ e.map n)
  obtain ⟨x₁, hx₁⟩ := hl (x' ≫ e.map n)
  dsimp only at hx₀ hx₁
  let u' : b₁.obj (q.obj O) ⟶ N := b₁.map u ≫ inv n
  replace hx₀ : x = x₀ ≫ e.map u' := by simp [u', reassoc_of% hx₀]
  replace hx₁ : x' = x₁ ≫ e.map u' := by simp [u', reassoc_of% hx₁]
  have hu' : b.map u' ≫ β = adjb.counit.app (q.obj O) ≫ u := by
    rw [← hn', ← b.map_comp_assoc]
    simp [u']
  -- the maps over `C'`
  obtain ⟨y₀, hy₀⟩ := (hs A _).2 (x₀ ≫ s.app _)
  obtain ⟨y₁, hy₁⟩ := (hs A _).2 (x₁ ≫ s.app _)
  dsimp only at hy₀ hy₁
  have hy : y₀ ≫ e'.map (r.map u' ≫ v) = y₁ ≫ e'.map (r.map u' ≫ v) := (hs A _).1 (by
    dsimp only
    simp only [Functor.map_comp, reassoc_of% hy₀, reassoc_of% hy₁]
    rw [← reassoc_of% hs', ← reassoc_of% hx₀, hx, hx₁]
    simp [reassoc_of% hs'])
  have hθ₁ {V V' : L} (f' : V ⟶ V') :
      f.map (r.map f') ≫ θ.inv.app V' = θ.inv.app V ≫ g.map (b.map f') := θ.inv.naturality f'
  let γ : f.obj (r.obj (b₁.obj (q.obj O))) ⟶ g.obj (q.obj O) :=
    θ.inv.app _ ≫ g.map (adjb.counit.app (q.obj O))
  have hN' := isIso_homEquiv_of_couniversal adjf (hθ δ β hβ')
  have h₁ : r.map u' ≫ adjf.homEquiv _ _ (θ.inv.app N ≫ g.map β) =
      adjf.homEquiv _ _ γ ≫ f₁.map (g.map u) := by
    rw [← adjf.homEquiv_naturality_left, ← adjf.homEquiv_naturality_right, reassoc_of% hθ₁,
      ← g.map_comp, hu']
    simp [γ]
  have h₂ : (r.map u' ≫ v) ≫ adjf.homEquiv _ _ (adjJ.homEquiv _ _ (i.hom.app W ≫ w)) =
      adjf.homEquiv _ _ γ ≫ f₁.map (adjJ.homEquiv _ _ (j' O).hom) := by
    rw [← adjf.homEquiv_naturality_left, ← adjf.homEquiv_naturality_right,
      ← adjJ.homEquiv_naturality_left, ← adjJ.homEquiv_naturality_left]
    have h₃ := J.congr_map (hθ₁ u')
    simp only [J.map_comp] at h₃
    have h₄ : J.map (f.map v) ≫ i.hom.app W ≫ w = J.map (θ.inv.app N) ≫ J.map (g.map β) ≫ ε := by
      rw [hβ, ← J.map_comp_assoc]
      simp [reassoc_of% hi]
    have h₅ := (J.congr_map (g.congr_map hu')) =≫ ε
    simp only [Functor.map_comp, Category.assoc, hu] at h₅
    simp [h₄, reassoc_of% h₃, h₅, γ]
  have key := comp_map_eq_of_sections adjq' α' (n := g.map u) (m := adjJ.homEquiv _ _ (j' O).hom)
    (y := y₀ ≫ e'.map (adjf.homEquiv _ _ γ)) (y' := y₁ ≫ e'.map (adjf.homEquiv _ _ γ))
    (fun K t t' ht => ?_) ?_
  · simp only [Category.assoc, ← e'.map_comp] at key
    rw [← h₁, e'.map_comp, ← Category.assoc, ← Category.assoc, cancel_mono] at key
    rw [hx₀, hx₁, Category.assoc, Category.assoc, hs', ← reassoc_of% hy₀, ← reassoc_of% hy₁,
      ← f₂.map_comp, ← f₂.map_comp, key]
  · obtain ⟨t, rfl⟩ := hS K t
    obtain ⟨t', rfl⟩ := hS K t'
    dsimp only at ht ⊢
    rw [← adjJ.homEquiv_naturality_left, ← adjJ.homEquiv_naturality_left] at ht
    rw [← g.map_comp, ← g.map_comp, (hδ _).1 (a₁ := t ≫ u) (a₂ := t' ≫ u)]
    simpa [hu] using (adjJ.homEquiv _ _).injective ht
  · simp only [Category.assoc, ← e'.map_comp, ← h₂]
    simpa using hy =≫ e'.map _

end

end SatakeTheory.MainEquivalence
