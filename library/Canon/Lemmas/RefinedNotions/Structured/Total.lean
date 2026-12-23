import Canon.Geometry.Manifold.Bordism.Structured
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Maps of `F`-structures in the total category of `F`

A map of `F`-structures is an isomorphism over a neighbourhood. In the total category `∫ᶜ F` of
manifolds with `F`-structure it is a pair of morphisms out of that neighbourhood, and equations
between composites of maps of `F`-structures become equations of morphisms.

## Main definitions

* `RefinedNotions.Structured.Carries`: a map of `F`-structures carries one morphism to another.
* `RefinedNotions.Structured.IsNear`: a morphism is the inclusion of a neighbourhood.

## Main results

* `RefinedNotions.Structured.factors_iff`, `RefinedNotions.Structured.agreeOn_iff`: composites of maps of
  `F`-structures, read in the total category.
-/

open CategoryTheory Set Topology Opposite SmoothManifoldCat SmoothManifoldCat.CoorientedHalation
open Pseudofunctor.CoGrothendieck

universe v u

noncomputable section

namespace RefinedNotions.Structured

variable {d : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}}

section Lift

variable {P X Y : ∫ᶜ F}

/-- The morphism over `k` whose composite with `f` is `p`. -/
def lift (f : X ⟶ Y) [IsIso f.fiber] (p : P ⟶ Y) (k : P.base ⟶ X.base) (hk : k ≫ f.base = p.base) :
    P ⟶ X where
  base := k
  fiber := p.fiber ≫ eqToHom (by rw [← hk]; rfl) ≫
    ((Cat.Hom.toNatIso (F.mapComp f.base.op.toLoc k.op.toLoc)).app Y.fiber).hom ≫
      inv ((F.map k.op.toLoc).toFunctor.map f.fiber)

private theorem comp_inv_comp {C : Type*} [Category C] {A B D E : C} (x : A ⟶ B) (i : B ≅ D)
    (g : E ⟶ D) [IsIso g] : (x ≫ 𝟙 B ≫ i.hom ≫ inv g) ≫ g ≫ i.inv = x ≫ 𝟙 B := by
  simp

theorem lift_comp (f : X ⟶ Y) [IsIso f.fiber] (p : P ⟶ Y) (k : P.base ⟶ X.base)
    (hk : k ≫ f.base = p.base) : lift f p k hk ≫ f = p := by
  obtain ⟨b, x⟩ := p
  obtain rfl : k ≫ f.base = b := hk
  exact Hom.ext _ _ rfl (comp_inv_comp x
    ((Cat.Hom.toNatIso (F.mapComp f.base.op.toLoc k.op.toLoc)).app Y.fiber)
    ((F.map k.op.toLoc).toFunctor.map f.fiber))

private theorem eq_of_comp_eq {C : Type*} [Category C] {A B D E : C} {x y : A ⟶ E} (i : B ≅ D)
    (g : E ⟶ D) [IsIso g] (h : x ≫ g ≫ i.inv = (y ≫ g ≫ i.inv) ≫ 𝟙 B) : x = y := by
  rw [Category.comp_id] at h
  exact (cancel_mono (g ≫ i.inv)).1 h

instance {M N : ManifoldWithInclusions.{0} d} (f : M ⟶ N) : Mono f where
  right_cancellation _ _ h := ManifoldWithInclusions.Hom.ext <| funext fun x =>
    (ManifoldWithInclusions.Hom.isOpenEmbedding f).injective
      (congrFun (congrArg ManifoldWithInclusions.Hom.toFun h) x)

/-- A morphism which is an isomorphism of `F`-structures can be cancelled. -/
instance (f : X ⟶ Y) [IsIso f.fiber] : Mono f where
  right_cancellation := by
    rintro P ⟨k, x⟩ ⟨k', y⟩ h
    obtain rfl : k = k' := (cancel_mono f.base).1 (congrArg Hom.base h)
    obtain rfl : x = y := eq_of_comp_eq
      ((Cat.Hom.toNatIso (F.mapComp f.base.op.toLoc k.op.toLoc)).app Y.fiber)
      ((F.map k.op.toLoc).toFunctor.map f.fiber) (Hom.congr h)
    rfl

end Lift

variable {X₀ X₁ X₂ X₃ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {h₃ : X₃.CoorientedHalation d}
  {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {ρ : h₀.FStructure F} {σ : h₁.FStructure F}
  {τ : h₂.FStructure F} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)}
  {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)}

/-- An `F`-structure as an object of the total category. -/
abbrev total (σ : h₁.FStructure F) : ∫ᶜ F := ⟨σ.M, σ.s⟩

/-- The neighbourhood on which a map of `F`-structures is defined. -/
abbrev roof (r : ρ.Restriction σ g) : ∫ᶜ F := ⟨r.U, (F.map r.i.op.toLoc).toFunctor.obj ρ.s⟩

/-- The inclusion of the neighbourhood on which a map of `F`-structures is defined. -/
abbrev left (r : ρ.Restriction σ g) : roof r ⟶ total ρ := ⟨r.i, 𝟙 _⟩

/-- The map of `F`-structures on the neighbourhood on which it is defined. -/
abbrev right (r : ρ.Restriction σ g) : roof r ⟶ total σ := ⟨r.j, r.iso.hom⟩

variable {P Q : ∫ᶜ F}

/-- The map `r` of `F`-structures is defined on the image of `p` and carries `p` to `q`. -/
def Carries (r : ρ.Restriction σ g) (p : P ⟶ total ρ) (q : P ⟶ total σ) : Prop :=
  ∃ m : P ⟶ roof r, m ≫ left r = p ∧ m ≫ right r = q

section Carries

variable {r : ρ.Restriction σ g} {p p' : P ⟶ total ρ} {q q' : P ⟶ total σ}

theorem Carries.comp (h : Carries r p q) (a : Q ⟶ P) : Carries r (a ≫ p) (a ≫ q) := by
  obtain ⟨m, rfl, rfl⟩ := h
  exact ⟨a ≫ m, Category.assoc _ _ _, Category.assoc _ _ _⟩

theorem Carries.eq (h : Carries r p q) (h' : Carries r p q') : q = q' := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨m', hm, rfl⟩ := h'
  rw [(cancel_mono (left r)).1 hm]

theorem Carries.eq_left (h : Carries r p q) (h' : Carries r p' q) : p = p' := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨m', rfl, hm⟩ := h'
  rw [(cancel_mono (right r)).1 hm]

end Carries

private theorem comp_map_comp {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {A E E' : D}
    {X Y : C} (x : A ⟶ G.obj X) (i : E ≅ G.obj X) (f : X ≅ Y) (j : E' ≅ G.obj Y) :
    x ≫ G.map f.hom ≫ j.inv =
      (x ≫ G.map (𝟙 X) ≫ i.inv) ≫ (i ≪≫ G.mapIso f ≪≫ j.symm).hom := by
  simp

/-- The isomorphism of `F`-structures that a map `r` gives on the image of `m`. -/
theorem comp_right_fiber (r : ρ.Restriction σ g) (m : P ⟶ roof r) :
    (m ≫ right r).fiber = (m ≫ left r).fiber ≫ (r.pull m.base).hom := by
  obtain ⟨k, x⟩ := m
  change P.base ⟶ r.U at k
  have hi : F.mapComp' r.i.op.toLoc k.op.toLoc (k ≫ r.i).op.toLoc rfl =
    F.mapComp r.i.op.toLoc k.op.toLoc := F.mapComp'_eq_mapComp _ _
  have hj : F.mapComp' r.j.op.toLoc k.op.toLoc (k ≫ r.j).op.toLoc rfl =
    F.mapComp r.j.op.toLoc k.op.toLoc := F.mapComp'_eq_mapComp _ _
  have h := comp_map_comp (F.map k.op.toLoc).toFunctor x
    ((Cat.Hom.toNatIso (F.mapComp' r.i.op.toLoc k.op.toLoc (k ≫ r.i).op.toLoc rfl)).app ρ.s) r.iso
    ((Cat.Hom.toNatIso (F.mapComp' r.j.op.toLoc k.op.toLoc (k ≫ r.j).op.toLoc rfl)).app σ.s)
  refine Eq.trans ?_ (h.trans (congrArg (fun e => (x ≫ (F.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
    ((Cat.Hom.toNatIso e).app ρ.s).inv) ≫ (r.pull k).hom) hi))
  rw [hj]
  rfl

/-- The isomorphism of `F`-structures that two maps `s` and `r`, one after the other, give. -/
theorem comp_comp_right_fiber {s : ρ.Restriction σ g} {r : σ.Restriction τ g'} {m : P ⟶ roof s}
    {m' : P ⟶ roof r} (h : m' ≫ left r = m ≫ right s) :
    (m' ≫ right r).fiber = (m ≫ left s).fiber ≫
      (s.compOver r m.base m'.base (congrArg Hom.base h).symm).hom := by
  rw [comp_right_fiber r m', Hom.congr h, comp_right_fiber s m, Category.assoc, Category.assoc]
  rfl

/-- The morphism `p` is the inclusion of a neighbourhood of the underlying manifold of `ρ`. -/
structure IsNear (ρ : h₀.FStructure F) (p : P ⟶ total ρ) : Prop where
  isIso : IsIso p.fiber
  range_subset : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun p.base)

private theorem id_comp_comp {C : Type*} [Category C] {A B D E : C} {c : A ⟶ B} {b : B ⟶ E}
    {a : A ⟶ D} {t : D ⟶ E} (h : c ≫ b = a ≫ t) :
    (𝟙 A ≫ a) ≫ t = ((𝟙 A ≫ 𝟙 A) ≫ c) ≫ b := by
  simp [h]

/-- The map `t` of `F`-structures is `r ∘ s` if and only if it carries some neighbourhood to where
`s` and `r`, one after the other, carry it. -/
theorem factors_iff {θ : X₀.M → X₂.M} {g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ θ)}
    {s : ρ.Restriction σ g} {r : σ.Restriction τ g'} {t : ρ.Restriction τ g''} :
    s.Factors r t ↔ ∃ (P : ∫ᶜ F) (p : P ⟶ total ρ) (x : P ⟶ total σ) (q : P ⟶ total τ),
      IsNear ρ p ∧ Carries s p x ∧ Carries r x q ∧ Carries t p q := by
  constructor
  · rintro ⟨U, k₁, k₂, k₃, e, eρ, eτ, hU, h⟩
    let P : ∫ᶜ F := ⟨U, (F.map (k₁ ≫ s.i).op.toLoc).toFunctor.obj ρ.s⟩
    let p : P ⟶ total ρ := ⟨k₁ ≫ s.i, 𝟙 _⟩
    let m := lift (left s) p k₁ rfl
    have hm : m ≫ left s = p := lift_comp (left s) p k₁ rfl
    let m' := lift (left r) (m ≫ right s) k₂ e.symm
    have hm' : m' ≫ left r = m ≫ right s := lift_comp (left r) (m ≫ right s) k₂ e.symm
    let m'' := lift (left t) p k₃ eρ.symm
    have hm'' : m'' ≫ left t = p := lift_comp (left t) p k₃ eρ.symm
    refine ⟨P, p, m ≫ right s, m' ≫ right r, ⟨inferInstanceAs (IsIso (𝟙 _)), hU⟩, ⟨m, hm, rfl⟩,
      ⟨m', hm', rfl⟩, m'', hm'', Hom.ext _ _ eτ.symm ?_⟩
    rw [comp_right_fiber t m'', Hom.congr hm'', comp_comp_right_fiber hm', Hom.congr hm]
    exact id_comp_comp (congrArg Iso.hom h)
  · rintro ⟨P, _, _, _, hp, ⟨m, rfl, rfl⟩, ⟨m', h, rfl⟩, m'', h', h''⟩
    refine ⟨P.base, m.base, m'.base, m''.base, (congrArg Hom.base h).symm,
      (congrArg Hom.base h').symm, (congrArg Hom.base h'').symm, hp.range_subset, Iso.ext ?_⟩
    have := hp.isIso
    have h₁ := Hom.congr h''
    rw [comp_right_fiber t m'', Hom.congr h', comp_comp_right_fiber h, Category.assoc,
      Category.assoc] at h₁
    exact ((cancel_epi _).1 h₁).symm

/-- The composites `r₁ ∘ s₁` and `r₂ ∘ s₂` of maps of `F`-structures agree if and only if they
carry some neighbourhood to the same place. -/
theorem agreeOn_iff {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M}
    {σ₁ : h₁.FStructure F} {σ₂ : h₂.FStructure F} {τ : h₃.FStructure F}
    {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)} {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)}
    {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)} {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)}
    {s₁ : ρ.Restriction σ₁ g₁} {r₁ : σ₁.Restriction τ χ₁} {s₂ : ρ.Restriction σ₂ g₂}
    {r₂ : σ₂.Restriction τ χ₂} : s₁.AgreeOn r₁ s₂ r₂ ↔
      ∃ (P : ∫ᶜ F) (p : P ⟶ total ρ) (x : P ⟶ total σ₁) (y : P ⟶ total σ₂) (q : P ⟶ total τ),
        IsNear ρ p ∧ Carries s₁ p x ∧ Carries r₁ x q ∧ Carries s₂ p y ∧ Carries r₂ y q := by
  constructor
  · rintro ⟨U, k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, hU, h⟩
    let P : ∫ᶜ F := ⟨U, (F.map (k₁ ≫ s₁.i).op.toLoc).toFunctor.obj ρ.s⟩
    let p : P ⟶ total ρ := ⟨k₁ ≫ s₁.i, 𝟙 _⟩
    let m₁ := lift (left s₁) p k₁ rfl
    have hm₁ : m₁ ≫ left s₁ = p := lift_comp (left s₁) p k₁ rfl
    let m₂ := lift (left r₁) (m₁ ≫ right s₁) k₂ e₁.symm
    have hm₂ : m₂ ≫ left r₁ = m₁ ≫ right s₁ := lift_comp (left r₁) (m₁ ≫ right s₁) k₂ e₁.symm
    let m₃ := lift (left s₂) p k₃ eρ.symm
    have hm₃ : m₃ ≫ left s₂ = p := lift_comp (left s₂) p k₃ eρ.symm
    let m₄ := lift (left r₂) (m₃ ≫ right s₂) k₄ e₂.symm
    have hm₄ : m₄ ≫ left r₂ = m₃ ≫ right s₂ := lift_comp (left r₂) (m₃ ≫ right s₂) k₄ e₂.symm
    refine ⟨P, p, m₁ ≫ right s₁, m₃ ≫ right s₂, m₂ ≫ right r₁,
      ⟨inferInstanceAs (IsIso (𝟙 _)), hU⟩, ⟨m₁, hm₁, rfl⟩, ⟨m₂, hm₂, rfl⟩, ⟨m₃, hm₃, rfl⟩,
      m₄, hm₄, Hom.ext _ _ eτ.symm ?_⟩
    rw [comp_comp_right_fiber hm₄, Hom.congr hm₃, comp_comp_right_fiber hm₂, Hom.congr hm₁]
    exact id_comp_comp (congrArg Iso.hom h)
  · rintro ⟨P, _, _, _, _, hp, ⟨m₁, rfl, rfl⟩, ⟨m₂, h₂, rfl⟩, ⟨m₃, h₃, rfl⟩, m₄, h₄, h⟩
    refine ⟨P.base, m₁.base, m₂.base, m₃.base, m₄.base, (congrArg Hom.base h₂).symm,
      (congrArg Hom.base h₄).symm, (congrArg Hom.base h₃).symm, (congrArg Hom.base h).symm,
      hp.range_subset, Iso.ext ?_⟩
    have := hp.isIso
    have h₁ := Hom.congr h
    rw [comp_comp_right_fiber h₄, Hom.congr h₃, comp_comp_right_fiber h₂, Category.assoc,
      Category.assoc] at h₁
    exact ((cancel_epi _).1 h₁).symm

end RefinedNotions.Structured
