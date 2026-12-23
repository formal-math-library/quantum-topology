import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.HalfAdjunctions
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Right adjoints of arrows with points

Let a pseudofunctor forget the points of arrows.  If an arrow has a right adjoint without its point,
then it has one with the point under conditions that presentable bimodules with an atomic point
satisfy.

## Main definitions

* `Supplements.IsPush π E`: the 2-morphism `E` pushes points along its image.

## Main results

* `Supplements.exists_rightAdjoint_of_points`
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

noncomputable section

namespace Supplements

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  (π : Pseudofunctor B C)

/-- The 2-morphism `E` *pushes points*: 2-morphisms factor through it as their images do. -/
def IsPush {a b : B} {f f' : a ⟶ b} (E : f ⟶ f') : Prop :=
  ∀ {g : a ⟶ b} (γ : f ⟶ g) (k : π.map f' ⟶ π.map g), π.map₂ E ≫ k = π.map₂ γ →
    ∃ γ' : f' ⟶ g, E ≫ γ' = γ ∧ π.map₂ γ' = k

/-- It pushes points, also after composition with arrows. -/
structure IsStablePush {a b : B} {f f' : a ⟶ b} (E : f ⟶ f') : Prop where
  isPush : IsPush π E
  whiskerLeft {c : B} (m : c ⟶ a) : IsPush π (m ◁ E)
  whiskerRight {c : B} (n : b ⟶ c) : IsPush π (E ▷ n)
  /-- Factorisations over one invertible 2-morphism differ by an automorphism. -/
  exists_iso {g : a ⟶ b} {γ γ' : f' ⟶ g} : IsIso (π.map₂ γ) → π.map₂ γ = π.map₂ γ' →
    E ≫ γ = E ≫ γ' → ∃ i : f' ≅ f', i.hom ≫ γ = γ'

variable {π}

/-- The image of a composite. -/
def compOver {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {M : π.obj a ⟶ π.obj b} {K : π.obj b ⟶ π.obj c}
    (i : π.map f ≅ M) (j : π.map g ≅ K) : π.map (f ≫ g) ≅ M ≫ K :=
  π.mapComp f g ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso M j

/-- The counit, after composition with the left adjoint. -/
def counitAfter {a b : C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : (f ≫ g) ≫ f ⟶ f :=
  (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom

/-- The image of a composite, in terms of the images. -/
theorem compOver_hom {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {M : π.obj a ⟶ π.obj b}
    {K : π.obj b ⟶ π.obj c} (i : π.map f ≅ M) (j : π.map g ≅ K) :
    (compOver i j).hom = (π.mapComp f g).hom ≫ i.hom ▷ _ ≫ M ◁ j.hom :=
  rfl

section Images

variable {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {k : c ⟶ d} {M : π.obj a ⟶ π.obj b}
  {K : π.obj b ⟶ π.obj c} {L : π.obj c ⟶ π.obj d}

/-- The image of a composition on the right. -/
theorem map₂_whiskerRight_compOver (p : f ⟶ f') (i : π.map f' ≅ M) (j : π.map g ≅ K) :
    π.map₂ (p ▷ g) ≫ (compOver i j).hom =
      (π.mapComp f g).hom ≫ (π.map₂ p ≫ i.hom) ▷ _ ≫ M ◁ j.hom := by
  simp [compOver_hom]

/-- The image of a composition on the left. -/
theorem map₂_whiskerLeft_compOver (i : π.map f ≅ M) (p : g ⟶ g') (j : π.map g' ≅ K) :
    π.map₂ (f ◁ p) ≫ (compOver i j).hom =
      (π.mapComp f g).hom ≫ i.hom ▷ _ ≫ M ◁ (π.map₂ p ≫ j.hom) := by
  simp [compOver_hom, whisker_exchange_assoc]

/-- The image of the associator. -/
theorem map₂_associator_compOver (i : π.map f ≅ M) (j : π.map g ≅ K) (l : π.map k ≅ L) :
    π.map₂ (α_ f g k).hom ≫ (compOver i (compOver j l)).hom =
      (compOver (compOver i j) l).hom ≫ (α_ M K L).hom := by
  simp only [compOver_hom, π.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc,
    whisker_exchange_assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc]
  simp

/-- The image of the left unitor. -/
theorem map₂_leftUnitor_compOver (i : π.map f ≅ M) : π.map₂ (λ_ f).hom ≫ i.hom =
    (compOver (π.mapId a) i).hom ≫ (λ_ M).hom := by
  simp [compOver_hom, π.map₂_left_unitor]

/-- The image of the right unitor. -/
theorem map₂_rightUnitor_compOver (i : π.map f ≅ M) : π.map₂ (ρ_ f).hom ≫ i.hom =
    (compOver i (π.mapId b)).hom ≫ (ρ_ M).hom := by
  simp only [compOver_hom, π.map₂_right_unitor, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

end Images

section Half

variable {r s : B} {x : r ⟶ s}

/-- The 2-morphism `G` factors through an arrow back. -/
def FactorsThroughBack (X : r ⟶ r) (G : X ≫ x ⟶ x) : Prop :=
  ∃ (y : s ⟶ r) (b : X ⟶ x ≫ y) (t : y ≫ x ⟶ 𝟙 s),
    b ▷ x ≫ (α_ x y x).hom ≫ x ◁ t ≫ (ρ_ x).hom = G

/-- A factorisation through an arrow back, after another 2-morphism. -/
theorem FactorsThroughBack.precomp {X X' : r ⟶ r} (p : X ⟶ X') {G : X' ≫ x ⟶ x}
    (h : FactorsThroughBack X' G) : FactorsThroughBack X (p ▷ x ≫ G) := by
  obtain ⟨y, b, t, rfl⟩ := h
  exact ⟨y, p ≫ b, t, by simp⟩

/-- Composites with left adjoints factor. -/
theorem factorsThroughBack_comp {m : r ⟶ s} {z : s ⟶ r} {σ t : s ⟶ s} {t' : s ⟶ s}
    (adj : Bicategory.Adjunction t t') (E : z ≫ x ⟶ σ) (f : σ ⟶ t) (G : m ≫ t ⟶ x) :
    FactorsThroughBack (m ≫ z) ((α_ m z x).hom ≫ m ◁ E ≫ m ◁ f ≫ G) := by
  refine ⟨t' ≫ z, ((ρ_ m).inv ≫ m ◁ adj.unit ≫ (α_ m t t').inv ≫ G ▷ t') ▷ z ≫ (α_ x t' z).hom,
    (α_ t' z x).hom ≫ t' ◁ E ≫ t' ◁ f ≫ adj.counit, ?_⟩
  have h1 : (G ▷ t') ▷ z ▷ x ≫ (α_ x t' z).hom ▷ x ≫ (α_ x (t' ≫ z) x).hom ≫
      x ◁ ((α_ t' z x).hom ≫ t' ◁ E ≫ t' ◁ f ≫ adj.counit) =
      𝟙 _ ⊗≫ (m ≫ t) ◁ ((t' ◁ E) ≫ (t' ◁ f) ≫ adj.counit) ⊗≫ G ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (G ▷ (t' ≫ z ≫ x) ≫ x ◁ ((t' ◁ E) ≫ (t' ◁ f) ≫ adj.counit)) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  calc
    _ = 𝟙 _ ⊗≫ m ◁ adj.unit ▷ z ▷ x ⊗≫ ((G ▷ t') ▷ z ▷ x ≫ (α_ x t' z).hom ▷ x ≫
          (α_ x (t' ≫ z) x).hom ≫
            x ◁ ((α_ t' z x).hom ≫ t' ◁ E ≫ t' ◁ f ≫ adj.counit)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ m ◁ (adj.unit ▷ (z ≫ x) ≫ (t ≫ t') ◁ (E ≫ f)) ⊗≫ m ◁ t ◁ adj.counit ⊗≫ G ⊗≫
          𝟙 _ := by
      rw [h1]
      bicategory
    _ = 𝟙 _ ⊗≫ m ◁ (E ≫ f) ⊗≫ m ◁ (leftZigzag adj.unit adj.counit) ⊗≫ G ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, leftZigzag]
      bicategory
    _ = _ := by
      rw [adj.left_triangle]
      bicategory

/-- The arrow that a second unit gives. -/
def backArrow {y h : s ⟶ r} (η₀ : 𝟙 r ⟶ x ≫ h) (ε : y ≫ x ⟶ 𝟙 s) : y ⟶ h :=
  (ρ_ y).inv ≫ y ◁ η₀ ≫ (α_ y x h).inv ≫ ε ▷ h ≫ (λ_ h).hom

/-- It takes the first unit to the second one if the triangle identity of `x` holds. -/
theorem comp_backArrow {y h : s ⟶ r} {η : 𝟙 r ⟶ x ≫ y} (η₀ : 𝟙 r ⟶ x ≫ h) {ε : y ≫ x ⟶ 𝟙 s}
    (hε : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) : η ≫ x ◁ backArrow η₀ ε = η₀ := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 r ≫ (x ≫ y) ◁ η₀) ⊗≫ x ◁ ε ▷ h ⊗≫ 𝟙 _ := by
      dsimp only [backArrow]; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 r ◁ η₀ ⊗≫ leftZigzag η ε ▷ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
    _ = η₀ := by
      rw [hε]; bicategory

/-- Conversely the counit comes back from the arrow and the second counit. -/
theorem backArrow_comp {y h : s ⟶ r} {η₀ : 𝟙 r ⟶ x ≫ h} {ε₀ : h ≫ x ⟶ 𝟙 s} (ε : y ≫ x ⟶ 𝟙 s)
    (hε : leftZigzag η₀ ε₀ = (λ_ _).hom ≫ (ρ_ _).inv) : backArrow η₀ ε ▷ x ≫ ε₀ = ε := by
  calc
    _ = 𝟙 _ ⊗≫ y ◁ η₀ ▷ x ⊗≫ (ε ▷ (h ≫ x) ≫ 𝟙 s ◁ ε₀) ⊗≫ 𝟙 _ := by
      dsimp only [backArrow]; bicategory
    _ = 𝟙 _ ⊗≫ y ◁ leftZigzag η₀ ε₀ ⊗≫ ε ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
    _ = ε := by
      rw [hε]; bicategory

/-- The arrow that a second unit gives, after a 2-morphism. -/
theorem backArrow_whiskerLeft {y h h' : s ⟶ r} (η₀ : 𝟙 r ⟶ x ≫ h) (ε : y ≫ x ⟶ 𝟙 s)
    (ξ : h ⟶ h') : backArrow (η₀ ≫ x ◁ ξ) ε = backArrow η₀ ε ≫ ξ := by
  calc
    _ = 𝟙 _ ⊗≫ y ◁ η₀ ⊗≫ ((y ≫ x) ◁ ξ ≫ ε ▷ h') ⊗≫ 𝟙 _ := by
      dsimp only [backArrow]; bicategory
    _ = _ := by
      rw [whisker_exchange]; dsimp only [backArrow]; bicategory

/-- The unit and the counit of an adjunction give the identity. -/
theorem backArrow_unit_counit {y : s ⟶ r} (adj : x ⊣ y) : backArrow adj.unit adj.counit = 𝟙 y := by
  have h := adj.right_triangle
  calc
    _ = (ρ_ y).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ y).hom := by
      dsimp only [backArrow, rightZigzag]; bicategory
    _ = _ := by
      rw [h]; simp

/-- The triangle identity. -/
theorem unit_comp_counitAfter {a b : C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unit ▷ f ≫ counitAfter adj = (λ_ f).hom := by
  have h := adj.left_triangle
  calc
    _ = leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom := by
      dsimp only [counitAfter, leftZigzag]; bicategory
    _ = _ := by
      rw [h]; simp

/-- The image of the arrow that a second unit gives. -/
theorem map₂_backArrow {y h : s ⟶ r} {η₀ : 𝟙 r ⟶ x ≫ h} (ε : y ≫ x ⟶ 𝟙 s) {H : π.obj s ⟶ π.obj r}
    (l : π.map h ≅ H) {U : 𝟙 _ ⟶ π.map x ≫ H}
    (hU : π.map₂ η₀ ≫ (compOver (Iso.refl _) l).hom = (π.mapId r).hom ≫ U) :
    π.map₂ (backArrow η₀ ε) ≫ l.hom =
      backArrow U ((π.mapComp y x).inv ≫ π.map₂ ε ≫ (π.mapId s).hom) := by
  let T := (π.mapComp y x).inv ≫ π.map₂ ε ≫ (π.mapId s).hom
  let i₀ : π.map (y ≫ x) ≅ π.map y ≫ π.map x := compOver (Iso.refl _) (Iso.refl _)
  have h₀ : π.map₂ ε ≫ (π.mapId s).hom = i₀.hom ≫ T := by
    simp [i₀, T, compOver_hom]
  have h₁ : π.map₂ (ε ▷ h) ≫ (compOver (π.mapId s) l).hom = (compOver i₀ l).hom ≫ T ▷ H := by
    rw [map₂_whiskerRight_compOver, h₀, comp_whiskerRight, compOver_hom i₀ l]
    simp only [Category.assoc, whisker_exchange]
  have h₂ : π.map₂ (α_ y x h).inv ≫ (compOver i₀ l).hom =
      (compOver (Iso.refl _) (compOver (Iso.refl _) l)).hom ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono (α_ _ _ _).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← map₂_associator_compOver, ← π.map₂_comp_assoc, Iso.inv_hom_id, π.map₂_id,
      Category.id_comp]
  have h₃ : π.map₂ (y ◁ η₀) ≫ (compOver (Iso.refl _) (compOver (Iso.refl _) l)).hom =
      (compOver (Iso.refl _) (π.mapId r)).hom ≫ _ ◁ U := by
    rw [map₂_whiskerLeft_compOver, hU, whiskerLeft_comp, compOver_hom, Category.assoc,
      Category.assoc]
  have h₄ : π.map₂ (ρ_ y).inv ≫ (compOver (Iso.refl _) (π.mapId r)).hom = (ρ_ _).inv := by
    rw [← cancel_mono (ρ_ _).hom, Category.assoc, ← map₂_rightUnitor_compOver,
      ← π.map₂_comp_assoc, Iso.inv_hom_id, π.map₂_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  rw [backArrow, π.map₂_comp, π.map₂_comp, π.map₂_comp, π.map₂_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, map₂_leftUnitor_compOver, reassoc_of% h₁, reassoc_of% h₂,
    reassoc_of% h₃, reassoc_of% h₄]
  rfl

end Half

/-- A morphism is invertible if its composites with another one are. -/
theorem isIso_of_isIso_comp {D : Type*} [Category* D] {a b : D} {f : a ⟶ b} {g : b ⟶ a}
    (h : IsIso (f ≫ g)) (h' : IsIso (g ≫ f)) : IsIso f := by
  have : IsSplitMono f := ⟨⟨⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have : Epi f := epi_of_epi g f
  exact isIso_of_epi_of_isSplitMono f

/-- **Right adjoints with points.** -/
theorem exists_rightAdjoint_of_points {r s : B} (x : r ⟶ s) {H : π.obj s ⟶ π.obj r}
    (adj : π.map x ⊣ H)
    -- points can be pushed
    (push : ∀ {a b : B} (f : a ⟶ b) {M : π.obj a ⟶ π.obj b} (k : π.map f ⟶ M),
      ∃ (f' : a ⟶ b) (i : π.map f' ≅ M) (E : f ⟶ f'), π.map₂ E ≫ i.hom = k ∧ IsStablePush π E)
    -- the points over `π x ≫ H` are generated by composites, and `x` is atomic
    (composites : ∀ {X : r ⟶ r} (i : π.map X ≅ π.map x ≫ H) (G : X ≫ x ⟶ x),
      π.map₂ G = (compOver i (Iso.refl _)).hom ≫ counitAfter adj →
        ∃ (m : r ⟶ s) (z : s ⟶ r) (j : π.map m ≅ π.map x) (l : π.map z ≅ H) (p : X ⟶ m ≫ z)
          (G' : (m ≫ z) ≫ x ⟶ x), p ▷ x ≫ G' = G ∧
            π.map₂ G' = (compOver (compOver j l) (Iso.refl _)).hom ≫ counitAfter adj)
    -- the points over the identity of `s` are generated by left adjoints, and `x` is atomic
    (duals : ∀ {m : r ⟶ s} {σ : s ⟶ s} (j : π.map m ≅ π.map x) (i : π.map σ ≅ 𝟙 _)
      (G : m ≫ σ ⟶ x), π.map₂ G = (compOver j i).hom ≫ (ρ_ _).hom →
        ∃ (t t' : s ⟶ s) (_ : t ⊣ t') (f : σ ⟶ t) (G' : m ≫ t ⟶ x), m ◁ f ≫ G' = G)
    -- composition with `x` has universal arrows over `H`
    (universal : ∀ {X : r ⟶ r} (i : π.map X ≅ π.map x ≫ H),
      ∃ (h : s ⟶ r) (l : π.map h ≅ H) (β : X ⟶ x ≫ h),
        π.map₂ β ≫ (compOver (Iso.refl _) l).hom = i.hom ∧
        (∀ {y : s ⟶ r} (l' : π.map y ≅ H) (b : X ⟶ x ≫ y),
          π.map₂ b ≫ (compOver (Iso.refl _) l').hom = i.hom → ∃ v : h ⟶ y, β ≫ x ◁ v = b) ∧
        ∀ ψ : h ⟶ h, π.map₂ ψ = 𝟙 _ → β ≫ x ◁ ψ = β → IsIso ψ) :
    ∃ g : s ⟶ r, Nonempty (x ⊣ g) := by
  obtain ⟨X, i, κ, hκi, hκ⟩ := push (𝟙 r) ((π.mapId r).hom ≫ adj.unit)
  -- the triangle identity, before the factorisation
  obtain ⟨G, hG, hG'⟩ := hκ.whiskerRight x (λ_ x).hom
    ((compOver i (Iso.refl _)).hom ≫ counitAfter adj) (by
      rw [← Category.assoc, map₂_whiskerRight_compOver, hκi, π.map₂_left_unitor]
      simp [unit_comp_counitAfter])
  obtain ⟨m, z, j, l, p, G', hp, hG''⟩ := composites i G hG'
  obtain ⟨σ, i', E, hE, hE'⟩ := push (z ≫ x) ((compOver l (Iso.refl _)).hom ≫ adj.counit)
  obtain ⟨G₂, hG₂, hG₂'⟩ := hE'.whiskerLeft m ((α_ m z x).inv ≫ G')
    ((compOver j i').hom ≫ (ρ_ _).hom) (by
      rw [← Category.assoc, map₂_whiskerLeft_compOver, hE, π.map₂_comp, hG'', counitAfter,
        ← reassoc_of% (map₂_associator_compOver j l (Iso.refl (π.map x))), ← π.map₂_comp_assoc,
        Iso.inv_hom_id, π.map₂_id, Category.id_comp, whiskerLeft_comp]
      simp [compOver_hom])
  obtain ⟨t, t', adj', f, G₃, hG₃⟩ := duals j i' G₂ hG₂'
  have hfac : FactorsThroughBack X G := by
    have h := (factorsThroughBack_comp adj' E f G₃).precomp p
    rwa [hG₃, hG₂, Iso.hom_inv_id_assoc, hp] at h
  obtain ⟨y, b, ε, hb⟩ := hfac
  have hε : leftZigzag (κ ≫ b) ε = (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← hG, ← hb]
    simp [leftZigzag, bicategoricalComp]
  -- the universal arrow
  obtain ⟨h, l₀, β, hβ, hu, hu'⟩ := universal i
  let φ := backArrow (κ ≫ β) ε
  have hφ : (κ ≫ b) ≫ x ◁ φ = κ ≫ β := comp_backArrow _ hε
  obtain ⟨y₁, l₁, χ, hχ, hχ'⟩ := push y (π.map₂ φ ≫ l₀.hom)
  obtain ⟨φ', hφ', hπφ'⟩ := hχ'.isPush φ (l₁.hom ≫ l₀.inv) (by
    rw [reassoc_of% hχ, Iso.hom_inv_id, Category.comp_id])
  have hη : π.map₂ (κ ≫ β) ≫ (compOver (Iso.refl _) l₀).hom = (π.mapId r).hom ≫ adj.unit := by
    rw [π.map₂_comp, Category.assoc, hβ, hκi]
  have hc : π.map₂ (x ◁ φ') ≫ (compOver (Iso.refl _) l₀).hom = (compOver (Iso.refl _) l₁).hom := by
    rw [map₂_whiskerLeft_compOver, hπφ', Category.assoc, Iso.inv_hom_id, Category.comp_id,
      compOver_hom]
  have hη₁ : π.map₂ ((κ ≫ b) ≫ x ◁ χ) ≫ (compOver (Iso.refl _) l₁).hom =
      (π.mapId r).hom ≫ adj.unit := by
    rw [← hη, ← hφ, ← hφ', ← hc, ← π.map₂_comp_assoc, whiskerLeft_comp]
    simp only [Category.assoc]
  obtain ⟨b₁, hb₁, hπb₁⟩ := hκ.isPush ((κ ≫ b) ≫ x ◁ χ) (i.hom ≫ (compOver (Iso.refl _) l₁).inv) (by
    rw [reassoc_of% hκi, ← Category.assoc, ← hη₁, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  obtain ⟨v, hv⟩ := hu l₁ b₁ (by rw [hπb₁, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  obtain ⟨ε₁, hε₁, -⟩ := hχ'.whiskerRight x ε
    ((compOver l₁ (Iso.refl _)).hom ≫ adj.counit ≫ (π.mapId s).inv) (by
      have h := backArrow_comp ((π.mapComp y x).inv ≫ π.map₂ ε ≫ (π.mapId s).hom) adj.left_triangle
      rw [← map₂_backArrow ε l₀ hη] at h
      rw [← Category.assoc, map₂_whiskerRight_compOver, hχ]
      simp only [Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
      rw [reassoc_of% h]
      simp)
  have hε₀ : leftZigzag (κ ≫ β) (v ▷ x ≫ ε₁) = (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← hε, ← hε₁]
    have e : (κ ≫ β) ≫ x ◁ v = (κ ≫ b) ≫ x ◁ χ := by rw [Category.assoc, hv, hb₁]
    have key {y y' : s ⟶ r} (η : 𝟙 r ⟶ x ≫ y) (v : y ⟶ y') (ε : y' ≫ x ⟶ 𝟙 s) :
        leftZigzag η (v ▷ x ≫ ε) = leftZigzag (η ≫ x ◁ v) ε := by
      dsimp only [leftZigzag]; bicategory
    rw [key, key, e]
  -- 2-morphisms that keep the unit lie over the identity
  have hid (ψ : h ⟶ h) (hψ : π.map₂ ((κ ≫ β) ≫ x ◁ ψ) = π.map₂ (κ ≫ β)) : π.map₂ ψ = 𝟙 _ := by
    let ξ : H ⟶ H := l₀.inv ≫ π.map₂ ψ ≫ l₀.hom
    have h₁ : π.map₂ (x ◁ ψ) ≫ (compOver (Iso.refl _) l₀).hom =
        (compOver (Iso.refl _) l₀).hom ≫ _ ◁ ξ := by
      rw [map₂_whiskerLeft_compOver, compOver_hom, Category.assoc, Category.assoc,
        ← whiskerLeft_comp, Iso.hom_inv_id_assoc]
    have h₂ : adj.unit ≫ π.map x ◁ ξ = adj.unit := by
      rw [← cancel_epi (π.mapId r).hom, ← reassoc_of% hη, ← h₁, ← π.map₂_comp_assoc, hψ, hη]
    have h₃ : ξ = 𝟙 H := by
      have h := backArrow_whiskerLeft adj.unit adj.counit ξ
      rwa [h₂, backArrow_unit_counit, Category.id_comp, eq_comm] at h
    rw [← cancel_mono l₀.hom, ← cancel_epi l₀.inv, Category.id_comp, Iso.inv_hom_id]
    exact h₃
  refine ⟨h, nonempty_adjunction_of_left_triangle hε₀ (𝟙 h)
    (by rw [Bicategory.whiskerLeft_id, Category.comp_id]) fun ψ hψ => ?_⟩
  have hπψ := hid ψ (congrArg _ hψ)
  have hx : π.map₂ (x ◁ ψ) = 𝟙 _ := by
    rw [π.map₂_whisker_left, hπψ, Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  have hβ' : IsIso (π.map₂ β) := by
    have : π.map₂ β = (i ≪≫ (compOver (Iso.refl _) l₀).symm).hom := by
      rw [Iso.trans_hom, Iso.symm_hom, ← hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have hβψ : π.map₂ (β ≫ x ◁ ψ) = π.map₂ β := by
    rw [π.map₂_comp, hx, Category.comp_id]
  obtain ⟨γ, hγ⟩ := hκ.exists_iso (γ := β ≫ x ◁ ψ) (γ' := β) (hβψ ▸ hβ') hβψ
    ((Category.assoc _ _ _).symm.trans hψ)
  have hπγ : π.map₂ γ.hom = 𝟙 _ := by
    rw [← cancel_mono (π.map₂ β), Category.id_comp, ← hβψ, ← π.map₂_comp, hγ, hβψ]
  obtain ⟨θ, hθ⟩ := hu l₀ (γ.hom ≫ β) (by rw [π.map₂_comp, hπγ, Category.id_comp, hβ])
  have hπθ : π.map₂ θ = 𝟙 _ := hid θ (by
    rw [Category.assoc, hθ, π.map₂_comp, π.map₂_comp, hπγ, Category.id_comp, π.map₂_comp])
  refine isIso_of_isIso_comp (hu' (ψ ≫ θ) ?_ ?_) (hu' (θ ≫ ψ) ?_ ?_)
  · rw [π.map₂_comp, hπψ, hπθ, Category.comp_id]
  · rw [whiskerLeft_comp, ← Category.assoc, ← cancel_epi γ.hom, ← Category.assoc, hγ, hθ]
  · rw [π.map₂_comp, hπψ, hπθ, Category.comp_id]
  · rw [whiskerLeft_comp, ← Category.assoc, hθ, Category.assoc, hγ]

end Supplements

end
