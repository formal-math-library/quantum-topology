import Canon.Lemmas.Bordism.HaloedSum
import Canon.Lemmas.Manifold.InclusionSite
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.RefinedNotions.Structured.Total

/-!
# Composites of maps of `F`-structures

Maps of halations have composites, and so have maps of `F`-structures over them.

## Main results

* `RefinedNotions.Structured.exists_germ_comp`, `RefinedNotions.Structured.exists_factors`: composites
  exist.
* `RefinedNotions.Structured.IsNear.exists_comp`: a neighbourhood can be made so small that a given
  map carries it into another neighbourhood.
* `RefinedNotions.Structured.agreeOnComp_iff`: composites of three maps, read in the total category.
-/

open CategoryTheory Set Topology Opposite TopologicalSpace Manifold SmoothManifoldCat
  SmoothManifoldCat.CoorientedHalation AdditionalLemmas
open Pseudofunctor.CoGrothendieck
open scoped ContDiff

universe v u

noncomputable section

namespace RefinedNotions.Structured

section Germ

variable {d : ℕ} {X₀ X₁ X₂ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {φ : X₀.M → X₁.M}
  {ψ : X₁.M → X₂.M}

/-- The composite of two maps of halations, where the first one takes its values in `V`. -/
theorem exists_germ_comp (g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ))
    (g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)) (V : Opens h₁.Y.M) (hV : range h₁.emb.toFun ⊆ V) :
    ∃ g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ (ψ ∘ φ)), ∀ y (hy : y ∈ g''.nbhd.1),
      ∃ (h : y ∈ g.nbhd.1) (h' : g.toEmb.toFun ⟨y, h⟩ ∈ g'.nbhd.1),
        g.toEmb.toFun ⟨y, h⟩ ∈ V ∧ g''.toEmb.toFun ⟨y, hy⟩ = g'.toEmb.toFun ⟨_, h'⟩ := by
  have hg : IsLocalDiffeomorph h₀.Y.I h₁.Y.I ∞ (g.toEmb.toFun : g.nbhd.1 → h₁.Y.M) :=
    g.isSmoothEmbedding_toEmb.isLocalDiffeomorph_of_isOpen_range (g.isOpen_range h₁.dim_eq)
  have hg' : IsLocalDiffeomorph h₁.Y.I h₂.Y.I ∞ (g'.toEmb.toFun : g'.nbhd.1 → h₂.Y.M) :=
    g'.isSmoothEmbedding_toEmb.isLocalDiffeomorph_of_isOpen_range (g'.isOpen_range h₂.dim_eq)
  let S : Set h₀.Y.M := {y | ∃ hy : y ∈ g.nbhd.1, g.toEmb.toFun ⟨y, hy⟩ ∈ V ⊓ g'.nbhd.1}
  have hS : IsOpen S := by
    have h : S = Subtype.val '' ((g.toEmb.toFun : g.nbhd.1 → h₁.Y.M) ⁻¹' (V ⊓ g'.nbhd.1)) := by
      ext y
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨y, h⟩, h', rfl⟩, fun ⟨⟨_, h⟩, h', e⟩ => e ▸ ⟨h, h'⟩⟩
    rw [h]
    exact g.nbhd.1.isOpen.isOpenMap_subtype_val _
      ((V ⊓ g'.nbhd.1).isOpen.preimage hg.contMDiff.continuous)
  have hm x : g.toEmb.toFun ⟨h₀.emb.toFun x, g.nbhd.2.1 ⟨x, rfl⟩⟩ = h₁.emb.toFun (φ x) :=
    g.apply_emb x
  let U : h₀.emb.NbhdIndex := ⟨⟨S, hS⟩, by
    rintro _ ⟨x, rfl⟩
    exact ⟨g.nbhd.2.1 ⟨x, rfl⟩, (hm x).symm ▸ ⟨hV ⟨_, rfl⟩, g'.nbhd.2.1 ⟨_, rfl⟩⟩⟩,
    fun y ⟨hy, _⟩ => g.nbhd.2.2 hy⟩
  let κ (y : U.1) : h₂.Y.M := g'.toEmb.toFun ⟨g.toEmb.toFun ⟨y, y.2.1⟩, y.2.2.2⟩
  have hκ : IsLocalDiffeomorph h₀.Y.I h₂.Y.I ∞ κ := by
    intro y
    let j (z : U.1) : g.nbhd.1 := ⟨z, z.2.1⟩
    let c (z : U.1) : g'.nbhd.1 := ⟨g.toEmb.toFun (j z), z.2.2.2⟩
    have hj' : Continuous j := continuous_subtype_val.subtype_mk _
    have hj : IsLocalDiffeomorphAt h₀.Y.I h₀.Y.I ∞ j y :=
      .of_comp_left hj'.continuousAt (Manifold.isLocalDiffeomorph_subtype_val g.nbhd.1 (j y))
        (Manifold.isLocalDiffeomorph_subtype_val U.1 y)
    have hc : IsLocalDiffeomorphAt h₀.Y.I h₁.Y.I ∞ c y :=
      .of_comp_left ((hg.contMDiff.continuous.comp hj').subtype_mk _).continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val g'.nbhd.1 (c y))
        (IsLocalDiffeomorphAt.comp h₁.Y.I h₁.Y.M hj (hg (j y)))
    exact IsLocalDiffeomorphAt.comp h₂.Y.I h₂.Y.M hc (hg' (c y))
  have hi : Function.Injective κ := fun y z h => by
    have h := congrArg Subtype.val (g'.isSmoothEmbedding_toEmb.isEmbedding.injective h)
    exact Subtype.ext (Subtype.mk.inj (g.isSmoothEmbedding_toEmb.isEmbedding.injective h))
  refine ⟨germOfPiece U hκ hi h₂.dim_eq (fun y => g'.toEmb.range_subset_interior ⟨_, rfl⟩)
    fun x => ?_, fun y hy => ⟨hy.1, hy.2.2, hy.2.1, rfl⟩⟩
  have h := g'.apply_emb (φ x)
  refine Eq.trans ?_ h
  exact congrArg g'.toEmb.toFun (Subtype.ext (hm x))

end Germ

variable {d : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}}

/-- An inclusion of manifolds whose image lies in that of another one factors through it. -/
theorem exists_comp_eq {U N M : ManifoldWithInclusions.{0} d} (f : U ⟶ M) (g : N ⟶ M)
    (h : range (ManifoldWithInclusions.Hom.toFun g) ⊆ range (ManifoldWithInclusions.Hom.toFun f)) :
    ∃ k : N ⟶ U, k ≫ f = g := by
  choose k hk using fun x => h ⟨x, rfl⟩
  have hfk : ManifoldWithInclusions.Hom.toFun f ∘ k = ManifoldWithInclusions.Hom.toFun g :=
    funext hk
  have hf := ManifoldWithInclusions.Hom.isOpenEmbedding f
  have hg := ManifoldWithInclusions.Hom.isOpenEmbedding g
  have hc : IsOpenEmbedding k := .of_comp _ hf (hfk ▸ hg)
  exact ⟨⟨k, hc, fun x => .of_comp_left hc.continuous.continuousAt
    (ManifoldWithInclusions.Hom.isLocalDiffeomorph f (k x))
    (hfk ▸ ManifoldWithInclusions.Hom.isLocalDiffeomorph g x)⟩,
    ManifoldWithInclusions.Hom.ext hfk⟩

/-- Isomorphisms of `F`-structures compose. -/
theorem isIso_comp_fiber {P Q X : ∫ᶜ F} (a : Q ⟶ P) (p : P ⟶ X) [IsIso a.fiber] [IsIso p.fiber] :
    IsIso (a ≫ p).fiber :=
  inferInstanceAs (IsIso (a.fiber ≫ (F.map a.base.op.toLoc).toFunctor.map p.fiber ≫
    ((Cat.Hom.toNatIso (F.mapComp p.base.op.toLoc a.base.op.toLoc)).app X.fiber).inv))

variable {X₀ X₁ X₂ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {φ : X₀.M → X₁.M}
  {ψ : X₁.M → X₂.M} {ρ : h₀.FStructure F} {σ : h₁.FStructure F} {τ : h₂.FStructure F}
  {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)} {P P' : ∫ᶜ F}

/-- A map of `F`-structures carries the points of `X₀` to their images in `X₁`. -/
theorem restriction_apply (r : ρ.Restriction σ g) {u : r.U} {x : X₀.M}
    (hu : ManifoldWithInclusions.Hom.toFun r.i u = ρ.toFun x) :
    ManifoldWithInclusions.Hom.toFun r.j u = σ.toFun (φ x) := by
  have h₁ : g.toEmb.toFun ⟨h₀.emb.toFun x, g.nbhd.2.1 ⟨x, rfl⟩⟩ = h₁.emb.toFun (φ x) :=
    g.apply_emb x
  have h₂ := r.germ_comm u (h₀.emb.toFun x) (ρ.germ.nbhd.2.1 ⟨x, rfl⟩) (g.nbhd.2.1 ⟨x, rfl⟩)
    (h₁ ▸ σ.germ.nbhd.2.1 ⟨_, rfl⟩) (hu.trans (ρ.germ.apply_emb x).symm)
  exact h₂.trans ((congrArg σ.germ.toEmb.toFun (Subtype.ext h₁)).trans (σ.germ.apply_emb (φ x)))

/-- Where `p` goes to a point of `X₀`, its image goes to the image of this point. -/
theorem Carries.apply {r : ρ.Restriction σ g} {p : P ⟶ total ρ} {q : P ⟶ total σ}
    (h : Carries r p q) {u : P.base} {x : X₀.M}
    (hu : ManifoldWithInclusions.Hom.toFun p.base u = ρ.toFun x) :
    ManifoldWithInclusions.Hom.toFun q.base u = σ.toFun (φ x) := by
  obtain ⟨m, rfl, rfl⟩ := h
  exact restriction_apply r hu

/-- A neighbourhood can be made so small that its image under `x` lies in another one. -/
theorem IsNear.exists_comp {p : P ⟶ total ρ} (hp : IsNear ρ p) {x : P ⟶ total σ}
    (hx : ∀ u a, ManifoldWithInclusions.Hom.toFun p.base u = ρ.toFun a →
      ManifoldWithInclusions.Hom.toFun x.base u ∈ range σ.toFun)
    {p' : P' ⟶ total σ} (hp' : IsNear σ p') :
    ∃ (Q : ∫ᶜ F) (a : Q ⟶ P) (b : Q ⟶ P'), a ≫ x = b ≫ p' ∧ IsNear ρ (a ≫ p) := by
  have := hp.isIso
  have := hp'.isIso
  let V : Opens P.base := ⟨ManifoldWithInclusions.Hom.toFun x.base ⁻¹'
    range (ManifoldWithInclusions.Hom.toFun p'.base),
    (ManifoldWithInclusions.Hom.isOpenEmbedding p'.base).isOpen_range.preimage
      (ManifoldWithInclusions.Hom.isOpenEmbedding x.base).continuous⟩
  let i := ManifoldWithInclusions.ofOpensHom P.base V
  let Q : ∫ᶜ F := ⟨ManifoldWithInclusions.ofOpens P.base V,
    (F.map i.op.toLoc).toFunctor.obj P.fiber⟩
  let a : Q ⟶ P := ⟨i, 𝟙 _⟩
  have : IsIso a.fiber := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨k, hk⟩ := exists_comp_eq p'.base (a ≫ x).base (by rintro _ ⟨u, rfl⟩; exact u.2)
  refine ⟨Q, a, lift p' (a ≫ x) k hk, (lift_comp p' (a ≫ x) k hk).symm, isIso_comp_fiber a p, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨u, hu⟩ := hp.range_subset ⟨y, rfl⟩
  exact ⟨⟨u, hp'.range_subset (hx u y hu)⟩, hu⟩

/-- A map of `F`-structures is defined on a neighbourhood. -/
theorem isNear_left (r : ρ.Restriction σ g) : IsNear ρ (left r) :=
  ⟨inferInstance, r.range_subset⟩

/-- Two neighbourhoods contain a third one. -/
theorem IsNear.exists_inter {p : P ⟶ total ρ} (hp : IsNear ρ p) {p' : P' ⟶ total ρ}
    (hp' : IsNear ρ p') :
    ∃ (Q : ∫ᶜ F) (a : Q ⟶ P) (b : Q ⟶ P'), a ≫ p = b ≫ p' ∧ IsNear ρ (a ≫ p) :=
  hp.exists_comp (fun _ _ h => ⟨_, h.symm⟩) hp'

private theorem id_comp_comp_id {C : Type*} [Category C] {A B : C} {f : A ⟶ B} :
    ((𝟙 A ≫ 𝟙 A) ≫ f) ≫ 𝟙 B = f := by
  simp

/-- Maps of `F`-structures over maps of halations have a composite. -/
theorem exists_factors (s : ρ.Restriction σ g) (r : σ.Restriction τ g') :
    ∃ (g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ (ψ ∘ φ))) (t : ρ.Restriction τ g''), s.Factors r t := by
  obtain ⟨g'', hg''⟩ := exists_germ_comp g g' σ.germ.nbhd.1 σ.germ.nbhd.2.1
  obtain ⟨Q, a, b, h, hQ⟩ := (isNear_left s).exists_comp (x := right s)
    (fun _ _ h => ⟨_, (restriction_apply s h).symm⟩) (isNear_left r)
  have hab : a.base ≫ s.j = b.base ≫ r.i := congrArg Hom.base h
  let t : ρ.Restriction τ g'' :=
    { U := Q.base
      i := a.base ≫ s.i
      j := b.base ≫ r.j
      range_subset := hQ.range_subset
      germ_comm := fun u y h₁ h₂ h₃ hu => by
        obtain ⟨m, m', hm, e⟩ := hg'' y h₂
        have hs := s.germ_comm (ManifoldWithInclusions.Hom.toFun a.base u) y h₁ m hm hu
        have hr := r.germ_comm (ManifoldWithInclusions.Hom.toFun b.base u) _ hm m' (e ▸ h₃)
          ((congrFun (congrArg ManifoldWithInclusions.Hom.toFun hab) u).symm.trans hs)
        exact hr.trans (congrArg τ.germ.toEmb.toFun (Subtype.ext e.symm))
      iso := s.compOver r a.base b.base hab }
  refine ⟨g'', t, factors_iff.2 ?_⟩
  let c := lift (left s) (left t) a.base rfl
  have hc : c ≫ left s = left t := lift_comp (left s) (left t) a.base rfl
  let e := lift (left r) (c ≫ right s) b.base hab.symm
  have he : e ≫ left r = c ≫ right s := lift_comp (left r) (c ≫ right s) b.base hab.symm
  refine ⟨roof t, left t, c ≫ right s, e ≫ right r, isNear_left t, ⟨c, hc, rfl⟩, ⟨e, he, rfl⟩,
    𝟙 _, Category.id_comp _, (Category.id_comp _).trans (Hom.ext _ _ rfl ?_)⟩
  rw [comp_comp_right_fiber he, Hom.congr hc]
  exact id_comp_comp_id.symm

/-- The composites of three maps of `F`-structures agree if and only if they do so on some
neighbourhood. -/
theorem agreeOnComp_iff {X₃ X₄ X₅ : SmoothManifoldCat} {h₃ : X₃.CoorientedHalation d}
    {h₄ : X₄.CoorientedHalation d} {h₅ : X₅.CoorientedHalation d} {φ₀ : X₀.M → X₄.M}
    {φ₁ : X₄.M → X₁.M} {θ₀ : X₀.M → X₅.M} {φ₂ : X₅.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {σ₀ : h₄.FStructure F} {τ₀ : h₅.FStructure F} {σ₁ : h₁.FStructure F}
    {σ₂ : h₂.FStructure F} {τ : h₃.FStructure F} {g₀ : h₀.Germ h₄.Y (h₄.emb.toFun ∘ φ₀)}
    {g₁ : h₄.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)} {k₀ : h₀.Germ h₅.Y (h₅.emb.toFun ∘ θ₀)}
    {g₂ : h₅.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} {s₀ : ρ.Restriction σ₀ g₀}
    {s₁ : σ₀.Restriction σ₁ g₁} {r₁ : σ₁.Restriction τ χ₁} {t₀ : ρ.Restriction τ₀ k₀}
    {s₂ : τ₀.Restriction σ₂ g₂} {r₂ : σ₂.Restriction τ χ₂} :
    s₀.AgreeOnComp s₁ r₁ t₀ s₂ r₂ ↔ ∃ (P : ∫ᶜ F) (p : P ⟶ total ρ) (x₀ : P ⟶ total σ₀)
      (x₁ : P ⟶ total σ₁) (y₀ : P ⟶ total τ₀) (y₁ : P ⟶ total σ₂) (q : P ⟶ total τ), IsNear ρ p ∧
      (Carries s₀ p x₀ ∧ Carries s₁ x₀ x₁ ∧ Carries r₁ x₁ q) ∧
        Carries t₀ p y₀ ∧ Carries s₂ y₀ y₁ ∧ Carries r₂ y₁ q := by
  constructor
  · rintro ⟨g, k, s, t, hs, ht, h⟩
    obtain ⟨P₁, p₁, x₀, x₁, hp₁, hs₀, hs₁, hs⟩ := factors_iff.1 hs
    obtain ⟨P₂, p₂, y₀, y₁, hp₂, ht₀, ht₁, ht⟩ := factors_iff.1 ht
    obtain ⟨P₃, p₃, x, y, q, hp₃, hx, hx', hy, hy'⟩ := agreeOn_iff.1 h
    obtain ⟨Q, a, b, hab, hQ⟩ := hp₁.exists_inter hp₂
    obtain ⟨R, c, e, hce, hR⟩ := hQ.exists_inter hp₃
    have h₁ : (c ≫ a) ≫ p₁ = e ≫ p₃ := (Category.assoc _ _ _).trans hce
    have h₂ : (c ≫ b) ≫ p₂ = e ≫ p₃ := (Category.assoc _ _ _).trans (hab ▸ hce)
    have e₁ : e ≫ x = (c ≫ a) ≫ x₁ := (hx.comp e).eq (h₁ ▸ hs.comp (c ≫ a))
    have e₂ : e ≫ y = (c ≫ b) ≫ y₁ := (hy.comp e).eq (h₂ ▸ ht.comp (c ≫ b))
    exact ⟨R, e ≫ p₃, _, _, _, _, e ≫ q, hce ▸ hR, ⟨h₁ ▸ hs₀.comp (c ≫ a), hs₁.comp (c ≫ a),
      e₁ ▸ hx'.comp e⟩, h₂ ▸ ht₀.comp (c ≫ b), ht₁.comp (c ≫ b), e₂ ▸ hy'.comp e⟩
  · rintro ⟨P, p, x₀, x₁, y₀, y₁, q, hp, ⟨hs₀, hs₁, hr₁⟩, ht₀, ht₁, hr₂⟩
    obtain ⟨g, s, hs⟩ := exists_factors s₀ s₁
    obtain ⟨k, t, ht⟩ := exists_factors t₀ s₂
    refine ⟨g, k, s, t, hs, ht, ?_⟩
    obtain ⟨P₁, p₁, x₀', x₁', hp₁, hs₀', hs₁', hs⟩ := factors_iff.1 hs
    obtain ⟨P₂, p₂, y₀', y₁', hp₂, ht₀', ht₁', ht⟩ := factors_iff.1 ht
    obtain ⟨Q, a, b, hab, hQ⟩ := hp₁.exists_inter hp₂
    obtain ⟨R, c, e, hce, hR⟩ := hQ.exists_inter hp
    have h₁ : (c ≫ a) ≫ p₁ = e ≫ p := (Category.assoc _ _ _).trans hce
    have h₂ : (c ≫ b) ≫ p₂ = e ≫ p := (Category.assoc _ _ _).trans (hab ▸ hce)
    have e₁ : (c ≫ a) ≫ x₀' = e ≫ x₀ := (hs₀'.comp (c ≫ a)).eq (h₁ ▸ hs₀.comp e)
    have e₂ : (c ≫ b) ≫ y₀' = e ≫ y₀ := (ht₀'.comp (c ≫ b)).eq (h₂ ▸ ht₀.comp e)
    have e₃ : (c ≫ a) ≫ x₁' = e ≫ x₁ := (hs₁'.comp (c ≫ a)).eq (e₁ ▸ hs₁.comp e)
    have e₄ : (c ≫ b) ≫ y₁' = e ≫ y₁ := (ht₁'.comp (c ≫ b)).eq (e₂ ▸ ht₁.comp e)
    exact agreeOn_iff.2 ⟨R, e ≫ p, e ≫ x₁, e ≫ y₁, e ≫ q, hce ▸ hR,
      h₁ ▸ e₃ ▸ hs.comp (c ≫ a), hr₁.comp e, h₂ ▸ e₄ ▸ ht.comp (c ≫ b), hr₂.comp e⟩

end RefinedNotions.Structured
