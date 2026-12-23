import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RightFactor
import Canon.Lemmas.LanglandsTheory.SegalLocal.RootedGlue

/-!
# Units of chains of two steps

Let a chain with roots map to two images, in one of which two of its steps are joined and the other
of which keeps one of the steps, and let a second chain map to both images.  An element of the root
of the other step is a unit when the product with it identifies the roots of the kept step and of
the union as these maps do.

## Main definitions and results

* `SatakeTheory.IsUnitRoot`: units, with `SatakeTheory.exists_isUnitRoot`.
* `SatakeTheory.IsUnitRoot.map_eq`: morphisms keep units.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

section Algebra

variable {R R' S T : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing T] {ε : R →+* R'}
  {σ : R →+* S} {σ' : R' →+* S} {τ : R →+* T} {τ' : R' →+* T}
  {M M₁ M₂ M₃ N N' : Type u} [AddCommGroup M] [Module R' M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module T N'] [Module.Invertible R M₂]

/-- **The unit for a product of lines**: an element of one factor by which the product is a given
identification of the other factor with the product, known after maps to two modules. -/
theorem exists_unit_tmul {β : M₂ ⊗[R] M₁ →ₗ[R] M₃} (hβ : Function.Bijective β)
    (e : ∀ r, σ' (ε r) = σ r) {μ : M₃ →ₛₗ[σ] N} (hμ : Function.Bijective μ) (s : M →ₛₗ[σ'] N)
    (e' : ∀ r, τ' (ε r) = τ r) (ν : M₂ →ₛₗ[τ] N') {t : M →ₛₗ[τ'] N'} (ht : Function.Bijective t) :
    ∃ r : M₁, ∀ y y₂ y₃, ν y₂ = t y → μ y₃ = s y → β (y₂ ⊗ₜ r) = y₃ := by
  choose θ hθ using fun y => ht.2 (ν y)
  choose κ hκ using fun y => hμ.2 (s y)
  let b := LinearEquiv.ofBijective β hβ
  let φ : M₂ →ₗ[R] M₃ :=
    { toFun := fun y => κ (θ y)
      map_add' := fun y z => hμ.1 (by
        have : θ (y + z) = θ y + θ z := ht.1 (by rw [map_add, hθ, hθ, hθ, map_add])
        rw [map_add, hκ, hκ, hκ, this, map_add])
      map_smul' := fun r y => hμ.1 (by
        have : θ (r • y) = ε r • θ y := ht.1 (by rw [map_smulₛₗ, hθ, hθ, map_smulₛₗ, e'])
        rw [map_smulₛₗ, hκ, hκ, this, map_smulₛₗ, e]
        rfl) }
  obtain ⟨r, hr, -⟩ := existsUnique_tmul_eq (b.symm.toLinearMap ∘ₗ φ)
  refine ⟨r, fun y y₂ y₃ h₂ h₃ => ?_⟩
  have e₂ : θ y₂ = y := ht.1 ((hθ y₂).trans h₂)
  have e₃ : κ y = y₃ := hμ.1 ((hκ y).trans h₃.symm)
  rw [hr, ← e₃, ← e₂]
  exact b.apply_symm_apply _

end Algebra

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B U V : RootedChainPoint.{u, w} k H X} (u : B ⟶ U) (v : B ⟶ V) (s : A ⟶ U) (t : A ⟶ V)

/-- An element of the root of a run of a chain is a **unit** when the product with it identifies
the roots of another run and of their union as the maps to images of a second chain do. -/
def IsUnitRoot {D : RootSet B.chain.operation} (r : B.root D) : Prop :=
  ∀ ⦃D' D₃ : RootSet B.chain.operation⦄ ⦃E : RootSet A.chain.operation⦄
    ⦃F : RootSet U.chain.operation⦄ ⦃F' : RootSet V.chain.operation⦄
    (hu : RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D₃ F)
    (hv : RootSet.IsComap (RootedChainPoint.Hom.chain v).operation D' F')
    (hs : RootSet.IsComap (RootedChainPoint.Hom.chain s).operation E F)
    (ht : RootSet.IsComap (RootedChainPoint.Hom.chain t).operation E F') (y : A.root E)
    (y₂ : B.root D') (y₃ : B.root D₃), v.root hv y₂ = t.root ht y → u.root hu y₃ = s.root hs y →
      (∀ h : RootSet.IsSplit D D' D₃, B.mul h (r ⊗ₜ y₂) = y₃) ∧
        ∀ h : RootSet.IsSplit D' D D₃, B.mul h (y₂ ⊗ₜ r) = y₃

variable {u v s t}

/-- **There are units**, when the images of the chains have one run. -/
theorem exists_isUnitRoot [IsIso (RootedChainPoint.Hom.chain u).map]
    [IsIso (RootedChainPoint.Hom.chain t).map] [Subsingleton (RootSet U.chain.operation)]
    [Subsingleton (RootSet V.chain.operation)] {ε : B.chain.algebra →+* A.chain.algebra}
    (e : ∀ r, (RootedChainPoint.Hom.chain s).map (ε r) = (RootedChainPoint.Hom.chain u).map r)
    (e' : ∀ r, (RootedChainPoint.Hom.chain t).map (ε r) = (RootedChainPoint.Hom.chain v).map r)
    {D D' D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D D' D₃ ∨ RootSet.IsSplit D' D D₃)
    {E : RootSet A.chain.operation} {F : RootSet U.chain.operation} {F' : RootSet V.chain.operation}
    (hu : RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D₃ F)
    (hv : RootSet.IsComap (RootedChainPoint.Hom.chain v).operation D' F')
    (hs : RootSet.IsComap (RootedChainPoint.Hom.chain s).operation E F)
    (ht : RootSet.IsComap (RootedChainPoint.Hom.chain t).operation E F') :
    ∃ r : B.root D, IsUnitRoot u v s t r := by
  have := B.invertible D'
  obtain ⟨β, hβ, h₁, h₂⟩ :
      ∃ β : B.root D' ⊗[B.chain.algebra] B.root D →ₗ[B.chain.algebra] B.root D₃,
      Function.Bijective β ∧ (∀ (h : RootSet.IsSplit D D' D₃) r y, B.mul h (r ⊗ₜ y) = β (y ⊗ₜ r)) ∧
        ∀ (h : RootSet.IsSplit D' D D₃) r y, B.mul h (y ⊗ₜ r) = β (y ⊗ₜ r) := by
    rcases h with h | h
    · exact ⟨B.mul h ∘ₗ (TensorProduct.comm _ _ _).toLinearMap,
        (B.mul_bijective h).comp (TensorProduct.comm _ _ _).bijective, fun _ _ _ => rfl,
        fun h' r y => B.mul_swap h h' r y⟩
    · exact ⟨B.mul h, B.mul_bijective h, fun h' r y => (B.mul_swap h h' y r), fun _ _ _ => rfl⟩
  obtain ⟨r, hr⟩ := exists_unit_tmul (M := A.root E) hβ e (bijective_root u hu)
    (s.root hs) e' (v.root hv) (bijective_root t ht)
  refine ⟨r, fun D'' D₃' E' G G' gu gv gs gt y y₂ y₃ hy hy' => ?_⟩
  obtain rfl := Subsingleton.elim F G
  obtain rfl := Subsingleton.elim F' G'
  obtain rfl := hu.eq_comap.trans gu.eq_comap.symm
  obtain rfl := hv.eq_comap.trans gv.eq_comap.symm
  obtain rfl := hs.eq_comap.trans gs.eq_comap.symm
  exact ⟨fun h => (h₁ h r y₂).trans (hr y y₂ y₃ hy hy'),
    fun h => (h₂ h r y₂).trans (hr y y₂ y₃ hy hy')⟩

section Squares

variable {A₁ B₁ : RootedChainPoint.{u, w} k H X} {a : A ⟶ A₁} {b : A₁ ⟶ B₁} {c : A ⟶ B} {d : B ⟶ B₁}
  (e : a ≫ b = c ≫ d) {D : RootSet A.chain.operation} {D₁ : RootSet A₁.chain.operation}
  {E₁ : RootSet B₁.chain.operation}
  (hb : RootSet.IsComap (RootedChainPoint.Hom.chain b).operation D₁ E₁)
  (ha : RootSet.IsComap (RootedChainPoint.Hom.chain a).operation D D₁)

include e hb ha in
/-- Runs over runs along a commutative square. -/
theorem isComap_of_square : RootSet.IsComap (RootedChainPoint.Hom.chain c).operation D
    (RootSet.comap (RootedChainPoint.Hom.chain d).operation E₁) := by
  have h : RootSet.IsComap (RootedChainPoint.Hom.chain (a ≫ b)).operation D E₁ := ha.comp hb
  rw [e] at h
  exact h.of_comp

include e in
/-- The maps of roots along a commutative square. -/
theorem root_root_of_square {E : RootSet B.chain.operation}
    (hc : RootSet.IsComap (RootedChainPoint.Hom.chain c).operation D E)
    (hd : RootSet.IsComap (RootedChainPoint.Hom.chain d).operation E E₁) (x : A.root D) :
    b.root hb (a.root ha x) = d.root hd (c.root hc x) :=
  (RootedChainPoint.Hom.comp_root a b (ha.comp hb) ha hb x).symm.trans
    ((root_congr e (ha.comp hb) (hc.comp hd) x).trans
      (RootedChainPoint.Hom.comp_root c d (hc.comp hd) hc hd x))

end Squares

/-- Units go to units. -/
theorem IsUnitRoot.map_eq [IsIso (RootedChainPoint.Hom.chain u).map]
    [IsIso (RootedChainPoint.Hom.chain t).map] {D : RootSet B.chain.operation} {r : B.root D}
    (hr : IsUnitRoot u v s t r) {A₁ B₁ U₁ V₁ : RootedChainPoint.{u, w} k H X} {u₁ : B₁ ⟶ U₁}
    {v₁ : B₁ ⟶ V₁} {s₁ : A₁ ⟶ U₁} {t₁ : A₁ ⟶ V₁} {D₁ D' D₃ : RootSet B₁.chain.operation}
    {r₁ : B₁.root D₁} (hr₁ : IsUnitRoot u₁ v₁ s₁ t₁ r₁) {a : A ⟶ A₁} {b : B ⟶ B₁} {p : U ⟶ U₁}
    {q : V ⟶ V₁} (hu : b ≫ u₁ = u ≫ p) (hv : b ≫ v₁ = v ≫ q) (hs : a ≫ s₁ = s ≫ p)
    (ht : a ≫ t₁ = t ≫ q) (hb : RootSet.IsComap (RootedChainPoint.Hom.chain b).operation D D₁)
    (h : RootSet.IsSplit D₁ D' D₃ ∨ RootSet.IsSplit D' D₁ D₃) {E : RootSet A₁.chain.operation}
    {F : RootSet U₁.chain.operation} {F' : RootSet V₁.chain.operation}
    (gu : RootSet.IsComap (RootedChainPoint.Hom.chain u₁).operation D₃ F)
    (gv : RootSet.IsComap (RootedChainPoint.Hom.chain v₁).operation D' F')
    (gs : RootSet.IsComap (RootedChainPoint.Hom.chain s₁).operation E F)
    (gt : RootSet.IsComap (RootedChainPoint.Hom.chain t₁).operation E F') :
    b.root hb r = r₁ := by
  have := B₁.invertible D'
  have hD' := RootSet.isComap_comap (RootedChainPoint.Hom.chain b).operation D'
  have hD₃ := RootSet.isComap_comap (RootedChainPoint.Hom.chain b).operation D₃
  have hE := RootSet.isComap_comap (RootedChainPoint.Hom.chain a).operation E
  have hF := RootSet.isComap_comap (RootedChainPoint.Hom.chain p).operation F
  have hF' := RootSet.isComap_comap (RootedChainPoint.Hom.chain q).operation F'
  have ku := isComap_of_square hu gu hD₃
  have kv := isComap_of_square hv gv hD'
  have ks := isComap_of_square hs gs hE
  have kt := isComap_of_square ht gt hE
  have key (y₂ : B.root (RootSet.comap (RootedChainPoint.Hom.chain b).operation D')) :
      b.root hD' y₂ ⊗ₜ b.root hb r = b.root hD' y₂ ⊗ₜ[B₁.chain.algebra] r₁ := by
    obtain ⟨y, hy⟩ := (bijective_root t kt).2 (v.root kv y₂)
    obtain ⟨y₃, hy₃⟩ := (bijective_root u ku).2 (s.root ks y)
    have h₁ := hr ku kv ks kt y y₂ y₃ hy.symm hy₃
    have h₂ := hr₁ gu gv gs gt (a.root hE y) (b.root hD' y₂) (b.root hD₃ y₃)
      ((root_root_of_square hv gv hD' kv hF' y₂).trans ((congrArg (q.root hF') hy.symm).trans
        (root_root_of_square ht gt hE kt hF' y).symm))
      ((root_root_of_square hu gu hD₃ ku hF y₃).trans ((congrArg (p.root hF) hy₃).trans
        (root_root_of_square hs gs hE ks hF y).symm))
    rcases h with h | h
    · refine (TensorProduct.comm _ _ _).injective ((B₁.mul_bijective h).1 ?_)
      exact (b.root_mul hb hD' hD₃ (h.comap hb hD' hD₃) h r y₂).symm.trans
        ((congrArg (b.root hD₃) (h₁.1 _)).trans (h₂.1 h).symm)
    · refine (B₁.mul_bijective h).1 ?_
      exact (b.root_mul hD' hb hD₃ (h.comap hD' hb hD₃) h y₂ r).symm.trans
        ((congrArg (b.root hD₃) (h₁.2 _)).trans (h₂.2 h).symm)
  exact tmul_left_cancel (RootedChainPoint.Hom.span_root b hD') key

end Roots

end SatakeTheory

end
