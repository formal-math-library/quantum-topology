/-
Relabelling maps of Chekhov–Fock algebras: composition, and compatibility with the embeddings
induced by gluings.
-/
import Canon.Lemmas.QuantumTrace.Naturality.Relabel
import Canon.Lemmas.QuantumTrace.GluingHom

/-!
# Relabelling and gluing of Chekhov–Fock algebras

The relabelling map `Skein.ChekhovFock.relabel` of Chekhov–Fock algebras sends the monomial with
exponent `k` to the monomial with exponent `k ∘ σ.symm`, for the bijection `σ` of the edges.
So the relabelling map of the identity is the identity, relabelling maps compose, and they
commute with the embeddings of Chekhov–Fock algebras induced by gluings of triangulated
surfaces, when the bijections of the edges of the pieces and of the glued surfaces correspond
under the maps of edges of the gluings.

## Main results

* `Skein.ChekhovFock.linearMap_ext_monomial`: linear maps that agree on the monomials are
  equal.
* `Skein.ChekhovFock.relabel_refl`, `Skein.ChekhovFock.relabel_relabel`: the relabelling map of
  the identity, and the composite of two relabelling maps.
* `Surface.IdealTriangulation.Gluing.chekhovFockHom_relabel`: relabelling and the embedding of
  a gluing of two surfaces.
* `Surface.IdealTriangulation.SelfGluing.chekhovFockHom_relabel`,
  `Surface.IdealTriangulation.SelfGluing.coe_balancedHom_relabel`: relabelling and the
  embeddings of a self-gluing.
-/

open scoped TensorProduct

namespace Skein.ChekhovFock

variable {R : Type*} [CommRing R] {F F' F'' E E' E'' : Type*} [Fintype F] [Fintype F']
  [Fintype F''] (w : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E')
  (side'' : F'' → Fin 3 → E'')

/-- Two linear maps out of a Chekhov–Fock algebra that agree on all the monomials are equal. -/
theorem linearMap_ext_monomial {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : ChekhovFock R w side →ₗ[R] M}
    (h : ∀ k : E → ℤ, φ (monomial w side k) = ψ (monomial w side k)) : φ = ψ :=
  QuantumTorus.linearMap_ext fun k => by
    rw [← monomial_eq_e]
    exact h k

/-- The relabelling map depends on the bijection of the edges only. -/
theorem relabel_congr {σ σ₂ : E ≃ E'} (hσ : σ = σ₂) (τ τ₂ : F ≃ F') (r r₂ : F → Fin 3)
    (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k))
    (h₂ : ∀ f k, side' (τ₂ f) (k + r₂ f) = σ₂ (side f k)) :
    relabel (R := R) w side side' σ τ r h = relabel w side side' σ₂ τ₂ r₂ h₂ := by
  subst hσ
  rfl

/-- The relabelling map of the identity of the edges is the identity. -/
theorem relabel_refl (τ : F ≃ F) (r : F → Fin 3)
    (h : ∀ f k, side (τ f) (k + r f) = Equiv.refl E (side f k)) (x : ChekhovFock R w side) :
    relabel w side side (Equiv.refl E) τ r h x = x := by
  have hlin : (relabel (R := R) w side side (Equiv.refl E) τ r h).toLinearMap = LinearMap.id :=
    linearMap_ext_monomial w side fun k => by
      rw [AlgHom.toLinearMap_apply, relabel_monomial, LinearMap.id_apply]
      rfl
  exact LinearMap.congr_fun hlin x

/-- **Relabelling maps compose**: relabelling through `σ` and then through `σ'` is relabelling
through their composite. -/
theorem relabel_relabel (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k)) (σ' : E' ≃ E'') (τ' : F' ≃ F'')
    (r' : F' → Fin 3) (h' : ∀ f k, side'' (τ' f) (k + r' f) = σ' (side' f k)) (τ'' : F ≃ F'')
    (r'' : F → Fin 3) (h'' : ∀ f k, side'' (τ'' f) (k + r'' f) = (σ.trans σ') (side f k))
    (x : ChekhovFock R w side) :
    relabel w side' side'' σ' τ' r' h' (relabel w side side' σ τ r h x) =
      relabel w side side'' (σ.trans σ') τ'' r'' h'' x := by
  have hlin : (relabel (R := R) w side' side'' σ' τ' r' h').toLinearMap ∘ₗ
        (relabel w side side' σ τ r h).toLinearMap =
      (relabel w side side'' (σ.trans σ') τ'' r'' h'').toLinearMap :=
    linearMap_ext_monomial w side fun k => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, relabel_monomial, relabel_monomial, relabel_monomial]
      rfl
  exact LinearMap.congr_fun hlin x

omit [Fintype F] [Fintype F'] in
/-- If the faces of `side'` are those of `side` re-indexed, then the faces of `side` are those
of `side'` re-indexed through the inverse bijections. -/
theorem relabelSide_symm {σ : E ≃ E'} {τ : F ≃ F'} {r : F → Fin 3}
    (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k)) (f : F') (k : Fin 3) :
    side (τ.symm f) (k + -r (τ.symm f)) = σ.symm (side' f k) := by
  rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply, neg_add_cancel_right]

end Skein.ChekhovFock

namespace Surface.IdealTriangulation

open Skein

universe u v t u' v' t'

variable {R : Type*} [CommRing R]

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}
  {S₁' S₂' S' : Type u'} [TopologicalSpace S₁'] [TopologicalSpace S₂'] [TopologicalSpace S']
  {F₁' F₂' F' : Type v'} [Fintype F₁'] [Fintype F₂'] [Fintype F'] {E₁' E₂' E' : Type t'}
  {T₁' : IdealTriangulation S₁' F₁' E₁'} {T₂' : IdealTriangulation S₂' F₂' E₂'}
  {T' : IdealTriangulation S' F' E'}

/-- **Relabelling commutes with the embedding of a gluing.**  Let two gluings of two
triangulated surfaces be given, and relabellings between the first pieces, between the second
pieces and between the glued surfaces, whose bijections of the edges correspond under the maps
of edges of the gluings.  Then the embedding of the second gluing, after the relabelling map of
the glued surfaces, is the tensor product of the relabelling maps of the pieces after the
embedding of the first gluing. -/
theorem Gluing.chekhovFockHom_relabel (G : Gluing T₁ T₂ T) (G' : Gluing T₁' T₂' T') (w : Rˣ)
    (σ₁ : E₁ ≃ E₁') (τ₁ : F₁ ≃ F₁') (r₁ : F₁ → Fin 3)
    (h₁ : ∀ f k, T₁'.side (τ₁ f) (k + r₁ f) = σ₁ (T₁.side f k))
    (σ₂ : E₂ ≃ E₂') (τ₂ : F₂ ≃ F₂') (r₂ : F₂ → Fin 3)
    (h₂ : ∀ f k, T₂'.side (τ₂ f) (k + r₂ f) = σ₂ (T₂.side f k))
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k))
    (hσ₁ : ∀ a, σ (G.edgeMap₁ a) = G'.edgeMap₁ (σ₁ a))
    (hσ₂ : ∀ a, σ (G.edgeMap₂ a) = G'.edgeMap₂ (σ₂ a)) (x : ChekhovFock R w T.side) :
    G'.chekhovFockHom w (ChekhovFock.relabel w T.side T'.side σ τ r h x) =
      TensorProduct.map (ChekhovFock.relabel w T₁.side T₁'.side σ₁ τ₁ r₁ h₁).toLinearMap
        (ChekhovFock.relabel w T₂.side T₂'.side σ₂ τ₂ r₂ h₂).toLinearMap
        (G.chekhovFockHom w x) := by
  have e₁ : ∀ k : E → ℤ, (k ∘ σ.symm) ∘ G'.edgeMap₁ = (k ∘ G.edgeMap₁) ∘ σ₁.symm := fun k =>
    funext fun a => by
      simp only [Function.comp_apply]
      rw [(Equiv.symm_apply_eq σ).2 (by rw [hσ₁, Equiv.apply_symm_apply])]
  have e₂ : ∀ k : E → ℤ, (k ∘ σ.symm) ∘ G'.edgeMap₂ = (k ∘ G.edgeMap₂) ∘ σ₂.symm := fun k =>
    funext fun a => by
      simp only [Function.comp_apply]
      rw [(Equiv.symm_apply_eq σ).2 (by rw [hσ₂, Equiv.apply_symm_apply])]
  have hlin : (G'.chekhovFockHom (R := R) w).toLinearMap ∘ₗ
        (ChekhovFock.relabel w T.side T'.side σ τ r h).toLinearMap =
      TensorProduct.map (ChekhovFock.relabel w T₁.side T₁'.side σ₁ τ₁ r₁ h₁).toLinearMap
        (ChekhovFock.relabel w T₂.side T₂'.side σ₂ τ₂ r₂ h₂).toLinearMap ∘ₗ
          (G.chekhovFockHom (R := R) w).toLinearMap :=
    ChekhovFock.linearMap_ext_monomial w T.side fun k => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ChekhovFock.relabel_monomial,
        G'.chekhovFockHom_monomial, G.chekhovFockHom_monomial, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ChekhovFock.relabel_monomial,
        ChekhovFock.relabel_monomial, e₁, e₂]
  exact LinearMap.congr_fun hlin x

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S]
  {F₁ F : Type v} [Fintype F₁] [Fintype F] {E₁ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  {S₁' S' : Type u'} [TopologicalSpace S₁'] [TopologicalSpace S']
  {F₁' F' : Type v'} [Fintype F₁'] [Fintype F'] {E₁' E' : Type t'}
  {T₁' : IdealTriangulation S₁' F₁' E₁'} {T' : IdealTriangulation S' F' E'}

/-- **Relabelling commutes with the embedding of a self-gluing.**  Let two self-gluings be
given, and relabellings between the two surfaces that are glued and between the two glued
surfaces, whose bijections of the edges correspond under the maps of edges of the self-gluings.
Then the embedding of the second self-gluing, after the relabelling map of the glued surfaces,
is the relabelling map of the surfaces that are glued after the embedding of the first
self-gluing. -/
theorem SelfGluing.chekhovFockHom_relabel (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (w : Rˣ) (σ₁ : E₁ ≃ E₁') (τ₁ : F₁ ≃ F₁') (r₁ : F₁ → Fin 3)
    (h₁ : ∀ f k, T₁'.side (τ₁ f) (k + r₁ f) = σ₁ (T₁.side f k))
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k))
    (hσ : ∀ a, σ (G.edgeMap a) = G'.edgeMap (σ₁ a)) (x : ChekhovFock R w T.side) :
    G'.chekhovFockHom w (ChekhovFock.relabel w T.side T'.side σ τ r h x) =
      ChekhovFock.relabel w T₁.side T₁'.side σ₁ τ₁ r₁ h₁ (G.chekhovFockHom w x) := by
  have e : ∀ k : E → ℤ, (k ∘ σ.symm) ∘ G'.edgeMap = (k ∘ G.edgeMap) ∘ σ₁.symm := fun k =>
    funext fun a => by
      simp only [Function.comp_apply]
      rw [(Equiv.symm_apply_eq σ).2 (by rw [hσ, Equiv.apply_symm_apply])]
  have hlin : (G'.chekhovFockHom (R := R) w).toLinearMap ∘ₗ
        (ChekhovFock.relabel w T.side T'.side σ τ r h).toLinearMap =
      (ChekhovFock.relabel w T₁.side T₁'.side σ₁ τ₁ r₁ h₁).toLinearMap ∘ₗ
        (G.chekhovFockHom (R := R) w).toLinearMap :=
    ChekhovFock.linearMap_ext_monomial w T.side fun k => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        ChekhovFock.relabel_monomial, G'.chekhovFockHom_monomial, G.chekhovFockHom_monomial,
        ChekhovFock.relabel_monomial, e]
  exact LinearMap.congr_fun hlin x

/-- **Relabelling commutes with the map of balanced algebras of a self-gluing.**  In the
situation of `Surface.IdealTriangulation.SelfGluing.chekhovFockHom_relabel`, if a balanced
element `y'` of the second glued surface is the image of a balanced element `y` of the first
one under the relabelling map, then the image of `y'` under the map of balanced algebras of the
second self-gluing is the image, under the relabelling map of the surfaces that are glued, of
the image of `y` under the map of balanced algebras of the first self-gluing. -/
theorem SelfGluing.coe_balancedHom_relabel (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (w : Rˣ) (σ₁ : E₁ ≃ E₁') (τ₁ : F₁ ≃ F₁') (r₁ : F₁ → Fin 3)
    (h₁ : ∀ f k, T₁'.side (τ₁ f) (k + r₁ f) = σ₁ (T₁.side f k))
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k))
    (hσ : ∀ a, σ (G.edgeMap a) = G'.edgeMap (σ₁ a)) {y : ChekhovFock.balanced (R := R) w T.side}
    {y' : ChekhovFock.balanced (R := R) w T'.side}
    (hy : (y' : ChekhovFock R w T'.side) =
      ChekhovFock.relabel w T.side T'.side σ τ r h (y : ChekhovFock R w T.side)) :
    (G'.balancedHom w y' : ChekhovFock R w T₁'.side) =
      ChekhovFock.relabel w T₁.side T₁'.side σ₁ τ₁ r₁ h₁
        (G.balancedHom w y : ChekhovFock R w T₁.side) := by
  rw [G'.coe_balancedHom, G.coe_balancedHom, hy,
    G.chekhovFockHom_relabel G' w σ₁ τ₁ r₁ h₁ σ τ r h hσ]

end SelfGluing

end Surface.IdealTriangulation
