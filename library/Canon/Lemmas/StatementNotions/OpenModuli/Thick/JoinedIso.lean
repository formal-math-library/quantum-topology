/-
Thick surfaces with filling systems that are joined by families are smoothly isomorphic.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlagSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Outer
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.OuterOrientation

/-!
# Joined surfaces are smoothly isomorphic

Two thick oriented surfaces with filling systems that belong to one component of the moduli space
are identified by a smooth isomorphism that carries the orientation and the filling systems.  The
surfaces between them need not be thick, but their identifications respect the parts of the collars
that do not depend on the parameter.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.IsOuterIso`: the diffeomorphisms that respect these parts
  of the collars.

## Main results

* `StatementNotions.OpenModuli.exists_isSmoothIso_of_joined`
-/

open CategoryTheory Simplicial ChainFactorization Set Function
open scoped Manifold Prod

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {P : Type} [Preorder P]
  {x y z : FlaggedFamily (orientationTheory L) α β 0 P}

/-- The members of a family of surfaces have the same orientation. -/
theorem SurfaceFamily.isSmoothEmbedding_comap {m n : ℕ} (X : SurfaceFamily α β n)
    (θ η : Fin (m + 1) → Fin (n + 1)) :
    IsSmoothEmbedding (X.comap θ) (X.comap η) fun _ (x : X.carrier) => x := by
  have key : ∀ (b b' : ExtendedSimplex n) (x : X.carrier) (v : TangentSpace (𝓡∂ 2) x),
      ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x (X.J b x v) =
        s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x v +
          t • X.J b' x (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x v) := fun b b' x v => by
    rw [show mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x = .id ℝ _ from mfderiv_id]
    exact X.isComplexFamily.oriented (X.isComplexFamily.comp_self b' x) (b₀ := b')
      (fun v => ⟨0, 1, one_pos, by simp⟩) b v
  exact ⟨.refl _, fun b x v => key _ _ x v, fun b x y e => congrArg X.label (Subtype.ext e.symm)⟩

/-- A diffeomorphism of surfaces over a point that respects orientations, labels, filling systems
and the parts of the collars that do not depend on the parameter of a family. -/
structure FlaggedFamily.IsOuterIso (x y : FlaggedFamily (orientationTheory L) α β 0 P)
    (ψ : C(x.surface.carrier, y.surface.carrier)) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding x.surface y.surface fun _ => ψ
  surjective : Surjective ψ
  incoming : ∀ i z, radius z < 2 →
    ψ (x.surface.incoming i default z) = y.surface.incoming i default z
  outgoing : ∀ j z, 4 < radius z →
    ψ (x.surface.outgoing j default z) = y.surface.outgoing j default z
  carriesOuter : CarriesOuter ψ x.orientation y.orientation
  flag_eq : ∀ k, y.flag k = isSmoothEmbedding.isEmbeddingFamily.arcs '' x.flag k

namespace FlaggedFamily

theorem IsOuterIso.trans {ψ : C(x.surface.carrier, y.surface.carrier)}
    {χ : C(y.surface.carrier, z.surface.carrier)} (h : IsOuterIso x y ψ) (h' : IsOuterIso y z χ) :
    IsOuterIso x z (χ.comp ψ) where
  isSmoothEmbedding := h'.isSmoothEmbedding.comp h.isSmoothEmbedding
  surjective := h'.surjective.comp h.surjective
  incoming i z hz := (congrArg χ (h.incoming i z hz)).trans (h'.incoming i z hz)
  outgoing i z hz := (congrArg χ (h.outgoing i z hz)).trans (h'.outgoing i z hz)
  carriesOuter := h'.carriesOuter.comp h.carriesOuter
  flag_eq k := by
    rw [h'.flag_eq, h.flag_eq, h.isSmoothEmbedding.isEmbeddingFamily.image_arcs_comp]
    exact fun _ _ => rfl

theorem IsIso.isOuterIso {φ} (h : IsIso x y φ) :
    IsOuterIso x y ⟨φ default, (h.1.isEmbeddingFamily.isOpenEmbedding _).continuous⟩ := by
  have e : (fun _ => φ default) = φ := funext fun b => congrArg φ (Subsingleton.elim _ _)
  obtain ⟨h, ho, hf⟩ := h
  have h' := h.isSmoothEmbedding
  rw [← e] at h'
  have h'' : h'.isEmbeddingFamily.arcs = h.isEmbeddingFamily.arcs := by
    congr
  exact ⟨h', h.surjective _, fun i z _ => h.incoming i _ z, fun i z _ => h.outgoing i _ z,
    Carries.carriesOuter h ho, fun k => by rw [hf, h'']⟩

/-- The members of a family over an interval are identified by the identity. -/
theorem isOuterIso_pull (h : FlaggedFamily (orientationTheory L) α β n P)
    (θ η : Fin 1 → Fin (n + 1)) :
    IsOuterIso (h.pull θ .id) (h.pull η .id) (ContinuousMap.id h.surface.carrier) := by
  have hid := isSmoothEmbedding_comap h.surface θ η
  exact ⟨hid, surjective_id, fun i z hz => (h.surface.isCollar_incoming i).eq_of_mem _ _ hz,
    fun j z hz => (h.surface.isCollar_outgoing j).eq_of_mem _ _ hz,
    carriesOuter_comap h.orientation θ η, fun k =>
    (hid.isEmbeddingFamily.image_arcs_eq_self (fun _ _ => rfl) _).symm⟩

theorem IsOuterIso.exists_symm {ψ : C(x.surface.carrier, y.surface.carrier)}
    (h : IsOuterIso x y ψ) : ∃ χ, IsOuterIso y x χ := by
  obtain ⟨χ, hχ, hψ, -⟩ := h.isSmoothEmbedding.exists_desc h.isSmoothEmbedding
    (fun b y => .inl (h.surjective y)) (.refl _) (.refl _)
    fun b x y => (h.isSmoothEmbedding.injective b).eq_iff
  obtain ⟨χ, rfl⟩ : ∃ χ' : C(y.surface.carrier, x.surface.carrier), χ = fun _ => ⇑χ' :=
    ⟨⟨χ default, (hχ.isEmbeddingFamily.isOpenEmbedding _).continuous⟩, funext fun b => by
      exact congrArg χ (Subsingleton.elim b default)⟩
  have hψ' : ∀ x, χ (ψ x) = x := hψ default
  refine ⟨χ, hχ, fun x => ⟨_, hψ' x⟩, fun i z hz => ?_, fun i z hz => ?_, ?_, fun k => ?_⟩
  · rw [← h.incoming i z hz, hψ']
  · rw [← h.outgoing i z hz, hψ']
  · refine h.carriesOuter.symm hψ' (fun y => ?_) fun y hy => ?_
    · obtain ⟨x, rfl⟩ := h.surjective y
      rw [hψ']
    · obtain ⟨k, z, hz, rfl⟩ := (mem_outerPart default).1 hy
      exact (mem_outerPart default).2 ⟨k, z, hz, by rw [← h.outgoing k z hz, hψ']⟩
  · rw [h.flag_eq, h.isSmoothEmbedding.isEmbeddingFamily.image_arcs_comp _ (.refl _) fun _ x =>
      (hψ' x).symm, IsEmbeddingFamily.image_arcs_eq_self _ fun _ _ => rfl]

/-- The collars of thick surfaces can be straightened. -/
theorem IsOuterIso.exists_isSmoothIso {ψ : C(x.surface.carrier, y.surface.carrier)}
    (h : IsOuterIso x y ψ) (hx : x.surface.IsThick) (hy : y.surface.IsThick) :
    ∃ φ, ∃ h : IsSmoothIso x.surface y.surface φ, Carries φ x.orientation y.orientation ∧
      ∀ k, y.flag k = h.isEmbeddingFamily.arcs '' x.flag k := by
  obtain ⟨φ, hφ, F, h₀, h₁, hb, -, ho⟩ := hx.exists_isSmoothIso_homotopy hy h.isSmoothEmbedding
    h.surjective h.incoming h.outgoing
  refine ⟨fun _ => φ, hφ, h.carriesOuter.carries hφ.isPairIso F h₀ h₁ fun t x hx => ?_,
    fun k => ?_⟩
  · obtain ⟨k, z, hz, rfl⟩ := (mem_outerPart default).1 hx
    exact ⟨k, z, (ho t k z hz).symm⟩
  · rw [h.flag_eq]
    congr 1
    exact funext fun A => ArcClass.map_eq_map_of_homotopy F h₀ h₁ hb A
      (hf := by exact fun z hz => h₀ z ▸ hb 0 z hz) (hg := by
        exact fun z hz => (h₁ z).subst (motive := (· ∈ (𝓡∂ 2).boundary _)) (hb 1 z hz))

end FlaggedFamily

section Joined

variable {α β : OpenBoundary L} {x y : FlaggedFamily (orientationTheory L) α.1 β.1 0 P}

theorem exists_isOuterIso_of_joined
    (h : (flagSystem (orientationTheory L)).joined α β (.of P) x y) :
    ∃ ψ, FlaggedFamily.IsOuterIso x y ψ := by
  induction h with
  | rel x y h =>
    obtain ⟨h, ⟨φ, h₁⟩, φ', h₀⟩ := h
    obtain ⟨χ, hχ⟩ := h₀.isOuterIso.exists_symm
    exact ⟨_, (h₁.isOuterIso.trans (FlaggedFamily.isOuterIso_pull h _ _)).trans hχ⟩
  | refl x => exact ⟨_, (FlaggedFamily.IsIso.refl x).isOuterIso⟩
  | symm x y _ ih => exact ih.choose_spec.exists_symm
  | trans x y z _ _ ih ih' => exact ⟨_, ih.choose_spec.trans ih'.choose_spec⟩

/-- **Thick surfaces with filling systems** that belong to one component are smoothly isomorphic. -/
theorem exists_isSmoothIso_of_joined
    (h : (flagSystem (orientationTheory L)).joined α β (.of P) x y) (hx : x.surface.IsThick)
    (hy : y.surface.IsThick) :
    ∃ φ, ∃ h : IsSmoothIso x.surface y.surface φ, Carries φ x.orientation y.orientation ∧
      ∀ k, y.flag k = h.isEmbeddingFamily.arcs '' x.flag k :=
  (exists_isOuterIso_of_joined h).choose_spec.exists_isSmoothIso hx hy

end Joined

end StatementNotions.OpenModuli
