/-
Closed three-manifolds glued from two open handlebodies.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold3.OpenHandlebodyEnd

/-!
# Unions of two open handlebodies

Two open handlebodies with one boundary surface `S` are glued along their ends, by running the time
backwards, to a closed oriented three-manifold.

## Main definition and result

* `Manifold3.IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v`: a manifold is glued in this way.
* `Manifold3.exists_isHandlebodyUnion`: the glued manifold exists.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S V₁ V₂ : Type} [TopologicalSpace V₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁]
  [IsManifold (𝓡 3) ∞ V₁] [TopologicalSpace V₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂]
  [IsManifold (𝓡 3) ∞ V₂]

/-- The three-manifold `M` is *the union of two open handlebodies* with the product neighbourhoods
`k₁` and `k₂` of one surface: by the maps `u` and `v` they are open in `M` and cover it, and they
meet in the ends only, where the time of the one is minus the time of the other.  The orientation is
that of the first handlebody. -/
structure IsHandlebodyUnion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (k₁ : S × ℝ → V₁)
    (k₂ : S × ℝ → V₂) (oV₁ : Manifold.Orientation (𝓡 3) V₁) (oV₂ : Manifold.Orientation (𝓡 3) V₂)
    (o : Manifold.Orientation (𝓡 3) M) (u : V₁ → M) (v : V₂ → M) : Prop where
  /-- The first handlebody is open in the manifold, with its smooth structure. -/
  isLocalDiffeomorph_fst : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u
  /-- The second handlebody is open in the manifold, with its smooth structure. -/
  isLocalDiffeomorph_snd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ v
  /-- The first map is injective. -/
  injective_fst : Injective u
  /-- The second map is injective. -/
  injective_snd : Injective v
  /-- The first map preserves the orientations. -/
  preserves_fst : oV₁.Preserves o u
  /-- The second map reverses them. -/
  reverses_snd : oV₂.Reverses o v
  /-- The handlebodies cover the manifold. -/
  exists_eq : ∀ x, (∃ y, u y = x) ∨ ∃ y, v y = x
  /-- The ends are glued by running the time backwards. -/
  apply_end : ∀ p t, u (k₁ (p, t)) = v (k₂ (p, -t))
  /-- The handlebodies meet in the ends only. -/
  exists_end : ∀ x y, u x = v y → ∃ p t, k₁ (p, t) = x ∧ k₂ (p, -t) = y

/-- The points of an end at the times up to zero. -/
theorem mem_compl_image_Ioi_iff {V : Type} {k : S × ℝ → V} (hk : Injective k) (p : S) (t : ℝ) :
    k (p, t) ∈ (k '' (univ ×ˢ Ioi 0))ᶜ ↔ t ≤ 0 := by
  rw [mem_compl_iff, hk.mem_set_image]
  simp

namespace IsHandlebodyUnion

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k₁ : S × ℝ → V₁} {k₂ : S × ℝ → V₂}
  {oV₁ : Manifold.Orientation (𝓡 3) V₁} {oV₂ : Manifold.Orientation (𝓡 3) V₂}
  {o : Manifold.Orientation (𝓡 3) M} {u : V₁ → M} {v : V₂ → M}

/-- The two handlebodies change places when the orientation is reversed. -/
theorem symm (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v) :
    IsHandlebodyUnion k₂ k₁ oV₂ oV₁ (-o) v u where
  isLocalDiffeomorph_fst := h.isLocalDiffeomorph_snd
  isLocalDiffeomorph_snd := h.isLocalDiffeomorph_fst
  injective_fst := h.injective_snd
  injective_snd := h.injective_fst
  preserves_fst := h.reverses_snd
  reverses_snd := Manifold.Orientation.reverses_neg_iff.2 h.preserves_fst
  exists_eq x := (h.exists_eq x).symm
  apply_end p t := by rw [h.apply_end, neg_neg]
  exists_end x y hxy := by
    obtain ⟨p, t, hx, hy⟩ := h.exists_end y x hxy.symm
    exact ⟨p, -t, hy, by rwa [neg_neg]⟩

/-- The first handlebody is embedded in the union. -/
theorem isEmbedding (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v) : IsEmbedding u :=
  (h.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenEmbedding_of_injective
    h.injective_fst).isEmbedding

/-- The parts of the two handlebodies at the times up to zero meet in the surface. -/
theorem mem_image_iff (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v) (h₁ : Injective k₁)
    (h₂ : Injective k₂) {x : V₁} (hx : x ∈ (k₁ '' (univ ×ˢ Ioi 0))ᶜ) :
    u x ∈ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ ↔ x ∈ k₁ '' (univ ×ˢ {0}) := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨p, t, rfl, rfl⟩ := h.exists_end x y hxy.symm
    rw [mem_compl_image_Ioi_iff h₁] at hx
    rw [mem_compl_image_Ioi_iff h₂, neg_nonpos] at hy
    exact ⟨(p, t), ⟨trivial, hx.antisymm hy⟩, rfl⟩
  · rintro ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨k₂ (p, 0), (mem_compl_image_Ioi_iff h₂ p 0).2 le_rfl, by rw [h.apply_end, neg_zero]⟩

/-- The parts of the two handlebodies at the times up to zero cover the union. -/
theorem union_eq_univ (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v) (h₁ : Injective k₁)
    (h₂ : Injective k₂) :
    u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ ∪ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.exists_eq x
  · by_cases hy : y ∈ k₁ '' (univ ×ˢ Ioi 0)
    · obtain ⟨⟨p, t⟩, ht, rfl⟩ := hy
      rw [h.apply_end]
      exact .inr ⟨_, (mem_compl_image_Ioi_iff h₂ p _).2 (neg_nonpos.2 ht.2.le), rfl⟩
    · exact .inl ⟨y, hy, rfl⟩
  · by_cases hy : y ∈ k₂ '' (univ ×ˢ Ioi 0)
    · obtain ⟨⟨p, t⟩, ht, rfl⟩ := hy
      rw [h.symm.apply_end]
      exact .inl ⟨_, (mem_compl_image_Ioi_iff h₁ p _).2 (neg_nonpos.2 ht.2.le), rfl⟩
    · exact .inr ⟨y, hy, rfl⟩

/-- Maps of the two handlebodies that agree on the glued ends are one map of the union. -/
theorem exists_desc (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v) {X : Type} {α : V₁ → X} {β : V₂ → X}
    (hαβ : ∀ p t, α (k₁ (p, t)) = β (k₂ (p, -t))) :
    ∃ e : M → X, (∀ y, e (u y) = α y) ∧ ∀ y, e (v y) = β y := by
  have hs : Surjective (Sum.elim u v) := fun x => (h.exists_eq x).elim
    (fun ⟨y, hy⟩ => ⟨.inl y, hy⟩) fun ⟨y, hy⟩ => ⟨.inr y, hy⟩
  have h1 (x : V₁) (y : V₂) (hxy : u x = v y) : α x = β y := by
    obtain ⟨p, t, rfl, rfl⟩ := h.exists_end x y hxy
    exact hαβ p t
  have h2 : (Sum.elim α β).FactorsThrough (Sum.elim u v) := by
    rintro (x | x) (y | y) hxy
    · exact congrArg α (h.injective_fst hxy)
    · exact h1 x y hxy
    · exact (h1 y x hxy.symm).symm
    · exact congrArg β (h.injective_snd hxy)
  exact ⟨fun x => Sum.elim α β (surjInv hs x), fun y => h2 (a := _) (b := .inl y) (surjInv_eq hs _),
    fun y => h2 (a := _) (b := .inr y) (surjInv_eq hs _)⟩

end IsHandlebodyUnion

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ}

/-- Running the time backwards reverses the orientation of the end. -/
private theorem preserves_flip (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    (oS.prod FloerAnalysis.Diag.lineOrientation).Preserves
      (-(oS.prod FloerAnalysis.Diag.lineOrientation)) (Prod.map id Neg.neg) := fun q => by
  rw [← Manifold.Orientation.prod_neg]
  exact (Manifold.Orientation.preservesAt_id oS q.1).prodMap
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg q.2)
      (by norm_num) _) mdifferentiableAt_id (hasDerivAt_neg q.2).differentiableAt.mdifferentiableAt

/-- **Two open handlebodies are glued to a closed three-manifold.** -/
theorem exists_isHandlebodyUnion [CompactSpace S] [Nonempty S] [T2Space V₁] [T2Space V₂]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV₁ : Manifold.Orientation (𝓡 3) V₁}
    {oV₂ : Manifold.Orientation (𝓡 3) V₂} {a b : Fin d → Circle → S} {k₁ : S × ℝ → V₁}
    {k₂ : S × ℝ → V₂} (h₁ : IsOpenHandlebody oS oV₁ a k₁) (h₂ : IsOpenHandlebody oS oV₂ b k₂) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (u : V₁ → M.carrier) (v : V₂ → M.carrier),
      IsHandlebodyUnion k₁ k₂ oV₁ oV₂ M.orientation u v := by
  let p₀ : S := Classical.arbitrary S
  have : Nonempty V₁ := ⟨k₁ (p₀, 0)⟩
  let F : (S × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ S × ℝ :=
    (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  have hF (p : S) (t : ℝ) : F (p, t) = (p, -t) := rfl
  let σ : V₁ → V₂ := extend k₁ (k₂ ∘ F) fun _ => k₂ (p₀, 0)
  have hσ : σ ∘ k₁ = k₂ ∘ F := extend_comp h₁.injective _ _
  have hσ' (p : S) (t : ℝ) : σ (k₁ (p, t)) = k₂ (p, -t) := congrFun hσ (p, t)
  obtain ⟨D, hU, hV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (I := 𝓡 3) (n := ∞) ⟨range k₁, h₁.isOpenEmbedding.isOpen_range⟩ σ
    (by
      rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
      rw [← comp_apply (f := σ), ← comp_apply (f := σ), hσ] at h
      rw [F.injective (h₂.injective h)])
    (by
      rintro _ ⟨q, rfl⟩
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (h₁.isLocalDiffeomorph q) ?_
      rw [hσ]
      exact (F.isLocalDiffeomorph q).comp (𝓡 3) V₂ (h₂.isLocalDiffeomorph _))
  have hU' (x : V₁) : x ∈ D.U ↔ x ∈ range k₁ := by rw [hU]; rfl
  have hk (p : S) (t : ℝ) : k₁ (p, t) ∈ D.U := (hU' _).2 ⟨_, rfl⟩
  have hDk (p : S) (t : ℝ) : D.σ (k₁ (p, t)) = k₂ (p, -t) := by rw [hDσ, hσ']
  have hV' (p : S) (t : ℝ) : k₂ (p, t) ∈ D.V := by
    have h := D.σ_mem _ (hk p (-t))
    rwa [hDk, neg_neg] at h
  have hDτ (p : S) (t : ℝ) : D.τ (k₂ (p, t)) = k₁ (p, -t) := by
    have h := D.τ_σ _ (hk p (-t))
    rwa [hDk, neg_neg] at h
  have hcompact : CompactSpace D.Space := by
    refine D.compactSpace h₁.isCompact h₂.isCompact (fun x => or_iff_not_imp_left.2 fun hx => ?_)
      fun y => or_iff_not_imp_left.2 fun hy => ?_
    · obtain ⟨⟨p, t⟩, ht, rfl⟩ := not_not.1 hx
      exact ⟨hk p t, hDk p t ▸ (mem_compl_image_Ioi_iff h₂.injective p _).2 (neg_nonpos.2 ht.2.le)⟩
    · obtain ⟨⟨p, t⟩, ht, rfl⟩ := not_not.1 hy
      exact ⟨hV' p t, hDτ p t ▸ (mem_compl_image_Ioi_iff h₁.injective p _).2 (neg_nonpos.2 ht.2.le)⟩
  have hT2 : T2Space D.Space := D.t2Space fun x y hx hy => by
    refine ⟨_, _, h₁.isClosed.isOpen_compl, h₂.isClosed.isOpen_compl, ?_, ?_, ?_⟩
    · exact fun ⟨q, _, hq⟩ => hx ((hU' x).2 ⟨q, hq⟩)
    · rintro ⟨⟨p, t⟩, _, rfl⟩
      exact hy (hV' p t)
    · rintro x' hx' hxU hσx
      obtain ⟨⟨p, t⟩, rfl⟩ := (hU' x').1 hxU
      rw [hDk] at hσx
      rcases le_total 0 t with ht | ht
      · exact hx' ⟨(p, t), ⟨trivial, ht⟩, rfl⟩
      · exact hσx ⟨(p, -t), ⟨trivial, neg_nonneg.2 ht⟩, rfl⟩
  have := Manifold.OpenGluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡 3) 1 := ⟨fun x hx => (hD.1 x hx).of_le (by simp),
    fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨o, ho₁, ho₂⟩ := Manifold.OpenGluing.exists_orientation hD1 oV₁ (-oV₂) (by
    rintro x hx
    obtain ⟨q, rfl⟩ := (hU' x).1 hx
    refine (h₁.preserves q).of_comp_right ?_ ((hD1.1 _ hx).mdifferentiableAt one_ne_zero)
      (h₁.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) q)
    rw [hDσ, hσ]
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 h₂.preserves _) (preserves_flip oS q)
      (h₂.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      (F.contMDiff.mdifferentiable (by simp) q))
  refine ⟨⟨D.Space, o⟩, D.inl, D.inr, Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD,
    Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD, D.inl_injective, D.inr_injective, ho₁,
    Manifold.Orientation.neg_preserves_iff.1 ho₂, fun x => ?_, fun p t => ?_, fun x y hxy => ?_⟩
  · obtain ⟨x | y, rfl⟩ := D.surjective_proj x
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · rw [← hDk, D.inr_σ (hk p t)]
  · obtain ⟨hx, rfl⟩ := D.inl_eq_inr_iff.1 hxy
    obtain ⟨⟨p, t⟩, rfl⟩ := (hU' x).1 hx
    exact ⟨p, t, rfl, (hDk p t).symm⟩

end Manifold3
