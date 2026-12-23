/-
Carrying the skein module of arcs and links along an open embedding of surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.RogerYang

/-!
# Embeddings and skein modules of arcs and links

A smooth injective map `e : Sbar' → Sbar` which preserves orientations carries the generalized
framed links with ends over the points which `e` sends to `V`, and the four local configurations,
to those of `Sbar`.  So it induces a linear map of skein modules.

## Main results

* `Skein.RogerYang.IsLinkParam.comp_embedding`: the image of a parametrised link.
* `Skein.RogerYang.exists_linearMap_embedding`: the map of skein modules.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {Sbar' : Type*} [TopologicalSpace Sbar'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar']
  [IsManifold (𝓡 2) ∞ Sbar'] [T2Space Sbar'] {V' : Set Sbar'} {e : Sbar' → Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {o' : Manifold.Orientation (𝓡 2) Sbar'}

omit [T2Space Sbar] [T2Space Sbar'] in
theorem preserves_prodMap_id (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (ho : o'.Preserves o e) :
    (thickenedOrientation o').Preserves (thickenedOrientation o) (Prod.map e (id : ℝ → ℝ)) :=
  ho.prodMap (Manifold.Orientation.preservesAt_id _) (he.mdifferentiable (by simp))
    mdifferentiable_id

omit [T2Space Sbar] [T2Space Sbar'] in
/-- An embedding carries parametrised links to parametrised links. -/
theorem IsLinkParam.comp_embedding (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hi : Injective e)
    (ho : o'.Preserves o e) (hV : ∀ x, e x ∈ V ↔ x ∈ V') {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar' × ℝ} {a : Fin m → ℝ × ℝ → Sbar' × ℝ} (h : IsLinkParam V' c a) :
    IsLinkParam V (fun i => Prod.map e id ∘ c i) (fun j => Prod.map e id ∘ a j) := by
  obtain ⟨hc, hcV, hsm, hinj, hemb, hmem, hvert, hmono, hdisj⟩ := h
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map e (id : ℝ → ℝ)) := he.prodMap contMDiff_id
  have hgi : Injective (Prod.map e (id : ℝ → ℝ)) := hi.prodMap injective_id
  have hgd := injective_mfderiv_of_preserves (preserves_prodMap_id he ho)
  refine ⟨hc.comp_of_injOn hg hgi.injOn (fun y _ => hgd y)
      fun y _ => BoundarylessManifold.isInteriorPoint, ?_,
    fun j => hg.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' h => hemb j j' p hp p' hp' (hgi h),
    fun j p hp => (hV _).trans (hmem j p hp),
    fun j t ht s hs => congrArg e (hvert j t ht s hs), hmono, ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨y, hy, rfl⟩ h
    exact hcV y hy ((hV _).1 h)
  · rw [mfderiv_comp_mfderivWithin p (hg.mdifferentiable (by simp) _)
      ((hsm j p hp).mdifferentiableWithinAt (by simp))
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hgd _).comp (hinj j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hgi).2 hdisj

/-- The linear map of skein modules given by an embedding. -/
theorem exists_linearMap_embedding (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hi : Injective e)
    (ho : o'.Preserves o e) (hV : ∀ x, e x ∈ V ↔ x ∈ V') (R : Type*) [CommRing R] (s : Rˣ)
    {u : V → Rˣ} {u' : V' → Rˣ} (hu : ∀ (v : V') (h : e v ∈ V), u ⟨e v, h⟩ = u' v) :
    ∃ g : SkeinModule o' R s u' →ₗ[R] SkeinModule o R s u, ∀ (L : Link V') (K : Link V),
      K.1 = Prod.map e id '' L.1 → g (SkeinModule.mk o' R s u' L) = SkeinModule.mk o R s u K := by
  set E : Sbar' × ℝ → Sbar × ℝ := Prod.map e id with hE
  have hEi : Injective E := hi.prodMap injective_id
  have hEs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ E := he.prodMap contMDiff_id
  have hEo := preserves_prodMap_id he ho
  let F : Link V' → Link V := fun L => ⟨E '' L.1, by
    obtain ⟨n, m, c, a, h, eq⟩ := L.2
    exact ⟨n, m, _, _, h.comp_embedding he hi ho hV, by rw [eq, TangleStack.bandSystemSet_comp]⟩⟩
  have hF : ∀ L L' : Link V', L.IsotopicB L' → (F L).IsotopicB (F L') := by
    rintro L L' ⟨n, m, c, a, ⟨hc, ha⟩, hp, e0, e1⟩
    exact ⟨n, m, fun u i => E ∘ c u i, fun u j => E ∘ a u j,
      ⟨fun i => hEs.comp (hc i), fun j => hEs.comp_contMDiffOn (ha j)⟩,
      fun u hu => (hp u hu).comp_embedding he hi ho hV,
      by rw [TangleStack.bandSystemSet_comp]; exact congrArg (E '' ·) e0,
      by rw [TangleStack.bandSystemSet_comp]; exact congrArg (E '' ·) e1⟩
  let Q : LinkClass V' → LinkClass V := Quot.map F hF
  have hinter : ∀ {L : Link V'} {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ}
      {P : Set (EuclideanSpace ℝ (Fin 3))}, L.1 ∩ φ '' standardBall = φ '' P →
      (F L).1 ∩ (E ∘ φ) '' standardBall = (E ∘ φ) '' P := by
    intro L φ P h
    rw [image_comp, image_comp, ← h, image_inter hEi]
  have hdiff : ∀ {L L' : Link V'} {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ},
      L.1 \ φ '' standardBall = L'.1 \ φ '' standardBall →
      (F L).1 \ (E ∘ φ) '' standardBall = (F L').1 \ (E ∘ φ) '' standardBall := by
    intro L L' φ h
    show E '' L.1 \ _ = E '' L'.1 \ _
    rw [image_comp, ← image_sdiff hEi, ← image_sdiff hEi, h]
  have hpunct : ∀ {v : Sbar'} {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ},
      IsPunctureBall o' V' v φ → IsPunctureBall o V (e v) (E ∘ φ) := by
    rintro v φ ⟨hb, ψ, h, hh, hψ, hp, hφ⟩
    exact ⟨hb.comp hEs hEi hEo, e ∘ ψ, h, hh, congrArg e hψ, fun p => congrArg E (hp p),
      fun p hp => (hV _).trans (hφ p hp)⟩
  have hsingle : ∀ L : Link V', Finsupp.lmapDomain R R Q (Finsupp.single (LinkClass.mk L) (1 : R)) =
      Finsupp.single (LinkClass.mk (F L)) 1 := fun L => Finsupp.mapDomain_single
  have hle : Submodule.span R (relators o' R s u') ≤
      (Submodule.span R (relators o R s u)).comap (Finsupp.lmapDomain R R Q) := by
    refine Submodule.span_le.2 ?_
    rintro x (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩) <;> refine Submodule.mem_comap.2 ?_ <;>
      simp only [map_sub, map_add, map_smul, hsingle]
    · obtain ⟨φ, hφ, hφV, ⟨n, m, c, a, hca, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
      have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
          IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
            IsCrossStrip (fun i => E ∘ c i) (E ∘ φ) σ ∨
              IsArcCrossStrip (fun j => E ∘ a j) (E ∘ φ) σ := by
        rintro σ (⟨i, t₀, k, r, h1, h2, h3⟩ | ⟨j, t₀, k, r, h1, h2, h3⟩)
        · exact .inl ⟨i, t₀, k, r, h1, h2, fun t ht s hs => congrArg E (h3 t ht s hs)⟩
        · exact .inr ⟨j, t₀, k, r, h1, h2, fun t ht s hs => ⟨(h3 t ht s hs).1, (h3 t ht s hs).2.1,
            congrArg E (h3 t ht s hs).2.2⟩⟩
      refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨_, _, _, ⟨E ∘ φ,
        hφ.comp hEs hEi hEo, fun p hp h => hφV p hp ((hV _).1 h),
        ⟨n, m, _, _, hca.comp_embedding he hi ho hV, ?_, hcross _ hover, hcross _ hunder⟩,
        hinter e1, hinter e2, hinter e3, hdiff e4, hdiff e5⟩, rfl⟩)))
      show E '' Lp.1 = _
      rw [hLp, TangleStack.bandSystemSet_comp]
    · obtain ⟨φ, hφ, e1, e2, e3, e4, e5⟩ := h
      rw [← hu v ((hV _).2 v.2)]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨⟨e v, (hV _).2 v.2⟩, _, _, _,
        ⟨E ∘ φ, hpunct hφ, hinter e1, hinter e2, hinter e3, hdiff e4, hdiff e5⟩, rfl⟩)))
    · obtain ⟨φ, hφ, hφV, hd, hL'⟩ := h
      refine Submodule.subset_span (Or.inl (Or.inr ⟨_, _, ⟨E ∘ φ, hφ.comp hEs hEi hEo,
        fun p hp h => hφV p hp ((hV _).1 h), ?_, ?_⟩, rfl⟩))
      · rw [image_comp]
        exact (disjoint_image_iff hEi).2 hd
      · show E '' L'.1 = E '' L.1 ∪ _
        rw [hL', image_union, image_comp]
    · obtain ⟨φ, hφ, hd, hL'⟩ := h
      refine Submodule.subset_span (Or.inr ⟨⟨e v, (hV _).2 v.2⟩, _, _, ⟨E ∘ φ,
        hpunct hφ, ?_, ?_⟩, rfl⟩)
      · rw [image_comp]
        exact (disjoint_image_iff hEi).2 hd
      · show E '' L'.1 = E '' L.1 ∪ _
        rw [hL', image_union, image_comp]
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain R R Q) hle, fun L K hK => ?_⟩
  obtain rfl : K = F L := Subtype.ext hK
  exact congrArg Submodule.Quotient.mk (hsingle L)

end Skein.RogerYang
