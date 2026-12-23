/-
Carrying the skein module of arcs and links along a diffeomorphism of surfaces.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.RogerYang
import Canon.Skein.RogerYang.Simple

/-!
# Diffeomorphisms and skein modules of arcs and links

A diffeomorphism `e : Sbar' → Sbar` carries generalized framed links and the four local
configurations of the pulled-back orientation and punctures to those of `Sbar`.  A compact surface
is diffeomorphic to one in the lowest universe.

## Main definitions

* `Skein.RogerYang.Link.mapDiffeo e`: the image of a link.
* `Skein.RogerYang.skeinMapDiffeo`: the linear map of skein modules.

## Main results

* `Skein.RogerYang.IsLinkParam.mapDiffeo`, `Skein.RogerYang.isCrossingless_mapDiffeo`.
* `Skein.RogerYang.exists_diffeomorph_small`: the small copy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {Sbar' : Type*} [TopologicalSpace Sbar'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar']
  [IsManifold (𝓡 2) ∞ Sbar'] [T2Space Sbar'] (e : Sbar' ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sbar)

omit [IsManifold (𝓡 2) ∞ Sbar] [IsManifold (𝓡 2) ∞ Sbar'] [T2Space Sbar] [T2Space Sbar'] in
theorem injective_mfderiv_prodMap_diffeo (p : Sbar' × ℝ) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map e (id : ℝ → ℝ)) p) := by
  rw [mfderiv_prodMap (e.mdifferentiable (by simp) p.1) mdifferentiableAt_id, mfderiv_id]
  exact ((e.isLocalDiffeomorph p.1).bijective_mfderiv
    (by simp)).1.prodMap injective_id

omit [IsManifold (𝓡 2) ∞ Sbar] [IsManifold (𝓡 2) ∞ Sbar'] [T2Space Sbar] [T2Space Sbar'] in
/-- A diffeomorphism carries parametrised links to parametrised links. -/
theorem IsLinkParam.mapDiffeo {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar' × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar' × ℝ} (h : IsLinkParam (e ⁻¹' V) c a) :
    IsLinkParam V (fun i => Prod.map e id ∘ c i) (fun j => Prod.map e id ∘ a j) := by
  obtain ⟨hc, hcV, hsm, hinj, hemb, hmem, hvert, hmono, hdisj⟩ := h
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map e (id : ℝ → ℝ)) := e.contMDiff.prodMap contMDiff_id
  have hgi : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  refine ⟨hc.comp_of_injOn hg hgi.injOn (fun y _ => injective_mfderiv_prodMap_diffeo e y)
      fun y _ => BoundarylessManifold.isInteriorPoint, ?_,
    fun j => hg.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' h => hemb j j' p hp p' hp' (hgi h), fun j p hp => hmem j p hp,
    fun j t ht s hs => congrArg e (hvert j t ht s hs), hmono, ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨y, hy, rfl⟩
    exact hcV y hy
  · rw [mfderiv_comp_mfderivWithin p (hg.mdifferentiable (by simp) _)
      ((hsm j p hp).mdifferentiableWithinAt (by simp))
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_prodMap_diffeo e _).comp (hinj j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hgi).2 hdisj

/-- The image of a link under a diffeomorphism. -/
def Link.mapDiffeo (L : Link (e ⁻¹' V)) : Link V :=
  ⟨Prod.map e id '' L.1, by
    obtain ⟨n, m, c, a, h, eq⟩ := L.2
    exact ⟨n, m, _, _, h.mapDiffeo e, by rw [eq, TangleStack.bandSystemSet_comp]⟩⟩

/-- Isotopic links have isotopic images. -/
theorem Link.IsotopicB.mapDiffeo {L L' : Link (e ⁻¹' V)} (h : L.IsotopicB L') :
    (L.mapDiffeo e).IsotopicB (L'.mapDiffeo e) := by
  obtain ⟨n, m, c, a, ⟨hc, ha⟩, hp, e0, e1⟩ := h
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map e (id : ℝ → ℝ)) := e.contMDiff.prodMap contMDiff_id
  exact ⟨n, m, fun u i => Prod.map e id ∘ c u i, fun u j => Prod.map e id ∘ a u j,
    ⟨fun i => hg.comp (hc i), fun j => hg.comp_contMDiffOn (ha j)⟩,
    fun u hu => (hp u hu).mapDiffeo e,
    by rw [TangleStack.bandSystemSet_comp]; exact congrArg (Prod.map e id '' ·) e0,
    by rw [TangleStack.bandSystemSet_comp]; exact congrArg (Prod.map e id '' ·) e1⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [IsManifold (𝓡 2) ∞ Sbar'] [T2Space Sbar] [T2Space Sbar'] in
/-- Every parametrised link is the image of one. -/
theorem IsLinkParam.mapDiffeo_symm {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) :
    IsLinkParam (e ⁻¹' V) (fun i => Prod.map e.symm id ∘ c i)
      (fun j => Prod.map e.symm id ∘ a j) := by
  have hV : e.symm ⁻¹' (e ⁻¹' V) = V := by
    ext x
    simp
  exact IsLinkParam.mapDiffeo e.symm (V := e ⁻¹' V) (hV.symm ▸ h)

/-- A crossingless link has a crossingless image, with the same ends. -/
theorem isCrossingless_mapDiffeo {L : Link (e ⁻¹' V)} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar' × ℝ} {a : Fin m → ℝ × ℝ → Sbar' × ℝ}
    (h : L.IsCrossingless c a) :
    (L.mapDiffeo e).IsCrossingless (fun i => Prod.map e id ∘ c i)
      (fun j => Prod.map e id ∘ a j) := by
  obtain ⟨hp, hL, hc, ha, hx⟩ := h
  refine ⟨hp.mapDiffeo e, ?_, fun i s t ht => congrArg e (hc i s t ht),
    fun j p hp => congrArg e (ha j p hp), ?_⟩
  · show Prod.map e id '' L.1 = _
    rw [hL, TangleStack.bandSystemSet_comp]
  · have key : ∀ x ∈ (⋃ i, range fun s => (Prod.map e id ∘ c i) (s, 0)) ∪
        ⋃ j, (fun t => (Prod.map e id ∘ a j) (t, 0)) '' Icc 0 1,
        ∃ x' ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
          Prod.map e id x' = x := by
      rintro x (hx | hx)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩), rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), rfl⟩
    intro x hxm y hym hxy hxV
    obtain ⟨x', hx', rfl⟩ := key x hxm
    obtain ⟨y', hy', rfl⟩ := key y hym
    exact congrArg _ (hx x' hx' y' hy' (e.injective hxy) hxV)

variable (o : Manifold.Orientation (𝓡 2) Sbar)

/-- The orientation pulled back along a diffeomorphism. -/
def pullOrientation : Manifold.Orientation (𝓡 2) Sbar' :=
  o.comap e (e.contMDiff.of_le (by simp)) fun x =>
    (e.isLocalDiffeomorph x).bijective_mfderiv (by simp)

omit [T2Space Sbar] [T2Space Sbar'] in
theorem preserves_prodMap_diffeo :
    (thickenedOrientation (pullOrientation e o)).Preserves (thickenedOrientation o)
      (Prod.map e (id : ℝ → ℝ)) :=
  (Manifold.Orientation.preserves_comap o _ _ _).prodMap (Manifold.Orientation.preservesAt_id _)
    (e.mdifferentiable (by simp)) mdifferentiable_id

omit [T2Space Sbar] [T2Space Sbar'] in
theorem isOrientedBall_mapDiffeo {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation (pullOrientation e o)) φ) :
    IsOrientedBall (thickenedOrientation o) (Prod.map e id ∘ φ) :=
  hφ.comp (e.contMDiff.prodMap contMDiff_id) (e.injective.prodMap injective_id)
    (preserves_prodMap_diffeo e o)

theorem IsPunctureBall.mapDiffeo {v : Sbar'} {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ}
    (hφ : IsPunctureBall (pullOrientation e o) (e ⁻¹' V) v φ) :
    IsPunctureBall o V (e v) (Prod.map e id ∘ φ) := by
  obtain ⟨hb, ψ, h, hh, hψ, hp, hV⟩ := hφ
  exact ⟨isOrientedBall_mapDiffeo e o hb, e ∘ ψ, h, hh, congrArg e hψ,
    fun p => congrArg (Prod.map e id) (hp p), hV⟩

theorem mapDiffeo_inter_image {L : Link (e ⁻¹' V)} {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (h : L.1 ∩ φ '' standardBall = φ '' P) :
    (L.mapDiffeo e).1 ∩ (Prod.map e id ∘ φ) '' standardBall = (Prod.map e id ∘ φ) '' P := by
  have hj : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  rw [image_comp, image_comp, ← h, image_inter hj]
  rfl

theorem mapDiffeo_diff_image {L L' : Link (e ⁻¹' V)}
    {φ : EuclideanSpace ℝ (Fin 3) → Sbar' × ℝ}
    (h : L.1 \ φ '' standardBall = L'.1 \ φ '' standardBall) :
    (L.mapDiffeo e).1 \ (Prod.map e id ∘ φ) '' standardBall =
      (L'.mapDiffeo e).1 \ (Prod.map e id ∘ φ) '' standardBall := by
  show Prod.map e id '' L.1 \ _ = Prod.map e id '' L'.1 \ _
  have hj : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  rw [image_comp, ← image_sdiff hj, ← image_sdiff hj, h]

variable (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- The puncture variables pulled back. -/
abbrev pullVariables : ↥(e ⁻¹' V) → Rˣ := fun v => u ⟨e v, v.2⟩

/-- The map of isotopy classes of links. -/
def LinkClass.mapDiffeo : LinkClass (e ⁻¹' V) → LinkClass V :=
  Quot.map (Link.mapDiffeo e) fun _ _ h => h.mapDiffeo e

theorem span_relators_le_comap :
    Submodule.span R (relators (pullOrientation e o) R s (pullVariables e R u)) ≤
      (Submodule.span R (relators o R s u)).comap
        (Finsupp.lmapDomain R R (LinkClass.mapDiffeo (V := V) e)) := by
  refine Submodule.span_le.2 ?_
  have hsingle : ∀ L : Link (e ⁻¹' V),
      Finsupp.lmapDomain R R (LinkClass.mapDiffeo (V := V) e)
        (Finsupp.single (LinkClass.mk L) (1 : R)) =
        Finsupp.single (LinkClass.mk (L.mapDiffeo e)) 1 := fun L => Finsupp.mapDomain_single
  rintro x (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
    ⟨v, L, L', h, rfl⟩)
  · refine Submodule.mem_comap.2 ?_
    erw [map_sub, map_sub, map_smul, map_smul]
    rw [hsingle, hsingle, hsingle]
    obtain ⟨φ, hφ, hV, ⟨n, m, c, a, hca, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
    have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
        IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
          IsCrossStrip (fun i => Prod.map e id ∘ c i) (Prod.map e id ∘ φ) σ ∨
            IsArcCrossStrip (fun j => Prod.map e id ∘ a j) (Prod.map e id ∘ φ) σ := by
      rintro σ (⟨i, t₀, k, r, h1, h2, h3⟩ | ⟨j, t₀, k, r, h1, h2, h3⟩)
      · exact .inl ⟨i, t₀, k, r, h1, h2, fun t ht s hs => congrArg (Prod.map e id) (h3 t ht s hs)⟩
      · exact .inr ⟨j, t₀, k, r, h1, h2, fun t ht s hs => ⟨(h3 t ht s hs).1, (h3 t ht s hs).2.1,
          congrArg (Prod.map e id) (h3 t ht s hs).2.2⟩⟩
    refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨_, _, _, ⟨Prod.map e id ∘ φ,
      isOrientedBall_mapDiffeo e o hφ, hV,
      ⟨n, m, _, _, hca.mapDiffeo e, ?_, hcross _ hover, hcross _ hunder⟩,
      mapDiffeo_inter_image e e1, mapDiffeo_inter_image e e2, mapDiffeo_inter_image e e3,
      mapDiffeo_diff_image e e4, mapDiffeo_diff_image e e5⟩, rfl⟩)))
    show Prod.map e id '' Lp.1 = _
    rw [hLp, TangleStack.bandSystemSet_comp]
  · refine Submodule.mem_comap.2 ?_
    erw [map_sub, map_sub, map_smul, map_smul, map_smul]
    rw [hsingle, hsingle, hsingle]
    obtain ⟨φ, hφ, e1, e2, e3, e4, e5⟩ := h
    exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨⟨e v, v.2⟩, _, _, _,
      ⟨Prod.map e id ∘ φ, hφ.mapDiffeo e o, mapDiffeo_inter_image e e1,
        mapDiffeo_inter_image e e2, mapDiffeo_inter_image e e3, mapDiffeo_diff_image e e4,
        mapDiffeo_diff_image e e5⟩, rfl⟩)))
  · refine Submodule.mem_comap.2 ?_
    erw [map_add, map_smul]
    rw [hsingle, hsingle]
    obtain ⟨φ, hφ, hV, hd, hL'⟩ := h
    refine Submodule.subset_span (Or.inl (Or.inr ⟨_, _, ⟨Prod.map e id ∘ φ,
      isOrientedBall_mapDiffeo e o hφ, hV, ?_, ?_⟩, rfl⟩))
    · rw [image_comp]
      exact (disjoint_image_iff (e.injective.prodMap injective_id)).2 hd
    · show Prod.map e id '' L'.1 = Prod.map e id '' L.1 ∪ _
      rw [hL', image_union, image_comp]
  · refine Submodule.mem_comap.2 ?_
    erw [map_sub, map_smul]
    rw [hsingle, hsingle]
    obtain ⟨φ, hφ, hd, hL'⟩ := h
    refine Submodule.subset_span (Or.inr ⟨⟨e v, v.2⟩, _, _, ⟨Prod.map e id ∘ φ,
      hφ.mapDiffeo e o, ?_, ?_⟩, rfl⟩)
    · rw [image_comp]
      exact (disjoint_image_iff (e.injective.prodMap injective_id)).2 hd
    · show Prod.map e id '' L'.1 = Prod.map e id '' L.1 ∪ _
      rw [hL', image_union, image_comp]

/-- The linear map of skein modules given by a diffeomorphism. -/
def skeinMapDiffeo :
    SkeinModule (pullOrientation e o) R s (pullVariables e R u) →ₗ[R] SkeinModule o R s u :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (LinkClass.mapDiffeo (V := V) e))
    (span_relators_le_comap e o R s u)

/-- Its value on the class of a link. -/
theorem skeinMapDiffeo_mk (L : Link (e ⁻¹' V)) :
    skeinMapDiffeo e o R s u (SkeinModule.mk _ R s _ L) =
      SkeinModule.mk o R s u (L.mapDiffeo e) :=
  congrArg Submodule.Quotient.mk Finsupp.mapDomain_single

end Skein.RogerYang

namespace Manifold

universe v

variable (M : Type v) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- A compact surface is diffeomorphic to one in the lowest universe. -/
theorem exists_diffeomorph_small :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M')
      (_ : IsManifold (𝓡 2) ∞ M') (_ : T2Space M') (_ : CompactSpace M'),
      Nonempty (M' ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨b, hb, -, hbasis⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable b := hb.to_subtype
  have : Small.{0} M := small_of_injective (β := Set b) (f := fun x => {U | x ∈ (U : Set M)})
    fun x y hxy => by
      refine hbasis.eq_iff.2 fun U hU => ?_
      exact Set.ext_iff.1 hxy ⟨U, hU⟩
  let _ : TopologicalSpace (Shrink.{0} M) := .induced (equivShrink.{0} M).symm inferInstance
  let h : Shrink.{0} M ≃ₜ M := (equivShrink.{0} M).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  let _ := h.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 2))
  exact ⟨Shrink.{0} M, _, _, h.isManifold_pullback (𝓡 2) ∞, h.symm.t2Space, h.symm.compactSpace,
    ⟨h.diffeomorphPullback (𝓡 2) ∞⟩⟩

end Manifold
