import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink

/-!
# Algebraically split tubes in the sphere, read in space

Disjoint open solid tori do not fill the sphere, so a rotation moves tubes in the sphere off the
north pole and they become tubes of a link in space. If they form an algebraically split link and
are Seifert framed once turned back, the link has no linking and the turns are its framings.
Surgery on such tubes is then surgery on the link.

## Main results

* `Canon.IsFramedLinkTubes.exists_spatialTubes`
* `Canon.Link.IsOpenTubeFamily.hasTubeFramings_of_split`
* `Canon.Link.IsOpenTubeFamily.isSurgeryGluing_of_isFramedSurgeryGluing`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree Link.IsOpenTubeFamily

/-- Tubes in the sphere are carried to tubes of a link in space by an orientation-preserving
diffeomorphism of the sphere. -/
theorem IsFramedLinkTubes.exists_spatialTubes {n : ℕ} {τ : Fin n → Circle × ℂ → SphereThree}
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) τ) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      ∃ (L : Link) (hn : L.numComponents = n)
        (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
        L.IsOpenTubeFamily T ∧ ∀ i, sphereTube T i = D ∘ τ (Fin.cast hn i) := by
  have hconn : ConnectedSpace SphereThree :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  have : ConnectedSpace orientedSphereThree.carrier := hconn
  obtain ⟨y, hy⟩ : ∃ y : orientedSphereThree.carrier, ∀ i, y ∉ range (τ i) := by
    by_contra! hall
    obtain ⟨i, hi⟩ := hall northPole
    have hclopen : IsClopen (range (τ i)) := by
      refine ⟨?_, (hl.tube i).isOpenEmbedding.isOpen_range⟩
      rw [show range (τ i) = (⋃ j : {j // j ≠ i}, range (τ j.1))ᶜ from Set.ext fun x => ⟨
        fun hx hm => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hm
          exact disjoint_left.1 (hl.disjoint j.2) hj hx,
        fun hx => by
          obtain ⟨j, hj⟩ := hall x
          by_contra hne
          exact hx (mem_iUnion.2 ⟨⟨j, fun e => hne (e ▸ hj)⟩, hj⟩)⟩]
      exact (isOpen_iUnion fun j => (hl.tube _).isOpenEmbedding.isOpen_range).isClosed_compl
    have hcpt : IsCompact (univ : Set (Circle × ℂ)) := by
      rw [(hl.tube i).isOpenEmbedding.isEmbedding.isCompact_iff, image_univ,
        (isClopen_iff.1 hclopen).resolve_left (Nonempty.ne_empty ⟨_, hi⟩)]
      exact isCompact_univ
    exact noncompact_univ ℂ (by
      simpa using hcpt.image (continuous_snd : Continuous (Prod.snd : Circle × ℂ → ℂ)))
  obtain ⟨g, hg, hgy⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    (F := orientedSphereThree.carrier) isOpen_univ isPreconnected_univ
    (mem_univ y) (mem_univ (northPole : SphereThree))
  obtain ⟨D, rfl⟩ := hg.exists_diffeomorph
  refine ⟨D, hg.isCompactlyIsotopicToId.isOrientationPreserving, ?_⟩
  have hsys : IsTubeSystem fun i => (D ∘ τ i) ∘ Link.tubeCover :=
    isTubeSystem_comp_tubeCover
      (fun i p => ((hl.tube i).isLocalDiffeomorph p).comp _ _ (D.isLocalDiffeomorph _))
      (fun i => D.injective.comp (hl.tube i).isOpenEmbedding.injective) fun i j p q e => by
        by_contra hij
        exact disjoint_left.1 (hl.disjoint hij) (mem_range_self p)
          ((D.injective e) ▸ mem_range_self q)
  have hav : ∀ i p, ((D ∘ τ i) ∘ Link.tubeCover) p ≠ northPole := fun i p e =>
    hy i ⟨_, D.injective (e.trans hgy.symm)⟩
  have hT := (hsys.ofSphereThree hav).isOpenTubeFamily
  refine ⟨_, rfl, _, hT, fun i => funext fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Link.surjective_tubeCover q
  exact (congrArg toSphereThree (Link.onSolidTorus_tubeCover (hT.periodic i) x)).trans
    (toSphereThree_ofSphereThree (hav i x))

namespace Link.IsOpenTubeFamily

variable {L : Link} {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The core of a tube in the sphere is the image of its component alone. -/
theorem sphereImage_sublink_singleton (h : L.IsOpenTubeFamily T) (j : Fin L.numComponents) :
    (L.sublink {j}).sphereImage = coreCircle (sphereTube T j) := by
  have hcur : ∀ k, (L.sublink {j}).curve k = L.curve j := fun k =>
    congrArg L.curve (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem {j} rfl k))
  have k₀ : Fin (L.sublink {j}).numComponents :=
    ⟨0, Finset.card_pos.2 (Finset.singleton_nonempty j)⟩
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨(tubeCover (t, 0)).1, congrArg toSphereThree
      (((onSolidTorus_tubeCover (h.periodic j) (t, 0)).trans (h.core j t)).trans
        (congrFun (hcur k) t).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨k₀, _, congrFun (hcur k₀) _⟩,
      congrArg toSphereThree (h.core j _).symm⟩

/-- A curve in space that is null-homologous in the complement of the core of a tube in the sphere
does not link the component. -/
theorem linkingNumber_eq_zero_of_core (h : L.IsOpenTubeFamily T) (j : Fin L.numComponents)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : AreDisjointLoops γ (L.curve j))
    (c : C(Circle, EuclideanSpace ℝ (Fin 3))) (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (q : C(Circle, ↥(coreCircle (sphereTube T j))ᶜ))
    (hq : ∀ z, (q z : SphereThree) = toSphereThree (c z)) (hn : IsNullHomologousCurve q) :
    Canon.linkingNumber hγ = 0 := by
  let K : Link := L.sublink {j}
  have hcur : ∀ k, K.curve k = L.curve j := fun k =>
    congrArg L.curve (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem {j} rfl k))
  have k₀ : Fin K.numComponents := ⟨0, Finset.card_pos.2 (Finset.singleton_nonempty j)⟩
  have himage : K.sphereImage = coreCircle (sphereTube T j) := h.sphereImage_sublink_singleton j
  have hmem : ∀ z, c z ∈ K.complement := fun z hm => by
    refine (q z).2 ?_
    rw [hq, ← himage]
    exact ⟨_, hm, rfl⟩
  let q' : C(Circle, ↥K.complement) := ⟨fun z => ⟨c z, hmem z⟩, c.continuous.subtype_mk _⟩
  let ι : C(↥(coreCircle (sphereTube T j))ᶜ, ↥(K.sphereImage)ᶜ) :=
    ⟨fun x => ⟨x, himage.symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have e : K.complementMap.comp q' = ι.comp q :=
    ContinuousMap.ext fun z => Subtype.ext (hq z).symm
  have h0 := K.linkingNumber_eq_zero_of_isNullHomologousCurve
    (fun k => (hcur k).symm ▸ hγ) q' hc (e ▸ hn.comp ι) k₀
  simpa only [hcur] using h0

/-- Positively oriented tubes that form an algebraically split link and are Seifert framed when
turned back by `f` have the framings `f`, and their components do not link. -/
theorem hasTubeFramings_of_split (h : L.IsOpenTubeFamily T)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    (hs : IsAlgebraicallySplit (sphereTube T)) {f : Fin L.numComponents → ℤ}
    (hf : ∀ i, IsSeifertFramedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      fun p => sphereTube T i (p.1, p.2 * ((p.1 ^ (-f i) : Circle) : ℂ))) :
    L.HasTubeFramings T f ∧ ∀ i j (hij : i ≠ j), L.linkingNumber hij = 0 := by
  have hcont : ∀ i, Continuous (onSolidTorus (T i)) := fun i =>
    continuous_onSolidTorus (h.periodic i) (h.smooth i).continuous
  refine ⟨⟨h, fun i => ?_⟩, fun i j hij => ?_⟩
  · obtain ⟨ht, hn⟩ := hf i
    let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z => onSolidTorus (T i) (z, ((z ^ (-f i) : Circle) : ℂ)),
        (hcont i).comp (continuous_id.prodMk (continuous_subtype_val.comp
          (continuous_id.zpow (-f i))))⟩
    have hd : AreDisjointLoops (fun t => T i (t, 1)) (L.curve i) := by
      simpa [unitPoint] using h.areDisjointLoops_turned i i 0
    have h0 := h.linkingNumber_eq_zero_of_core i (h.areDisjointLoops_turned i i (-f i)) c
      (fun t => ?_) ht.longitude (fun z => ?_) hn
    · rw [h.linkingNumber_turned i (hl.tube i) _ i _ hd, if_pos rfl] at h0
      exact ⟨hd.symm, by rw [linkingNumber_comm hd]; omega⟩
    · show onSolidTorus (T i) (Circle.exp (2 * π * t),
        ((Circle.exp (2 * π * t) ^ (-f i) : Circle) : ℂ)) = _
      rw [← onSolidTorus_tubeCover (h.periodic i) (t, _), tubeCover, unitPoint,
        ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm]
    · show sphereTube T i (z, 1 * _) = _
      rw [one_mul]
      rfl
  · obtain ⟨γ, hγ, hn⟩ := hs i j hij
    let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z => onSolidTorus (T i) (z, 0), (hcont i).comp (by fun_prop)⟩
    exact h.linkingNumber_eq_zero_of_core j (L.areDisjointLoops hij) c
      (fun t => (onSolidTorus_tubeCover (h.periodic i) (t, 0)).trans (h.core i t)) γ
      (fun z => hγ z) hn

/-- Surgery on the tubes read in the sphere is surgery along the tubes. -/
theorem isSurgeryGluing_of_isFramedSurgeryGluing {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} (h : L.IsOpenTubeFamily T)
    {σ : Fin L.numComponents → Circle × ℂ → M} {ψ : SphereThree → M}
    (g : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o (sphereTube T) σ ψ) :
    L.IsSurgeryGluing o T ψ fun i => σ i ∘ tubeCover := by
  refine h.isSurgeryGluing_of_isSurgeryExchange ?_
  rw [show (fun i p => toSphereThree (T i p)) = fun i => sphereTube T i ∘ tubeCover from
    funext fun i => funext fun p =>
      (congrArg toSphereThree (onSolidTorus_tubeCover (h.periodic i) p)).symm]
  exact g.isSurgeryExchange

end Link.IsOpenTubeFamily

end Canon

end
