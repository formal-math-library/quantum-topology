import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.PuncturedTree
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.TreeFraming
import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes

/-!
# A simple tree on a presenting link is a surgery of the presented manifold

A connected clasper with `n` nodes that is simple for a framed link in space becomes, with its
disk-leaves pierced by the link, an allowable clasper in the manifold that the link presents, and
surgery on it gives the manifold that the tamed link presents. So the two are `Y_n`-equivalent.

## Main results

* `Canon.GraphClasper.isYEquivalent_of_isTamingMap`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)
open UnknotTube (V)

/-- Surgery on a connected clasper with `n` nodes that is simple for a framed link carries the
manifold presented by the link to a `Y_n`-equivalent one, presented by the tamed link with the
same framing numbers. -/
theorem GraphClasper.isYEquivalent_of_isTamingMap {T : GraphClasper (standardOrientation 3)}
    {F F' : SpatialFramedLink} {ψ : V → V} {n : ℕ}
    (hT : T.IsSimpleFor F.toLink.image) (hc : T.IsConnected) (hn : T.numNodes = n) (h1 : 1 ≤ n)
    (hψ : T.IsTamingMap ψ) (e : Fin F.numComponents ≃ Fin F'.numComponents)
    (hcurve : ∀ i t, F'.curve (e i) t = ψ (F.curve i t))
    (hnum : ∀ i, F'.framingNumber (e i) = F.framingNumber i) {M M' : ClosedOrientedManifold 3}
    (hM : F.IsSurgeryPresentation M.orientation)
    (hM' : F'.IsSurgeryPresentation M'.orientation) : IsYEquivalent n M M' := by
  subst hn
  obtain ⟨G, κ, hGc, hGa, hGn, hκ, hGT, hGd, htame⟩ := T.exists_puncturedTree hT hc h1
  obtain ⟨σκ, χ, gκ, hχψ, hχout⟩ := htame hψ
  obtain ⟨χ', gχ, hχ', -⟩ := exists_gluing_of_injOn (g := toSphereThree)
    (o := ManifoldOrientation.sphere 3) isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (subset_univ _) toSphereThree_injective.injOn
    (fun p _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
    (fun p _ => preservesOrientationAt_toSphereThree p) gκ T.isCompact_region
    (fun c => (hκ.2 c).1.trans (interior_subset.trans hGT)) hχout
  -- tubes of the link off the clasper
  obtain ⟨T₂, φ, σ₂, hT₂, g₂, hl₂, hT₂G⟩ := hM.exists_gluing_avoiding
    (C := toSphereThree '' G.region) (G.isCompact_region.image continuous_toSphereThree).isClosed
    ((disjoint_image_iff toSphereThree_injective).2 hGd)
  have gF := g₂.isFramedSurgeryGluing hl₂
  have hsph : ∀ i p, sphereTube T₂ i (tubeCover p) = toSphereThree (T₂ i p) := fun i p =>
    congrArg toSphereThree (onSolidTorus_tubeCover (hT₂.1.periodic i) p)
  have hoff : ∀ i p, T₂ i p ∉ G.region := fun i p hp =>
    disjoint_left.1 (hT₂G i) ⟨_, hsph i p⟩ (mem_image_of_mem _ hp)
  have hκG : ∀ c, range (κ c) ⊆ G.region := fun c => (hκ.2 c).1.trans interior_subset
  have hU : ∀ i p, T₂ i p ∈ (⋃ c, coreCircle (κ c))ᶜ := fun i p hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact hoff i p (hκG c (coreCircle_subset_range _ hc))
  have hU' : ∀ i, range (sphereTube T₂ i) ⊆ (⋃ c, coreCircle (toSphereThree ∘ κ c))ᶜ := by
    rintro i x hx hm
    obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hT₂G i) hx (mem_image_of_mem _ (hκG c (mem_range_self _)))
  -- the tubes of the tamed link
  let T' : Fin F'.numComponents → ℝ × ℂ → V := fun j p => χ (T₂ (e.symm j) p)
  have hT' : F'.toLink.IsOpenTubeFamily T' := by
    have hld : ∀ j p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T' j) p := fun j p =>
      (hT₂.1.isLocalDiffeomorphAt_apply _ p).comp _ _ (gκ.isLocalDiffeomorphAt (hU _ p))
    refine
      { smooth := fun j => contMDiff_iff_contDiff.1 fun p => (hld j p).contMDiffAt
        periodic := fun j t z => congrArg χ (hT₂.1.periodic _ t z)
        deriv_bijective := fun j p => by
          have := bijective_differential (hld j p) (by simp)
          rwa [show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) p = fderiv ℝ (T' j) p from
            mfderiv_eq_fderiv] at this
        eq_imp := fun j j' p q h => ?_
        core := fun j t => ?_ }
    · obtain ⟨h1, h2⟩ := hT₂.1.eq_imp _ _ p q (gκ.injOn (hU _ p) (hU _ q) h)
      exact ⟨e.symm.injective h1, h2⟩
    · show χ (T₂ (e.symm j) (t, 0)) = _
      rw [hT₂.1.core, hχψ _ (mem_iUnion.2 ⟨_, t, rfl⟩), ← hcurve, e.apply_symm_apply]
  have hsph' : ∀ j, sphereTube T' j = χ' ∘ sphereTube T₂ (e.symm j) := fun j => funext fun q => by
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    rw [comp_apply, hsph, hχ' _ (mem_univ _)]
    exact congrArg toSphereThree (onSolidTorus_tubeCover (hT'.periodic j) p)
  have hl' : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') := by
    refine ⟨fun j => ?_, fun j j' hjj => ?_, inferInstance⟩
    · rw [hsph']
      exact (hl₂.tube _).comp_of_subset (hU' _) gχ.injOn (fun x hx => gχ.isLocalDiffeomorphAt hx)
        fun x hx => gχ.preservesOrientationAt hx
    · show Disjoint (range _) (range _)
      rw [hsph', hsph', range_comp, range_comp]
      exact (hl₂.disjoint (e.symm.injective.ne hjj)).image gχ.injOn (hU' _) (hU' _)
  have hfr' : F'.toLink.HasTubeFramings T' F'.framingNumber := by
    refine ⟨hT', fun j => ?_⟩
    let m' : Fin F'.numComponents → ℤ := fun j =>
      linkingNumber (hT'.areDisjointLoops j one_ne_zero)
    have hm' : F'.toLink.HasTubeFramings T' m' :=
      ⟨hT', fun j => ⟨by simpa using hT'.areDisjointLoops j (c := 1) one_ne_zero, by simp [m']⟩⟩
    have key := GraphClasper.framing_eq_of_gluing hGa hκ gχ hT₂ hm' (hl₂.tube (e.symm j))
      (hl'.tube j) (hGd.symm.mono_left (subset_iUnion (fun i => range (F.curve i)) _))
      (fun c => (hT₂G _).mono_right ((range_comp _ _).trans_subset (image_mono (hκG c))))
      (hsph' j)
    obtain ⟨h, hh⟩ := hm'.2 j
    exact ⟨h, hh.trans (key.trans ((hnum _).symm.trans (by rw [e.apply_symm_apply])))⟩
  obtain ⟨N, φ', σ', g'⟩ := hT'.exists_isSurgeryGluing
  have hN : F'.IsSurgeryPresentation N.orientation :=
    ⟨F', SpatialFramedLink.isIsotopicUnoriented_refl F', T', φ', σ', hfr', g'⟩
  refine .trans _ N _ ?_ (.rel _ _ (.inr (hN.areOrientedHomeomorphic hM')))
  -- surgery on the clasper first, then on the link
  have hg' := (g'.isFramedSurgeryGluing hl').reindex e
  rw [show sphereTube T' ∘ e = fun i => χ' ∘ sphereTube T₂ i from
    funext fun i => by rw [comp_apply, hsph', e.symm_apply_apply]] at hg'
  have hlink : IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (Sum.elim (fun c => toSphereThree ∘ κ c) (sphereTube T₂)) := by
    have hd : ∀ c i, Disjoint (range (toSphereThree ∘ κ c)) (range (sphereTube T₂ i)) :=
      fun c i => ((hT₂G i).mono_right
        ((range_comp _ _).trans_subset (image_mono (hκG c)))).symm
    refine ⟨?_, ?_, inferInstance⟩
    · rintro (c | i)
      exacts [gχ.link.tube c, hl₂.tube i]
    · rintro (c | i) (c' | i') hne
      exacts [gχ.link.disjoint fun h => hne (congrArg _ h), hd c i', (hd c' i).symm,
        hl₂.disjoint fun h => hne (congrArg _ h)]
  have hall := (gχ.combine hlink hg').reindex (Equiv.sumComm (Fin F.numComponents) _)
  rw [show Sum.elim (fun c => toSphereThree ∘ κ c) (sphereTube T₂) ∘
      Equiv.sumComm (Fin F.numComponents) _ =
      Sum.elim (sphereTube T₂) fun c => toSphereThree ∘ κ c from
    funext (by rintro (i | c) <;> rfl)] at hall
  obtain ⟨θ, hθ⟩ := gF.sublink hall
  have hcl : IsClosed F.toLink.image := F.toLink.isCompact_image.isClosed
  have hnot : ∀ {x}, x ∉ F.toLink.image → toSphereThree x ∉ F.toLink.sphereImage :=
    fun hx ⟨y, hy, h⟩ => hx (toSphereThree_injective h ▸ hy)
  have hf : IsOpenPush (standardOrientation 3) M.orientation F.toLink.imageᶜ
      (φ ∘ toSphereThree) :=
    { isOpen := hcl.isOpen_compl
      injOn := fun x hx y hy h =>
        toSphereThree_injective (g₂.exterior_injective (hnot hx) (hnot hy) h)
      isLocalDiffeomorphAt := fun x hx =>
        (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
          (g₂.exterior_localDiffeomorph _ (hnot hx))
      preservesOrientationAt := fun x hx => g₂.preservesOrientationAt hx }
  have hGU : G.region ⊆ F.toLink.imageᶜ := subset_compl_iff_disjoint_right.2 hGd
  exact .rel _ _ (.inl ⟨G.transport hf hGU, G.isConnected_transport hf hGU hGc,
    G.isAllowable_transport hf hGU hGa, hGn, _, G.isSurgeryLink_transport hf hGU hκ, _, θ, hθ⟩)

end Canon

end
