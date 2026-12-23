import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDeterminants
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueValue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TransferredTubes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TubeFrameCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# The residue does not depend on the presentation

The further components of an extension of one presentation of a spin manifold are moved into the
part of space shared with a second presentation and carried over. Equal twists on both sides give
links that present one manifold, so the squares of their determinants agree: this fixes the excess
of the signature over that of the presentation. The parity of the spin structure along the carried
components makes the sublink of the second presentation characteristic for its extension.

## Main results

* `Canon.SpatialFramedLink.PresentsSpin.isCharacteristicSet`
* `Canon.SpatialFramedLink.PresentsSpin.hasRokhlinResidue`
* `Canon.SpatialFramedLink.PresentsSpin.residue_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree
open Link (tubeCover surjective_tubeCover onSolidTorus_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace SpatialFramedLink

/-- The framing number depends only on the component and its framing. -/
private theorem framingNumber_eq_of_component {F G : SpatialFramedLink}
    {i : Fin F.numComponents} {j : Fin G.numComponents} (hc : F.curve i = G.curve j)
    (hf : F.framing i = G.framing j) : F.framingNumber i = G.framingNumber j :=
  framingNumber_eq_of_hasPushOffLinking F i (by
    rw [hc, hf]
    exact hasPushOffLinking_framingNumber G j)

/-- Framings on the curves of a link with the framing numbers shifted by given amounts shift the
diagonal of the linking matrix. -/
theorem exists_linkingMatrix_add_diagonal (J : SpatialFramedLink)
    (w : Fin J.numComponents → ℤ) :
    ∃ (v : Fin J.numComponents → ℝ → V) (hv : ∀ i, IsFraming (J.curve i) (v i)),
      (∀ i, (⟨J.toLink, v, hv⟩ : SpatialFramedLink).framingNumber i = J.framingNumber i + w i) ∧
      (⟨J.toLink, v, hv⟩ : SpatialFramedLink).linkingMatrix =
        J.linkingMatrix + Matrix.diagonal w := by
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply J.toLink fun i => J.framingNumber i + w i
  refine ⟨v, hv, hn, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [linkingMatrix, hn]
  · simp [linkingMatrix, dif_neg hij, Matrix.diagonal_apply_ne _ hij]

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F F' G : SpatialFramedLink}
  {T : Fin F.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {T' : Fin F'.numComponents → ℝ × ℂ → V}
  {ψ' : SphereThree → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}

/-- The further components of an extension of one presentation are moved off the other
presentation, keeping the presentation. -/
theorem exists_moved_components (g : F.toLink.IsSurgeryGluing o T ψ σ)
    (g' : F'.toLink.IsSurgeryGluing o T' ψ' σ') {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : ∀ i, G.curve (e i) = F.curve i) :
    ∃ Φ : AmbientIsotopy, (∀ i t, Φ.toFun 1 (F.curve i t) = F.curve i t) ∧
      ∀ a ∉ range e, ∀ t, Φ.toFun 1 (G.curve a t) ∉ F.toLink.image ∧
        ψ (toSphereThree (Φ.toFun 1 (G.curve a t))) ∉ tubeCores σ' ∧
        ψ (toSphereThree (Φ.toFun 1 (G.curve a t))) ≠ ψ' northPole := by
  have := g.t2Space
  let k : Option (Fin F'.numComponents) → ℝ → M
    | none => fun _ => ψ' northPole
    | some j => fun t => σ' j (t, 0)
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)
    | none => contMDiff_const
    | some j => fun t => (g'.solid_localDiffeomorph j _).contMDiffAt.comp t
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  have hper : ∀ j, Periodic (k j) 1
    | none => fun _ => rfl
    | some j => fun t => g'.solid_periodic j t 0
  obtain ⟨Φ, hfix, hΦ⟩ := g.exists_ambientIsotopy_avoiding G.toLink e he hk hper
  refine ⟨Φ, hfix, fun a ha t => ⟨(hΦ a ha t).1, fun hm => ?_,
    fun hm => (hΦ a ha t).2 none 0 hm.symm⟩⟩
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
  exact (hΦ a ha t).2 (some j) s hs

/-- Positive tubes in space on the moved components, with their framing numbers, lie in a
compact part of any open set that contains the components. -/
theorem exists_tubes_inside (L : Link) (f : Fin L.numComponents → ℤ) {U : Set V}
    (hU : IsOpen U) (hLU : L.image ⊆ U) :
    ∃ (τ : Fin L.numComponents → Circle × ℂ → V) (C : Set V), IsCompact C ∧ C ⊆ U ∧
      IsFramedLinkTubes (standardOrientation 3) τ ∧ (∀ a, range (τ a) ⊆ C) ∧
      ∀ a, (∀ t, τ a (tubeCover (t, 0)) = L.curve a t) ∧
        ∃ h : AreDisjointLoops (fun t => τ a (tubeCover (t, 0)))
          (fun t => τ a (tubeCover (t, 1))), Canon.linkingNumber h = f a := by
  obtain ⟨C, hC, hLC, hCU⟩ := exists_compact_between L.isCompact_image hU hLU
  have hQ : IsClosed (toSphereThree '' interior C)ᶜ :=
    (isOpenEmbedding_toSphereThree.isOpenMap _ isOpen_interior).isClosed_compl
  have hd : Disjoint L.sphereImage (toSphereThree '' interior C)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono hLC)
  obtain ⟨T, hT, hl, hout⟩ := L.exists_orientedTubes_disjoint f hQ hd
  have hin : ∀ a p, Link.onSolidTorus (T a) p ∈ interior C := fun a p => by
    have h : sphereTube T a p ∈ toSphereThree '' interior C :=
      Classical.not_not.1 fun hn => disjoint_left.1 (hout a) (mem_range_self p) hn
    exact toSphereThree_injective.mem_set_image.1 h
  have hcore : ∀ a t, Link.onSolidTorus (T a) (tubeCover (t, 0)) = L.curve a t := fun a t => by
    rw [onSolidTorus_tubeCover (hT.1.periodic a), hT.1.core]
  refine ⟨fun a => Link.onSolidTorus (T a), C, hC, hCU, ⟨fun a => ?_, fun a b hab => ?_,
    inferInstance⟩, fun a => range_subset_iff.2 fun p => interior_subset (hin a p),
    fun a => ⟨hcore a, ?_⟩⟩
  · have hback : ofSphereThree ∘ sphereTube T a = Link.onSolidTorus (T a) :=
      funext fun p => ofSphereThree_toSphereThree _
    rw [← hback]
    exact (hl.tube a).comp_of_subset (U := {northPole}ᶜ)
      (range_subset_iff.2 fun p => toSphereThree_ne_northPole _)
      (fun x hx y hy h => by
        rw [← toSphereThree_ofSphereThree (hx : x ≠ northPole),
          ← toSphereThree_ofSphereThree (hy : y ≠ northPole), h])
      (fun x hx => (isLocalDiffeomorphAt_ofSphereThree hx).1)
      fun x hx => (isLocalDiffeomorphAt_ofSphereThree hx).2
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hl.disjoint hab) (mem_range_self p)
      ⟨q, congrArg toSphereThree hq⟩
  · obtain ⟨hloop, hlk⟩ := hT.2 a
    have e₀ : (fun t => Link.onSolidTorus (T a) (tubeCover (t, 0))) = L.curve a :=
      funext (hcore a)
    have e₁ : (fun t => Link.onSolidTorus (T a) (tubeCover (t, 1))) = fun t => T a (t, 1) :=
      funext fun t => onSolidTorus_tubeCover (hT.1.periodic a) _
    exact ⟨e₀.symm ▸ e₁.symm ▸ hloop, by simpa only [e₀, e₁] using hlk⟩

/-- The further components of an extension of one presentation are carried to another: there are
extensions `J`, `J'` of both by framed curves with common frames in the manifold, the first
numbered like the given extension, such that equal shifts of the new framing numbers give Kirby
equivalent links. -/
theorem exists_transferred_extension (hT : F.toLink.HasTubeFramings T F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o T ψ σ) (hT' : F'.toLink.HasTubeFramings T' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing o T' ψ' σ') {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : F.IsExtension G e) :
    ∃ (k : ℕ) (J J' : SpatialFramedLink)
      (ε : Fin F.numComponents ⊕ Fin k ≃ Fin J.numComponents)
      (ε' : Fin F'.numComponents ⊕ Fin k ≃ Fin J'.numComponents),
      (∀ i, J.curve (ε (.inl i)) = F.curve i ∧ J.framing (ε (.inl i)) = F.framing i) ∧
      (∀ i, J'.curve (ε' (.inl i)) = F'.curve i ∧ J'.framing (ε' (.inl i)) = F'.framing i) ∧
      (∃ π : Fin J.numComponents ≃ Fin G.numComponents, (∀ i, π (ε (.inl i)) = e i) ∧
        ∀ a b, J.linkingMatrix a b = G.linkingMatrix (π a) (π b)) ∧
      G.IsKirbyEquivalent J ∧ J.IsKirbyEquivalent J' ∧
      (∀ t : ℤ,
        (J.linkingMatrix + Matrix.diagonal (Sum.elim (0 : Fin F.numComponents →
          ℤ) (fun _ => t) ∘ ε.symm)).det ^ 2 =
          (J'.linkingMatrix + Matrix.diagonal (Sum.elim (0 : Fin F'.numComponents →
            ℤ) (fun _ => t) ∘ ε'.symm)).det ^ 2) ∧
      ∀ a, (∀ t, J.curve (ε (.inr a)) t ∉ F.toLink.image) ∧
        (∀ t, J'.curve (ε' (.inr a)) t ∉ F'.toLink.image) ∧
        ∃ γ : C(Circle, PositiveFrames o 3),
          J.IsFrameCurve (ψ ∘ toSphereThree) (ε (.inr a)) γ ∧
          J'.IsFrameCurve (ψ' ∘ toSphereThree) (ε' (.inr a)) γ := by
  classical
  have := g.t2Space
  obtain ⟨Φ, hfix, hΦ⟩ := exists_moved_components g g' fun i => (he i).1
  obtain ⟨U, χ, hU, hmemU, hinj, hχ⟩ := g.exists_transferMap g'
  -- the moved further components
  let p : {a // a ∉ range e} ≃ Fin (Fintype.card {a // a ∉ range e}) := Fintype.equivFin _
  let L : Link :=
    { numComponents := Fintype.card {a // a ∉ range e}
      curve := fun a t => Φ.toFun 1 (G.curve (p.symm a).1 t)
      smooth := fun a => (G.stage Φ 1).smooth (p.symm a).1
      periodic := fun a => (G.stage Φ 1).periodic (p.symm a).1
      deriv_ne_zero := fun a => (G.stage Φ 1).deriv_ne_zero (p.symm a).1
      eq_imp := fun a b s t h => by
        obtain ⟨h₁, h₂⟩ := (G.stage Φ 1).eq_imp (p.symm a).1 (p.symm b).1 s t h
        exact ⟨p.symm.injective (Subtype.ext h₁), h₂⟩ }
  have hLU : L.image ⊆ U := fun x hx => by
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hx
    exact (hmemU _).2 (hΦ _ (p.symm a).2 s)
  obtain ⟨τ, C, hC, hCU, hτ, hτC, hτG⟩ :=
    exists_tubes_inside L (fun a => G.framingNumber (p.symm a)) hU hLU
  have hτU : ∀ a q, τ a q ∈ U := fun a q => hCU (hτC a (mem_range_self q))
  have hτ' : IsFramedLinkTubes (standardOrientation 3) fun a => χ ∘ τ a := by
    refine ⟨fun a => (hτ.tube a).comp_of_subset (range_subset_iff.2 (hτU a)) hinj
      (fun x hx => (hχ x hx).2.2.1) (fun x hx => (hχ x hx).2.2.2), fun a b hab => ?_, hτ.finite⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨r, hr⟩
    exact disjoint_left.1 (hτ.disjoint hab) (mem_range_self q) ⟨r, hinj (hτU b r) (hτU a q) hr⟩
  have hC' : IsCompact (χ '' C) := hC.image_of_continuousOn fun x hx =>
    ((hχ x (hCU hx)).2.2.1.contMDiffAt.continuousAt).continuousWithinAt
  have hCF : Disjoint C F.toLink.image :=
    disjoint_left.2 fun x hx hm => ((hmemU x).1 (hCU hx)).1 hm
  have hCF' : Disjoint (χ '' C) F'.toLink.image := disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (hχ x (hCU hx)).1
  have hτC' : ∀ a, range (χ ∘ τ a) ⊆ χ '' C := fun a => by
    rw [range_comp]
    exact image_mono (hτC a)
  obtain ⟨K, r, hK⟩ := hτ.exists_framedCores
  obtain ⟨K', r', hK'⟩ := hτ'.exists_framedCores
  have hKC : ∀ a t, K.curve (r a) t ∈ C := fun a t => by
    rw [(hK a).1]; exact hτC a (mem_range_self _)
  have hKC' : ∀ a t, K'.curve (r' a) t ∈ χ '' C := fun a t => by
    rw [(hK' a).1]; exact hτC' a (mem_range_self _)
  have hap : F.IsApart K := fun i j s t h => by
    obtain ⟨a, rfl⟩ := r.surjective j
    exact disjoint_left.1 hCF (hKC a t) (h ▸ mem_iUnion.2 ⟨i, s, rfl⟩)
  have hap' : F'.IsApart K' := fun i j s t h => by
    obtain ⟨a, rfl⟩ := r'.surjective j
    exact disjoint_left.1 hCF' (hKC' a t) (h ▸ mem_iUnion.2 ⟨i, s, rfl⟩)
  set J := F.join K hap with hJ
  set J' := F'.join K' hap' with hJ'
  let ε : Fin F.numComponents ⊕ Fin L.numComponents ≃ Fin J.numComponents :=
    ((Equiv.refl _).sumCongr r).trans finSumFinEquiv
  let ε' : Fin F'.numComponents ⊕ Fin L.numComponents ≃ Fin J'.numComponents :=
    ((Equiv.refl _).sumCongr r').trans finSumFinEquiv
  have hl : ∀ i, J.curve (ε (.inl i)) = F.curve i ∧ J.framing (ε (.inl i)) = F.framing i :=
    fun i => ⟨join_curve_left hap i, join_framing_left hap i⟩
  have hr : ∀ a, J.curve (ε (.inr a)) = K.curve (r a) ∧ J.framing (ε (.inr a)) = K.framing (r a) :=
    fun a => ⟨join_curve_right hap _, join_framing_right hap _⟩
  have hl' : ∀ i, J'.curve (ε' (.inl i)) = F'.curve i ∧ J'.framing (ε' (.inl i)) = F'.framing i :=
    fun i => ⟨join_curve_left hap' i, join_framing_left hap' i⟩
  have hr' : ∀ a,
      J'.curve (ε' (.inr a)) = K'.curve (r' a) ∧ J'.framing (ε' (.inr a)) = K'.framing (r' a) :=
    fun a => ⟨join_curve_right hap' _, join_framing_right hap' _⟩
  have hKn : ∀ a, K.framingNumber (r a) = G.framingNumber (p.symm a) := fun a => by
    obtain ⟨h, hlk⟩ := (hτG a).2
    have := (hK a).2.2 0 (by simpa [discTwist_apply] using h)
    simp only [add_zero] at this
    rw [← hlk, ← this]
    simp [discTwist_apply]
  -- the numbering of the moved link
  let q : Fin F.numComponents ⊕ Fin L.numComponents ≃ Fin G.numComponents :=
    ((Equiv.ofInjective e e.injective).sumCongr p.symm).trans (Equiv.sumCompl (· ∈ range e))
  have hql : ∀ i, q (.inl i) = e i := fun i => rfl
  have hqr : ∀ a, q (.inr a) = p.symm a := fun a => rfl
  let π : Fin J.numComponents ≃ Fin G.numComponents := ε.symm.trans q
  have hcurve : ∀ a t, Φ.toFun 1 (G.curve (π a) t) = J.curve a t := fun a t => by
    obtain ⟨c, rfl⟩ := ε.surjective a
    rcases c with i | c
    · simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, hql, (he i).1, (hl i).1, hfix]
    · simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, hqr, (hr c).1, (hK c).1]
      exact ((hτG c).1 t).symm
  have hnum : ∀ a, J.framingNumber a = G.framingNumber (π a) := fun a => by
    obtain ⟨c, rfl⟩ := ε.surjective a
    rcases c with i | c
    · rw [framingNumber_eq_of_component (hl i).1 (hl i).2]
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, hql]
      exact (framingNumber_eq_of_component (he i).1 (he i).2).symm
    · rw [framingNumber_eq_of_component (hr c).1 (hr c).2, hKn]
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, hqr]
  have hmat : ∀ a b, J.linkingMatrix a b = G.linkingMatrix (π a) (π b) := fun a b => by
    by_cases hab : a = b
    · subst hab
      simpa [linkingMatrix] using hnum a
    · simp only [linkingMatrix, dif_neg hab, dif_neg (π.injective.ne hab)]
      have h := Link.linkingNumber_eq_of_isotopy (L := G.toLink) (L' := J.toLink) π.symm Φ
        (fun _ => CircleReparam.id)
        (fun i t => by
          show _ = J.curve (π.symm i) t
          rw [← hcurve (π.symm i) t, π.apply_symm_apply])
        (π.injective.ne hab)
      simpa only [Equiv.symm_apply_apply] using h
  have hGJ : G.IsIsotopicUnoriented J :=
    isIsotopicUnoriented_of_image π.symm Φ
      (fun c => by
        rw [← range_comp]
        exact congrArg range (funext fun t => by rw [comp_apply, ← hcurve, π.apply_symm_apply]))
      fun c => by rw [hnum, π.apply_symm_apply]
  -- shifted links
  have key : ∀ (t : ℤ) (v : Fin J.numComponents → ℝ → V) (hv : ∀ i, IsFraming (J.curve i) (v i))
      (v' : Fin J'.numComponents → ℝ → V) (hv' : ∀ i, IsFraming (J'.curve i) (v' i)),
      (∀ i, (⟨J.toLink, v, hv⟩ : SpatialFramedLink).framingNumber i =
        J.framingNumber i + (Sum.elim (0 : Fin F.numComponents → ℤ) (fun _ => t) ∘ ε.symm) i) →
      (∀ i, (⟨J'.toLink, v', hv'⟩ : SpatialFramedLink).framingNumber i =
        J'.framingNumber i + (Sum.elim (0 : Fin F'.numComponents → ℤ) (fun _ => t) ∘ ε'.symm) i) →
      (⟨J.toLink, v, hv⟩ : SpatialFramedLink).IsKirbyEquivalent ⟨J'.toLink, v', hv'⟩ := by
    intro t v hv v' hv' hn hn'
    have hrange : ∀ a, range (fun p => τ a (discTwist t p)) ⊆ C := fun a =>
      (range_comp_subset_range (discTwist t) (τ a)).trans (hτC a)
    have hrange' : ∀ a, range (fun p => χ (τ a (discTwist t p))) ⊆ χ '' C := fun a =>
      (range_comp_subset_range (discTwist t) (χ ∘ τ a)).trans (hτC' a)
    have hcirc : ∀ (f : Circle × ℂ → V), coreCircle (f ∘ discTwist t) = coreCircle f := fun f =>
      congrArg range (funext fun z => congrArg f (by rw [discTwist_apply, mul_zero]))
    refine isKirbyEquivalent_of_tubes (o := o) hT g hT' g' (hτ.twist t) (hτ'.twist t)
      (fun a p => (hχ _ (hτU a _)).2.1) hC hCF hrange hC' hCF' hrange' ε ε'
      (fun i => ⟨congrArg range (hl i).1, ?_⟩) (fun a => ⟨?_, fun h => ?_⟩)
      (fun i => ⟨congrArg range (hl' i).1, ?_⟩) (fun a => ⟨?_, fun h => ?_⟩)
    · rw [hn, framingNumber_eq_of_component (hl i).1 (hl i).2]; simp
    · show range (J.curve (ε (.inr a))) = coreCircle (τ a ∘ discTwist t)
      rw [hcirc, (hr a).1, (hK a).1, range_tubeCover_zero]
    · rw [hn, framingNumber_eq_of_component (hr a).1 (hr a).2]
      simpa using ((hK a).2.2 t h).symm
    · rw [hn', framingNumber_eq_of_component (hl' i).1 (hl' i).2]; simp
    · show range (J'.curve (ε' (.inr a))) = coreCircle ((χ ∘ τ a) ∘ discTwist t)
      rw [hcirc, (hr' a).1, (hK' a).1, range_tubeCover_zero]
    · rw [hn', framingNumber_eq_of_component (hr' a).1 (hr' a).2]
      simpa using ((hK' a).2.2 t h).symm
  refine ⟨_, J, J', ε, ε', hl, hl', ⟨π, fun i => ?_, hmat⟩, .rel _ _ (.inl hGJ), ?_, fun t => ?_,
    fun a => ⟨fun t => ?_, fun t => ?_, ?_⟩⟩
  · simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, hql]
  · refine key 0 J.framing J.isFraming J'.framing J'.isFraming (fun i => ?_) fun i => ?_
    · cases h : ε.symm i <;> simp [h]
    · cases h : ε'.symm i <;> simp [h]
  · obtain ⟨v, hv, hn, hm⟩ :=
      J.exists_linkingMatrix_add_diagonal (Sum.elim (0 : Fin F.numComponents → ℤ)
        (fun _ => t) ∘ ε.symm)
    obtain ⟨v', hv', hn', hm'⟩ :=
      J'.exists_linkingMatrix_add_diagonal (Sum.elim (0 : Fin F'.numComponents → ℤ)
        (fun _ => t) ∘ ε'.symm)
    rw [← hm, ← hm']
    exact (key t v hv v' hv' hn hn').sq_det_eq
  · rw [(hr a).1]; exact fun h => disjoint_left.1 hCF (hKC a t) h
  · rw [(hr' a).1]; exact fun h => disjoint_left.1 hCF' (hKC' a t) h
  -- the common frames
  have hsph : ∀ {L : Link}, ∀ x ∉ L.image, toSphereThree x ∉ L.sphereImage := fun x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  have hoff : range (τ a) ⊆ F.toLink.imageᶜ := fun x hx => disjoint_left.1 hCF (hτC a hx)
  have hP : IsOrientedTube o (coreCircle (ψ ∘ toSphereThree ∘ τ a))
      (ψ ∘ toSphereThree ∘ τ a) :=
    (hτ.tube a).comp_of_subset hoff
      (fun x hx y hy h =>
        toSphereThree_injective (g.exterior_injective (hsph x hx) (hsph y hy) h))
      (fun x hx => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
        (g.exterior_localDiffeomorph _ (hsph x hx)))
      fun x hx => (g.preservesOrientationAt_exterior (hsph x hx) F.toLink.isClosed_sphereImage).comp
        (preservesOrientationAt_toSphereThree x)
        ((g.exterior_localDiffeomorph _ (hsph x hx)).mdifferentiableAt (by simp))
        ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))
  obtain ⟨γ, hγ⟩ := hP.exists_coreFrames
  have hsm : ∀ {η : Fin L.numComponents → Circle × ℂ → V},
      IsFramedLinkTubes (standardOrientation 3) η → ContDiff ℝ ∞ (η a ∘ tubeCover) := fun hη =>
    contMDiff_iff_contDiff.1 fun x =>
      (((CircleSurgery.isLocalDiffeomorph_tubeCover x).comp _ _
        ((hη.tube a).isLocalDiffeomorph _))).contMDiffAt
  have hd : ∀ {L : Link} {T : Fin L.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
      {σ : Fin L.numComponents → ℝ × ℂ → M}, L.IsSurgeryGluing o T ψ σ → ∀ x ∉ L.image,
      MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x := fun g x hx =>
    ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (g.exterior_localDiffeomorph _ (hsph x hx))).mdifferentiableAt (by simp)
  refine ⟨γ, isFrameCurve_of_coreFrames (hsm hτ) (fun t => hd g _ (hoff (mem_range_self _)))
      (fun p => rfl) ((hr a).1.trans (hK a).1) ((hr a).2.trans (hK a).2.1) hγ,
    isFrameCurve_of_coreFrames (hsm hτ')
      (fun t => hd g' _ (hχ _ (hτU a _)).1) (fun p => ((hχ _ (hτU a p)).2.1).symm)
      ((hr' a).1.trans (hK' a).1) ((hr' a).2.trans (hK' a).2.1) hγ⟩

variable {C : Finset (Fin F.numComponents)} {C' : Finset (Fin F'.numComponents)}
  {s : ManifoldSpinStructure o 3} {m : ZMod 16}

/-- The sublink of a presentation of a spin manifold is characteristic. -/
theorem PresentsSpin.isCharacteristicSet (h : F.PresentsSpin C s) :
    IsCharacteristicSet F.linkingMatrix C := by
  obtain ⟨T, ψ, σ, hT, g, hpar⟩ := h
  obtain ⟨C₀, hC₀, hpar₀⟩ := exists_sublink hT g s
  suffices C = C₀ by rwa [this]
  ext j
  have h₁ := (hasSublinkParity_iff g C s).1 hpar j
  have h₀ := (hasSublinkParity_iff g C₀ s).1 hpar₀ j
  by_cases hj : j ∈ C <;> by_cases hj₀ : j ∈ C₀ <;> simp_all

/-- A residue of one presentation of a spin manifold is one of every other. -/
theorem PresentsSpin.hasRokhlinResidue (h : F.PresentsSpin C s) (h' : F'.PresentsSpin C' s)
    (hm : F.HasRokhlinResidue C m) : F'.HasRokhlinResidue C' m := by
  classical
  have hC' := h'.isCharacteristicSet
  obtain ⟨T, ψ, σ, hT, g, hpar⟩ := h
  obtain ⟨T', ψ', σ', hT', g', hpar'⟩ := h'
  obtain ⟨G, E, e, he, hchar, hodd, hE, hGE, rfl⟩ := hm
  obtain ⟨k, J, J', ε, ε', hl, hl', ⟨π, hπ, hmat⟩, hGJ, hJJ', hdet, hextra⟩ :=
    exists_transferred_extension hT g hT' g' he
  let e' : Fin F'.numComponents ↪ Fin J'.numComponents :=
    ⟨ε' ∘ Sum.inl, ε'.injective.comp Sum.inl_injective⟩
  have hext : F.IsExtension J ⟨ε ∘ Sum.inl, ε.injective.comp Sum.inl_injective⟩ := hl
  have hext' : F'.IsExtension J' e' := hl'
  -- linking numbers with the sublinks
  have hlk : ∀ (A : SpatialFramedLink) {i j : Fin A.numComponents}, i ≠ j →
      (A.linkingMatrix i j : ℝ) = gaussLinkingIntegral (A.curve i) (A.curve j) :=
        fun A i j hij => by
    rw [linkingMatrix, dif_neg hij]
    exact linkingNumber_cast _
  have hne : ∀ a i, ε (.inr a) ≠ ε (.inl i) := fun a i h => by simpa using ε.injective h
  have hne' : ∀ a i, ε' (.inr a) ≠ ε' (.inl i) := fun a i h => by simpa using ε'.injective h
  have hfresh : ∀ a, (J'.framingNumber (ε' (.inr a)) : ZMod 2) =
      ∑ j ∈ C', (J'.linkingMatrix (ε' (.inr a)) (ε' (.inl j)) : ZMod 2) := fun a => by
    obtain ⟨hoff, hoff', γ, hγ, hγ'⟩ := hextra a
    have h₁ := hpar J _ hoff γ hγ (fun j => J.linkingMatrix (ε (.inr a)) (ε (.inl j)))
      fun j => (hlk J (hne a j)).trans (congrArg _ (hl j).1)
    have h₂ := hpar' J' _ hoff' γ hγ' (fun j => J'.linkingMatrix (ε' (.inr a)) (ε' (.inl j)))
      fun j => (hlk J' (hne' a j)).trans (congrArg _ (hl' j).1)
    have h₃ : (J.framingNumber (ε (.inr a)) : ZMod 2) =
        ∑ j ∈ C, (J.linkingMatrix (ε (.inr a)) (ε (.inl j)) : ZMod 2) := by
      have := hchar (π (ε (.inr a)))
      simp only [Finset.sum_map, ← hπ, ← hmat] at this
      rw [this]
      simp [linkingMatrix]
    rw [h₁, ← h₃, add_assoc, add_assoc, add_right_inj] at h₂
    have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [htwo, eq_comm, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at h₂
    exact h₂
  have hcharJ : IsCharacteristicSet J'.linkingMatrix (C'.map e') := fun i => by
    obtain ⟨c, rfl⟩ := ε'.surjective i
    rw [Finset.sum_map]
    rcases c with i | a
    · have := hC' i
      simp only [← hext'.linkingMatrix_eq] at this
      exact this
    · exact (hfresh a).symm.trans (by simp [linkingMatrix])
  have habs : J'.linkingMatrix.det.natAbs = G.linkingMatrix.det.natAbs :=
    (IsKirbyEquivalent.natAbs_det_eq (L := G) (L' := J') (hGJ.trans _ _ _ hJJ')).symm
  have hodd' : Odd J'.linkingMatrix.det := by
    rwa [← Int.natAbs_odd, habs, Int.natAbs_odd]
  -- the signatures
  set A := J.linkingMatrix.submatrix ε ε with hA
  set A' := J'.linkingMatrix.submatrix ε' ε' with hA'
  have hshift : ∀ {n k : ℕ} {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
      (η : Fin n ⊕ Fin k ≃ Fin m) (t : ℤ),
      (B.submatrix η η + Matrix.diagonal (Sum.elim (0 : Fin n → ℤ) fun _ => t)).det =
        (B + Matrix.diagonal (Sum.elim (0 : Fin n → ℤ) (fun _ => t) ∘ η.symm)).det :=
          fun B η t => by
    rw [← Matrix.det_submatrix_equiv_self η (B + _)]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
  have hsig : IntegralForm.signature J.linkingMatrix - IntegralForm.signature F.linkingMatrix =
      IntegralForm.signature J'.linkingMatrix - IntegralForm.signature F'.linkingMatrix := by
    have hdet0 : ∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}, Odd B.det → B.det ≠ 0 := fun h h0 => by
      rw [h0] at h
      exact Int.not_even_iff_odd.2 h Even.zero
    have hJ : J.linkingMatrix = G.linkingMatrix.submatrix π π := Matrix.ext hmat
    have h := IntegralForm.signature_sub_eq_of_sq_det_eq (A := A) (A' := A')
      (J.isSymm_linkingMatrix.submatrix ε)
      (J'.isSymm_linkingMatrix.submatrix ε')
      (by rw [hA, Matrix.det_submatrix_equiv_self, hJ, Matrix.det_submatrix_equiv_self]
          exact hdet0 hodd)
      (by rw [hA', Matrix.det_submatrix_equiv_self]; exact hdet0 hodd')
      (fun t => by rw [hA, hA', hshift, hshift]; exact hdet t)
    rw [hA, hA', IntegralForm.signature_submatrix_equiv,
      IntegralForm.signature_submatrix_equiv,
      show (J.linkingMatrix.submatrix ε ε).toBlocks₁₁ = F.linkingMatrix from
        Matrix.ext fun i j => hext.linkingMatrix_eq i j,
      show (J'.linkingMatrix.submatrix ε' ε').toBlocks₁₁ = F'.linkingMatrix from
        Matrix.ext fun i j => hext'.linkingMatrix_eq i j] at h
    exact h
  have hσ : IntegralForm.signature J.linkingMatrix = IntegralForm.signature G.linkingMatrix := by
    rw [show J.linkingMatrix = G.linkingMatrix.submatrix π π from Matrix.ext hmat,
      IntegralForm.signature_submatrix_equiv]
  refine ⟨J', E, e', hext', hcharJ, hodd', hE,
    ((hGJ.trans _ _ _ hJJ').symm _ _).trans _ _ _ hGE, congrArg _ ?_⟩
  omega

/-- The presentations of a spin manifold have one residue. -/
theorem PresentsSpin.residue_eq {m' : ZMod 16} (h : F.PresentsSpin C s)
    (h' : F'.PresentsSpin C' s) (hm : F.HasRokhlinResidue C m)
    (hm' : F'.HasRokhlinResidue C' m') : m = m' :=
  (h.hasRokhlinResidue h' hm).unique hm'

end SpatialFramedLink

end Canon

end
