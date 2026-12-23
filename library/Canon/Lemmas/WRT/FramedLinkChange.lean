/-
A closed 3-manifold with a value for one framed link has one for every framed link.
-/
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.Chartwise.Diffeomorph
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.WRT.SurgeredLinkPairValue
import Canon.WRT.TQFT

/-!
# Values of the invariants for another link

A value of the Reshetikhin–Turaev invariant of a closed 3-manifold `M` with a framed link `L` is
read off from a surgery presentation of the pair `(M, L)`.  If one link in `M` has such a
presentation then so has every other: the presentation makes `M` the result of a surgery on the
3-sphere, by Moise's theorem up to a diffeomorphism, and a link in the result of a surgery is moved
off the cores of the surgery solid tori, so that it comes from a link in the complement of the
surgery link.

## Main results

* `Kirby.IsSurgery.exists_diffeomorph_isOrientedDehnSurgery`: a smooth 3-manifold homeomorphic to
  the result of a surgery is diffeomorphic to one.
* `WRT.IsPairValue.exists_framedLink`: a closed connected 3-manifold with a value for one framed
  link has one for every framed link.
* `WRT.IsExtendedValue.exists_framedLink`: the same for closed extended 3-manifolds.
-/

open scoped Manifold ContDiff
open Set Metric BordismB

noncomputable section

/-- The part of a framed link in an open and closed subset is a framed link of the subset. -/
theorem Skein.FramedLink.exists_eq_preimage_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold I ∞ N] (L : FramedLink I N)
    {U : TopologicalSpace.Opens N} (hU : IsClosed (U : Set N)) :
    ∃ K : FramedLink I U, (K : Set U) = Subtype.val ⁻¹' (L : Set N) := by
  classical
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hmem : ∀ i, (∃ p, b i p ∈ U) → ∀ p, b i p ∈ U := fun i hi q =>
    ((IsClopen.preimage ⟨hU, U.isOpen⟩ (hb.1 i).continuous).eq_univ hi).symm.subset (mem_univ q)
  let e := Fintype.equivFin {i // ∃ p, b i p ∈ U}
  obtain ⟨K, hK⟩ := exists_of_forall_mem_opens (U := U)
    (hb.reindex (Subtype.val_injective.comp e.symm.injective)) fun k => hmem _ (e.symm k).2
  refine ⟨K, Set.ext fun y => ?_⟩
  rw [← Subtype.val_injective.mem_set_image (s := (K : Set U)), hK]
  constructor
  · rintro ⟨k, s, t, ht, h⟩
    exact hL.symm.subset ⟨e.symm k, s, t, ht, h⟩
  · intro hy
    obtain ⟨i, s, t, ht, h⟩ := hL.subset hy
    exact ⟨e ⟨i, (s, t), h.symm ▸ y.2⟩, s, t, ht, by simpa using h⟩

/-- A closed connected smooth 3-manifold homeomorphic to a result of surgery on a framed link in
the 3-sphere is, with either orientation, the result of an oriented Dehn surgery on a link, up to
an orientation preserving diffeomorphism. -/
theorem Kirby.IsSurgery.exists_diffeomorph_isOrientedDehnSurgery {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {o' : Manifold.Orientation I M'}
    (h : Kirby.IsSurgery L M' o') {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (e : M ≃ₜ M') :
    ∃ (F : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube F)
      (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        oN ∧ oN.Preserves o Φ := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨N, _, _, _, oN, hs⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have : T2Space N := hs.1
  have : CompactSpace N := by
    obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hs
    exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  obtain ⟨e'⟩ := Kirby.IsSurgery.nonempty_homeomorph h
    (⟨inferInstance, T, hlk, Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs⟩ :
      Kirby.IsSurgery L N oN)
  let f : M ≃ₜ N := e.trans e'
  have : CompactSpace M := f.symm.compactSpace
  have : ConnectedSpace N := f.surjective.connectedSpace f.continuous
  obtain ⟨Φ⟩ := Port.nonempty_diffeomorph_of_homeomorph oN.toPort o.toPort f.symm
  rcases oN.preserves_or_neg_of_diffeomorph o Φ with hΦ | hΦ
  · exact ⟨_, T, N, _, _, _, oN, Φ, hs, hΦ⟩
  · refine ⟨_, _, N, _, _, _, -oN, Φ,
      hs.mapDiffeo_conj Manifold3.UnknotSurgery.conjDiffeomorph_preserves_neg, fun x => ?_⟩
    simpa only [Manifold.Orientation.neg_neg] using (hΦ x).neg_neg

namespace WRT

/-- **A closed connected 3-manifold with a value for one framed link has one for every framed
link.** -/
theorem IsPairValue.exists_framedLink {p : ℕ} {A : ℂˣ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {Λ : Skein.FramedLink (𝓡∂ 3) M} {z : ℂ} (h : IsPairValue p A M o Λ z)
    (Λ' : Skein.FramedLink (𝓡∂ 3) M) : ∃ z', IsPairValue p A M o Λ' z' := by
  obtain ⟨D, oD, f, c, ⟨k, l, L, T, e, g, hfr, -, -, ⟨φ, h1, h2, h3⟩, -⟩, -⟩ := h
  have hS : Kirby.IsSurgery ⟨L.toLink.sublink (Fin.castAddEmb l),
      fun i => L.framing (Fin.castAdd l i)⟩ M o :=
    ⟨inferInstance, T.relabel (Fin.castAddEmb l) fun _ => false, fun i =>
      (T.sphereLinkingNumber_corePair_relabel (Fin.castAddEmb l) _ i).trans (hfr (Fin.castAdd l i)),
      φ, g, h1, h2, h3⟩
  let d := Manifold.OverEuclidean.diffeomorph 3 M ∞
  have : T2Space (Manifold.OverEuclidean 3 M) := d.symm.toHomeomorph.isEmbedding.t2Space
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) :=
    d.toHomeomorph.surjective.connectedSpace d.toHomeomorph.continuous
  obtain ⟨F, T', N, _, _, _, oN, Φ, hs, hΦ⟩ := hS.exists_diffeomorph_isOrientedDehnSurgery
    (Manifold.OverEuclidean.orientation 3 o) d.symm.toHomeomorph
  let Ψ : N ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ M := Φ.trans d.symm
  have hΨ : oN.Preserves o Ψ := fun x =>
    (Manifold.ModelChange.preserves_equiv_symm _ _ o (Φ x)).comp (hΦ x)
      (d.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  have : T2Space N := hs.1
  obtain ⟨z', hz'⟩ := exists_isPairValue_of_isOrientedDehnSurgery p A hs ⟨Ψ.symm '' Λ',
    Skein.FramedLink.exists_bands_image_of_preserves Ψ.symm.contMDiff Ψ.symm.injective
      hΨ.diffeomorph_symm Λ'⟩
  exact ⟨z', hz'.of_homeomorph Ψ.toHomeomorph Ψ.contMDiff hΨ
    (Ψ.toHomeomorph.toEquiv.image_symm_image Λ').symm⟩

/-- **A closed extended 3-manifold with a value for one framed link has one for every framed
link.** -/
theorem IsExtendedValue.exists_framedLink {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface}
    {X : ExtendedBordismB E E'} {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    ∃ z', IsExtendedValue p A X L' z' := by
  obtain ⟨hE, hE', n, U, v, hconn, hdisj, hcover, hU, -⟩ := h
  have hcl : ∀ i, IsClosed (U i : Set X.toBordismB.carrier) := fun i =>
    isClosed_of_closure_subset fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
      by_contra hxi
      have hij : i ≠ j := by rintro rfl; exact hxi hj
      exact (((TopologicalSpace.Opens.coe_disjoint.2 (hdisj i j hij)).closure_left
        (U j).isOpen).le_bot ⟨hx, hj⟩)
  have : BoundarylessManifold (𝓡∂ (2 + 1)) X.toBordismB.carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty <| X.toBordismB.boundary_eq.trans <| by
      rw [eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × E.surface.carrier | p.1.1 0 = 0},
        eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × E'.surface.carrier | p.1.1 0 = 0},
        image_empty, image_empty, union_empty]
  have hv : ∀ i, ∃ z', ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
      (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (U i)),
      oU.Preserves X.toBordismB.orientation Subtype.val ∧
      (Λ : Set (U i)) = Subtype.val ⁻¹' (L' : Set X.toBordismB.carrier) ∧
      IsPairValue p A (U i) oU Λ z' := fun i => by
    obtain ⟨oU, Λ, ho, -, hv⟩ := hU i
    obtain ⟨Λ', hΛ'⟩ := L'.exists_eq_preimage_opens (hcl i)
    have : ConnectedSpace (U i) := isConnected_iff_connectedSpace.1 (hconn i)
    have : BoundarylessManifold (𝓡∂ (2 + 1)) (U i) := ⟨fun x =>
      (Skein.isInteriorPoint_opens_iff x).2 BoundarylessManifold.isInteriorPoint⟩
    obtain ⟨z', hz'⟩ := hv.exists_framedLink Λ'
    exact ⟨z', oU, Λ', ho, hΛ', hz'⟩
  choose v' hv' using hv
  exact ⟨_, hE, hE', n, U, v', hconn, hdisj, hcover, hv', rfl⟩

end WRT

end
