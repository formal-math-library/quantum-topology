/-
Moving cuts into general position.
-/
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.PolyhedralGerms
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.Lemmas.StatementNotions.PLFields.Proofs.Bicollar
import Canon.Lemmas.StatementNotions.PLFields.Proofs.TransverseLevels

/-!
# Moving cuts into general position

A cut of a compact piecewise-linear manifold becomes transverse to finitely many given polyhedra,
for instance to the cells of an embedded cell complex, after an arbitrarily small piecewise-linear
homeomorphism of the manifold.  For the cut is the middle of a cylinder, and all but finitely many
levels of the cylinder are transverse to the polyhedra.

## Main results

* `PLBlob.exists_homeo_isTransverse`: cuts in general position.
-/

open Set CategoryTheory PLTopology Filter Topology

namespace PLBlob

/-- Transversality at a point is a property of the germs there. -/
theorem IsTransverse.exists_isGermIso {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {a : V → V'} {b : V' → V} {P Y : Set V} {x : V}
    {Q Y' : Set V'} {y : V'} (h : IsGermIso a b P x Q y) (hYP : Y ⊆ P) (hYQ : Y' ⊆ Q) (hx : x ∈ Y)
    (hY : ∀ᶠ z in 𝓝[P] x, z ∈ Y ↔ a z ∈ Y') {𝓢 : Set (Set V)} {σ : Set V → Set V'}
    (hσ : ∀ S ∈ 𝓢, ∀ᶠ z in 𝓝[P] x, z ∈ S ↔ a z ∈ σ S) (h' : IsTransverse Q Y' (σ '' 𝓢)) :
    ∃ f g, IsGermIso f g P x (Y ×ˢ univ) (x, (0 : ℝ)) ∧ (∀ᶠ z in 𝓝[Y] x, f z = (z, 0)) ∧
      ∀ S ∈ 𝓢, ∀ᶠ z in 𝓝[P] x, z ∈ S ↔ (f z).1 ∈ S := by
  have hr := h.inter hx hY
  rw [inter_eq_right.2 hYP, inter_eq_right.2 hYQ] at hr
  obtain ⟨f, g, hf, hf0, hfS⟩ := h' y hr.mem_right
  refine ⟨_, _, (h.trans hf).trans (hr.symm.prodMap (.refl (mem_univ (0 : ℝ)))), ?_, fun S hS => ?_⟩
  · filter_upwards [hr.left_inv, hr.tendsto.eventually hf0] with z hz hz'
    simp [hz', hz.2]
  · have ht : Tendsto (fun z => (f (a z)).1) (𝓝[P] x) (𝓝[Q] y) := by
      have h1 := hf.tendsto.comp h.tendsto
      rw [nhdsWithin_prod_eq] at h1
      exact (tendsto_fst.comp h1).mono_right (nhdsWithin_mono _ hYQ)
    filter_upwards [hσ S hS, h.tendsto.eventually (hfS _ (mem_image_of_mem σ hS)),
      ht.eventually (h.symm.tendsto.eventually (hσ S hS)), ht.eventually h.right_inv]
      with z h1 h2 h3 h4
    rw [h1, h2]
    exact (h4.2 ▸ h3).symm

/-- A homeomorphism of `[0, 2]` which moves the midpoint to `t`, and no point further. -/
theorem OneBall.exists_slide {t : ℝ} (ht : 1 < t) (ht' : t < 2) :
    ∃ f : OneBall.mk two_pos ⟶ OneBall.mk two_pos,
      (∀ r, r.1 = 1 → (f.1 r).1 = t) ∧ ∀ r, |(f.1 r).1 - r.1| ≤ t - 1 := by
  let m (r : ℝ) : ℝ := min (t * r) (2 * t - 2 + (2 - t) * r)
  have hm : IsPLOn m univ :=
    have h (c : ℝ) : IsPLOn (fun r : ℝ => c * r) univ :=
      isPLOn_of_isLinearMap (LinearMap.mulLeft ℝ c).isLinear _
    (h t).min ((isPLOn_const _ _).add (h (2 - t)))
  have h1 {r : ℝ} (h : r ≤ 1) : m r = t * r := min_eq_left (by nlinarith)
  have h2 {r : ℝ} (h : 1 ≤ r) : m r = 2 * t - 2 + (2 - t) * r := min_eq_right (by nlinarith)
  have hmono : StrictMono m := fun x y h => min_lt_min (by nlinarith) (by nlinarith)
  have h00 : m 0 = 0 := (h1 zero_le_one).trans (mul_zero t)
  have h22 : m 2 = 2 := (h2 one_le_two).trans (by ring)
  obtain ⟨f, hf⟩ := OneBall.exists_hom two_pos two_pos
    (fun r => ⟨m r, h00.symm.trans_le (hmono.monotone r.2.1), (hmono.monotone r.2.2).trans_eq h22⟩)
    ((isPL_iff_isPLOn (f' := m) fun _ => rfl).2 fun _ _ => ⟨univ, univ_mem, hm⟩)
    (fun x y h => hmono h) h00 h22
  have hf' (r) : (f.1 r).1 = m r.1 := congrArg Subtype.val (hf r)
  refine ⟨f, fun r hr => by rw [hf', hr, h1 le_rfl, mul_one], fun r => ?_⟩
  have h0 : (0 : ℝ) ≤ r := r.2.1
  have h0' : (r : ℝ) ≤ 2 := r.2.2
  rw [hf', abs_le]
  rcases le_total r.1 1 with h | h
  · rw [h1 h]
    constructor <;> nlinarith
  · rw [h2 h]
    constructor <;> nlinarith

section Embedding

variable {k l : ℕ} {P : Manifold l} {M : Manifold k} {c : P → M} (hc : IsPL c)
  (hci : Function.Injective c)
include hc hci

/-- An embedding of a manifold is an isomorphism of germs wherever its image is a neighbourhood. -/
theorem exists_isGermIso_embedding : ∃ C D, (∀ q : P, C q = (c q : Fin M.ambientDim → ℝ)) ∧
    (∀ q : P, D (c q) = (q : Fin P.ambientDim → ℝ)) ∧
      ∀ q, range c ∈ 𝓝 (c q) → IsGermIso D C M.carrier (c q) P.carrier q := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hc hci
  obtain ⟨C, hC⟩ := exists_extension e
  obtain ⟨D, hD⟩ := exists_extension e.symm
  have hCc (q : P) : C q = c q := (hC q).trans (he q)
  have hDc (q : P) : D (c q) = (q : Fin P.ambientDim → ℝ) := by
    rw [← he, hD, e.symm_apply_apply]
  refine ⟨C, D, hCc, hDc, fun q hq => ?_⟩
  have hn := mem_nhds_subtype_iff_nhdsWithin.1 hq
  refine ⟨(c q).2, hDc q, nhdsWithin_eq_of_subset (Subtype.coe_image_subset _ _) hn ▸
    (isPL_iff_isPLOn hD).1 e.symm.isPL _ ⟨_, ⟨q, rfl⟩, rfl⟩,
    (isPL_iff_isPLOn hC).1 e.isPL q q.2, ?_, ?_⟩
  · filter_upwards [hn]
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [hDc]
    exact ⟨z.2, hCc z⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hCc ⟨z, hz⟩]
    exact ⟨(c _).2, hDc _⟩

/-- The part of a compact polyhedron in an embedded manifold is a compact polyhedron. -/
theorem isCompactPolyhedron_preimage {S : Set (Fin M.ambientDim → ℝ)}
    (hS : Geometry.SimplicialComplex.IsCompactPolyhedron S) :
    Geometry.SimplicialComplex.IsCompactPolyhedron
      {z | ∃ h : z ∈ P.carrier, (c ⟨z, h⟩ : Fin M.ambientDim → ℝ) ∈ S} := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hc hci
  obtain ⟨C, hC⟩ := exists_extension e
  obtain ⟨D, hD⟩ := exists_extension e.symm
  have hCc (q : P) : C q = c q := (hC q).trans (he q)
  have hDc (q : P) : D (c q) = (q : Fin P.ambientDim → ℝ) := by
    rw [← he, hD, e.symm_apply_apply]
  have hP : Geometry.SimplicialComplex.IsCompactPolyhedron (C '' P.carrier) :=
    Canon.GluingSpines.isCompactPolyhedron_image
      (isCompactPolyhedron_of_isLocallyCube P.isCompact P.isLocallyCube)
      ((isPL_iff_isPiecewiseAffineOn hC).1 e.isPL)
  have hCP : C '' P.carrier = Subtype.val '' range c := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, (hCc ⟨z, hz⟩).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, z.2, hCc z⟩
  have := Canon.GluingSpines.isCompactPolyhedron_image (isCompactPolyhedron_inter hS hP)
    (((isPL_iff_isPiecewiseAffineOn hD).1 e.symm.isPL).mono (inter_subset_right.trans hCP.subset))
  convert this
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨_, ⟨h, z, hz, hCc ⟨z, hz⟩⟩, hDc ⟨z, hz⟩⟩
  · rintro ⟨_, ⟨h, z, hz, rfl⟩, rfl⟩
    rw [hCc ⟨z, hz⟩] at h ⊢
    rw [hDc]
    exact ⟨hz, h⟩

end Embedding

/-- **A cut becomes transverse to finitely many polyhedra** after a small homeomorphism. -/
theorem exists_homeo_isTransverse {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    {𝓢 : Set (Set (Fin W.ambientDim → ℝ))} (hS : 𝓢.Finite)
    (hS' : ∀ S ∈ 𝓢, Geometry.SimplicialComplex.IsCompactPolyhedron S) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : W.Homeo W, (∀ p, dist (e p) p < ε) ∧
      IsTransverse W.carrier (Subtype.val '' (e '' g.cut)) 𝓢 := by
  obtain ⟨c, hc, hci, hc1, hco, hce⟩ := g.exists_bicollar
  let Z : Manifold (k + 1) := g.seam.cylinder (.mk two_pos)
  obtain ⟨C, D, -, hDc, hCD⟩ := exists_isGermIso_embedding hc hci
  let σ (S : Set (Fin W.ambientDim → ℝ)) : Set (Fin Z.ambientDim → ℝ) :=
    {z | ∃ h : z ∈ Z.carrier, (c ⟨z, h⟩ : Fin W.ambientDim → ℝ) ∈ S}
  -- a regular level
  obtain ⟨T, hT, hT'⟩ := exists_finite_isTransverse_level Z
    (h := fun q => (g.seam.cylinderHeight (.mk two_pos) q).1)
    (isPL_apply_zero (f := g.seam.cylinderHeight (.mk two_pos)) fun _ => rfl) (hS.image σ)
    (by rintro _ ⟨S, hS, rfl⟩; exact isCompactPolyhedron_preimage hc hci (hS' S hS))
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc.continuous) ε hε
  obtain ⟨t, ⟨ht, htδ⟩, htT⟩ := (Ioo_infinite (show (1 : ℝ) < min 2 (1 + δ) by
    simp [hδ])).exists_notMem_finite hT
  obtain ⟨f, hf1, hf⟩ := OneBall.exists_slide ht (htδ.trans_le (min_le_left _ _))
  obtain ⟨e, he, he'⟩ := hce f
  refine ⟨e, fun p => ?_, ?_⟩
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he]
      refine hcδ ((dist_pi_lt_iff hδ).2 (Fin.cases ?_ fun i => ?_))
      · exact (hf _).trans_lt (by linarith [htδ.trans_le (min_le_right _ _)])
      · exact (dist_self _).trans_lt hδ
    · rw [he' p hp, dist_self]
      exact hε
  · have hcut (w) : w ∈ Subtype.val '' (e '' g.cut) ↔ ∃ q : Z, (c q : Fin W.ambientDim → ℝ) = w ∧
        (g.seam.cylinderHeight (.mk two_pos) q).1 = t := by
      constructor
      · rintro ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
        let q := g.seam.slice (J := .mk two_pos) ⟨1, zero_le_one, one_le_two⟩ y
        refine ⟨g.seam.cylinderHomeo f q, ?_, hf1 _ rfl⟩
        rw [← he, hc1 q rfl]
        rfl
      · rintro ⟨q, rfl, hq⟩
        obtain ⟨q, rfl⟩ := EquivLike.surjective (g.seam.cylinderHomeo f) q
        have hq' : (g.seam.cylinderHeight (.mk two_pos) q).1 = 1 := congrArg Subtype.val
          (EquivLike.injective f.1 (Subtype.ext (hq.trans
            (hf1 ⟨1, zero_le_one, one_le_two⟩ rfl).symm)))
        refine ⟨_, ⟨_, ⟨g.seam.cylinderProj (.mk two_pos) q, rfl⟩, rfl⟩, ?_⟩
        rw [← he, hc1 q hq']
        rfl
    intro w hw
    obtain ⟨q, rfl, hq⟩ := (hcut w).1 hw
    have hn : range c ∈ 𝓝 (c q) := mem_of_superset (hco.mem_nhds ⟨q, ⟨by linarith, by
      linarith [htδ.trans_le (min_le_left _ _)]⟩, rfl⟩) (image_subset_range _ _)
    have hg := hCD q hn
    replace hn := mem_nhds_subtype_iff_nhdsWithin.1 hn
    refine IsTransverse.exists_isGermIso (σ := σ) hg (Subtype.coe_image_subset _ _)
      (Subtype.coe_image_subset _ _) hw ?_ (fun S hS => ?_) (hT' t htT)
    · filter_upwards [hn]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [hDc, hcut, Subtype.val_injective.mem_set_image]
      exact ⟨fun ⟨q, h, hq⟩ => hci (Subtype.ext h) ▸ hq, fun h => ⟨z, rfl, h⟩⟩
    · filter_upwards [hn]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [hDc]
      exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

end PLBlob
