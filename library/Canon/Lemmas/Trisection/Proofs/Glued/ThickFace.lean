/-
The faces of a diagram thickened to both sides.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Bridge.Proofs.Trisection.Glued.Thickening
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Trisection.Proofs.Glued.Plane
import Canon.Trisection.Proofs.Move.RayFace

/-!
# Thickened faces

Each face of a diagram has a thickening to both sides which near the surface is the strip along
the ray of the face.

## Main definitions

* `HandleCalculus.sideCoords`: the thickened surface in the coordinates along a side.
* `HandleCalculus.IsThickFace`: a thickened face.

## Main results

* `HandleCalculus.IsDiagramTube.exists_thickFace`: every face has one.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Coordinates

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]

/-- The thickened surface in the coordinates along the side of a colour. -/
def sideCoords (c : Fin 3) :
    ((S × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ), (𝓡 2).prod (𝓡 2)⟯ S × E2 where
  toFun q := (q.1.1, stripPoint c (q.1.2 - 1) q.2)
  invFun q := ((q.1, above c q.2 + 1), along c q.2)
  left_inv q := by simp [above_stripPoint, along_stripPoint]
  right_inv q := by simp [stripPoint_above_along]
  contMDiff_toFun := by
    have e : ∀ q : (S × ℝ) × ℝ, stripPoint c (q.1.2 - 1) q.2 =
        q.1.2 • Trisection.polar 1 (2 * π * (c : ℝ) / 3) +
          q.2 • Trisection.polar √3 (2 * π * (c : ℝ) / 3 + π / 2) := fun q => by
      simp [stripPoint, smul_polar, mul_comm]
    simp only [e]
    exact contMDiff_fst.fst.prodMk ((contMDiff_fst.snd.smul contMDiff_const).add
      (contMDiff_snd.smul contMDiff_const))
  contMDiff_invFun := by
    have h1 : ContDiff ℝ ∞ fun w => above c w + 1 :=
      ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const).add contDiff_const
    have h2 : ContDiff ℝ ∞ (along c) := (contDiff_id.inner ℝ contDiff_const).div_const _
    exact (contMDiff_fst.prodMk (h1.contMDiff.comp contMDiff_snd)).prodMk
      (h2.contMDiff.comp contMDiff_snd)

/-- A sector tube stays one when the plane is shrunk to the disc. -/
theorem IsSectorTube.comp_shrink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {piece : Fin 3 → Set M} {Φ : S × E2 → M}
    (h : IsSectorTube piece Φ) : IsSectorTube piece fun q => Φ (q.1, shrink 1 q.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrink one_pos))
  isLocalDiffeomorph q := ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap
    (isLocalDiffeomorph_shrink one_pos) q).comp _ _ (h.isLocalDiffeomorph _)
  preimage_eq c := by
    ext q
    have hpos : 0 < 1 * (√(1 + ‖q.2‖ ^ 2))⁻¹ := by positivity
    show (q.1, shrink 1 q.2) ∈ Φ ⁻¹' piece c ↔ _
    rw [h.preimage_eq, mem_prod, mem_prod, shrink, smul_mem_sector_iff hpos]
  iInter_eq := by
    rw [h.iInter_eq]
    ext p
    constructor
    · rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, by simp [shrink]⟩
    · rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, by simp [shrink]⟩

end Coordinates

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The face of the colour `c`, parametrised by the side `A` of the thickened surface `χ` in the
boundary of the model, is **thickened to both sides** by `η`, up to the height `ε`: near the surface
the thickened face is the strip along the ray of the colour. -/
structure IsThickFace (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × E2 → X.carrier) (piece : Fin 3 → Set X.carrier) (c : Fin 3) (ε : ℝ)
    (χ : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k c)).carrier)
    (A : Set (PieceSplitting.boundary (T.k c)).carrier)
    (η : (PieceSplitting.boundary (T.k c)).carrier × ℝ → X.carrier) : Prop where
  /-- The thickened surface is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ χ
  /-- It is embedded. -/
  injective : Injective χ
  /-- The side is a smooth handlebody. -/
  isSmoothHandlebody : Manifold3.IsSmoothHandlebody T.genus A
  /-- It is the positive side. -/
  mem_iff : ∀ x a, χ (x, a) ∈ A ↔ 0 ≤ a
  /-- It is bounded by the surface. -/
  frontier_eq : frontier A = range fun x => χ (x, 0)
  /-- The curves of the colour bound discs in it. -/
  exists_disc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → (PieceSplitting.boundary (T.k c)).carrier,
    IsEmbedding F ∧ range F ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = χ (T.curve c i u, 0)
  /-- The thickening is smooth. -/
  isLocalDiffeomorphAt : ∀ y ∈ A, ∀ t, |t| < ε →
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η (y, t)
  /-- It is embedded, also past the surface. -/
  injOn : InjOn η ((A ∪ χ '' (univ ×ˢ Ioo (-ε) ε)) ×ˢ Ioo (-ε) ε)
  /-- Near the surface it is the strip. -/
  apply_surface : ∀ x a t, |a| < ε → |t| < ε → η (χ (x, a), t) = Φ (x, stripPoint c (a - 1) t)
  /-- It begins at the face. -/
  image_eq : (fun y => η (y, 0)) '' A = piece (c + 2) ∩ piece c
  /-- The piece is the positive side of the face. -/
  mem_piece_iff : ∀ y ∈ A, ∀ t, |t| < ε → (η (y, t) ∈ piece c ↔ 0 ≤ t)
  /-- The third piece is met in the surface only. -/
  notMem_piece : ∀ y ∈ A, ∀ t, |t| < ε → η (y, t) ∈ piece (c + 1) → y ∈ frontier A ∧ t = 0

/-- A linear coordinate on the line. -/
def lineEquiv : ℝ ≃L[ℝ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

theorem lineEquiv_apply (a : ℝ) : lineEquiv a 0 = a :=
  rfl

/-- On the side of the ray the sector is above it. -/
theorem stripPoint_mem_sector_iff (c : Fin 3) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    stripPoint c (a - 1) t ∈ Trisection.sector c ↔ 0 ≤ t := by
  have h1 := above_add_one c (stripPoint c (a - 1) t)
  rw [above_stripPoint, along_stripPoint] at h1
  rw [mem_sector_iff_along, along_stripPoint, and_iff_left_iff_imp]
  intro ht
  linarith

/-- The third sector is met in the centre only. -/
theorem stripPoint_mem_sector_add_one (c : Fin 3) {a t : ℝ} (ha : 0 ≤ a)
    (h : stripPoint c (a - 1) t ∈ Trisection.sector (c + 1)) : a = 0 ∧ t = 0 := by
  have h1 := above_add_one c (stripPoint c (a - 1) t)
  have h2 := above_add_two_add_one c (stripPoint c (a - 1) t)
  have h3 := along_sum c (stripPoint c (a - 1) t)
  rw [above_stripPoint, along_stripPoint] at h1
  rw [along_stripPoint] at h2 h3
  rw [mem_sector_iff_along, show c + 1 + 1 = c + 2 by fin_cases c <;> rfl] at h
  obtain ⟨h4, h5⟩ := h
  constructor <;> linarith

/-- The sectors meet in the ray. -/
theorem stripPoint_mem_ray (c : Fin 3) {a t : ℝ}
    (h : stripPoint c (a - 1) t ∈ Trisection.sector c)
    (h' : stripPoint c (a - 1) t ∈ Trisection.sector (c + 2)) : t = 0 ∧ 0 ≤ a := by
  have h1 := above_add_one c (stripPoint c (a - 1) t)
  rw [above_stripPoint, along_stripPoint] at h1
  rw [mem_sector_iff_along, along_stripPoint] at h
  rw [mem_sector_iff_along, show c + 2 + 1 = c by fin_cases c <;> rfl, along_stripPoint] at h'
  constructor <;> linarith [h.1, h.2, h'.2]

/-- **Every face of a diagram is thickened.** -/
theorem IsDiagramTube.exists_thickFace (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    ∃ ε > 0, ∃ χ A η, IsThickFace T (fun q => Φ (q.1, shrink 1 q.2)) piece c ε χ A η := by
  have := h.compactSpace
  have := h.compactSpace_surface
  obtain ⟨χ₀, A, J, θ, hf⟩ := h.exists_rayFace c
  set Φ₁ : T.surface.carrier × E2 → X.carrier := fun q => Φ (q.1, shrink 1 q.2)
  have ht : IsSectorTube piece Φ₁ := h.isSectorTube.comp_shrink
  set χ : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k c)).carrier :=
    fun q => χ₀ (q.1, lineEquiv q.2)
  have hχl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ χ := fun q =>
    ((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap
      lineEquiv.toDiffeomorph.isLocalDiffeomorph q).comp _ _ (hf.isLocalDiffeomorph _)
  have hχi : Injective χ := fun p q e => by
    have := hf.isOpenEmbedding.injective e
    exact Prod.ext (Prod.ext_iff.1 this).1 (lineEquiv.injective (Prod.ext_iff.1 this).2)
  have hχA : ∀ x a, χ (x, a) ∈ A ↔ 0 ≤ a := fun x a => hf.mem_iff x _
  have hJχ : ∀ x a, J (χ (x, a)) = Φ₁ (x, stripPoint c (a - 1) 0) := fun x a => by
    have e : stripPoint c (a - 1) 0 = rayLine c (lineEquiv a) := by
      rw [rayLine_apply, lineEquiv_apply, stripPoint, add_sub_cancel, mul_zero, add_eq_left]
      ext i
      fin_cases i <;> simp [Trisection.polar]
    have hn : ‖rayLine c (lineEquiv a)‖ = ‖lineEquiv a‖ := by
      rw [rayLine_apply, ← mul_one (lineEquiv a 0), ← smul_polar, norm_smul, norm_polar_one,
        mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    show J (χ₀ (x, lineEquiv a)) = Φ (x, shrink 1 (stripPoint c (a - 1) 0))
    rw [hf.apply_surface, e, shrink, shrink, hn, map_smul]
  have hsec : ∀ d x w, Φ₁ (x, w) ∈ piece d ↔ w ∈ Trisection.sector d := fun d x w => by
    rw [← mem_preimage, ht.preimage_eq, mem_prod, and_iff_right (mem_univ _)]
  set F : (T.surface.carrier × ℝ) × ℝ → X.carrier := fun q => Φ₁ (sideCoords c q)
  have hFl : IsLocalDiffeomorph (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ F := fun q =>
    ((sideCoords c).isLocalDiffeomorph q).comp _ _ (ht.isLocalDiffeomorph _)
  have hFi : Injective F := ht.isOpenEmbedding.injective.comp (sideCoords c).injective
  have hmi : Injective (Prod.map χ (id : ℝ → ℝ)) := hχi.prodMap injective_id
  set θ₂ : (PieceSplitting.boundary (T.k c)).carrier × ℝ → X.carrier :=
    Function.extend (Prod.map χ id) F θ
  have hθ₂ : ∀ q t, θ₂ (χ q, t) = F (q, t) := fun q t => hmi.extend_apply F θ (q, t)
  have hθ₂l : ∀ q t, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ₂ (χ q, t) := fun q t =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := Prod.map χ (id : ℝ → ℝ)) (w := (q, t))
      (hχl.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (q, t)) (hFl (q, t))
      (.of_forall fun u => hθ₂ u.1 u.2)
  have hneg : ∀ y ∈ interior A, IsThickeningAt J (piece c) (fun z => θ (z.1, -z.2)) y := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · refine IsLocalDiffeomorphAt.comp (g := θ) (𝓡 4) X.carrier
        ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph.prodMap
          (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph (y, (0 : ℝ))) ?_
      have := hf.isLocalDiffeomorphAt y hy
      simpa using this
    · filter_upwards [isOpen_interior.mem_nhds hy] with y' hy'
      rw [neg_zero]
      exact hf.apply_zero y' (interior_subset hy')
    · have hc : Tendsto (fun z : (PieceSplitting.boundary (T.k c)).carrier × ℝ => (z.1, -z.2))
          (𝓝 (y, 0)) (𝓝 (y, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hc.eventually (hf.mem_piece_iff y hy)] with z hz
      rw [hz]
      exact neg_nonpos
  have hfr : ∀ x, χ (x, 0) ∈ frontier A := fun x => hf.frontier_eq ▸ ⟨x, by simp [χ]⟩
  have hin : ∀ x a, χ (x, a) ∈ interior A → 0 < a := fun x a ha =>
    ((hχA x a).1 (interior_subset ha)).lt_of_ne fun h0 => (hfr x).2 (h0 ▸ ha)
  have hbd : ∀ y ∈ A, y ∈ interior A ∨ ∃ x, χ (x, 0) = y := fun y hy => by
    by_cases hi : y ∈ interior A
    · exact Or.inl hi
    · obtain ⟨x, rfl⟩ := hf.frontier_eq.subset ⟨subset_closure hy, hi⟩
      exact Or.inr ⟨x, by simp [χ]⟩
  have hK : IsCompact (χ '' (univ ×ˢ Icc (-1 / 2) (1 / 2))) :=
    (isCompact_univ.prod isCompact_Icc).image hχl.contMDiff.continuous
  obtain ⟨η, hη, hη₂⟩ := exists_thickening (θ₁ := fun z => θ (z.1, -z.2)) (θ₂ := θ₂) (O := range χ)
    (hf.isSmoothHandlebody.isCompact) hK hχl.isOpen_range (image_subset_range _ _) (fun y hy =>
      (hbd y hy).imp_right fun ⟨x, hx⟩ => ⟨(x, 0), ⟨mem_univ _, by norm_num⟩, hx⟩)
    hf.injOn hneg (by
      rintro _ ⟨q, rfl⟩ t -
      exact hθ₂l q t) (by
      rintro ⟨_, t⟩ ⟨⟨q, rfl⟩, -⟩ ⟨_, t'⟩ ⟨⟨q', rfl⟩, -⟩ e
      rw [hθ₂, hθ₂] at e
      exact congrArg (Prod.map χ id) (hFi e)) (by
      rintro _ ⟨⟨x, a⟩, rfl⟩
      exact (hθ₂ _ _).trans (hJχ x a).symm) (by
      rintro _ ⟨⟨⟨x, a⟩, rfl⟩, hy⟩
      filter_upwards [((hχl.isOpen_range.inter isOpen_interior).preimage continuous_fst).mem_nhds
        (show (χ (x, a), (0 : ℝ)) ∈ Prod.fst ⁻¹' (range χ ∩ interior A) from ⟨⟨_, rfl⟩, hy⟩)]
      rintro ⟨_, t⟩ ⟨⟨⟨x', a'⟩, rfl⟩, hz⟩
      rw [hθ₂]
      exact (hsec c x' _).trans (stripPoint_mem_sector_iff c (hin x' a' hz).le t)) (by
      rintro _ ⟨⟨x, a⟩, rfl⟩ t - hJ
      rw [hf.image_eq, hθ₂] at hJ
      obtain ⟨h0, ha⟩ := stripPoint_mem_ray c ((hsec _ _ _).1 hJ.2) ((hsec _ _ _).1 hJ.1)
      exact ⟨h0, (hχA x a).2 ha⟩)
  have hstrip : ∀ x a t, |a| < 1 / 2 → |t| < 1 / 2 →
      η (χ (x, a), t) = Φ₁ (x, stripPoint c (a - 1) t) := fun x a t ha ht => by
    rw [abs_lt] at ha ht
    rw [hη₂ _ ⟨(x, a), ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩ t
      (by constructor <;> linarith), hθ₂]
    rfl
  have hzero : ∀ y ∈ A, η (y, 0) = J y := fun y hy => by
    obtain hi | ⟨x, rfl⟩ := hbd y hy
    · exact (hη y hi).apply_zero.self_of_nhds
    · rw [hstrip x 0 0 (by norm_num) (by norm_num), hJχ]
  have hloc : ∀ y ∈ A, ∀ᶠ z in 𝓝 (y, (0 : ℝ)),
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η z ∧ (z.1 ∈ A →
        (η z ∈ piece c ↔ 0 ≤ z.2) ∧ (η z ∈ piece (c + 1) → z.1 ∈ frontier A ∧ z.2 = 0)) := by
    intro y hy
    have hopen : ∀ z, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η z →
        ∀ᶠ z' in 𝓝 z, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η z' :=
      fun z ⟨Ψ, hΨ, he⟩ => mem_of_superset (Ψ.open_source.mem_nhds hΨ) fun a ha => ⟨Ψ, ha, he⟩
    obtain hi | ⟨x, rfl⟩ := hbd y hy
    · have hout : η (y, 0) ∉ piece (c + 1) := fun h1 => by
        have hJ := hf.image_eq.subset (mem_image_of_mem J hy)
        rw [hzero y hy] at h1
        obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ := (h.inter_cyclic_eq c).subset ⟨hJ.2, hJ.1, h1⟩
        have e : χ (x, 0) = y := hf.injOn ((hχA x 0).2 le_rfl) hy (by
          rw [hJχ, ← hx]
          refine congrArg (fun w => Φ (x, w)) ?_
          rw [show stripPoint c (0 - 1) 0 = 0 by
            ext i; fin_cases i <;> simp [stripPoint, Trisection.polar], shrink, smul_zero])
        exact (hfr x).2 (e ▸ hi)
      filter_upwards [hopen _ (hη y hi).isLocalDiffeomorphAt, (hη y hi).mem_iff,
        (hη y hi).isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually_mem
          ((h.isClosed_piece (c + 1)).isOpen_compl.mem_nhds hout)] with z h1 h2 h3
      exact ⟨h1, fun _ => ⟨h2, fun h4 => absurd h4 h3⟩⟩
    · have hU : ∀ᶠ z in 𝓝 (χ (x, 0), (0 : ℝ)),
          z ∈ (χ '' (univ ×ˢ Ioo (-1 / 2) (1 / 2))) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ((hχl.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).prod isOpen_Ioo).mem_nhds
          ⟨⟨(x, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩, by norm_num⟩
      have hl : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η (χ (x, 0), 0) :=
        Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hθ₂l (x, 0) 0) (hU.mono fun z hz =>
          (hη₂ _ (image_mono (prod_mono_right Ioo_subset_Icc_self) hz.1) _ hz.2).symm)
      filter_upwards [hopen _ hl, hU]
      rintro ⟨_, t⟩ h1 ⟨⟨⟨x', a⟩, ⟨-, ha⟩, rfl⟩, ht'⟩
      refine ⟨h1, fun hA => ?_⟩
      have ha0 := (hχA x' a).1 hA
      rw [hstrip x' a t (abs_lt.2 ⟨by linarith [ha.1], ha.2⟩)
        (abs_lt.2 ⟨by linarith [ht'.1], ht'.2⟩), hsec, hsec, stripPoint_mem_sector_iff c ha0]
      refine ⟨Iff.rfl, fun h2 => ?_⟩
      obtain ⟨rfl, h3⟩ := stripPoint_mem_sector_add_one c ha0 h2
      exact ⟨hfr x', h3⟩
  -- the height
  have hA := hf.isSmoothHandlebody.isCompact
  obtain ⟨W, hWo, hAW, hWi⟩ := InjOn.exists_isOpen_superset (f := η) (s := A ×ˢ {(0 : ℝ)}) (by
      rintro ⟨y, _⟩ ⟨hy, rfl⟩ ⟨y', _⟩ ⟨hy', rfl⟩ e
      rw [hzero y hy, hzero y' hy'] at e
      exact Prod.ext (hf.injOn hy hy' e) rfl) (hA.prod isCompact_singleton) (by
      rintro ⟨y, _⟩ ⟨hy, rfl⟩
      exact (hloc y hy).self_of_nhds.1.contMDiffAt.continuousAt) (by
      rintro ⟨y, _⟩ ⟨hy, rfl⟩
      obtain ⟨Ψ, hΨ, he⟩ := (hloc y hy).self_of_nhds.1
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds hΨ, fun a ha b hb e =>
        Ψ.toPartialEquiv.injOn ha hb (by rwa [← he ha, ← he hb])⟩)
  obtain ⟨U, V, hU, hV, hAU, h0V, hUV⟩ := generalized_tube_lemma hA isCompact_singleton
    (hWo.inter (isOpen_interior (s := {z | IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ η z ∧
      (z.1 ∈ A → (η z ∈ piece c ↔ 0 ≤ z.2) ∧
        (η z ∈ piece (c + 1) → z.1 ∈ frontier A ∧ z.2 = 0))})) ) (subset_inter hAW (by
      rintro ⟨y, _⟩ ⟨hy, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hloc y hy)))
  obtain ⟨ε₁, hε₁, hε₁V⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  obtain ⟨ε₂, hε₂, hε₂U⟩ := Bridge.exists_band_subset hχl.contMDiff.continuous hU fun x =>
    hAU ((hχA x 0).2 le_rfl)
  have hε : ∀ {t : ℝ}, |t| < min (min ε₁ ε₂) (1 / 2) → t ∈ V ∧ |t| < ε₂ ∧ |t| < 1 / 2 :=
    fun {t} h' => ⟨hε₁V (by rw [mem_ball_zero_iff]; exact (lt_min_iff.1 (lt_min_iff.1 h').1).1),
      (lt_min_iff.1 (lt_min_iff.1 h').1).2, (lt_min_iff.1 h').2⟩
  have hgood : ∀ y ∈ A, ∀ t : ℝ, |t| < min (min ε₁ ε₂) (1 / 2) → _ := fun y hy t h' =>
    interior_subset (hUV (show (y, t) ∈ U ×ˢ V from ⟨hAU hy, (hε h').1⟩)).2
  exact ⟨min (min ε₁ ε₂) (1 / 2), lt_min (lt_min hε₁ hε₂) one_half_pos, χ, A, η, hχl, hχi,
    hf.isSmoothHandlebody, hχA, by simpa [χ] using hf.frontier_eq,
    by simpa [χ] using hf.exists_disc, fun y hy t h' => (hgood y hy t h').1, hWi.mono (by
      rintro ⟨y, t⟩ ⟨hy, h'⟩
      refine (hUV (show (y, t) ∈ U ×ˢ V from ⟨?_, (hε (abs_lt.2 h')).1⟩)).1
      rcases hy with hy | ⟨⟨x, a⟩, ⟨-, ha⟩, rfl⟩
      exacts [hAU hy, hε₂U x a (hε (abs_lt.2 ha)).2.1]),
    fun x a t ha h' => hstrip x a t (hε ha).2.2 (hε h').2.2, (image_congr hzero).trans hf.image_eq,
    fun y hy t h' => ((hgood y hy t h').2 hy).1, fun y hy t h' => ((hgood y hy t h').2 hy).2⟩

end HandleCalculus

end
