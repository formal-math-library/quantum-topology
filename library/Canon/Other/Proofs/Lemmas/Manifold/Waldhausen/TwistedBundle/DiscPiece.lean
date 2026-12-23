import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.FacePush
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MergeSlabs
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.LocalAgreement
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.HomogeneousPress
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Leaving out a piece of the surface that is a disc

The band over a disc piece of the surface of a carving is a slab of what is left off the band of
the other pieces. Halved along it, that is the body with two cylinders attached along the faces
over the disc, which is carried onto by the body. So the other pieces carve the manifold.

## Main results

* `Canon.Carving.exists_carving_of_discPiece`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- Two discs. -/
private abbrev DiscPair : Type := closedBall (0 : E2) 1 × Bool

/-- The gauge of the cone over the disc. -/
private def coneNorm (p : E2 × ℝ) : ℝ := ‖p.1‖ + |p.2|

/-- The gauge of the short cylinder over the disc. -/
private def cylinderNorm (p : E2 × ℝ) : ℝ := max ‖p.1‖ (2 * |p.2|)

private theorem coneNorm_pos {p : E2 × ℝ} (hp : p ≠ 0) : 0 < coneNorm p := by
  obtain ⟨z, τ⟩ := p
  by_cases hz : z = 0
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (abs_pos.2 fun h => hp (Prod.ext hz h))
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 hz) (abs_nonneg _)

private theorem cylinderNorm_pos {p : E2 × ℝ} (hp : p ≠ 0) : 0 < cylinderNorm p := by
  have h := coneNorm_pos hp
  unfold coneNorm at h
  unfold cylinderNorm
  linarith [le_max_left ‖p.1‖ (2 * |p.2|), le_max_right ‖p.1‖ (2 * |p.2|)]

private theorem coneNorm_smul (c : ℝ) (hc : 0 ≤ c) (p : E2 × ℝ) :
    coneNorm (c • p) = c * coneNorm p := by
  simp [coneNorm, norm_smul, abs_mul, abs_of_nonneg hc, mul_add]

private theorem cylinderNorm_smul (c : ℝ) (hc : 0 ≤ c) (p : E2 × ℝ) :
    cylinderNorm (c • p) = c * cylinderNorm p := by
  simp [cylinderNorm, norm_smul, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- The short cylinder over the disc is carried onto by the cone, fixing the disc. -/
private theorem exists_cylinderFill :
    ∃ μ : E2 × ℝ → E2 × ℝ, Continuous μ ∧ Injective μ ∧ (∀ z, μ (z, 0) = (z, 0)) ∧
      μ '' {p | p.2 ∈ Icc 0 (1 - ‖p.1‖)} = closedBall 0 1 ×ˢ Icc 0 (1 / 2) ∧
      μ '' {p | 0 ≤ p.2 ∧ p.2 = 1 - ‖p.1‖} =
        {q ∈ closedBall 0 1 ×ˢ Icc 0 (1 / 2) | ‖q.1‖ = 1 ∨ q.2 = 1 / 2} := by
  have h0 : coneNorm 0 = 0 := by simp [coneNorm]
  have h0' : cylinderNorm 0 = 0 := by simp [cylinderNorm]
  set μ := rayPress coneNorm cylinderNorm
  set ν := rayPress cylinderNorm coneNorm
  have hμ : ∀ p, cylinderNorm (μ p) = coneNorm p :=
    apply_rayPress h0 h0' (fun _ => coneNorm_pos) (fun _ => cylinderNorm_pos) cylinderNorm_smul
  have hνμ : ∀ p, ν (μ p) = p := rayPress_rayPress h0 h0' (fun _ => coneNorm_pos)
    (fun _ => cylinderNorm_pos) coneNorm_smul cylinderNorm_smul
  have hμν : ∀ p, μ (ν p) = p := rayPress_rayPress h0' h0 (fun _ => cylinderNorm_pos)
    (fun _ => coneNorm_pos) cylinderNorm_smul coneNorm_smul
  have hhalf : ∀ (f g : E2 × ℝ → ℝ), (∀ p, 0 ≤ f p) → (∀ p, 0 ≤ g p) →
      ∀ p : E2 × ℝ, 0 ≤ p.2 → 0 ≤ (rayPress f g p).2 := fun f g hf hg p hp =>
    mul_nonneg (div_nonneg (hf p) (hg p)) hp
  have hnn : ∀ p, 0 ≤ coneNorm p := fun p => add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hnn' : ∀ p, 0 ≤ cylinderNorm p := fun p => le_max_of_le_left (norm_nonneg _)
  have hmem : ∀ q : E2 × ℝ, q ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ↔
      0 ≤ q.2 ∧ cylinderNorm q ≤ 1 := fun q => by
    rw [mem_prod, mem_closedBall_zero_iff, mem_Icc, cylinderNorm, max_le_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, by rw [abs_of_nonneg h2]; linarith⟩
    · rintro ⟨h2, h1, h3⟩
      rw [abs_of_nonneg h2] at h3
      exact ⟨h1, h2, by linarith⟩
  have hcone : ∀ p : E2 × ℝ, 0 ≤ p.2 → coneNorm p = ‖p.1‖ + p.2 := fun p hp => by
    rw [coneNorm, abs_of_nonneg hp]
  refine ⟨μ, ?_, LeftInverse.injective hνμ, fun z => ?_, ?_, ?_⟩
  · refine continuous_rayPress (C := 2) (by unfold coneNorm; fun_prop)
      (by unfold cylinderNorm; fun_prop) (fun _ => coneNorm_pos) (fun _ => cylinderNorm_pos)
      fun p => ?_
    unfold coneNorm cylinderNorm
    linarith [le_max_left ‖p.1‖ (2 * |p.2|), le_max_right ‖p.1‖ (2 * |p.2|), norm_nonneg p.1,
      abs_nonneg p.2]
  · exact rayPress_eq_self cylinderNorm_pos (by simp [coneNorm, cylinderNorm])
  · ext q
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact (hmem _).2 ⟨hhalf _ _ hnn hnn' p h1, by rw [hμ, hcone p h1]; linarith⟩
    · intro hq
      obtain ⟨h1, h2⟩ := (hmem q).1 hq
      have h3 : 0 ≤ (ν q).2 := hhalf _ _ hnn' hnn q h1
      rw [← hμν q, hμ, hcone _ h3] at h2
      exact ⟨ν q, ⟨h3, by linarith⟩, hμν q⟩
  · ext q
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have hc : cylinderNorm (μ p) = 1 := by rw [hμ, hcone p h1]; linarith
      have hp := hhalf _ _ hnn hnn' p h1
      refine ⟨(hmem _).2 ⟨hp, hc.le⟩, ?_⟩
      rw [cylinderNorm, abs_of_nonneg hp] at hc
      rcases max_choice ‖(μ p).1‖ (2 * (μ p).2) with h | h <;> rw [h] at hc
      · exact .inl hc
      · exact .inr (by linarith)
    · rintro ⟨hq, htop⟩
      obtain ⟨h1, h2⟩ := (hmem q).1 hq
      have hc : cylinderNorm q = 1 := by
        refine le_antisymm h2 ?_
        rw [cylinderNorm, abs_of_nonneg h1]
        rcases htop with h | h
        · exact le_max_of_le_left h.ge
        · exact le_max_of_le_right (by linarith)
      have h3 : 0 ≤ (ν q).2 := hhalf _ _ hnn' hnn q h1
      rw [← hμν q, hμ, hcone _ h3] at hc
      exact ⟨ν q, ⟨h3, by linarith⟩, hμν q⟩

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W) {A : Set K.surface}
  {φ : closedBall (0 : E2) 1 → K.surface}

/-- The body off the band of a clopen part is a manifold. -/
private theorem manifold_partBody [SecondCountableTopology W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) (hA : IsClopen A) :
    IsTopologicalManifoldWithBoundary 3 ((K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| < 1})ᶜ : Set W) ∧
      Subtype.val '' manifoldBoundary 3 ((K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| < 1})ᶜ : Set W) =
        (manifoldBoundary 3 W \ K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| < 1}) ∪
          K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| = 1} := by
  set B : Set W := K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| < 1}
  set O₁ : Set W := (K.band '' (Aᶜ ×ˢ univ))ᶜ
  set O₂ : Set W := (K.band '' (A ×ˢ univ))ᶜ
  have hO₁ : IsOpen O₁ := ((hA.compl.1.prod isClosed_univ).isCompact.image
    K.isEmbedding_band.continuous).isClosed.isOpen_compl
  have hO₂ : IsOpen O₂ := ((hA.1.prod isClosed_univ).isCompact.image
    K.isEmbedding_band.continuous).isClosed.isOpen_compl
  have he₁ : Bᶜ ∩ O₁ = K.body ∩ O₁ := by
    ext x
    simp only [mem_inter_iff, body, B, O₁, mem_compl_iff, and_congr_left_iff]
    refine fun h => not_congr ⟨fun ⟨q, hq, he⟩ => ⟨q, hq.2, he⟩, fun ⟨q, hq, he⟩ => ⟨q, ⟨?_, hq⟩, he⟩⟩
    by_contra hqA
    exact h ⟨q, ⟨hqA, mem_univ _⟩, he⟩
  have he₂ : Bᶜ ∩ O₂ = univ ∩ O₂ := by
    rw [univ_inter, inter_eq_right]
    exact fun x hx ⟨q, hq, he⟩ => hx ⟨q, ⟨hq.1, mem_univ _⟩, he⟩
  have hcase : ∀ x ∈ (Bᶜ : Set W), x ∈ O₁ ∨ x ∈ O₂ ∧ ∃ q ∈ Aᶜ ×ˢ univ, K.band q = x := fun x _ => by
    by_cases h : x ∈ O₁
    · exact .inl h
    obtain ⟨q, hq, rfl⟩ := not_not.1 h
    exact .inr ⟨fun ⟨q', hq', he⟩ => hq.1 (K.isEmbedding_band.injective he ▸ hq'.1), q, hq, rfl⟩
  have hu : IsTopologicalManifoldWithBoundary 3 (univ : Set W) :=
    hW.of_homeomorph (Homeomorph.Set.univ W).symm
  refine ⟨isTopologicalManifoldWithBoundary_of_locally_eq fun x hx => ?_, ?_⟩
  · rcases hcase x hx with h | ⟨h, -⟩
    · exact ⟨O₁, K.body, hO₁, h, he₁, K.slabsInBody.isManifold⟩
    · exact ⟨O₂, univ, hO₂, h, he₂, hu⟩
  have hiff : ∀ x (hx : x ∈ (Bᶜ : Set W)), (⟨x, hx⟩ : (Bᶜ : Set W)) ∈ manifoldBoundary 3 (Bᶜ : Set W) ↔
      x ∈ manifoldBoundary 3 W ∨ x ∈ K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| = 1} := by
    intro x hx
    rcases hcase x hx with h | ⟨h, q, hq, he⟩
    · have hxb : x ∈ K.body := (he₁.le ⟨hx, h⟩).1
      rw [mem_manifoldBoundary_iff_of_inter_eq hO₁ he₁ h hx hxb,
        ← Subtype.val_injective.mem_set_image (a := (⟨x, hxb⟩ : K.body)),
        K.slabsInBody'.boundary_eq]
      constructor
      · rintro (h' | ⟨q, hq, he⟩)
        · exact .inl h'.1
        · exact .inr ⟨q, ⟨by_contra fun hqA => h ⟨q, ⟨hqA, mem_univ _⟩, he⟩, hq⟩, he⟩
      · rintro (h' | ⟨q, hq, he⟩)
        · exact .inl ⟨h', hxb⟩
        · exact .inr ⟨q, hq.2, he⟩
    · rw [mem_manifoldBoundary_iff_of_inter_eq hO₂ he₂ h hx (mem_univ x),
        ← mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3)
          (Homeomorph.Set.univ W).isOpenEmbedding]
      refine ⟨.inl, fun h' => h'.resolve_right ?_⟩
      rintro ⟨q', hq', he'⟩
      exact hq.1 (K.isEmbedding_band.injective (he.trans he'.symm) ▸ hq'.1)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((hiff _ y.2).1 hy).imp (fun h => ⟨h, y.2⟩) id
  · intro hx
    have hxB : x ∈ (Bᶜ : Set W) := by
      rcases hx with hx | ⟨q, hq, rfl⟩
      · exact hx.2
      · rintro ⟨q', hq', he⟩
        exact (show |(q'.2 : ℝ)| < 1 from hq'.2).ne (K.isEmbedding_band.injective he ▸ hq.2)
    exact ⟨⟨x, hxB⟩, (hiff x hxB).2 (hx.imp (·.1) id), rfl⟩

variable (hA : IsClopen A) (hφ : IsEmbedding φ) (hr : range φ = Aᶜ)
include hA hφ hr

omit [T2Space W] in
private theorem discPiece_mem_boundary_iff (z : closedBall (0 : E2) 1) :
    φ z ∈ manifoldBoundary 2 K.surface ↔ ‖(z : E2)‖ = 1 := by
  rw [mem_manifoldBoundary_iff_of_isOpenEmbedding ⟨hφ, hr ▸ hA.compl.2⟩,
    mem_manifoldBoundary_closedBall_iff]

/-- The body with the cylinders over the disc is carried onto by the body. -/
private theorem exists_absorb_discPiece :
    ∃ f : W → W, ContinuousOn f K.body ∧ InjOn f K.body ∧
      f '' K.body = K.body ∪ K.band '' {q | q.1 ∈ Aᶜ ∧ 1 / 2 ≤ |(q.2 : ℝ)|} ∧
      f '' K.paint = (K.paint \ K.band '' {q | q.1 ∈ Aᶜ ∧ |(q.2 : ℝ)| = 1}) ∪
        K.band '' {q | q.1 ∈ Aᶜ ∧ 1 / 2 ≤ |(q.2 : ℝ)| ∧
          (q.1 ∈ manifoldBoundary 2 K.surface ∨ |(q.2 : ℝ)| = 1 / 2)} := by
  classical
  obtain ⟨μ₀, hμc, hμi, hμ0, hμD, hμT⟩ := exists_cylinderFill
  let g : C(DiscPair, ℝ) := ⟨fun x => 1 - ‖(x.1 : E2)‖, by fun_prop⟩
  let φ' : E2 → K.surface := fun z =>
    if h : z ∈ closedBall (0 : E2) 1 then φ ⟨z, h⟩ else φ ⟨0, mem_closedBall_self zero_le_one⟩
  have hφ' : ∀ z : closedBall (0 : E2) 1, φ' z = φ z := fun z => dif_pos z.2
  have hφc : ContinuousOn φ' (closedBall (0 : E2) 1) := continuousOn_iff_continuous_domRestrict.2
    (hφ.continuous.congr fun z => (hφ' z).symm)
  let lev : Bool → ℝ → Icc (-1 : ℝ) 1 := fun b τ =>
    projIcc (-1) 1 (by norm_num) ((faceLevel b : ℝ) * (1 - τ))
  have hlev : ∀ b, ∀ τ ∈ Icc (0 : ℝ) (1 / 2), (lev b τ : ℝ) = (faceLevel b : ℝ) * (1 - τ) ∧
      |(lev b τ : ℝ)| = 1 - τ := fun b τ hτ => by
    have h1 : |(faceLevel b : ℝ) * (1 - τ)| = 1 - τ := by
      rw [abs_mul, abs_faceLevel, one_mul, abs_of_nonneg (by linarith [hτ.2])]
    have h2 : (lev b τ : ℝ) = (faceLevel b : ℝ) * (1 - τ) :=
      congrArg Subtype.val (projIcc_of_mem _ (abs_le.1 (h1.trans_le (by linarith [hτ.1]))))
    exact ⟨h2, by rw [h2, h1]⟩
  have hlev' : ∀ (l : Icc (-1 : ℝ) 1), 1 / 2 ≤ |(l : ℝ)| →
      ∃ b τ, τ ∈ Icc (0 : ℝ) (1 / 2) ∧ lev b τ = l := fun l hl => by
    have h1 : |(l : ℝ)| ≤ 1 := abs_le.2 l.2
    rcases le_total 0 (l : ℝ) with h | h
    · rw [abs_of_nonneg h] at hl h1
      exact ⟨true, 1 - l, ⟨by linarith, by linarith⟩, Subtype.ext (by
        rw [(hlev true _ ⟨by linarith, by linarith⟩).1]; simp [faceLevel])⟩
    · rw [abs_of_nonpos h] at hl h1
      exact ⟨false, 1 + l, ⟨by linarith, by linarith⟩, Subtype.ext (by
        rw [(hlev false _ ⟨by linarith, by linarith⟩).1]; simp [faceLevel])⟩
  let μ : DiscPair × ℝ → W := fun p =>
    K.band (φ' (μ₀ ((p.1.1 : E2), p.2)).1, lev p.1.2 (μ₀ ((p.1.1 : E2), p.2)).2)
  set D : Set (DiscPair × ℝ) := {p | p.2 ∈ Icc 0 (g p.1)}
  have hmem : ∀ {p}, p ∈ D → μ₀ ((p.1.1 : E2), p.2) ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) (1 / 2) :=
    fun {p} hp => hμD ▸ mem_image_of_mem μ₀ (show ((p.1.1 : E2), p.2) ∈
      {p : E2 × ℝ | p.2 ∈ Icc 0 (1 - ‖p.1‖)} from hp)
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.2 (mem_closedBall_zero_iff.1 x.1.2)
  have hμ00 : ∀ x : DiscPair, μ (x, 0) = K.band (φ x.1, faceLevel x.2) := fun x => by
    show K.band (φ' (μ₀ ((x.1 : E2), 0)).1, lev x.2 (μ₀ ((x.1 : E2), 0)).2) = _
    rw [hμ0]
    refine congrArg K.band (Prod.ext (hφ' _) (Subtype.ext ?_))
    rw [(hlev x.2 0 ⟨le_rfl, by norm_num⟩).1, sub_zero, mul_one]
  have hfloor : (range fun x : DiscPair => μ (x, 0)) = K.band '' {q | q.1 ∈ Aᶜ ∧ |(q.2 : ℝ)| = 1} := by
    simp only [hμ00]
    refine Subset.antisymm (range_subset_iff.2 fun x =>
      mem_image_of_mem _ ⟨hr ▸ mem_range_self _, abs_faceLevel _⟩) ?_
    rintro _ ⟨⟨g', l⟩, ⟨hg', hl⟩, rfl⟩
    obtain ⟨z, rfl⟩ : g' ∈ range φ := hr ▸ hg'
    obtain ⟨b, rfl⟩ := exists_eq_faceLevel hl
    exact ⟨(z, b), rfl⟩
  have himg : ∀ (T : Set (E2 × ℝ)) (S : Set (E2 × ℝ)), μ₀ '' T = S →
      S ⊆ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) (1 / 2) → (∀ p ∈ T, p.1 ∈ closedBall (0 : E2) 1) →
      μ '' {p | ((p.1.1 : E2), p.2) ∈ T} =
        K.band '' {q | ∃ (z : closedBall (0 : E2) 1) (b : Bool) (τ : ℝ),
          ((z : E2), τ) ∈ S ∧ q = (φ z, lev b τ)} := fun T S hTS hS hT => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have h := hTS ▸ mem_image_of_mem μ₀ hp
      exact mem_image_of_mem K.band ⟨⟨_, (hS h).1⟩, p.1.2, _, h,
        Prod.ext (hφ' ⟨_, (hS h).1⟩) rfl⟩
    · rintro _ ⟨_, ⟨z, b, τ, h, rfl⟩, rfl⟩
      obtain ⟨p, hp, hpe⟩ := hTS.ge h
      refine ⟨((⟨p.1, hT p hp⟩, b), p.2), hp, congrArg K.band ?_⟩
      show (φ' (μ₀ p).1, lev b (μ₀ p).2) = _
      rw [hpe, hφ']
  obtain ⟨f, hf, hfi, hfU, hfb⟩ := K.slabsInBody'.isManifold.exists_absorb
    K.slabsInBody'.isCompact
    (g := g) (μ := μ) hg0
    (by
      refine K.isEmbedding_band.continuous.comp_continuousOn (ContinuousOn.prodMk
        (hφc.comp (by fun_prop) fun p hp => (hmem hp).1) ?_)
      have : Continuous fun p : Bool × ℝ => lev p.1 p.2 := by
        refine continuous_prod_of_discrete_left.2 fun b => ?_
        exact continuous_projIcc.comp (by fun_prop)
      exact (this.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp (hμc.comp (by fun_prop))))).continuousOn)
    (fun p hp p' hp' h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isEmbedding_band.injective h)
      have hm := hmem hp
      have hm' := hmem hp'
      simp only at h1 h2
      rw [show φ' _ = φ ⟨_, hm.1⟩ from hφ' ⟨_, hm.1⟩, show φ' _ = φ ⟨_, hm'.1⟩ from hφ' ⟨_, hm'.1⟩]
        at h1
      have h1' := congrArg Subtype.val (hφ.injective h1)
      have h2' := congrArg Subtype.val h2
      rw [(hlev _ _ hm.2).1, (hlev _ _ hm'.2).1] at h2'
      have hb : p.1.2 = p'.1.2 := by
        by_contra hb
        cases hb1 : p.1.2 <;> cases hb2 : p'.1.2 <;> simp [hb1, hb2] at hb <;>
          simp [hb1, hb2, faceLevel] at h2' <;> linarith [hm.2.1, hm.2.2, hm'.2.1, hm'.2.2]
      rw [hb] at h2'
      have h3 := hμi (Prod.ext h1' (by
        linarith [mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (faceLevel_mul_self p'.1.2)) h2']))
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      exact Prod.ext (Prod.ext (Subtype.ext h4) hb) h5)
    (fun x => by
      rw [K.slabsInBody'.boundary_eq, hμ00]
      exact .inr (mem_image_of_mem _ (abs_faceLevel _)))
    (fun x τ hτ hin => by
      have hm := hmem (p := (x, τ)) ⟨hτ.1.le, hτ.2⟩
      have h1 := band_mem_body_iff.1 hin
      simp only at h1
      rw [(hlev _ _ hm.2).2] at h1
      have he : μ₀ ((x.1 : E2), τ) = μ₀ ((μ₀ ((x.1 : E2), τ)).1, 0) := by
        rw [hμ0]
        exact Prod.ext rfl (by show (μ₀ ((x.1 : E2), τ)).2 = 0; linarith)
      exact hτ.1.ne' (congrArg Prod.snd (hμi he) :))
    (by
      set R' : Set W := K.band '' {q | |(q.2 : ℝ)| = 1 ∧
        ¬(q.1 ∈ Aᶜ ∧ q.1 ∉ manifoldBoundary 2 K.surface)}
      have hR : IsClosed R' := by
        refine ((IsClosed.isCompact ?_).image K.isEmbedding_band.continuous).isClosed
        exact (isClosed_eq (by fun_prop) continuous_const).inter (IsOpen.isClosed_compl
          ((hA.compl.2.preimage continuous_fst).inter
            (isClosed_manifoldBoundary.isOpen_compl.preimage continuous_fst)))
      convert (K.isClosed_outer.union hR).isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_subtype_val :
            Continuous fun y : manifoldBoundary 3 K.body => ((y : K.body) : W)) using 1
      ext y
      simp only [mem_preimage, comp_apply, mem_compl_iff, Set.mem_union, not_or, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hg, hxy⟩
        rw [hμ00] at hxy
        have hn : φ x.1 ∉ manifoldBoundary 2 K.surface := fun h => hg (by
          show 1 - ‖(x.1 : E2)‖ = 0
          rw [(K.discPiece_mem_boundary_iff hA hφ hr x.1).1 h, sub_self])
        refine ⟨fun ho => hn ((K.band_mem_boundary_iff _).1 (hxy ▸ ho.1)), ?_⟩
        rintro ⟨q, ⟨-, hq⟩, he⟩
        rw [← hxy] at he
        rw [K.isEmbedding_band.injective he] at hq
        exact hq ⟨hr ▸ mem_range_self _, hn⟩
      · rintro ⟨hout, hR'⟩
        have hy : ((y : K.body) : W) ∈ K.paint :=
          K.slabsInBody'.boundary_eq ▸ mem_image_of_mem _ y.2
        obtain ⟨⟨g', l⟩, hl, he⟩ := hy.resolve_left hout
        obtain ⟨hgA, hgb⟩ := not_not.1 fun hn => hR' ⟨(g', l), ⟨hl, hn⟩, he⟩
        obtain ⟨z, rfl⟩ : g' ∈ range φ := hr ▸ hgA
        obtain ⟨b, rfl⟩ := exists_eq_faceLevel hl
        refine ⟨(z, b), sub_ne_zero.2 fun h => hgb
          ((K.discPiece_mem_boundary_iff hA hφ hr z).2 h.symm), (hμ00 _).trans he⟩)
  refine ⟨f, hf, hfi, hfU.trans (congrArg _ ?_), ?_⟩
  · refine (himg {p | p.2 ∈ Icc 0 (1 - ‖p.1‖)} _ hμD subset_rfl fun p hp =>
      mem_closedBall_zero_iff.2 (by linarith [hp.1, hp.2])).trans (congrArg _ ?_)
    ext ⟨g', l⟩
    constructor
    · rintro ⟨z, b, τ, hτ, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨hr ▸ mem_range_self z, by rw [(hlev b τ hτ.2).2]; linarith [hτ.2.2]⟩
    · rintro ⟨hg', hl⟩
      obtain ⟨z, rfl⟩ : g' ∈ range φ := hr ▸ hg'
      obtain ⟨b, τ, hτ, rfl⟩ := hlev' l hl
      exact ⟨z, b, τ, ⟨z.2, hτ⟩, rfl⟩
  · rw [K.slabsInBody'.boundary_eq, hfloor] at hfb
    refine hfb.trans (congrArg _ ?_)
    rw [show (range fun x : DiscPair => μ (x, g x)) =
      μ '' {p | ((p.1.1 : E2), p.2) ∈ {p : E2 × ℝ | 0 ≤ p.2 ∧ p.2 = 1 - ‖p.1‖}} from
        Subset.antisymm (range_subset_iff.2 fun x => mem_image_of_mem μ ⟨hg0 x, rfl⟩)
          (by
            rintro _ ⟨⟨x, τ⟩, ⟨-, h⟩, rfl⟩
            simp only at h
            subst h
            exact mem_range_self x)]
    refine (himg _ _ hμT (sep_subset _ _) fun p hp =>
      mem_closedBall_zero_iff.2 (by linarith [hp.1, hp.2])).trans (congrArg _ ?_)
    ext ⟨g', l⟩
    constructor
    · rintro ⟨z, b, τ, ⟨hτ, htop⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨hr ▸ mem_range_self z, by rw [(hlev b τ hτ.2).2]; linarith [hτ.2.2], ?_⟩
      refine htop.imp (K.discPiece_mem_boundary_iff hA hφ hr z).2 fun h => ?_
      rw [(hlev b τ hτ.2).2, show τ = 1 / 2 from h]
      norm_num
    · rintro ⟨hg', hl, htop⟩
      obtain ⟨z, rfl⟩ : g' ∈ range φ := hr ▸ hg'
      obtain ⟨b, τ, hτ, rfl⟩ := hlev' l hl
      refine ⟨z, b, τ, ⟨⟨z.2, hτ⟩,
        htop.imp (K.discPiece_mem_boundary_iff hA hφ hr z).1 fun h => ?_⟩, rfl⟩
      rw [(hlev b τ hτ).2] at h
      show τ = 1 / 2
      linarith

/-- The pieces of a carving other than a disc carve the manifold. -/
theorem exists_carving_of_discPiece [SecondCountableTopology W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) :
    ∃ K' : Carving W, Nonempty (K'.surface ≃ₜ A) := by
  obtain ⟨hU, hUb⟩ := K.manifold_partBody hW hA
  set B : Set W := K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| < 1}
  set F : Set W := (manifoldBoundary 3 W \ B) ∪ K.band '' {q | q.1 ∈ A ∧ |(q.2 : ℝ)| = 1}
  have hBc : IsCompact (Bᶜ : Set W) := by
    have h1 : (Bᶜ : Set W) = K.body ∪ K.band '' (Aᶜ ×ˢ univ) := by
      ext x
      constructor
      · intro hx
        by_cases hb : x ∈ K.body
        · exact .inl hb
        · obtain ⟨q, hq, rfl⟩ := not_not.1 hb
          exact .inr (mem_image_of_mem _ ⟨fun h => hx (mem_image_of_mem _ ⟨h, hq⟩), mem_univ _⟩)
      · rintro (hb | ⟨q, hq, rfl⟩) ⟨q', hq', he⟩
        · exact hb ⟨q', hq'.2, he⟩
        · exact hq.1 (K.isEmbedding_band.injective he ▸ hq'.1)
    rw [h1]
    exact K.slabsInBody'.isCompact.union
      ((hA.compl.1.prod isClosed_univ).isCompact.image K.isEmbedding_band.continuous)
  let d : Fin 1 → Slab → W := fun _ w => K.band (φ w.1, w.2)
  have hφA : ∀ z, φ z ∉ A := fun z => hr.le (mem_range_self z)
  have hne : ∀ (w : Slab) q, q.1 ∈ A → K.band q ≠ K.band (φ w.1, w.2) := fun w q hq he => by
    rw [K.isEmbedding_band.injective he] at hq
    exact hφA w.1 hq
  have hd : SlabsInBody d Bᶜ F := by
    refine ⟨hU, hBc, hUb, fun _ => K.isEmbedding_band.comp (hφ.prodMap IsEmbedding.id),
      fun _ => range_subset_iff.2 fun w ⟨q, hq, he⟩ => hne w q hq.1 he,
      fun _ w => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    rw [← K.discPiece_mem_boundary_iff hA hφ hr, ← K.band_mem_boundary_iff (φ w.1, w.2)]
    exact ⟨fun h => h.elim (·.1) fun ⟨q, hq, he⟩ => absurd he (hne w q hq.1),
      fun h => .inl ⟨h, fun ⟨q, hq, he⟩ => hne w q hq.1 he⟩⟩
  have hdimg : ∀ P : ℝ → Prop, ⋃ i, d i '' {w | P |(w.2 : ℝ)|} =
      K.band '' {q | q.1 ∈ Aᶜ ∧ P |(q.2 : ℝ)|} := fun P => by
    refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_image_of_mem K.band ⟨hφA w.1, hw⟩
    · rintro _ ⟨⟨g, l⟩, ⟨hg, hl⟩, rfl⟩
      obtain ⟨z, rfl⟩ : g ∈ range φ := hr ▸ hg
      exact mem_iUnion.2 ⟨0, (z, l), hl, rfl⟩
  -- the halved body is the body with the cylinders
  have hhalf : Bᶜ \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2} =
      K.body ∪ K.band '' {q | q.1 ∈ Aᶜ ∧ 1 / 2 ≤ |(q.2 : ℝ)|} := by
    rw [hdimg (· < 1 / 2)]
    ext x
    constructor
    · rintro ⟨hxB, hx⟩
      by_cases hb : x ∈ K.body
      · exact .inl hb
      · obtain ⟨q, hq, rfl⟩ := not_not.1 hb
        have hqA : q.1 ∈ Aᶜ := fun h => hxB (mem_image_of_mem _ ⟨h, hq⟩)
        exact .inr (mem_image_of_mem _ ⟨hqA, not_lt.1 fun h => hx (mem_image_of_mem _ ⟨hqA, h⟩)⟩)
    · rintro (hb | ⟨q, hq, rfl⟩)
      · exact ⟨fun ⟨q, hq, he⟩ => hb ⟨q, hq.2, he⟩, fun ⟨q, hq, he⟩ => hb ⟨q,
          show |(q.2 : ℝ)| < 1 by linarith [show |(q.2 : ℝ)| < 1 / 2 from hq.2], he⟩⟩
      · refine ⟨fun ⟨q', hq', he⟩ => hq.1 (K.isEmbedding_band.injective he ▸ hq'.1),
          fun ⟨q', hq', he⟩ => ?_⟩
        rw [K.isEmbedding_band.injective he] at hq'
        exact (show |(q.2 : ℝ)| < 1 / 2 from hq'.2).not_ge hq.2
  have hside : (K.paint \ K.band '' {q | q.1 ∈ Aᶜ ∧ |(q.2 : ℝ)| = 1}) ∪
      K.band '' {q | q.1 ∈ Aᶜ ∧ 1 / 2 ≤ |(q.2 : ℝ)| ∧
        (q.1 ∈ manifoldBoundary 2 K.surface ∨ |(q.2 : ℝ)| = 1 / 2)} =
      (F \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}) ∪ ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2} := by
    rw [hdimg (· < 1 / 2), hdimg (· = 1 / 2)]
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
    · rintro x ⟨hx, hfl⟩
      have hxb : x ∈ K.body := K.slabsInBody'.subset hx
      refine .inl ⟨?_, fun ⟨q, hq, he⟩ => hxb ⟨q,
        show |(q.2 : ℝ)| < 1 by linarith [show |(q.2 : ℝ)| < 1 / 2 from hq.2], he⟩⟩
      rcases hx with hx | ⟨q, hq, rfl⟩
      · exact .inl ⟨hx.1, fun ⟨q, hq, he⟩ => hxb ⟨q, hq.2, he⟩⟩
      · exact .inr (mem_image_of_mem _
          ⟨not_not.1 fun h => hfl (mem_image_of_mem _ ⟨h, hq⟩), hq⟩)
    · rintro _ ⟨q, ⟨hq, hl, htop⟩, rfl⟩
      by_cases hm : |(q.2 : ℝ)| = 1 / 2
      · exact .inr (mem_image_of_mem _ ⟨hq, hm⟩)
      refine .inl ⟨.inl ⟨(K.band_mem_boundary_iff q).2 (htop.resolve_right hm),
        fun ⟨q', hq', he⟩ => hq (K.isEmbedding_band.injective he ▸ hq'.1)⟩, fun ⟨q', hq', he⟩ => ?_⟩
      rw [K.isEmbedding_band.injective he] at hq'
      exact (show |(q.2 : ℝ)| < 1 / 2 from hq'.2).not_ge hl
    · rintro x ⟨hx, hn⟩
      rcases hx with ⟨hxW, hxB⟩ | ⟨q, hq, rfl⟩
      · by_cases hxD : x ∈ K.band '' (Aᶜ ×ˢ univ)
        · obtain ⟨q, hq, rfl⟩ := hxD
          exact .inr (mem_image_of_mem _ ⟨hq.1, not_lt.1 fun h => hn (mem_image_of_mem _ ⟨hq.1, h⟩),
            .inl ((K.band_mem_boundary_iff q).1 hxW)⟩)
        · refine .inl ⟨.inl ⟨hxW, fun ⟨q, hq, he⟩ => ?_⟩, fun ⟨q, hq, he⟩ =>
            hxD ⟨q, ⟨hq.1, mem_univ _⟩, he⟩⟩
          by_cases hqA : q.1 ∈ A
          · exact hxB ⟨q, ⟨hqA, hq⟩, he⟩
          · exact hxD ⟨q, ⟨hqA, mem_univ _⟩, he⟩
      · exact .inl ⟨.inr (mem_image_of_mem _ hq.2), fun ⟨q', hq', he⟩ =>
          hq'.1 ((congrArg Prod.fst (K.isEmbedding_band.injective he)).symm ▸ hq.1)⟩
    · rintro _ ⟨q, ⟨hq, hl⟩, rfl⟩
      exact .inr (mem_image_of_mem _ ⟨hq, hl.ge, .inr hl⟩)
  obtain ⟨f, hf, hfi, hfU, hfF⟩ := K.exists_absorb_discPiece hA hφ hr
  have ht := K.slabsInBody'.transport hf hfi
  rw [hfU, ← hhalf, hfF, hside] at ht
  obtain ⟨m, e, he, heb⟩ := hd.exists_slabs_of_halved ht fun z hz => by
    have key := K.slabsInBody'.nonempty_homeomorph_component_transport hf hfi
      K.nonempty_homeomorph_ball (z := z)
    rw [hfU, ← hhalf] at key
    exact key hz
  obtain ⟨m', e', he', heb', hes⟩ := he.exists_one_ball_per_component heb
  let band : A × Icc (-1 : ℝ) 1 → W := fun q => K.band (q.1, q.2)
  have himg : ∀ P : ℝ → Prop, band '' {q | P |(q.2 : ℝ)|} =
      K.band '' {q | q.1 ∈ A ∧ P |(q.2 : ℝ)|} := fun P => by
    refine Subset.antisymm (image_subset_iff.2 fun q hq =>
      ⟨((q.1 : K.surface), q.2), ⟨q.1.2, hq⟩, rfl⟩) ?_
    rintro _ ⟨q, ⟨hq, hl⟩, rfl⟩
    exact ⟨(⟨q.1, hq⟩, q.2), hl, rfl⟩
  have hF : F = (manifoldBoundary 3 W \ band '' {q | |(q.2 : ℝ)| < 1}) ∪
      band '' {q | |(q.2 : ℝ)| = 1} := by
    rw [himg (· < 1), himg (· = 1)]
  have hB : B = band '' {q | |(q.2 : ℝ)| < 1} := (himg (· < 1)).symm
  have hAe : IsOpenEmbedding (Subtype.val : A → K.surface) := hA.2.isOpenEmbedding_subtypeVal
  rw [hF, hB] at he'
  rw [hB] at heb' hes
  exact ⟨{
    surface := A
    isSurface := K.isSurface.of_isOpenEmbedding hAe
    isCompact_surface := isCompact_iff_compactSpace.1 hA.1.isCompact
    band := band
    isEmbedding_band := K.isEmbedding_band.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    band_mem_boundary_iff := fun q => (K.band_mem_boundary_iff (q.1, q.2)).trans
      (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2) hAe q.1)
    injective_core := fun g a b h => by
      refine (bijective_quotient_map_of_isClopen_range
        (j := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, K.surface))) IsEmbedding.subtypeVal
        ((Subtype.range_coe (s := A)).symm ▸ hA) g g).1 (K.injective_core _ ?_)
      induction a using Path.Homotopic.Quotient.ind with | mk γ =>
      induction b using Path.Homotopic.Quotient.ind with | mk δ =>
      exact h
    numSlabs := m'
    slab := e'
    slabsInBody := he'
    nonempty_homeomorph_ball := heb'
    subset_ball := hes }, ⟨Homeomorph.refl _⟩⟩

end Carving

end Canon

end
