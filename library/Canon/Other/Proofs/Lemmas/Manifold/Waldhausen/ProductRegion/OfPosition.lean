import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.FromCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.OfSides
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RegionGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimCircles
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Sides
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# The region cut off by a piece as a region of the crossing

Let two π₁-injective surfaces in a side be the parts of two sets crossing in circles adapted to
the edge, those off the edge π₁-injective. The region that a piece of the second surface cuts off
with a part of the first is, after turning the bands, a region of the crossing: its two parts are
π₁-injective in it and have the same path classes between points of the rim.

## Main results

* `Canon.Crossing.exists_pieceRegion_of_piece`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Factors of one sign read a sign in the same way. -/
private theorem mul_nonneg_iff_of_mul_pos {e e' : ℝ} (h : 0 < e * e') (x : ℝ) :
    0 ≤ e * x ↔ 0 ≤ e' * x := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h2]
  · constructor <;> intro hx <;> nlinarith

/-- Where a set is one side of a collar the middle is in the closure of the rest. -/
private theorem mem_closure_compl_of_side {M : Type*} [TopologicalSpace M] {D : TwoSidedCut M}
    {W : Set M} {a : ℝ} (ha : a ≠ 0) {y : M} (hy : y ∈ D.surface)
    (hev : ∀ᶠ u in 𝓝 y, u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2) :
    y ∈ closure Wᶜ := by
  have ht : Tendsto (fun t : ℝ => D.collar (⟨y, hy⟩, t * -a)) (𝓝[>] 0) (𝓝 y) :=
    ((D.isOpenEmbedding.continuous.comp (by fun_prop)).tendsto' _ _
      (by simpa using D.collar_zero ⟨y, hy⟩)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht.eventually hev, self_mem_nhdsWithin] with t hu (ht0 : 0 < t) hmem
  obtain ⟨hR, hle⟩ := hu.1 hmem
  rw [show D.coord ⟨_, hR⟩ = (⟨y, hy⟩, t * -a) from
    D.isOpenEmbedding.injective (D.collar_coord ⟨_, hR⟩)] at hle
  dsimp only at hle
  nlinarith [mul_self_pos.2 ha]

/-- A part that is open and closed in a set holds the components that meet it. -/
private theorem connectedComponentIn_subset_part {M : Type*} [TopologicalSpace M] {A P : Set M}
    (hPA : P ⊆ A) (hPo : ∀ y ∈ P, ∀ᶠ u in 𝓝 y, u ∈ A → u ∈ P) (hPc : closure P ∩ A ⊆ P) :
    ∀ y ∈ P, connectedComponentIn A y ⊆ P := by
  intro y hy u hu
  have hcl : IsClopen (Subtype.val ⁻¹' P : Set A) := by
    refine ⟨isClosed_of_closure_subset fun z hz => hPc ⟨?_, z.2⟩, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · exact closure_mono (image_preimage_subset _ _)
        (image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem _ hz))
    · filter_upwards [(continuous_subtype_val.tendsto z).eventually (hPo z hz)] with w hw using hw w.2
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn A y : Set A) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_isClopen hcl ⟨⟨y, hPA hy⟩, mem_connectedComponentIn (hPA hy), hy⟩
    (a := (⟨u, connectedComponentIn_subset _ _ hu⟩ : A)) hu

/-- A quadrant in the coordinates over the middle of a band gives a side of the band there. -/
private theorem band_sign_of_quadrant {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {b : A × Ioo (-1 : ℝ) 1 → X} {φ : B × Ioo (-1 : ℝ) 1 → A} (hφ : IsOpenEmbedding φ)
    {W : Set X} {A₀ : Set A} {p : B} {ε ε' : ℝ}
    (h : ∀ᶠ q : B × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 in 𝓝 (p, ⟨0, by simp⟩, ⟨0, by simp⟩),
      (b (φ (q.1, q.2.2), q.2.1) ∈ W ↔ 0 ≤ ε * q.2.1 ∧ 0 ≤ ε' * q.2.2) ∧
        (φ (q.1, q.2.2) ∈ A₀ ↔ 0 ≤ ε' * q.2.2)) :
    ∀ᶠ q in 𝓝 (φ (p, ⟨0, by simp⟩), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
      q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε * q.2) := by
  let Φ : B × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → A × Ioo (-1 : ℝ) 1 :=
    fun q => (φ (q.1, q.2.2), q.2.1)
  have hΦ : IsOpenEmbedding Φ := (hφ.prodMap IsOpenEmbedding.id).comp
    (((Homeomorph.refl B).prodCongr (Homeomorph.prodComm _ _)).trans
      (Homeomorph.prodAssoc _ _ _).symm).isOpenEmbedding
  show ∀ᶠ q in 𝓝 (Φ (p, ⟨0, by simp⟩, ⟨0, by simp⟩)), _
  rw [← hΦ.map_nhds_eq, eventually_map]
  filter_upwards [h] with q hq hA
  exact hq.1.trans (and_iff_left (hq.2.1 hA))

/-- A box of the tube in the side that reads three sets by two signs gives a quadrant in the tube
of the crossing that it is turned from. -/
private theorem exists_quadrant {N : Type*} [TopologicalSpace N] {h : N → ℝ} {S T O : Set N}
    {C : Crossing S T O} (hC : C.IsEdgeAdapted h) {S₀ T₀ E W Q K : Set {x // 0 ≤ h x}}
    (hS : Subtype.val ⁻¹' S = S₀) (hT : Subtype.val ⁻¹' T = T₀) (hE : ∀ x, x ∈ E ↔ h x.1 = 0)
    {C₁ : SideCrossing S₀ T₀ E} (hC₁ : C.IsSideTube C₁) (p₁ : ↥(S₀ ∩ T₀))
    (p : (S ∩ T ∩ O : Set N)) (hp : (p : N) = p₁.1.1) {G : Set ↥(S₀ ∩ T₀)} (hG : G ∈ 𝓝 p₁)
    {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hedge : (p₁ : {x // 0 ≤ h x}) ∈ E → 0 < s ∧ 0 < t)
    (hbox : ∀ q : SideCrossingDomain S₀ T₀ E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
      (C₁.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
      (C₁.tube q ∈ K ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
      (C₁.tube q ∈ Q ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2)) :
    ∃ εl εr : ℝ, εl ≠ 0 ∧ εr ≠ 0 ∧
      ∀ᶠ q in 𝓝 (p, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
        (C.tube q ∈ Subtype.val '' W ↔ 0 ≤ εl * q.2.1 ∧ 0 ≤ εr * q.2.2) ∧
        (C.tube q ∈ Subtype.val '' Q ↔ (q.2.1 : ℝ) = 0 ∧ 0 ≤ εr * q.2.2) ∧
        (C.tube q ∈ Subtype.val '' K ↔ (q.2.2 : ℝ) = 0 ∧ 0 ≤ εl * q.2.1) := by
  subst hS hT
  obtain ⟨η, σ, τ, hη, hσc, hτc, hσ, hτ, hside, htube⟩ := hC₁
  let ι : (S ∩ T ∩ O : Set N) → ↥(Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' T : Set {x // 0 ≤ h x}) :=
    fun p => ⟨⟨p, hC.nonneg p⟩, p.2.1.1, p.2.1.2⟩
  have hι : Continuous ι := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hconst : ∀ f : (S ∩ T ∩ O : Set N) → ℝ, Continuous f → (∀ p, f p = 1 ∨ f p = -1) →
      ∀ᶠ p' in 𝓝 p, f p' = f p := fun f hf hf1 => by
    filter_upwards [(hf.tendsto p).eventually (ball_mem_nhds (f p) one_pos)] with p' hp'
    rw [Real.dist_eq] at hp'
    rcases hf1 p' with e | e <;> rcases hf1 p with e' | e' <;> rw [e, e'] at hp' ⊢ <;>
      norm_num at hp'
  have hev : ∀ᶠ p' in 𝓝 p, σ p' = σ p ∧ τ p' = τ p ∧ ι p' ∈ G ∧ (h p' = 0 → h p = 0) := by
    have he : ∀ᶠ p' : (S ∩ T ∩ O : Set N) in 𝓝 p, (h p' = 0 → h p = 0) := by
      by_cases h0 : h p = 0
      · exact .of_forall fun _ _ => h0
      · filter_upwards [hC.isClopen_edge.isClosed.isOpen_compl.mem_nhds h0] with p' h' h''
        exact absurd h'' h'
    filter_upwards [hconst σ hσc hσ, hconst τ hτc hτ, (hι.tendsto' p p₁ (Subtype.ext
      (Subtype.ext hp))).eventually hG, he] with p' h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨μ, hμ, hμ1, hμε⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  have hsm : ∀ᶠ c : Ioo (-1 : ℝ) 1 in 𝓝 ⟨0, by simp⟩, |(c : ℝ)| < η * μ :=
    (isOpen_lt continuous_subtype_val.abs continuous_const).mem_nhds (by simpa using mul_pos hη hμ)
  have hσ0 : σ p ≠ 0 := by rcases hσ p with e | e <;> rw [e] <;> norm_num
  have hτ0 : τ p ≠ 0 := by rcases hτ p with e | e <;> rw [e] <;> norm_num
  refine ⟨s * σ p, t * τ p, mul_ne_zero hs hσ0, mul_ne_zero ht hτ0, ?_⟩
  filter_upwards [(continuous_fst.tendsto _).eventually hev,
    ((continuous_fst.comp continuous_snd).tendsto _).eventually hsm,
    ((continuous_snd.comp continuous_snd).tendsto _).eventually hsm] with ⟨p', a, b⟩
    ⟨hσp, hτp, hG', hh0⟩ ha hb
  simp only [Function.comp_apply] at ha hb ⊢
  by_cases hin : h p' = 0 → 0 ≤ σ p' * a + τ p' * b
  · -- in the side
    have hd : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ c : ℝ, |c| < η * μ →
        |e * c / η| < μ ∧ c = η * (e * (e * c / η)) := fun e he c hc => by
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_of_pos hη, div_lt_iff₀ hη, mul_comm μ, abs_mul]
        rcases he with rfl | rfl <;> simpa using hc
      · rcases he with rfl | rfl <;> field_simp
    obtain ⟨hx, hxa⟩ := hd _ (hσ p') _ ha
    obtain ⟨hy, hyb⟩ := hd _ (hτ p') _ hb
    let q₁ : SideCrossingDomain (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) E :=
      ⟨(ι p', σ p' * a / η, τ p' * b / η), hx.trans_le hμ1, hy.trans_le hμ1, fun he => by
        rw [← add_div]
        exact div_nonneg (hin ((hE _).1 he)) hη.le⟩
    obtain ⟨h1, h2, h3⟩ := hbox q₁ hG' (hx.trans_le hμε) (hy.trans_le hμε)
    rw [show C.tube (p', a, b) = (C₁.tube q₁).1 from (htube q₁ p' a b rfl hxa hyb).symm]
    rw [Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image,
      Subtype.val_injective.mem_set_image, h1, h2, h3]
    simp only [q₁, mul_div_assoc', ← mul_assoc,
      le_div_iff₀ hη, zero_mul, div_eq_zero_iff, hη.ne', or_false, hσp, hτp, mul_eq_zero, hσ0,
      hτ0, false_or, and_self]
  · -- outside
    obtain ⟨h0, hlt⟩ := Classical.not_imp.1 hin
    have hnot : ∀ A : Set {x // 0 ≤ h x}, C.tube (p', a, b) ∉ Subtype.val '' A :=
      fun A ⟨u, _, hu⟩ => hlt ((hside p' h0 a b).1 (hu ▸ u.2))
    obtain ⟨hs', ht'⟩ := hedge ((hE _).2 (by rw [← hp]; exact hh0 h0))
    rw [hσp, hτp] at hlt
    refine ⟨iff_of_false (hnot W) fun hc => hlt ?_, iff_of_false (hnot Q) fun hc => hlt ?_,
      iff_of_false (hnot K) fun hc => hlt ?_⟩
    · rw [mul_assoc, mul_assoc, mul_nonneg_iff_of_pos_left hs',
        mul_nonneg_iff_of_pos_left ht'] at hc
      exact add_nonneg hc.1 hc.2
    · rw [mul_assoc, mul_nonneg_iff_of_pos_left ht'] at hc
      simpa [hc.1] using hc.2
    · rw [mul_assoc, mul_nonneg_iff_of_pos_left hs'] at hc
      simpa [hc.1] using hc.2

/-- A piece of a manifold off a closed set is open in it. -/
private theorem eventually_mem_piece {M : Type*} [TopologicalSpace M] {S T : Set M}
    (hT : IsTopologicalManifoldWithBoundary 2 T) (hS : IsClosed S) {y₀ : M} :
    ∀ y ∈ pathComponentIn (T \ S) y₀, ∀ᶠ u in 𝓝 y, u ∈ T → u ∈ pathComponentIn (T \ S) y₀ := by
  intro y hy
  have := hT.locallyPathConnectedSpace
  have hyT : y ∈ T \ S := pathComponentIn_subset hy
  have hj : IsOpenEmbedding (Set.inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : T → M)) using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have := hj.locallyPathConnectedSpace
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, -⟩ :=
    (isOpen_isPathConnected_basis (⟨y, hyT⟩ : ↥(T \ S))).mem_iff.1 univ_mem
  have hVP : Subtype.val '' V ⊆ pathComponentIn (T \ S) y₀ :=
    subset_pathComponentIn_of_isPreconnected
      (hVc.isConnected.isPreconnected.image _ continuous_subtype_val.continuousOn)
      (Subtype.coe_image_subset _ _) ⟨y, ⟨_, hyV, rfl⟩, hy⟩
  obtain ⟨G, hG, hGV⟩ := (mem_nhds_subtype _ _ _).1
    (hj.image_mem_nhds.2 (hVo.mem_nhds hyV) : _ ∈ 𝓝 (⟨y, hyT.1⟩ : T))
  filter_upwards [hG] with u hu huT
  obtain ⟨v, hv, e⟩ := hGV (show (⟨u, huT⟩ : T) ∈ Subtype.val ⁻¹' G from hu)
  exact hVP ⟨v, hv, congrArg Subtype.val e⟩

/-- A quadrant in the tube gives the sides along both bands there. -/
private theorem band_signs_of_tube {X : Type*} [TopologicalSpace X] {S T O : Set X}
    {C : Crossing S T O} {W Q K : Set X} {p : (S ∩ T ∩ O : Set X)} {εl εr : ℝ}
    (hev : ∀ᶠ q in 𝓝 (p, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
      (C.tube q ∈ W ↔ 0 ≤ εl * q.2.1 ∧ 0 ≤ εr * q.2.2) ∧
      (C.tube q ∈ Q ↔ (q.2.1 : ℝ) = 0 ∧ 0 ≤ εr * q.2.2) ∧
      (C.tube q ∈ K ↔ (q.2.2 : ℝ) = 0 ∧ 0 ≤ εl * q.2.1)) :
    (∀ᶠ q in 𝓝 (C.crossLeft (p, ⟨0, by simp⟩), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
        q.1 ∈ Subtype.val ⁻¹' Q → (C.left q ∈ W ↔ 0 ≤ εl * q.2)) ∧
      ∀ᶠ q in 𝓝 (C.crossRight (p, ⟨0, by simp⟩), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
        q.1 ∈ Subtype.val ⁻¹' K → (C.right q ∈ W ↔ 0 ≤ εr * q.2) := by
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  have ht : ∀ g : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 →
      (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1, Continuous g →
      g (p, o, o) = (p, o, o) → Tendsto g (𝓝 (p, o, o)) (𝓝 (p, o, o)) := fun g hg e =>
    hg.tendsto' _ _ e
  refine ⟨band_sign_of_quadrant C.isOpenEmbedding_crossLeft (ε' := εr) ?_,
    band_sign_of_quadrant C.isOpenEmbedding_crossRight (ε' := εl) ?_⟩
  · filter_upwards [hev, (ht (fun q => (q.1, o, q.2.2)) (by fun_prop) rfl).eventually hev]
      with q hq hq0
    exact ⟨by rw [C.left_crossLeft]; exact hq.1, hq0.2.1.trans (and_iff_right rfl)⟩
  · filter_upwards [(ht (fun q => (q.1, q.2.2, q.2.1)) (by fun_prop) rfl).eventually hev,
      (ht (fun q => (q.1, q.2.2, o)) (by fun_prop) rfl).eventually hev] with q hq hq0
    refine ⟨?_, hq0.2.2.trans (and_iff_right rfl)⟩
    obtain ⟨_, e⟩ := C.right_tube q.1 q.2.2 q.2.1
    exact (e ▸ hq.1).trans and_comm

/-- The piece, the part of the first surface off it and the inside of the region are
π₁-injective. -/
private theorem isPi1Injective_parts {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {D D' : TwoSidedCut M}
    {C₁ : SideCrossing D.surface D'.surface (manifoldBoundary 3 M)}
    (hSm : IsTopologicalManifoldWithBoundary 2 D.surface)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface) (hSinj : IsPi1Injective D.surface)
    (hTinj : IsPi1Injective D'.surface)
    (hinj : IsPi1Injective ((D.surface ∩ D'.surface) \ manifoldBoundary 3 M)) {P W : Set M}
    (hA : IsClopen (C₁.rim P)) (hQcomp : IsCompact (W ∩ D.surface))
    (hPTS : P ⊆ D'.surface \ D.surface) (hPE : ∀ y ∈ P, y ∉ manifoldBoundary 3 M)
    (hQE : ∀ y ∈ W, y ∉ closure P → y ∉ manifoldBoundary 3 M)
    (hKS : ∀ {y}, y ∈ closure P → y ∉ D.surface → y ∈ P)
    (hPo : ∀ y ∈ P, ∀ᶠ u in 𝓝 y, u ∈ D'.surface → u ∈ P)
    (hQo : ∀ s ∈ W ∩ D.surface, s ∉ closure P →
      ∀ᶠ u in 𝓝 s, u ∈ D.surface → u ∈ W ∩ D.surface ∧ u ∉ closure P)
    (hUo : IsOpen (W \ (D.surface ∪ closure P)))
    (hclU : closure (W \ (D.surface ∪ closure P)) = W) :
    IsPi1Injective P ∧ IsPi1Injective ((W ∩ D.surface) \ closure P) ∧
      IsPi1Injective (W \ (D.surface ∪ closure P)) := by
  let E := manifoldBoundary 3 M
  let K := closure P
  let Q := W ∩ D.surface
  let U := W \ (D.surface ∪ K)
  have hKT : K ⊆ D'.surface :=
    D'.isCompact.isClosed.closure_subset_iff.2 fun y hy => (hPTS hy).1
  let A : Set ↥(D.surface ∩ D'.surface) := C₁.rim P
  have hPsub : P ⊆ D'.surface \ (Subtype.val '' A ∪ E) := fun y hy => by
    refine ⟨(hPTS hy).1, fun h' => h'.elim ?_ (hPE y hy)⟩
    rintro ⟨p, -, rfl⟩
    exact (hPTS hy).2 p.2.1
  have hPinj : IsPi1Injective P :=
    (C₁.isPi1Injective_sdiff hTm hTinj hA hinj).of_components_subset hPsub
      (connectedComponentIn_subset_part hPsub
        (fun y hy => (hPo y hy).mono fun u hu hu' => hu hu'.1)
        fun y ⟨hyK, hyT, hyn⟩ =>
          hKS hyK fun hyS => hyn (.inl ⟨⟨y, hyS, hyT⟩, hyK, rfl⟩))
  let A' : Set ↥(D'.surface ∩ D.surface) := {p | (p : M) ∈ K}
  have hA' : IsClopen A' := hA.preimage
    (Homeomorph.setCongr (inter_comm D'.surface D.surface)).continuous
  have hQsub : Q \ K ⊆ D.surface \ (Subtype.val '' A' ∪ E) := fun y hy =>
    ⟨hy.1.2, fun h' => h'.elim (fun ⟨p, hp, e⟩ => hy.2 (e ▸ hp)) (hQE y hy.1.1 hy.2)⟩
  have hQinj : IsPi1Injective (Q \ K) :=
    (C₁.swap.isPi1Injective_sdiff hSm hSinj hA' (inter_comm D.surface D'.surface ▸ hinj)
      ).of_components_subset hQsub
      (connectedComponentIn_subset_part hQsub
        (fun y hy => (hQo y hy.1 hy.2).mono fun u hu hu' => hu hu'.1)
        fun y ⟨hyQ, hyS, hyn⟩ => ⟨closure_minimal sdiff_subset
          hQcomp.isClosed hyQ, fun hyK => hyn (.inl ⟨⟨y, hKT hyK, hyS⟩, hyK, rfl⟩)⟩)
  have hUinj : IsPi1Injective U := by
    have hPo' : IsOpen (Subtype.val ⁻¹' P : Set D'.surface) := isOpen_iff_mem_nhds.2 fun z hz => by
      filter_upwards [(continuous_subtype_val.tendsto z).eventually (hPo z hz)] with w hw
        using hw w.2
    have hPc : IsClosed (Subtype.val ⁻¹' P : Set ↥D.surfaceᶜ) := by
      convert (isClosed_closure (s := P)).preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥D.surfaceᶜ → M)) using 1
      exact Set.ext fun z => ⟨fun h' => subset_closure h', fun h' => hKS h' z.2⟩
    have hUsub : U ⊆ (D.surface ∪ P)ᶜ := fun y hy h' =>
      hy.2 (h'.imp_right fun h => subset_closure h)
    exact (TwoSidedCut.isPi1Injective_compl_union D D' hM hSinj hPTS hPo' hPc hPinj
      ).of_components_subset hUsub (connectedComponentIn_subset_part hUsub
        (fun y hy => (hUo.eventually_mem hy).mono fun u hu _ => hu)
        fun y ⟨hyW, hyn⟩ => ⟨hclU ▸ hyW,
          fun h' => hyn (h'.elim .inl fun hK => (em (y ∈ D.surface)).imp_right (hKS hK))⟩)
  exact ⟨hPinj, hQinj, hUinj⟩

/-- A circle of the side in a ball inside it is null-homotopic in the side. -/
private theorem nullhomotopic_of_subset_ball {N : Type*} [TopologicalSpace N] {h : N → ℝ}
    {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f) (hfV : range f ⊆ {x | 0 < h x})
    {γ : C(Circle, {x // 0 ≤ h x})} (hγ : ∀ u, (γ u : N) ∈ range f) : γ.Nullhomotopic := by
  let fM : C(closedBall (0 : E3) 1, {x // 0 ≤ h x}) :=
    ⟨fun b => ⟨f b, (show 0 < h (f b) from hfV ⟨b, rfl⟩).le⟩, hf.continuous.subtype_mk _⟩
  let γb : C(Circle, closedBall (0 : E3) 1) :=
    ⟨fun u => hf.toHomeomorph.symm ⟨γ u, hγ u⟩, hf.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  have : ContractibleSpace (closedBall (0 : E3) 1) :=
    (convex_closedBall (0 : E3) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  rw [show γ = fM.comp γb from ContinuousMap.ext fun u => Subtype.ext
    (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ u, hγ u⟩)).symm]
  exact ((id_nullhomotopic _).comp_right fM).comp_left γb

/-- The region cut off by a piece in an edge adapted crossing is, after turning the bands, a region
between the piece and a part of the first surface with the same path classes between rim points. -/
theorem Crossing.exists_pieceRegion_of_piece {N : Type} [TopologicalSpace N] [T2Space N]
    [SigmaCompactSpace N] [ChartedSpace E3 N] {h : N → ℝ} (hh : Continuous h)
    (hM : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x})
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    {S T O : Set N} (hsub : {x | 0 ≤ h x} ⊆ O)
    (hSY : HasPlaneCharts (S ∩ O : Set N)) (hTY : HasPlaneCharts (T ∩ O : Set N))
    {C : Crossing S T O} (hC : C.IsEdgeAdapted h)
    (hcirc : ∀ p ∈ S ∩ T ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ O)
    {D D' : TwoSidedCut {x // 0 ≤ h x}} (hS : Subtype.val ⁻¹' S = D.surface)
    (hT : Subtype.val ⁻¹' T = D'.surface)
    {C₁ : SideCrossing D.surface D'.surface (manifoldBoundary 3 {x // 0 ≤ h x})}
    (hC₁ : C.IsSideTube C₁) (hSm : IsTopologicalManifoldWithBoundary 2 D.surface)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface) (hSinj : IsPi1Injective D.surface)
    (hTinj : IsPi1Injective D'.surface)
    (hinj : IsPi1Injective ((D.surface ∩ D'.surface) \ manifoldBoundary 3 {x // 0 ≤ h x}))
    {y₀ : {x // 0 ≤ h x}} (hy₀ : y₀ ∈ D'.surface \ D.surface)
    {z₁ : {x // 0 ≤ h x}}
    (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface)
    {W : Set {x // 0 ≤ h x}} (hW : IsCompact W) {a : ℝ} (ha : a ≠ 0)
    (hUo : IsOpen (W \ (D.surface ∪ closure (pathComponentIn (D'.surface \ D.surface) y₀))))
    (hUc : IsConnected (W \ (D.surface ∪ closure (pathComponentIn (D'.surface \ D.surface) y₀))))
    (hclU : closure (W \ (D.surface ∪ closure (pathComponentIn (D'.surface \ D.surface) y₀))) = W)
    (hKW : closure (pathComponentIn (D'.surface \ D.surface) y₀) ⊆ W)
    (hWE : W ∩ manifoldBoundary 3 {x // 0 ≤ h x} ⊆
      closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface)
    (hPside : ∀ y ∈ pathComponentIn (D'.surface \ D.surface) y₀, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
      (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2))
    (hQside : ∀ s ∈ W ∩ D.surface, s ∉ closure (pathComponentIn (D'.surface \ D.surface) y₀) →
      ∀ᶠ u in 𝓝 s, (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2))
    (hrim : ∀ p ∈ C₁.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ,
      0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
      ((p : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain D.surface D'.surface (manifoldBoundary 3 {x // 0 ≤ h x}),
        q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
          (C₁.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
          (C₁.tube q ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ↔
            q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
          (C₁.tube q ∈ W ∩ D.surface ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2))
    (hQ : IsPathConnected (W ∩ D.surface))
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ u, η u ∈ W ∩ D.surface) ∧ θ.Homotopic η) :
    let P := pathComponentIn (D'.surface \ D.surface) y₀
    ∃ C' : Crossing S T O, C'.IsEdgeAdapted h ∧ ∃ R : C'.PieceRegion,
      closure R.inner = Subtype.val '' W ∧
      Subtype.val '' R.leftPart = Subtype.val '' (W ∩ D.surface) ∧
      Subtype.val '' R.rightPart = Subtype.val '' closure P ∧
      Subtype.val '' R.rim = Subtype.val '' (closure P ∩ D.surface) ∧
      R.inner ⊆ {x | 0 < h x} ∧
      (∀ x ∈ closure R.inner, h x = 0 → x ∈ Subtype.val '' R.rim) ∧
      (∃ n, Nonempty (Fin n × Circle ≃ₜ R.rim)) ∧
      (∀ f : closedBall (0 : E3) 1 → N, IsEmbedding f → range f ⊆ {x | 0 < h x} →
        ¬ Subtype.val '' R.leftPart ⊆ range f) ∧
      (∀ y, Injective (FundamentalGroup.map R.leftIncl y)) ∧
      (∀ y, Injective (FundamentalGroup.map R.rightIncl y)) ∧
      ∀ z z' : R.rightPart, (z : N) ∈ Subtype.val '' R.rim →
        (z' : N) ∈ Subtype.val '' R.rim → ∀ θ : Path z z', ∃ (w w' : R.leftPart) (η : Path w w')
          (hw : R.leftIncl w = R.rightIncl z) (hw' : R.leftIncl w' = R.rightIncl z'),
          ((η.map R.leftIncl.continuous).cast hw.symm hw'.symm).Homotopic
            (θ.map R.rightIncl.continuous) := by
  intro P
  let M := {x // 0 ≤ h x}
  let E := manifoldBoundary 3 M
  let K := closure P
  let Q := W ∩ D.surface
  let U := W \ (D.surface ∪ K)
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  have := hM.locallyPathConnectedSpace
  have := hTm.locallyPathConnectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  have hE : ∀ x : M, x ∈ E ↔ h x.1 = 0 := fun x => Set.ext_iff.1 hbd x
  have hpos : ∀ x : M, x ∉ E → 0 < h x.1 := fun x hx =>
    x.2.lt_of_ne fun e => hx ((hE x).2 e.symm)
  have hSmem : ∀ x : M, (x : N) ∈ S ↔ x ∈ D.surface := fun x => Set.ext_iff.1 hS x
  have hTmem : ∀ x : M, (x : N) ∈ T ↔ x ∈ D'.surface := fun x => Set.ext_iff.1 hT x
  have hv : IsClosedEmbedding (Subtype.val : M → N) :=
    (isClosed_le continuous_const hh).isClosedEmbedding_subtypeVal
  have hmem : ∀ {A : Set M} {x : M}, (x : N) ∈ Subtype.val '' A ↔ x ∈ A := fun {A} {x} =>
    Subtype.val_injective.mem_set_image
  -- near a point off the edge the space is the side
  have hnear : ∀ {x : M}, x ∉ E → ∀ {p : N → Prop}, (∀ᶠ u in 𝓝 x, p u.1) →
      ∀ᶠ y in 𝓝 (x : N), p y := fun {x} hx {p} hp => by
    have hn : {y | 0 ≤ h y} ∈ 𝓝 (x : N) := mem_of_superset
      ((isOpen_lt continuous_const hh).mem_nhds (hpos x hx)) fun y (hy : 0 < h y) => hy.le
    rw [← hv.isEmbedding.map_nhds_of_mem x (by rwa [Subtype.range_coe_subtype])]
    exact hp
  have hSc : IsClosed D.surface := D.isCompact.isClosed
  have hTc : IsClosed D'.surface := D'.isCompact.isClosed
  have hPTS : P ⊆ D'.surface \ D.surface := pathComponentIn_subset
  have hKc : IsCompact K := hW.of_isClosed_subset isClosed_closure hKW
  have hKT : K ⊆ D'.surface := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKS : ∀ {y}, y ∈ K → y ∉ D.surface → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hSc ⟨hy, hyS⟩
  have hPE : ∀ y ∈ P, y ∉ E := fun y hy hyE =>
    (hPTS hy).2 (hWE ⟨hKW (subset_closure hy), hyE⟩).2
  have hQE : ∀ y ∈ W, y ∉ K → y ∉ E := fun y hy hyK hyE => hyK (hWE ⟨hy, hyE⟩).1
  -- the parts are open off the rim
  have hPo := eventually_mem_piece hTm hSc (y₀ := y₀)
  have hQo : ∀ s ∈ Q, s ∉ K → ∀ᶠ u in 𝓝 s, u ∈ D.surface → u ∈ Q ∧ u ∉ K := fun s hs hsK => by
    filter_upwards [hQside s hs hsK, isClosed_closure.isOpen_compl.mem_nhds hsK] with u hu huK huS
    refine ⟨⟨hu.2 ⟨D.surface_subset_range huS, ?_⟩, huS⟩, huK⟩
    rw [show D.coord ⟨u, D.surface_subset_range huS⟩ = (⟨u, huS⟩, 0) from
      D.isOpenEmbedding.injective ((D.collar_coord _).trans (D.collar_zero ⟨u, huS⟩).symm),
      mul_zero]
  have hout : ∀ {x : M}, x ∈ closure Wᶜ → (x : N) ∈ closure (Subtype.val '' W)ᶜ := fun {x} hx =>
    map_mem_closure continuous_subtype_val hx fun u hu h' => hu (hmem.1 h')
  have hclU' : Subtype.val '' W = closure (Subtype.val '' U) :=
    (congrArg _ hclU.symm).trans (hv.closure_image_eq U).symm
  have hUE : ∀ y ∈ U, y ∉ E := fun y hy => hQE y hy.1 fun hK => hy.2 (.inr hK)
  have hUo' : IsOpen (Subtype.val '' U) := isOpen_iff_mem_nhds.2 fun y ⟨x, hx, e⟩ => e ▸
    (hnear (hUE x hx) ((hUo.eventually_mem hx).mono fun u hu => mem_image_of_mem _ hu))
  have hcommon : ∀ {x : M}, x ∈ K → x ∈ D.surface → (x : N) ∈ S ∩ T ∩ O := fun {x} hK hx =>
    ⟨⟨(hSmem x).2 hx, (hTmem x).2 (hKT hK)⟩, hsub x.2⟩
  -- the quadrants
  have hquad : ∀ p : (S ∩ T ∩ O : Set N),
      (p : N) ∈ Subtype.val '' Q ∩ Subtype.val '' K → ∃ εl εr : ℝ, εl ≠ 0 ∧ εr ≠ 0 ∧
      ∀ᶠ q in 𝓝 (p, o, o),
        (C.tube q ∈ Subtype.val '' W ↔ 0 ≤ εl * q.2.1 ∧ 0 ≤ εr * q.2.2) ∧
        (C.tube q ∈ Subtype.val '' Q ↔ (q.2.1 : ℝ) = 0 ∧ 0 ≤ εr * q.2.2) ∧
        (C.tube q ∈ Subtype.val '' K ↔ (q.2.2 : ℝ) = 0 ∧ 0 ≤ εl * q.2.1) := by
    intro p ⟨_, x, hxK, hx⟩
    have hxS : x ∈ D.surface := (hSmem x).1 (hx ▸ p.2.1.1)
    obtain ⟨G, hG, ε, hε, s, t, hs, ht, hst, hbox⟩ := hrim ⟨x, hxS, hKT hxK⟩ hxK
    exact exists_quadrant hC hS hT hE hC₁ ⟨x, hxS, hKT hxK⟩ p hx.symm hG hε hs ht hst hbox
  have := hSY.locallyPathConnectedSpace
  have := hTY.locallyPathConnectedSpace
  have himg : ∀ {A B : Set N}, A ⊆ B → IsPreconnected A →
      IsPreconnected (Subtype.val ⁻¹' A : Set B) := fun hAB hA =>
    IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAB])
  have hQSO : Subtype.val '' Q ⊆ S ∩ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hSmem x).2 hx.2, hsub x.2⟩
  have hKTO : Subtype.val '' K ⊆ T ∩ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hTmem x).2 (hKT hx), hsub x.2⟩
  have hKconn : IsConnected K := (isPathConnected_pathComponentIn hy₀).isConnected.closure
  -- the sides
  obtain ⟨εl, hεl, hleft⟩ := exists_uniform_band_sign (b := C.left) (W := Subtype.val '' W)
    (himg hQSO (hQ.isConnected.image _ continuous_subtype_val.continuousOn).isPreconnected) <| by
    rintro ⟨_, hmemSO⟩ ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · let p : (S ∩ T ∩ O : Set N) := ⟨x, hcommon hxK hx.2⟩
      obtain ⟨a', b', ha', -, hev⟩ := hquad p ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hxK⟩
      refine ⟨a', ha', ?_⟩
      rw [show (⟨x, hmemSO⟩ : (S ∩ O : Set N)) = C.crossLeft (p, o) from
        Subtype.ext (C.crossLeft_zero p).symm]
      exact (band_signs_of_tube hev).1
    · have hxE := hQE x hx.1 hxK
      obtain ⟨ε, hε, hev⟩ := exists_band_sign_of_frontier C.isOpenEmbedding_left C.left_zero
        (fun q hq => (C.left_mem_iff q).1 hq.1) (hW.image continuous_subtype_val).isClosed
        hUo' (image_mono sdiff_subset) (disjoint_left.2 fun _ ⟨u, hu, e⟩ hu' =>
          hu.2 (.inl ((hSmem u).1 (e ▸ hu'.1))))
        ⟨x, hmemSO⟩
        (hnear hxE (p := fun y => y ∈ Subtype.val '' W → y ∉ S ∩ O → y ∈ Subtype.val '' U)
          ((isClosed_closure.isOpen_compl.eventually_mem hxK).mono fun u huK huW huS =>
            mem_image_of_mem _ ⟨hmem.1 huW,
              fun h' => h'.elim (fun h'' => huS ⟨(hSmem u).2 h'', hsub u.2⟩) huK⟩))
        (((continuous_subtype_val (p := (· ∈ S ∩ O))).tendsto ⟨x, hmemSO⟩).eventually
          (p := fun y => y ∈ S ∩ O → y ∈ Subtype.val '' W) (hnear hxE ((hQo x hx hxK).mono
            fun u hu huS => mem_image_of_mem _ (hu ((hSmem u).1 huS.1)).1.1)) |>.mono
          fun u hu => hu u.2)
        (hclU' ▸ mem_image_of_mem _ hx.1)
        (hout (mem_closure_compl_of_side ha hx.2 (hQside x hx hxK)))
      exact ⟨ε, hε, hev.mono fun q hq _ => hq⟩
  obtain ⟨εr, hεr, hright⟩ := exists_uniform_band_sign (b := C.right) (W := Subtype.val '' W)
    (himg hKTO (hKconn.image _ continuous_subtype_val.continuousOn).isPreconnected) <| by
    rintro ⟨_, hmemTO⟩ ⟨x, hx, rfl⟩
    by_cases hxS : x ∈ D.surface
    · let p : (S ∩ T ∩ O : Set N) := ⟨x, hcommon hx hxS⟩
      obtain ⟨a', b', -, hb', hev⟩ :=
        hquad p ⟨mem_image_of_mem _ ⟨hKW hx, hxS⟩, mem_image_of_mem _ hx⟩
      refine ⟨b', hb', ?_⟩
      rw [show (⟨x, hmemTO⟩ : (T ∩ O : Set N)) = C.crossRight (p, o) from
        Subtype.ext (C.tube_zero p).symm]
      exact (band_signs_of_tube hev).2
    · have hxP := hKS hx hxS
      have hxE := hPE x hxP
      obtain ⟨c, hc, hside⟩ := hPside x hxP
      have hU₀ : IsOpen (Subtype.val '' (U \ D'.surface)) := by
        rw [image_sdiff Subtype.val_injective]
        exact hUo'.sdiff (D'.isCompact.image continuous_subtype_val).isClosed
      have hin : (x : N) ∈ closure (Subtype.val '' (U \ D'.surface)) :=
        map_mem_closure continuous_subtype_val (mem_closure_iff_nhds.2 fun G hG => by
          obtain ⟨u, ⟨huG, huP⟩, huU⟩ :=
            mem_closure_iff_nhds.1 (hclU.symm ▸ hKW hx : x ∈ closure U) _
              (Filter.inter_mem hG (hPo x hxP))
          exact ⟨u, huG, huU, fun huT => huU.2 (.inr (subset_closure (huP huT)))⟩)
          fun u hu => mem_image_of_mem _ hu
      obtain ⟨ε, hε, hev⟩ := exists_band_sign_of_frontier C.isOpenEmbedding_right C.right_zero
        (fun q hq => (C.right_mem_iff q).1 hq.1) (hW.image continuous_subtype_val).isClosed
        hU₀ (image_mono (sdiff_subset.trans sdiff_subset)) (disjoint_left.2 fun _ ⟨u, hu, e⟩ hu' =>
          hu.2 ((hTmem u).1 (e ▸ hu'.1)))
        ⟨x, hmemTO⟩
        (hnear hxE (p := fun y => y ∈ Subtype.val '' W → y ∉ T ∩ O →
            y ∈ Subtype.val '' (U \ D'.surface)) ((hSc.isOpen_compl.eventually_mem hxS).mono
          fun u huS huW huT => mem_image_of_mem _
            ⟨⟨hmem.1 huW, fun h' => h'.elim huS fun huK => huT ⟨(hTmem u).2 (hKT huK), hsub u.2⟩⟩,
              fun h' => huT ⟨(hTmem u).2 h', hsub u.2⟩⟩))
        (((continuous_subtype_val (p := (· ∈ T ∩ O))).tendsto ⟨x, hmemTO⟩).eventually
          (p := fun y => y ∈ T ∩ O → y ∈ Subtype.val '' W) (hnear hxE ((hPo x hxP).mono
            fun u hu huT => mem_image_of_mem _ (hKW (subset_closure (hu ((hTmem u).1 huT.1))))))
          |>.mono fun u hu => hu u.2)
        hin (hout (mem_closure_compl_of_side hc (hPTS hxP).1 hside))
      exact ⟨ε, hε, hev.mono fun q hq _ => hq⟩
  -- one crossing sees the region on the positive sides
  have hsees : C.SeesRegion (Subtype.val '' W) (Subtype.val '' Q) (Subtype.val '' K) εl εr := by
    refine ⟨hleft, hright, fun p hp => ?_⟩
    obtain ⟨a', b', ha', hb', hev⟩ := hquad p hp
    obtain ⟨hl, hr⟩ := band_signs_of_tube hev
    have hp1 : C.crossLeft (p, o) ∈ Subtype.val ⁻¹' (Subtype.val '' Q) := by
      rw [mem_preimage, C.crossLeft_zero]
      exact hp.1
    have hp2 : C.crossRight (p, o) ∈ Subtype.val ⁻¹' (Subtype.val '' K) := by
      rw [mem_preimage, show (C.crossRight (p, o) : N) = p from C.tube_zero p]
      exact hp.2
    have h1 := pos_mul_of_band_signs hp1 (by rcases hεl with rfl | rfl <;> norm_num) ha'
      (hleft _ hp1) hl
    have h2 := pos_mul_of_band_signs hp2 (by rcases hεr with rfl | rfl <;> norm_num) hb'
      (hright _ hp2) hr
    filter_upwards [hev] with q hq
    simpa only [mul_nonneg_iff_of_mul_pos h1, mul_nonneg_iff_of_mul_pos h2] using hq
  obtain ⟨C', hC', hsees'⟩ := hsees.exists_pos hεl hεr
  have hC'e : C'.IsEdgeAdapted h := by
    rcases hC' with rfl | rfl | rfl | rfl
    exacts [hC, hC.flipLeft, hC.swap.flipLeft.swap, hC.flipLeft.swap.flipLeft.swap]
  have hQcomp : IsCompact Q := hW.inter_right hSc
  have hUeq : Subtype.val '' W \ (S ∪ Subtype.val '' K) = Subtype.val '' U := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun h' => hn (h'.imp (hSmem x).2 (mem_image_of_mem _))⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ hx.1, fun h' => hx.2 (h'.imp (hSmem x).1 hmem.1)⟩
  have hQeq : Subtype.val '' W ∩ S = Subtype.val '' Q := by
    rw [← image_inter_preimage, hS]
  obtain ⟨R, hRU, hRl, hRr, hRrim⟩ := hsees'.exists_pieceRegion (hW.image continuous_subtype_val)
    (by rintro _ ⟨x, -, rfl⟩; exact hsub x.2) hUo'
    (hUc.image _ continuous_subtype_val.continuousOn) hclU'.symm hUeq hQeq (image_mono hKW)
    (fun y hy => (hKTO hy).1) (hQcomp.image continuous_subtype_val)
    (hKc.image continuous_subtype_val) (hQ.isConnected.image _ continuous_subtype_val.continuousOn)
    (hKconn.image _ continuous_subtype_val.continuousOn)
    (isOpen_iff_mem_nhds.2 fun z ⟨⟨x, hx, e⟩, hzK⟩ => by
      have hxK : x ∉ K := fun hK => hzK (e ▸ mem_image_of_mem _ hK)
      filter_upwards [((continuous_subtype_val (p := (· ∈ S ∩ O))).tendsto z).eventually
        (p := fun y => y ∈ S ∩ O → y ∈ Subtype.val '' Q \ Subtype.val '' K)
        (e ▸ hnear (hQE x hx.1 hxK) ((hQo x hx hxK).mono fun u hu huS =>
          ⟨mem_image_of_mem _ (hu ((hSmem u).1 huS.1)).1,
            fun h' => (hu ((hSmem u).1 huS.1)).2 (hmem.1 h')⟩))] with w hw using hw w.2)
    (isOpen_iff_mem_nhds.2 fun z ⟨⟨x, hx, e⟩, hzQ⟩ => by
      have hxP : x ∈ P := hKS hx fun hxS => hzQ (e ▸ mem_image_of_mem _ ⟨hKW hx, hxS⟩)
      filter_upwards [((continuous_subtype_val (p := (· ∈ T ∩ O))).tendsto z).eventually
        (p := fun y => y ∈ T ∩ O → y ∈ Subtype.val '' K \ Subtype.val '' Q)
        (e ▸ hnear (hPE x hxP) ((hPo x hxP).mono fun u hu huT =>
          ⟨mem_image_of_mem _ (subset_closure (hu ((hTmem u).1 huT.1))),
            fun h' => (hPTS (hu ((hTmem u).1 huT.1))).2 (hmem.1 h').2⟩))] with w hw using hw w.2)
    (by
      rintro _ ⟨x, hx, rfl⟩ hxQ
      have hxS : x ∉ D.surface := fun hxS => hxQ (mem_image_of_mem _ ⟨hKW hx, hxS⟩)
      exact hnear (hPE x (hKS hx hxS)) ((hSc.isOpen_compl.eventually_mem hxS).mono
        fun u hu h' => hu ((hSmem u).1 h')))
    ⟨z₁, mem_image_of_mem _ ⟨hKW hz₁.1, hz₁.2⟩, mem_image_of_mem _ hz₁.1⟩
  have hrim' : Subtype.val '' R.rim = Subtype.val '' (K ∩ D.surface) := by
    rw [hRrim, ← image_inter Subtype.val_injective]
    exact congrArg _ (Set.ext fun x => ⟨fun hx => ⟨hx.2, hx.1.2⟩,
      fun hx => ⟨⟨hKW hx.1, hx.2⟩, hx.1⟩⟩)
  have hcl : closure R.inner = Subtype.val '' W := by rw [hRU, hclU']
  -- the rim in the side is clopen among the common points
  let A : Set ↥(D.surface ∩ D'.surface) := C₁.rim P
  have hA : IsClopen A := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    obtain ⟨G, hG, ε, hε, s, t, -, -, -, hbox⟩ := hrim p hp
    filter_upwards [hG] with p' hp'
    show (p' : M) ∈ K
    rw [← C₁.tube_zero p']
    exact (hbox ⟨(p', 0, 0), by simp⟩ hp' (by simpa using hε) (by simpa using hε)).2.1.2
      ⟨rfl, by simp⟩
  -- the rest of the parts and the inside are injective
  obtain ⟨hPinj, hQinj, hUinj⟩ := isPi1Injective_parts (C₁ := C₁) hM hSm hTm hSinj hTinj hinj
    hA hQcomp hPTS hPE hQE (fun {y} => hKS (y := y)) hPo hQo hUo hclU
  -- the closed region in the side
  have hclmem : ∀ x : closure R.inner, ∃ w ∈ W, (w : N) = x := fun x => hcl.subset x.2
  let j : C(closure R.inner, M) :=
    ⟨fun x => ⟨x.1, let ⟨w, _, e⟩ := hclmem x; e ▸ w.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp j.continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hjW : range j = W := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, hu, e⟩ := hclmem x
      rwa [show j x = u from Subtype.ext e.symm]
    · exact fun hw => ⟨⟨w, hcl.ge (mem_image_of_mem _ hw)⟩, rfl⟩
  have hWinj : IsPi1Injective W := by
    rw [← hjW]
    refine (R.isFlatSide_inner hSY hTY).isPi1Injective_range R.isCompact_closure hj ?_
    convert hUinj using 1
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem (x := j x)).1 (show (x : N) ∈ Subtype.val '' U from hRU ▸ hx)
    · exact fun hu => ⟨⟨u, hcl.ge (mem_image_of_mem _ hu.1)⟩,
        hRU.ge (mem_image_of_mem _ hu), rfl⟩
  have hvvl : IsEmbedding fun y : R.leftPart => (y.1 : N) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hvvr : IsEmbedding fun y : R.rightPart => (y.1 : N) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hιl : IsEmbedding (j.comp R.leftIncl) :=
    IsEmbedding.of_comp (j.comp R.leftIncl).continuous continuous_subtype_val hvvl
  have hιr : IsEmbedding (j.comp R.rightIncl) :=
    IsEmbedding.of_comp (j.comp R.rightIncl).continuous continuous_subtype_val hvvr
  refine ⟨C', hC'e, R, hcl, hRl, hRr, hrim', ?_, fun x hx h0 => ?_,
    C'.exists_homeomorph_circles hSY hcirc R.isClopen_rim, fun f hf hfV hfQ => ?_, fun y => ?_,
    fun y => ?_, fun z z' hz hz' θ => ?_⟩
  · rw [hRU]
    rintro _ ⟨x, hx, rfl⟩
    exact hpos x (hUE x hx)
  · obtain ⟨w, hw, rfl⟩ := hcl.subset hx
    exact hrim'.ge (mem_image_of_mem _ (hWE ⟨hw, (hE w).2 h0⟩))
  · -- no ball holds the circle through the rim point
    rw [hRl] at hfQ
    have hz₁Q : (z₁ : N) ∈ range f := hfQ (mem_image_of_mem _ ⟨hKW hz₁.1, hz₁.2⟩)
    let p₁ : (S ∩ T ∩ O : Set N) := ⟨z₁, hcommon hz₁.1 hz₁.2⟩
    obtain ⟨γ, hγ, hzγ, hγM⟩ := hcirc p₁ p₁.2
    let γC : C(Circle, (S ∩ T ∩ O : Set N)) := ⟨fun u => ⟨γ u, hγM ⟨u, rfl⟩⟩, by fun_prop⟩
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    obtain ⟨u₁, hu₁⟩ := hzγ
    have hγ1 : γC u₁ = p₁ := Subtype.ext hu₁
    have hzrim : p₁ ∈ R.rim := by
      obtain ⟨p, hp, e⟩ := hrim'.ge (mem_image_of_mem Subtype.val hz₁)
      rwa [← show p = p₁ from Subtype.ext e]
    have hγrim : ∀ u, γC u ∈ R.rim := fun u => (isPreconnected_range γC.continuous).subset_isClopen
      R.isClopen_rim ⟨p₁, ⟨u₁, hγ1⟩, hzrim⟩ (mem_range_self u)
    have hγe : ∀ u, h (γ u) ≠ 0 := fun u hu => (hfV hz₁Q).ne' <| by
      have h' := (isPreconnected_range γC.continuous).subset_isClopen hC.isClopen_edge
        ⟨γC u, mem_range_self u, hu⟩ ⟨u₁, hγ1⟩
      exact h'
    let γ₀ : C(Circle, M) := ⟨fun u => ⟨γ u, hC.nonneg (γC u)⟩, by fun_prop⟩
    have hγ₀ : ∀ u, γ₀ u ∈ (D.surface ∩ D'.surface) \ E := fun u =>
      ⟨⟨(hSmem (γ₀ u)).1 (γC u).2.1.1, (hTmem (γ₀ u)).1 (γC u).2.1.2⟩,
        fun he => hγe u ((hE _).1 he)⟩
    refine hinj.not_nullhomotopic_circle (γ := γ₀)
      (fun a b e => hγ (congrArg Subtype.val e)) (range_subset_iff.2 hγ₀) ?_ ?_
    · let g : C(↥((D.surface ∩ D'.surface) \ E), (S ∩ T ∩ O : Set N)) := ⟨fun x => ⟨x.1.1,
        ⟨(hSmem x.1).2 x.2.1.1, (hTmem x.1).2 x.2.1.2⟩, hsub x.1.2⟩, by fun_prop⟩
      convert (C.isClopen_of_mem_circlesIn hSY ⟨γ, hγ, rfl, hγM⟩).preimage g.continuous using 1
      ext x
      exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
    · refine nullhomotopic_of_subset_ball hf hfV fun u => ?_
      obtain ⟨w, hw, e⟩ := hrim'.subset (mem_image_of_mem Subtype.val (hγrim u))
      show γ u ∈ range f
      rw [show γ u = w from e.symm]
      exact hfQ (mem_image_of_mem _ ⟨hKW hw.1, hw.2⟩)
  · refine fundamentalGroup_map_injective_of_comp (g := j) (R.injective_map_leftPart hιl ?_ y)
    convert hQinj using 1
    ext u
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqQ : j (R.leftIncl q) ∈ Q :=
        hmem.1 (hRl.subset (mem_image_of_mem Subtype.val q.2))
      exact ⟨hqQ, fun hK => hq (hrim'.ge ⟨_, ⟨hK, hqQ.2⟩, rfl⟩)⟩
    · intro hu
      obtain ⟨q, hq, e⟩ := hRl.ge (mem_image_of_mem Subtype.val hu.1)
      refine ⟨⟨q, hq⟩, fun h' => hu.2 ?_, Subtype.ext e⟩
      obtain ⟨v, hv', ev⟩ := hrim'.subset h'
      exact (show v = u from Subtype.ext (ev.trans e)) ▸ hv'.1
  · refine fundamentalGroup_map_injective_of_comp (g := j) (R.injective_map_rightPart hιr ?_ y)
    convert hPinj using 1
    ext u
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqK : j (R.rightIncl q) ∈ K :=
        hmem.1 (hRr.subset (mem_image_of_mem Subtype.val q.2))
      exact hKS hqK fun hS' => hq (hrim'.ge ⟨_, ⟨hqK, hS'⟩, rfl⟩)
    · intro hu
      obtain ⟨q, hq, e⟩ := hRr.ge (mem_image_of_mem Subtype.val (subset_closure hu))
      refine ⟨⟨q, hq⟩, fun h' => (hPTS hu).2 ?_, Subtype.ext e⟩
      obtain ⟨v, hv', ev⟩ := hrim'.subset h'
      exact (show v = u from Subtype.ext (ev.trans e)) ▸ hv'.2
  · -- the classes
    let m : M := j (R.rightIncl z)
    let m' : M := j (R.rightIncl z')
    have hmK : ∀ (r : R.rightPart), j (R.rightIncl r) ∈ K := fun r =>
      hmem.1 (hRr.subset (mem_image_of_mem Subtype.val r.2))
    have hmS : ∀ (r : R.rightPart), (r : N) ∈ Subtype.val '' R.rim →
        j (R.rightIncl r) ∈ D.surface := fun r hr =>
      ((hmem (x := j (R.rightIncl r))).1 (hrim'.subset hr)).2
    obtain ⟨η₀, hη₀, hhom⟩ := hpaths m ⟨hmK z, hmS z hz⟩ m' ⟨hmK z', hmS z' hz'⟩
      (θ.map (j.comp R.rightIncl).continuous) fun u => hmK (θ u)
    have hlift : ∀ v : M, v ∈ Q → ∃ q : R.leftPart, (q : N) = v := fun v hv' => by
      obtain ⟨q, hq, e⟩ := hRl.ge (mem_image_of_mem Subtype.val hv')
      exact ⟨⟨q, hq⟩, e⟩
    choose q hq using fun u => hlift _ (hη₀ u)
    let η : Path (q 0) (q 1) :=
      { toFun := q
        continuous_toFun := by
          refine hvvl.continuous_iff.2 ?_
          exact (continuous_subtype_val.comp η₀.continuous).congr fun u => (hq u).symm
        source' := rfl
        target' := rfl }
    refine ⟨q 0, q 1, η, Subtype.ext ((hq 0).trans (congrArg Subtype.val η₀.source)),
      Subtype.ext ((hq 1).trans (congrArg Subtype.val η₀.target)), ?_⟩
    refine homotopic_of_isPi1Injective_range hj (hjW.symm ▸ hWinj) _ _ ?_
    convert hhom.symm using 1
    · exact Path.ext (funext fun u => Subtype.ext (hq u))
    · rfl

end Canon

end
