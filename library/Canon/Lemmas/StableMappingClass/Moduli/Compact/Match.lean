/-
Matching the ends with the pieces over an annulus.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.RingCover
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Proper

/-!
# Matching the ends with the pieces over an annulus

Over an annulus a proper function is a disjoint union of power maps `A j`.  If ends `β b` read it
as powers too and fill its preimage over a sub-annulus, then the ends are the pieces, one each,
turned by roots of unity.

## Main results

* `StableMappingClass.Moduli.exists_bijective_of_partition`: two partitions into connected pieces.
* `StableMappingClass.Moduli.exists_match`: the matching.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- An annulus is preconnected, and not empty when the radii differ. -/
theorem isPreconnected_ring_and_nonempty {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsPreconnected (ring a b) ∧ (ring a b).Nonempty := by
  have h : ring a b = ball (0 : ℂ) b \ closedBall 0 a := by
    ext u
    simp [ring, and_comm]
  refine ⟨h ▸ Necks.isPreconnected_ring 0 ha b, (((a + b) / 2 : ℝ) : ℂ), ?_⟩
  simp only [ring, mem_ofPred, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < (a + b) / 2 by linarith)]
  constructor <;> linarith

/-- **Two partitions of a set into connected open pieces are one.** -/
theorem exists_bijective_of_partition {α J M : Type*} [TopologicalSpace α] {S : J → Set α}
    {T : M → Set α} (hS : ∀ b, (S b).Nonempty ∧ IsPreconnected (S b) ∧ IsOpen (S b))
    (hT : ∀ j, (T j).Nonempty ∧ IsPreconnected (T j) ∧ IsOpen (T j))
    (hSd : Pairwise (Disjoint on S)) (hTd : Pairwise (Disjoint on T)) (hU : ⋃ b, S b = ⋃ j, T j) :
    ∃ σ : J → M, Bijective σ ∧ ∀ b, S b = T (σ b) := by
  have huS : ∀ {a c : J} {y : α}, y ∈ S a → y ∈ S c → a = c := fun {a c y} ha hc =>
    by_contra fun hne => Set.disjoint_left.1 (hSd hne) ha hc
  have huT : ∀ {a c : M} {y : α}, y ∈ T a → y ∈ T c → a = c := fun {a c y} ha hc =>
    by_contra fun hne => Set.disjoint_left.1 (hTd hne) ha hc
  have hST : ∀ b, ∃ j, S b ⊆ T j := fun b => by
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected (I := univ) (hS b).2.1 (hS b).1
      (fun j _ => (hT j).2.2) (fun a _ c _ y => huT) fun y hy => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.subset (mem_iUnion.2 ⟨b, hy⟩))
        exact ⟨j, mem_univ j, hj⟩
    exact ⟨j, hj⟩
  have hTS : ∀ j, ∃ b, T j ⊆ S b := fun j => by
    obtain ⟨b, -, hb⟩ := exists_subset_of_isPreconnected (I := univ) (hT j).2.1 (hT j).1
      (fun b _ => (hS b).2.2) (fun a _ c _ y => huS) fun y hy => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 (hU.symm.subset (mem_iUnion.2 ⟨j, hy⟩))
        exact ⟨b, mem_univ b, hb⟩
    exact ⟨b, hb⟩
  choose σ hσ using hST
  choose π hπ using hTS
  have h1 : ∀ b, π (σ b) = b := fun b => by
    obtain ⟨y, hy⟩ := (hS b).1
    exact huS (hπ _ (hσ b hy)) hy
  have h2 : ∀ j, σ (π j) = j := fun j => by
    obtain ⟨y, hy⟩ := (hT j).1
    exact huT (hσ _ (hπ j hy)) hy
  exact ⟨σ, ⟨LeftInverse.injective h1, RightInverse.surjective h2⟩, fun b =>
    (hσ b).antisymm fun y hy => h1 b ▸ hπ _ hy⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {G : Y → ℂ}

/-- **The matching.**  The pieces `A j` fill `V` over `t < |w| < 1`; the ends `β b` read `G` as
powers and fill `V` over the annulus `a < |w| < b`.  Then each end is one piece turned by a root
of unity, and each piece is one end. -/
theorem exists_match {t a₀ b₀ : ℝ} (ht : 0 ≤ t) (hta : t ≤ a₀) (hab : a₀ < b₀) (hb : b₀ ≤ 1)
    {V : Set Y} {M : Type*} {k : M → ℕ} {A : M → ℂ → Y} (hk : ∀ j, 0 < k j)
    (hAG : ∀ j, ∀ u ∈ ring (t ^ ((k j : ℝ)⁻¹)) 1, G (A j u) = u ^ k j)
    (hAd : ∀ j, ∀ u ∈ ring (t ^ ((k j : ℝ)⁻¹)) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (A j) u)
    (hAi : ∀ j, InjOn (A j) (ring (t ^ ((k j : ℝ)⁻¹)) 1))
    (hAdisj : Pairwise (Disjoint on fun j => A j '' ring (t ^ ((k j : ℝ)⁻¹)) 1))
    (hAU : ∀ y, G y ∈ ring a₀ b₀ → (y ∈ V ↔ ∃ j, y ∈ A j '' ring (t ^ ((k j : ℝ)⁻¹)) 1))
    {J : Type*} (κ : J → ℕ) (hκ : ∀ c, 0 < κ c) (β : J → ℂ → Y)
    (hβc : ∀ c, ContinuousOn (β c) (ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹))))
    (hβG : ∀ c, ∀ u ∈ ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹)), G (β c u) = u ^ κ c)
    (hβi : ∀ c, InjOn (β c) (ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹))))
    (hβd : Pairwise (Disjoint on fun c =>
      β c '' ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹))))
    (hβo : ∀ c, IsOpen (β c '' ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹))))
    (hβU : ∀ y, (∃ c, y ∈ β c '' ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹))) ↔
      y ∈ V ∧ G y ∈ ring a₀ b₀) :
    ∃ σ : J → M, Bijective σ ∧ (∀ c, k (σ c) = κ c) ∧ ∃ ξ : J → ℂ, (∀ c, ξ c ^ κ c = 1) ∧
      ∀ c, ∀ u ∈ ring (a₀ ^ ((κ c : ℝ)⁻¹)) (b₀ ^ ((κ c : ℝ)⁻¹)),
        β c u = A (σ c) (ξ c * u) := by
  classical
  have ha : 0 ≤ a₀ := ht.trans hta
  have hb' : 0 ≤ b₀ := ha.trans hab.le
  have hrad : ∀ {j : ℕ}, 0 < j → a₀ ^ ((j : ℝ)⁻¹) < b₀ ^ ((j : ℝ)⁻¹) := fun hj =>
    Real.rpow_lt_rpow ha hab (by positivity)
  set Ω : ℕ → Set ℂ := fun j => ring (a₀ ^ ((j : ℝ)⁻¹)) (b₀ ^ ((j : ℝ)⁻¹))
  have hΩ : ∀ {j : ℕ}, 0 < j → IsPreconnected (Ω j) ∧ (Ω j).Nonempty := fun hj =>
    isPreconnected_ring_and_nonempty (Real.rpow_nonneg ha _) (hrad hj)
  have hΩsub : ∀ j, Ω (k j) ⊆ ring (t ^ ((k j : ℝ)⁻¹)) 1 := fun j u hu =>
    ⟨(Real.rpow_le_rpow ht hta (by positivity)).trans_lt hu.1,
      hu.2.trans_le (Real.rpow_le_one hb' hb (by positivity))⟩
  have hTo : ∀ j, IsOpen (A j '' Ω (k j)) := fun j => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    have h : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (A j) (ring (t ^ ((k j : ℝ)⁻¹)) 1) :=
      fun v => hAd j v v.2
    rw [← h.isLocalHomeomorphOn.map_nhds_eq (hΩsub j hu)]
    exact image_mem_map ((isOpen_ring _ _).mem_nhds hu)
  have hTU : ∀ y, (∃ j, y ∈ A j '' Ω (k j)) ↔ y ∈ V ∧ G y ∈ ring a₀ b₀ := by
    intro y
    constructor
    · rintro ⟨j, u, hu, rfl⟩
      have hG : G (A j u) ∈ ring a₀ b₀ := by
        rw [hAG j u (hΩsub j hu)]
        exact (pow_mem_ring_iff_rpow (hk j) ha hb' u).2 hu
      exact ⟨(hAU _ hG).2 ⟨j, mem_image_of_mem _ (hΩsub j hu)⟩, hG⟩
    · rintro ⟨hy, hG⟩
      obtain ⟨j, u, hu, rfl⟩ := (hAU y hG).1 hy
      rw [hAG j u hu] at hG
      exact ⟨j, u, (pow_mem_ring_iff_rpow (hk j) ha hb' u).1 hG, rfl⟩
  obtain ⟨σ, hσ, hST⟩ := exists_bijective_of_partition
    (S := fun c => β c '' Ω (κ c)) (T := fun j => A j '' Ω (k j))
    (fun c => ⟨(hΩ (hκ c)).2.image _, (hΩ (hκ c)).1.image _ (hβc c), hβo c⟩)
    (fun j => ⟨(hΩ (hk j)).2.image _, (hΩ (hk j)).1.image _ fun u hu =>
      (hAd j u (hΩsub j hu)).contMDiffAt.continuousAt.continuousWithinAt, hTo j⟩) hβd
    (fun i j hij => (hAdisj hij).mono (image_mono (hΩsub i)) (image_mono (hΩsub j)))
    (by
      ext y
      simp only [mem_iUnion]
      exact (hβU y).trans (hTU y).symm)
  -- both count the preimages of one value
  have hdeg : ∀ c, k (σ c) = κ c := fun c => by
    obtain ⟨w, hw⟩ := (isPreconnected_ring_and_nonempty ha hab).2
    have hw0 : w ≠ 0 := ne_zero_of_mem_ring ha hw
    have h : β c '' {u | u ^ κ c = w} = A (σ c) '' {u | u ^ k (σ c) = w} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, rfl, rfl⟩
        obtain ⟨v, hv, hvu⟩ :=
          (hST c).subset (mem_image_of_mem _ ((pow_mem_ring_iff_rpow (hκ c) ha hb' u).1 hw))
        refine ⟨v, ?_, hvu⟩
        rw [mem_ofPred, ← hAG _ v (hΩsub _ hv), hvu,
          hβG c u ((pow_mem_ring_iff_rpow (hκ c) ha hb' u).1 hw)]
      · rintro _ ⟨v, rfl, rfl⟩
        have hv := (pow_mem_ring_iff_rpow (hk (σ c)) ha hb' v).1 hw
        obtain ⟨u, hu, huv⟩ := (hST c).symm.subset (mem_image_of_mem _ hv)
        refine ⟨u, ?_, huv⟩
        rw [mem_ofPred, ← hβG c u hu, huv, hAG _ v (hΩsub _ hv)]
    have h2 : InjOn (β c) {u | u ^ κ c = w} := (hβi c).mono fun u (hu : u ^ κ c = w) =>
      (pow_mem_ring_iff_rpow (hκ c) ha hb' u).1 (hu ▸ hw)
    have h3 : InjOn (A (σ c)) {u | u ^ k (σ c) = w} :=
      (hAi (σ c)).mono fun u (hu : u ^ k (σ c) = w) =>
        hΩsub _ ((pow_mem_ring_iff_rpow (hk _) ha hb' u).1 (hu ▸ hw))
    have h1 := congrArg Set.encard h
    rw [h2.encard_image, h3.encard_image, encard_pow_eq (hκ c) hw0,
      encard_pow_eq (hk _) hw0] at h1
    exact_mod_cast h1.symm
  refine ⟨σ, hσ, hdeg, ?_⟩
  -- the quotient of the parameters is a root of unity
  have hrot : ∀ c, ∃ ξ : ℂ, ξ ^ κ c = 1 ∧ ∀ u ∈ Ω (κ c), β c u = A (σ c) (ξ * u) := by
    intro c
    set R : Set ℂ := {ξ | ξ ^ κ c = 1}
    have hRn : ∀ ξ ∈ R, ∀ u ∈ Ω (κ c), ξ * u ∈ ring (t ^ ((k (σ c) : ℝ)⁻¹)) 1 := fun ξ hξ u hu => by
      refine hΩsub _ ((pow_mem_ring_iff_rpow (hk _) ha hb' _).1 ?_)
      rw [mul_pow, hdeg, show ξ ^ κ c = 1 from hξ, one_mul]
      exact (pow_mem_ring_iff_rpow (hκ c) ha hb' u).2 hu
    have hex : ∀ u ∈ Ω (κ c), ∃ ξ ∈ R, β c u = A (σ c) (ξ * u) := fun u hu => by
      obtain ⟨v, hv, hvu⟩ := (hST c).subset (mem_image_of_mem _ hu)
      have hu0 : u ≠ 0 := ne_zero_of_mem_ring (Real.rpow_nonneg ha _) hu
      refine ⟨v / u, ?_, by rw [div_mul_cancel₀ _ hu0, hvu]⟩
      have h := hAG _ v (hΩsub _ hv)
      rw [hvu, hβG c u hu, hdeg] at h
      change (v / u) ^ κ c = 1
      rw [div_pow, ← h, div_self (pow_ne_zero _ hu0)]
    choose! q hqR hq using hex
    have huniq : ∀ u ∈ Ω (κ c), ∀ ξ ∈ R, β c u = A (σ c) (ξ * u) → q u = ξ := fun u hu ξ hξ h =>
      mul_right_cancel₀ (ne_zero_of_mem_ring (Real.rpow_nonneg ha _) hu)
        (hAi _ (hRn _ (hqR u hu) u hu) (hRn ξ hξ u hu) ((hq u hu).symm.trans h))
    have hfin : R.Finite := finite_of_encard_eq_coe (encard_pow_eq (hκ c) one_ne_zero)
    have hloc : ∀ u ∈ Ω (κ c), ∀ᶠ v in 𝓝[Ω (κ c)] u, q v = q u := by
      intro u hu
      have hne : ∀ ξ ∈ R, ξ ≠ q u → ∀ᶠ v in 𝓝[Ω (κ c)] u, β c v ≠ A (σ c) (ξ * v) := by
        intro ξ hξ hξu
        have hcA : ContinuousWithinAt (fun v => A (σ c) (ξ * v)) (Ω (κ c)) u :=
          ((hAd _ _ (hRn ξ hξ u hu)).contMDiffAt.continuousAt.comp_of_eq
            (continuous_const_mul ξ).continuousAt rfl).continuousWithinAt
        exact ((hβc c u hu).prodMk hcA).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds fun h => hξu (huniq u hu ξ hξ h).symm)
      filter_upwards [(hfin.eventually_all).2 fun ξ hξ =>
        eventually_imp_distrib_left.2 (hne ξ hξ), self_mem_nhdsWithin] with v hv hvΩ
      by_contra hvu
      exact hv (q v) (hqR v hvΩ) hvu (hq v hvΩ)
    obtain ⟨u₀, hu₀⟩ := (hΩ (hκ c)).2
    refine ⟨q u₀, hqR u₀ hu₀, fun u hu => ?_⟩
    have hconst : ∀ v ∈ Ω (κ c), q v = q u₀ := fun v hv =>
      (hΩ (hκ c)).1.induction₂ (fun x y => q x = q y)
        (fun x hx => (hloc x hx).mono fun y hy => hy.symm) (fun x y z _ _ _ => Eq.trans)
        (fun x y _ _ => Eq.symm) hv hu₀
    rw [hq u hu, hconst u hu]
  choose ξ hξ hβA using hrot
  exact ⟨ξ, hξ, hβA⟩

end StableMappingClass.Moduli
