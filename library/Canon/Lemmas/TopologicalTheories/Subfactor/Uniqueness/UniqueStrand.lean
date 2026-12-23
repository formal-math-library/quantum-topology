import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Strands

/-!
# Vertices reached by one path

The projection of a vertex that only one path from the base reaches at a level absorbs the level
up to scalars, and so does every projection of a vertex above it absorb the projection of the
vertex before it on the path.

## Main definitions

* `FarTopology.Subfactor.HasUniqueStrand`: only one path reaches the vertex at the level.

## Main results

* `FarTopology.Subfactor.HasUniqueStrand.succ`: one level up along the only edge.
* `FarTopology.Subfactor.HasUniqueStrand.mul_proj`: the absorption.
* `FarTopology.Subfactor.HasUniqueStrand.proj_mul_proj_succ`: the projections along the path.
* `FarTopology.Subfactor.exists_eq_smul_of_absorb`: partial isometries onto such a projection.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ} {G : GradedShape} (F : RowFrame L i G)

/-- All strands to the vertex at the level are one. -/
def HasUniqueStrand (b : G.V) (j : ℕ) : Prop :=
  G.At b j ∧ ∀ s t, IsStrand F F b j s → IsStrand F F b j t → s = t

variable {F}

/-- Only the empty path reaches the base at the level zero. -/
theorem hasUniqueStrand_base : HasUniqueStrand F G.base 0 :=
  ⟨GradedShape.at_base, fun s t hs ht => by cases hs; cases ht; rfl⟩

/-- One level up along the only edge into a vertex. -/
theorem HasUniqueStrand.succ {a b : G.V} {j : ℕ} (h : HasUniqueStrand F a j) (hab : G.adj a b)
    (honly : ∀ c, G.At c j → G.adj c b → c = a) : HasUniqueStrand F b (j + 1) := by
  refine ⟨h.1.succ hab, fun s t hs ht => ?_⟩
  cases hs with
  | step hu hcb =>
    cases ht with
    | step hv hdb =>
      obtain rfl := honly _ hu.at_level hcb
      obtain rfl := honly _ hv.at_level hdb
      rw [h.2 _ _ hu hv]

/-- **The projection absorbs the level up to scalars.** -/
theorem HasUniqueStrand.mul_proj {b : G.V} {j : ℕ} (h : HasUniqueStrand F b j) {x : 𝔄}
    (hx : x ∈ L.alg i (i + j)) : ∃ c : ℂ, x * F.proj b j = c • F.proj b j := by
  set P := F.proj b j
  have hP : P ∈ L.alg i (i + j) := F.proj_mem b j h.1
  by_cases hex : ∃ s, IsStrand F F b j s
  swap
  · have h0 : ∀ z ∈ pairSpan F F j, z.1 * P = 0 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
        have hab : a ≠ b := fun e => hex ⟨t, e ▸ ht⟩
        have ht1 : t.1 * F.proj a j = t.1 := congrArg Prod.fst ht.mul_proj
        have h1 : star t.1 * P = 0 := by
          rw [← ht1, star_mul, F.star_proj ht.at_level]
          exact F.ortho a b j hab ht.at_level h.1 _ (star_mem ht.mem.1)
        change s.1 * star t.1 * P = 0
        rw [mul_assoc, h1, mul_zero]
      | zero => simp
      | add u v _ _ hu hv => simp [add_mul, hu, hv]
      | smul c u _ hu => simp [hu]
    obtain ⟨z, hz, rfl⟩ := exists_fst_pairSpan (F := F) (F' := F) hx
    exact ⟨0, by rw [h0 z hz, zero_smul]⟩
  obtain ⟨s₀, hs₀⟩ := hex
  have key : ∀ z ∈ pairSpan F F j, ∃ c : ℂ, z.1 * P = c • s₀.1 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
      have ht1 : t.1 * F.proj a j = t.1 := congrArg Prod.fst ht.mul_proj
      have hs1 : s.1 * F.proj a j = s.1 := congrArg Prod.fst hs.mul_proj
      change ∃ c : ℂ, s.1 * star t.1 * P = c • s₀.1
      rw [mul_assoc, ← ht1, star_mul, F.star_proj ht.at_level]
      rcases eq_or_ne a b with rfl | hab
      · obtain rfl := h.2 s s₀ hs hs₀
        obtain ⟨c, hc⟩ := F.sandwich a j ht.at_level _ (star_mem ht.mem.1)
        exact ⟨c, by rw [show F.proj a j * star t.1 * P = c • F.proj a j from hc, mul_smul_comm,
          hs1]⟩
      · exact ⟨0, by rw [show F.proj a j * star t.1 * P = 0 from
          F.ortho a b j hab ht.at_level h.1 _ (star_mem ht.mem.1), mul_zero, zero_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨c', hc'⟩ := hv
      exact ⟨c + c', by rw [Prod.fst_add, add_mul, hc, hc', add_smul]⟩
    | smul r u _ hu =>
      obtain ⟨c, hc⟩ := hu
      exact ⟨r * c, by rw [Prod.smul_fst, smul_mul_assoc, hc, smul_smul]⟩
  obtain ⟨K, hK⟩ := key 1 (one_mem_pairSpan j)
  rw [Prod.fst_one, one_mul] at hK
  obtain ⟨z, hz, rfl⟩ := exists_fst_pairSpan (F := F) (F' := F) hx
  obtain ⟨c, hc⟩ := key z hz
  refine ⟨c / K, ?_⟩
  have hK0 : K ≠ 0 := fun h0 => F.tr_proj_ne_zero h.1 (by
    rw [show F.proj b j = 0 by rw [show F.proj b j = K • s₀.1 from hK, h0, zero_smul], map_zero])
  rw [hc, hK, smul_smul, div_mul_cancel₀ c hK0]

/-- The projection of a vertex lies below that of the vertex before it. -/
theorem HasUniqueStrand.proj_mul_proj_succ {a b : G.V} {j : ℕ} (h : HasUniqueStrand F a j)
    (hab : G.adj a b) (honly : ∀ c, G.At c j → G.adj c b → c = a) :
    F.proj a j * F.proj b (j + 1) = F.proj b (j + 1) := by
  have hb := h.succ hab honly
  obtain ⟨c, hc⟩ := hb.mul_proj (F.hop_mem a b j hab h.1)
  rw [F.hop_mul_proj hab h.1] at hc
  have hc0 : c ≠ 0 := fun h0 => F.tr_proj_ne_zero hb.1 (by
    rw [← F.star_hop_mul_hop a b j hab h.1, hc, h0, zero_smul, mul_zero, map_zero])
  have h1 := F.proj_mul_hop a b j hab h.1
  rw [hc, mul_smul_comm] at h1
  exact smul_right_injective _ hc0 h1

/-- A partial isometry onto an absorbing projection is a multiple of absolute value one of it. -/
theorem exists_eq_smul_of_absorb {b : G.V} {j : ℕ}
    (h : HasUniqueStrand F b j) {v : 𝔄} (hv : v ∈ L.alg i (i + j))
    (hr : v * F.proj b j = v) (hs : star v * v = F.proj b j) :
    ∃ c : ℂ, (starRingEnd ℂ) c * c = 1 ∧ v = c • F.proj b j := by
  obtain ⟨c, hc⟩ := h.mul_proj hv
  rw [hr] at hc
  refine ⟨c, ?_, hc⟩
  have h1 := congrArg L.tr hs
  rw [hc, star_smul, smul_mul_smul_comm, F.star_proj h.1, F.proj_mul_proj h.1, map_smul,
    smul_eq_mul, Complex.star_def] at h1
  exact mul_right_cancel₀ (F.tr_proj_ne_zero h.1) (h1.trans (one_mul _).symm)

/-- An absorbing projection acts from the left by the same scalar. -/
theorem proj_mul_of_absorb {j : ℕ} {b : G.V}
    (h : HasUniqueStrand F b j) {x : 𝔄} (hx : x ∈ L.alg i (i + j)) {c : ℂ}
    (hc : x * F.proj b j = c • F.proj b j) : F.proj b j * x = c • F.proj b j := by
  obtain ⟨c', hc'⟩ := h.mul_proj (star_mem hx)
  have h1 := congrArg star hc'
  rw [star_mul, star_star, star_smul, F.star_proj h.1] at h1
  have h2 : F.proj b j * x * F.proj b j = c • F.proj b j := by
    rw [mul_assoc, hc, mul_smul_comm, F.proj_mul_proj h.1]
  rwa [h1, smul_mul_assoc, F.proj_mul_proj h.1, ← h1] at h2

/-- A path that is not empty has a last edge. -/
theorem exists_of_strand_succ {j : ℕ} {b : G.V}
    {r : 𝔄 × 𝔄} (hr : IsStrand F F b (j + 1) r) :
    ∃ a r', IsStrand F F a j r' ∧ G.adj a b ∧ r = r' * (F.hop a b j, F.hop a b j) := by
  cases hr with
  | step h hab => exact ⟨_, _, h, hab, rfl⟩

end FarTopology.Subfactor

end
