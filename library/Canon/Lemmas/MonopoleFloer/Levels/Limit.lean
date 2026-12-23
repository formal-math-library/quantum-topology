/-
The homology of a complex all of whose parts of bounded level lie in close complexes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Canon.Lemmas.MonopoleFloer.Levels.Close
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# From subcomplexes to the whole complex

Let `K₀` be a complex with bounded levels, and let the complexes `K n` be close to `K₀`, up to any
level for large `n`, with an error that depends on the level only.  If the part of a complex `C`
below any level is a part of `K n` for large `n`, then `C` and `K₀` have the same homology.

## Main results

* `MonopoleFloer.LevelComplex.IsClose.exists_mem_chainsBelow`: boundaries of bounded level.
* `MonopoleFloer.LevelComplex.IsCorrespondence.exists_isHomologyEquiv`: the homology of a complex
  with a large part in a close complex.
* `MonopoleFloer.LevelComplex.exists_isHomologyEquiv`: the homology of the whole complex.
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {C K K₀ : LevelComplex N R} {S : Set ℤ} {k : ℤ}

/-- A cycle is homologous to its image under a composition homotopic to the identity. -/
theorem IsHomotopy.sub_eq_of_mem_cycles {c η : ℝ} {T H} (h : IsHomotopy K S c η T H)
    (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {x} (hx : x ∈ K.cycles k) :
    T x - x = K.differential (H x) := by
  rw [h.sub_eq hk hk' hk'' hx.2, LinearMap.mem_ker.1 hx.1, map_zero, add_zero]

/-- A cycle is a boundary if its image under a homotopy equivalence is one. -/
theorem IsHomotopy.mem_range {c η η' : ℝ} {F G H} (h : IsHomotopy K S c η (F ∘ₗ G) H)
    (hF : IsChainMap K₀ K S c η' F) (hG : IsChainMap K K₀ S c η' G) (hk : k ∈ S) (hk' : k - 1 ∈ S)
    (hk'' : k + 1 ∈ S) {x} (hx : x ∈ K.cycles k) (h0 : G x ∈ LinearMap.range K₀.differential) :
    x ∈ LinearMap.range K.differential := by
  obtain ⟨y, hy, h1⟩ := exists_mem_chains_of_mem_range (hG.mem_chains hk hx.2) h0
  have h2 := h.sub_eq_of_mem_cycles hk hk' hk'' hx
  rw [LinearMap.comp_apply, ← h1, hF.map_differential hk'' (by simpa using hk) hy] at h2
  exact ⟨F y - H x, by rw [map_sub, ← h2, sub_sub_cancel]⟩

/-- Let `K` be close to a complex with levels at most `V`.  Then boundaries in `K` of levels at most
`V` are boundaries of chains of bounded levels. -/
theorem IsClose.exists_mem_chainsBelow {V η : ℝ} (hη : 0 ≤ η) (h : IsClose S (V + 2 * η) η K₀ K)
    (hV : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V) (hk : k ∈ S) (hk' : k - 1 ∈ S)
    (hk'' : k + 1 ∈ S) {x} (hx : x ∈ K.chainsBelow k V) (h0 : x ∈ LinearMap.range K.differential) :
    ∃ y ∈ K.chainsBelow (k + 1) (V + 2 * η), K.differential y = x := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  have hxk := K.chainsBelow_le k V hx
  obtain ⟨y, hy, rfl⟩ := exists_mem_chains_of_mem_range hxk h0
  have hGy := hG.mem_chains hk'' hy
  have hk1 : k + 1 - 1 ∈ S := by simpa using hk
  have hFy := hF.mem_chainsBelow hk'' (by linarith) (hV _ hk'' hGy)
  refine ⟨F (G y) - H' (K.differential y), sub_mem (K.chainsBelow_mono _ (by linarith) hFy)
    (hH'.mem_chainsBelow hk hk'' le_rfl hx), ?_⟩
  have h1 := hH'.sub_eq_of_mem_cycles hk hk' hk'' ⟨K.differential_differential y, hxk⟩
  rw [map_sub, ← h1, ← hF.map_differential hk'' hk1 hGy, ← hG.map_differential hk'' hk1 hy,
    LinearMap.comp_apply, sub_sub_cancel]

section Correspondence

variable {a : ℝ} {J : (C.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)}

theorem IsCorrespondence.mem_chains (hJ : IsCorrespondence C K S a J) (hk : k ∈ S) {x}
    (hx : x ∈ C.chainsBelow k a) : J x ∈ K.chains k :=
  K.chainsBelow_le _ _ (hJ.mem_chainsBelow hk le_rfl hx)

/-- Cycles go to cycles. -/
theorem IsCorrespondence.mem_cycles (hJ : IsCorrespondence C K S a J) (hk : k ∈ S)
    (hk' : k - 1 ∈ S) {x} (hx : x ∈ C.chainsBelow k a) (h : C.differential x = 0) :
    J x ∈ K.cycles k := by
  refine ⟨?_, hJ.mem_chains hk hx⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hJ.map_differential hk hk' hx, h, map_zero]

/-- Cycles of levels at most `a - 1` are images of cycles. -/
theorem IsCorrespondence.exists_eq_of_mem_cycles (hJ : IsCorrespondence C K S a J)
    (hC : ∀ x ∈ C.chainsBelow k a, C.differential x ∈ C.chainsBelow (k - 1) a) (hk : k ∈ S)
    (hk' : k - 1 ∈ S) {b : ℝ} (hb : b ≤ a - 1) {y} (hy : y ∈ K.chainsBelow k b)
    (h : K.differential y = 0) : ∃ x ∈ C.chainsBelow k (b + 1), C.differential x = 0 ∧ J x = y := by
  obtain ⟨x, hx, rfl⟩ := hJ.exists_eq hk hb hy
  have hxa := C.chainsBelow_mono k (show b + 1 ≤ a by linarith) hx
  refine ⟨x, hx, hJ.injOn hk' (hC x hxa) (zero_mem _) ?_, rfl⟩
  rw [hJ.map_differential hk hk' hxa, h, map_zero]

/-- The composition with a chain map commutes with the action on the homology. -/
theorem IsCorrespondence.exists_comp_action_sub (hJ : IsCorrespondence C K S a J) {c η : ℝ} {G}
    (hG : IsChainMap K K₀ S c η G) (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k - 2 ∈ S) {x}
    (hx : x ∈ C.chainsBelow k a) (h : C.differential x = 0) :
    ∃ y ∈ K₀.chains (k - 1),
      (G ∘ₗ J) (C.action x) - K₀.action ((G ∘ₗ J) x) = K₀.differential y := by
  obtain ⟨y, hy, h1⟩ := hJ.map_action hk hk' hk'' hx h
  obtain ⟨y', hy', h2⟩ := hG.map_action hk hk' hk'' (hJ.mem_cycles hk hk' hx h)
  refine ⟨G y + y', add_mem (hG.mem_chains hk' hy) hy', ?_⟩
  rw [map_add, ← h2, ← hG.map_differential hk' (by rwa [sub_sub, one_add_one_eq_two]) hy, ← h1,
    map_sub, sub_add_sub_cancel, LinearMap.comp_apply, LinearMap.comp_apply]

variable {V η : ℝ} (hJ : IsCorrespondence C K S a J) (hη : 0 ≤ η)
  (hcl : IsClose S (V + 2 * η) η K₀ K) (hV : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
  (hC : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b)
  (ha : V + 2 * η + 1 ≤ a)
include hJ hη hcl hV hC ha

/-- Let the part of `C` of levels at most `a` be a part of a complex `K` close to one with levels at
most `V`.  Then a chain of `C` is a boundary if its image in `K` is one, and has a level of at most
`V`. -/
theorem IsCorrespondence.exists_differential_eq (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S)
    {x} (hx : x ∈ C.chainsBelow k a) (hJx : J x ∈ K.chainsBelow k V)
    (h : J x ∈ LinearMap.range K.differential) :
    ∃ y ∈ C.chainsBelow (k + 1) (V + 2 * η + 1), C.differential y = x := by
  obtain ⟨y, hy, hyx⟩ := hcl.exists_mem_chainsBelow hη hV hk hk' hk'' hJx h
  obtain ⟨z, hz, rfl⟩ := hJ.exists_eq hk'' (by linarith) hy
  have hza := C.chainsBelow_mono _ ha hz
  have h1 := hC _ _ z hza
  rw [add_sub_cancel_right] at h1
  refine ⟨z, hz, hJ.injOn hk h1 hx ?_⟩
  rw [hJ.map_differential hk'' (by simpa using hk) hza, hyx]

/-- Let the part of `C` of levels at most `a` be a part of a complex close to `K₀`.  Then `C` has
the homology of `K₀` if its cycles are homologous to cycles of levels at most `a₁`, and boundaries
of bounded levels are boundaries of chains of levels at most `a`. -/
theorem IsCorrespondence.exists_isHomologyEquiv {a₁ : ℝ} (ha₁ : a₁ + 1 ≤ V)
    (hcycle : ∀ k ∈ S, k - 1 ∈ S → k + 1 ∈ S → ∀ x ∈ C.cycles k,
      ∃ y ∈ C.chains (k + 1), x - C.differential y ∈ C.chainsBelow k a₁)
    (hboundary : ∀ k ∈ S, k - 1 ∈ S → k + 1 ∈ S → ∀ x ∈ C.chainsBelow k (V + η + 1),
      x ∈ LinearMap.range C.differential → ∃ y ∈ C.chainsBelow (k + 1) a, C.differential y = x) :
    ∃ T, IsHomologyEquiv C K₀ S a₁ a T := by
  have hb {k : ℤ} := hJ.exists_differential_eq (k := k) hη hcl hV hC ha
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := hcl
  have hk1 {k : ℤ} (hk : k ∈ S) : k + 1 - 1 ∈ S := by simpa using hk
  have hTd {k : ℤ} (hk : k ∈ S) (hk' : k - 1 ∈ S) {x} (hx : x ∈ C.chainsBelow k a) :
      (G ∘ₗ J) (C.differential x) = K₀.differential ((G ∘ₗ J) x) := by
    rw [LinearMap.comp_apply, hJ.map_differential hk hk' hx,
      hG.map_differential hk hk' (hJ.mem_chains hk hx), LinearMap.comp_apply]
  have hT {k : ℤ} (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) {x}
      (hx : x ∈ C.chainsBelow k (V + η + 1)) (h : x ∈ LinearMap.range C.differential) :
      (G ∘ₗ J) x ∈ LinearMap.range K₀.differential := by
    obtain ⟨z, hz, rfl⟩ := hboundary k hk hk' hk'' x hx h
    exact ⟨_, (hTd hk'' (hk1 hk) hz).symm⟩
  refine ⟨G ∘ₗ J, fun {k} hk x hx => hG.mem_chains hk (hJ.mem_chains hk hx), hTd,
    fun {k} hk hk' hk'' x hx h0 => hJ.exists_comp_action_sub hG hk hk' hk'' hx h0,
    fun {k} hk hk' hk'' x hx => hcycle k hk hk' hk'' x hx,
    fun {k} hk hk' hk'' x hx h0 =>
      ⟨fun h => ?_, hT hk hk' hk'' (C.chainsBelow_mono _ (by linarith) hx)⟩,
    fun {k} hk hk' hk'' y hy => ?_⟩
  · -- injectivity
    have hxa : x ∈ C.chainsBelow k a := C.chainsBelow_mono k (by linarith) hx
    obtain ⟨z, hz, h3⟩ := hb hk hk' hk'' hxa (K.chainsBelow_mono _ ha₁
      (hJ.mem_chainsBelow hk (by linarith) hx))
      (hH'.mem_range hF hG hk hk' hk'' (hJ.mem_cycles hk hk' hxa h0) h)
    exact ⟨z, h3⟩
  · -- surjectivity
    obtain ⟨x, hx, hx0, h2⟩ := hJ.exists_eq_of_mem_cycles (hC k a) hk hk' (by linarith)
      (hF.mem_chainsBelow hk (by linarith) (hV k hk hy.2)) (hF.mem_cycles hk hk' hy).1
    obtain ⟨z, hz, h3⟩ := hcycle k hk hk' hk'' x ⟨hx0, C.chainsBelow_le _ _ hx⟩
    have h4 := hT hk hk' hk'' (x := C.differential z) (by
      simpa using sub_mem hx (C.chainsBelow_mono _ (by linarith) h3)) ⟨z, rfl⟩
    refine ⟨_, h3, by rw [map_sub, hx0, C.differential_differential, sub_zero], ?_⟩
    rw [map_sub, sub_right_comm]
    refine sub_mem ⟨H y, ?_⟩ h4
    rw [← hH.sub_eq_of_mem_cycles hk hk' hk'' hy, LinearMap.comp_apply, LinearMap.comp_apply, h2]

end Correspondence

theorem IsHomologyEquiv.mono {a₁ a b : ℝ} {T} (h : IsHomologyEquiv C K S a₁ a T) (hb : b ≤ a) :
    IsHomologyEquiv C K S a₁ b T where
  mem_chains hk _ hx := h.mem_chains hk (C.chainsBelow_mono _ hb hx)
  map_differential hk hk' _ hx := h.map_differential hk hk' (C.chainsBelow_mono _ hb hx)
  map_action hk hk' hk'' _ hx := h.map_action hk hk' hk'' (C.chainsBelow_mono _ hb hx)
  exists_below := h.exists_below
  range_iff := h.range_iff
  exists_sub_eq := h.exists_sub_eq

/-- **From subcomplexes to the whole complex.**  Let the complexes `K n` be close to `K₀`, which has
bounded levels, and let the part of `C` below any level be a part of `K n` for large `n`.  Then `C`
has the homology of `K₀`. -/
theorem exists_isHomologyEquiv {C K₀ : LevelComplex N R} {K : ℕ → LevelComplex N R}
    (hbdd : ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    (hclose : ∀ V : ℝ, ∃ η ≥ 0, ∀ᶠ n in atTop, IsClose S (V + 2 * η) η K₀ (K n))
    (hC : ∀ (k : ℤ) a, ∀ x ∈ C.chainsBelow k a, C.differential x ∈ C.chainsBelow (k - 1) a)
    (hJ : ∀ a, ∀ᶠ n in atTop, ∃ J, IsCorrespondence C (K n) S a J) :
    ∃ a₁, ∀ a, ∃ T, IsHomologyEquiv C K₀ S a₁ a T := by
  obtain ⟨V₀, hV₀⟩ := hbdd
  choose η hη hcl using hclose
  have hV {V : ℝ} (h : V₀ ≤ V) : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V :=
    fun k hk => (hV₀ k hk).trans (K₀.chainsBelow_mono k h)
  set a₁ := V₀ + η V₀ + 1 with ha₁
  have hη₀ := hη V₀
  refine ⟨a₁, fun a => ?_⟩
  set V := a₁ + 1 with hVa
  set V' := V + η V + 2 with hV'
  have hηV := hη V
  have hηV' := hη V'
  obtain ⟨n, hn, J, hJn⟩ :=
    ((hcl V).and (hJ (max a (max (V + 2 * η V + 1) (V' + 2 * η V' + 1))))).exists
  refine (hJn.exists_isHomologyEquiv hηV hn (hV (by linarith)) hC (by simp) le_rfl
    (fun k hk hk' hk'' x hx => ?_) fun k hk hk' hk'' x hx h => ?_).imp fun T hT =>
      hT.mono (le_max_left _ _)
  · -- every class has a cycle of bounded levels
    obtain ⟨b, hxb⟩ := exists_mem_chainsBelow_of_mem_chains hx.2
    have hxb' := C.chainsBelow_mono _ (le_max_left b a₁) hxb
    set b' := max b a₁
    have hb' : a₁ ≤ b' := le_max_right _ _
    have hη' := hη (b' + 1)
    obtain ⟨n, ⟨F, G, H, H', hF, hG, hH, hH'⟩, hn, J, hJ⟩ := ((hcl V₀).and ((hcl (b' + 1)).and
      (hJ (b' + 1 + 2 * η (b' + 1) + 1)))).exists
    have hxJ := C.chainsBelow_mono k (show b' ≤ b' + 1 + 2 * η (b' + 1) + 1 by linarith) hxb'
    have hJx := hJ.mem_chainsBelow hk (by linarith) hxb'
    have h1 := hH'.sub_eq_of_mem_cycles hk hk' hk'' (hJ.mem_cycles hk hk' hxJ hx.1)
    have h2 := hF.mem_chainsBelow hk (by linarith)
      (hV₀ k hk (hG.mem_chains hk ((K n).chainsBelow_le _ _ hJx)))
    obtain ⟨x', hx', h3⟩ := hJ.exists_eq hk (by linarith) h2
    rw [LinearMap.comp_apply, ← h3, ← map_sub] at h1
    obtain ⟨y, hy, h4⟩ := hJ.exists_differential_eq hη' hn (hV (by linarith)) hC le_rfl hk hk' hk''
      (sub_mem (C.chainsBelow_mono _ (by linarith) hx') hxJ)
      (by
        rw [map_sub, h3]
        exact sub_mem ((K n).chainsBelow_mono _ (by linarith) h2) hJx) ⟨_, h1.symm⟩
    refine ⟨-y, neg_mem (C.chainsBelow_le _ _ hy), ?_⟩
    rwa [map_neg, h4, sub_neg_eq_add, add_sub_cancel]
  · -- boundaries of bounded levels are boundaries of chains of bounded levels
    obtain ⟨y, hy, rfl⟩ := exists_mem_chains_of_mem_range (C.chainsBelow_le _ _ hx) h
    obtain ⟨b, hyb⟩ := exists_mem_chainsBelow_of_mem_chains hy
    obtain ⟨n', hn', J', hJ'⟩ := ((hcl V').and (hJ (max (V' + 2 * η V' + 1) b))).exists
    have h1 := hJ'.map_differential hk'' (by simpa using hk)
      (C.chainsBelow_mono _ (le_max_right _ _) hyb)
    have hxV : V + η V + 1 ≤ V' + 2 * η V' + 1 := by linarith
    obtain ⟨z, hz, h2⟩ := hJ'.exists_differential_eq hηV' hn' (hV (by linarith)) hC
      (le_max_left _ _) hk hk' hk'' (C.chainsBelow_mono _ (le_max_of_le_left hxV) hx)
      ((K n').chainsBelow_mono _ (by linarith)
        (hJ'.mem_chainsBelow hk (le_max_of_le_left hxV) hx)) ⟨_, h1.symm⟩
    exact ⟨z, C.chainsBelow_mono _ (by simp) hz, h2⟩

end MonopoleFloer.LevelComplex
