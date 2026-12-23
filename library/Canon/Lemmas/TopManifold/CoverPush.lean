/-
Pushing a covering space of a compact manifold with boundary into its interior.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Collar pushes on covering spaces

A compact manifold with boundary is pushed into its interior along a collar, keeping a given
compact set of interior points fixed.  The push lifts to every covering space, where it commutes
with the deck maps and retracts the space into the points over the interior.

## Main results

* `TopManifold.exists_push_fixing`: a push which fixes a compact set of interior points.
* `TopManifold.exists_push_covering`: its lift to a covering space.
* `TopManifold.simplyConnectedSpace_preimage_compl_boundary`,
  `TopManifold.simplyConnectedSpace_of_preimage_compl_boundary`: a covering space is simply
  connected exactly when its part over the interior is.
* `TopManifold.sigmaCompactSpace_preimage_compl_boundary`: that part is σ-compact if the
  covering space is.
-/

open Set Topology
open scoped unitInterval ContinuousMap

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {E : Type*} [TopologicalSpace E] {p : E → X}

/-- A compact manifold is pushed into its interior by injective maps which keep interior points
inside the interior and fix a given compact set of them. -/
theorem exists_push_fixing (hX : IsTopologicalManifold n X) {K : Set X} (hK : IsCompact K)
    (hKb : Disjoint K (boundary n X)) :
    ∃ G : C(X × I, X), (∀ x, G (x, 0) = x) ∧ (∀ x, G (x, 1) ∉ boundary n X) ∧
      (∀ x ∉ boundary n X, ∀ s, G (x, s) ∉ boundary n X) ∧
      (∀ s, Function.Injective fun x => G (x, s)) ∧ ∀ x ∈ K, ∀ s, G (x, s) = x := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  -- the heights of the fixed points in the collar stay away from zero
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ p, k p ∈ K → a ≤ p.2 := by
    have hS : IsCompact ((fun p : boundary n X × I => (p.2 : ℝ)) '' (k ⁻¹' K)) :=
      (hk.isCompact_preimage hK).image (by fun_prop)
    have h0 : (0 : ℝ) ∉ (fun p : boundary n X × I => (p.2 : ℝ)) '' (k ⁻¹' K) := by
      rintro ⟨⟨q, r⟩, hqr, hr⟩
      obtain rfl : r = 0 := Subtype.ext hr
      rw [mem_preimage, hk0] at hqr
      exact disjoint_left.1 hKb hqr q.2
    obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0
    refine ⟨min a 1, lt_min ha one_pos, min_le_right _ _, fun p hp => ?_⟩
    refine (min_le_left _ _).trans (not_lt.1 fun hlt => hball ?_ (mem_image_of_mem _ hp))
    rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg p.2.2.1]
  let φ : C(I × I, I) := ⟨fun p => ⟨max (p.1 : ℝ) (p.1 + (a - p.1) * (p.2 / 2)),
    le_max_of_le_left p.1.2.1,
    max_le p.1.2.2 (by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2])⟩, by fun_prop⟩
  have hφfix : ∀ r s : I, a ≤ r → φ (r, s) = r := fun r s h =>
    Subtype.ext (max_eq_left (by nlinarith [s.2.1]))
  have hφmono : ∀ (s : I) {r r' : I}, r < r' → φ (r, s) < φ (r', s) := fun s r r' h => by
    have h' : (r : ℝ) < r' := h
    refine max_lt (h'.trans_le (le_max_left _ _)) (lt_max_of_lt_right ?_)
    show (r : ℝ) + (a - r) * (s / 2) < r' + (a - r') * (s / 2)
    nlinarith [s.2.1, s.2.2]
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop φ fun s => hφfix 1 s ha1
  have hbd : ∀ w, w ∈ boundary n X → w ∈ range k := fun w hw => ⟨(⟨w, hw⟩, 0), hk0 _⟩
  refine ⟨G, fun x => ?_, fun x hx => ?_, fun x hx s hs => ?_, fun s x y hxy => ?_,
    fun x hx s => ?_⟩
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk]
      exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [φ]))
    · exact hGout x hxr 0
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk] at hx
      have h : max (r : ℝ) (r + (a - r) * ((1 : ℝ) / 2)) = 0 :=
        congrArg Subtype.val (hkY _ _ hx)
      linarith [le_max_right (r : ℝ) (r + (a - r) * ((1 : ℝ) / 2)), r.2.1]
    · rw [hGout x hxr 1] at hx
      exact hxr (hbd x hx)
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk] at hs
      have h : max (r : ℝ) (r + (a - r) * ((s : ℝ) / 2)) = 0 :=
        congrArg Subtype.val (hkY _ _ hs)
      obtain rfl : r = 0 := Subtype.ext (le_antisymm ((le_max_left _ _).trans h.le) r.2.1)
      exact hx (by rw [hk0]; exact q.2)
    · rw [hGout x hxr s] at hs
      exact hxr (hbd x hs)
  · dsimp only at hxy
    by_cases hxr : x ∈ range k <;> by_cases hyr : y ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      obtain ⟨⟨q', r'⟩, rfl⟩ := hyr
      rw [hGk, hGk] at hxy
      obtain ⟨rfl, h⟩ := Prod.mk.inj (hk.injective hxy)
      have hr : StrictMono fun r => φ (r, s) := fun r r' => hφmono s
      rw [hr.injective h]
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk, hGout y hyr] at hxy
      exact absurd (hxy ▸ mem_range_self _) hyr
    · obtain ⟨⟨q, r⟩, rfl⟩ := hyr
      rw [hGk, hGout x hxr] at hxy
      exact absurd (hxy ▸ mem_range_self _) hxr
    · rwa [hGout x hxr, hGout y hyr] at hxy
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk, hφfix r s (ha (q, r) hx)]
    · exact hGout x hxr s

/-- A push lifts to every covering space, over which it is injective at each time and commutes
with the maps over the base. -/
theorem exists_push_covering (hX : IsTopologicalManifold n X) (hp : IsCoveringMap p)
    {K : Set X} (hK : IsCompact K) (hKb : Disjoint K (boundary n X)) :
    ∃ H : C(E × I, E), (∀ e, H (e, 0) = e) ∧ (∀ e, p (H (e, 1)) ∉ boundary n X) ∧
      (∀ e, p e ∉ boundary n X → ∀ t, p (H (e, t)) ∉ boundary n X) ∧
      (∀ t, Function.Injective fun e => H (e, t)) ∧ (∀ e, p e ∈ K → ∀ t, H (e, t) = e) ∧
      (∃ L, IsCompact L ∧ L ⊆ (boundary n X)ᶜ ∧ ∀ e, p (H (e, 1)) ∈ L) ∧
      ∀ g : C(E, E), p ∘ g = p → ∀ e t, H (g e, t) = g (H (e, t)) := by
  obtain ⟨G, hG0, hG1, hG, hGinj, hGK⟩ := exists_push_fixing hX hK hKb
  let F : C(I × E, X) := G.comp ⟨fun q => (p q.2, q.1),
    (hp.continuous.comp continuous_snd).prodMk continuous_fst⟩
  let L := hp.liftHomotopy F (ContinuousMap.id E) fun e => hG0 (p e)
  let H : C(E × I, E) := L.comp ⟨Prod.swap, continuous_swap⟩
  have hH0 : ∀ e, H (e, 0) = e :=
    hp.liftHomotopy_zero F (ContinuousMap.id E) fun e => hG0 (p e)
  have hpH : ∀ e t, p (H (e, t)) = G (p e, t) := fun e t =>
    congrFun (hp.liftHomotopy_lifts F (ContinuousMap.id E) fun e => hG0 (p e)) (t, e)
  -- lifts of one track that agree at one time agree at time zero
  have huniq : ∀ (f f' : I → E), Continuous f → Continuous f' → p ∘ f = p ∘ f' →
      ∀ t, f t = f' t → f = f' := fun f f' hf hf' h t ht => hp.eq_of_comp_eq hf hf' h t ht
  refine ⟨H, hH0, fun e => hpH e 1 ▸ hG1 _, fun e he t => hpH e t ▸ hG _ he t,
    fun t e e' h => ?_, fun e he t => ?_, ⟨range fun x => G (x, 1), isCompact_range (by fun_prop),
    range_subset_iff.2 hG1, fun e => ⟨p e, (hpH e 1).symm⟩⟩, fun g hg e t => ?_⟩
  · dsimp only at h
    have hpe : p e = p e' := hGinj t (show G (p e, t) = G (p e', t) by rw [← hpH, ← hpH, h])
    have := congrFun (huniq (fun s => H (e, s)) (fun s => H (e', s)) (by fun_prop) (by fun_prop)
      (funext fun s => show p (H (e, s)) = p (H (e', s)) by rw [hpH, hpH, hpe]) t h) 0
    simpa [hH0] using this
  · exact congrFun (huniq (fun s => H (e, s)) (fun _ => e) (by fun_prop) continuous_const
      (funext fun s => show p (H (e, s)) = p e by rw [hpH, hGK _ he]) 0 (hH0 e)) t
  · exact congrFun (huniq (fun s => H (g e, s)) (fun s => g (H (e, s))) (by fun_prop) (by fun_prop)
      (funext fun s => show p (H (g e, s)) = p (g (H (e, s))) by
        rw [show p (g (H (e, s))) = p (H (e, s)) from congrFun hg _, hpH, hpH,
          show p (g e) = p e from congrFun hg e]) 0 (by simp only [hH0])) t

/-- A covering space of a compact manifold is homotopy equivalent to its part over the
interior. -/
theorem nonempty_homotopyEquiv_preimage_compl_boundary (hX : IsTopologicalManifold n X)
    (hp : IsCoveringMap p) : Nonempty (↥(p ⁻¹' (boundary n X)ᶜ) ≃ₕ E) := by
  obtain ⟨H, hH0, hH1, hH, -⟩ := exists_push_covering hX hp isCompact_empty (empty_disjoint _)
  let r : C(E, ↥(p ⁻¹' (boundary n X)ᶜ)) := ⟨fun e => ⟨H (e, 1), hH1 e⟩, by fun_prop⟩
  exact ⟨{
    toFun := ⟨Subtype.val, continuous_subtype_val⟩
    invFun := r
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => ⟨H (q.2.1, q.1), hH _ q.2.2 q.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun e => Subtype.ext (hH0 e.1)
      map_one_left := fun e => rfl }⟩
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => H (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := hH0
      map_one_left := fun e => rfl }⟩ }⟩

/-- The part over the interior of a simply connected covering space of a compact manifold is
simply connected. -/
theorem simplyConnectedSpace_preimage_compl_boundary [SimplyConnectedSpace E]
    (hX : IsTopologicalManifold n X) (hp : IsCoveringMap p) :
    SimplyConnectedSpace ↥(p ⁻¹' (boundary n X)ᶜ) :=
  (nonempty_homotopyEquiv_preimage_compl_boundary hX hp).some.simplyConnectedSpace

/-- A covering space of a compact manifold is simply connected if its part over the interior
is. -/
theorem simplyConnectedSpace_of_preimage_compl_boundary (hX : IsTopologicalManifold n X)
    (hp : IsCoveringMap p) (h : SimplyConnectedSpace ↥(p ⁻¹' (boundary n X)ᶜ)) :
    SimplyConnectedSpace E :=
  (nonempty_homotopyEquiv_preimage_compl_boundary hX hp).some.symm.simplyConnectedSpace

/-- The part over the interior of a σ-compact covering space of a compact manifold is
σ-compact. -/
theorem sigmaCompactSpace_preimage_compl_boundary [SigmaCompactSpace E]
    (hX : IsTopologicalManifold n X) (hp : IsCoveringMap p) :
    SigmaCompactSpace ↥(p ⁻¹' (boundary n X)ᶜ) := by
  have := hX.t2Space
  have := hX.secondCountableTopology
  have hU : IsOpen (boundary n X)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isOpen_compl
  have := hU.locallyCompactSpace
  choose H hH using fun m : ℕ => exists_push_covering hX hp
    ((isCompact_compactCovering ↥(boundary n X)ᶜ m).image continuous_subtype_val)
    (disjoint_left.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2))
  let r : ℕ → E → ↥(p ⁻¹' (boundary n X)ᶜ) := fun m e => ⟨H m (e, 1), (hH m).2.1 e⟩
  rw [← isSigmaCompact_univ_iff, show (univ : Set ↥(p ⁻¹' (boundary n X)ᶜ)) = ⋃ m, range (r m) from
    (iUnion_eq_univ_iff.2 fun e => ?_).symm]
  · exact isSigmaCompact_iUnion _ fun m => isSigmaCompact_range
      (((H m).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  · obtain ⟨m, hm⟩ := exists_mem_compactCovering (⟨p e.1, e.2⟩ : ↥(boundary n X)ᶜ)
    exact ⟨m, e.1, Subtype.ext ((hH m).2.2.2.2.1 e.1 ⟨_, hm, rfl⟩ 1)⟩

end TopManifold
