/-
Squeezable sets: collapsing them and composing the collapses along filtrations.
-/
import Canon.Lemmas.TopologicalFour.NullShrink
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Squeezable sets

A compact subset `E` of a compact metric space is squeezable when, for every open set around it,
every null family of compact sets missing it and every positive bound, a homeomorphism supported
in the open set makes `E` small and keeps small every member of the family that its support
meets.  Repeated squeezing collapses `E`: the limit map has `E` as its only nondegenerate fibre.
So squeezing can be iterated along a filtration each of whose steps becomes star-convex in a
chart once the previous step is collapsed.

* `TopologicalFour.IsSqueezable`: the property.
* `TopologicalFour.isSqueezable_of_subsingleton`, `IsSqueezable.image_homeomorph`: points; invariance under
  homeomorphisms of the space.
* `TopologicalFour.isSqueezable_of_starConvex`: star-convex in a chart.
* `TopologicalFour.IsSqueezable.exists_collapse`: the collapse, a uniform limit of supported
  homeomorphisms.
-/

open Metric Set Filter Topology

namespace TopologicalFour

variable {X : Type*} [MetricSpace X]

/-- The set `E` is squeezable: near it some homeomorphism makes it as small as one likes, the
members of a given null family that are met by the support becoming small too. -/
def IsSqueezable (E : Set X) : Prop :=
  ∀ V : Set X, IsOpen V → E ⊆ V → ∀ ε > (0 : ℝ), ∀ D : Set (Set X), (∀ B ∈ D, IsCompact B) →
    (∀ B ∈ D, Disjoint B E) → (∀ δ > (0 : ℝ), {B ∈ D | δ < diam B}.Finite) →
      ∃ (H : X ≃ₜ X) (S : Set X), IsCompact S ∧ S ⊆ V ∧ (∀ x, x ∉ S → H x = x) ∧
        diam (H '' E) ≤ ε ∧ ∀ B ∈ D, (B ∩ S).Nonempty → diam (H '' B) ≤ ε

/-- A homeomorphism that fixes the points outside a set maps every larger set onto itself. -/
theorem image_eq_of_fixed_outside (h : X ≃ₜ X) {S T : Set X} (hS : ∀ x, x ∉ S → h x = x)
    (hST : S ⊆ T) : h '' T = T := by
  refine (image_subset_iff.2 fun x hx => apply_mem_of_fixed_outside h
    (fun y hy => hS y fun hyS => hy (hST hyS)) hx).antisymm fun x hx => ⟨h.symm x, ?_, by simp⟩
  by_contra hn
  have h1 : x = h.symm x := (h.apply_symm_apply x).symm.trans (hS _ fun hh => hn (hST hh))
  exact hn (h1 ▸ hx)

/-- A set with at most one point is squeezable. -/
theorem isSqueezable_of_subsingleton {E : Set X} (hE : E.Subsingleton) : IsSqueezable E :=
  fun _ _ _ ε hε _ _ _ _ => ⟨Homeomorph.refl X, ∅, isCompact_empty, empty_subset _,
    fun _ _ => rfl, by simp [diam_subsingleton hE, hε.le], fun B _ h => by simp at h⟩

variable [CompactSpace X]

/-- Continuous maps send null families to null families. -/
theorem finite_setOf_image_lt_diam {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Continuous g)
    {D : Set (Set X)} (hnull : ∀ δ > (0 : ℝ), {B ∈ D | δ < diam B}.Finite) {δ : ℝ} (hδ : 0 < δ) :
    {B ∈ image g '' D | δ < diam B}.Finite := by
  obtain ⟨η, hη, hmod⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hg) δ hδ
  refine ((hnull (η / 2) (half_pos hη)).image (image g)).subset ?_
  rintro - ⟨⟨B, hB, rfl⟩, hlt⟩
  refine ⟨B, ⟨hB, lt_of_not_ge fun hle => hlt.not_ge ?_⟩, rfl⟩
  refine diam_le_of_forall_dist_le hδ.le ?_
  rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
  exact (hmod (((dist_le_diam_of_mem (Bornology.IsBounded.all B) hx hy).trans hle).trans_lt
    (half_lt_self hη))).le

/-- The image of a squeezable set under a homeomorphism of the space is squeezable. -/
theorem IsSqueezable.image_homeomorph {E : Set X} (hE : IsSqueezable E) (g : X ≃ₜ X) :
    IsSqueezable (g '' E) := by
  intro V hV hEV ε hε D hDc hDd hDn
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  obtain ⟨H, S, hS, hSV, hfix, hHE, hHB⟩ := hE (g ⁻¹' V) (hV.preimage g.continuous)
    (image_subset_iff.1 hEV) (η / 2) (half_pos hη) (image g.symm '' D)
    (forall_mem_image.2 fun B hB => (hDc B hB).image g.symm.continuous)
    (forall_mem_image.2 fun B hB => by
      rw [disjoint_left]
      rintro - ⟨x, hx, rfl⟩ hxE
      exact disjoint_left.1 (hDd B hB) hx ⟨_, hxE, g.apply_symm_apply x⟩)
    (fun δ hδ => finite_setOf_image_lt_diam g.symm.continuous hDn hδ)
  have hsmall : ∀ A : Set X, diam (H '' A) ≤ η / 2 → diam (g '' (H '' A)) ≤ ε := fun A hA =>
    diam_le_of_forall_dist_le hε.le <| by
      rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
      exact (hmod (((dist_le_diam_of_mem (Bornology.IsBounded.all _) hx hy).trans hA).trans_lt
        (half_lt_self hη))).le
  refine ⟨(g.symm.trans H).trans g, g '' S, hS.image g.continuous, image_subset_iff.2 hSV,
    fun x hx => ?_, ?_, fun B hB hBS => ?_⟩
  · have : g.symm x ∉ S := fun h => hx ⟨_, h, g.apply_symm_apply x⟩
    simp [hfix _ this]
  · have e : ((g.symm.trans H).trans g) '' (g '' E) = g '' (H '' E) := by
      simp only [image_image]; exact image_congr' fun x => by simp
    exact e ▸ hsmall E hHE
  · have e : ((g.symm.trans H).trans g) '' B = g '' (H '' (g.symm '' B)) := by
      simp only [image_image]; exact image_congr' fun x => by simp
    obtain ⟨-, hxB, z, hz, rfl⟩ := hBS
    exact e ▸ hsmall _ (hHB _ (mem_image_of_mem _ hB) ⟨z, ⟨_, hxB, g.symm_apply_apply z⟩, hz⟩)

omit [CompactSpace X] in
/-- A compact set that some chart carries to a star-convex set is squeezable. -/
theorem isSqueezable_of_starConvex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] {E : Set X} (hE : IsCompact E) (e : OpenPartialHomeomorph X F)
    (hEe : E ⊆ e.source) {c : F} (hstar : StarConvex ℝ c (e '' E)) : IsSqueezable E := by
  intro V hV hEV ε hε D hDc hDd hDn
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl X, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl,
      by simp [hε.le], fun B _ h => by simp at h⟩
  set bad := ⋃ B ∈ {B ∈ D | ε < diam B}, B with hbad
  have hbadc : IsClosed bad :=
    (hDn ε hε).isClosed_biUnion fun B hB => (hDc B hB.1).isClosed
  have hEbad : E ⊆ badᶜ := fun x hx h => by
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hDd B hB.1) hxB hx
  obtain ⟨H, S, hS, hSV, hfix, hHE, hHB⟩ := exists_homeomorph_squeeze hE hne e hEe hstar hDc
    (fun B hB _ => hDd B hB) hDn (hV.inter hbadc.isOpen_compl) (subset_inter hEV hEbad) hε
  refine ⟨H, S, hS, hSV.trans inter_subset_left, hfix, hHE, fun B hB hBS => ?_⟩
  have hBE : B ≠ E := fun h => by
    obtain ⟨x, hx⟩ := hne
    exact disjoint_left.1 (hDd B hB) (h ▸ hx) hx
  rcases hHB B hB hBE with hid | hsmall
  · obtain ⟨x, hxB, hxS⟩ := hBS
    rw [(EqOn.image_eq (f₂ := id) hid).trans (image_id B)]
    exact not_lt.1 fun hlt => (hSV hxS).2 (mem_iUnion₂.2 ⟨B, ⟨hB, hlt⟩, hxB⟩)
  · exact hsmall

/-- A squeezable set can be collapsed: a surjection that is fixed outside a small compact set, has
`E` as its only nondegenerate fibre, keeps small the members of a null family that meet the
compact set and is a uniform limit of homeomorphisms fixed outside that compact set. -/
theorem IsSqueezable.exists_collapse {E : Set X} (hE : IsSqueezable E) (hEc : IsCompact E)
    {V : Set X} (hV : IsOpen V) (hEV : E ⊆ V) {ε : ℝ} (hε : 0 < ε) {D : Set (Set X)}
    (hDc : ∀ B ∈ D, IsCompact B) (hDd : ∀ B ∈ D, Disjoint B E)
    (hDn : ∀ δ > (0 : ℝ), {B ∈ D | δ < diam B}.Finite) :
    ∃ (κ : X → X) (S : Set X), IsCompact S ∧ S ⊆ V ∧ Continuous κ ∧ Function.Surjective κ ∧
      (∀ x, x ∉ S → κ x = x) ∧ (∀ x ∈ S, κ x ∈ S) ∧ (∀ x ∈ E, ∀ y ∈ E, κ x = κ y) ∧
      (∀ x y, κ x = κ y → x = y ∨ x ∈ E ∧ y ∈ E) ∧
      (∀ B ∈ D, (B ∩ S).Nonempty → diam (κ '' B) ≤ ε) ∧
      ∀ δ > (0 : ℝ), ∃ h : X ≃ₜ X, (∀ x, x ∉ S → h x = x) ∧ ∀ x, dist (h x) (κ x) < δ := by
  classical
  set bad := ⋃ B ∈ {B ∈ D | ε < diam B}, B with hbad
  have hbadc : IsClosed bad :=
    (hDn ε hε).isClosed_biUnion fun B hB => (hDc B hB.1).isClosed
  have hEbad : E ⊆ badᶜ := fun x hx h => by
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hDd B hB.1) hxB hx
  obtain ⟨a, ha, haV⟩ :=
    hEc.exists_cthickening_subset_open (hV.inter hbadc.isOpen_compl) (subset_inter hEV hEbad)
  set τ : ℕ → ℝ := fun n => ε / 2 ^ n with hτ
  set T : ℕ → Set X := fun n => thickening (a / (n + 1)) E with hT
  have hrpos : ∀ n : ℕ, 0 < a / (n + 1) := fun n => by positivity
  have hTanti : ∀ m n, m ≤ n → T n ⊆ T m := fun m n hmn => thickening_mono (by gcongr) E
  -- the squeezing step
  have step : ∀ (n : ℕ) (G : X ≃ₜ X), ∃ (H : X ≃ₜ X) (S : Set X),
      S ⊆ G '' T n ∧ S ⊆ thickening (τ n) (G '' E) ∧ (∀ x, x ∉ S → H x = x) ∧
      diam (H '' (G '' E)) ≤ τ (n + 1) ∧
      ∀ B ∈ D, (G '' B ∩ S).Nonempty → diam (H '' (G '' B)) ≤ τ (n + 1) := by
    intro n G
    obtain ⟨H, S, -, hSV, hfix, hHE, hHB⟩ := hE.image_homeomorph G
      (G '' T n ∩ thickening (τ n) (G '' E))
      ((G.isOpenMap _ isOpen_thickening).inter isOpen_thickening)
      (subset_inter (image_mono (self_subset_thickening (hrpos n) E))
        (self_subset_thickening (by positivity) _))
      (τ (n + 1)) (by positivity) (image G '' D)
      (forall_mem_image.2 fun B hB => (hDc B hB).image G.continuous)
      (forall_mem_image.2 fun B hB =>
        (disjoint_image_iff G.injective).2 (hDd B hB))
      (fun δ hδ => finite_setOf_image_lt_diam G.continuous hDn hδ)
    exact ⟨H, S, hSV.trans inter_subset_left, hSV.trans inter_subset_right, hfix, hHE,
      fun B hB => hHB _ (mem_image_of_mem _ hB)⟩
  choose next supp hsT hsτ hsfix hnE hnB using step
  let G : ℕ → X ≃ₜ X := fun n => Nat.rec (Homeomorph.refl X) (fun m g => g.trans (next m g)) n
  have hG0 : ∀ x, G 0 x = x := fun _ => rfl
  have hGs : ∀ n x, G (n + 1) x = next n (G n) (G n x) := fun _ _ => rfl
  have hGim : ∀ n (A : Set X), G (n + 1) '' A = next n (G n) '' (G n '' A) := fun n A => by
    rw [image_image]; rfl
  have hG0im : ∀ A : Set X, G 0 '' A = A := fun A =>
    (EqOn.image_eq (f₂ := id) fun x _ => hG0 x).trans (image_id A)
  have hstay : ∀ n x, G n x ∉ supp n (G n) → G (n + 1) x = G n x := fun n x h => by
    rw [hGs, hsfix n (G n) _ h]
  -- the nested neighbourhoods
  have hTimg : ∀ m n, m ≤ n → G n '' T m = G m '' T m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [hGim, ← ih]
      exact image_eq_of_fixed_outside _ (hsfix n (G n))
        ((hsT n (G n)).trans (image_mono (hTanti m n hmn)))
  set S := cthickening a E with hSdef
  have hT0 : T 0 ⊆ S := by
    simpa [hT] using thickening_subset_cthickening a E
  have hGout : ∀ n x, x ∉ S → G n x = x := by
    intro n x hx
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstay n x fun h => ?_, ih]
      obtain ⟨y, hy, hxy⟩ := hsT n (G n) h
      exact hx (hT0 (hTanti 0 n n.zero_le ((G n).injective hxy ▸ hy)))
  -- convergence
  have hEτ : ∀ n, diam (G (n + 1) '' E) ≤ τ (n + 1) := fun n => by
    rw [hGim]; exact hnE n (G n)
  set C : ℝ := 2 * (3 * ε + diam E) with hC
  have hdist : ∀ x n, dist (G n x) (G (n + 1) x) ≤ C / 2 / 2 ^ n := by
    intro x n
    by_cases h : G n x ∈ supp n (G n)
    · have hmem : G (n + 1) x ∈ supp n (G n) :=
        hGs n x ▸ apply_mem_of_fixed_outside _ (hsfix n (G n)) h
      obtain ⟨p, hp, hxp⟩ := mem_thickening_iff.1 (hsτ n (G n) h)
      obtain ⟨p', hp', hxp'⟩ := mem_thickening_iff.1 (hsτ n (G n) hmem)
      have hdiam : diam (G n '' E) ≤ (ε + diam E) / 2 ^ n := by
        rcases n with _ | k
        · rw [hG0im]; simp [hε.le]
        · refine (hEτ k).trans ?_
          simp only [hτ]
          gcongr
          exact le_add_of_nonneg_right diam_nonneg
      have h1 := (dist_le_diam_of_mem (Bornology.IsBounded.all _) hp hp').trans hdiam
      have h2 := dist_triangle4 (G n x) p p' (G (n + 1) x)
      rw [dist_comm p' _] at h2
      calc dist (G n x) (G (n + 1) x) ≤ τ n + (ε + diam E) / 2 ^ n + τ n := by linarith
        _ = C / 2 / 2 ^ n := by simp only [hτ, hC]; ring
    · rw [hstay n x h, dist_self]
      have := diam_nonneg (s := E)
      positivity
  choose κ hκ using fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hdist x))
  have happ : ∀ x n, dist (G n x) (κ x) ≤ C / 2 ^ n := fun x n =>
    dist_le_of_le_geometric_two_of_tendsto (hdist x) (hκ x) n
  have hC0 : Tendsto (fun n : ℕ => C / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hunif : ∀ δ > (0 : ℝ), ∃ n, ∀ x, dist (G n x) (κ x) < δ := fun δ hδ =>
    let ⟨n, hn⟩ := (hC0.eventually_lt_const hδ).exists
    ⟨n, fun x => (happ x n).trans_lt hn⟩
  have hcont : Continuous κ := by
    refine TendstoUniformly.continuous (F := fun n => ⇑(G n)) ?_
      (Frequently.of_forall (f := atTop) fun n => (G n).continuous)
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hC0.eventually_lt_const hδ] with n hn x
    exact (dist_comm _ _).trans_lt ((happ x n).trans_lt hn)
  have hsurj : Function.Surjective κ := fun y => by
    have : y ∈ closure (range κ) := Metric.mem_closure_iff.2 fun δ hδ =>
      let ⟨n, hn⟩ := hunif δ hδ
      ⟨κ ((G n).symm y), mem_range_self _, by simpa using hn ((G n).symm y)⟩
    rwa [(isCompact_range hcont).isClosed.closure_eq] at this
  -- outside `E` the sequence is eventually constant
  have hlate : ∀ x, x ∉ E → ∃ N, ∀ n, N ≤ n → G n x = κ x := by
    intro x hx
    rcases E.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, fun n _ => ?_⟩
      have hall : ∀ n, G n x = x := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [hstay n x fun h => ?_, ih]
          obtain ⟨y, hy, -⟩ := hsT n (G n) h
          simp [hT] at hy
      exact (hall n).trans (tendsto_nhds_unique (by simp only [hall]; exact tendsto_const_nhds)
        (hκ x))
    have hpos : 0 < infDist x E :=
      (hEc.isClosed.notMem_iff_infDist_pos hne).1 hx
    obtain ⟨N, hN⟩ := exists_nat_gt (a / infDist x E)
    have hout : ∀ n, N ≤ n → x ∉ T n := by
      intro n hn h
      obtain ⟨p, hp, hxp⟩ := mem_thickening_iff.1 h
      have h1 := (infDist_le_dist_of_mem hp).trans hxp.le
      have h2 : (N : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
      rw [div_lt_iff₀ hpos] at hN
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have hsteady : ∀ n, N ≤ n → G n x = G N x := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        rw [hstay n x fun h => ?_, ih]
        obtain ⟨y, hy, hxy⟩ := hsT n (G n) h
        exact hout n hn ((G n).injective hxy ▸ hy)
    refine ⟨N, fun n hn => (hsteady n hn).trans (tendsto_nhds_unique ?_ (hκ x))⟩
    exact tendsto_atTop_of_eventually_const (i₀ := N) hsteady
  have hκE : ∀ x ∈ E, ∀ y ∈ E, κ x = κ y := fun x hx y hy => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hκ x).dist (hκ y)) hC0 ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ((dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)).trans (hEτ k)).trans ?_
    simp only [hτ, hC]
    gcongr
    linarith [diam_nonneg (s := E)]
  have hsep : ∀ x ∈ E, ∀ y, κ x = κ y → y ∈ E := by
    intro x hx y hxy
    by_contra hy
    obtain ⟨N, hN⟩ := hlate y hy
    -- `κ x` lies in every `G m` image of a closed thickening of `E`
    have hin : ∀ m, κ x ∈ G m '' cthickening (a / (m + 1)) E := fun m => by
      refine (isClosed_cthickening.isCompact.image (G m).continuous).isClosed.mem_of_tendsto
        (hκ x) ?_
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      have h : G n x ∈ G m '' T m :=
        hTimg m n hn ▸ mem_image_of_mem _ (self_subset_thickening (hrpos m) E hx)
      exact image_mono (thickening_subset_cthickening _ _) h
    refine hy (hEc.isClosed.closure_eq ▸ ?_)
    rw [closure_eq_iInter_cthickening' E {r | ∃ m : ℕ, N ≤ m ∧ r = a / (m + 1)}]
    · refine mem_iInter₂.2 ?_
      rintro r ⟨m, hm, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hin m
      rw [hxy, ← hN m hm] at hzy
      exact (G m).injective hzy ▸ hz
    · intro r hr
      obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (a / r))
      have hNm : N ≤ m := by exact_mod_cast (le_max_left (N : ℝ) _).trans hm.le
      have h1 := (le_max_right (N : ℝ) _).trans_lt hm
      refine ⟨a / (m + 1), ⟨m, hNm, rfl⟩, hrpos m, ?_⟩
      rw [div_lt_iff₀ hr] at h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  refine ⟨κ, S, isClosed_cthickening.isCompact, haV.trans inter_subset_left, hcont, hsurj,
    fun x hx => tendsto_nhds_unique (hκ x) ?_, fun x hx => ?_, hκE, fun x y hxy => ?_,
    fun B hB hBS => ?_, fun δ hδ => ?_⟩
  · simp only [hGout _ x hx]
    exact tendsto_const_nhds
  · exact isClosed_cthickening.mem_of_tendsto (hκ x) (Eventually.of_forall fun n =>
      apply_mem_of_fixed_outside (G n) (hGout n) hx)
  · by_cases hx : x ∈ E
    · exact Or.inr ⟨hx, hsep x hx y hxy⟩
    by_cases hy : y ∈ E
    · exact Or.inr ⟨hsep y hy x hxy.symm, hy⟩
    obtain ⟨Nx, hNx⟩ := hlate x hx
    obtain ⟨Ny, hNy⟩ := hlate y hy
    exact Or.inl ((G (max Nx Ny)).injective
      ((hNx _ (le_max_left _ _)).trans (hxy.trans (hNy _ (le_max_right _ _)).symm)))
  · have hsmall : diam B ≤ ε := not_lt.1 fun hlt => by
      obtain ⟨x, hxB, hxS⟩ := hBS
      exact (haV hxS).2 (mem_iUnion₂.2 ⟨B, ⟨hB, hlt⟩, hxB⟩)
    have hall : ∀ n, diam (G n '' B) ≤ ε := fun n => by
      induction n with
      | zero => rwa [hG0im]
      | succ n ih =>
        rw [hGim]
        by_cases h : (G n '' B ∩ supp n (G n)).Nonempty
        · exact (hnB n (G n) B hB h).trans
            (div_le_self hε.le (one_le_pow₀ one_le_two))
        · rwa [(EqOn.image_eq (f₂ := id) fun z hz => hsfix n (G n) z fun hs => h ⟨z, hz, hs⟩).trans
            (image_id _)]
    refine diam_le_of_forall_dist_le hε.le ?_
    rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
    exact le_of_tendsto' ((hκ x).dist (hκ y)) fun n => (dist_le_diam_of_mem
      (Bornology.IsBounded.all _) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans (hall n)
  · obtain ⟨n, hn⟩ := hunif δ hδ
    exact ⟨G n, hGout n, hn⟩

end TopologicalFour
