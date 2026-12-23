import Canon.Lemmas.Topology.NumerableBundle
import Canon.Lemmas.Topology.PartitionOfUnityRefinement
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# Equivariant maps from principal bundles into contractible spaces

Let `p : E → M` be a principal `G`-bundle whose base has a partition of unity subordinate to a
trivialising cover, for instance a paracompact normal base, and let `Y` be a contractible space
with a continuous action of `G`.  Then there is a continuous equivariant map `E → Y`, and any two
such maps are joined by a homotopy that is equivariant at every time.

The map is glued from local pieces.  Over a trivialising open set with group coordinate `τ`, the
equivariant maps into `Y` are the maps `e ↦ τ e • u (p e)` for arbitrary `u`; so a contraction of
`Y` to a point `y₀` deforms every equivariant map defined there to the map `e ↦ τ e • y₀`.  The
partition of unity is first refined to a countable one, for which the bundle is still trivial
over the sets of the cover (`PartitionOfUnity.exists_seq_refinement`).  Then one goes through the
trivialising sets in turn and deforms the map built so far towards the local map of the current
set, by an amount governed by the share of its weight in the sum of the weights met so far.  A
further weight, a function of a parameter, keeps a map given in advance where that weight is `1`;
with the unit interval as parameter space this gives the homotopy.

## Main results

* `IsPrincipalBundle.exists_continuousMap_prod_smul_of_weights`: the gluing, for a sequence of
  weights and group coordinates on a space with an action.
* `IsPrincipalBundle.exists_continuousMap_smul_of_partitionOfUnity`,
  `IsPrincipalBundle.exists_homotopy_smul_of_partitionOfUnity`: the equivariant map and the
  equivariant homotopy between two such maps, for a bundle with a family of local trivialisations
  and a subordinate partition of unity.
* `IsPrincipalBundle.exists_continuousMap_smul`, `IsPrincipalBundle.exists_homotopy_smul`: the
  equivariant map and homotopy over a paracompact normal base.
-/

open Set Topology Function

namespace IsPrincipalBundle

/-- Gluing of local equivariant maps into a contractible space `Y`.  On a space `E` with an
action of `G` let `w n` be invariant continuous weights, locally finite and not all zero at any
point, each supported in an invariant open set `U n` that carries a continuous map `τ n` to `G`
commuting with left translation.  Let `lam` be a continuous function with values in `[0, 1]` on a
parameter space `T`, and `fA` a map that is continuous and equivariant where `lam` does not
vanish.  Then there is a continuous map `E × T → Y`, equivariant in the first variable, that
agrees with `fA` where `lam` is `1`. -/
theorem exists_continuousMap_prod_smul_of_weights {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E : Type*} [TopologicalSpace E] [MulAction G E] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [ContractibleSpace Y] {T : Type*}
    [TopologicalSpace T] (U : ℕ → Set E) (τ : ℕ → E → G) (w : ℕ → E → ℝ) (lam : T → ℝ)
    (fA : E × T → Y) (hU : ∀ n, IsOpen (U n)) (hτ : ∀ n, ContinuousOn (τ n) (U n))
    (hτg : ∀ n, ∀ e ∈ U n, ∀ g : G, g • e ∈ U n ∧ τ n (g • e) = g * τ n e)
    (hw : ∀ n, Continuous (w n)) (hw0 : ∀ n e, 0 ≤ w n e)
    (hwg : ∀ n (g : G) e, w n (g • e) = w n e) (hwU : ∀ n, tsupport (w n) ⊆ U n)
    (hfin : ∀ e, ∃ V ∈ 𝓝 e, ∃ N, ∀ n, N ≤ n → ∀ e' ∈ V, w n e' = 0)
    (hpos : ∀ e, ∃ n, w n e ≠ 0) (hlam : Continuous lam) (hlam0 : ∀ t, 0 ≤ lam t)
    (hlam1 : ∀ t, lam t ≤ 1) (hfA : ContinuousOn fA {x | lam x.2 ≠ 0})
    (hfAg : ∀ (g : G) e t, lam t ≠ 0 → fA (g • e, t) = g • fA (e, t)) :
    ∃ Φ : C(E × T, Y), (∀ (g : G) e t, Φ (g • e, t) = g • Φ (e, t)) ∧
      ∀ e t, lam t = 1 → Φ (e, t) = fA (e, t) := by
  classical
  obtain ⟨y₀, ⟨Hom⟩⟩ := (contractible_iff_id_nullhomotopic Y).1 inferInstance
  -- the contraction, run at double speed: `D y r` is `y` at `r = 0` and `y₀` from `r = 1 / 2` on
  obtain ⟨D, hD, hD0, hD1⟩ : ∃ D : Y → ℝ → Y, (Continuous fun q : Y × ℝ => D q.1 q.2) ∧
      (∀ y, D y 0 = y) ∧ ∀ y r, 1 / 2 ≤ r → D y r = y₀ := by
    refine ⟨fun y r => Hom (projIcc (0 : ℝ) 1 zero_le_one (2 * r), y), ?_, fun y => ?_,
      fun y r hr => ?_⟩
    · exact Hom.continuous.comp
        ((continuous_projIcc.comp (continuous_const.mul continuous_snd)).prodMk continuous_fst)
    · have h0 : projIcc (0 : ℝ) 1 zero_le_one (2 * 0) = (0 : unitInterval) := by
        rw [mul_zero]
        exact projIcc_left (h := (zero_le_one : (0 : ℝ) ≤ 1))
      change Hom (projIcc (0 : ℝ) 1 zero_le_one (2 * 0), y) = y
      rw [h0, Hom.apply_zero]
      rfl
    · have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * r) = (1 : unitInterval) :=
        projIcc_of_right_le _ (by linarith)
      change Hom (projIcc (0 : ℝ) 1 zero_le_one (2 * r), y) = y₀
      rw [h1, Hom.apply_one]
      rfl
  -- the sums of the weights met up to stage `n`
  obtain ⟨S, hS0, hSs⟩ : ∃ S : ℕ → E × T → ℝ, (∀ e t, S 0 (e, t) = lam t) ∧
      ∀ n e t, S (n + 1) (e, t) = S n (e, t) + (1 - lam t) * w n e :=
    ⟨fun n => Nat.rec (fun x => lam x.2) (fun n Sn x => Sn x + (1 - lam x.2) * w n x.1) n,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  -- the maps built up to stage `n`
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → E × T → Y, (∀ x, F 0 x = fA x) ∧
      ∀ n e t, F (n + 1) (e, t) = if e ∈ U n then
        τ n e • D ((τ n e)⁻¹ • F n (e, t)) ((1 - lam t) * w n e / S (n + 1) (e, t))
        else F n (e, t) :=
    ⟨fun n => Nat.rec fA (fun n Fn x => if x.1 ∈ U n then
        τ n x.1 • D ((τ n x.1)⁻¹ • Fn x) ((1 - lam x.2) * w n x.1 / S (n + 1) x) else Fn x) n,
      fun _ => rfl, fun _ _ _ => rfl⟩
  have hW0 : ∀ n e t, 0 ≤ (1 - lam t) * w n e := fun n e t =>
    mul_nonneg (sub_nonneg.2 (hlam1 t)) (hw0 n e)
  have hWc : ∀ n, Continuous fun x : E × T => (1 - lam x.2) * w n x.1 := fun n =>
    (continuous_const.sub (hlam.comp continuous_snd)).mul ((hw n).comp continuous_fst)
  have hSnn : ∀ n e t, 0 ≤ S n (e, t) := by
    intro n
    induction n with
    | zero =>
      intro e t
      rw [hS0]
      exact hlam0 t
    | succ n ih =>
      intro e t
      rw [hSs]
      exact add_nonneg (ih e t) (hW0 n e t)
  have hSmono : ∀ n e t, S n (e, t) ≤ S (n + 1) (e, t) := fun n e t => by
    rw [hSs]
    linarith [hW0 n e t]
  have hSle : ∀ e t m k, m ≤ k → S m (e, t) ≤ S k (e, t) := by
    intro e t m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hSmono k e t)
  have hSc : ∀ n, Continuous (S n) := by
    intro n
    induction n with
    | zero => exact (hlam.comp continuous_snd).congr fun x => (hS0 x.1 x.2).symm
    | succ n ih => exact (ih.add (hWc n)).congr fun x => (hSs n x.1 x.2).symm
  have hSg : ∀ n (g : G) e t, S n (g • e, t) = S n (e, t) := by
    intro n
    induction n with
    | zero =>
      intro g e t
      rw [hS0, hS0]
    | succ n ih =>
      intro g e t
      rw [hSs, hSs, ih, hwg]
  have hSopen : ∀ n, IsOpen {x : E × T | S n x ≠ 0} := fun n =>
    isOpen_ne_fun (hSc n) continuous_const
  -- a vanishing weight leaves the map unchanged
  have hstab : ∀ n e t, (1 - lam t) * w n e = 0 → F (n + 1) (e, t) = F n (e, t) := by
    intro n e t h0
    rw [hFs]
    split_ifs with hx
    · rw [h0, zero_div, hD0, smul_inv_smul]
    · rfl
  have hwout : ∀ n e, e ∉ U n → w n e = 0 := fun n e he => by
    by_contra h
    exact he (hwU n (subset_tsupport _ h))
  -- the map of stage `n` is continuous where the sum of the weights does not vanish
  have hFc : ∀ n, ContinuousOn (F n) {x | S n x ≠ 0} := by
    intro n
    induction n with
    | zero =>
      refine (hfA.congr fun x _ => hF0 x).mono fun x hx => ?_
      have hx' : S 0 (x.1, x.2) ≠ 0 := hx
      rwa [hS0] at hx'
    | succ n ih =>
      rintro ⟨e₀, t₀⟩ hx₀
      have hx₀' : S (n + 1) (e₀, t₀) ≠ 0 := hx₀
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hSn : S n (e₀, t₀) = 0
      · -- the new weight dominates: the map is the local one
        have hOc : IsOpen {x : E × T | S (n + 1) x < 2 * ((1 - lam x.2) * w n x.1)} :=
          isOpen_lt (hSc _) (continuous_const.mul (hWc n))
        have hmem : (e₀, t₀) ∈ {x : E × T | S (n + 1) x < 2 * ((1 - lam x.2) * w n x.1)} := by
          have h1 : 0 < S (n + 1) (e₀, t₀) := lt_of_le_of_ne (hSnn _ _ _) (Ne.symm hx₀')
          have h2 : S (n + 1) (e₀, t₀) = (1 - lam t₀) * w n e₀ := by rw [hSs, hSn, zero_add]
          change S (n + 1) (e₀, t₀) < 2 * ((1 - lam t₀) * w n e₀)
          linarith
        have hsub : ∀ x ∈ {x : E × T | S (n + 1) x < 2 * ((1 - lam x.2) * w n x.1)},
            x.1 ∈ U n ∧ F (n + 1) x = τ n x.1 • y₀ := by
          rintro ⟨e, t⟩ hx
          have hx' : S (n + 1) (e, t) < 2 * ((1 - lam t) * w n e) := hx
          have hWpos : 0 < (1 - lam t) * w n e := by linarith [hSnn (n + 1) e t]
          have hwne : w n e ≠ 0 := fun h => by
            rw [h, mul_zero] at hWpos
            exact lt_irrefl _ hWpos
          have heU : e ∈ U n := hwU n (subset_tsupport _ hwne)
          have hSpos : 0 < S (n + 1) (e, t) := by
            rw [hSs]
            linarith [hSnn n e t]
          refine ⟨heU, ?_⟩
          rw [hFs, if_pos heU, hD1]
          rw [le_div_iff₀ hSpos]
          linarith
        have hcont : ContinuousOn (fun x : E × T => τ n x.1 • y₀)
            {x : E × T | S (n + 1) x < 2 * ((1 - lam x.2) * w n x.1)} :=
          ((hτ n).comp continuous_fst.continuousOn fun x hx => (hsub x hx).1).smul
            continuousOn_const
        exact (hcont.congr fun x hx => (hsub x hx).2).continuousAt (hOc.mem_nhds hmem)
      · by_cases heU : e₀ ∈ U n
        · -- inside the trivialising set: the deformation formula
          have hOa : IsOpen ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∈ U n}) :=
            (hSopen n).inter ((hU n).preimage continuous_fst)
          have hτc : ContinuousOn (fun x : E × T => τ n x.1)
              ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∈ U n}) :=
            (hτ n).comp continuous_fst.continuousOn fun x hx => hx.2
          have hFn : ContinuousOn (F n) ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∈ U n}) :=
            ih.mono inter_subset_left
          have hr : ContinuousOn (fun x : E × T => (1 - lam x.2) * w n x.1 / S (n + 1) x)
              ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∈ U n}) := by
            refine (hWc n).continuousOn.div (hSc _).continuousOn ?_
            rintro ⟨e, t⟩ hx
            have h1 : 0 < S n (e, t) := lt_of_le_of_ne (hSnn _ _ _) (Ne.symm hx.1)
            exact (lt_of_lt_of_le h1 (hSmono n e t)).ne'
          have hform : ContinuousOn (fun x : E × T => τ n x.1 •
              D ((τ n x.1)⁻¹ • F n x) ((1 - lam x.2) * w n x.1 / S (n + 1) x))
              ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∈ U n}) :=
            hτc.smul (hD.comp_continuousOn ((hτc.inv.smul hFn).prodMk hr))
          refine (hform.congr ?_).continuousAt (hOa.mem_nhds ⟨hSn, heU⟩)
          rintro ⟨e, t⟩ hx
          have hx2 : e ∈ U n := hx.2
          rw [hFs, if_pos hx2]
        · -- away from the support of the new weight: nothing changes
          have hOb : IsOpen ({x : E × T | S n x ≠ 0} ∩ {x | x.1 ∉ tsupport (w n)}) :=
            (hSopen n).inter ((isClosed_tsupport _).isOpen_compl.preimage continuous_fst)
          have hmem : (e₀, t₀) ∈ {x : E × T | S n x ≠ 0} ∩ {x | x.1 ∉ tsupport (w n)} :=
            ⟨hSn, fun h => heU (hwU n h)⟩
          have heq : ∀ x ∈ {x : E × T | S n x ≠ 0} ∩ {x | x.1 ∉ tsupport (w n)},
              F (n + 1) x = F n x := by
            rintro ⟨e, t⟩ hx
            have hx2 : e ∉ tsupport (w n) := hx.2
            refine hstab n e t ?_
            rw [image_eq_zero_of_notMem_tsupport hx2, mul_zero]
          exact ((ih.mono inter_subset_left).congr heq).continuousAt (hOb.mem_nhds hmem)
  -- the map of stage `n` is equivariant where the sum of the weights does not vanish
  have hFg : ∀ n e t, S n (e, t) ≠ 0 → ∀ g : G, F n (g • e, t) = g • F n (e, t) := by
    intro n
    induction n with
    | zero =>
      intro e t hx g
      rw [hS0] at hx
      rw [hF0, hF0]
      exact hfAg g e t hx
    | succ n ih =>
      intro e t hx g
      by_cases heU : e ∈ U n
      · obtain ⟨hgU, hτeq⟩ := hτg n e heU g
        rw [hFs n (g • e) t, hFs n e t, if_pos hgU, if_pos heU, hτeq, hSg, hwg]
        by_cases hSn : S n (e, t) = 0
        · have hr : (1 - lam t) * w n e / S (n + 1) (e, t) = 1 := by
            have h2 : S (n + 1) (e, t) = (1 - lam t) * w n e := by rw [hSs, hSn, zero_add]
            rw [← h2]
            exact div_self hx
          rw [hr, hD1 _ _ (by norm_num), hD1 _ _ (by norm_num), mul_smul]
        · rw [ih e t hSn g, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
      · have hgU : g • e ∉ U n := fun h => heU (by
          have h2 := (hτg n (g • e) h g⁻¹).1
          rwa [inv_smul_smul] at h2)
        rw [hFs n (g • e) t, hFs n e t, if_neg hgU, if_neg heU]
        have hSn : S n (e, t) ≠ 0 := by
          have h2 : S (n + 1) (e, t) = S n (e, t) := by
            rw [hSs, hwout n e heU, mul_zero, add_zero]
          rwa [h2] at hx
        exact ih e t hSn g
  -- where `lam` is `1` every stage is the given map
  have hFA : ∀ n e t, lam t = 1 → F n (e, t) = fA (e, t) := by
    intro n e t h1
    induction n with
    | zero => exact hF0 _
    | succ n ih => rw [hstab n e t (by rw [h1, sub_self, zero_mul]), ih]
  -- the stages are eventually constant at each point
  have hconst : ∀ e t m, (∀ k, m ≤ k → w k e = 0) → ∀ n, m ≤ n → F n (e, t) = F m (e, t) := by
    intro e t m hm n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => rw [hstab n e t (by rw [hm n hmn, mul_zero]), ih]
  have hbound : ∀ e, ∃ m, ∀ k, m ≤ k → w k e = 0 := fun e => by
    obtain ⟨V, hV, N, hN⟩ := hfin e
    exact ⟨N, fun k hk => hN k hk e (mem_of_mem_nhds hV)⟩
  choose N hN using hbound
  have hΦeq : ∀ e t m, (∀ k, m ≤ k → w k e = 0) → F (N e) (e, t) = F m (e, t) := by
    intro e t m hm
    rw [← hconst e t m hm (max m (N e)) (le_max_left _ _),
      ← hconst e t (N e) (hN e) (max m (N e)) (le_max_right _ _)]
  have hSpos : ∀ e t, ∃ m, ∀ k, m ≤ k → S k (e, t) ≠ 0 := by
    intro e t
    by_cases h1 : lam t = 1
    · refine ⟨0, fun k _ => ?_⟩
      have h2 : 0 < S 0 (e, t) := by
        rw [hS0, h1]
        exact one_pos
      exact (lt_of_lt_of_le h2 (hSle e t 0 k (Nat.zero_le _))).ne'
    · obtain ⟨n, hn⟩ := hpos e
      refine ⟨n + 1, fun k hk => ?_⟩
      have h2 : 0 < (1 - lam t) * w n e :=
        mul_pos (sub_pos.2 (lt_of_le_of_ne (hlam1 t) h1)) (lt_of_le_of_ne (hw0 n e) (Ne.symm hn))
      have h3 : 0 < S (n + 1) (e, t) := by
        rw [hSs]
        linarith [hSnn n e t]
      exact (lt_of_lt_of_le h3 (hSle e t _ k hk)).ne'
  refine ⟨⟨fun x => F (N x.1) x, ?_⟩, fun g e t => ?_, fun e t h1 => hFA _ e t h1⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨e₀, t₀⟩
    obtain ⟨V, hV, N₀, hN₀⟩ := hfin e₀
    obtain ⟨m, hm⟩ := hSpos e₀ t₀
    have h1 : {x : E × T | S (max N₀ m) x ≠ 0} ∈ 𝓝 (e₀, t₀) :=
      (hSopen _).mem_nhds (hm _ (le_max_right _ _))
    have h2 : Prod.fst ⁻¹' V ∈ 𝓝 (e₀, t₀) := continuous_fst.continuousAt hV
    have hev : F (max N₀ m) =ᶠ[𝓝 (e₀, t₀)] fun x => F (N x.1) x := by
      filter_upwards [h2] with x hx
      exact (hΦeq x.1 x.2 _ fun k hk => hN₀ k ((le_max_left _ _).trans hk) x.1 hx).symm
    exact ((hFc _).continuousAt h1).congr hev
  · obtain ⟨m, hm⟩ := hSpos e t
    have hb : ∀ k, max (N e) m ≤ k → w k e = 0 := fun k hk =>
      hN e k ((le_max_left _ _).trans hk)
    have hbg : ∀ k, max (N e) m ≤ k → w k (g • e) = 0 := fun k hk => by
      rw [hwg]
      exact hb k hk
    change F (N (g • e)) (g • e, t) = g • F (N e) (e, t)
    rw [hΦeq (g • e) t _ hbg, hΦeq e t _ hb]
    exact hFg _ e t (hm _ (le_max_right _ _)) g

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E M : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] {p : E → M}

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [ContractibleSpace Y]

/-- Let `p : E → M` be a principal bundle with a family `c` of local trivialisations and a
partition of unity `ρ` on the base subordinate to their base sets, and let `Y` be a contractible
space with a continuous action of the group.  Let `lam` be a continuous function with values in
`[0, 1]` on a parameter space `T`, and `fA : E × T → Y` a map that is continuous and equivariant
where `lam` does not vanish.  Then there is a continuous map `E × T → Y`, equivariant in the first
variable, that agrees with `fA` where `lam` is `1`. -/
theorem exists_continuousMap_prod_smul_of_partitionOfUnity (h : IsPrincipalBundle G p)
    {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → Bundle.Trivialization G p)
    (hc : ∀ i, tsupport (ρ i) ⊆ (c i).baseSet ∧ ∀ e ∈ (c i).source, ∀ g : G,
      g • e ∈ (c i).source ∧ c i (g • e) = ((c i e).1, (c i e).2 * g⁻¹))
    {T : Type*} [TopologicalSpace T] (lam : T → ℝ) (fA : E × T → Y) (hlam : Continuous lam)
    (hlam0 : ∀ t, 0 ≤ lam t) (hlam1 : ∀ t, lam t ≤ 1) (hfA : ContinuousOn fA {x | lam x.2 ≠ 0})
    (hfAg : ∀ (g : G) e t, lam t ≠ 0 → fA (g • e, t) = g • fA (e, t)) :
    ∃ Φ : C(E × T, Y), (∀ (g : G) e t, Φ (g • e, t) = g • Φ (e, t)) ∧
      ∀ e t, lam t = 1 → Φ (e, t) = fA (e, t) := by
  have hpc : Continuous p := h.continuous
  obtain ⟨r, W, j, hr0, hrpos, hrfin, hW, hrW, hj⟩ := ρ.exists_seq_refinement
  have hsrc : ∀ n e, p e ∈ W n → e ∈ (c (j n (p e))).source := fun n e he => by
    rw [(c _).mem_source]
    exact (hc _).1 (subset_tsupport _ (hj n _ he).1)
  refine exists_continuousMap_prod_smul_of_weights (fun n => p ⁻¹' W n)
    (fun n e => (c (j n (p e)) e).2⁻¹) (fun n e => r n (p e)) lam fA
    (fun n => (hW n).preimage hpc) ?_ ?_
    (fun n => (r n).continuous.comp hpc) (fun n e => hr0 n (p e))
    (fun n g e => by rw [h.map_smul]) ?_ ?_ ?_ hlam hlam0 hlam1 hfA hfAg
  · intro n e he
    refine ContinuousAt.continuousWithinAt ?_
    have hev : ∀ᶠ e' in 𝓝 e, (c (j n (p e)) e').2⁻¹ = (c (j n (p e')) e').2⁻¹ := by
      filter_upwards [hpc.continuousAt.eventually (hj n _ he).2] with e' he'
      rw [he']
    exact (((c _).continuousOn_toFun.snd.inv).continuousAt
      ((c _).open_source.mem_nhds (hsrc n e he))).congr hev
  · intro n e he g
    have hpe : p (g • e) = p e := h.map_smul g e
    have he' : p (g • e) ∈ W n := by
      rw [hpe]
      exact he
    refine ⟨he', ?_⟩
    rw [hpe, ((hc _).2 e (hsrc n e he) g).2, mul_inv_rev, inv_inv]
  · intro n e he
    exact hrW n (tsupport_comp_subset_preimage (r n) hpc he)
  · intro e
    obtain ⟨V, hV, N, hN⟩ := hrfin (p e)
    exact ⟨p ⁻¹' V, hpc.continuousAt hV, N, fun n hn e' he' => hN n hn (p e') he'⟩
  · intro e
    exact hrpos (p e)

/-- A principal bundle with a family of local trivialisations and a partition of unity on the
base subordinate to their base sets has a continuous equivariant map to every contractible space
with a continuous action of the group. -/
theorem exists_continuousMap_smul_of_partitionOfUnity (h : IsPrincipalBundle G p)
    {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → Bundle.Trivialization G p)
    (hc : ∀ i, tsupport (ρ i) ⊆ (c i).baseSet ∧ ∀ e ∈ (c i).source, ∀ g : G,
      g • e ∈ (c i).source ∧ c i (g • e) = ((c i e).1, (c i e).2 * g⁻¹)) :
    ∃ f : C(E, Y), ∀ (g : G) (e : E), f (g • e) = g • f e := by
  obtain ⟨y₀⟩ := (inferInstance : PathConnectedSpace Y).nonempty
  obtain ⟨Φ, hΦ, -⟩ := h.exists_continuousMap_prod_smul_of_partitionOfUnity ρ c hc
    (T := PUnit.{1}) (fun _ => 0) (fun _ => y₀) continuous_const (fun _ => le_rfl)
    (fun _ => zero_le_one) continuousOn_const (fun _ _ _ h0 => absurd rfl h0)
  exact ⟨Φ.comp ⟨fun e => (e, PUnit.unit), by fun_prop⟩, fun g e => hΦ g e PUnit.unit⟩

/-- Two continuous equivariant maps from the total space of a principal bundle with a family of
local trivialisations and a partition of unity on the base subordinate to their base sets, to a
contractible space with a continuous action of the group, are joined by a homotopy that is
equivariant at every time. -/
theorem exists_homotopy_smul_of_partitionOfUnity (h : IsPrincipalBundle G p)
    {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → Bundle.Trivialization G p)
    (hc : ∀ i, tsupport (ρ i) ⊆ (c i).baseSet ∧ ∀ e ∈ (c i).source, ∀ g : G,
      g • e ∈ (c i).source ∧ c i (g • e) = ((c i e).1, (c i e).2 * g⁻¹))
    (f₀ f₁ : C(E, Y)) (h₀ : ∀ (g : G) (e : E), f₀ (g • e) = g • f₀ e)
    (h₁ : ∀ (g : G) (e : E), f₁ (g • e) = g • f₁ e) :
    ∃ F : C(E × unitInterval, Y), (∀ e : E, F (e, 0) = f₀ e) ∧ (∀ e : E, F (e, 1) = f₁ e) ∧
      ∀ (g : G) (e : E) (t : unitInterval), F (g • e, t) = g • F (e, t) := by
  classical
  have hfA : ContinuousOn (fun x : E × unitInterval => if (x.2 : ℝ) < 1 / 2 then f₀ x.1 else f₁ x.1)
      {x | |2 * (x.2 : ℝ) - 1| ≠ 0} := by
    rintro ⟨e, t⟩ hx
    have hx' : |2 * (t : ℝ) - 1| ≠ 0 := hx
    have ht : (t : ℝ) ≠ 1 / 2 := fun h2 => hx' (by rw [h2]; norm_num)
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hO : IsOpen {x : E × unitInterval | (x.2 : ℝ) < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ((f₀.continuous.comp continuous_fst).continuousOn.congr
        fun x hx => if_pos hx).continuousAt (hO.mem_nhds hlt)
    · have hO : IsOpen {x : E × unitInterval | 1 / 2 < (x.2 : ℝ)} :=
        isOpen_lt continuous_const (by fun_prop)
      exact ((f₁.continuous.comp continuous_fst).continuousOn.congr
        fun x hx => if_neg (not_lt.2 (le_of_lt hx))).continuousAt (hO.mem_nhds hgt)
  obtain ⟨Φ, hΦ, hΦA⟩ := h.exists_continuousMap_prod_smul_of_partitionOfUnity ρ c hc
    (T := unitInterval) (fun t => |2 * (t : ℝ) - 1|)
    (fun x => if (x.2 : ℝ) < 1 / 2 then f₀ x.1 else f₁ x.1)
    (by fun_prop) (fun t => abs_nonneg _)
    (fun t => abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) hfA (fun g e t _ => by
      change (if (t : ℝ) < 1 / 2 then f₀ (g • e) else f₁ (g • e)) =
        g • (if (t : ℝ) < 1 / 2 then f₀ e else f₁ e)
      split_ifs
      · exact h₀ g e
      · exact h₁ g e)
  refine ⟨Φ, fun e => ?_, fun e => ?_, hΦ⟩
  · rw [hΦA e 0 (by norm_num)]
    exact if_pos (by norm_num)
  · rw [hΦA e 1 (by norm_num)]
    exact if_neg (by norm_num)

/-- A principal bundle over a paracompact normal base has a continuous equivariant map to every
contractible space with a continuous action of the group. -/
theorem exists_continuousMap_smul [NormalSpace M] [ParacompactSpace M]
    (h : IsPrincipalBundle G p) : ∃ f : C(E, Y), ∀ (g : G) (e : E), f (g • e) = g • f e := by
  obtain ⟨ρ, c, hc⟩ := h.exists_partitionOfUnity_trivialization
  exact h.exists_continuousMap_smul_of_partitionOfUnity ρ c hc

/-- Two continuous equivariant maps from the total space of a principal bundle over a paracompact
normal base to a contractible space with a continuous action of the group are joined by a
homotopy that is equivariant at every time. -/
theorem exists_homotopy_smul [NormalSpace M] [ParacompactSpace M] (h : IsPrincipalBundle G p)
    (f₀ f₁ : C(E, Y)) (h₀ : ∀ (g : G) (e : E), f₀ (g • e) = g • f₀ e)
    (h₁ : ∀ (g : G) (e : E), f₁ (g • e) = g • f₁ e) :
    ∃ F : C(E × unitInterval, Y), (∀ e : E, F (e, 0) = f₀ e) ∧ (∀ e : E, F (e, 1) = f₁ e) ∧
      ∀ (g : G) (e : E) (t : unitInterval), F (g • e, t) = g • F (e, t) := by
  obtain ⟨ρ, c, hc⟩ := h.exists_partitionOfUnity_trivialization
  exact h.exists_homotopy_smul_of_partitionOfUnity ρ c hc f₀ f₁ h₀ h₁

end IsPrincipalBundle
