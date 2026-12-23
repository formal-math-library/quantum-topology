/-
The contractions of all clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Supported
import Canon.Lemmas.MonopoleFloer.Levels.ClusterContraction
import Mathlib.Data.Set.Card

/-!
# The contractions of all clusters

The contractions of the clusters of action at most `a` are the parts of a homotopy equivalence. It
leads from the module of the generators, with the part of the differential within the clusters, to a
module with one generator for each cluster and the differential zero. The homotopy and the rest of
the differential have a nilpotent composition, as this lowers the action.

## Main definitions

* `MonopoleFloer.ReducedGenerator A a lab`: the clusters, and the generators of large action.
* `MonopoleFloer.clusterDifferential A a lab δ`: the part of the differential `δ` in the clusters.
* `MonopoleFloer.clusterInclusion A a lab i`, `MonopoleFloer.clusterProjection A a lab p` and
  `MonopoleFloer.clusterHomotopy A a lab h`: the homotopy equivalence.
* `MonopoleFloer.lowerChains R A lab deg b j`: the chains of small action and large inner degrees.

## Main results

* `MonopoleFloer.clusterProjection_comp_inclusion` and
  `MonopoleFloer.clusterInclusion_comp_projection`: the compositions.
* `MonopoleFloer.isNilpotent_clusterHomotopy_mul`: the homotopy and the rest of the differential.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G : Type*} [CommRing R] {A : Λ → ℝ} {a b : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {l : Λ} {δ : Module.End R (G →₀ R)} {i : Λ → G →₀ R} {p : Λ → (G →₀ R) →ₗ[R] R}
  {h : Λ → Module.End R (G →₀ R)}

/-- The generators of the smaller complex: one for each cluster, and those of large action. -/
abbrev ReducedGenerator (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) : Type _ :=
  {l // A l ≤ a} ⊕ {x : G // a < A (lab x)}

section Maps

variable (A a lab)

open Classical in
/-- The part of the differential within the clusters of action at most `a`. -/
def clusterDifferential (δ : Module.End R (G →₀ R)) : Module.End R (G →₀ R) :=
  linearCombination R fun x => if A (lab x) ≤ a then innerPart lab lab δ (single x 1) else 0

open Classical in
/-- The homotopies `h` on the clusters, and zero on the generators of large action. -/
def clusterHomotopy (h : Λ → Module.End R (G →₀ R)) : Module.End R (G →₀ R) :=
  linearCombination R fun x => if A (lab x) ≤ a then h (lab x) (single x 1) else 0

/-- The chains `i` of the clusters, and the generators of large action. -/
def clusterInclusion (i : Λ → G →₀ R) : (ReducedGenerator A a lab →₀ R) →ₗ[R] (G →₀ R) :=
  linearCombination R (Sum.elim (fun l => i l) fun x => single x 1)

open Classical in
/-- The functionals `p` on the clusters, and the identity on the generators of large action. -/
def clusterProjection (p : Λ → (G →₀ R) →ₗ[R] R) :
    (G →₀ R) →ₗ[R] (ReducedGenerator A a lab →₀ R) :=
  linearCombination R fun x =>
    if hx : A (lab x) ≤ a then single (.inl ⟨lab x, hx⟩) (p (lab x) (single x 1))
    else single (.inr ⟨x, not_le.1 hx⟩) 1

end Maps

/-- The differential within a cluster. -/
theorem clusterDifferential_apply (hl : A l ≤ a) {v : G →₀ R}
    (hv : v ∈ supported R R {x | lab x = l}) :
    clusterDifferential A a lab δ v = innerPart lab lab δ v :=
  eqOn_supported (fun x hx => by
    obtain rfl : lab x = l := hx
    rw [clusterDifferential, linearCombination_single, one_smul, if_pos hl]) hv

/-- The homotopy on a cluster. -/
theorem clusterHomotopy_apply (hl : A l ≤ a) {v : G →₀ R}
    (hv : v ∈ supported R R {x | lab x = l}) : clusterHomotopy A a lab h v = h l v :=
  eqOn_supported (fun x hx => by
    obtain rfl : lab x = l := hx
    rw [clusterHomotopy, linearCombination_single, one_smul, if_pos hl]) hv

/-- The projection on a cluster. -/
theorem clusterProjection_apply (hl : A l ≤ a) {v : G →₀ R}
    (hv : v ∈ supported R R {x | lab x = l}) :
    clusterProjection A a lab p v = single (.inl ⟨l, hl⟩) (p l v) :=
  eqOn_supported (f := clusterProjection A a lab p)
    (g := lsingle (Sum.inl ⟨l, hl⟩ : ReducedGenerator A a lab) ∘ₗ p l) (fun x hx => by
    obtain rfl : lab x = l := hx
    rw [clusterProjection, linearCombination_single, one_smul, dif_pos hl]
    rfl) hv

/-- The inner part of a map keeps the clusters. -/
theorem innerPart_single_mem (F : (G →₀ R) →ₗ[R] (G →₀ R)) (x : G) :
    innerPart lab lab F (single x 1) ∈ supported R R {y | lab y = lab x} := fun _ hy =>
  by_contra fun h => mem_support_iff.1 hy (innerPart_single_apply_of_ne h)

theorem clusterDifferential_single_of_lt {x : G} (hx : a < A (lab x)) :
    clusterDifferential A a lab δ (single x 1) = 0 := by
  rw [clusterDifferential, linearCombination_single, one_smul, if_neg hx.not_ge]

theorem clusterHomotopy_single_of_lt {x : G} (hx : a < A (lab x)) :
    clusterHomotopy A a lab h (single x 1) = 0 := by
  rw [clusterHomotopy, linearCombination_single, one_smul, if_neg hx.not_ge]

theorem clusterProjection_single_of_lt {x : G} (hx : a < A (lab x)) :
    clusterProjection A a lab p (single x 1) = single (.inr ⟨x, hx⟩) 1 := by
  rw [clusterProjection, linearCombination_single, one_smul, dif_neg hx.not_ge]

theorem clusterInclusion_inl (l : {l // A l ≤ a}) :
    clusterInclusion A a lab i (single (.inl l) 1) = i l := by
  rw [clusterInclusion, linearCombination_single, one_smul, Sum.elim_inl]

theorem clusterInclusion_inr (x : {x : G // a < A (lab x)}) :
    clusterInclusion A a lab i (single (.inr x) 1) = single x.1 1 := by
  rw [clusterInclusion, linearCombination_single, one_smul, Sum.elim_inr]

section Retract

variable (hc : ∀ l, A l ≤ a → IsClusterContraction lab deg δ l (i l) (p l) (h l))
include hc

/-- The chain of a cluster lies in it. -/
theorem chain_mem (hl : A l ≤ a) : i l ∈ supported R R {x | lab x = l} := fun _ hx =>
  ((hc l hl).chain_apply (mem_support_iff.1 hx)).1

/-- The projection is a left inverse of the inclusion. -/
theorem clusterProjection_comp_inclusion :
    clusterProjection A a lab p ∘ₗ clusterInclusion A a lab i = .id := by
  refine lhom_ext' fun q => LinearMap.ext_ring ?_
  change clusterProjection A a lab p (clusterInclusion A a lab i (single q 1)) = single q 1
  obtain ⟨l, hl⟩ | ⟨x, hx⟩ := q
  · rw [clusterInclusion_inl, clusterProjection_apply hl (chain_mem hc hl),
      (hc l hl).functional_chain]
  · rw [clusterInclusion_inr, clusterProjection_single_of_lt hx]

/-- The inclusion is a chain map. -/
theorem clusterDifferential_comp_inclusion :
    clusterDifferential A a lab δ ∘ₗ clusterInclusion A a lab i = 0 := by
  refine lhom_ext' fun q => LinearMap.ext_ring ?_
  change clusterDifferential A a lab δ (clusterInclusion A a lab i (single q 1)) = 0
  obtain ⟨l, hl⟩ | ⟨x, hx⟩ := q
  · rw [clusterInclusion_inl, clusterDifferential_apply hl (chain_mem hc hl),
      (hc l hl).differential_chain]
  · rw [clusterInclusion_inr, clusterDifferential_single_of_lt hx]

/-- The projection is a chain map. -/
theorem clusterProjection_comp_differential :
    clusterProjection A a lab p ∘ₗ clusterDifferential A a lab δ = 0 := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  change clusterProjection A a lab p (clusterDifferential A a lab δ (single x 1)) = 0
  obtain hx | hx := le_or_gt (A (lab x)) a
  · rw [clusterDifferential_apply hx (single_mem_supported R 1 rfl),
      clusterProjection_apply hx (innerPart_single_mem δ x), (hc _ hx).functional_differential rfl,
      single_zero]
  · rw [clusterDifferential_single_of_lt hx, map_zero]

/-- **The clusters are contractible**: the second composition is homotopic to the identity. -/
theorem clusterInclusion_comp_projection :
    clusterInclusion A a lab i ∘ₗ clusterProjection A a lab p - .id =
      clusterDifferential A a lab δ ∘ₗ clusterHomotopy A a lab h +
        clusterHomotopy A a lab h ∘ₗ clusterDifferential A a lab δ := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  change clusterInclusion A a lab i (clusterProjection A a lab p (single x 1)) - single x 1 =
    clusterDifferential A a lab δ (clusterHomotopy A a lab h (single x 1)) +
      clusterHomotopy A a lab h (clusterDifferential A a lab δ (single x 1))
  obtain hx | hx := le_or_gt (A (lab x)) a
  · have h1 : single x 1 ∈ supported R R {y | lab y = lab x} := single_mem_supported R 1 rfl
    have h2 : h (lab x) (single x 1) ∈ supported R R {y | lab y = lab x} := fun y hy =>
      ((hc _ hx).homotopy_single rfl (mem_support_iff.1 hy)).1
    rw [clusterProjection_apply hx h1, clusterHomotopy_apply hx h1, clusterDifferential_apply hx h2,
      clusterDifferential_apply hx h1, clusterHomotopy_apply hx (innerPart_single_mem δ x),
      ← (hc _ hx).smul_sub rfl, ← mul_one (p (lab x) (single x 1)), ← smul_eq_mul, ← smul_single,
      map_smul, clusterInclusion_inl, smul_eq_mul, mul_one]
  · rw [clusterProjection_single_of_lt hx, clusterInclusion_inr, clusterHomotopy_single_of_lt hx,
      clusterDifferential_single_of_lt hx, map_zero, map_zero, sub_self, add_zero]

end Retract

/-- The square of the differential within the clusters. -/
theorem clusterDifferential_comp_self (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (h0 : δ ∘ₗ δ = 0) : clusterDifferential A a lab δ ∘ₗ clusterDifferential A a lab δ = 0 := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  change clusterDifferential A a lab δ (clusterDifferential A a lab δ (single x 1)) = 0
  obtain hx | hx := le_or_gt (A (lab x)) a
  · rw [clusterDifferential_apply hx (single_mem_supported R 1 rfl),
      clusterDifferential_apply hx (innerPart_single_mem δ x), ← hδ.innerPart_comp_apply hδ hx, h0]
    refine Finsupp.ext fun y => ?_
    obtain h | h := eq_or_ne (lab y) (lab x)
    · exact innerPart_single_apply h
    · exact innerPart_single_apply_of_ne h
  · rw [clusterDifferential_single_of_lt hx, map_zero]

/-- The chains of action at most `b` and of inner degree at least `j`. -/
def lowerChains (R : Type*) [CommRing R] (A : Λ → ℝ) (lab : G → Λ) (deg : G → ℤ) (b : ℝ) (j : ℤ) :
    Submodule R (G →₀ R) :=
  supported R R {x | A (lab x) ≤ b ∧ j ≤ deg x}

/-- Chains of bounded action have a least inner degree. -/
theorem exists_mem_lowerChains {v : G →₀ R} (hv : v ∈ supported R R {x | A (lab x) ≤ b}) :
    ∃ j, v ∈ lowerChains R A lab deg b j := by
  obtain ⟨j, hj⟩ := (v.support.image deg).bddBelow
  exact ⟨j, fun x hx => ⟨hv hx, hj (Finset.mem_image_of_mem _ hx)⟩⟩

/-- Maps of clusters do not raise the action, and they change the inner degrees by at least a
constant. -/
theorem IsClusterMap.map_mem_lowerChains {G' : Type*} {lab' : G' → Λ} {deg' : G' → ℤ} {e j : ℤ}
    {F : (G →₀ R) →ₗ[R] (G' →₀ R)} (hF : IsClusterMap A a lab deg lab' deg' e F) (hb : b ≤ a)
    {v : G →₀ R} (hv : v ∈ lowerChains R A lab deg b j) :
    F v ∈ lowerChains R A lab' deg' b (j + e) := by
  refine map_mem_supported (fun x hx y hy => ?_) hv
  have h1 := hx.2
  obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := hF x (hx.1.trans hb) y (mem_support_iff.1 hy)
  · exact ⟨(congrArg A h2).trans_le hx.1, by omega⟩
  · exact ⟨h2.le.trans hx.1, by omega⟩

/-- The rest of the differential lowers the action, and the inner degrees do not fall. -/
theorem sub_clusterDifferential_single (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {x : G}
    (hx : A (lab x) ≤ a) : (δ - clusterDifferential A a lab δ) (single x 1) ∈
      supported R R {y | A (lab y) < A (lab x) ∧ deg x ≤ deg y} := by
  intro y hy
  have hy := mem_support_iff.1 hy
  rw [LinearMap.sub_apply, clusterDifferential_apply hx (single_mem_supported R 1 rfl),
    sub_apply] at hy
  have h1 : lab y ≠ lab x := fun h => hy (sub_eq_zero.2 (innerPart_single_apply h).symm)
  rw [innerPart_single_apply_of_ne h1, sub_zero] at hy
  obtain ⟨h2, h3⟩ := (hδ x hx y hy).resolve_left fun h => h1 h.1
  exact ⟨h2, by omega⟩

section Homotopy

variable (hc : ∀ l, A l ≤ a → IsClusterContraction lab deg δ l (i l) (p l) (h l))
include hc

/-- The homotopy raises the inner degrees by one. -/
theorem clusterHomotopy_single {x : G} (hx : A (lab x) ≤ a) :
    clusterHomotopy A a lab h (single x 1) ∈
      supported R R {y | lab y = lab x ∧ deg y = deg x + 1} := by
  rw [clusterHomotopy_apply hx (single_mem_supported R 1 rfl)]
  exact fun y hy => (hc _ hx).homotopy_single rfl (mem_support_iff.1 hy)

/-- The projection vanishes in positive inner degrees. -/
theorem clusterProjection_eq_zero (hb : b ≤ a) {v : G →₀ R}
    (hv : v ∈ lowerChains R A lab deg b 1) : clusterProjection A a lab p v = 0 := by
  refine eqOn_supported (g := 0) (fun x hx => ?_) hv
  rw [clusterProjection_apply (hx.1.trans hb) (single_mem_supported R 1 rfl), LinearMap.zero_apply,
    single_eq_zero]
  by_contra h
  have h1 := ((hc _ (hx.1.trans hb)).functional_single h).2
  have h2 := hx.2
  omega

/-- The coefficients of the projection at the clusters. -/
theorem clusterProjection_apply_inl (v : G →₀ R) (l : {l // A l ≤ a}) :
    clusterProjection A a lab p v (.inl l) = p l v := by
  suffices lapply (Sum.inl l) ∘ₗ clusterProjection A a lab p = p l from congr($this v)
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  change clusterProjection A a lab p (single x 1) (.inl l) = p l (single x 1)
  obtain hx | hx := le_or_gt (A (lab x)) a
  · rw [clusterProjection_apply hx (single_mem_supported R 1 rfl)]
    obtain h1 | h1 := eq_or_ne (lab x) l
    · obtain rfl : l = ⟨lab x, hx⟩ := Subtype.ext h1.symm
      exact single_eq_same
    · rw [single_eq_of_ne fun h2 => h1 (congrArg Subtype.val (Sum.inl_injective h2)).symm]
      exact (by_contra fun h2 => h1 ((hc l l.2).functional_single (Ne.symm h2)).1)
  · rw [clusterProjection_single_of_lt hx, single_eq_of_ne Sum.inl_ne_inr]
    exact (by_contra fun h2 => hx.not_ge
      (((hc l l.2).functional_single (Ne.symm h2)).1 ▸ l.2))

/-- The values of the homotopy have small action. -/
theorem clusterHomotopy_mem (v : G →₀ R) :
    clusterHomotopy A a lab h v ∈ supported R R {y | A (lab y) ≤ a} := by
  refine map_mem_supported (s := Set.univ) (fun x _ => ?_) (by simp)
  obtain hx | hx := le_or_gt (A (lab x)) a
  · exact supported_mono (fun y hy => (congrArg A hy.1).trans_le hx) (clusterHomotopy_single hc hx)
  · rw [clusterHomotopy_single_of_lt hx]
    exact zero_mem _

variable (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
include hδ

/-- The homotopy after the rest of the differential lowers the action. -/
theorem clusterHomotopy_sub_single {x : G} (hx : A (lab x) ≤ a) :
    clusterHomotopy A a lab h ((δ - clusterDifferential A a lab δ) (single x 1)) ∈
      supported R R {y | A (lab y) < A (lab x) ∧ deg x < deg y} := by
  refine map_mem_supported (fun y hy => ?_) (sub_clusterDifferential_single hδ hx)
  refine supported_mono ?_ (clusterHomotopy_single hc (hy.1.le.trans hx))
  rintro z ⟨hz, hz'⟩
  exact ⟨(congrArg A hz).trans_lt hy.1, hz' ▸ Int.lt_add_one_of_le hy.2⟩

/-- **The homotopy after the rest of the differential is nilpotent**, as there are finitely many
clusters. -/
theorem isNilpotent_clusterHomotopy_mul (hA : {l | A l ≤ a}.Finite) :
    IsNilpotent (clusterHomotopy A a lab h * (δ - clusterDifferential A a lab δ)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = clusterHomotopy A a lab h * (δ - clusterDifferential A a lab δ) :=
    ⟨_, rfl⟩
  have h1 (n : ℕ) : ∀ v ∈ supported R R {x | A (lab x) ≤ a ∧ {l | A l < A (lab x)}.ncard < n},
      (N ^ n) v = 0 := by
    induction n with
    | zero =>
      intro v hv
      simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ, Module.End.mul_apply]
      refine ih _ (map_mem_supported (fun x hx => ?_) hv)
      rw [hN]
      refine supported_mono ?_ (clusterHomotopy_sub_single hc hδ hx.1)
      rintro y ⟨hy, -⟩
      refine ⟨hy.le.trans hx.1, lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hx.2)⟩
      exact Set.ncard_lt_ncard ⟨fun l hl => lt_trans hl hy, fun h => lt_irrefl (A (lab y)) (h hy)⟩
        (hA.subset fun l hl => (le_of_lt hl).trans hx.1)
  rw [← hN]
  refine ⟨{l | A l ≤ a}.ncard + 1 + 1, LinearMap.ext fun v => ?_⟩
  rw [pow_succ, Module.End.mul_apply, LinearMap.zero_apply]
  refine h1 _ _ ?_
  rw [hN]
  refine supported_mono ?_ (clusterHomotopy_mem hc ((δ - clusterDifferential A a lab δ) v))
  exact fun x hx => ⟨hx, Nat.lt_succ_of_le
    (Set.ncard_le_ncard (Set.ofPred_subset_ofPred.2 fun l hl => hl.le.trans hx) hA)⟩

variable {j : ℤ}

omit hc in
/-- The rest of the differential on chains of small action. -/
theorem sub_clusterDifferential_mem (hb : b ≤ a) {v : G →₀ R}
    (hv : v ∈ lowerChains R A lab deg b j) :
    (δ - clusterDifferential A a lab δ) v ∈ lowerChains R A lab deg b j := by
  refine map_mem_supported (fun x hx => ?_) hv
  refine supported_mono ?_ (sub_clusterDifferential_single hδ (hx.1.trans hb))
  exact fun y hy => ⟨hy.1.le.trans hx.1, hx.2.trans hy.2⟩

omit hδ in
/-- The homotopy on chains of small action. -/
theorem clusterHomotopy_mem_lowerChains (hb : b ≤ a) {v : G →₀ R}
    (hv : v ∈ lowerChains R A lab deg b j) :
    clusterHomotopy A a lab h v ∈ lowerChains R A lab deg b (j + 1) := by
  refine map_mem_supported (fun x hx => ?_) hv
  refine supported_mono ?_ (clusterHomotopy_single hc (hx.1.trans hb))
  rintro y ⟨hy, hy'⟩
  exact ⟨(congrArg A hy).trans_le hx.1, hy' ▸ by simpa using hx.2⟩

end Homotopy

end MonopoleFloer
