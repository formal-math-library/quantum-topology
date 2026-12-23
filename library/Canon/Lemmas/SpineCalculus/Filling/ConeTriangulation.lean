/-
Triangulations of cones over finitely many vectors.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Triangulations of a cone

A triangulation of the cone over a finite family of vectors consists of independent subfamilies
spanning the same space whose cones cover it, a point having one system of weights in all of
them. The weights of a point are then a function of the point, two simplices have their apexes on
different sides of a common facet, and a face of the cone inherits a triangulation.

## Main definitions

* `SpineCalculus.Filling.InCone`: membership in the cone.
* `SpineCalculus.Filling.IsConeTriangulation`: triangulations.
* `SpineCalculus.Filling.weightsAt`: the weights of a point.
* `SpineCalculus.Filling.faceTrace`: the simplices cut out on a face.

## Main results

* `SpineCalculus.Filling.IsConeTriangulation.eq_of_same_side`: apexes lie on different sides.
* `SpineCalculus.Filling.IsConeTriangulation.exists_neighbour`: inner facets have neighbours.
* `SpineCalculus.Filling.IsConeTriangulation.trace`: faces inherit triangulations.
-/

noncomputable section

open Finsupp Filter Set
open scoped Topology

namespace SpineCalculus.Filling

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (w : ι → V)

/-- Weights on the set `A`: non-negative and zero outside. -/
structure IsWeights (A : Finset ι) (c : ι →₀ ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ c a
  support_subset : c.support ⊆ A

/-- The point lies in the cone over the vectors of `A`. -/
def InCone (A : Finset ι) (z : V) : Prop :=
  ∃ c, IsWeights A c ∧ linearCombination ℝ w c = z

/-- A triangulation of the cone over the vectors of `A`. -/
structure IsConeTriangulation (A : Finset ι) (T : Finset (Finset ι)) : Prop where
  subset : ∀ s ∈ T, s ⊆ A
  indep : ∀ s ∈ T, LinearIndepOn ℝ w (s : Set ι)
  span_eq : ∀ s ∈ T, Submodule.span ℝ (w '' s) = Submodule.span ℝ (w '' A)
  cover : ∀ z, InCone w A z → ∃ s ∈ T, InCone w s z
  unique : ∀ s ∈ T, ∀ s' ∈ T, ∀ c c', IsWeights s c → IsWeights s' c' →
    linearCombination ℝ w c = linearCombination ℝ w c' → c = c'

open Classical in
/-- The weights of a point in a triangulation, zero outside its cone. -/
def weightsAt (T : Finset (Finset ι)) (z : V) : ι →₀ ℝ :=
  if h : ∃ c, (∃ s ∈ T, IsWeights s c) ∧ linearCombination ℝ w c = z then h.choose else 0

variable {w} {A B : Finset ι} {c c' : ι →₀ ℝ} {z u : V}

/-- Weights on a set are weights on a larger one. -/
theorem IsWeights.mono (h : IsWeights A c) (hAB : A ⊆ B) : IsWeights B c :=
  ⟨h.nonneg, h.support_subset.trans hAB⟩

/-- Weights vanish off their set. -/
theorem IsWeights.eq_zero (h : IsWeights A c) {a : ι} (ha : a ∉ A) : c a = 0 :=
  Finsupp.notMem_support_iff.1 fun hc => ha (h.support_subset hc)

/-- Sums of weights are weights. -/
theorem IsWeights.add (h : IsWeights A c) (h' : IsWeights A c') : IsWeights A (c + c') := by
  classical
  exact ⟨fun a => add_nonneg (h.nonneg a) (h'.nonneg a),
    Finsupp.support_add.trans (Finset.union_subset h.support_subset h'.support_subset)⟩

/-- Non-negative multiples of weights are weights. -/
theorem IsWeights.smul (h : IsWeights A c) {r : ℝ} (hr : 0 ≤ r) : IsWeights A (r • c) :=
  ⟨fun a => mul_nonneg hr (h.nonneg a), Finsupp.support_smul.trans h.support_subset⟩

/-- The weights that are one at one member. -/
theorem isWeights_single {a : ι} (ha : a ∈ A) {r : ℝ} (hr : 0 ≤ r) :
    IsWeights A (Finsupp.single a r) := by
  classical
  exact ⟨fun b => by rw [Finsupp.single_apply]; split <;> simp [hr],
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ha)⟩

/-- The value of a linear form at a combination. -/
theorem map_linearCombination_eq_sum (φ : V →ₗ[ℝ] ℝ) (hc : c.support ⊆ A) :
    φ (linearCombination ℝ w c) = ∑ a ∈ A, c a * φ (w a) := by
  rw [linearCombination_apply,
    Finsupp.sum_of_support_subset c hc (fun i r => r • w i) fun a _ => zero_smul ℝ (w a), map_sum]
  simp

namespace InCone

/-- The vectors of the set lie in the cone. -/
theorem vertex {a : ι} (ha : a ∈ A) : InCone w A (w a) :=
  ⟨_, isWeights_single ha zero_le_one, by simp⟩

/-- The cone is closed under sums. -/
theorem add (h : InCone w A z) (h' : InCone w A u) : InCone w A (z + u) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨_, hc.add hc', map_add _ c c'⟩

/-- The cone is closed under non-negative multiples. -/
theorem smul (h : InCone w A z) {r : ℝ} (hr : 0 ≤ r) : InCone w A (r • z) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨_, hc.smul hr, map_smul _ r c⟩

/-- The cone grows with the set. -/
theorem mono (h : InCone w A z) (hAB : A ⊆ B) : InCone w B z := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc.mono hAB, rfl⟩

/-- The cone contains zero. -/
theorem zero : InCone w A 0 :=
  ⟨0, ⟨fun _ => le_rfl, by simp⟩, map_zero _⟩

/-- The cone lies in the span. -/
theorem mem_span (h : InCone w A z) : z ∈ Submodule.span ℝ (w '' A) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact (Finsupp.mem_span_image_iff_linearCombination ℝ).2
    ⟨c, (Finsupp.mem_supported ℝ c).2 (Finset.coe_subset.2 hc.support_subset), rfl⟩

/-- The cone contains the sums of its vectors with non-negative coefficients. -/
theorem sum {κ : Type*} (K : Finset κ) {f : κ → V} (h : ∀ k ∈ K, InCone w A (f k)) :
    InCone w A (∑ k ∈ K, f k) :=
  Finset.sum_induction f (InCone w A) (fun _ _ => InCone.add) InCone.zero h

/-- A point that a simplicial cone meets along a line arbitrarily near lies in it. -/
theorem of_frequently (hs : LinearIndepOn ℝ w (A : Set ι))
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), InCone w A (z + t • u)) : InCone w A z := by
  obtain ⟨p, ⟨c₁, hc₁, e₁⟩, hp⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨q, ⟨c₂, hc₂, e₂⟩, hq⟩ := (h.and_eventually
    (Ioo_mem_nhdsGT (show (0 : ℝ) < p from hp))).exists
  -- the weights at the parameters are affine in them
  set k := (p - q)⁻¹ • (c₁ - c₂) with hk
  set c₀ := c₁ - p • k with hc₀
  have hne : p - q ≠ 0 := sub_ne_zero.2 hq.2.ne'
  have ek : linearCombination ℝ w k = u := by
    rw [hk, map_smul, map_sub, e₁, e₂, add_sub_add_left_eq_sub, ← sub_smul,
      inv_smul_smul₀ hne]
  have e₀ : linearCombination ℝ w c₀ = z := by
    rw [hc₀, map_sub, map_smul, ek, e₁, add_sub_cancel_right]
  have hsupp : ∀ r : ℝ, (c₀ + r • k) ∈ Finsupp.supported ℝ ℝ (A : Set ι) := fun r => by
    have h₁ := (Finsupp.mem_supported ℝ c₁).2 (Finset.coe_subset.2 hc₁.support_subset)
    have h₂ := (Finsupp.mem_supported ℝ c₂).2 (Finset.coe_subset.2 hc₂.support_subset)
    have hk' : k ∈ Finsupp.supported ℝ ℝ (A : Set ι) :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ h₁ h₂)
    exact Submodule.add_mem _ (Submodule.sub_mem _ h₁ (Submodule.smul_mem _ _ hk'))
      (Submodule.smul_mem _ _ hk')
  have hpos : ∀ a, 0 ≤ c₀ a := fun a => by
    by_contra! hneg
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c₀ a + t * k a < 0 :=
      nhdsWithin_le_nhds ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0
        (c₀ a) (by simp) |>.eventually_lt_const hneg)
    obtain ⟨t, ⟨d, hd, ed⟩, ht⟩ := (h.and_eventually hev).exists
    have : d = c₀ + t • k := sub_eq_zero.1 (linearIndepOn_iff.1 hs _ (Submodule.sub_mem _
      ((Finsupp.mem_supported ℝ d).2 (Finset.coe_subset.2 hd.support_subset)) (hsupp t))
      (by rw [map_sub, ed, map_add, map_smul, e₀, ek, sub_self]))
    have := hd.nonneg a
    simp_all
    linarith
  exact ⟨c₀, ⟨hpos, Finset.coe_subset.1 ((Finsupp.mem_supported ℝ c₀).1
    (by simpa using hsupp 0))⟩, e₀⟩

end InCone

/-- Of finitely many properties one of which holds at each small positive number, one holds at
arbitrarily small ones. -/
theorem exists_frequently {κ : Type*} {K : Finset κ} {P : κ → ℝ → Prop}
    (h : ∀ t > 0, ∃ k ∈ K, P k t) : ∃ k ∈ K, ∃ᶠ t in 𝓝[>] (0 : ℝ), P k t := by
  by_contra! hc
  obtain ⟨t, ht, ht0⟩ := (((eventually_all_finset K).2 hc).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk, hkt⟩ := h t ht0
  exact ht k hk hkt

/-- Finitely many subspaces that do not contain all the vectors of a set miss some point of its
cone. -/
theorem exists_inCone_forall_notMem {κ : Type*} (K : Finset κ) (W : κ → Submodule ℝ V)
    (hW : ∀ k ∈ K, ∃ a ∈ A, w a ∉ W k) : ∃ q, InCone w A q ∧ ∀ k ∈ K, q ∉ W k := by
  classical
  induction K using Finset.induction with
  | empty => exact ⟨0, InCone.zero, by simp⟩
  | insert k K _ ih =>
    obtain ⟨q, hq, hq'⟩ := ih fun j hj => hW j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, ha, hak⟩ := hW k (Finset.mem_insert_self k K)
    have hsub : ∀ j ∈ insert k K, {r : ℝ | q + r • w a ∈ W j}.Subsingleton :=
        fun j hj r hr r' hr' => by
      by_contra hne
      have hwa : w a ∈ W j := by
        have := (W j).smul_mem (r - r')⁻¹ (Submodule.sub_mem _ hr hr')
        rwa [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 hne)] at this
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hak hwa
      · exact hq' j hj' (by simpa using Submodule.sub_mem _ hr ((W j).smul_mem r hwa))
    have hfin : (⋃ j ∈ insert k K, {r : ℝ | q + r • w a ∈ W j}).Finite :=
      (insert k K).finite_toSet.biUnion fun j hj => (hsub j hj).finite
    obtain ⟨r, hr, hr'⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff hfin).nonempty
    exact ⟨q + r • w a, hq.add ((InCone.vertex ha).smul (le_of_lt hr)),
      fun j hj hmem => hr' (mem_biUnion hj hmem)⟩

namespace IsConeTriangulation

variable {T : Finset (Finset ι)} (hT : IsConeTriangulation w A T)

include hT

/-- Weights on a member are the weights of their point. -/
theorem weightsAt_eq {s : Finset ι} (hs : s ∈ T) (hc : IsWeights s c)
    (hz : linearCombination ℝ w c = z) : weightsAt w T z = c := by
  have h : ∃ c, (∃ s ∈ T, IsWeights s c) ∧ linearCombination ℝ w c = z := ⟨c, ⟨s, hs, hc⟩, hz⟩
  rw [weightsAt, dif_pos h]
  obtain ⟨⟨s', hs', hc'⟩, hz'⟩ := h.choose_spec
  exact hT.unique s' hs' s hs _ c hc' hc (hz'.trans hz.symm)

/-- The weights of a point of the cone are on a member and combine to it. -/
theorem weightsAt_spec (hz : InCone w A z) :
    (∃ s ∈ T, IsWeights s (weightsAt w T z)) ∧ linearCombination ℝ w (weightsAt w T z) = z := by
  obtain ⟨s, hs, c, hc, e⟩ := hT.cover z hz
  rw [hT.weightsAt_eq hs hc e]
  exact ⟨⟨s, hs, hc⟩, e⟩

/-- The weights are on the configuration. -/
theorem isWeights_weightsAt (hz : InCone w A z) : IsWeights A (weightsAt w T z) :=
  let ⟨⟨s, hs, hw⟩, _⟩ := hT.weightsAt_spec hz
  hw.mono (hT.subset s hs)

/-- The members have as many vectors as the dimension of the span. -/
theorem card_eq {s : Finset ι} (hs : s ∈ T) :
    s.card = Module.finrank ℝ (Submodule.span ℝ (w '' A)) := by
  have h := finrank_span_eq_card (hT.indep s hs).linearIndependent
  rw [← Set.image_eq_range w (s : Set ι)] at h
  rw [← hT.span_eq s hs, h]
  simp

/-- No member is a part of another. -/
theorem eq_of_subset {s s' : Finset ι} (hs : s ∈ T) (hs' : s' ∈ T) (h : s ⊆ s') : s = s' :=
  Finset.eq_of_subset_of_card_le h (by rw [hT.card_eq hs, hT.card_eq hs'])

variable [DecidableEq ι]

omit hT [DecidableEq ι] in
/-- The sum of the vectors of a set, as weights. -/
theorem isWeights_sum_single (t : Finset ι) :
    IsWeights t (∑ a ∈ t, Finsupp.single a (1 : ℝ)) :=
  Finset.sum_induction _ (IsWeights t) (fun _ _ => IsWeights.add) ⟨fun _ => le_rfl, by simp⟩
    fun _ ha => isWeights_single ha zero_le_one

omit hT in
/-- The weights of the sum of the vectors of a set are one on it. -/
theorem sum_single_apply {t : Finset ι} {b : ι} (hb : b ∈ t) :
    (∑ a ∈ t, Finsupp.single a (1 : ℝ)) b = 1 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hb]

/-- **Two simplices with apexes on the same side of a common facet are equal.** -/
theorem eq_of_same_side {t : Finset ι} {a b : ι} (hat : a ∉ t) (hbt : b ∉ t)
    (ha : insert a t ∈ T) (hb : insert b t ∈ T) {φ : V →ₗ[ℝ] ℝ} (hφ : ∀ i ∈ t, φ (w i) = 0)
    (hφa : 0 < φ (w a)) (hφb : 0 < φ (w b)) : a = b := by
  -- the vector of `b` through the first simplex
  have hmem : w b ∈ Submodule.span ℝ (w '' (insert a t : Finset ι)) := by
    rw [hT.span_eq _ ha]
    exact Submodule.subset_span ⟨b, hT.subset _ hb (Finset.mem_insert_self b t), rfl⟩
  obtain ⟨r, hr, er⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hmem
  have hrsub : r.support ⊆ insert a t := Finset.coe_subset.1 ((Finsupp.mem_supported ℝ r).1 hr)
  have hra : 0 < r a := by
    have h := map_linearCombination_eq_sum (w := w) φ hrsub
    rw [er, Finset.sum_insert hat,
      Finset.sum_eq_zero fun i hi => by rw [hφ i hi, mul_zero], add_zero] at h
    exact (pos_iff_pos_of_mul_pos (h ▸ hφb)).2 hφa
  set δ := (1 + ∑ i ∈ t, |r i|)⁻¹ with hδdef
  have hsum : 0 ≤ ∑ i ∈ t, |r i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ : 0 < δ := inv_pos.2 (by linarith)
  set e := ∑ i ∈ t, Finsupp.single i (1 : ℝ)
  have hcb : IsWeights (insert b t) (e + δ • Finsupp.single b (1 : ℝ)) :=
    ((isWeights_sum_single t).mono (Finset.subset_insert b t)).add
      ((isWeights_single (Finset.mem_insert_self b t) zero_le_one).smul hδ.le)
  have hca : IsWeights (insert a t) (e + δ • r) := by
    refine ⟨fun i => ?_, Finsupp.support_add.trans (Finset.union_subset
      ((isWeights_sum_single t).support_subset.trans (Finset.subset_insert a t))
      (Finsupp.support_smul.trans hrsub))⟩
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hit : i ∈ t
    · rw [show e i = 1 from sum_single_apply hit]
      have h1 : |r i| ≤ ∑ i ∈ t, |r i| := Finset.single_le_sum (fun j _ => abs_nonneg (r j)) hit
      have h2 : δ * |r i| ≤ 1 := by
        rw [hδdef, inv_mul_le_iff₀ (by linarith)]
        linarith
      nlinarith [neg_abs_le (r i), mul_le_mul_of_nonneg_left (neg_abs_le (r i)) hδ.le]
    · rw [(isWeights_sum_single t).eq_zero hit, zero_add]
      rcases eq_or_ne i a with rfl | hia
      · exact mul_nonneg hδ.le hra.le
      · rw [Finsupp.notMem_support_iff.1 fun hi => by
          simpa [hia, hit] using hrsub hi, mul_zero]
  have heq := hT.unique _ ha _ hb _ _ hca hcb (by simp [map_add, map_smul, er])
  by_contra hne
  have := congrArg (fun c : ι →₀ ℝ => c b) heq
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at this
  rw [(isWeights_sum_single t).eq_zero hbt, Finsupp.notMem_support_iff.1
    (fun hi => by simpa [Ne.symm hne, hbt] using hrsub hi : b ∉ r.support)] at this
  linarith

/-- **A facet with a vector of the configuration beyond it has a second simplex there.** -/
theorem exists_neighbour {t : Finset ι} {a : ι} (hat : a ∉ t) (ha : insert a t ∈ T)
    {φ : V →ₗ[ℝ] ℝ} (hφ : ∀ i ∈ t, φ (w i) = 0) {g : ι} (hg : g ∈ A)
    (hφg : φ (w g) < 0) :
    ∃ b, b ∉ t ∧ φ (w b) < 0 ∧ insert b t ∈ T := by
  set e := ∑ i ∈ t, Finsupp.single i (1 : ℝ)
  set z := linearCombination ℝ w e with hzdef
  have he : IsWeights A e := (isWeights_sum_single t).mono
    ((Finset.subset_insert a t).trans (hT.subset _ ha))
  obtain ⟨s, hs, hfreq⟩ := exists_frequently (K := T) (P := fun s r => InCone w s (z + r • w g))
    fun r hr => hT.cover _ (InCone.add ⟨e, he, hzdef.symm⟩ ((InCone.vertex hg).smul hr.le))
  obtain ⟨c, hc, ec⟩ := InCone.of_frequently (hT.indep s hs) hfreq
  have hts : t ⊆ s := fun i hi => hc.support_subset (by
    rw [hT.unique s hs _ ha c e hc ((isWeights_sum_single t).mono (Finset.subset_insert a t))
      (ec.trans hzdef), Finsupp.mem_support_iff, sum_single_apply hi]
    exact one_ne_zero)
  have hφz : φ z = 0 := by
    rw [hzdef, map_linearCombination_eq_sum φ (isWeights_sum_single t).support_subset]
    exact Finset.sum_eq_zero fun i hi => by rw [hφ i hi, mul_zero]
  obtain ⟨r, ⟨d, hd, ed⟩, hr⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
  have hneg : ∑ i ∈ s, d i * φ (w i) < 0 := by
    rw [← map_linearCombination_eq_sum φ hd.support_subset, ed, map_add, map_smul, hφz, zero_add,
      smul_eq_mul]
    exact mul_neg_of_pos_of_neg hr hφg
  obtain ⟨b, hb, hb'⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => (0 : ℝ))
    (hneg.trans_eq Finset.sum_const_zero.symm)
  have hφb : φ (w b) < 0 := neg_of_mul_neg_right hb' (hd.nonneg b)
  have hbt : b ∉ t := fun h => hφb.ne (hφ b h)
  refine ⟨b, hbt, hφb, ?_⟩
  have hsub : insert b t ⊆ s := Finset.insert_subset hb hts
  rwa [Finset.eq_of_subset_of_card_le hsub (by
    rw [hT.card_eq hs, ← hT.card_eq ha, Finset.card_insert_of_notMem hat,
      Finset.card_insert_of_notMem hbt])]

end IsConeTriangulation

open Classical in
/-- The simplices cut out on the face `F`: the traces of full dimension. -/
def faceTrace [DecidableEq ι] (w : ι → V) (F : Finset ι) (T : Finset (Finset ι)) :
    Finset (Finset ι) :=
  (T.image (· ∩ F)).filter fun t => Submodule.span ℝ (w '' t) = Submodule.span ℝ (w '' F)

open Classical in
/-- **A face inherits a triangulation.** -/
theorem IsConeTriangulation.trace [DecidableEq ι] {T : Finset (Finset ι)}
    (hT : IsConeTriangulation w A T) {F : Finset ι} (hFA : F ⊆ A) {φ : V →ₗ[ℝ] ℝ}
    (hnonneg : ∀ a ∈ A, 0 ≤ φ (w a))
    (hzero : ∀ a ∈ A, φ (w a) = 0 ↔ a ∈ F) :
    IsConeTriangulation w F (faceTrace w F T) := by
  have hmem : ∀ {t}, t ∈ faceTrace w F T → ∃ s ∈ T, s ∩ F = t ∧
      Submodule.span ℝ (w '' t) = Submodule.span ℝ (w '' F) := fun {t} ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨s, hs, rfl, h2⟩
  have hsupp : ∀ {s c z}, s ∈ T → IsWeights s c → linearCombination ℝ w c = z → InCone w F z →
      IsWeights (s ∩ F) c := fun {s c z} hs hc ez hz => by
    obtain ⟨d, hd, ed⟩ := hz
    have h0 : ∑ a ∈ s, c a * φ (w a) = 0 := by
      rw [← map_linearCombination_eq_sum φ hc.support_subset, ez, ← ed,
        map_linearCombination_eq_sum φ hd.support_subset]
      exact Finset.sum_eq_zero fun a ha => by rw [(hzero a (hFA ha)).2 ha, mul_zero]
    refine ⟨hc.nonneg, fun a ha => Finset.mem_inter.2 ⟨hc.support_subset ha, ?_⟩⟩
    refine (hzero a (hT.subset s hs (hc.support_subset ha))).1 ((mul_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hc.nonneg i)
        (hnonneg i (hT.subset s hs hi))).1 h0 a (hc.support_subset ha))).resolve_left ?_)
    exact Finsupp.mem_support_iff.1 ha
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨s, -, rfl, -⟩ := hmem ht
    exact Finset.inter_subset_right
  · obtain ⟨s, hs, rfl, -⟩ := hmem ht
    exact (hT.indep s hs).mono (Finset.coe_subset.2 Finset.inter_subset_left)
  · obtain ⟨s, -, rfl, h⟩ := hmem ht
    exact h
  · obtain ⟨q, hq, hq'⟩ := exists_inCone_forall_notMem (w := w) (A := F)
      (T.filter fun s => Submodule.span ℝ (w '' ↑(s ∩ F)) ≠ Submodule.span ℝ (w '' F))
      (fun s => Submodule.span ℝ (w '' ↑(s ∩ F))) fun s hs => by
        by_contra! hall
        refine (Finset.mem_filter.1 hs).2 (le_antisymm (Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_right)))
          (Submodule.span_le.2 ?_))
        rintro _ ⟨a, ha, rfl⟩
        exact hall a ha
    obtain ⟨s, hs, hfreq⟩ := exists_frequently (K := T) (P := fun s r => InCone w s (z + r • q))
      fun r hr => hT.cover _ ((hz.add (hq.smul hr.le)).mono hFA)
    obtain ⟨c, hc, ec⟩ := InCone.of_frequently (hT.indep s hs) hfreq
    refine ⟨s ∩ F, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hs, ?_⟩, c,
      hsupp hs hc ec hz, ec⟩
    by_contra hne
    refine hq' s (Finset.mem_filter.2 ⟨hs, hne⟩) ?_
    have hW : InCone w (s ∩ F) z := ⟨c, hsupp hs hc ec hz, ec⟩
    obtain ⟨r, ⟨d, hd, ed⟩, hr⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
    have hr' : InCone w (s ∩ F) (z + r • q) :=
      ⟨d, hsupp hs hd ed (hz.add (hq.smul hr.le)), ed⟩
    have := Submodule.sub_mem _ hr'.mem_span hW.mem_span
    rw [add_sub_cancel_left] at this
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt (show (0 : ℝ) < r from hr))] using
      Submodule.smul_mem _ r⁻¹ this
  · intro t ht t' ht' c c' hc hc' e
    obtain ⟨s, hs, rfl, -⟩ := hmem ht
    obtain ⟨s', hs', rfl, -⟩ := hmem ht'
    exact hT.unique s hs s' hs' c c' (hc.mono Finset.inter_subset_left)
      (hc'.mono Finset.inter_subset_left) e

end SpineCalculus.Filling
