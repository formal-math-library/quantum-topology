/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarCylinder
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Points of the cone cylinder over a complex

A vertex of the cone cylinder over a complex `K`, with `K` at the top, stands for a point of the
product of the interval with the realisation of `K`: a vertex of the top at the level one, a
vertex of the bottom at the level zero and a centre at the barycentre of its simplex at the level
one half.  Extended linearly this is a bijection between the combinations with nonnegative
coefficients on the simplices of the cylinder and the pairs of a nonnegative combination `y` on a
simplex of `K` and a level between zero and the mass of `y`.

## Main definitions

* `PreAbstractSimplicialComplex.CollarVertex.carrier`, `CollarVertex.weight`,
  `CollarVertex.level`: the simplex, the barycentric coordinates and the level of a vertex.
* `PreAbstractSimplicialComplex.collarPoint`, `PreAbstractSimplicialComplex.collarHeight`: their
  linear extensions.

## Main results

* `PreAbstractSimplicialComplex.mem_collar_self`: the simplices of the cylinder.
* `PreAbstractSimplicialComplex.collarPoint_injective`,
  `PreAbstractSimplicialComplex.exists_collarPoint_eq`: the bijection.
-/

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U : Type*}

namespace CollarVertex

/-- The simplex in which a vertex of the cylinder lies. -/
def carrier : CollarVertex U U → Finset U
  | top v => {v}
  | bottom v => {v}
  | centre σ => σ.1

@[simp] theorem carrier_top (v : U) : (top v : CollarVertex U U).carrier = {v} := rfl

@[simp] theorem carrier_bottom (v : U) : (bottom v : CollarVertex U U).carrier = {v} := rfl

@[simp] theorem carrier_centre (σ : {σ : Finset U // σ.Nonempty}) :
    (centre σ : CollarVertex U U).carrier = σ.1 := rfl

theorem carrier_nonempty : ∀ a : CollarVertex U U, a.carrier.Nonempty
  | top v => Finset.singleton_nonempty v
  | bottom v => Finset.singleton_nonempty v
  | centre σ => σ.2

variable [DecidableEq U]

/-- The barycentric coordinates of a vertex of the cylinder in the complex below it: those of the
barycentre of its carrier. -/
noncomputable def weight (a : CollarVertex U U) (v : U) : ℝ :=
  if v ∈ a.carrier then (a.carrier.card : ℝ)⁻¹ else 0

/-- The level of a vertex of the cylinder. -/
noncomputable def level : CollarVertex U U → ℝ
  | top _ => 1
  | bottom _ => 0
  | centre _ => 2⁻¹

theorem weight_nonneg (a : CollarVertex U U) (v : U) : 0 ≤ a.weight v := by
  unfold weight
  split_ifs <;> positivity

theorem weight_eq_zero_iff {a : CollarVertex U U} {v : U} : a.weight v = 0 ↔ v ∉ a.carrier := by
  unfold weight
  split_ifs with h
  · simp [h, a.carrier_nonempty.ne_empty]
  · simp [h]

theorem sum_weight [Fintype U] (a : CollarVertex U U) : ∑ v, a.weight v = 1 := by
  simp [weight, Finset.sum_ite_mem, a.carrier_nonempty.ne_empty]

omit [DecidableEq U] in
theorem level_mem_Icc : ∀ a : CollarVertex U U, a.level ∈ Set.Icc (0 : ℝ) 1
  | top _ => by simp [level]
  | bottom _ => by simp [level]
  | centre _ => by norm_num [level]

end CollarVertex

variable [DecidableEq U] {L : PreAbstractSimplicialComplex U}

/-- A simplex of the cone cylinder over `L` with `L` at the top: its carriers span a simplex of
`L`, it does not meet both ends, and a centre is comparable with the others and contains the
vertices at the ends. -/
theorem mem_collar_self {t : Finset (CollarVertex U U)} :
    t ∈ (collar L L.faces singleton id).faces ↔
      t.Nonempty ∧ t.biUnion carrier ∈ L.faces ∧ (∀ u v, top u ∈ t → bottom v ∉ t) ∧
        ∀ σ, centre σ ∈ t → ∀ a ∈ t,
          a.carrier ⊆ σ.1 ∨ ∃ τ, a = centre τ ∧ σ.1 ⊆ τ.1 := by
  have hu : t.biUnion carrier =
      topPart t ∪ bottomPart t ∪ (centrePart t).biUnion Subtype.val := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_union, mem_topPart, mem_bottomPart, mem_centrePart]
    constructor
    · rintro ⟨a, ha, hv⟩
      rcases a with u | u | σ
      · exact Or.inl (Or.inl (by rwa [carrier_top, Finset.mem_singleton.1 hv] at *))
      · exact Or.inl (Or.inr (by rwa [carrier_bottom, Finset.mem_singleton.1 hv] at *))
      · exact Or.inr ⟨σ, ha, hv⟩
    · rintro ((h | h) | ⟨σ, hσ, hv⟩)
      · exact ⟨_, h, Finset.mem_singleton_self v⟩
      · exact ⟨_, h, Finset.mem_singleton_self v⟩
      · exact ⟨_, hσ, hv⟩
  constructor
  · rintro ⟨hne, hC, hB, hT, hle, -⟩
    simp only [Finset.biUnion_singleton_eq_self, Finset.image_id] at hT hle
    refine ⟨hne, ?_, fun u v hu' hv' => ?_, fun σ hσ a ha => ?_⟩
    · rcases (centrePart t).eq_empty_or_nonempty with hc | hc
      · have hun : (topPart t ∪ bottomPart t).Nonempty := by
          obtain ⟨a, ha⟩ := hne
          rcases a with u | u | σ
          · exact ⟨u, Finset.mem_union_left _ (mem_topPart.2 ha)⟩
          · exact ⟨u, Finset.mem_union_right _ (mem_bottomPart.2 ha)⟩
          · exact absurd (mem_centrePart.2 ha) (hc ▸ Finset.notMem_empty σ)
        rw [hu, hc, Finset.biUnion_empty, Finset.union_empty]
        rcases hB with hb | ⟨htop, hb⟩
        · rw [hb, Finset.union_empty] at hun ⊢
          exact (hT.resolve_left hun.ne_empty).1
        · rwa [htop, Finset.empty_union]
      · obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image _ (fun τ => τ.1.card) hc
        have hall : ∀ τ ∈ centrePart t, τ.1 ⊆ σ.1 := fun τ hτ =>
          ((hC σ hσ).2 τ hτ).elim
            (fun h => (Finset.eq_of_subset_of_card_le h (hmax τ hτ)).ge) id
        rw [hu, show topPart t ∪ bottomPart t ∪ (centrePart t).biUnion Subtype.val = σ.1 from
          (Finset.union_subset (Finset.union_subset (hle σ hσ).2 (hle σ hσ).1)
            (Finset.biUnion_subset.2 hall)).antisymm
            ((Finset.subset_biUnion_of_mem Subtype.val hσ).trans Finset.subset_union_right)]
        exact (hC σ hσ).1
    · rcases hB with hb | ⟨htop, -⟩
      · exact absurd (mem_bottomPart.2 hv') (hb ▸ Finset.notMem_empty v)
      · exact absurd (mem_topPart.2 hu') (htop ▸ Finset.notMem_empty u)
    · rcases a with u | u | τ
      · exact Or.inl (Finset.singleton_subset_iff.2
          ((hle σ (mem_centrePart.2 hσ)).2 (mem_topPart.2 ha)))
      · exact Or.inl (Finset.singleton_subset_iff.2
          ((hle σ (mem_centrePart.2 hσ)).1 (mem_bottomPart.2 ha)))
      · exact ((hC σ (mem_centrePart.2 hσ)).2 τ (mem_centrePart.2 ha)).elim
          (fun h => Or.inr ⟨τ, rfl, h⟩) Or.inl
  · rintro ⟨hne, hun, hends, hcentre⟩
    rw [hu] at hun
    have hsub : ∀ s : Finset U, s ⊆ topPart t ∪ bottomPart t ∪ (centrePart t).biUnion Subtype.val →
        s.Nonempty → s ∈ L.faces := fun s hs hs' => mem_faces_of_subset hun hs hs'
    have htop : ∀ s ⊆ topPart t, s.Nonempty → s ∈ L.faces := fun s hs =>
      hsub s (hs.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    refine ⟨hne, fun σ hσ => ⟨hsub σ.1
      ((Finset.subset_biUnion_of_mem Subtype.val hσ).trans Finset.subset_union_right) σ.2,
      fun τ hτ => ?_⟩, ?_, ?_, fun σ hσ => ?_, htop⟩
    · rcases hcentre σ (mem_centrePart.1 hσ) _ (mem_centrePart.1 hτ) with h | ⟨τ', hτ', h⟩
      · exact Or.inr h
      · exact Or.inl (centre.inj hτ' ▸ h)
    · rcases (bottomPart t).eq_empty_or_nonempty with hb | hb
      · exact Or.inl hb
      · refine Or.inr ⟨Finset.eq_empty_of_forall_notMem fun u hu' => ?_,
          hsub _ (Finset.subset_union_right.trans Finset.subset_union_left) hb⟩
        obtain ⟨v, hv⟩ := hb
        exact hends u v (mem_topPart.1 hu') (mem_bottomPart.1 hv)
    · simp only [Finset.biUnion_singleton_eq_self, Finset.image_id]
      exact (topPart t).eq_empty_or_nonempty.imp id fun h =>
        ⟨htop _ subset_rfl h, _, htop _ subset_rfl h, subset_rfl⟩
    · simp only [Finset.biUnion_singleton_eq_self, Finset.image_id]
      refine ⟨fun u hu' => ?_, fun u hu' => ?_⟩
      · rcases hcentre σ (mem_centrePart.1 hσ) _ (mem_bottomPart.1 hu') with h | ⟨τ, hτ, -⟩
        · exact Finset.singleton_subset_iff.1 h
        · cases hτ
      · rcases hcentre σ (mem_centrePart.1 hσ) _ (mem_topPart.1 hu') with h | ⟨τ, hτ, -⟩
        · exact Finset.singleton_subset_iff.1 h
        · cases hτ

section Realisation

variable [Fintype U]

/-- The combination of the barycentric coordinates of the vertices of the cylinder. -/
noncomputable def collarPoint : (CollarVertex U U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  Fintype.linearCombination ℝ CollarVertex.weight

/-- The combination of the levels of the vertices of the cylinder. -/
noncomputable def collarHeight : (CollarVertex U U → ℝ) →ₗ[ℝ] ℝ :=
  Fintype.linearCombination ℝ CollarVertex.level

theorem collarPoint_apply (z : CollarVertex U U → ℝ) (v : U) :
    collarPoint z v = ∑ a, z a * a.weight v := by
  simp [collarPoint, Fintype.linearCombination_apply, Finset.sum_apply]

omit [DecidableEq U] in
theorem collarHeight_apply (z : CollarVertex U U → ℝ) :
    collarHeight z = ∑ a, z a * a.level := by
  simp [collarHeight, Fintype.linearCombination_apply]

theorem sum_collarPoint (z : CollarVertex U U → ℝ) : ∑ v, collarPoint z v = ∑ a, z a := by
  simp only [collarPoint_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, CollarVertex.sum_weight]

theorem collarPoint_single (a : CollarVertex U U) (r : ℝ) :
    collarPoint (Pi.single a r) = r • a.weight := by
  simp [collarPoint]

omit [DecidableEq U] in
theorem collarHeight_single [DecidableEq (CollarVertex U U)] (a : CollarVertex U U) (r : ℝ) :
    collarHeight (Pi.single a r) = r * a.level := by
  simp [collarHeight]

/-- The support of a point. -/
noncomputable def collarSupport (z : CollarVertex U U → ℝ) : Finset (CollarVertex U U) :=
  Finset.univ.filter fun a => z a ≠ 0

omit [DecidableEq U] in
@[simp] theorem mem_collarSupport {z : CollarVertex U U → ℝ} {a : CollarVertex U U} :
    a ∈ collarSupport z ↔ z a ≠ 0 := by
  simp [collarSupport]

/-- The coefficient of a centre over a simplex `σ` in a point with coordinates `y` spanning `σ`
and height `h`. -/
noncomputable def centreWeight (y : U → ℝ) (h : ℝ) (σ : {σ : Finset U // σ.Nonempty}) : ℝ :=
  min (σ.1.card * σ.1.inf' σ.2 y) (min (2 * h) (2 * (∑ v, y v - h)))

/-- The coordinates of a nonnegative point are supported on the carriers of its support. -/
theorem collarPoint_ne_zero_iff {z : CollarVertex U U → ℝ} (hz : ∀ a, 0 ≤ z a) (v : U) :
    collarPoint z v ≠ 0 ↔ v ∈ (collarSupport z).biUnion carrier := by
  rw [collarPoint_apply, ne_eq, Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => mul_nonneg (hz a) (a.weight_nonneg v)]
  simp [weight_eq_zero_iff]

theorem collarPoint_nonneg {z : CollarVertex U U → ℝ} (hz : ∀ a, 0 ≤ z a) (v : U) :
    0 ≤ collarPoint z v := by
  rw [collarPoint_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hz a) (a.weight_nonneg v)

omit [DecidableEq U] in
/-- The level of a point lies between zero and its mass. -/
theorem collarHeight_mem_Icc {z : CollarVertex U U → ℝ} (hz : ∀ a, 0 ≤ z a) :
    collarHeight z ∈ Set.Icc 0 (∑ a, z a) := by
  rw [collarHeight_apply]
  exact ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hz a) a.level_mem_Icc.1,
    Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hz a) a.level_mem_Icc.2⟩

/-- The centre over the whole carrier of a point has the coefficient given by the coordinates and
the level of the point. -/
theorem apply_centre_eq_centreWeight {z : CollarVertex U U → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hL : collarSupport z = ∅ ∨ collarSupport z ∈ (collar L L.faces singleton id).faces)
    {σ : {σ : Finset U // σ.Nonempty}} (hσ : σ.1 = (collarSupport z).biUnion carrier) :
    z (centre σ) = centreWeight (collarPoint z) (collarHeight z) σ := by
  classical
  set s := collarSupport z with hs
  set c : CollarVertex U U := centre σ with hc
  have hcard : (0 : ℝ) < σ.1.card := by exact_mod_cast σ.2.card_pos
  have hcl : c.level = 2⁻¹ := rfl
  have hpt : ∀ v ∈ σ.1, z c * (σ.1.card : ℝ)⁻¹ ≤ collarPoint z v := fun v hv => by
    rw [collarPoint_apply]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (fun a _ => mul_nonneg (hz a) (a.weight_nonneg v)) (Finset.mem_univ c))
    simp [hc, weight, hv]
  have hdown : z c * 2⁻¹ ≤ collarHeight z := by
    rw [collarHeight_apply, ← hcl]
    exact Finset.single_le_sum (f := fun a => z a * a.level)
      (fun a _ => mul_nonneg (hz a) a.level_mem_Icc.1) (Finset.mem_univ c)
  have hup : z c * 2⁻¹ ≤ ∑ v, collarPoint z v - collarHeight z := by
    rw [sum_collarPoint, collarHeight_apply, ← Finset.sum_sub_distrib]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun a => z a - z a * a.level)
      (fun a _ => sub_nonneg.2 (mul_le_of_le_one_right (hz a) a.level_mem_Icc.2))
      (Finset.mem_univ c))
    rw [hcl]
    ring
  refine le_antisymm (le_min ?_ (le_min (by linarith) (by linarith))) ?_
  · rw [← div_le_iff₀' hcard, Finset.le_inf'_iff]
    exact fun v hv => by simpa [div_eq_mul_inv] using hpt v hv
  have hsub : ∀ a ∈ s, a.carrier ⊆ σ.1 := fun a ha => hσ ▸ Finset.subset_biUnion_of_mem carrier ha
  rcases hL with hemp | hface
  · exact absurd (hσ.trans (by rw [hemp, Finset.biUnion_empty])) σ.2.ne_empty
  obtain ⟨-, -, hends, hcentre⟩ := mem_collar_self.1 hface
  by_cases hother : ∃ τ, (centre τ : CollarVertex U U) ∈ s ∧ τ ≠ σ
  · -- the largest other centre leaves a vertex to the centre over the carrier alone
    obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun τ => (centre τ : CollarVertex U U) ∈ s ∧ τ ≠ σ) (fun τ => τ.1.card)
      (hother.imp fun τ h => Finset.mem_filter.2 ⟨Finset.mem_univ τ, h⟩)
    obtain ⟨-, hτs, hne⟩ := Finset.mem_filter.1 hτ
    obtain ⟨v, hv, hvτ⟩ := Finset.not_subset.1 fun h =>
      hne (Subtype.ext ((hsub _ hτs).antisymm h))
    refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv)
      hcard.le).trans_eq ?_)
    rw [collarPoint_apply, Finset.sum_eq_single c]
    · simp only [hc, weight, carrier_centre, if_pos hv]
      field_simp
    · intro a _ hac
      by_contra h
      obtain ⟨hza, hva⟩ : z a ≠ 0 ∧ v ∈ a.carrier := by
        simpa [weight_eq_zero_iff] using h
      rcases hcentre τ hτs a (mem_collarSupport.2 hza) with h' | ⟨ρ, rfl, hρ⟩
      · exact hvτ (h' hva)
      · have hρσ : ρ ≠ σ := fun e => hac (by rw [hc, e])
        have := Finset.eq_of_subset_of_card_le hρ
          (hmax ρ (Finset.mem_filter.2 ⟨Finset.mem_univ ρ, mem_collarSupport.2 hza, hρσ⟩))
        exact hvτ ((show ρ.1 = τ.1 from this.symm) ▸ hva : v ∈ τ.1)
    · simp
  push Not at hother
  -- without other centres the point lies on one end, apart from the centre over the carrier
  refine (min_le_right _ _).trans ?_
  have hzero : ∀ τ, τ ≠ σ → z (centre τ) = 0 := fun τ hτ =>
    by_contra fun h => hτ (hother τ (mem_collarSupport.2 h))
  by_cases htop : ∃ u, z (top u) ≠ 0
  · obtain ⟨u, hu⟩ := htop
    have hb : ∀ w, z (bottom w) = 0 := fun w => by_contra fun h =>
      hends u w (mem_collarSupport.2 hu) (mem_collarSupport.2 h)
    refine (min_le_right _ _).trans_eq ?_
    rw [sum_collarPoint, collarHeight_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
    · rw [hcl]
      ring
    · rintro (w | w | τ) _ hw
      · simp [level]
      · simp [hb w]
      · simp [hzero τ fun e => hw (by rw [hc, e])]
    · simp
  · push Not at htop
    refine (min_le_left _ _).trans_eq ?_
    rw [collarHeight_apply, Finset.sum_eq_single c]
    · rw [hcl]
      ring
    · rintro (w | w | τ) _ hw
      · simp [htop w]
      · simp [level]
      · simp [hzero τ fun e => hw (by rw [hc, e])]
    · simp

omit [DecidableEq U] in
/-- A part of an admissible support is admissible. -/
theorem eq_empty_or_mem_of_subset {V : Type*} {K : PreAbstractSimplicialComplex V}
    {s t : Finset V} (ht : t = ∅ ∨ t ∈ K.faces) (hst : s ⊆ t) : s = ∅ ∨ s ∈ K.faces :=
  s.eq_empty_or_nonempty.imp id fun hs => mem_faces_of_subset
    (ht.resolve_left fun h => hs.ne_empty (Finset.subset_empty.1 (h ▸ hst))) hst hs

/-- A point without centres is given by its coordinates and its level. -/
theorem apply_eq_of_forall_centre {z : CollarVertex U U → ℝ}
    (hc : ∀ τ, z (centre τ) = 0) (v : U) :
    collarPoint z v = z (top v) + z (bottom v) := by
  classical
  rw [collarPoint_apply, Finset.sum_eq_add (top v) (bottom v) (by simp)]
  · simp [weight]
  · rintro (u | u | τ) _ ⟨h1, h2⟩
    · rw [(weight_eq_zero_iff (a := top u)).2 fun hv =>
        h1 (congrArg top (Finset.mem_singleton.1 hv).symm), mul_zero]
    · rw [(weight_eq_zero_iff (a := bottom u)).2 fun hv =>
        h2 (congrArg bottom (Finset.mem_singleton.1 hv).symm), mul_zero]
    · simp [hc τ]
  · simp
  · simp

/-- **Points with the same coordinates and the same level agree.** -/
theorem collarPoint_injective {z z' : CollarVertex U U → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hz' : ∀ a, 0 ≤ z' a)
    (hL : collarSupport z = ∅ ∨ collarSupport z ∈ (collar L L.faces singleton id).faces)
    (hL' : collarSupport z' = ∅ ∨ collarSupport z' ∈ (collar L L.faces singleton id).faces)
    (hp : collarPoint z = collarPoint z') (hh : collarHeight z = collarHeight z') : z = z' := by
  classical
  induction hn : (collarSupport z).card using Nat.strong_induction_on generalizing z z' with
  | _ n ih => ?_
  subst hn
  have hU : (collarSupport z).biUnion carrier = (collarSupport z').biUnion carrier := by
    ext v
    rw [← collarPoint_ne_zero_iff hz, ← collarPoint_ne_zero_iff hz', hp]
  rcases ((collarSupport z).biUnion carrier).eq_empty_or_nonempty with he | hne
  · have hkill : ∀ {w : CollarVertex U U → ℝ}, (collarSupport w).biUnion carrier = ∅ → w = 0 :=
      fun {w} hw => funext fun a => by_contra fun h => a.carrier_nonempty.ne_empty
        (Finset.subset_empty.1 (hw ▸ Finset.subset_biUnion_of_mem carrier (mem_collarSupport.2 h)))
    exact (hkill he).trans (hkill (hU ▸ he)).symm
  let σ : {σ : Finset U // σ.Nonempty} := ⟨_, hne⟩
  have h1 := apply_centre_eq_centreWeight hz hL (σ := σ) rfl
  have h2 := apply_centre_eq_centreWeight hz' hL' (σ := σ) hU
  have hlam : z (centre σ) = z' (centre σ) := by rw [h1, h2, hp, hh]
  by_cases h0 : z (centre σ) = 0
  · -- both points lie on one and the same end
    have hnoc : ∀ {w : CollarVertex U U → ℝ}, (∀ a, 0 ≤ w a) →
        (collarSupport w = ∅ ∨ collarSupport w ∈ (collar L L.faces singleton id).faces) →
        (collarSupport w).biUnion carrier = σ.1 → w (centre σ) = 0 → ∀ τ, w (centre τ) = 0 := by
      intro w hw hwL hwσ hw0 τ
      by_contra h
      have hτσ : τ.1 ≠ σ.1 := fun e => h (Subtype.ext e ▸ hw0)
      have hface := hwL.resolve_left (Finset.ne_empty_of_mem (mem_collarSupport.2 h))
      obtain ⟨τ', hτ', hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun ρ => (centre ρ : CollarVertex U U) ∈ collarSupport w)
        (fun ρ => ρ.1.card) ⟨τ, by simpa using h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ' hmax
      refine (fun e : τ'.1 = σ.1 => ?_) (Finset.Subset.antisymm
        (hwσ ▸ Finset.subset_biUnion_of_mem carrier hτ') ?_)
      · rw [Subtype.ext e] at hτ'
        exact mem_collarSupport.1 hτ' hw0
      rw [← hwσ]
      refine Finset.biUnion_subset.2 fun a ha => ?_
      rcases (mem_collar_self.1 hface).2.2.2 τ' hτ' a ha with h' | ⟨ρ, rfl, hρ⟩
      · exact h'
      · exact (Finset.eq_of_subset_of_card_le hρ (hmax ρ ha)).ge
    have hc := hnoc hz hL rfl h0
    have hc' := hnoc hz' hL' hU.symm (hlam.symm.trans h0)
    have hh' := hh
    rw [collarHeight_apply, collarHeight_apply] at hh'
    have hlev : ∀ {w : CollarVertex U U → ℝ}, (∀ τ, w (centre τ) = 0) →
        ∑ a, w a * a.level = ∑ v, w (top v) := by
      intro w hw
      refine ((Finset.sum_of_injOn (top (U := U) (V := U)) top_injective.injOn
        (fun _ _ => Finset.mem_univ _) ?_ fun v _ => by simp [level]).symm)
      rintro (u | u | τ) _ hu
      · exact absurd ⟨u, Finset.mem_coe.2 (Finset.mem_univ u), rfl⟩ hu
      · simp [level]
      · simp [hw τ]
    rw [hlev hc, hlev hc'] at hh'
    have hpv : ∀ v, z (top v) + z (bottom v) = z' (top v) + z' (bottom v) := fun v => by
      rw [← apply_eq_of_forall_centre hc, ← apply_eq_of_forall_centre hc', hp]
    have hside : ∀ {w : CollarVertex U U → ℝ},
        (collarSupport w = ∅ ∨ collarSupport w ∈ (collar L L.faces singleton id).faces) →
        0 < ∑ v, w (top v) → ∀ v, w (bottom v) = 0 := by
      intro w hwL hpos v
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      by_contra h
      exact (mem_collar_self.1 (hwL.resolve_left
        (Finset.ne_empty_of_mem (mem_collarSupport.2 h)))).2.2.1 u v (mem_collarSupport.2 hu)
        (mem_collarSupport.2 h)
    rcases (Finset.sum_nonneg fun v _ => hz (top v) :
        (0 : ℝ) ≤ ∑ v, z (top v)).eq_or_lt with ht | ht
    · have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hz (top v)).1 ht.symm
      have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hz' (top v)).1 (hh' ▸ ht.symm)
      funext a
      rcases a with v | v | τ
      · rw [e1 v (Finset.mem_univ v), e2 v (Finset.mem_univ v)]
      · simpa [e1 v (Finset.mem_univ v), e2 v (Finset.mem_univ v)] using hpv v
      · rw [hc, hc']
    · have e1 := hside hL ht
      have e2 := hside hL' (hh' ▸ ht)
      funext a
      rcases a with v | v | τ
      · simpa [e1 v, e2 v] using hpv v
      · rw [e1, e2]
      · rw [hc, hc']
  · -- take the centre away from both
    set w := z - Pi.single (centre σ) (z (centre σ)) with hw
    set w' := z' - Pi.single (centre σ) (z' (centre σ)) with hw'
    have hsub : ∀ (x : CollarVertex U U → ℝ),
        (∀ a, 0 ≤ x a) →
          (∀ a, 0 ≤ (x - Pi.single (centre σ) (x (centre σ)) : CollarVertex U U → ℝ) a) ∧
          collarSupport (x - Pi.single (centre σ) (x (centre σ))) ⊆
            (collarSupport x).erase (centre σ) := by
      refine fun x hx => ⟨fun a => ?_, fun a ha => ?_⟩
      · by_cases h : a = centre σ <;> simp [h, hx a]
      · by_cases h : a = centre σ
        · simp [h] at ha
        · simpa [h] using ha
    obtain ⟨hwn, hws⟩ := hsub z hz
    obtain ⟨hwn', hws'⟩ := hsub z' hz'
    have := ih _ (lt_of_le_of_lt (Finset.card_le_card hws)
      (Finset.card_erase_lt_of_mem (mem_collarSupport.2 h0))) hwn hwn'
      (eq_empty_or_mem_of_subset hL (hws.trans (Finset.erase_subset _ _)))
      (eq_empty_or_mem_of_subset hL' (hws'.trans (Finset.erase_subset _ _)))
      (by rw [map_sub, map_sub, hp, hlam]) (by rw [map_sub, map_sub, hh, hlam]) rfl
    exact sub_left_injective (show z - _ = z' - _ from this.trans (by rw [hlam]))

/-- A nonnegative `y` at the level of one end is a point of that end. -/
theorem exists_collarPoint_eq_of_end {y : U → ℝ} (hy : ∀ v, 0 ≤ y v)
    (hL : (Finset.univ.filter fun v => y v ≠ 0) = ∅ ∨
      (Finset.univ.filter fun v => y v ≠ 0) ∈ L.faces)
    {h : ℝ} (hh : h = 0 ∨ h = ∑ v, y v) :
    ∃ z, (∀ a, 0 ≤ z a) ∧
      (collarSupport z = ∅ ∨ collarSupport z ∈ (collar L L.faces singleton id).faces) ∧
      collarPoint z = y ∧ collarHeight z = h := by
  classical
  obtain ⟨e, he, hcar, hlev, hnoc⟩ : ∃ e : U → CollarVertex U U, Function.Injective e ∧
      (∀ v, (e v).carrier = {v}) ∧ (∀ v, y v * (e v).level = if h = 0 then 0 else y v) ∧
      ((∀ v w, e v ≠ top w) ∨ ∀ v w, e v ≠ bottom w) ∧ ∀ v τ, e v ≠ centre τ := by
    by_cases h0 : h = 0
    · exact ⟨bottom, bottom_injective, fun _ => rfl, fun _ => by simp [h0, level],
        Or.inl (by simp), by simp⟩
    · exact ⟨top, top_injective, fun _ => rfl, fun _ => by simp [h0, level],
        Or.inr (by simp), by simp⟩
  set z : CollarVertex U U → ℝ := ∑ v, Pi.single (e v) (y v) with hzd
  have hze : ∀ v, z (e v) = y v := fun v => by
    simp [hzd, Finset.sum_apply, Pi.single_apply, he.eq_iff]
  have hz0 : ∀ a, (∀ v, e v ≠ a) → z a = 0 := fun a ha => by
    simp [hzd, Finset.sum_apply, fun v => (ha v).symm]
  have hsupp : ∀ a, z a ≠ 0 → ∃ v, e v = a ∧ y v ≠ 0 := fun a ha => by
    by_cases h' : ∃ v, e v = a
    · obtain ⟨v, rfl⟩ := h'
      exact ⟨v, rfl, hze v ▸ ha⟩
    · exact absurd (hz0 a (not_exists.1 h')) ha
  refine ⟨z, fun a => ?_, ?_, ?_, ?_⟩
  · by_cases h' : ∃ v, e v = a
    · obtain ⟨v, rfl⟩ := h'
      exact (hze v).symm ▸ hy v
    · exact (hz0 a (not_exists.1 h')).ge
  · refine (collarSupport z).eq_empty_or_nonempty.imp id fun hne => mem_collar_self.2
      ⟨hne, ?_, fun u w hu hw => ?_, fun σ hσ => ?_⟩
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨v, -, hv⟩ := hsupp a (mem_collarSupport.1 ha)
      refine mem_faces_of_subset (hL.resolve_left fun h' => ?_) (fun u hu => ?_) ?_
      · exact Finset.notMem_empty v (h' ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
      · obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨w, rfl, hw⟩ := hsupp b (mem_collarSupport.1 hb)
        rw [hcar, Finset.mem_singleton] at hub
        simpa [hub] using hw
      · exact ⟨_, Finset.mem_biUnion.2 ⟨a, ha, a.carrier_nonempty.choose_spec⟩⟩
    · obtain ⟨v, hv, -⟩ := hsupp _ (mem_collarSupport.1 hu)
      obtain ⟨v', hv', -⟩ := hsupp _ (mem_collarSupport.1 hw)
      exact hnoc.1.elim (fun h' => h' v u hv) fun h' => h' v' w hv'
    · obtain ⟨v, hv, -⟩ := hsupp _ (mem_collarSupport.1 hσ)
      exact absurd hv (hnoc.2 v σ)
  · funext u
    simp [hzd, map_sum, collarPoint_single, Finset.sum_apply, weight, hcar]
  · simp only [hzd, map_sum, collarHeight_single, hlev]
    rcases hh with rfl | hh'
    · simp
    · split_ifs with h0
      · simp [h0]
      · exact hh'.symm

/-- **Every pair of coordinates and a level is reached.** -/
theorem exists_collarPoint_eq {y : U → ℝ} (hy : ∀ v, 0 ≤ y v)
    (hL : (Finset.univ.filter fun v => y v ≠ 0) = ∅ ∨
      (Finset.univ.filter fun v => y v ≠ 0) ∈ L.faces)
    {h : ℝ} (hh : h ∈ Set.Icc 0 (∑ v, y v)) :
    ∃ z, (∀ a, 0 ≤ z a) ∧
      (collarSupport z = ∅ ∨ collarSupport z ∈ (collar L L.faces singleton id).faces) ∧
      collarPoint z = y ∧ collarHeight z = h := by
  classical
  induction hn : (Finset.univ.filter fun v => y v ≠ 0).card using Nat.strong_induction_on
    generalizing y h with
  | _ n ih => ?_
  subst hn
  set S := Finset.univ.filter fun v => y v ≠ 0 with hS
  by_cases hend : h = 0 ∨ h = ∑ v, y v
  · exact exists_collarPoint_eq_of_end hy hL hend
  push Not at hend
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => hend.1 (le_antisymm
    (hh.2.trans (Finset.sum_nonpos fun v _ => le_of_eq (by
      by_contra hv
      exact Finset.notMem_empty v (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)))) hh.1)
  let σ : {σ : Finset U // σ.Nonempty} := ⟨S, hne⟩
  set lam := centreWeight y h σ with hlam
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hlam0 : 0 < lam := by
    refine lt_min (mul_pos hc ((Finset.lt_inf'_iff _).2 fun v hv => ?_)) (lt_min ?_ ?_)
    · exact (hy v).lt_of_ne' (Finset.mem_filter.1 hv).2
    · linarith [hh.1.lt_of_ne' hend.1]
    · linarith [hh.2.lt_of_ne hend.2]
  have hle : lam ≤ S.card * S.inf' hne y ∧ lam ≤ 2 * h ∧ lam ≤ 2 * (∑ v, y v - h) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set y' : U → ℝ := y - lam • (centre σ : CollarVertex U U).weight with hy'd
  have hy'v : ∀ v, y' v = if v ∈ S then y v - lam / S.card else y v := fun v => by
    by_cases hv : v ∈ S <;> simp [hy'd, weight, σ, hv, div_eq_mul_inv]
  have hy' : ∀ v, 0 ≤ y' v := fun v => by
    rw [hy'v]
    split_ifs with hv
    · rw [sub_nonneg, div_le_iff₀' hc]
      exact hle.1.trans (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) hc.le)
    · exact hy v
  have hsum : ∑ v, y' v = ∑ v, y v - lam := by
    simp [hy'd, Finset.sum_sub_distrib, ← Finset.mul_sum, CollarVertex.sum_weight]
  have hS' : (Finset.univ.filter fun v => y' v ≠ 0) ⊆ S := fun v hv => by
    by_contra h'
    rw [Finset.mem_filter, hy'v, if_neg h'] at hv
    exact h' (Finset.mem_filter.2 hv)
  have hL' := eq_empty_or_mem_of_subset hL hS'
  obtain ⟨z, hz, hzL, hzp, hzh⟩ : ∃ z, (∀ a, 0 ≤ z a) ∧
      (collarSupport z = ∅ ∨ collarSupport z ∈ (collar L L.faces singleton id).faces) ∧
      collarPoint z = y' ∧ collarHeight z = h - lam / 2 := by
    have hh' : h - lam / 2 ∈ Set.Icc 0 (∑ v, y' v) :=
      ⟨by linarith [hle.2.1], by linarith [hsum, hle.2.2]⟩
    by_cases hend' : h - lam / 2 = 0 ∨ h - lam / 2 = ∑ v, y' v
    · exact exists_collarPoint_eq_of_end hy' hL' hend'
    refine ih _ (Finset.card_lt_card ⟨hS', fun hsub => ?_⟩) hy' hL' hh' rfl
    push Not at hend'
    obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne y
    have hex : lam = S.card * S.inf' hne y := by
      refine (min_choice _ _).elim id fun h1 => ?_
      refine (min_choice (2 * h) (2 * (∑ v, y v - h))).elim (fun h2 => ?_) fun h2 => ?_
      · exact absurd (show h - lam / 2 = 0 by
          rw [hlam, centreWeight, h1, h2]; ring) hend'.1
      · exact absurd (show h - lam / 2 = ∑ v, y' v by
          rw [hsum, hlam, centreWeight, h1, h2]; ring) hend'.2
    refine (Finset.mem_filter.1 (hsub hv)).2 ?_
    rw [hy'v, if_pos hv, hex, hmin]
    field_simp
    ring
  have hsupS : ∀ a, z a ≠ 0 → a.carrier ⊆ S := fun a ha u hu => hS' (Finset.mem_filter.2
    ⟨Finset.mem_univ u, hzp ▸ (collarPoint_ne_zero_iff hz u).2
      (Finset.mem_biUnion.2 ⟨a, mem_collarSupport.2 ha, hu⟩)⟩)
  refine ⟨z + Pi.single (centre σ) lam,
    fun a => add_nonneg (hz a) (by by_cases ha : a = centre σ <;> simp [ha, hlam0.le]),
    Or.inr (mem_collar_self.2 ⟨?_, ?_, ?_, ?_⟩), ?_, ?_⟩
  · exact ⟨centre σ, mem_collarSupport.2 (by simpa using
      (add_pos_of_nonneg_of_pos (hz _) hlam0).ne')⟩
  · rw [show (collarSupport (z + Pi.single (centre σ) lam)).biUnion carrier = S from ?_]
    · exact hL.resolve_left hne.ne_empty
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun a ha => ?_) fun u hu =>
      Finset.mem_biUnion.2 ⟨centre σ, mem_collarSupport.2 (by simpa using
        (add_pos_of_nonneg_of_pos (hz _) hlam0).ne'), hu⟩
    by_cases hac : a = centre σ
    · exact hac ▸ subset_rfl
    · exact hsupS a (by simpa [hac] using ha)
  · intro u v hu hv
    have hu' : z (top u) ≠ 0 := by simpa using hu
    have hv' : z (bottom v) ≠ 0 := by simpa using hv
    exact (mem_collar_self.1 (hzL.resolve_left (Finset.ne_empty_of_mem
      (mem_collarSupport.2 hu')))).2.2.1 u v (mem_collarSupport.2 hu') (mem_collarSupport.2 hv')
  · intro τ hτ a ha
    by_cases hτσ : (centre τ : CollarVertex U U) = centre σ
    · refine Or.inl ?_
      rw [centre.inj hτσ]
      by_cases hac : a = centre σ
      · exact hac ▸ subset_rfl
      · exact hsupS a (by simpa [hac] using ha)
    · have hτ' : z (centre τ) ≠ 0 := by
        simpa [hτσ] using hτ
      by_cases hac : a = centre σ
      · exact Or.inr ⟨σ, hac, hsupS _ hτ'⟩
      · have ha' : z a ≠ 0 := by simpa [hac] using ha
        exact (mem_collar_self.1 (hzL.resolve_left (Finset.ne_empty_of_mem
          (mem_collarSupport.2 hτ')))).2.2.2 τ (mem_collarSupport.2 hτ') a
          (mem_collarSupport.2 ha')
  · rw [map_add, hzp, collarPoint_single, hy'd, sub_add_cancel]
  · rw [map_add, hzh, collarHeight_single]
    simp [level]
    ring

end Realisation

end PreAbstractSimplicialComplex
