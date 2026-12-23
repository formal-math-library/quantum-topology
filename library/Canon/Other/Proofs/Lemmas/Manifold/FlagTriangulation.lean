import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Mathlib.Data.Fintype.Quotient

/-!
# Triangulations from coherent families of simplices

Finitely many maps of the standard simplex into a space form a flag family if equal values come
from equal coordinates and then the maps agree on the whole face that carries them. This is what
the barycentric flags of a cell complex with identified cells give. The faces of the simplices up
to this agreement are ordered by inclusion, and the chains of this order triangulate the union of
the images: the barycentric subdivision of the family.

## Main definitions

* `Canon.IsFlagFamily`, `Canon.FlagFace`.
* `Canon.IsFlagFamily.triangulation`: the triangulation by chains of faces.

## Main results

* `Canon.eq_of_sum_smul_simplexBarycentre`: coordinates along chains of subsets are unique.
* `Canon.IsFlagFamily.triangulation_homeo_apply`: the homeomorphism read in any simplex above.
-/

noncomputable section

open Set Function

namespace Canon

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Coordinates along chains of subsets -/

theorem simplexBarycentre_mem_stdSimplex {s : Finset κ} (hs : s.Nonempty) :
    simplexBarycentre s ∈ closedSimplex s :=
  (simplexBarycentre_mem_openSimplex hs).1

/-- A coordinate of a combination of barycentres. -/
theorem sum_smul_simplexBarycentre_apply (a : Finset κ → ℝ) (k : κ) :
    (∑ s, a s • simplexBarycentre s) k = ∑ s with k ∈ s, a s / s.card := by
  rw [Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by
    by_cases hk : k ∈ s <;> simp [simplexBarycentre, hk, div_eq_mul_inv]

/-- A coordinate vanishes only if the weights of all sets with it do. -/
theorem sum_smul_simplexBarycentre_apply_eq_zero {a : Finset κ → ℝ} (ha : ∀ s, 0 ≤ a s) (k : κ) :
    (∑ s, a s • simplexBarycentre s) k = 0 ↔ ∀ s, k ∈ s → a s = 0 := by
  rw [sum_smul_simplexBarycentre_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ => div_nonneg (ha s) (Nat.cast_nonneg _)]
  refine forall_congr' fun s => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_eq_zero_iff, Nat.cast_eq_zero]
  exact imp_congr_right fun hk => or_iff_left (Finset.card_ne_zero_of_mem hk)

/-- Changing one weight changes the combination by that barycentre. -/
theorem sum_update_smul_simplexBarycentre (a : Finset κ → ℝ) (J : Finset κ) (r : ℝ) :
    ∑ s, update a J r s • simplexBarycentre s =
      (∑ s, a s • simplexBarycentre s) + (r - a J) • simplexBarycentre J := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single J]
  · rw [update_self, sub_smul]
  · intro s _ hs
    rw [update_of_ne hs, sub_self]
  · simp

/-- The weight of the largest set of a chain is its least coordinate, times its size. -/
theorem exists_apply_eq_div_card {a : Finset κ → ℝ} (ha : ∀ s, 0 ≤ a s)
    (hc : IsChain (· ⊆ ·) {s | a s ≠ 0}) {J : Finset κ} (hJ : J.Nonempty)
    (hsupp : ∀ k, k ∈ J ↔ (∑ s, a s • simplexBarycentre s) k ≠ 0) :
    (∀ k ∈ J, a J / J.card ≤ (∑ s, a s • simplexBarycentre s) k) ∧
      ∃ k ∈ J, (∑ s, a s • simplexBarycentre s) k = a J / J.card := by
  classical
  have hsub : ∀ s, a s ≠ 0 → s ⊆ J := fun s hs k hk =>
    (hsupp k).2 fun h0 => hs ((sum_smul_simplexBarycentre_apply_eq_zero ha k).1 h0 s hk)
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [sum_smul_simplexBarycentre_apply]
    exact Finset.single_le_sum (f := fun s : Finset κ => a s / s.card)
      (fun s _ => div_nonneg (ha s) (Nat.cast_nonneg _)) (by simp [hk])
  -- the sets other than `J` leave out a point of `J`
  obtain ⟨k, hk, hout⟩ : ∃ k ∈ J, ∀ s, a s ≠ 0 → s ≠ J → k ∉ s := by
    rcases (Finset.univ.filter fun s => a s ≠ 0 ∧ s ≠ J).eq_empty_or_nonempty with hA | hA
    · obtain ⟨k, hk⟩ := hJ
      exact ⟨k, hk, fun s hs hsJ => absurd ⟨hs, hsJ⟩
        (Finset.filter_eq_empty_iff.1 hA (Finset.mem_univ s))⟩
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ Finset.card hA
      obtain ⟨hm₀, hmJ⟩ := (Finset.mem_filter.1 hm).2
      obtain ⟨k, hk, hkm⟩ := Finset.exists_of_ssubset ((hsub m hm₀).ssubset_of_ne hmJ)
      refine ⟨k, hk, fun s hs hsJ hks => hkm ?_⟩
      rcases hc.total hs hm₀ with h | h
      · exact h hks
      · exact (Finset.eq_of_subset_of_card_le h
          (hmax s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs, hsJ⟩))).symm ▸ hks
  refine ⟨k, hk, ?_⟩
  rw [sum_smul_simplexBarycentre_apply]
  refine Finset.sum_eq_single_of_mem (f := fun s : Finset κ => a s / s.card) J (by simp [hk])
    fun s hs hsJ => ?_
  have : a s = 0 := by_contra fun h0 => hout s h0 hsJ (Finset.mem_filter.1 hs).2
  simp [this]

/-- Weights on chains of non-empty subsets are fixed by the point they give. -/
theorem eq_of_sum_smul_simplexBarycentre {a b : Finset κ → ℝ} (ha : ∀ s, 0 ≤ a s)
    (hb : ∀ s, 0 ≤ b s) (ha' : IsChain (· ⊆ ·) {s | a s ≠ 0}) (hb' : IsChain (· ⊆ ·) {s | b s ≠ 0})
    (ha₀ : a ∅ = 0) (hb₀ : b ∅ = 0)
    (h : ∑ s, a s • simplexBarycentre s = ∑ s, b s • simplexBarycentre s) : a = b := by
  classical
  induction hn : (Finset.univ.filter fun k => (∑ s, a s • simplexBarycentre s) k ≠ 0).card using
    Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  set J := Finset.univ.filter fun k => (∑ s, a s • simplexBarycentre s) k ≠ 0
  have hJa : ∀ k, k ∈ J ↔ (∑ s, a s • simplexBarycentre s) k ≠ 0 := fun k => by simp [J]
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · have h0 : ∀ k, (∑ s, a s • simplexBarycentre s) k = 0 := fun k => by
      simpa [hJ] using hJa k
    funext s
    rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · rw [ha₀, hb₀]
    · rw [(sum_smul_simplexBarycentre_apply_eq_zero ha k).1 (h0 k) s hk,
        (sum_smul_simplexBarycentre_apply_eq_zero hb k).1 (h ▸ h0 k) s hk]
  obtain ⟨hale, k, hk, hak⟩ := exists_apply_eq_div_card ha ha' hJ hJa
  obtain ⟨hble, l, hl, hbl⟩ := exists_apply_eq_div_card hb hb' hJ fun k => h ▸ hJa k
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hJb : b J = a J := by
    have e₁ := hale l hl
    have e₂ := hble k hk
    rw [h, hbl] at e₁
    rw [← h, hak] at e₂
    exact (div_left_inj' hc.ne').1 (le_antisymm e₂ e₁)
  have hnn : ∀ c : Finset κ → ℝ, (∀ s, 0 ≤ c s) → ∀ s, 0 ≤ update c J 0 s := fun c hc' s => by
    by_cases hs : s = J <;> simp [hs, hc' s]
  have hsub : ∀ (c : Finset κ → ℝ) s, update c J 0 s ≠ 0 → c s ≠ 0 := fun c s hs h0 => hs <| by
    by_cases e : s = J <;> simp [e, h0]
  have hJ₀ : (∅ : Finset κ) ≠ J := hJ.ne_empty.symm
  have hrec := ih (Finset.univ.filter fun i =>
      (∑ s, update a J 0 s • simplexBarycentre s) i ≠ 0).card ?_ (hnn a ha) (hnn b hb)
    (ha'.mono fun s => hsub a s) (hb'.mono fun s => hsub b s)
    (by rw [update_of_ne hJ₀, ha₀]) (by rw [update_of_ne hJ₀, hb₀])
    (by rw [sum_update_smul_simplexBarycentre, sum_update_smul_simplexBarycentre, h, hJb]) rfl
  · funext s
    by_cases hs : s = J
    · rw [hs, hJb]
    · simpa [update_of_ne hs] using congrFun hrec s
  · rw [← hn]
    have hle : (Finset.univ.filter fun i =>
        (∑ s, update a J 0 s • simplexBarycentre s) i ≠ 0) ⊆ J := fun i hi => by
      refine (hJa i).2 fun h0 => (Finset.mem_filter.1 hi).2 ?_
      refine (sum_smul_simplexBarycentre_apply_eq_zero (hnn a ha) i).2 fun s his => ?_
      by_contra hs
      exact hsub a s hs ((sum_smul_simplexBarycentre_apply_eq_zero ha i).1 h0 s his)
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hle).2
      ⟨k, hk, fun hk' => (Finset.mem_filter.1 hk').2 ?_⟩)
    · rw [sum_update_smul_simplexBarycentre]
      simp [hak, simplexBarycentre, hk, div_eq_mul_inv]

/-- Every point with non-negative coordinates has weights on a chain of non-empty sets of
coordinates that are positive at it. -/
theorem exists_sum_smul_simplexBarycentre {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∃ a : Finset κ → ℝ, (∀ s, 0 ≤ a s) ∧ IsChain (· ⊆ ·) {s | a s ≠ 0} ∧
      (∀ s, a s ≠ 0 → s.Nonempty ∧ ∀ k ∈ s, x k ≠ 0) ∧
      ∑ s, a s • simplexBarycentre s = x := by
  classical
  induction hn : (Finset.univ.filter fun k => x k ≠ 0).card using Nat.strong_induction_on
    generalizing x with
  | _ n ih =>
  set J := Finset.univ.filter fun k => x k ≠ 0
  have hJ' : ∀ k, k ∈ J ↔ x k ≠ 0 := fun k => by simp [J]
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · refine ⟨0, fun _ => le_rfl, by simp [IsChain], by simp, funext fun k => ?_⟩
    simpa [hJ, eq_comm] using hJ' k
  obtain ⟨m, hm, hmin⟩ := J.exists_min_image x hJ
  set y := x - (x m * J.card) • simplexBarycentre J
  have hval : ∀ k, y k = if k ∈ J then x k - x m else x k := fun k => by
    by_cases hk : k ∈ J
    · simp [y, simplexBarycentre, hk,
        mul_inv_cancel_right₀
          (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hk) : (J.card : ℝ) ≠ 0)]
    · simp [y, simplexBarycentre, hk]
  have hy : ∀ k, 0 ≤ y k := fun k => by
    rw [hval]; split_ifs with hk
    exacts [sub_nonneg.2 (hmin k hk), hx k]
  have hsupp : ∀ k, y k ≠ 0 → k ∈ J ∧ k ≠ m := by
    intro k hk
    rw [hval] at hk
    refine ⟨by_contra fun hkJ => hk ?_, fun h => hk ?_⟩
    · rw [if_neg hkJ]; exact not_not.1 (mt (hJ' k).2 hkJ)
    · rw [if_pos (h ▸ hm), h, sub_self]
  obtain ⟨a, ha, hc, hs, he⟩ := ih (Finset.univ.filter fun k => y k ≠ 0).card
    (hn ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi =>
      (hsupp i (Finset.mem_filter.1 hi).2).1).2
        ⟨m, hm, fun h => (hsupp m (Finset.mem_filter.1 h).2).2 rfl⟩)) hy rfl
  have hsub : ∀ s, a s ≠ 0 → s ⊆ J ∧ s ≠ J := fun s hs0 =>
    ⟨fun k hk => (hsupp k ((hs s hs0).2 k hk)).1,
      fun e => (hsupp m ((hs s hs0).2 m (e ▸ hm))).2 rfl⟩
  have haJ : a J = 0 := by_contra fun h0 => (hsub J h0).2 rfl
  refine ⟨update a J (x m * J.card), fun s => ?_, ?_, fun s hs0 => ?_, ?_⟩
  · by_cases e : s = J <;> simp [e, ha s, mul_nonneg (hx m) (Nat.cast_nonneg _)]
  · refine (hc.insert fun s hs0 _ => Or.inr (hsub s hs0).1).mono fun s hs0 => ?_
    by_cases e : s = J
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using hs0)
  · by_cases e : s = J
    · exact e ▸ ⟨hJ, fun k hk => (hJ' k).1 hk⟩
    · rw [update_of_ne e] at hs0
      exact ⟨(hs s hs0).1, fun k hk => (hJ' k).1 ((hsub s hs0).1 hk)⟩
  · rw [sum_update_smul_simplexBarycentre, haJ, sub_zero, he, sub_add_cancel]

/-! ### Flag families and their faces -/

variable {ι Y : Type*}

/-- A family of maps of the standard simplex that are continuous, where equal values come from
equal coordinates and the maps then agree on the face that carries them. -/
structure IsFlagFamily [TopologicalSpace Y] (Φ : ι → (κ → ℝ) → Y) : Prop where
  /-- The maps are continuous on the simplex. -/
  continuousOn : ∀ i, ContinuousOn (Φ i) (stdSimplex ℝ κ)
  /-- Equal values have equal coordinates. -/
  coord_eq : ∀ i j, ∀ x ∈ stdSimplex ℝ κ, ∀ y ∈ stdSimplex ℝ κ, Φ i x = Φ j y → x = y
  /-- Two maps that agree at an inner point of a face agree on the face. -/
  eqOn : ∀ i j s, ∀ x ∈ openSimplex s, Φ i x = Φ j x → EqOn (Φ i) (Φ j) (closedSimplex s)

variable (Φ : ι → (κ → ℝ) → Y)

/-- A simplex with a face of it. -/
abbrev FacedSimplex (ι κ : Type*) := ι × {s : Finset κ // s.Nonempty}

/-- Faces are the same if their labels are and the maps agree on them. -/
def flagFaceSetoid : Setoid (FacedSimplex ι κ) where
  r p q := p.2 = q.2 ∧ EqOn (Φ p.1) (Φ q.1) (closedSimplex p.2.1)
  iseqv :=
    { refl := fun _ => ⟨rfl, eqOn_refl _ _⟩
      symm := fun {_ _} h => ⟨h.1.symm, h.1 ▸ h.2.symm⟩
      trans := fun {_ _ _} h h' => ⟨h.1.trans h'.1, h.2.trans (h.1 ▸ h'.2)⟩ }

/-- The faces of a family of simplices. -/
def FlagFace : Type _ :=
  Quotient (flagFaceSetoid Φ)

instance [Finite ι] : Finite (FlagFace Φ) :=
  Quotient.finite _

namespace FlagFace

/-- The face of a simplex with given labels. -/
def mk (i : ι) (s : Finset κ) (hs : s.Nonempty) : FlagFace Φ :=
  Quotient.mk _ (i, ⟨s, hs⟩)

variable {Φ}

/-- The labels of a face. -/
def labels (v : FlagFace Φ) : Finset κ :=
  Quotient.lift (s := flagFaceSetoid Φ) (fun p => p.2.1) (fun _ _ h => congrArg Subtype.val h.1) v

/-- One simplex with the face. -/
def owner (v : FlagFace Φ) : ι :=
  (Quotient.out (s := flagFaceSetoid Φ) v).1

omit [DecidableEq κ] in
@[simp]
theorem labels_mk (i : ι) (s : Finset κ) (hs : s.Nonempty) : (mk Φ i s hs).labels = s :=
  rfl

omit [DecidableEq κ] in
theorem labels_nonempty (v : FlagFace Φ) : v.labels.Nonempty := by
  induction v using Quotient.inductionOn with | _ p => exact p.2.2

omit [DecidableEq κ] in
theorem mk_owner (v : FlagFace Φ) : mk Φ v.owner v.labels v.labels_nonempty = v := by
  have h : Quotient.mk (flagFaceSetoid Φ) (Quotient.out (s := flagFaceSetoid Φ) v) = v :=
    Quotient.out_eq v
  have hl : v.labels = (Quotient.out (s := flagFaceSetoid Φ) v).2.1 :=
    congrArg (labels (Φ := Φ)) h.symm
  refine Eq.trans (Quotient.sound ?_) h
  exact ⟨Subtype.ext hl, eqOn_refl _ _⟩

omit [DecidableEq κ] in
theorem eqOn_owner (i : ι) (s : Finset κ) (hs : s.Nonempty) :
    EqOn (Φ (mk Φ i s hs).owner) (Φ i) (closedSimplex s) :=
  (Quotient.exact (s := flagFaceSetoid Φ) (mk_owner (mk Φ i s hs))).2

omit [DecidableEq κ] in
theorem mk_eq_mk {i j : ι} {s : Finset κ} (hs : s.Nonempty) :
    mk Φ i s hs = mk Φ j s hs ↔ EqOn (Φ i) (Φ j) (closedSimplex s) :=
  ⟨fun h => (Quotient.exact (s := flagFaceSetoid Φ) h).2, fun h => Quotient.sound ⟨rfl, h⟩⟩

/-- One face is a face of another. -/
instance : LE (FlagFace Φ) :=
  ⟨fun v w => v.labels ⊆ w.labels ∧ EqOn (Φ v.owner) (Φ w.owner) (closedSimplex v.labels)⟩

instance : PartialOrder (FlagFace Φ) where
  le_refl v := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans (h'.2.mono (closedSimplex_mono h.1))⟩
  le_antisymm v w h h' := by
    have e : v.labels = w.labels := Finset.Subset.antisymm h.1 h'.1
    rw [← mk_owner v, ← mk_owner w]
    exact Quotient.sound ⟨Subtype.ext e, h.2⟩

omit [DecidableEq κ] in
theorem le_mk_iff {v : FlagFace Φ} {i : ι} {t : Finset κ} (ht : t.Nonempty) :
    v ≤ mk Φ i t ht ↔ v.labels ⊆ t ∧ EqOn (Φ v.owner) (Φ i) (closedSimplex v.labels) :=
  ⟨fun h => ⟨h.1, h.2.trans ((eqOn_owner i t ht).mono (closedSimplex_mono h.1))⟩,
    fun h => ⟨h.1, h.2.trans ((eqOn_owner i t ht).mono (closedSimplex_mono h.1)).symm⟩⟩

omit [DecidableEq κ] in
theorem mk_le_mk (i : ι) {s t : Finset κ} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) :
    mk Φ i s hs ≤ mk Φ i t ht :=
  (le_mk_iff ht).2 ⟨h, eqOn_owner i s hs⟩

omit [DecidableEq κ] in
/-- The faces below a given one have different labels. -/
theorem eq_of_le_of_labels_eq {u v w : FlagFace Φ} (hu : u ≤ w) (hv : v ≤ w)
    (h : u.labels = v.labels) : u = v := by
  rw [← mk_owner u, ← mk_owner v]
  exact Quotient.sound ⟨Subtype.ext h, hu.2.trans (hv.2.symm.mono (closedSimplex_mono h.le))⟩

end FlagFace

/-! ### The triangulation -/

variable [Finite ι]

/-- The number of faces. -/
abbrev numFlagFaces : ℕ :=
  Nat.card (FlagFace Φ)

/-- The face with a number. -/
def faceOf : Fin (numFlagFaces Φ) ≃ FlagFace Φ :=
  (Finite.equivFin _).symm

/-- The complex of chains of faces. -/
def flagComplex : AbstractSimplicialComplex (Fin (numFlagFaces Φ)) where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (faceOf Φ '' s)}
  isRelLowerSet_faces {s} hs :=
    ⟨hs.1, fun t hts ht => ⟨ht, hs.2.mono (image_mono (Finset.coe_subset.2 hts))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp [IsChain]⟩

/-- The coordinates in the simplices of a point with weights on the faces. -/
def flagCoord (x : Fin (numFlagFaces Φ) → ℝ) : κ → ℝ :=
  ∑ v, x v • simplexBarycentre (faceOf Φ v).labels

theorem flagCoord_mem {x : Fin (numFlagFaces Φ) → ℝ} (hx : x ∈ stdSimplex ℝ _) {t : Finset κ}
    (h : ∀ v, x v ≠ 0 → (faceOf Φ v).labels ⊆ t) : flagCoord Φ x ∈ closedSimplex t := by
  refine ⟨(convex_stdSimplex ℝ κ).sum_mem (fun v _ => hx.1 v) hx.2 fun v _ =>
    (simplexBarycentre_mem_stdSimplex (faceOf Φ v).labels_nonempty).1, fun k hk => ?_⟩
  rw [flagCoord, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : x v = 0
  · simp [hv]
  · simp [simplexBarycentre, show k ∉ (faceOf Φ v).labels from fun hkv => hk (h v hv hkv)]

theorem flagCoord_mem_open {x : Fin (numFlagFaces Φ) → ℝ} (hx : x ∈ stdSimplex ℝ _)
    {w : Fin (numFlagFaces Φ)} (hw : x w ≠ 0)
    (h : ∀ v, x v ≠ 0 → faceOf Φ v ≤ faceOf Φ w) :
    flagCoord Φ x ∈ openSimplex (faceOf Φ w).labels := by
  refine ⟨flagCoord_mem Φ hx fun v hv => (h v hv).1, fun k hk => ?_⟩
  rw [flagCoord, Finset.sum_apply]
  refine Finset.sum_pos' (fun v _ => ?_) ⟨w, Finset.mem_univ w, ?_⟩
  · have := hx.1 v
    simp only [Pi.smul_apply, smul_eq_mul, simplexBarycentre]
    split_ifs <;> positivity
  · have := (hx.1 w).lt_of_ne' hw
    have := (faceOf Φ w).labels_nonempty.card_pos
    simp only [Pi.smul_apply, smul_eq_mul, simplexBarycentre, hk, if_true]
    positivity

omit [DecidableEq κ] in
/-- A finite chain has a largest member. -/
theorem exists_greatest_of_mem_flagComplex {s : Finset (Fin (numFlagFaces Φ))}
    (hs : s ∈ (flagComplex Φ).faces) : ∃ w ∈ s, ∀ v ∈ s, faceOf Φ v ≤ faceOf Φ w := by
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image (fun v => (faceOf Φ v).labels.card) hs.1
  refine ⟨w, hw, fun v hv => ?_⟩
  rcases hs.2.total (mem_image_of_mem _ hv) (mem_image_of_mem _ hw) with h | h
  · exact h
  · rw [FlagFace.eq_of_le_of_labels_eq le_rfl h
      (Finset.eq_of_subset_of_card_le h.1 (hmax v hv)).symm]

omit [DecidableEq κ] in
theorem exists_top (x : geometricRealization (flagComplex Φ)) :
    ∃ w, x.1 w ≠ 0 ∧ ∀ v, x.1 v ≠ 0 → faceOf Φ v ≤ faceOf Φ w := by
  classical
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  have hsupp : ∀ v, x.1 v ≠ 0 → v ∈ s := fun v hv => by_contra fun h => hv (hx.2 v h)
  have hne : (s.filter fun v => x.1 v ≠ 0).Nonempty := by
    by_contra h
    exact zero_ne_one (α := ℝ) ((Finset.sum_eq_zero fun v _ => by_contra fun hv =>
      h ⟨v, Finset.mem_filter.2 ⟨hsupp v hv, hv⟩⟩).symm.trans hx.1.2)
  obtain ⟨w, hw, htop⟩ := exists_greatest_of_mem_flagComplex Φ
    (((flagComplex Φ).isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) hne)
  exact ⟨w, (Finset.mem_filter.1 hw).2, fun v hv =>
    htop v (Finset.mem_filter.2 ⟨hsupp v hv, hv⟩)⟩

/-- The map of the realisation: in the largest face of a point, at its coordinates. -/
def flagRealise (x : geometricRealization (flagComplex Φ)) : Y :=
  Φ (faceOf Φ (exists_top Φ x).choose).owner (flagCoord Φ x.1)

omit [DecidableEq κ] in
theorem mem_stdSimplex_of_mem (x : geometricRealization (flagComplex Φ)) :
    x.1 ∈ stdSimplex ℝ _ := by
  obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2
  exact hx.1

/-- The map read in any simplex above the faces of a point. -/
theorem flagRealise_eq (x : geometricRealization (flagComplex Φ)) {i : ι} {t : Finset κ}
    (ht : t.Nonempty) (h : ∀ v, x.1 v ≠ 0 → faceOf Φ v ≤ FlagFace.mk Φ i t ht) :
    flagRealise Φ x = Φ i (flagCoord Φ x.1) :=
  ((FlagFace.le_mk_iff ht).1 (h _ (exists_top Φ x).choose_spec.1)).2
    (flagCoord_mem Φ (mem_stdSimplex_of_mem Φ x) fun v hv =>
      ((exists_top Φ x).choose_spec.2 v hv).1)

theorem range_flagRealise : range (flagRealise Φ) = ⋃ i, Φ i '' stdSimplex ℝ κ := by
  classical
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (flagCoord_mem Φ (mem_stdSimplex_of_mem Φ x) (t := Finset.univ)
        fun _ _ => Finset.subset_univ _).1⟩
  · simp only [iUnion_subset_iff, image_subset_iff]
    intro i z hz
    obtain ⟨a, ha, hc, hne, hsum⟩ := exists_sum_smul_simplexBarycentre hz.1
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.2.symm ▸ one_ne_zero :
      ∑ k, z k ≠ 0)
    have huniv : (Finset.univ : Finset κ).Nonempty := ⟨k₀, Finset.mem_univ _⟩
    set top := FlagFace.mk Φ i Finset.univ huniv
    -- the weight of a face below the simplex is that of its labels
    let x : Fin (numFlagFaces Φ) → ℝ := fun v =>
      if faceOf Φ v ≤ top then a (faceOf Φ v).labels else 0
    have hsupp : ∀ v, x v ≠ 0 → faceOf Φ v ≤ top ∧ a (faceOf Φ v).labels ≠ 0 := by
      intro v hv
      by_cases h' : faceOf Φ v ≤ top
      · exact ⟨h', by simpa [x, h'] using hv⟩
      · exact absurd (if_neg h') hv
    have key : ∀ f : Finset κ → ℝ, (∀ t, a t = 0 → f t = 0) →
        ∑ v, (if faceOf Φ v ≤ top then f (faceOf Φ v).labels else 0) = ∑ t, f t := by
      intro f hf
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun v _ _ => (faceOf Φ v).labels)
        (fun v _ _ => Finset.mem_univ _)
        (fun v hv _ w hw _ e => (faceOf Φ).injective (FlagFace.eq_of_le_of_labels_eq
          (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 e)) (fun t _ ht => ?_)
        fun v _ _ => rfl
      have hat : a t ≠ 0 := fun h0 => ht (hf t h0)
      obtain ⟨htn, -⟩ := hne t hat
      refine ⟨(faceOf Φ).symm (FlagFace.mk Φ i t htn), ?_, ?_, by simp⟩
      · simpa using FlagFace.mk_le_mk i htn huniv (Finset.subset_univ t)
      · simpa using ht
    have hx1 : ∑ v, x v = 1 := by
      rw [key a fun t ht => ht, ← hz.2, ← hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases eq_or_ne (a t) 0 with h0 | h0
      · simp [h0]
      · rw [← Finset.mul_sum, (simplexBarycentre_mem_stdSimplex (hne t h0).1).1.2, mul_one]
    have hxR : x ∈ geometricRealization (flagComplex Φ) := by
      have hne' : (Finset.univ.filter fun v => x v ≠ 0).Nonempty := by
        obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.symm ▸ one_ne_zero :
          ∑ v, x v ≠ 0)
        exact ⟨v, by simp [hv]⟩
      refine mem_iUnion₂.2 ⟨Finset.univ.filter fun v => x v ≠ 0, ⟨hne', ?_⟩,
        ⟨⟨fun v => ?_, hx1⟩, fun v hv => by simpa using hv⟩⟩
      · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
        obtain ⟨hvt, hva⟩ := hsupp v (by simpa using hv)
        obtain ⟨hwt, hwa⟩ := hsupp w (by simpa using hw)
        rcases hc.total (mem_ofPred.2 hva) (mem_ofPred.2 hwa) with e | e
        · exact Or.inl ⟨e, hvt.2.trans (hwt.2.mono (closedSimplex_mono e)).symm⟩
        · exact Or.inr ⟨e, hwt.2.trans (hvt.2.mono (closedSimplex_mono e)).symm⟩
      · simp only [x]; split_ifs <;> simp [ha]
    refine ⟨⟨x, hxR⟩, ?_⟩
    rw [flagRealise_eq Φ ⟨x, hxR⟩ huniv fun v hv => (hsupp v hv).1]
    congr 1
    funext k
    rw [← hsum, flagCoord]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, ite_mul, zero_mul]
    exact key (fun t => a t * simplexBarycentre t k) fun t ht => by simp [ht]

variable {Φ} [TopologicalSpace Y]

namespace IsFlagFamily

variable (h : IsFlagFamily Φ)
include h

theorem continuous_flagRealise : Continuous (flagRealise Φ) := by
  classical
  rw [← continuousOn_univ]
  have hcov : (univ : Set (geometricRealization (flagComplex Φ))) =
      ⋃ s : (flagComplex Φ).faces, Subtype.val ⁻¹' closedSimplex s.1 := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  rw [hcov]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun s =>
    (isClosed_closedSimplex s.1).preimage continuous_subtype_val) fun s => ?_
  obtain ⟨w, -, hw⟩ := exists_greatest_of_mem_flagComplex Φ s.2
  refine ContinuousOn.congr (f := fun x => Φ (faceOf Φ w).owner (flagCoord Φ x.1)) ?_ fun x hx => ?_
  · refine (h.continuousOn _).comp ?_ fun x _ => (flagCoord_mem Φ (mem_stdSimplex_of_mem Φ x)
      (t := Finset.univ) fun _ _ => Finset.subset_univ _).1
    exact (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const).continuousOn
  · refine flagRealise_eq Φ x (faceOf Φ w).labels_nonempty fun v hv => ?_
    rw [FlagFace.mk_owner]
    exact hw v (by_contra fun hvs => hv (hx.2 v hvs))

theorem injective_flagRealise : Injective (flagRealise Φ) := by
  classical
  intro x y he
  obtain ⟨hw, hwle⟩ := (exists_top Φ x).choose_spec
  obtain ⟨hu, hule⟩ := (exists_top Φ y).choose_spec
  set w := (exists_top Φ x).choose
  set u := (exists_top Φ y).choose
  have hxo := flagCoord_mem_open Φ (mem_stdSimplex_of_mem Φ x) hw hwle
  have hyo := flagCoord_mem_open Φ (mem_stdSimplex_of_mem Φ y) hu hule
  have hc := h.coord_eq _ _ _ hxo.1.1 _ hyo.1.1 he
  have hl : (faceOf Φ w).labels = (faceOf Φ u).labels := eq_of_mem_openSimplex hxo (hc ▸ hyo)
  have he' : faceOf Φ u = faceOf Φ w := by
    rw [← FlagFace.mk_owner (faceOf Φ u), ← FlagFace.mk_owner (faceOf Φ w)]
    refine Quotient.sound ⟨Subtype.ext hl.symm, ?_⟩
    refine h.eqOn _ _ _ _ (hl ▸ hxo) ?_
    change Φ (faceOf Φ u).owner (flagCoord Φ x.1) = Φ (faceOf Φ w).owner (flagCoord Φ x.1)
    change Φ (faceOf Φ w).owner (flagCoord Φ x.1) = Φ (faceOf Φ u).owner (flagCoord Φ y.1) at he
    rw [he, hc]
  -- the weights on the labels of the faces
  let a : geometricRealization (flagComplex Φ) → Finset κ → ℝ := fun z t =>
    ∑ v with (faceOf Φ v).labels = t, z.1 v
  have hsum : ∀ z, ∑ t, a z t • simplexBarycentre t = flagCoord Φ z.1 := by
    intro z
    rw [flagCoord, ← Finset.sum_fiberwise Finset.univ (fun v => (faceOf Φ v).labels)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]
  have hpos : ∀ z t, 0 ≤ a z t := fun z t =>
    Finset.sum_nonneg fun v _ => (mem_stdSimplex_of_mem Φ z).1 v
  have hsome : ∀ z t, a z t ≠ 0 → ∃ v, z.1 v ≠ 0 ∧ (faceOf Φ v).labels = t := by
    intro z t hz
    obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨v, hv0, (Finset.mem_filter.1 hv).2⟩
  have hchain : ∀ z, IsChain (· ⊆ ·) {t | a z t ≠ 0} := by
    intro z t₁ h₁ t₂ h₂ _
    obtain ⟨v₁, hv₁, rfl⟩ := hsome z _ h₁
    obtain ⟨v₂, hv₂, rfl⟩ := hsome z _ h₂
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
    exact (hs.2.total (mem_image_of_mem _ (by_contra fun hh => hv₁ (hz.2 _ hh) : v₁ ∈ (s : Set _)))
      (mem_image_of_mem _ (by_contra fun hh => hv₂ (hz.2 _ hh)))).imp (·.1) (·.1)
  have hzero : ∀ z, a z ∅ = 0 := fun z => Finset.sum_eq_zero fun v hv =>
    absurd (Finset.mem_filter.1 hv).2 (faceOf Φ v).labels_nonempty.ne_empty
  have hab := eq_of_sum_smul_simplexBarycentre (hpos x) (hpos y) (hchain x) (hchain y) (hzero x)
    (hzero y) (by rw [hsum, hsum, hc])
  -- below the largest face the labels determine the face
  have hread : ∀ z : geometricRealization (flagComplex Φ),
      (∀ v, z.1 v ≠ 0 → faceOf Φ v ≤ faceOf Φ w) → ∀ v, z.1 v =
        if faceOf Φ v ≤ faceOf Φ w then a z (faceOf Φ v).labels else 0 := by
    intro z hz v
    split_ifs with hv
    · refine (Finset.sum_eq_single_of_mem v (by simp)
        fun v' hv' hne => by_contra fun h0 => hne ?_).symm
      exact (faceOf Φ).injective
        (FlagFace.eq_of_le_of_labels_eq (hz v' h0) hv (Finset.mem_filter.1 hv').2)
    · exact by_contra fun h0 => hv (hz v h0)
  refine Subtype.ext (funext fun v => ?_)
  rw [hread x hwle v, hread y (fun v hv => he' ▸ hule v hv) v, hab]

variable [T2Space Y] {K : Set Y} (hK : ⋃ i, Φ i '' stdSimplex ℝ κ = K)

/-- The triangulation of the union of the simplices by chains of faces. -/
def triangulation : Triangulation K where
  numVertices := numFlagFaces Φ
  complex := flagComplex Φ
  homeo :=
    haveI := isCompact_iff_compactSpace.1
      (show IsCompact (geometricRealization (flagComplex Φ)) from
      (Set.toFinite (flagComplex Φ).faces).isCompact_biUnion fun s _ =>
        (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun _ hx => hx.1)
    ((h.continuous_flagRealise.subtype_mk
        fun x => hK ▸ range_flagRealise Φ ▸ mem_range_self x : Continuous fun x =>
          (⟨flagRealise Φ x, hK ▸ range_flagRealise Φ ▸ mem_range_self x⟩ : K)))
        |>.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨fun _ _ e => h.injective_flagRealise (Subtype.ext_iff.1 e),
        fun ⟨y, hy⟩ => by
          obtain ⟨x, rfl⟩ : y ∈ range (flagRealise Φ) := by rwa [range_flagRealise Φ, hK]
          exact ⟨x, rfl⟩⟩)

@[simp]
theorem triangulation_homeo_apply (x : geometricRealization (flagComplex Φ)) :
    ((h.triangulation hK).homeo x : Y) = flagRealise Φ x :=
  rfl

/-- A simplex whose faces lie below one face lies in it. -/
theorem triangulation_simplex_subset {s : Finset (Fin (numFlagFaces Φ))} {i : ι} {t : Finset κ}
    (ht : t.Nonempty) (hs : ∀ v ∈ s, faceOf Φ v ≤ FlagFace.mk Φ i t ht) :
    Subtype.val '' (h.triangulation hK).simplex s ⊆ Φ i '' closedSimplex t := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hv : ∀ v, x.1 v ≠ 0 → v ∈ s := fun v hv => by_contra fun hvs => hv (hx.2 v hvs)
  refine ⟨flagCoord Φ x.1, flagCoord_mem Φ (mem_stdSimplex_of_mem Φ x) fun v hv' =>
    (hs v (hv v hv')).1, ?_⟩
  exact (flagRealise_eq Φ x ht fun v hv' => hs v (hv v hv')).symm

end IsFlagFamily

/-! ### Families inside families -/

section

omit [DecidableEq κ]

variable {κ' : Type*} [Fintype κ'] (e : κ' ↪ κ)

theorem extend_mem_closedSimplex [DecidableEq κ] {x : κ' → ℝ} {s : Finset κ'}
    (hx : x ∈ closedSimplex s) : extend e x 0 ∈ closedSimplex (s.map e) := by
  have hout : ∀ k, k ∉ range e → extend e x 0 k = 0 := fun k hk =>
    extend_apply' x (0 : κ → ℝ) k fun ⟨a, ha⟩ => hk ⟨a, ha⟩
  refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
  · by_cases hk : k ∈ range e
    · obtain ⟨a, rfl⟩ := hk
      rw [e.injective.extend_apply]
      exact hx.1.1 a
    · rw [hout k hk]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun k _ hk => hout k
      (by simpa using hk), Finset.sum_map]
    simp only [e.injective.extend_apply, hx.1.2]
  · by_cases hk' : k ∈ range e
    · obtain ⟨a, rfl⟩ := hk'
      rw [e.injective.extend_apply]
      exact hx.2 a fun h => hk (Finset.mem_map_of_mem _ h)
    · exact hout k hk'

theorem exists_extend_eq [DecidableEq κ] {z : κ → ℝ} {s : Finset κ'}
    (hz : z ∈ closedSimplex (s.map e)) : ∃ x ∈ closedSimplex s, extend e x 0 = z := by
  refine ⟨z ∘ e, ⟨⟨fun a => hz.1.1 _, ?_⟩, fun a ha => hz.2 _ (by simpa using ha)⟩, ?_⟩
  · rw [← hz.1.2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun k _ hk =>
      hz.2 k fun hks => hk (Finset.map_subset_map.2 (Finset.subset_univ s) hks), Finset.sum_map]
    rfl
  · funext k
    by_cases hk : k ∈ range e
    · obtain ⟨a, rfl⟩ := hk
      rw [e.injective.extend_apply, comp_apply]
    · rw [extend_apply' (z ∘ e) (0 : κ → ℝ) k fun ⟨a, ha⟩ => hk ⟨a, ha⟩]
      exact (hz.2 k fun hks => hk (by simpa using (Finset.mem_map.1 hks).imp fun a h => h.2)).symm

variable [DecidableEq κ] [DecidableEq κ']

/-- A family that factors through another one along an injection of the labels and an injective
map gives a full subcomplex of its triangulation. -/
theorem IsFlagFamily.exists_embedding [T2Space Y] {ι' Y' : Type*}
    [Finite ι'] [TopologicalSpace Y'] [T2Space Y'] {Ψ : ι' → (κ' → ℝ) → Y'}
    (h : IsFlagFamily Φ) (h' : IsFlagFamily Ψ) {K : Set Y} (hK : ⋃ i, Φ i '' stdSimplex ℝ κ = K)
    {K' : Set Y'} (hK' : ⋃ j, Ψ j '' stdSimplex ℝ κ' = K') {g : Y' → Y} (hg : Injective g)
    (hfac : ∀ j, ∃ i, ∀ x ∈ stdSimplex ℝ κ', Φ i (extend e x 0) = g (Ψ j x)) :
    ∃ f : Fin (h'.triangulation hK').numVertices ↪ Fin (h.triangulation hK).numVertices,
      (∀ s, s ∈ (h'.triangulation hK').complex.faces ↔
        s.map f ∈ (h.triangulation hK).complex.faces) ∧
      (∀ x' x, x.1 = extend f x'.1 0 →
        ((h.triangulation hK).homeo x : Y) = g ((h'.triangulation hK').homeo x')) ∧
      ∀ x, ((h.triangulation hK).homeo x : Y) ∈ g '' K' ↔ ∀ v, x.1 v ≠ 0 → v ∈ range f := by
  classical
  choose i hi using hfac
  have hEqOn : ∀ (j₁ j₂ : ι') (s : Finset κ'),
      EqOn (Φ (i j₁)) (Φ (i j₂)) (closedSimplex (s.map e)) ↔
        EqOn (Ψ j₁) (Ψ j₂) (closedSimplex s) := by
    refine fun j₁ j₂ s => ⟨fun H x hx => hg ?_, fun H z hz => ?_⟩
    · rw [← hi j₁ x hx.1, ← hi j₂ x hx.1]
      exact H (extend_mem_closedSimplex e hx)
    · obtain ⟨x, hx, rfl⟩ := exists_extend_eq e hz
      rw [hi j₁ x hx.1, hi j₂ x hx.1, H hx]
  let F : FlagFace Ψ → FlagFace Φ := fun v =>
    FlagFace.mk Φ (i v.owner) (v.labels.map e) v.labels_nonempty.map
  have hFle : ∀ v w, F v ≤ F w ↔ v ≤ w := by
    intro v w
    have hown := FlagFace.eqOn_owner (Φ := Φ) (i v.owner) (v.labels.map e) v.labels_nonempty.map
    rw [FlagFace.le_mk_iff, FlagFace.labels_mk, Finset.map_subset_map]
    exact ⟨fun H => ⟨H.1, (hEqOn _ _ _).1 (hown.symm.trans H.2)⟩,
      fun H => ⟨H.1, hown.trans ((hEqOn _ _ _).2 H.2)⟩⟩
  have hFi : Injective F := fun v w e' =>
    le_antisymm ((hFle v w).1 e'.le) ((hFle w v).1 e'.ge)
  let f : Fin (numFlagFaces Ψ) ↪ Fin (numFlagFaces Φ) :=
    ⟨fun v => (faceOf Φ).symm (F (faceOf Ψ v)),
      (faceOf Φ).symm.injective.comp (hFi.comp (faceOf Ψ).injective)⟩
  have hf : ∀ v, faceOf Φ (f v) = F (faceOf Ψ v) := fun v => (faceOf Φ).apply_symm_apply _
  have hfaces : ∀ s, s ∈ (flagComplex Ψ).faces ↔ s.map f ∈ (flagComplex Φ).faces := by
    intro s
    refine and_congr Finset.map_nonempty.symm ?_
    have himg : faceOf Φ '' ↑(s.map f) = F '' (faceOf Ψ '' ↑s) := by
      rw [Finset.coe_map, image_image, image_image]
      exact image_congr fun v _ => hf v
    rw [himg]
    refine ⟨?_, fun hc v hv w hw hne => ?_⟩
    · rintro hc _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
      exact (hc hv hw (ne_of_apply_ne F hne)).imp (hFle v w).2 (hFle w v).2
    exact (hc (mem_image_of_mem F hv) (mem_image_of_mem F hw) (hFi.ne hne)).imp (hFle v w).1
      (hFle w v).1
  have hhomeo : ∀ x' : geometricRealization (flagComplex Ψ),
      ∀ x : geometricRealization (flagComplex Φ), x.1 = extend f x'.1 0 →
        flagRealise Φ x = g (flagRealise Ψ x') := by
    intro x' x hx
    obtain ⟨hw, hwle⟩ := (exists_top Ψ x').choose_spec
    set w := (exists_top Ψ x').choose
    have hsupp : ∀ v, x.1 v ≠ 0 → faceOf Φ v ≤
        FlagFace.mk Φ (i (faceOf Ψ w).owner) ((faceOf Ψ w).labels.map e)
          (faceOf Ψ w).labels_nonempty.map := by
      intro v hv
      rw [hx] at hv
      obtain ⟨a, rfl⟩ : v ∈ range f := by_contra fun hr =>
        hv (extend_apply' x'.1 (0 : Fin _ → ℝ) v fun ⟨a, ha⟩ => hr ⟨a, ha⟩)
      rw [f.injective.extend_apply] at hv
      rw [hf]
      exact (hFle _ _).2 (hwle a hv)
    have hcoord : flagCoord Φ x.1 = extend e (flagCoord Ψ x'.1) 0 := by
      have hx' : ∀ v ∉ range f, x.1 v = 0 := fun v hv => by
        rw [hx, extend_apply' x'.1 (0 : Fin _ → ℝ) v fun ⟨a, ha⟩ => hv ⟨a, ha⟩]
        rfl
      rw [flagCoord, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) fun v _ hv => by
        rw [hx' v (by simpa using hv), zero_smul], Finset.sum_map]
      funext k
      by_cases hk : k ∈ range e
      · obtain ⟨a, rfl⟩ := hk
        simp [hx, f.injective.extend_apply, e.injective.extend_apply, flagCoord, hf, F,
          simplexBarycentre]
      · rw [extend_apply' (flagCoord Ψ x'.1) (0 : κ → ℝ) k fun ⟨a, ha⟩ => hk ⟨a, ha⟩,
          Finset.sum_apply]
        refine Finset.sum_eq_zero fun v _ => ?_
        have : k ∉ (faceOf Φ (f v)).labels := by
          rw [hf, FlagFace.labels_mk, Finset.mem_map]
          exact fun ⟨a, _, ha⟩ => hk ⟨a, ha⟩
        simp [simplexBarycentre, this]
    rw [flagRealise_eq Φ x _ hsupp, hcoord]
    exact hi _ _ (flagCoord_mem Ψ (mem_stdSimplex_of_mem Ψ x') (t := Finset.univ)
      fun _ _ => Finset.subset_univ _).1
  refine ⟨f, hfaces, hhomeo, fun (x : geometricRealization (flagComplex Φ)) => ?_⟩
  have hext : ∀ x' : geometricRealization (flagComplex Ψ),
      extend f x'.1 0 ∈ geometricRealization (flagComplex Φ) := by
    intro x'
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x'.2
    exact mem_iUnion₂.2 ⟨_, (hfaces s).1 hs, extend_mem_closedSimplex f hxs⟩
  change flagRealise Φ x ∈ g '' K' ↔ _
  constructor
  · rintro ⟨y, hy, hxy⟩ v hv
    rw [← hK', ← range_flagRealise Ψ] at hy
    obtain ⟨x', rfl⟩ := hy
    rw [← hhomeo x' ⟨_, hext x'⟩ rfl] at hxy
    rw [← h.injective_flagRealise hxy] at hv
    exact by_contra fun hr => hv (extend_apply' x'.1 (0 : Fin _ → ℝ) v fun ⟨a, ha⟩ => hr ⟨a, ha⟩)
  · intro hsupp
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    have hs' : (s.preimage f f.injective.injOn).map f = s.filter fun v => v ∈ range f := by
      ext v
      simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_filter, mem_range]
      exact ⟨fun ⟨a, ha, e'⟩ => ⟨e' ▸ ha, a, e'⟩, fun ⟨hv, a, e'⟩ => ⟨a, e'.symm ▸ hv, e'⟩⟩
    have hxmem : x.1 ∈ closedSimplex ((s.preimage f f.injective.injOn).map f) :=
      ⟨hxs.1, fun v hv => by_contra fun h0 => hv (hs' ▸ Finset.mem_filter.2
        ⟨by_contra fun hvs => h0 (hxs.2 v hvs), hsupp v h0⟩)⟩
    obtain ⟨x', hx', hxx⟩ := exists_extend_eq f hxmem
    have hne : ((s.preimage f f.injective.injOn).map f).Nonempty := by
      by_contra hne
      exact zero_ne_one (α := ℝ) ((Finset.sum_eq_zero fun v _ => hxmem.2 v fun hv =>
        hne ⟨v, hv⟩).symm.trans hxmem.1.2)
    have hmem' : x' ∈ geometricRealization (flagComplex Ψ) := mem_iUnion₂.2 ⟨_, (hfaces _).2
      (((flagComplex Φ).isRelLowerSet_faces hs).2 (hs' ▸ Finset.filter_subset _ _) hne), hx'⟩
    refine ⟨flagRealise Ψ ⟨x', hmem'⟩, ?_, (hhomeo ⟨x', hmem'⟩ x hxx.symm).symm⟩
    rw [← hK', ← range_flagRealise Ψ]
    exact mem_range_self _

end

end Canon
