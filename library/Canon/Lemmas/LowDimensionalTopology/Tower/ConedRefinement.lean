/-
A refinement of a subcomplex continued into the complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Coning a refinement inside a complex

A complex `B` that refines the part of a complex `T` in a union `Z` of its simplices extends to a
refinement of the whole: a simplex of `T` outside `Z` is coned from its centre over what has been
put on its proper faces.  Every new simplex in `Z` is one of `B`, so no vertex is added there.

## Main definitions

* `LowDimensionalTopology.Tower.IsConedFace`: the simplices of the extension.

## Main results

* `LowDimensionalTopology.Tower.exists_coned_refinement`: the extension, with a bound on its size.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centre of a finite set of points. -/
def vertexCentre (τ : Finset E) : E :=
  ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v

open scoped Classical in
/-- The simplices of `B`, and cones from the centre of a simplex of `T` outside `Z` over those in
a proper face of it. -/
inductive IsConedFace (B T : Finset (Finset E)) (Z : Set E) : Finset E → Prop
  | old {s : Finset E} : s ∈ B → IsConedFace B T Z s
  | empty : IsConedFace B T Z ∅
  | cone {τ F s : Finset E} : τ ∈ T → ¬ convexHull ℝ (τ : Set E) ⊆ Z → F ⊂ τ →
      IsConedFace B T Z s → convexHull ℝ (s : Set E) ⊆ convexHull ℝ (F : Set E) →
      IsConedFace B T Z (insert (vertexCentre τ) s)

variable {τ F : Finset E}

/-- The weights of a point of a face vanish off the face. -/
theorem eq_zero_of_mem_affineSpan (hτ : AffineIndependent ℝ ((↑) : τ → E)) (hF : F ⊆ τ)
    {w : E → ℝ} (h1 : ∑ v ∈ τ, w v = 1)
    (hx : ∑ v ∈ τ, w v • v ∈ affineSpan ℝ (F : Set E)) {v : E} (hv : v ∈ τ) (hvF : v ∉ F) :
    w v = 0 := by
  classical
  have hx' : ∑ v ∈ τ, w v • v ∈ affineSpan ℝ (range ((↑) : F → E)) := by
    simpa [Subtype.range_coe] using hx
  obtain ⟨a, ha1, ha2⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha1] at ha2
  let w' : E → ℝ := fun u => if h : u ∈ F then a ⟨u, h⟩ else 0
  have e1 : ∑ u ∈ τ, w' u = 1 := by
    rw [← Finset.sum_subset hF fun u _ hu => dif_neg hu, ← Finset.sum_attach, ← ha1,
      ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun u _ => dif_pos u.2
  have e2 : ∑ u ∈ τ, w' u • u = ∑ u ∈ τ, w u • u := by
    rw [ha2, ← Finset.sum_subset hF fun u _ hu => by simp only [w', dif_neg hu, zero_smul],
      ← Finset.sum_attach, ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun u _ => by simp only [w', dif_pos u.2]
  rw [weights_eq hτ (h1.trans e1.symm) e2.symm v hv]
  exact dif_neg hvF

/-- The centre lies in the simplex. -/
theorem vertexCentre_mem (h : τ.Nonempty) : vertexCentre τ ∈ convexHull ℝ (τ : Set E) :=
  Finset.mem_convexHull'.2 ⟨fun _ => (τ.card : ℝ)⁻¹, fun _ _ => by positivity,
    by simp [h.card_pos.ne'], rfl⟩

/-- The centre lies in no proper face. -/
theorem vertexCentre_notMem (hτ : AffineIndependent ℝ ((↑) : τ → E)) (hF : F ⊂ τ) :
    vertexCentre τ ∉ affineSpan ℝ (F : Set E) := fun h => by
  obtain ⟨v, hv, hvF⟩ := Finset.exists_of_ssubset hF
  have := eq_zero_of_mem_affineSpan hτ hF.1 (w := fun _ => (τ.card : ℝ)⁻¹)
    (by simp [Finset.card_ne_zero_of_mem hv]) h hv hvF
  simp [Finset.card_ne_zero_of_mem hv] at this

variable {B T : Finset (Finset E)} {Z : Set E} {s : Finset E}

open scoped Classical in
/-- A simplex of `T` whose centre is in another is a face of it. -/
theorem subset_of_vertexCentre_mem
    (hT : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → E))
    (hglue : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
    {τ' : Finset E} (hτ : τ ∈ T) (hne : τ.Nonempty) (hτ' : τ' ∈ T)
    (h : vertexCentre τ ∈ convexHull ℝ (τ' : Set E)) : τ ⊆ τ' := by
  by_contra hns
  have hlt : τ ∩ τ' ⊂ τ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e =>
    hns (Finset.inter_eq_left.1 e)⟩
  refine vertexCentre_notMem (hT τ hτ) hlt (convexHull_subset_affineSpan _ ?_)
  rw [Finset.coe_inter]
  exact hglue τ hτ τ' hτ' ⟨vertexCentre_mem hne, h⟩

namespace IsConedFace

open scoped Classical in
/-- A face of a coned face is one. -/
theorem subset (hdown : ∀ s ∈ B, ∀ u ⊆ s, u.Nonempty → u ∈ B) (h : IsConedFace B T Z s) :
    ∀ {u : Finset E}, u ⊆ s → IsConedFace B T Z u := by
  induction h with
  | old hs =>
    intro u hu
    rcases u.eq_empty_or_nonempty with rfl | hne
    · exact .empty
    · exact .old (hdown _ hs u hu hne)
  | empty =>
    intro u hu
    rw [Finset.subset_empty.1 hu]
    exact .empty
  | @cone τ F s hτ hZ hF hs hsub ih =>
    intro u hu
    by_cases hc : vertexCentre τ ∈ u
    · rw [← Finset.insert_erase hc]
      have hus : u.erase (vertexCentre τ) ⊆ s := fun v hv => by
        obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
        exact (Finset.mem_insert.1 (hu hv)).resolve_left hne
      exact .cone hτ hZ hF (ih hus) ((convexHull_mono (Finset.coe_subset.2 hus)).trans hsub)
    · exact ih ((Finset.subset_insert_iff_of_notMem hc).1 hu)

variable (hT : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → E))
include hT

open scoped Classical in
/-- The coned faces are simplices. -/
theorem affineIndependent (hB : ∀ s ∈ B, AffineIndependent ℝ ((↑) : s → E))
    (h : IsConedFace B T Z s) : AffineIndependent ℝ ((↑) : s → E) := by
  induction h with
  | old hs => exact hB _ hs
  | empty => exact affineIndependent_of_subsingleton ℝ _
  | @cone τ F s hτ hZ hF hs hsub ih =>
    have hc : vertexCentre τ ∉ affineSpan ℝ (s : Set E) := fun h' =>
      vertexCentre_notMem (hT τ hτ) hF (affineSpan_le.2 (((subset_convexHull ℝ _).trans hsub).trans
        (convexHull_subset_affineSpan _)) h')
    let c : {x // x ∈ insert (vertexCentre τ) s} := ⟨_, Finset.mem_insert_self _ _⟩
    refine AffineIndependent.affineIndependent_of_notMem_span (i := c) ?_ fun h' => hc ?_
    · exact ih.comp_embedding
        ⟨fun x : {y // y ≠ c} => (⟨x.1.1, (Finset.mem_insert.1 x.1.2).resolve_left
          fun e => x.2 (Subtype.ext e)⟩ : s), fun x y e =>
          Subtype.ext (Subtype.ext (congrArg (fun z : s => z.1) e))⟩
    · refine affineSpan_mono ℝ ?_ h'
      rintro _ ⟨x, hx, rfl⟩
      exact (Finset.mem_insert.1 x.2).resolve_left fun e => hx (Subtype.ext e)

omit hT in
open scoped Classical in
/-- A cone lies in its simplex. -/
theorem insert_subset (hF : F ⊂ τ) (hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (F : Set E)) :
    convexHull ℝ ((insert (vertexCentre τ) s : Finset E) : Set E) ⊆
      convexHull ℝ (τ : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rw [Finset.coe_insert]
  exact Set.insert_subset (vertexCentre_mem ⟨_, (Finset.exists_of_ssubset hF).choose_spec.1⟩)
    (((subset_convexHull ℝ _).trans hsub).trans
      (convexHull_mono (Finset.coe_subset.2 hF.1)))

variable (hglue : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
  (hBT : ∀ s ∈ B, ∃ τ ∈ T, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E) ∧
    convexHull ℝ (τ : Set E) ⊆ Z)
include hglue hBT

omit hBT in
open scoped Classical in
/-- A coned face inside `Z` is one of `B`. -/
theorem mem_of_subset (hZT : ∀ x ∈ Z, ∃ τ ∈ T, x ∈ convexHull ℝ (τ : Set E) ∧
      convexHull ℝ (τ : Set E) ⊆ Z)
    (h : IsConedFace B T Z s) (hs : s.Nonempty) (hsZ : convexHull ℝ (s : Set E) ⊆ Z) : s ∈ B := by
  cases h with
  | old hs => exact hs
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @cone τ F s hτ hZ hF hs' hsub =>
    obtain ⟨τ', hτ', hc, hτ'Z⟩ := hZT _ (hsZ (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)))
    refine absurd ((convexHull_mono (Finset.coe_subset.2
      (subset_of_vertexCentre_mem hT hglue hτ ⟨_, (Finset.exists_of_ssubset hF).choose_spec.1⟩
        hτ' hc))).trans hτ'Z) hZ

omit hglue hBT in
open scoped Classical in
/-- A point of a coned face with positive weight at the centre has all weights positive. -/
theorem exists_split (hF : F ⊂ τ) (hτ : τ ∈ T)
    (hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (F : Set E)) {x : E}
    (hx : x ∈ convexHull ℝ ((insert (vertexCentre τ) s : Finset E) : Set E)) :
    x ∈ convexHull ℝ (s : Set E) ∨ ∃ (a : ℝ) (w : E → ℝ), 0 < a ∧ a ≤ 1 ∧
      ∑ v ∈ τ, w v = 1 ∧ ∑ v ∈ τ, w v • v = x ∧ (∀ v ∈ τ, a / τ.card ≤ w v) ∧
      (∃ v ∈ τ, w v = a / τ.card) ∧
      (a = 1 ∨ (1 - a)⁻¹ • (x - a • vertexCentre τ) ∈ convexHull ℝ (s : Set E)) := by
  rw [Finset.coe_insert] at hx
  rcases (s : Set E).eq_empty_or_nonempty with he | hne
  · rw [he] at hx
    simp only [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hx
    obtain ⟨v, hv, -⟩ := Finset.exists_of_ssubset hF
    refine .inr ⟨1, fun _ => 1 / τ.card, one_pos, le_rfl, ?_, ?_, fun _ _ => le_rfl, ⟨v, hv, rfl⟩,
      .inl rfl⟩
    · simp [Finset.card_ne_zero_of_mem hv]
    · simp [hx, vertexCentre]
  rw [convexHull_insert hne] at hx
  obtain ⟨c, hc, y, hy, hxy⟩ := mem_convexJoin.1 hx
  rw [Set.mem_singleton_iff] at hc
  subst hc
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxy
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using Or.inl hy
  obtain ⟨p, hp0, hp1, hp2⟩ := Finset.mem_convexHull'.1 (convexHull_mono
    (Finset.coe_subset.2 hF.1) (hsub hy))
  obtain ⟨v, hv, hvF⟩ := Finset.exists_of_ssubset hF
  have hpv : p v = 0 := eq_zero_of_mem_affineSpan (hT τ hτ) hF.1 hp1
    (hp2 ▸ convexHull_subset_affineSpan _ (hsub hy)) hv hvF
  refine .inr ⟨a, fun u => a / τ.card + (1 - a) * p u, ha', by linarith, ?_, ?_, fun u hu => ?_,
    ⟨v, hv, by simp [hpv]⟩, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp1,
      mul_div_cancel₀ a (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hv) : (τ.card : ℝ) ≠ 0)]
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hp2, vertexCentre,
      div_eq_mul_inv]
  · have := mul_nonneg hb (hp0 u hu)
    linarith
  · refine or_iff_not_imp_left.2 fun h1 => ?_
    rwa [add_sub_cancel_left, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm h1))]

variable (hBglue : ∀ s ∈ B, ∀ u ∈ B, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
include hBglue

open scoped Classical in
/-- The coned faces meet in common faces. -/
theorem inter_subset (hs : IsConedFace B T Z s) : ∀ {u : Finset E}, IsConedFace B T Z u →
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ u) := by
  have key : ∀ (n : ℕ) (s u : Finset E), s.card + u.card ≤ n → IsConedFace B T Z s →
      IsConedFace B T Z u →
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ u) := by
    intro n
    induction n with
    | zero =>
      intro s u hn _ _
      rw [Finset.card_eq_zero.1 (by omega : s.card = 0)]
      simp
    | succ n ih =>
      -- one side is a cone with positive weight at its centre
      have half : ∀ {τ F s u : Finset E}, τ ∈ T → ¬ convexHull ℝ (τ : Set E) ⊆ Z → F ⊂ τ →
          vertexCentre τ ∉ s → IsConedFace B T Z s → IsConedFace B T Z u →
          convexHull ℝ (s : Set E) ⊆ convexHull ℝ (F : Set E) →
          (insert (vertexCentre τ) s).card + u.card ≤ n + 1 →
          ∀ x ∈ convexHull ℝ ((insert (vertexCentre τ) s : Finset E) : Set E),
            x ∈ convexHull ℝ (u : Set E) →
            x ∈ convexHull ℝ (((insert (vertexCentre τ) s : Finset E) : Set E) ∩ u) := by
        intro τ F s u hτ hZ hF hcs hs hu hsub hn x hx hxu
        rw [Finset.card_insert_of_notMem hcs] at hn
        have small : ∀ {u' : Finset E}, u' ⊆ u → IsConedFace B T Z u' → ∀ y,
            y ∈ convexHull ℝ (s : Set E) → y ∈ convexHull ℝ (u' : Set E) →
            y ∈ convexHull ℝ (((insert (vertexCentre τ) s : Finset E) : Set E) ∩ u) :=
          fun {u'} hu' hcu y hy hyu => convexHull_mono (inter_subset_inter
            (Finset.coe_subset.2 (Finset.subset_insert _ _)) (Finset.coe_subset.2 hu'))
              (ih s u' (by have := Finset.card_le_card hu'; omega) hs hcu ⟨hy, hyu⟩)
        obtain hxs | ⟨a, w, ha, ha1, hw1, hw2, hwle, ⟨v, hv, hwv⟩, hy⟩ :=
          exists_split hT hF hτ hsub hx
        · exact small subset_rfl hu x hxs hxu
        have hn0 : (0 : ℝ) < τ.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩)
        have hpos : ∀ v ∈ τ, 0 < w v := fun v hv =>
          lt_of_lt_of_le (div_pos ha hn0) (hwle v hv)
        -- the simplex is in that of any face with the point
        have htop : ∀ τ' ∈ T, x ∈ convexHull ℝ (τ' : Set E) → τ ⊆ τ' := fun τ' hτ' hxτ' => by
          intro v hv
          by_contra hvn
          refine (hpos v hv).ne' (eq_zero_of_mem_affineSpan (hT τ hτ)
            (Finset.inter_subset_left (s₂ := τ')) hw1 ?_ hv (by simp [hvn]))
          rw [hw2, Finset.coe_inter]
          exact convexHull_subset_affineSpan _ (hglue τ hτ τ' hτ' ⟨hw2 ▸ Finset.mem_convexHull'.2
            ⟨w, fun v hv => (hpos v hv).le, hw1, rfl⟩, hxτ'⟩)
        cases hu with
        | old hu =>
          obtain ⟨τ', hτ', hsub', hτ'Z⟩ := hBT _ hu
          exact absurd ((convexHull_mono (Finset.coe_subset.2 (htop τ' hτ' (hsub' hxu)))).trans
            hτ'Z) hZ
        | empty => simp at hxu
        | @cone τ' F' u' hτ' hZ' hF' hu' hsub' =>
          obtain hxu' | ⟨a', w', ha', ha1', hw1', hw2', hwle', ⟨v', hv', hwv'⟩, hy'⟩ :=
            exists_split hT hF' hτ' hsub' hxu
          · by_cases hc' : vertexCentre τ' ∈ u'
            · exact absurd (convexHull_subset_affineSpan _ (hsub' (subset_convexHull ℝ _ hc')))
                (vertexCentre_notMem (hT τ' hτ') hF')
            rw [Finset.card_insert_of_notMem hc'] at hn
            have := ih (insert (vertexCentre τ) s) u' (by
              rw [Finset.card_insert_of_notMem hcs]; omega) (.cone hτ hZ hF hs hsub) hu'
              ⟨hx, hxu'⟩
            exact convexHull_mono (inter_subset_inter subset_rfl
              (Finset.coe_subset.2 (Finset.subset_insert _ _))) this
          have hn0' : (0 : ℝ) < τ'.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v', hv'⟩)
          obtain rfl : τ = τ' := Finset.Subset.antisymm
            (htop τ' hτ' (insert_subset hF' hsub' hxu)) (by
              intro v hv
              by_contra hvn
              refine (lt_of_lt_of_le (div_pos ha' hn0') (hwle' v hv)).ne'
                (eq_zero_of_mem_affineSpan (hT τ' hτ') (Finset.inter_subset_left (s₂ := τ)) hw1'
                  ?_ hv (by simp [hvn]))
              rw [hw2', Finset.coe_inter]
              exact convexHull_subset_affineSpan _ (hglue τ' hτ' τ hτ
                ⟨insert_subset hF' hsub' hxu, insert_subset hF hsub hx⟩))
          have hww : ∀ v ∈ τ, w v = w' v :=
            weights_eq (hT τ hτ) (hw1.trans hw1'.symm) (hw2.trans hw2'.symm)
          obtain rfl : a = a' := by
            have h1 := hwle' v hv
            have h2 := hwle v' hv'
            rw [← hww v hv, hwv] at h1
            rw [hww v' hv', hwv'] at h2
            exact le_antisymm ((div_le_div_iff_of_pos_right hn0).1 h2)
              ((div_le_div_iff_of_pos_right hn0).1 h1)
          have hcm : vertexCentre τ ∈
              ((insert (vertexCentre τ) s : Finset E) : Set E) ∩ (insert (vertexCentre τ) u' :) :=
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          rcases ha1.eq_or_lt with rfl | ha1
          · have : x = vertexCentre τ := by
              rw [← hw2, vertexCentre]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hle : ∀ u ∈ τ, 1 / (τ.card : ℝ) ≤ w u := hwle
              rw [(Finset.sum_eq_sum_iff_of_le hle).1 (by simp [hw1, hn0.ne']) v hv |>.symm,
                one_div]
            rw [this]
            exact subset_convexHull ℝ _ hcm
          set y := (1 - a)⁻¹ • (x - a • vertexCentre τ) with hydef
          have hy0 := hy.resolve_left ha1.ne
          have hy0' := hy'.resolve_left ha1.ne
          have hmem := small (Finset.subset_insert _ u') hu' y hy0 hy0'
          have hxe : a • vertexCentre τ + (1 - a) • y = x := by
            rw [hydef, smul_inv_smul₀ (by linarith : (1 : ℝ) - a ≠ 0)]
            abel
          exact hxe ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ hcm) hmem ha.le
            (by linarith) (by ring)
      intro s u hn hs hu x hx
      cases hs with
      | empty => simp at hx
      | old hs =>
        cases hu with
        | empty => simp at hx
        | old hu => exact hBglue _ hs _ hu hx
        | @cone τ F u' hτ hZ hF hu' hsub =>
          rw [inter_comm]
          by_cases hc : vertexCentre τ ∈ u'
          · exact absurd (convexHull_subset_affineSpan _ (hsub (subset_convexHull ℝ _ hc)))
              (vertexCentre_notMem (hT τ hτ) hF)
          exact half hτ hZ hF hc hu' (.old hs) hsub (by omega) x hx.2 hx.1
      | @cone τ F s' hτ hZ hF hs' hsub =>
        by_cases hc : vertexCentre τ ∈ s'
        · exact absurd (convexHull_subset_affineSpan _ (hsub (subset_convexHull ℝ _ hc)))
            (vertexCentre_notMem (hT τ hτ) hF)
        exact half hτ hZ hF hc hs' hu hsub hn x hx.1 hx.2
  exact fun {u} hu => key _ s u le_rfl hs hu

end IsConedFace

open scoped Classical in
/-- **The extension of a refinement.** -/
theorem exists_coned_refinement [FiniteDimensional ℝ E] {Z : Set E} {T B : Finset (Finset E)}
    (hT : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → E) ∧ ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hglue : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
    (hB : ∀ s ∈ B, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ B)
    (hBglue : ∀ s ∈ B, ∀ u ∈ B, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
    (hBZ : Z = ⋃ s ∈ B, convexHull ℝ (s : Set E))
    (hBT : ∀ s ∈ B, ∃ τ ∈ T, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E) ∧
      convexHull ℝ (τ : Set E) ⊆ Z) :
    ∃ T' : Finset (Finset E),
      T'.card ≤ ((Module.finrank ℝ E + 1) * B.card + T.card + 1) ^ (Module.finrank ℝ E + 1) ∧
      (∀ s ∈ T', s.Nonempty ∧ s.card ≤ Module.finrank ℝ E + 1 ∧
        AffineIndependent ℝ ((↑) : s → E) ∧ (∀ u ⊆ s, u.Nonempty → u ∈ T') ∧
        ∃ τ ∈ T, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E)) ∧
      (∀ s ∈ T', ∀ u ∈ T', convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ u)) ∧
      (⋃ s ∈ T, convexHull ℝ (s : Set E)) = (⋃ s ∈ T', convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ T', convexHull ℝ (s : Set E) ⊆ Z → s ∈ B) ∧ B ⊆ T' := by
  have hT' : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → E) := fun s hs => (hT s hs).1
  have hcard : ∀ {s : Finset E}, AffineIndependent ℝ ((↑) : s → E) →
      s.card ≤ Module.finrank ℝ E + 1 := fun {s} hs => by
    have := hs.card_le_finrank_succ
    rw [Fintype.card_coe] at this
    exact this.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hface : ∀ {s}, IsConedFace B T Z s → s.Nonempty →
      (∃ τ ∈ T, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E)) := fun {s} hs hne => by
    cases hs with
    | old hs => obtain ⟨τ, hτ, h, -⟩ := hBT s hs; exact ⟨τ, hτ, h⟩
    | empty => exact absurd hne Finset.not_nonempty_empty
    | cone hτ hZ hF hs hsub => exact ⟨_, hτ, IsConedFace.insert_subset hF hsub⟩
  -- the vertices of the extension
  set W : Finset E := B.biUnion id ∪ T.image vertexCentre
  have hW : W.card ≤ (Module.finrank ℝ E + 1) * B.card + T.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ _ fun s hs => hcard (hB s hs).2.1)
  have hsubW : ∀ {s}, IsConedFace B T Z s → s ⊆ W := fun {s} hs => by
    induction hs with
    | old hs => exact (Finset.subset_biUnion_of_mem id hs).trans Finset.subset_union_left
    | empty => exact Finset.empty_subset _
    | cone hτ hZ hF hs hsub ih =>
      exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ)) ih
  set T' := W.powerset.filter fun s => s.Nonempty ∧ IsConedFace B T Z s with hT'def
  have hmem : ∀ {s}, s ∈ T' ↔ s.Nonempty ∧ IsConedFace B T Z s := fun {s} =>
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hsubW h.2), h⟩⟩
  have hind : ∀ s ∈ T', AffineIndependent ℝ ((↑) : s → E) := fun s hs =>
    (hmem.1 hs).2.affineIndependent hT' fun s hs => (hB s hs).2.1
  -- every point of a simplex is in a coned face there
  have hcov : ∀ (n : ℕ), ∀ τ ∈ T, τ.card ≤ n → ∀ x ∈ convexHull ℝ (τ : Set E),
      ∃ s, s.Nonempty ∧ IsConedFace B T Z s ∧ x ∈ convexHull ℝ (s : Set E) ∧
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E) := by
    intro n
    induction n with
    | zero => intro τ _ hn x hx; simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at hx
    | succ n ih =>
      intro τ hτ hn x hx
      by_cases hZ : convexHull ℝ (τ : Set E) ⊆ Z
      · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hBZ.subset (hZ hx))
        obtain ⟨p, hp0, hp1, hp2⟩ := Finset.mem_convexHull'.1 hxs
        set s' := s.filter fun v => p v ≠ 0
        have hxs' : x ∈ convexHull ℝ (s' : Set E) := Finset.mem_convexHull'.2 ⟨p,
          fun v hv => hp0 v (Finset.mem_filter.1 hv).1, by
            rw [Finset.sum_filter_ne_zero, hp1], by
            rw [← hp2]
            exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => by
              simp only [s', Finset.mem_filter, hv, true_and, not_not] at hv'
              simp [hv']⟩
        have hne : s'.Nonempty := by
          by_contra h
          simp [Finset.not_nonempty_iff_eq_empty.1 h] at hxs'
        obtain ⟨τ', hτ', hsub, -⟩ := hBT s hs
        refine ⟨s', hne, .old ((hB s hs).2.2 s' (Finset.filter_subset _ _) hne), hxs',
          convexHull_min (fun v hv => ?_) (convex_convexHull ℝ _)⟩
        obtain ⟨hvs, hpv⟩ := Finset.mem_filter.1 hv
        -- the weights in the other simplex vanish off the common face
        choose q hq0 hq1 hq2 using fun u (hu : u ∈ s) =>
          Finset.mem_convexHull'.1 (hsub (subset_convexHull ℝ _ hu))
        let r : E → ℝ := fun i => ∑ u ∈ s.attach, p u * q u.1 u.2 i
        have hr1 : ∑ i ∈ τ', r i = 1 := by
          simp only [r]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, hq1, mul_one]
          rw [Finset.sum_attach s p, hp1]
        have hr2 : ∑ i ∈ τ', r i • i = x := by
          simp only [r, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          simp only [← Finset.smul_sum, hq2]
          rw [Finset.sum_attach s fun u => p u • u, hp2]
        refine convexHull_mono inter_subset_left (s := (τ : Set E) ∩ τ') ?_
        rw [← Finset.coe_inter]
        have hoff : ∀ i ∈ τ', i ∉ τ ∩ τ' → q v hvs i = 0 := fun i hi hni => by
          have hri : r i = 0 := eq_zero_of_mem_affineSpan (hT' τ' hτ')
            (Finset.inter_subset_right (s₁ := τ)) hr1 (by
              rw [hr2, Finset.coe_inter]
              exact convexHull_subset_affineSpan _ (hglue τ hτ τ' hτ'
                ⟨hx, hsub hxs⟩)) hi hni
          have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
            mul_nonneg (hp0 u.1 u.2) (hq0 u.1 u.2 i hi)).1 hri ⟨v, hvs⟩ (Finset.mem_attach _ _)
          exact (mul_eq_zero.1 this).resolve_left hpv
        exact Finset.mem_convexHull'.2 ⟨q v hvs, fun i hi => hq0 v hvs i
          (Finset.mem_inter.1 hi).2, (Finset.sum_subset Finset.inter_subset_right hoff).trans
            (hq1 v hvs), (Finset.sum_subset Finset.inter_subset_right fun i hi hni => by
              rw [hoff i hi hni, zero_smul]).trans (hq2 v hvs)⟩
      obtain ⟨p, hp0, hp1, hp2⟩ := Finset.mem_convexHull'.1 hx
      have hne : τ.Nonempty := by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.1 h] at hx
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image τ p hne
      have hn0 : (0 : ℝ) < τ.card := Nat.cast_pos.2 (Finset.card_pos.2 hne)
      set a : ℝ := τ.card * p v with hadef
      have ha : a / τ.card = p v := by rw [hadef]; field_simp
      have ha0 : 0 ≤ a := mul_nonneg hn0.le (hp0 v hv)
      have hlt : ∀ {F : Finset E}, F ⊆ τ → v ∉ F → F ⊂ τ := fun hF hvF =>
        (Finset.ssubset_iff_of_subset hF).2 ⟨v, hv, hvF⟩
      have hsum : (∑ u ∈ τ, (p u - p v)) = 1 - a := by
        simp [Finset.sum_sub_distrib, hp1, hadef]
      rcases ((Finset.sum_nonneg fun u hu => sub_nonneg.2 (hmin u hu)).trans hsum.le).eq_or_lt with
        h1 | h1
      · have hxc : x = vertexCentre τ := by
          have h := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => sub_nonneg.2 (hmin u hu)).1
            (hsum.trans h1.symm)
          rw [← hp2, vertexCentre]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [sub_eq_zero.1 (h u hu), ← ha, show a = 1 by linarith, one_div]
        refine ⟨insert (vertexCentre τ) ∅, by simp, .cone hτ hZ (F := ∅)
          (Finset.empty_ssubset.2 hne) .empty subset_rfl, by simp [hxc], ?_⟩
        exact IsConedFace.insert_subset (F := ∅) (Finset.empty_ssubset.2 hne) subset_rfl
      -- the point of the facet over it
      set F := τ.erase v
      have hFτ : F ⊂ τ := Finset.erase_ssubset hv
      set y := (1 - a)⁻¹ • (x - a • vertexCentre τ) with hydef
      have hyF : y ∈ convexHull ℝ (F : Set E) := by
        refine Finset.mem_convexHull'.2 ⟨fun u => (1 - a)⁻¹ * (p u - p v), fun u hu =>
          mul_nonneg (inv_nonneg.2 h1.le) (sub_nonneg.2 (hmin u (Finset.mem_of_mem_erase hu))),
          ?_, ?_⟩
        · rw [← Finset.mul_sum, ← Finset.sum_erase (s := τ) (a := v) (by simp : (p v - p v) = 0)]
            at *
          rw [hsum, inv_mul_cancel₀ h1.ne']
        · simp only [mul_smul, ← Finset.smul_sum, hydef]
          rw [Finset.sum_erase _ (by simp)]
          simp only [sub_smul, Finset.sum_sub_distrib, hp2, vertexCentre]
          rw [Finset.smul_sum (r := a), ← ha]
          simp only [smul_smul, div_eq_mul_inv]
      obtain ⟨s, hsne, hs, hys, hsF⟩ := ih F ((hT τ hτ).2 F hFτ.1 (by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.1 h] at hyF))
        (by have := Finset.card_lt_card hFτ; omega) y hyF
      refine ⟨insert (vertexCentre τ) s, Finset.insert_nonempty _ _, .cone hτ hZ hFτ hs hsF, ?_,
        IsConedFace.insert_subset hFτ hsF⟩
      rw [← show a • vertexCentre τ + (1 - a) • y = x by
        rw [hydef, smul_inv_smul₀ h1.ne']; abel]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
        (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) hys) ha0 h1.le (by ring)
  refine ⟨T', ?_, fun s hs => ⟨(hmem.1 hs).1, hcard (hind s hs), hind s hs,
    fun u hu hne => hmem.2 ⟨hne, (hmem.1 hs).2.subset (fun s hs => (hB s hs).2.2) hu⟩,
    hface (hmem.1 hs).2 (hmem.1 hs).1⟩,
    fun s hs u hu => IsConedFace.inter_subset hT' hglue hBT hBglue (hmem.1 hs).2 (hmem.1 hu).2,
    subset_antisymm (iUnion₂_subset fun τ hτ x hx => ?_) (iUnion₂_subset fun s hs => ?_),
    fun s hs hsZ => IsConedFace.mem_of_subset hT' hglue (fun x hx => ?_) (hmem.1 hs).2
      (hmem.1 hs).1 hsZ, fun s hs => hmem.2 ⟨(hB s hs).1, .old hs⟩⟩
  · refine le_trans ?_ (Nat.pow_le_pow_left (Nat.add_le_add_right hW 1) _)
    have key : ∀ k : ℕ, (W.powerset.filter fun s => s.card ≤ k).card ≤ (W.card + 1) ^ k := by
      intro k
      induction k with
      | zero =>
        refine (Finset.card_le_card (t := {∅}) fun s hs => ?_).trans (by simp)
        simpa using Finset.card_eq_zero.1 (Nat.le_zero.1 (Finset.mem_filter.1 hs).2)
      | succ k ih =>
        refine (Finset.card_le_card (t := ((W.image some ∪ {none} : Finset (Option E)) ×ˢ
          (W.powerset.filter fun s => s.card ≤ k)).image fun q => q.1.toFinset ∪ q.2)
          fun s hs => ?_).trans (Finset.card_image_le.trans ?_)
        · obtain ⟨hsW, hsk⟩ := Finset.mem_filter.1 hs
          rw [Finset.mem_powerset] at hsW
          rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
          · exact Finset.mem_image.2 ⟨(none, ∅), by simp, by simp⟩
          · refine Finset.mem_image.2 ⟨(some v, s.erase v), ?_, by simp [Finset.insert_erase hv]⟩
            have := Finset.card_erase_of_mem hv
            simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_powerset]
            exact ⟨.inl ⟨v, hsW hv, rfl⟩, (Finset.erase_subset _ _).trans hsW, by omega⟩
        · rw [Finset.card_product, pow_succ']
          exact Nat.mul_le_mul ((Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_image_le (Finset.card_singleton _).le)) ih
    refine (Finset.card_le_card fun s hs => ?_).trans (key _)
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, hcard (hind s hs)⟩
  · obtain ⟨s, hne, hs, hxs, -⟩ := hcov _ τ hτ le_rfl x hx
    exact mem_iUnion₂.2 ⟨s, hmem.2 ⟨hne, hs⟩, hxs⟩
  · obtain ⟨τ, hτ, hsub⟩ := hface (hmem.1 hs).2 (hmem.1 hs).1
    exact hsub.trans (subset_iUnion₂_of_subset τ hτ subset_rfl)
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hBZ.subset hx)
    obtain ⟨τ, hτ, hsub, hτZ⟩ := hBT s hs
    exact ⟨τ, hτ, hsub hxs, hτZ⟩

end LowDimensionalTopology.Tower
