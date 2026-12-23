import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Colour

/-!
# Values of composites at canonical colourings

The coloured states of one colouring that is not canonical form a cube with unit edges in the
direction of a crossing of one colour, so a cycle and a cocycle on them pair to zero. Hence the
value of a composite of chain maps between canonical colourings is a sum over the canonical
colourings in the middle, and homotopic maps have equal values there.

## Main results

* `LinkHomology.colourEntry_comp_eq_sum_canonical`;
* `LinkHomology.IsCanonicalColour.colourEntry_eq_of_homotopy`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

/-- In a cube with unit edges in one direction a cycle pairs to zero with a cocycle. -/
theorem sum_mul_eq_zero_of_unit_direction {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (c : α) (e : Finset α → Finset α → R) (v f : Finset α → R)
    (hedge : ∀ S T, ¬S ⋖ T → e S T = 0) (hunit : ∀ S, c ∉ S → IsUnit (e S (insert c S)))
    (hsquare : ∀ U S, c ∉ U → c ∉ S →
      e U S * e S (insert c S) + e U (insert c U) * e (insert c U) (insert c S) = 0)
    (hv : ∀ T, c ∈ T → ∑ S, v S * e S T = 0) (hf : ∀ S, c ∉ S → ∑ T, e S T * f T = 0) :
    ∑ S, v S * f S = 0 := by
  classical
  set L := Finset.univ.filter fun S : Finset α => c ∉ S
  have hsplit : ∀ F : Finset α → R, ∑ S, F S = ∑ S ∈ L, F S + ∑ S ∈ L, F (insert c S) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => c ∉ S) F]
    congr 1
    refine Finset.sum_nbij' (fun T => T.erase c) (insert c) ?_ ?_ ?_ ?_ fun T hT => ?_
    · exact fun T _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase c T⟩
    · exact fun S _ => by simp
    · exact fun T hT => Finset.insert_erase (not_not.1 (Finset.mem_filter.1 hT).2)
    · exact fun S hS => Finset.erase_insert (Finset.mem_filter.1 hS).2
    · rw [Finset.insert_erase (not_not.1 (Finset.mem_filter.1 hT).2)]
  set u := fun S => e S (insert c S)
  set w := fun S => Ring.inverse (u S)
  have huw : ∀ S, c ∉ S → u S * w S = 1 := fun S hS => Ring.mul_inverse_cancel _ (hunit S hS)
  have hlow : ∀ S, c ∉ S → ∀ U ∈ L, U ≠ S → e U (insert c S) = 0 := fun S hS U hU hne =>
    hedge _ _ fun hcov => by
      have hcU := (Finset.mem_filter.1 hU).2
      obtain ⟨a, -, ha⟩ := Finset.covBy_iff_exists_insert.1 hcov
      have : a = c := by
        have hm : c ∈ insert a U := ha ▸ Finset.mem_insert_self c S
        exact ((Finset.mem_insert.1 hm).resolve_right hcU).symm
      subst this
      exact hne (by rw [← Finset.erase_insert hcU, ha, Finset.erase_insert hS])
  have hvS : ∀ S, c ∉ S → v S = -∑ U ∈ L, v (insert c U) * (e (insert c U) (insert c S) * w S) := by
    intro S hS
    have h := hv _ (Finset.mem_insert_self c S)
    rw [hsplit, Finset.sum_eq_single_of_mem S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)
      fun U hU hne => by rw [hlow S hS U hU hne, mul_zero]] at h
    have h' := congrArg (· * w S) h
    simp only [add_mul, Finset.sum_mul, zero_mul] at h'
    rw [mul_assoc, show e S (insert c S) * w S = 1 from huw S hS, mul_one] at h'
    rw [eq_neg_iff_add_eq_zero]
    simpa only [mul_assoc] using h'
  have hfU : ∀ U, c ∉ U → f (insert c U) = -∑ S ∈ L, (w U * e U S) * f S := by
    intro U hU
    have h := hf U hU
    rw [hsplit, Finset.sum_eq_single_of_mem (f := fun S => e U (insert c S) * f (insert c S)) U
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
      fun S hS hne => by
        rw [hlow S (Finset.mem_filter.1 hS).2 U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
          hne.symm, zero_mul]] at h
    have h' := congrArg (w U * ·) h
    simp only [mul_add, Finset.mul_sum, mul_zero] at h'
    rw [← mul_assoc, show w U * e U (insert c U) = 1 by rw [mul_comm]; exact huw U hU, one_mul,
      add_comm] at h'
    rw [eq_neg_iff_add_eq_zero]
    simpa only [mul_assoc] using h'
  rw [hsplit, Finset.sum_congr rfl fun S hS =>
      show v S * f S = -∑ U ∈ L, v (insert c U) * (e (insert c U) (insert c S) * w S) * f S by
        rw [hvS S (Finset.mem_filter.1 hS).2, neg_mul, Finset.sum_mul],
    Finset.sum_congr (f := fun U => v (insert c U) * f (insert c U)) rfl fun U hU =>
      show v (insert c U) * f (insert c U) =
          -∑ S ∈ L, v (insert c U) * ((w U * e U S) * f S) by
        rw [hfU U (Finset.mem_filter.1 hU).2, mul_neg, Finset.mul_sum],
    Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_comm, ← neg_add,
    ← Finset.sum_add_distrib, neg_eq_zero]
  refine Finset.sum_eq_zero fun U hU => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hU' := (Finset.mem_filter.1 hU).2
  have hS' := (Finset.mem_filter.1 hS).2
  linear_combination (v (insert c U) * f S * w U * w S) * hsquare U S hU' hS' -
    (v (insert c U) * e (insert c U) (insert c S) * w S * f S) * huw U hU' -
    (v (insert c U) * f S * w U * e U S) * huw S hS'

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}

open scoped Classical in
/-- The value of an edge of the cube in one colouring, extended by units in the direction of a
crossing off the states that it colours. -/
def keyEdge (hD : (ofLinkDiagram D).IsPlanar) (k : PointColouring D) (c : Fin D.numCrossings)
    (S T : Finset (Fin D.numCrossings)) : GaussianInt :=
  if S ⋖ T then
    if IsColoured D S k then if IsColoured D T k then colourEntry k k (edgeEntry ℤ hD S T) else 0
    else if ¬IsColoured D T k ∧ c ∉ S ∧ T = insert c S then 1 else 0
  else 0

open scoped Classical in
/-- A coloured state followed by an edge into a coloured state keeps the colouring. -/
theorem sum_colourEntry_mul_edgeEntry {S T : Finset (Fin D.numCrossings)} {k' : PointColouring D}
    (hT : IsColoured D T k') (u : PointColouring D → GaussianInt) :
    ∑ l ∈ Finset.univ.filter (IsColoured D S), u l * colourEntry l k' (edgeEntry ℤ hD S T) =
      if IsColoured D S k' then u k' * colourEntry k' k' (edgeEntry ℤ hD S T) else 0 := by
  have hz : ∀ l ∈ Finset.univ.filter (IsColoured D S), l ≠ k' →
      u l * colourEntry l k' (edgeEntry ℤ hD S T) = 0 := fun l hl hne => by
    by_contra h
    exact hne (eq_of_colourEntry_edgeEntry_ne_zero (Finset.mem_filter.1 hl).2 hT
      fun e => h (mul_eq_zero_of_right _ e))
  by_cases h : IsColoured D S k'
  · exact (Finset.sum_eq_single_of_mem k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) hz).trans
      (if_pos h).symm
  · refine (Finset.sum_eq_zero fun l hl => hz l hl ?_).trans (if_neg h).symm
    rintro rfl
    exact h (Finset.mem_filter.1 hl).2

open scoped Classical in
/-- The states of one colouring commute up to sign round the squares. -/
theorem keyEdge_square {k : PointColouring D} {c : Fin D.numCrossings}
    (htog : ∀ S, c ∉ S → (IsColoured D (insert c S) k ↔ IsColoured D S k))
    {U S : Finset (Fin D.numCrossings)} (hU : c ∉ U) (hS : c ∉ S) :
    keyEdge hD k c U S * keyEdge hD k c S (insert c S) +
      keyEdge hD k c U (insert c U) * keyEdge hD k c (insert c U) (insert c S) = 0 := by
  by_cases hUS : U ⋖ S
  swap
  · have h' : ¬insert c U ⋖ insert c S := fun h => by
      obtain ⟨a, ha, e⟩ := Finset.covBy_iff_exists_insert.1 h
      simp only [Finset.mem_insert, not_or] at ha
      refine hUS (Finset.covBy_iff_exists_insert.2 ⟨a, ha.2, ?_⟩)
      have := congrArg (fun X => X.erase c) e
      simp only [Finset.erase_insert hS] at this
      rw [Finset.insert_comm, Finset.erase_insert (by simp [hU, Ne.symm ha.1])] at this
      exact this
    simp [keyEdge, hUS, h']
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hUS
  simp only [Finset.mem_insert, not_or] at hS
  have hac : a ≠ c := fun h => hS.1 h.symm
  have haU : a ∉ insert c U := by simp [hac, ha]
  have hca : c ∉ insert a U := by simp [hS.1, hU]
  have h₁ : U ⋖ insert c U := Finset.covBy_insert hU
  have h₂ : insert a U ⋖ insert c (insert a U) := Finset.covBy_insert hca
  have h₃ : insert c U ⋖ insert c (insert a U) :=
    Finset.covBy_iff_exists_insert.2 ⟨a, haU, Finset.insert_comm a c U⟩
  have hne : insert a U ≠ insert c U := fun e =>
    hca (e ▸ Finset.mem_insert_self c U)
  by_cases hkU : IsColoured D U k
  swap
  · have : ¬IsColoured D (insert c U) k := fun h => hkU ((htog U hU).1 h)
    simp [keyEdge, hkU, this, hne]
  have hkU' := (htog U hU).2 hkU
  by_cases hkS : IsColoured D (insert a U) k
  swap
  · have : ¬IsColoured D (insert c (insert a U)) k := fun h => hkS ((htog _ hca).1 h)
    simp [keyEdge, hkU, hkU', hkS, this, h₁, h₃]
  have hkS' := (htog _ hca).2 hkS
  have key : ∀ M, IsColoured D M k →
      colourEntry k k (edgeEntry ℤ hD U M ≫ edgeEntry ℤ hD M (insert c (insert a U))) =
        colourEntry k k (edgeEntry ℤ hD U M) *
          colourEntry k k (edgeEntry ℤ hD M (insert c (insert a U))) := fun M hM => by
    refine (colourEntry_comp k k _ _).trans ?_
    refine (sum_colourEntry_mul_edgeEntry hkS'
      fun l => colourEntry k l (edgeEntry ℤ hD U M)).trans ?_
    exact if_pos hM
  simp only [keyEdge, hUS, h₁, h₂, h₃, hkU, hkU', hkS, hkS', if_true]
  refine (congrArg₂ (· + ·) (key _ hkS).symm (key _ hkU').symm).trans ?_
  have hsum : ∀ T, insert c (insert a U) = T →
      colourEntry k k (edgeEntry ℤ hD U (insert a U) ≫ edgeEntry ℤ hD (insert a U) T) +
        colourEntry k k (edgeEntry ℤ hD U (insert c U) ≫ edgeEntry ℤ hD (insert c U) T) = 0 := by
    intro T hT
    rcases lt_or_gt_of_ne hac with h | h
    · subst hT
      exact ((map_add _ _ _).symm.trans (congrArg (colourEntry k k)
        (edgeEntry_square hD ha hU h))).trans (map_zero _)
    · obtain rfl : insert a (insert c U) = T := (Finset.insert_comm a c U).trans hT
      exact ((add_comm _ _).trans ((map_add _ _ _).symm.trans (congrArg (colourEntry k k)
        (edgeEntry_square hD hU ha h)))).trans (map_zero _)
  exact hsum _ rfl

/-- The entries of a chain map commute with the edges of the cubes. -/
theorem sum_chainEntry_comp_edgeEntry
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') {r : ℤ}
    (B : (ofLinkDiagram D).Layer r) (T : (ofLinkDiagram D').Layer (r + 1)) :
    ∑ S : (ofLinkDiagram D').Layer r, chainEntry ℤ hD hD' φ r B S ≫ edgeEntry ℤ hD' S.1 T.1 =
      ∑ C : (ofLinkDiagram D).Layer (r + 1),
        edgeEntry ℤ hD B.1 C.1 ≫ chainEntry ℤ hD hD' φ (r + 1) C T := by
  have h := congrFun (congrFun (φ.comm r (r + 1)) B) T
  have hl := Mat_.comp_apply (φ.f r) (((ofLinkDiagram D').bracket ℤ hD').d r (r + 1)) B T
  have hr := Mat_.comp_apply (((ofLinkDiagram D).bracket ℤ hD).d r (r + 1)) (φ.f (r + 1)) B T
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) ((hl.symm.trans h).trans (hr.trans
    (Finset.sum_congr rfl fun C _ => ?_)))
  · exact congrArg (chainEntry ℤ hD hD' φ r B S ≫ ·) (bracket_d ℤ hD' r S T).symm
  · exact congrArg (· ≫ chainEntry ℤ hD hD' φ (r + 1) C T) (bracket_d ℤ hD r B C)

variable {r : ℤ}

open scoped Classical in
/-- At a canonical colouring the values of a chain map form a cycle. -/
theorem sum_colourEntry_mul_keyEdge
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD')
    {B : (ofLinkDiagram D).Layer r} {T : (ofLinkDiagram D').Layer (r + 1)} {k : PointColouring D}
    {k' : PointColouring D'} (hk : IsCanonicalColour D B.1 k) (hT : IsColoured D' T.1 k') :
    ∑ S : (ofLinkDiagram D').Layer r, (if IsColoured D' S.1 k' then
      colourEntry k k' (chainEntry ℤ hD hD' φ r B S) *
        colourEntry k' k' (edgeEntry ℤ hD' S.1 T.1) else 0) = 0 := by
  have hcomm := sum_chainEntry_comp_edgeEntry φ B T
  have h := congrArg (colourEntry k k') hcomm
  simp only [map_sum] at h
  rw [Finset.sum_eq_zero (f := fun C : (ofLinkDiagram D).Layer (r + 1) => colourEntry k k'
    (edgeEntry ℤ hD B.1 C.1 ≫ chainEntry ℤ hD hD' φ (r + 1) C T)) fun C _ => ?_] at h
  · refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) h
    exact ((colourEntry_comp k k' _ _).trans (sum_colourEntry_mul_edgeEntry hT
      fun l => colourEntry k l (chainEntry ℤ hD hD' φ r B S))).symm
  · refine (colourEntry_comp k k' _ _).trans (Finset.sum_eq_zero fun l hl => ?_)
    exact mul_eq_zero_of_left (hk.colourEntry_edgeEntry_left (Finset.mem_filter.1 hl).2) _

open scoped Classical in
/-- At a canonical colouring the values of a chain map form a cocycle. -/
theorem sum_keyEdge_mul_colourEntry
    (ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD')
    {S : (ofLinkDiagram D).Layer r} {B : (ofLinkDiagram D').Layer (r + 1)} {k : PointColouring D}
    {k' : PointColouring D'} (hk' : IsCanonicalColour D' B.1 k') (hS : IsColoured D S.1 k) :
    ∑ T : (ofLinkDiagram D).Layer (r + 1), (if IsColoured D T.1 k then
      colourEntry k k (edgeEntry ℤ hD S.1 T.1) *
        colourEntry k k' (chainEntry ℤ hD hD' ψ (r + 1) T B) else 0) = 0 := by
  have hcomm := sum_chainEntry_comp_edgeEntry ψ S B
  have h := (congrArg (colourEntry k k') hcomm).symm
  simp only [map_sum] at h
  rw [Finset.sum_eq_zero (f := fun C => colourEntry k k'
    (chainEntry ℤ hD hD' ψ r S C ≫ edgeEntry ℤ hD' C.1 B.1)) fun C _ => ?_] at h
  · refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) h
    refine ((colourEntry_comp k k' _ _).trans ?_).symm
    by_cases hT : IsColoured D T.1 k
    · rw [if_pos hT, Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)]
      intro l hl hne
      by_contra hne'
      exact hne (eq_of_colourEntry_edgeEntry_ne_zero hS (Finset.mem_filter.1 hl).2
        fun e => hne' (mul_eq_zero_of_left e _)).symm
    · rw [if_neg hT]
      refine Finset.sum_eq_zero fun l hl => ?_
      by_contra hne'
      exact hT ((eq_of_colourEntry_edgeEntry_ne_zero hS (Finset.mem_filter.1 hl).2
        fun e => hne' (mul_eq_zero_of_left e _)) ▸ (Finset.mem_filter.1 hl).2)
  · refine (colourEntry_comp k k' _ _).trans (Finset.sum_eq_zero fun l hl => ?_)
    exact mul_eq_zero_of_right _ (hk'.colourEntry_edgeEntry_right (Finset.mem_filter.1 hl).2)

open scoped Classical in
/-- The value of a composite of chain maps between canonical colourings is the sum over the
canonical colourings in the middle. -/
theorem colourEntry_comp_eq_sum_canonical
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD')
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    {B : (ofLinkDiagram D).Layer r} {B'' : (ofLinkDiagram D'').Layer r}
    {k : PointColouring D} {k'' : PointColouring D''}
    (hk : IsCanonicalColour D B.1 k) (hk'' : IsCanonicalColour D'' B''.1 k'') :
    colourEntry k k'' (chainEntry ℤ hD hD'' (φ ≫ ψ) r B B'') =
      ∑ B' : (ofLinkDiagram D').Layer r,
        ∑ k' ∈ Finset.univ.filter (IsCanonicalColour D' B'.1),
          colourEntry k k' (chainEntry ℤ hD hD' φ r B B') *
            colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ r B' B'') := by
  have hcomp : chainEntry ℤ hD hD'' (φ ≫ ψ) r B B'' =
      ∑ B' : (ofLinkDiagram D').Layer r,
        chainEntry ℤ hD hD' φ r B B' ≫ chainEntry ℤ hD' hD'' ψ r B' B'' :=
    Mat_.comp_apply (φ.f r) (ψ.f r) B B''
  rw [hcomp, map_sum]
  simp only [colourEntry_comp]
  set F := fun (B' : (ofLinkDiagram D').Layer r) k' =>
    colourEntry k k' (chainEntry ℤ hD hD' φ r B B') *
      colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ r B' B'')
  suffices h : ∀ k', ∑ B' : (ofLinkDiagram D').Layer r,
      (if IsColoured D' B'.1 k' then F B' k' else 0) =
        ∑ B' : (ofLinkDiagram D').Layer r, if IsCanonicalColour D' B'.1 k' then F B' k' else 0 by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k' _ => h k', Finset.sum_comm]
  intro k'
  by_cases hcan : ∃ S, IsCanonicalColour D' S k'
  · obtain ⟨S, hS⟩ := hcan
    refine Finset.sum_congr rfl fun B' _ => if_congr ⟨fun h => ?_, fun h => h.toIsColoured⟩ rfl rfl
    rw [hS.eq_of_isColoured h]
    exact hS
  push Not at hcan
  refine Eq.trans ?_ (Finset.sum_eq_zero fun B' _ => if_neg (hcan B'.1)).symm
  by_cases hcol : ∃ S, IsColoured D' S k'
  swap
  · push Not at hcol
    exact Finset.sum_eq_zero fun B' _ => if_neg (hcol B'.1)
  obtain ⟨S₀, hS₀⟩ := hcol
  obtain ⟨c, hc⟩ := hS₀.exists_toggle (hcan S₀)
  have htog : ∀ S, c ∉ S → (IsColoured D' (insert c S) k' ↔ IsColoured D' S k') := fun S _ =>
    ⟨hc _ _ fun d hd => by simp [hd], hc _ _ fun d hd => by simp [hd]⟩
  let ht := fun S : Finset (Fin D'.numCrossings) => (S.card : ℤ) - D'.numNegative
  let v := fun S => if h : ht S = r then
    (if IsColoured D' S k' then colourEntry k k' (chainEntry ℤ hD hD' φ r B ⟨S, h⟩) else 0) else 0
  let f := fun S => if h : ht S = r then
    (if IsColoured D' S k' then colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ r ⟨S, h⟩ B'') else 0)
    else 0
  have hzero := sum_mul_eq_zero_of_unit_direction c (keyEdge hD' k' c) v f
    (fun S T h => if_neg h) (fun S hS => ?_) (fun U S hU hS => keyEdge_square htog hU hS)
    (fun T hT => ?_) fun S hS => ?_
  · refine Eq.trans (Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset ((ofLinkDiagram D').Layer r)).map
        ⟨Subtype.val, Subtype.val_injective⟩))
      fun S _ hS => ?_)) hzero
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun B' _ => ?_
      have hB : ht B'.1 = r := B'.2
      simp only [Function.Embedding.coeFn_mk, v, f]
      rw [dif_pos hB, dif_pos hB]
      split_ifs <;> simp [F]
    · rw [show v S = 0 from dif_neg fun h => hS (Finset.mem_map.2 ⟨⟨S, h⟩, Finset.mem_univ _, rfl⟩),
        zero_mul]
  · unfold keyEdge
    rw [if_pos (Finset.covBy_insert hS)]
    by_cases h : IsColoured D' S k'
    · rw [if_pos h, if_pos ((htog S hS).2 h)]
      exact isUnit_colourEntry_edgeEntry h ((htog S hS).2 h) (Finset.covBy_insert hS)
    · have h' : ¬IsColoured D' (insert c S) k' := fun h' => h ((htog S hS).1 h')
      rw [if_neg h, if_pos ⟨h', hS, rfl⟩]
      exact isUnit_one
  · -- the first map gives a cycle
    by_cases hTc : IsColoured D' T k'
    swap
    · refine Finset.sum_eq_zero fun S _ => ?_
      simp only [v]
      split_ifs with h₁ h₂ <;> simp [keyEdge, *]
    by_cases hTr : ht T = r + 1
    swap
    · refine Finset.sum_eq_zero fun S _ => ?_
      by_contra hne
      have hv : v S ≠ 0 := left_ne_zero_of_mul hne
      have hcov : S ⋖ T := by
        by_contra h'
        exact hne (mul_eq_zero_of_right _ (if_neg h'))
      have hSr : ht S = r := by
        by_contra h'
        exact hv (dif_neg h')
      obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
      simp only [ht, Finset.card_insert_of_notMem ha] at hTr hSr
      omega
    refine Eq.trans ?_ (sum_colourEntry_mul_keyEdge φ (T := ⟨T, hTr⟩) hk hTc)
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset ((ofLinkDiagram D').Layer r)).map
        ⟨Subtype.val, Subtype.val_injective⟩)) fun S _ hS' => ?_).symm ?_
    · rw [show v S = 0 from
        dif_neg fun h => hS' (Finset.mem_map.2 ⟨⟨S, h⟩, Finset.mem_univ _, rfl⟩), zero_mul]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hSr : ht S.1 = r := S.2
    simp only [Function.Embedding.coeFn_mk, v]
    rw [dif_pos hSr]
    by_cases hSc : IsColoured D' S.1 k'
    · rw [if_pos hSc, if_pos hSc]
      unfold keyEdge
      by_cases hcov : S.1 ⋖ T
      · exact congrArg (colourEntry k k' (chainEntry ℤ hD hD' φ r B S) * ·)
          ((if_pos hcov).trans ((if_pos hSc).trans (if_pos hTc)))
      · exact congrArg (colourEntry k k' (chainEntry ℤ hD hD' φ r B S) * ·)
          ((if_neg hcov).trans (colourEntry_edgeEntry_of_not_covBy hcov).symm)
    · rw [if_neg hSc, if_neg hSc, zero_mul]
  · -- the second map gives a cocycle
    by_cases hSc : IsColoured D' S k'
    swap
    · refine Finset.sum_eq_zero fun T _ => ?_
      simp only [f]
      split_ifs with h₁ h₂ <;> simp [keyEdge, *]
    by_cases hSr : ht S + 1 = r
    swap
    · refine Finset.sum_eq_zero fun T _ => ?_
      by_contra hne
      have hcov : S ⋖ T := by
        by_contra h'
        exact hne (mul_eq_zero_of_left (if_neg h') _)
      have hTr : ht T = r := by
        by_contra h'
        exact right_ne_zero_of_mul hne (dif_neg h')
      obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
      simp only [ht, Finset.card_insert_of_notMem ha] at hTr hSr
      omega
    subst hSr
    refine Eq.trans ?_ (sum_keyEdge_mul_colourEntry ψ (S := ⟨S, rfl⟩) hk'' hSc)
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset ((ofLinkDiagram D').Layer (ht S + 1))).map
        ⟨Subtype.val, Subtype.val_injective⟩)) fun T _ hT' => ?_).symm ?_
    · rw [show f T = 0 from
        dif_neg fun h => hT' (Finset.mem_map.2 ⟨⟨T, h⟩, Finset.mem_univ _, rfl⟩), mul_zero]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTr : ht T.1 = ht S + 1 := T.2
    simp only [Function.Embedding.coeFn_mk, f]
    rw [dif_pos hTr]
    by_cases hTc : IsColoured D' T.1 k'
    · rw [if_pos hTc, if_pos hTc]
      unfold keyEdge
      by_cases hcov : S ⋖ T.1
      · exact congrArg (· * colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ (ht S + 1) T B''))
          ((if_pos hcov).trans ((if_pos hSc).trans (if_pos hTc)))
      · exact congrArg (· * colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ (ht S + 1) T B''))
          ((if_neg hcov).trans (colourEntry_edgeEntry_of_not_covBy hcov).symm)
    · rw [if_neg hTc, if_neg hTc, mul_zero]

/-- Homotopic maps have one value between canonical colourings. -/
theorem IsCanonicalColour.colourEntry_eq_of_homotopy
    {φ ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'} (h : Homotopy φ ψ)
    {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
    {k' : PointColouring D'} (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') :
    colourEntry k k' (chainEntry ℤ hD hD' φ r B B') =
      colourEntry k k' (chainEntry ℤ hD hD' ψ r B B') := by
  refine undottedColour_eq_of_homotopy h (fun C w => ?_) fun r' hr' C w => ?_
  · exact (congrArg _ (bracket_d ℤ hD r B C)).trans (hk.undottedColour_edgeEntry_left w)
  · subst hr'
    exact (congrArg _ (bracket_d ℤ hD' r' C B')).trans (hk'.undottedColour_edgeEntry_right w)

end Canon.LinkHomology
