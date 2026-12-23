/-
A subdivided gluing as the skeleton of a sweep.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideEdgeLifts

/-!
# The skeleton of a sweep over a subdivided gluing

The lifts of the vertices of a subdivision on the edges of the tetrahedra are numbered by the
points of an order large enough, symmetrically, so that glued points get glued lifts.  With the
lifted edges this is the skeleton over which a sweep is read.

## Main definitions

* `NormalSurfaces.edgePos`: the lift at a point of the order.

## Main results

* `NormalSurfaces.edgePos_corner`, `NormalSurfaces.spot_edgePos_ne_vertex`: corners go to the
  vertices of the gluing, and no other point does.
* `NormalSurfaces.exists_edgePos_eq`: every lift on an edge is the place of a point.
-/

open Equiv Set Finset Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

variable {σ : Type} (K : TetrahedralGluing σ) [DecidableEq K.secondSubdivision.Vertices]
  [Fintype K.secondSubdivision.Vertices]
  (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ))

/-- The corners at which a point has weight. -/
def weightSupport {N : ℕ} (p : Point N) : Finset (Fin 4) :=
  Finset.univ.filter fun c => p.1 c ≠ 0

/-- The lift at a point of order `2 M`: the coordinates take their values in increasing order of
the weights. -/
def edgePos (hfin : T.faces.Finite) (M : ℕ) (t : σ) (p : Point (2 * M)) : Fin 4 → ℝ := fun c =>
  sortedNth (coordValues K T hfin t (weightSupport p) c)
    (padIndex ((coordValues K T hfin t (weightSupport p) c).card - 1) M (p.1 c))

variable {K T} {hfin : T.faces.Finite} {M : ℕ}

section Positions

variable (hT : IsSubdivision T (subdivisionComplex K))
include hT

/-- Off an edge the lifts have the value zero alone. -/
theorem coordValues_eq_zero (t : σ) {S : Finset (Fin 4)} (hS : S.Nonempty) {c : Fin 4}
    (hc : c ∉ S) : coordValues K T hfin t S c = {0} := by
  ext x
  rw [mem_coordValues, Finset.mem_singleton]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy.2.1 c hc,
    fun e => ⟨_, single_mem_liftSet hT t hS.choose_spec, e ▸ Pi.single_eq_of_ne
      (fun h : c = hS.choose => hc (h ▸ hS.choose_spec)) _⟩⟩

omit [Fintype K.secondSubdivision.Vertices] hT in
/-- On an edge the values of one coordinate are those of the other reflected. -/
theorem coordValues_snd (t : σ) {a b : Fin 4} (hab : a ≠ b) :
    coordValues K T hfin t {a, b} b = (coordValues K T hfin t {a, b} a).image (1 - ·) := by
  ext x
  simp only [Finset.mem_image, mem_coordValues]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y a, ⟨y, hy, rfl⟩, (liftSet_apply_snd hab hy).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, liftSet_apply_snd hab hy⟩

/-- The values on an edge run from zero to one through one half. -/
theorem coordValues_ends (t : σ) {a b : Fin 4} (hab : a ≠ b) :
    3 ≤ (coordValues K T hfin t {a, b} a).card ∧
      sortedNth (coordValues K T hfin t {a, b} a) 0 = 0 ∧
      sortedNth (coordValues K T hfin t {a, b} a)
        ((coordValues K T hfin t {a, b} a).card - 1) = 1 := by
  set A := coordValues K T hfin t {a, b} a
  have h₀ : (0 : ℝ) ∈ A := (mem_coordValues K T).2
    ⟨_, single_mem_liftSet hT t (a := b) (by simp), Pi.single_eq_of_ne hab _⟩
  have h₁ : (1 : ℝ) ∈ A :=
    (mem_coordValues K T).2 ⟨_, single_mem_liftSet hT t (a := a) (by simp), Pi.single_eq_same _ _⟩
  have h₂ : (1 / 2 : ℝ) ∈ A :=
    (mem_coordValues K T).2 ⟨_, middle_mem_liftSet hT t hab, by simp⟩
  have hcard : 3 ≤ A.card :=
    (show 3 ≤ ({0, 1, 1 / 2} : Finset ℝ).card by norm_num).trans
      (Finset.card_le_card (by simp [Finset.insert_subset_iff, h₀, h₁]; simpa using h₂))
  have hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (mem_coordValues K T).1 hx
    exact ⟨hy.1.1 a, (Finset.single_le_sum (fun i _ => hy.1.1 i) (Finset.mem_univ a)).trans
      hy.1.2.le⟩
  refine ⟨hcard, ?_, ?_⟩
  · obtain ⟨i, hi, e⟩ := exists_sortedNth_eq h₀
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact e
    · have := sortedNth_lt hpos hi
      linarith [(hA _ (sortedNth_mem (by omega : 0 < A.card))).1]
  · obtain ⟨i, hi, e⟩ := exists_sortedNth_eq h₁
    rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with he | hlt
    · exact he ▸ e
    · have := sortedNth_lt hlt (Nat.sub_lt (by omega) one_pos)
      linarith [(hA _ (sortedNth_mem (Nat.sub_lt (by omega : 0 < A.card) one_pos))).2]

/-- The lift at a point of an edge is the lift whose coordinate has the padded number of the
weight. -/
theorem edgePos_spec (t : σ) {p : Point (2 * M)} {a b : Fin 4} (hab : a ≠ b)
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) :
    edgePos K T hfin M t p ∈ liftSet K T t {a, b} ∧
      edgePos K T hfin M t p a = sortedNth (coordValues K T hfin t {a, b} a)
        (padIndex ((coordValues K T hfin t {a, b} a).card - 1) M (p.1 a)) := by
  have hsum : p.1 a + p.1 b = 2 * M + 1 :=
    (Fintype.sum_eq_add a b hab fun c hc => hp c hc.1 hc.2).symm.trans p.2.1
  obtain ⟨hcard, hend₀, hend₁⟩ := coordValues_ends (hfin := hfin) hT t hab
  -- a point at a corner
  have hcorner : ∀ {c d : Fin 4}, p.1 c = 2 * M + 1 → d ≠ c → (∀ e, e ≠ c → p.1 e = 0) →
      edgePos K T hfin M t p = Pi.single c 1 := by
    intro c d hc hd h0
    have hS : weightSupport p = {c} := by
      ext e
      simp only [weightSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun he => by_contra fun h => he (h0 e h), fun he => by subst he; omega⟩
    funext e
    rcases eq_or_ne e c with rfl | he
    · have : coordValues K T hfin t {e} e = {1} := by
        ext x
        rw [mem_coordValues, Finset.mem_singleton]
        refine ⟨fun ⟨y, hy, h⟩ => h ▸ ?_, fun h => ⟨_, single_mem_liftSet hT t
          (Finset.mem_singleton_self e), h ▸ Pi.single_eq_same e _⟩⟩
        exact (Fintype.sum_eq_single e fun i hi => hy.2.1 i (by simpa using hi)).symm.trans hy.1.2
      simp [edgePos, hS, this, padIndex]
    · rw [Pi.single_eq_of_ne he]
      simp [edgePos, hS, coordValues_eq_zero hT t (Finset.singleton_nonempty c)
        (show e ∉ ({c} : Finset (Fin 4)) by simpa using he), padIndex]
  rcases Nat.eq_zero_or_pos (p.1 a) with ha | ha
  · rw [hcorner (c := b) (d := a) (by omega) hab fun e he => ?_]
    · exact ⟨single_mem_liftSet hT t (by simp), by
        rw [Pi.single_eq_of_ne hab, ha, padIndex_zero, hend₀]⟩
    · rcases eq_or_ne e a with rfl | hea
      exacts [ha, hp e hea he]
  rcases Nat.eq_zero_or_pos (p.1 b) with hb | hb
  · rw [hcorner (c := a) (d := b) (by omega) hab.symm fun e he => ?_]
    · exact ⟨single_mem_liftSet hT t (by simp), by
        rw [Pi.single_eq_same, show p.1 a = 2 * M + 1 by omega, padIndex_last, hend₁]⟩
    · rcases eq_or_ne e b with rfl | heb
      exacts [hb, hp e he heb]
  -- an inner point
  have hS : weightSupport p = {a, b} := by
    ext e
    simp only [weightSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun he => or_iff_not_imp_left.2 fun h₁ => by_contra fun h₂ => he (hp e h₁ h₂),
      by rintro (rfl | rfl) <;> omega⟩
  set A := coordValues K T hfin t {a, b} a with hA
  have hi : padIndex (A.card - 1) M (p.1 a) < A.card :=
    lt_of_le_of_lt (padIndex_le _ _ _) (by omega)
  obtain ⟨y, hy, hya⟩ := (mem_coordValues K T).1 (sortedNth_mem hi)
  have he : edgePos K T hfin M t p = y := by
    funext e
    by_cases hea : e = a
    · subst hea; simp only [edgePos, hS]; exact hya.symm
    by_cases heb : e = b
    · subst heb
      simp only [edgePos, hS]
      rw [coordValues_snd t hab, Finset.card_image_of_injective _ sub_right_injective,
        padIndex_reverse hsum, ← hA,
        sortedNth_image_sub 1 hi, ← hya, liftSet_apply_snd hab hy]
    · simp [edgePos, hS, coordValues_eq_zero hT t (Finset.insert_nonempty a {b})
        (show e ∉ ({a, b} : Finset (Fin 4)) by simp [hea, heb]), padIndex,
        hy.2.1 e (by simp [hea, heb])]
  exact ⟨he ▸ hy, he ▸ hya⟩

omit [Fintype K.secondSubdivision.Vertices] hT in
/-- An edge has no more values than there are lifts. -/
theorem card_coordValues_le (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) (t : σ)
    (S : Finset (Fin 4)) (c : Fin 4) : (coordValues K T hfin t S c).card ≤ M := by
  refine le_trans ?_ (hM t)
  rw [Set.ncard_eq_toFinset_card _ (finite_liftSet K T hfin t Finset.univ)]
  refine le_trans ?_ (Finset.card_image_le (f := fun y => y c))
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := (mem_coordValues K T).1 hx
  exact Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨hz.1, by simp, hz.2.2⟩)

/-- The lift at a point is a lift with the zero coordinates of the point. -/
theorem edgePos_mem (t : σ) (p : Point (2 * M)) :
    edgePos K T hfin M t p ∈ liftSet K T t Finset.univ ∧
      ∀ c, edgePos K T hfin M t p c = 0 ↔ p.1 c = 0 := by
  obtain ⟨a, b, hab, hp⟩ := exists_pair p
  obtain ⟨hy, hya⟩ := edgePos_spec (hfin := hfin) hT t hab hp
  refine ⟨⟨hy.1, fun d hd => absurd (Finset.mem_univ d) hd, hy.2.2⟩, fun c => ?_⟩
  have hsum : p.1 a + p.1 b = 2 * M + 1 :=
    (Fintype.sum_eq_add a b hab fun c hc => hp c hc.1 hc.2).symm.trans p.2.1
  obtain ⟨hcard, hend₀, hend₁⟩ := coordValues_ends (hfin := hfin) hT t hab
  set A := coordValues K T hfin t {a, b} a
  have hfirst : edgePos K T hfin M t p a = 0 ↔ p.1 a = 0 := by
    rw [hya]
    refine ⟨fun h => by_contra fun hne => ?_, fun h => by rw [h, padIndex_zero, hend₀]⟩
    rcases (Nat.zero_le (p.1 b)).eq_or_lt with hb | hb
    · rw [show p.1 a = 2 * M + 1 by omega, padIndex_last, hend₁] at h
      norm_num at h
    · have hin := padIndex_mem_Ioo (n := A.card - 1) (M := M) (k := p.1 a) (by omega) (by omega)
        (by omega)
      have := sortedNth_lt (s := A) hin.1 (by omega)
      rw [hend₀, h] at this
      exact lt_irrefl _ this
  by_cases hca : c = a
  · exact hca ▸ hfirst
  by_cases hcb : c = b
  · subst hcb
    rw [liftSet_apply_snd hab hy, sub_eq_zero, hya]
    refine ⟨fun h => by_contra fun hne => ?_, fun h => by
      rw [show p.1 a = 2 * M + 1 by omega, padIndex_last, hend₁]⟩
    rcases (Nat.zero_le (p.1 a)).eq_or_lt with ha | ha
    · rw [← ha, padIndex_zero, hend₀] at h
      norm_num at h
    · have hin := padIndex_mem_Ioo (n := A.card - 1) (M := M) (k := p.1 a) (by omega) (by omega)
        (by omega)
      have := sortedNth_lt (s := A) hin.2 (by omega)
      rw [hend₁, ← h] at this
      exact lt_irrefl _ this
  · exact iff_of_true (hy.2.1 c (by simp [hca, hcb])) (hp c hca hcb)

/-- Along an edge the lifts follow the weights. -/
theorem edgePos_le (t : σ) {p q : Point (2 * M)} {a b : Fin 4} (hab : a ≠ b)
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0)
    (h : p.1 a ≤ q.1 a) : edgePos K T hfin M t p a ≤ edgePos K T hfin M t q a := by
  obtain ⟨hcard, -⟩ := coordValues_ends (hfin := hfin) hT t hab
  rw [(edgePos_spec hT t hab hp).2, (edgePos_spec hT t hab hq).2]
  rcases (monotone_padIndex ((coordValues K T hfin t {a, b} a).card - 1) M h).eq_or_lt with e | hlt
  · rw [e]
  · exact (sortedNth_lt hlt (lt_of_le_of_lt (padIndex_le _ _ _) (by omega))).le

/-- Every lift on an edge is the lift at a point, the order being large. -/
theorem exists_edgePos_eq (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) (t : σ)
    {a b : Fin 4} (hab : a ≠ b) {y : Fin 4 → ℝ} (hy : y ∈ liftSet K T t {a, b}) :
    ∃ p : Point (2 * M), (∀ c, c ≠ a → c ≠ b → p.1 c = 0) ∧ edgePos K T hfin M t p = y := by
  obtain ⟨i, hi, hiy⟩ := exists_sortedNth_eq
    ((mem_coordValues K T (hfin := hfin)).2 ⟨y, hy, rfl⟩ :
      y a ∈ coordValues K T hfin t {a, b} a)
  have hbound := card_coordValues_le (hfin := hfin) hM t {a, b} a
  obtain ⟨k, hk, hki⟩ := exists_padIndex_eq (n := (coordValues K T hfin t {a, b} a).card - 1)
    (M := M) (i := i) (by omega) (by omega)
  obtain ⟨p, hp, hpk⟩ := exists_point (N := 2 * M) hab hk
  refine ⟨p, hp, liftSet_ext hab (edgePos_spec hT t hab hp).1 hy ?_⟩
  rw [(edgePos_spec hT t hab hp).2, hpk, hki, hiy]

/-- Neighbouring points have one lift or neighbouring lifts. -/
theorem edgePos_adj (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) (t : σ)
    {p q : Point (2 * M)} (h : p.Adj q) :
    edgePos K T hfin M t p = edgePos K T hfin M t q ∨
      IsLiftedEdge K T t (edgePos K T hfin M t p) (edgePos K T hfin M t q) := by
  obtain ⟨a, b, hab, h0, ha, -⟩ := h
  have hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c h₁ h₂ => (h0 c h₁ h₂).2
  have hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c h₁ h₂ => (h0 c h₁ h₂).1
  obtain ⟨hpm, hpa⟩ := edgePos_spec (hfin := hfin) hT t hab hp
  obtain ⟨hqm, hqa⟩ := edgePos_spec (hfin := hfin) hT t hab hq
  obtain ⟨hcard, -⟩ := coordValues_ends (hfin := hfin) hT t hab
  set A := coordValues K T hfin t {a, b} a
  have hsmall : A.card - 1 ≤ 2 * M + 1 := by
    have := card_coordValues_le (hfin := hfin) hM t {a, b} a
    change A.card ≤ M at this
    omega
  rw [← ha] at hpa
  set i := padIndex (A.card - 1) M (q.1 a)
  set j := padIndex (A.card - 1) M (q.1 a + 1)
  have hj : j < A.card := lt_of_le_of_lt (padIndex_le _ _ _) (by omega)
  rcases (monotone_padIndex (A.card - 1) M (Nat.le_succ (q.1 a)) : i ≤ j).eq_or_lt with e | hlt
  · exact .inl (liftSet_ext hab hpm hqm (by rw [hpa, hqa]; exact congrArg _ e.symm))
  · refine .inr (isLiftedEdge_of_consecutive hT hab hqm hpm ?_ fun x hx => ?_).symm
    · rw [hqa, hpa]; exact sortedNth_lt hlt hj
    · rw [hqa, hpa, show j = i + 1 from le_antisymm (padIndex_succ_le hsmall _) hlt]
      exact not_sortedNth_between (by
        have := padIndex_succ_le hsmall (M := M) (n := A.card - 1) (q.1 a)
        omega) ((mem_coordValues K T).2 ⟨x, hx, rfl⟩)

omit [Fintype K.secondSubdivision.Vertices] hT in
/-- Glued points have glued lifts. -/
theorem edgePos_map (f : σ × Fin 4) {p : Point (2 * M)} (hp : p.OnFace f.2) :
    edgePos K T hfin M (K.partner f).1 (p.map (K.vertexMap f)) =
      relabel (K.vertexMap f) (edgePos K T hfin M f.1 p) := by
  set τ := K.vertexMap f
  have hb : τ.symm (K.partner f).2 = f.2 := by rw [← K.vertexMap_self f, symm_apply_apply]
  have hsupp : weightSupport (p.map τ) = (weightSupport p).map τ.toEmbedding := by
    ext c
    rw [Finset.mem_map_equiv, weightSupport, weightSupport, Finset.mem_filter, Finset.mem_filter]
    simp [Point.map]
  have ha : f.2 ∉ weightSupport p := fun h => (Finset.mem_filter.1 h).2 hp
  have hset : ∀ c, coordValues K T hfin (K.partner f).1 ((weightSupport p).map τ.toEmbedding) c =
      coordValues K T hfin f.1 (weightSupport p) (τ.symm c) := by
    intro c
    ext x
    simp only [mem_coordValues]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : z (K.partner f).2 = 0 := hz.2.1 _ (by rw [Finset.mem_map_equiv, hb]; exact ha)
      have hback := spot_relabel K (t := (K.partner f).1) (a := (K.partner f).2) hz.1 hz0
      rw [Prod.mk.eta, K.partner_partner, K.vertexMap_partner] at hback
      refine ⟨relabel τ⁻¹ z, ⟨⟨fun i => hz.1.1 _, (Equiv.sum_comp _ z).trans hz.1.2⟩,
        fun d hd => hz.2.1 _ ?_, hback ▸ hz.2.2⟩, ?_⟩
      · rw [Finset.mem_map_equiv]
        simpa [Perm.inv_def] using hd
      · simp [relabel, Perm.inv_def]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨relabel τ y, ⟨⟨fun i => hy.1.1 _, (Equiv.sum_comp _ y).trans hy.1.2⟩,
        fun d hd => hy.2.1 _ fun h => hd (by rwa [Finset.mem_map_equiv]), ?_⟩, rfl⟩
      rw [spot_relabel K (t := f.1) (a := f.2) hy.1 (hy.2.1 _ ha)]
      exact hy.2.2
  funext c
  simp only [edgePos, relabel, hsupp, hset]
  rfl

end Positions

section Vertices

variable (hT : IsSubdivision T (subdivisionComplex K))
include hT

/-- A corner has the corner as its lift. -/
theorem edgePos_corner (t : σ) (a : Fin 4) :
    edgePos K T hfin M t (Point.corner (2 * M) a) = Pi.single a 1 := by
  obtain ⟨hy, hz⟩ := edgePos_mem (hfin := hfin) hT t (Point.corner (2 * M) a)
  have h0 : ∀ c, c ≠ a → edgePos K T hfin M t (Point.corner (2 * M) a) c = 0 := fun c hc =>
    (hz c).2 (by simp [Point.corner, hc])
  funext c
  rcases eq_or_ne c a with rfl | hc
  · rw [Pi.single_eq_same]
    exact (Fintype.sum_eq_single c fun d hd => h0 d hd).symm.trans hy.1.2
  · rw [h0 c hc, Pi.single_eq_of_ne hc]

/-- An inner point does not stand at a vertex of the gluing. -/
theorem spot_edgePos_ne_vertex (t t' : σ) {p : Point (2 * M)} (hp : ∀ c, p.1 c ≠ 2 * M + 1)
    (a : Fin 4) : spot K t (edgePos K T hfin M t p) ≠ K.secondWeights (K.vertex t' a) := by
  intro h
  obtain ⟨hy, hz⟩ := edgePos_mem (hfin := hfin) hT t p
  obtain ⟨b, hb⟩ := eq_single_of_spot_eq_vertex hy.1 h
  exact hp b ((Fintype.sum_eq_single b fun c hc =>
    (hz c).1 (by rw [hb, Pi.single_eq_of_ne hc])).symm.trans
    p.2.1)

end Vertices

end NormalSurfaces
