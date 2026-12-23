/-
Natural maps of the edges that carry finitely many points onto as many others.
-/
import Canon.Lemmas.NormalSurface.GluingPieces

/-!
# Natural maps of the edges

Two sets of equally many points inside the unit interval are carried onto one another by an
increasing homeomorphism, and this can be chosen to commute with the reversal of the interval.
On the edges of a tetrahedron these maps give a map of the 1-skeleton which is determined by the
points alone, so it commutes with every relabelling of the corners and respects every gluing.

## Main definitions

* `NormalSurface.edgePositions`: the positions of the points of a set on an oriented edge.
* `NormalSurface.edgeMap`: the natural increasing map.
-/

open Set

namespace NormalSurface

/-- An increasing map of the line that moves one point and fixes a half-line below it and the
points `0` and `1`. -/
theorem exists_strictMono_move {a r q : ℝ} (ha : 0 ≤ a) (har : a < r) (haq : a < q) (hr : r < 1)
    (hq : q < 1) : ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧ h 0 = 0 ∧ h 1 = 1 ∧ h r = q ∧
      ∀ u ≤ a, h u = u := by
  set s := (q - a) / (r - a) with hs
  set t := (1 - q) / (1 - r) with ht
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  let L₁ : ℝ → ℝ := fun u => a + s * (u - a)
  let L₂ : ℝ → ℝ := fun u => 1 + t * (u - 1)
  have hL₁ : StrictMono L₁ := fun u v huv => by
    simp only [L₁]
    nlinarith
  have hL₂ : StrictMono L₂ := fun u v huv => by
    simp only [L₂]
    nlinarith
  have hr₁ : L₁ r = q := by
    simp only [L₁, hs]
    rw [div_mul_cancel₀ _ (by linarith : r - a ≠ 0)]
    ring
  have hr₂ : L₂ r = q := by
    simp only [L₂, ht]
    rw [show r - 1 = -(1 - r) by ring, mul_neg, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - r ≠ 0)]
    ring
  rcases le_total r q with hrq | hrq
  · have hs1 : 1 ≤ s := by rw [hs, one_le_div (by linarith)]; linarith
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
    have hlow : ∀ u ≤ a, max u (min (L₁ u) (L₂ u)) = u := fun u hu =>
      max_eq_left ((min_le_left _ _).trans (by
        simp only [L₁]
        nlinarith))
    refine ⟨fun u => max u (min (L₁ u) (L₂ u)), by fun_prop,
      fun u v huv => max_lt_max huv (min_lt_min (hL₁ huv) (hL₂ huv)), hlow 0 ha, ?_, ?_, hlow⟩
    · exact max_eq_left ((min_le_right _ _).trans (by simp [L₂]))
    · show max r (min (L₁ r) (L₂ r)) = q
      rw [hr₁, hr₂, min_self, max_eq_right hrq]
  · have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; linarith
    have ht1 : 1 ≤ t := by rw [ht, one_le_div (by linarith)]; linarith
    have hlow : ∀ u ≤ a, min u (max (L₁ u) (L₂ u)) = u := fun u hu =>
      min_eq_left ((le_max_left _ _).trans' (by
        simp only [L₁]
        nlinarith))
    refine ⟨fun u => min u (max (L₁ u) (L₂ u)), by fun_prop,
      fun u v huv => min_lt_min huv (max_lt_max (hL₁ huv) (hL₂ huv)), hlow 0 ha, ?_, ?_, hlow⟩
    · exact min_eq_left ((le_max_right _ _).trans' (by simp [L₂]))
    · show min r (max (L₁ r) (L₂ r)) = q
      rw [hr₁, hr₂, max_self, min_eq_right hrq]

/-- An increasing map of the line fixing `0` and `1` carries equally many points of the open unit
interval onto one another. -/
theorem exists_strictMono_image_eq (P Q : Finset ℝ) (hP : ∀ p ∈ P, p ∈ Ioo (0 : ℝ) 1)
    (hQ : ∀ q ∈ Q, q ∈ Ioo (0 : ℝ) 1) (h : P.card = Q.card) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧ g 1 = 1 ∧ g '' P = Q := by
  classical
  induction P using Finset.induction_on_max generalizing Q with
  | empty =>
    refine ⟨id, continuous_id, strictMono_id, rfl, rfl, ?_⟩
    rw [Finset.card_eq_zero.1 (h.symm.trans Finset.card_empty)]
    simp
  | insert p P hmax ih =>
    have hp : p ∉ P := fun hm => (hmax p hm).false
    rw [Finset.card_insert_of_notMem hp] at h
    have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨g, hgc, hgm, hg0, hg1, hgP⟩ := ih (Q.erase (Q.max' hne))
      (fun x hx => hP x (Finset.mem_insert_of_mem hx))
      (fun x hx => hQ x (Finset.mem_of_mem_erase hx))
      (by rw [Finset.card_erase_of_mem (Q.max'_mem hne)]; omega)
    set q := Q.max' hne with hqdef
    set a := (insert 0 (Q.erase q)).max' (Finset.insert_nonempty _ _) with hadef
    have hp01 := hP p (Finset.mem_insert_self _ _)
    have hq01 := hQ q (Q.max'_mem hne)
    have ha0 : 0 ≤ a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hlt : ∀ x ∈ insert 0 (Q.erase q), x < g p ∧ x < q := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨hg0 ▸ hgm hp01.1, hq01.1⟩
      · refine ⟨?_, lt_of_le_of_ne (Q.le_max' x (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)⟩
        obtain ⟨y, hy, rfl⟩ := hgP.symm.subset (Finset.mem_coe.2 hx)
        exact hgm (hmax y hy)
    obtain ⟨k, hkc, hkm, hk0, hk1, hkr, hklow⟩ := exists_strictMono_move ha0
      (hlt a (Finset.max'_mem _ _)).1 (hlt a (Finset.max'_mem _ _)).2 (hg1 ▸ hgm hp01.2) hq01.2
    refine ⟨k ∘ g, hkc.comp hgc, hkm.comp hgm, by simp [hg0, hk0], by simp [hg1, hk1], ?_⟩
    rw [Finset.coe_insert, image_insert_eq, image_comp, hgP, Function.comp_apply, hkr,
      (image_congr fun x hx => hklow x
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem hx))).trans (image_id' _),
      ← Finset.coe_insert, Finset.insert_erase (Q.max'_mem hne)]

/-- Increasing maps with the same image of a finite set agree on it. -/
theorem eqOn_of_image_eq {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) {P : Set ℝ}
    (hP : P.Finite) (h : f '' P = g '' P) : EqOn f g P := by
  by_contra hne
  have hfin : {p ∈ P | f p ≠ g p}.Finite := hP.subset fun p hp => hp.1
  obtain ⟨p, hp⟩ := hfin.exists_minimal (by
    simp only [EqOn, not_forall] at hne
    obtain ⟨p, hp, hpne⟩ := hne
    exact ⟨p, hp, hpne⟩)
  obtain ⟨⟨hpP, hpne⟩, hmin⟩ := hp
  have key : ∀ {u v : ℝ → ℝ}, StrictMono u → StrictMono v → u '' P = v '' P →
      (∀ q ∈ P, q < p → u q = v q) → ¬ u p < v p := fun {u v} hu hv he hlow hlt => by
    obtain ⟨q, hq, hqe⟩ := he.subset ⟨p, hpP, rfl⟩
    have hqp : q < p := hv.lt_iff_lt.1 (hqe.symm ▸ hlt)
    exact hqp.ne (hu.injective (by rw [hlow q hq hqp, hqe]))
  have hlow : ∀ q ∈ P, q < p → f q = g q := fun q hq hqp => by
    by_contra hn
    exact (hmin ⟨hq, hn⟩ hqp.le).not_gt hqp
  rcases lt_or_gt_of_ne hpne with hlt | hlt
  · exact key hf hg h hlow hlt
  · exact key hg hf h.symm (fun q hq hqp => (hlow q hq hqp).symm) hlt

/-- Reversal of the unit interval. -/
theorem image_reverse_reverse (P : Set ℝ) :
    (fun u : ℝ => 1 - u) '' ((fun u : ℝ => 1 - u) '' P) = P := by
  simp [image_image]

open Classical in
/-- An increasing map fixing `0` and `1` with `P` going onto `Q`, if there is one. -/
noncomputable def sortMap (P Q : Set ℝ) : ℝ → ℝ :=
  if h : ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧ g 1 = 1 ∧ g '' P = Q then h.choose
  else id

/-- The natural increasing map of the interval with `P` going onto `Q`: it commutes with the
reversal of the interval. -/
noncomputable def edgeMap (P Q : Set ℝ) (u : ℝ) : ℝ :=
  (sortMap P Q u + 1 -
    sortMap ((fun v => 1 - v) '' P) ((fun v => 1 - v) '' Q) (1 - u)) / 2

/-- The natural map commutes with the reversal. -/
theorem edgeMap_reverse (P Q : Set ℝ) (u : ℝ) :
    edgeMap ((fun v => 1 - v) '' P) ((fun v => 1 - v) '' Q) u = 1 - edgeMap P Q (1 - u) := by
  rw [edgeMap, edgeMap, image_reverse_reverse, image_reverse_reverse, sub_sub_cancel]
  ring

/-- The sorting map always fixes the ends and is increasing. -/
theorem sortMap_properties (P Q : Set ℝ) : Continuous (sortMap P Q) ∧ StrictMono (sortMap P Q) ∧
    sortMap P Q 0 = 0 ∧ sortMap P Q 1 = 1 := by
  unfold sortMap
  split_ifs with h
  · exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2.1⟩
  · exact ⟨continuous_id, strictMono_id, rfl, rfl⟩

/-- The natural map is continuous. -/
theorem continuous_edgeMap (P Q : Set ℝ) : Continuous (edgeMap P Q) :=
  (((sortMap_properties P Q).1.add continuous_const).sub
    ((sortMap_properties _ _).1.comp (continuous_const.sub continuous_id))).div_const 2

/-- The natural map increases. -/
theorem strictMono_edgeMap (P Q : Set ℝ) : StrictMono (edgeMap P Q) := fun u v huv => by
  have h₁ := (sortMap_properties P Q).2.1 huv
  have h₂ := (sortMap_properties ((fun v => 1 - v) '' P) ((fun v => 1 - v) '' Q)).2.1
    (show (1 : ℝ) - v < 1 - u by linarith)
  simp only [edgeMap]
  linarith

/-- The natural map fixes the first end. -/
theorem edgeMap_zero (P Q : Set ℝ) : edgeMap P Q 0 = 0 := by
  simp [edgeMap, (sortMap_properties _ _).2.2.1, (sortMap_properties _ _).2.2.2]

/-- The natural map fixes the second end. -/
theorem edgeMap_one (P Q : Set ℝ) : edgeMap P Q 1 = 1 := by
  simp [edgeMap, (sortMap_properties _ _).2.2.1, (sortMap_properties _ _).2.2.2]

/-- The sorting map carries equally many inner points onto one another. -/
theorem image_sortMap {P Q : Set ℝ} (hP : P ⊆ Ioo 0 1) (hQ : Q ⊆ Ioo 0 1) (hPf : P.Finite)
    (hQf : Q.Finite) (h : P.ncard = Q.ncard) : sortMap P Q '' P = Q := by
  have hex : ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧ g 1 = 1 ∧ g '' P = Q := by
    have := exists_strictMono_image_eq hPf.toFinset hQf.toFinset
      (fun p hp => hP (hPf.mem_toFinset.1 hp)) (fun q hq => hQ (hQf.mem_toFinset.1 hq))
      (by rwa [← ncard_eq_toFinset_card P hPf, ← ncard_eq_toFinset_card Q hQf])
    simpa using this
  rw [sortMap, dif_pos hex]
  exact hex.choose_spec.2.2.2.2

/-- **The natural map carries equally many inner points onto one another.** -/
theorem image_edgeMap {P Q : Set ℝ} (hP : P ⊆ Ioo 0 1) (hQ : Q ⊆ Ioo 0 1) (hPf : P.Finite)
    (hQf : Q.Finite) (h : P.ncard = Q.ncard) : edgeMap P Q '' P = Q := by
  have hinj : Function.Injective fun v : ℝ => 1 - v := sub_right_injective
  have hmem : ∀ {R : Set ℝ}, R ⊆ Ioo 0 1 → (fun v : ℝ => 1 - v) '' R ⊆ Ioo 0 1 := fun hR => by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨sub_pos.2 (hR hv).2, by linarith [(hR hv).1]⟩
  set s' := sortMap ((fun v => 1 - v) '' P) ((fun v => 1 - v) '' Q)
  have h₁ := image_sortMap hP hQ hPf hQf h
  have h₂ : (fun u => 1 - s' (1 - u)) '' P = Q := by
    have := image_sortMap (hmem hP) (hmem hQ) (hPf.image _) (hQf.image _)
      (by rwa [ncard_image_of_injective _ hinj, ncard_image_of_injective _ hinj])
    rw [image_image] at this
    calc (fun u => 1 - s' (1 - u)) '' P
        = (fun v : ℝ => 1 - v) '' ((fun u => s' (1 - u)) '' P) := (image_image _ _ _).symm
      _ = Q := by rw [this, image_reverse_reverse]
  have hmono : StrictMono fun u => 1 - s' (1 - u) := fun u v huv => by
    have := (sortMap_properties ((fun v => 1 - v) '' P) ((fun v => 1 - v) '' Q)).2.1
      (show (1 : ℝ) - v < 1 - u by linarith)
    show 1 - s' (1 - u) < 1 - s' (1 - v)
    linarith
  have heq := eqOn_of_image_eq (sortMap_properties P Q).2.1 hmono hPf (h₁.trans h₂.symm)
  refine Eq.trans (image_congr fun u hu => ?_) h₁
  show (sortMap P Q u + 1 - s' (1 - u)) / 2 = _
  linarith [heq hu]

/-- The positions, measured from `b`, of the points of a set on the edge `b c`. -/
def edgePositions (Z : Set (stdSimplex ℝ (Fin 4))) (b c : Fin 4) : Set ℝ :=
  (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) c) '' (Z ∩ edgeOf b c)

/-- An edge read from its other end. -/
theorem edgeOf_comm (b c : Fin 4) : edgeOf b c = edgeOf c b := by
  ext x
  exact forall_congr' fun _ => forall_comm

/-- The two coordinates of a point of an edge add up to one. -/
theorem add_eq_one_of_mem_edgeOf {b c : Fin 4} (hbc : b ≠ c) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ edgeOf b c) : (x : Fin 4 → ℝ) b + (x : Fin 4 → ℝ) c = 1 := by
  rw [eq_edgePoint_of_mem hbc hx, edgePoint_apply_left hbc, edgePoint_apply_right hbc]
  ring

/-- The positions from the other end are reversed. -/
theorem edgePositions_reverse (Z : Set (stdSimplex ℝ (Fin 4))) {b c : Fin 4} (hbc : b ≠ c) :
    edgePositions Z c b = (fun u : ℝ => 1 - u) '' edgePositions Z b c := by
  rw [edgePositions, edgePositions, image_image, edgeOf_comm c b]
  refine image_congr fun x hx => ?_
  linarith [add_eq_one_of_mem_edgeOf hbc hx.2]

/-- A point of an edge is determined by its position. -/
theorem injOn_edge {b c : Fin 4} (hbc : b ≠ c) :
    InjOn (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) c) (edgeOf b c) := fun x hx y hy h => by
  rw [edgeOf_comm] at hx hy
  rw [eq_edgePoint_of_mem hbc.symm hx, eq_edgePoint_of_mem hbc.symm hy]
  simp only [show (x : Fin 4 → ℝ) c = (y : Fin 4 → ℝ) c from h]

/-- There are as many positions as points. -/
theorem encard_edgePositions (Z : Set (stdSimplex ℝ (Fin 4))) {b c : Fin 4} (hbc : b ≠ c) :
    (edgePositions Z b c).encard = (Z ∩ edgeOf b c).encard :=
  ((injOn_edge hbc).mono inter_subset_right).encard_image

/-- The positions of a set that misses the corners are inner points. -/
theorem edgePositions_subset_Ioo {Z : Set (stdSimplex ℝ (Fin 4))}
    (hZ : ∀ v, cornerPoint v ∉ Z) {b c : Fin 4} (hbc : b ≠ c) :
    edgePositions Z b c ⊆ Ioo 0 1 := by
  rintro _ ⟨x, ⟨hxZ, hx⟩, rfl⟩
  refine ⟨(coord_nonneg x c).lt_of_ne fun h => hZ b ?_,
    (coord_le_one x c).lt_of_ne fun h => hZ c ?_⟩
  · rwa [(eq_cornerPoint_iff b x).2 fun i hi => ?_] at hxZ
    by_cases hic : i = c
    · exact hic ▸ h.symm
    · exact hx i hi hic
  · rwa [(eq_cornerPoint_iff c x).2 fun i hi => ?_] at hxZ
    by_cases hib : i = b
    · subst hib
      linarith [add_eq_one_of_mem_edgeOf hbc hx]
    · exact hx i hib hi

end NormalSurface
