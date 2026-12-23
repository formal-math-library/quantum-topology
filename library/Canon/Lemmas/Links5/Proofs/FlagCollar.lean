/-
Product neighbourhoods of surfaces in three-dimensional complexes of flags.
-/
import Canon.Lemmas.Links5.Proofs.FlagLevel
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Product neighbourhoods of flag surfaces

A surface made of regions of a three-dimensional complex has a product neighbourhood when the flags
near it come in three storeys on each side: those with a region, with only an edge and with only a
vertex on the surface. The point at height `t` over a point of the surface moves, as `t` grows,
first from the centre of its region to that of the cell, then from the middle of its edge to the
centre of the next region, and last from its vertex to the middle of the next edge.

## Main definitions

* `Links5.IsCollar`: the flags near a surface.
* `Links5.overSurface`: the points over a surface.

## Main results

* `Links5.nearness_overSurface`: heights in terms of the nearness to the surface.
* `Links5.isOpenEmbedding_overSurface`: the product neighbourhood.
-/

open Set Topology

namespace Links5

namespace FlagSpace

variable {X : Type*} {n : ℕ} {s : Fin (n + 1) → Equiv.Perm X}

/-- A function of a point and a parameter is continuous when it is continuous on every simplex. -/
theorem continuous_prod_iff [Finite X] {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    {f : FlagSpace s × Y → T} :
    Continuous f ↔ ∀ x, Continuous fun p : stdSimplex ℝ (Fin (n + 1)) × Y =>
      f (point s x p.1, p.2) := by
  refine ⟨fun h x => h.comp (((continuous_point x).comp continuous_fst).prodMk continuous_snd),
    fun h => ?_⟩
  let π : (Σ _ : X, stdSimplex ℝ (Fin (n + 1))) → FlagSpace s := fun a => point s a.1 a.2
  have hπ : Continuous π := continuous_sigma fun x => continuous_point x
  have hq : IsQuotientMap (Prod.map π (id : Y → Y)) :=
    (hπ.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (hπ.prodMap continuous_id) (Function.Surjective.prodMap (fun p => by
        obtain ⟨x, z, rfl⟩ := exists_point p
        exact ⟨⟨x, z⟩, rfl⟩) Function.surjective_id)
  rw [hq.continuous_iff, ← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff']
  exact continuous_sigma fun x => h x

end FlagSpace

variable {X Q : Type*}

/-- The flags `f j q c` make up a product neighbourhood of a surface with flags `q` in a
three-dimensional complex, on both sides `c`. -/
structure IsCollar (s : Fin 4 → Equiv.Perm X) (r : Fin 3 → Equiv.Perm Q)
    (f : Fin 3 → Q → Bool → X) : Prop where
  injective : ∀ ⦃i j q q' c c'⦄, f i q c = f j q' c' → i = j ∧ q = q' ∧ c = c'
  invol : ∀ i x, s i (s i x) = x
  end₂ : ∀ q c, s 0 (f 2 q c) = f 2 (r 0 q) c
  side₂ : ∀ q c, s 1 (f 2 q c) = f 2 (r 1 q) c
  face₂ : ∀ q c, s 2 (f 2 q c) = f 1 q c
  cell₂ : ∀ q c, s 3 (f 2 q c) = f 2 q (!c)
  end₁ : ∀ q c, s 0 (f 1 q c) = f 1 (r 0 q) c
  side₁ : ∀ q c, s 1 (f 1 q c) = f 0 q c
  cell₁ : ∀ q c, s 3 (f 1 q c) = f 1 (r 2 q) c
  face₀ : ∀ q c, s 2 (f 0 q c) = f 0 (r 1 q) c
  cell₀ : ∀ q c, s 3 (f 0 q c) = f 0 (r 2 q) c

/-- The coordinates of the point at height `t` over a point of the surface. -/
noncomputable def raise (a : stdSimplex ℝ (Fin 3)) (t : unitInterval) : stdSimplex ℝ (Fin 4) :=
  ⟨![1 - max (a 1 + a 2) t, max (a 1 + a 2) t - max (a 2) (min (a 1 + a 2) t),
      max (a 2) (min (a 1 + a 2) t) - min (a 2) t, min (a 2) t], by
    have h0 : 0 ≤ a 0 := a.2.1 0
    have h1 : 0 ≤ a 1 := a.2.1 1
    have h2 : 0 ≤ a 2 := a.2.1 2
    have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_four]⟩
    fin_cases i
    · exact sub_nonneg.2 (max_le (by linarith) t.2.2)
    · exact sub_nonneg.2 (max_le ((by linarith : a 2 ≤ a 1 + a 2).trans (le_max_left _ _))
        ((min_le_left _ _).trans (le_max_left _ _)))
    · exact sub_nonneg.2 ((min_le_left _ _).trans (le_max_left _ _))
    · exact le_min h2 t.2.1⟩

/-- The storey of a point at height `t`. -/
noncomputable def storey (a : stdSimplex ℝ (Fin 3)) (t : unitInterval) : Fin 3 :=
  if (t : ℝ) ≤ a 2 then 2 else if (t : ℝ) ≤ a 1 + a 2 then 1 else 0

/-- A height as a number less than one. -/
noncomputable def height (τ : ℝ) : unitInterval :=
  ⟨|τ| / (1 + |τ|), by
    have := abs_nonneg τ
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩

theorem height_lt_one (τ : ℝ) : (height τ : ℝ) < 1 :=
  (div_lt_one (by have := abs_nonneg τ; positivity)).2 (by linarith)

/-- Near the surface the height is taken from the centre of the face. -/
theorem raise_two {a : stdSimplex ℝ (Fin 3)} {t : unitInterval} (h : (t : ℝ) ≤ a 2) :
    raise a t 0 = a 0 ∧ raise a t 1 = a 1 ∧ raise a t 2 = a 2 - t ∧ raise a t 3 = t := by
  have h1 : 0 ≤ a 1 := a.2.1 1
  have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
  have e₁ : max (a 1 + a 2) (t : ℝ) = a 1 + a 2 := max_eq_left (by linarith)
  have e₂ : max (a 2) (min (a 1 + a 2) (t : ℝ)) = a 2 :=
    max_eq_left ((min_le_right _ _).trans h)
  have e₃ : min (a 2) (t : ℝ) = t := min_eq_right h
  refine ⟨?_, ?_, ?_, e₃⟩
  · show 1 - max (a 1 + a 2) (t : ℝ) = a 0
    linarith
  · show max (a 1 + a 2) (t : ℝ) - max (a 2) (min (a 1 + a 2) (t : ℝ)) = a 1
    linarith
  · show max (a 2) (min (a 1 + a 2) (t : ℝ)) - min (a 2) (t : ℝ) = a 2 - t
    linarith

/-- Further up it is taken from the middle of the side. -/
theorem raise_one {a : stdSimplex ℝ (Fin 3)} {t : unitInterval} (h : a 2 ≤ (t : ℝ))
    (h' : (t : ℝ) ≤ a 1 + a 2) :
    raise a t 0 = a 0 ∧ raise a t 1 = a 1 + a 2 - t ∧ raise a t 2 = t - a 2 ∧
      raise a t 3 = a 2 := by
  have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
  have e₁ : max (a 1 + a 2) (t : ℝ) = a 1 + a 2 := max_eq_left h'
  have e₂ : max (a 2) (min (a 1 + a 2) (t : ℝ)) = t := by rw [min_eq_right h', max_eq_right h]
  have e₃ : min (a 2) (t : ℝ) = a 2 := min_eq_left h
  refine ⟨?_, ?_, ?_, e₃⟩
  · show 1 - max (a 1 + a 2) (t : ℝ) = a 0
    linarith
  · show max (a 1 + a 2) (t : ℝ) - max (a 2) (min (a 1 + a 2) (t : ℝ)) = _
    linarith
  · show max (a 2) (min (a 1 + a 2) (t : ℝ)) - min (a 2) (t : ℝ) = _
    linarith

/-- At last it is taken from the corner. -/
theorem raise_zero {a : stdSimplex ℝ (Fin 3)} {t : unitInterval} (h : a 1 + a 2 ≤ (t : ℝ)) :
    raise a t 0 = 1 - t ∧ raise a t 1 = t - (a 1 + a 2) ∧ raise a t 2 = a 1 ∧
      raise a t 3 = a 2 := by
  have h1 : 0 ≤ a 1 := a.2.1 1
  have e₁ : max (a 1 + a 2) (t : ℝ) = t := max_eq_right h
  have e₂ : max (a 2) (min (a 1 + a 2) (t : ℝ)) = a 1 + a 2 := by
    rw [min_eq_left h, max_eq_right (by linarith)]
  have e₃ : min (a 2) (t : ℝ) = a 2 := min_eq_left (by linarith)
  refine ⟨?_, ?_, ?_, e₃⟩
  · show 1 - max (a 1 + a 2) (t : ℝ) = _
    rw [e₁]
  · show max (a 1 + a 2) (t : ℝ) - max (a 2) (min (a 1 + a 2) (t : ℝ)) = _
    rw [e₁, e₂]
  · show max (a 2) (min (a 1 + a 2) (t : ℝ)) - min (a 2) (t : ℝ) = _
    linarith

variable {s : Fin 4 → Equiv.Perm X} {r : Fin 3 → Equiv.Perm Q} {f : Fin 3 → Q → Bool → X}

/-- The points over a surface at a height `t < 1` on one side. -/
noncomputable def lifted (h : IsCollar s r f) (c : Bool) (t : unitInterval) (ht : (t : ℝ) < 1) :
    FlagSpace r → FlagSpace s :=
  FlagSpace.lift (F := fun q a => .point s (f (storey a t) q c) (raise a t)) fun i q a ha => by
    have h0 : 0 ≤ a 0 := a.2.1 0
    have h1 : 0 ≤ a 1 := a.2.1 1
    have h2 : 0 ≤ a 2 := a.2.1 2
    have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
    have ha : a i = 0 := ha
    rw [storey]
    fin_cases i
    · have ha : a 0 = 0 := ha
      have h' : (t : ℝ) ≤ a 1 + a 2 := by linarith
      split_ifs with ht₂
      · rw [Fin.zero_eta, ← h.end₂]
        exact FlagSpace.point_step (i := 0) ((raise_two ht₂).1.trans ha) _
      · rw [Fin.zero_eta, ← h.end₁]
        exact FlagSpace.point_step (i := 0) ((raise_one (not_le.1 ht₂).le h').1.trans ha) _
    · have ha : a 1 = 0 := ha
      split_ifs with ht₂ ht₁
      · rw [Fin.mk_one, ← h.side₂]
        exact FlagSpace.point_step (i := 1) ((raise_two ht₂).2.1.trans ha) _
      · exact absurd (by linarith) ht₂
      · rw [Fin.mk_one, ← h.face₀]
        exact FlagSpace.point_step (i := 2) ((raise_zero (not_le.1 ht₁).le).2.2.1.trans ha) _
    · have ha : a 2 = 0 := ha
      split_ifs with ht₂ ht₁
      · have ht0 : (t : ℝ) = 0 := le_antisymm (ha ▸ ht₂) t.2.1
        have e₂ : (raise a t).1 2 = 0 := (raise_two ht₂).2.2.1.trans (by rw [ha, ht0, sub_zero])
        have e₃ : (raise a t).1 3 = 0 := (raise_two ht₂).2.2.2.trans ht0
        show FlagSpace.point s (f 2 (r 2 q) c) _ = _
        rw [← FlagSpace.point_step e₂, h.face₂, ← h.cell₁, FlagSpace.point_step e₃, ← h.face₂,
          FlagSpace.point_step e₂]
      · show FlagSpace.point s (f 1 (r 2 q) c) _ = _
        rw [← h.cell₁]
        exact FlagSpace.point_step ((raise_one (not_le.1 ht₂).le ht₁).2.2.2.trans ha) _
      · show FlagSpace.point s (f 0 (r 2 q) c) _ = _
        rw [← h.cell₀]
        exact FlagSpace.point_step ((raise_zero (not_le.1 ht₁).le).2.2.2.trans ha) _

/-- The points over a surface, at all heights on both sides. -/
noncomputable def overSurface (h : IsCollar s r f) (p : FlagSpace r × ℝ) : FlagSpace s :=
  lifted h (decide (0 ≤ p.2)) (height p.2) (height_lt_one p.2) p.1

theorem overSurface_point (h : IsCollar s r f) (q : Q) (a : stdSimplex ℝ (Fin 3)) (τ : ℝ) :
    overSurface h (.point r q a, τ) =
      .point s (f (storey a (height τ)) q (decide (0 ≤ τ))) (raise a (height τ)) := rfl

/-- The coordinates depend continuously on the point and the height. -/
theorem continuous_raise :
    Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => raise p.1 p.2 := by
  have ha : ∀ i, Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h₁ := ((ha 1).add (ha 2)).max ht
  have h₂ := (ha 2).max (((ha 1).add (ha 2)).min ht)
  have h₃ := (ha 2).min ht
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  exacts [continuous_const.sub h₁, h₁.sub h₂, h₂.sub h₃, h₃]

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  Continuous.subtype_mk (continuous_abs.div (continuous_const.add continuous_abs) fun τ =>
    (show (1 : ℝ) + |τ| ≠ 0 by positivity)) _

/-- The points over a flag on one side depend continuously on the point and the height. -/
theorem continuous_storey (h : IsCollar s r f) (q : Q) (c : Bool) :
    Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      FlagSpace.point s (f (storey p.1 p.2) q c) (raise p.1 p.2) := by
  have ha : ∀ i, Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h₁₂ : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1 1 + p.1 2 :=
    (ha 1).add (ha 2)
  have hf : ∀ j, Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      FlagSpace.point s (f j q c) (raise p.1 p.2) := fun j =>
    (FlagSpace.continuous_point _).comp continuous_raise
  have h₁ := (hf 1).if_le (hf 0) ht h₁₂ fun p hp => by
    rw [← h.side₁, FlagSpace.point_step]
    exact (raise_zero hp.ge).2.1.trans (sub_eq_zero.2 hp)
  have h₂ := (hf 2).if_le h₁ ht (ha 2) fun p hp => by
    have h1 : 0 ≤ p.1 1 := p.1.2.1 1
    have hle : (p.2 : ℝ) ≤ p.1 1 + p.1 2 := by linarith
    rw [if_pos hle, ← h.face₂, FlagSpace.point_step]
    exact (raise_two hp.le).2.2.1.trans (sub_eq_zero.2 hp.symm)
  refine h₂.congr fun p => ?_
  rw [storey]
  split_ifs <;> rfl

/-- The points over a surface depend continuously on the point and the height. -/
theorem continuous_overSurface [Finite Q] (h : IsCollar s r f) : Continuous (overSurface h) := by
  refine FlagSpace.continuous_prod_iff.2 fun q => ?_
  have hc : ∀ c, Continuous fun p : stdSimplex ℝ (Fin 3) × ℝ =>
      FlagSpace.point s (f (storey p.1 (height p.2)) q c) (raise p.1 (height p.2)) := fun c =>
    (continuous_storey h q c).comp (continuous_fst.prodMk (continuous_height.comp continuous_snd))
  have h0 : Continuous fun _ : stdSimplex ℝ (Fin 3) × ℝ => (0 : ℝ) := continuous_const
  refine ((hc true).if_le (hc false) h0 continuous_snd fun p hp => ?_).congr fun p => ?_
  · have h0 : (height p.2 : ℝ) = 0 := by simp [height, ← hp]
    have hle : (height p.2 : ℝ) ≤ p.1 2 := h0 ▸ p.1.2.1 2
    have e : storey p.1 (height p.2) = 2 := if_pos hle
    rw [e, ← FlagSpace.point_step (i := 3) ((raise_two hle).2.2.2.trans h0), h.cell₂]
    rfl
  · rw [overSurface_point]
    split_ifs with hp <;> simp [hp]

/-- A point at height `t` lies in the storey `j`. -/
def IsStorey (a : stdSimplex ℝ (Fin 3)) (t : unitInterval) : Fin 3 → Prop
  | 0 => a 1 + a 2 ≤ (t : ℝ)
  | 1 => a 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ a 1 + a 2
  | 2 => (t : ℝ) ≤ a 2

/-- Every point lies in its storey. -/
theorem isStorey_storey (a : stdSimplex ℝ (Fin 3)) (t : unitInterval) :
    IsStorey a t (storey a t) := by
  rw [storey]
  split_ifs with h h'
  exacts [h, ⟨(not_le.1 h).le, h'⟩, (not_le.1 h').le]

/-- In one storey the coordinates determine the point and the height. -/
theorem IsStorey.eq {a a' : stdSimplex ℝ (Fin 3)} {t t' : unitInterval} {j : Fin 3}
    (h : IsStorey a t j) (h' : IsStorey a' t' j) (e : raise a t = raise a' t') :
    a = a' ∧ t = t' := by
  have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
  have hs' : a' 0 + a' 1 + a' 2 = 1 := by rw [← a'.2.2, Fin.sum_univ_three]; rfl
  have key : a 1 = a' 1 ∧ a 2 = a' 2 ∧ (t : ℝ) = t' := by
    match j, h, h' with
    | 0, h, h' =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_zero h
      obtain ⟨h₀', h₁', h₂', h₃'⟩ := raise_zero h'
      rw [e] at h₀ h₁ h₂ h₃
      exact ⟨by linarith, by linarith, by linarith⟩
    | 1, h, h' =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_one h.1 h.2
      obtain ⟨h₀', h₁', h₂', h₃'⟩ := raise_one h'.1 h'.2
      rw [e] at h₀ h₁ h₂ h₃
      exact ⟨by linarith, by linarith, by linarith⟩
    | 2, h, h' =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_two h
      obtain ⟨h₀', h₁', h₂', h₃'⟩ := raise_two h'
      rw [e] at h₀ h₁ h₂ h₃
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨stdSimplex.ext (funext fun i => ?_), Subtype.ext key.2.2⟩
  fin_cases i
  · show a 0 = a' 0
    linarith
  · exact key.1
  · exact key.2.1

/-- The points of the surface below a point, with their heights on the two sides. -/
def below (r : Fin 3 → Equiv.Perm Q) (f : Fin 3 → Q → Bool → X) (z : stdSimplex ℝ (Fin 4))
    (x : X) : Set (FlagSpace r × ℝ) :=
  {u | ∃ j q c a t, IsStorey a t j ∧ (t : ℝ) < 1 ∧ x = f j q c ∧ z = raise a t ∧
    u = (.point r q a, if c then (t : ℝ) else -t)}

/-- Changes of cells that a point does not see keep what is below it. -/
theorem below_apply (h : IsCollar s r f) {z : stdSimplex ℝ (Fin 4)} {i : Fin 4} (hi : z.1 i = 0)
    (x : X) : below r f z (s i x) = below r f z x := by
  have key : ∀ x, below r f z x ⊆ below r f z (s i x) := by
    rintro _ _ ⟨j, q, c, a, t, hj, ht, rfl, rfl, rfl⟩
    have h0 : 0 ≤ a 0 := a.2.1 0
    have h1 : 0 ≤ a 1 := a.2.1 1
    have h2 : 0 ≤ a 2 := a.2.1 2
    have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
    match j, hj with
    | 0, hj =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_zero hj
      match i, hi with
      | 0, hi => exact absurd (h₀.symm.trans hi) (by linarith)
      | 1, hi =>
        have e := h₁.symm.trans hi
        exact ⟨1, q, c, a, t, ⟨by linarith, by linarith⟩, ht, by rw [← h.side₁, h.invol], rfl, rfl⟩
      | 2, hi => exact ⟨0, r 1 q, c, a, t, hj, ht, h.face₀ q c, rfl,
          by rw [FlagSpace.point_step (i := 1) (h₂.symm.trans hi)]⟩
      | 3, hi => exact ⟨0, r 2 q, c, a, t, hj, ht, h.cell₀ q c, rfl,
          by rw [FlagSpace.point_step (i := 2) (h₃.symm.trans hi)]⟩
    | 1, hj =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_one hj.1 hj.2
      match i, hi with
      | 0, hi => exact ⟨1, r 0 q, c, a, t, hj, ht, h.end₁ q c, rfl,
          by rw [FlagSpace.point_step (i := 0) (h₀.symm.trans hi)]⟩
      | 1, hi =>
        have e := h₁.symm.trans hi
        exact ⟨0, q, c, a, t, (by linarith : a 1 + a 2 ≤ (t : ℝ)), ht, h.side₁ q c, rfl, rfl⟩
      | 2, hi =>
        have e := h₂.symm.trans hi
        exact ⟨2, q, c, a, t, (by linarith : (t : ℝ) ≤ a 2), ht, by rw [← h.face₂, h.invol], rfl,
          rfl⟩
      | 3, hi => exact ⟨1, r 2 q, c, a, t, hj, ht, h.cell₁ q c, rfl,
          by rw [FlagSpace.point_step (i := 2) (h₃.symm.trans hi)]⟩
    | 2, hj =>
      obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_two hj
      match i, hi with
      | 0, hi => exact ⟨2, r 0 q, c, a, t, hj, ht, h.end₂ q c, rfl,
          by rw [FlagSpace.point_step (i := 0) (h₀.symm.trans hi)]⟩
      | 1, hi => exact ⟨2, r 1 q, c, a, t, hj, ht, h.side₂ q c, rfl,
          by rw [FlagSpace.point_step (i := 1) (h₁.symm.trans hi)]⟩
      | 2, hi =>
        have e := h₂.symm.trans hi
        exact ⟨1, q, c, a, t, ⟨by linarith, by linarith⟩, ht, h.face₂ q c, rfl, rfl⟩
      | 3, hi =>
        have e : (t : ℝ) = 0 := h₃.symm.trans hi
        exact ⟨2, q, !c, a, t, hj, ht, h.cell₂ q c, rfl, by simp [e]⟩
  exact (key x).antisymm' ((key (s i x)).trans (by rw [h.invol]))

/-- A number is determined by its height and its sign. -/
theorem eq_of_height {τ τ' : ℝ} (h : (if decide (0 ≤ τ) then (height τ : ℝ) else -height τ) =
    if decide (0 ≤ τ') then (height τ' : ℝ) else -height τ') : τ = τ' := by
  have key : ∀ τ : ℝ, (if decide (0 ≤ τ) then (height τ : ℝ) else -height τ) = τ / (1 + |τ|) := by
    intro τ
    show (if decide (0 ≤ τ) then |τ| / (1 + |τ|) else -(|τ| / (1 + |τ|))) = _
    rcases le_or_gt 0 τ with h | h
    · simp [h, abs_of_nonneg h]
    · simp [not_le.2 h, abs_of_neg h, neg_div]
  rw [key, key] at h
  have h₁ : |τ| = |τ'| := by
    have e := congrArg abs h
    rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < 1 + |τ|),
      abs_of_pos (by positivity : 0 < 1 + |τ'|),
      div_eq_div_iff (by positivity) (by positivity)] at e
    linarith
  rw [h₁] at h
  exact (div_left_inj' (by positivity)).1 h

/-- Different points and heights give different points over the surface. -/
theorem injective_overSurface (h : IsCollar s r f) : Function.Injective (overSurface h) := by
  rintro ⟨p, τ⟩ ⟨p', τ'⟩ e
  obtain ⟨q, a, rfl⟩ := FlagSpace.exists_point p
  obtain ⟨q', a', rfl⟩ := FlagSpace.exists_point p'
  rw [overSurface_point, overSurface_point] at e
  obtain ⟨ez, hx⟩ := FlagSpace.point_eq_point_iff.1 e
  have hb := hx.apply_eq (f := below r f (raise a (height τ))) fun i hi x => below_apply h hi x
  have hu : (FlagSpace.point r q a, if decide (0 ≤ τ) then (height τ : ℝ) else -height τ) ∈
      below r f (raise a (height τ)) (f (storey a (height τ)) q (decide (0 ≤ τ))) :=
    ⟨_, q, _, a, height τ, isStorey_storey _ _, height_lt_one τ, rfl, rfl, rfl⟩
  rw [hb] at hu
  obtain ⟨j, q'', c, a'', t, hj, -, ef, ez', eu⟩ := hu
  obtain ⟨rfl, rfl, rfl⟩ := h.injective ef
  obtain ⟨rfl, rfl⟩ := (isStorey_storey a' (height τ')).eq hj (ez.symm.trans ez')
  exact Prod.ext (Prod.ext_iff.1 eu).1 (eq_of_height (Prod.ext_iff.1 eu).2)

open Classical in
/-- The number of cells of a flag that lie on the surface. -/
noncomputable def collarLevel (f : Fin 3 → Q → Bool → X) (x : X) : ℕ :=
  if h : ∃ j q c, x = f j q c then h.choose.1 + 1 else 0

/-- The number of cells on the surface in each storey. -/
theorem IsCollar.collarLevel_apply (h : IsCollar s r f) (j : Fin 3) (q : Q) (c : Bool) :
    collarLevel f (f j q c) = j.1 + 1 := by
  have hex : ∃ j' q' c', f j q c = f j' q' c' := ⟨j, q, c, rfl⟩
  obtain ⟨q', c', e⟩ := hex.choose_spec
  rw [collarLevel, dif_pos hex, ← (h.injective e).1]

/-- Flags outside the collar have no cell on the surface. -/
theorem collarLevel_eq_zero {x : X} (hx : ∀ j q c, x ≠ f j q c) : collarLevel f x = 0 :=
  dif_neg fun ⟨j, q, c, e⟩ => hx j q c e

/-- The surface is a subcomplex. -/
theorem IsCollar.isLevel (h : IsCollar s r f) : IsLevel s (collarLevel f) := by
  have key : ∀ i j x, j ≠ i → j.1 < collarLevel f x → j.1 < collarLevel f (s i x) := by
    intro i j x hji hj
    by_cases hx : ∃ k q c, x = f k q c
    · obtain ⟨k, q, c, rfl⟩ := hx
      rw [h.collarLevel_apply] at hj
      have h₂₁ : s 2 (f 1 q c) = f 2 q c := by rw [← h.face₂, h.invol]
      have h₁₀ : s 1 (f 0 q c) = f 1 q c := by rw [← h.side₁, h.invol]
      have hji' : j.1 ≠ i.1 := fun e => hji (Fin.ext e)
      fin_cases k <;> fin_cases i <;>
        simp_all [h.end₂, h.side₂, h.face₂, h.cell₂, h.end₁, h.side₁, h.cell₁, h.face₀, h.cell₀,
          h.collarLevel_apply] <;> omega
    · rw [collarLevel_eq_zero fun k q c e => hx ⟨k, q, c, e⟩] at hj
      omega
  exact fun i j x hji => ⟨fun hj => by simpa only [h.invol] using key i j _ hji hj, key i j x hji⟩

/-- The part of a point on the cells of the surface, in each storey. -/
theorem initialSum_raise {a : stdSimplex ℝ (Fin 3)} {t : unitInterval} {j : Fin 3}
    (h : IsStorey a t j) : initialSum (j.1 + 1) (raise a t) = 1 - t := by
  have hs : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
  match j, h with
  | 0, h =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_zero h
    rw [← h₀]
    simp [initialSum, Finset.sum_filter]
  | 1, h =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_one h.1 h.2
    have : initialSum ((1 : Fin 3).1 + 1) (raise a t) = raise a t 0 + raise a t 1 := by
      simp [initialSum, Finset.sum_filter, Fin.sum_univ_four]
    linarith
  | 2, h =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := raise_two h
    have : initialSum ((2 : Fin 3).1 + 1) (raise a t) =
        raise a t 0 + raise a t 1 + raise a t 2 := by
      simp [initialSum, Finset.sum_filter, Fin.sum_univ_four]
    linarith

/-- The nearness to the surface is given by the height. -/
theorem nearness_overSurface (h : IsCollar s r f) (p : FlagSpace r) (τ : ℝ) :
    nearness h.isLevel (overSurface h (p, τ)) = 1 - height τ := by
  obtain ⟨q, a, rfl⟩ := FlagSpace.exists_point p
  rw [overSurface_point, nearness_point, h.collarLevel_apply]
  exact initialSum_raise (isStorey_storey _ _)

/-- In each storey all coordinates occur. -/
theorem exists_raise (j : Fin 3) (z : stdSimplex ℝ (Fin 4)) :
    ∃ a t, IsStorey a t j ∧ raise a t = z := by
  have h0 : 0 ≤ z 0 := z.2.1 0
  have h1 : 0 ≤ z 1 := z.2.1 1
  have h2 : 0 ≤ z 2 := z.2.1 2
  have h3 : 0 ≤ z 3 := z.2.1 3
  have hs : z 0 + z 1 + z 2 + z 3 = 1 := by rw [← z.2.2, Fin.sum_univ_four]; rfl
  have key : ∀ a t, (raise a t 0 = z 0 ∧ raise a t 1 = z 1 ∧ raise a t 2 = z 2 ∧
      raise a t 3 = z 3) → raise a t = z := fun a t e =>
    stdSimplex.ext (funext fun i => by fin_cases i; exacts [e.1, e.2.1, e.2.2.1, e.2.2.2])
  have triple : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      ∃ v : stdSimplex ℝ (Fin 3), v 0 = a ∧ v 1 = b ∧ v 2 = c := fun a b c ha hb hc h =>
    ⟨⟨![a, b, c], fun i => by fin_cases i; exacts [ha, hb, hc],
      by rw [Fin.sum_univ_three]; exact h⟩, rfl, rfl, rfl⟩
  match j with
  | 0 =>
    obtain ⟨a, a0, a1, a2⟩ := triple (z 0 + z 1) (z 2) (z 3) (by linarith) h2 h3 (by linarith)
    have h : IsStorey a ⟨z 1 + z 2 + z 3, by linarith, by linarith⟩ 0 :=
      (by linarith : a 1 + a 2 ≤ z 1 + z 2 + z 3)
    obtain ⟨e₀, e₁, e₂, e₃⟩ := raise_zero h
    exact ⟨a, _, h, key _ _ ⟨e₀.trans (by dsimp only; linarith), e₁.trans (by dsimp only; linarith),
      e₂.trans a1, e₃.trans a2⟩⟩
  | 1 =>
    obtain ⟨a, a0, a1, a2⟩ := triple (z 0) (z 1 + z 2) (z 3) h0 (by linarith) h3 (by linarith)
    have h : IsStorey a ⟨z 2 + z 3, by linarith, by linarith⟩ 1 :=
      ⟨(by linarith : a 2 ≤ z 2 + z 3), (by linarith : z 2 + z 3 ≤ a 1 + a 2)⟩
    obtain ⟨e₀, e₁, e₂, e₃⟩ := raise_one h.1 h.2
    exact ⟨a, _, h, key _ _ ⟨e₀.trans a0, e₁.trans (by dsimp only; linarith),
      e₂.trans (by dsimp only; linarith), e₃.trans a2⟩⟩
  | 2 =>
    obtain ⟨a, a0, a1, a2⟩ := triple (z 0) (z 1) (z 2 + z 3) h0 h1 (by linarith) (by linarith)
    have h : IsStorey a ⟨z 3, h3, by linarith⟩ 2 := (by linarith : z 3 ≤ a 2)
    obtain ⟨e₀, e₁, e₂, e₃⟩ := raise_two h
    exact ⟨a, _, h, key _ _ ⟨e₀.trans a0, e₁.trans a1, e₂.trans (by dsimp only; linarith), e₃⟩⟩

/-- Where two storeys meet they have the same points. -/
theorem IsCollar.point_storey (h : IsCollar s r f) {a : stdSimplex ℝ (Fin 3)} {t : unitInterval}
    {j : Fin 3} (hj : IsStorey a t j) (q : Q) (c : Bool) :
    FlagSpace.point s (f (storey a t) q c) (raise a t) = .point s (f j q c) (raise a t) := by
  have h1 : 0 ≤ a 1 := a.2.1 1
  rw [storey]
  match j, hj with
  | 0, hj =>
    obtain ⟨-, e₁, e₂, -⟩ := raise_zero hj
    have hj : a 1 + a 2 ≤ (t : ℝ) := hj
    split_ifs with h₂ h₁
    · rw [← h.side₁, ← h.face₂, FlagSpace.point_step (e₁.trans (by linarith)),
        FlagSpace.point_step (e₂.trans (by linarith))]
    · rw [← h.side₁, FlagSpace.point_step (e₁.trans (by linarith))]
    · rfl
  | 1, hj =>
    obtain ⟨-, -, e₂, -⟩ := raise_one hj.1 hj.2
    split_ifs with h₂ h₁
    · rw [← h.face₂, FlagSpace.point_step (e₂.trans (by linarith [hj.1]))]
    · rfl
    · exact absurd hj.2 h₁
  | 2, hj => rw [if_pos (show (t : ℝ) ≤ a 2 from hj)]

/-- Every point near the surface is over it. -/
theorem IsCollar.range_overSurface (h : IsCollar s r f) :
    range (overSurface h) = {p | 0 < nearness h.isLevel p} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨p, τ⟩, rfl⟩
    rw [mem_ofPred_eq, nearness_overSurface]
    linarith [height_lt_one τ]
  · obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
    rw [mem_ofPred_eq, nearness_point] at hp
    by_cases hx : ∃ j q c, x = f j q c
    · obtain ⟨j, q, c, rfl⟩ := hx
      obtain ⟨a, t, hj, rfl⟩ := exists_raise j z
      rw [h.collarLevel_apply, initialSum_raise hj, sub_pos] at hp
      have ht : 0 ≤ (t : ℝ) := t.2.1
      have hh : ∀ τ : ℝ, |τ| = t / (1 - t) → height τ = t := fun τ hτ => Subtype.ext <| by
        show |τ| / (1 + |τ|) = t
        have : (1 : ℝ) - t ≠ 0 := by linarith
        rw [hτ]
        field_simp
        ring
      have h0 : 0 ≤ (t : ℝ) / (1 - t) := div_nonneg ht (by linarith)
      cases c
      · refine ⟨(.point r q a, -(t / (1 - t))), ?_⟩
        rw [overSurface_point, hh _ (by rw [abs_neg, abs_of_nonneg h0]), ← h.point_storey hj]
        rcases ht.eq_or_lt with h₀ | hlt
        · have hle : (t : ℝ) ≤ a 2 := h₀ ▸ a.2.1 2
          have e : storey a t = 2 := if_pos hle
          rw [e, ← FlagSpace.point_step (i := 3) ((raise_two hle).2.2.2.trans h₀.symm), h.cell₂]
          simp [← h₀]
        · rw [decide_eq_false (by have := div_pos hlt (sub_pos.2 hp); linarith)]
      · exact ⟨(.point r q a, t / (1 - t)), by
          rw [overSurface_point, hh _ (abs_of_nonneg h0), decide_eq_true h0, h.point_storey hj]⟩
    · rw [collarLevel_eq_zero fun k q c e => hx ⟨k, q, c, e⟩] at hp
      simp [initialSum] at hp

/-- Greater numbers have greater heights. -/
theorem height_lt_height {τ τ' : ℝ} : (height τ : ℝ) < height τ' ↔ |τ| < |τ'| := by
  show |τ| / (1 + |τ|) < |τ'| / (1 + |τ'|) ↔ _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- **A product neighbourhood**: the points over a surface form an open set. -/
theorem isOpenEmbedding_overSurface [Finite X] [Finite Q] (h : IsCollar s r f) :
    IsOpenEmbedding (overSurface h) := by
  have hc := continuous_overSurface h
  have hi := injective_overSurface h
  refine .of_continuous_injective_isOpenMap hc hi fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨p, τ⟩, hp, rfl⟩
  obtain ⟨T, hT⟩ := exists_gt |τ|
  have hT0 : |T| = T := abs_of_nonneg ((abs_nonneg τ).trans hT.le)
  let K : Set (FlagSpace r × ℝ) := (univ ×ˢ Icc (-T) T) \ U
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).diff hU
  have hV : IsOpen ({x | 1 - height T < nearness h.isLevel x} \ overSurface h '' K) :=
    (isOpen_lt continuous_const (continuous_nearness _)).sdiff (hK.image hc).isClosed
  refine Filter.mem_of_superset (hV.mem_nhds ⟨?_, ?_⟩) ?_
  · rw [mem_ofPred_eq, nearness_overSurface, sub_lt_sub_iff_left, height_lt_height, hT0]
    exact hT
  · rintro ⟨u, hu, e⟩
    exact hu.2 (hi e ▸ hp)
  · rintro x ⟨hx, hx'⟩
    have : x ∈ range (overSurface h) := h.range_overSurface ▸
      (sub_pos.2 (height_lt_one T)).trans hx
    obtain ⟨⟨p', τ'⟩, rfl⟩ := this
    rw [mem_ofPred_eq, nearness_overSurface, sub_lt_sub_iff_left, height_lt_height, hT0] at hx
    by_contra hU'
    exact hx' ⟨_, ⟨⟨mem_univ _, abs_le.1 hx.le⟩, fun hm => hU' ⟨_, hm, rfl⟩⟩, rfl⟩

end Links5
