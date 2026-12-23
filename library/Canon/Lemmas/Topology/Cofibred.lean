/-
Closed cofibrations in Strøm's form: the homotopy extension property for closed subsets.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Cofibred closed subsets

A closed subset `A` of a space `X` is *cofibred* when the inclusion of `A` is a cofibration.  We
take Strøm's form of this condition: there are a function `u : X → [0, 1]` with zero set `A` and
a homotopy `h : X × [0, 1] → X` from the identity that fixes `A` pointwise and moves `x` into `A`
at all times `t > u x`.  This is equivalent to the existence of a retraction of `X × [0, 1]` onto
`X × {0} ∪ A × [0, 1]`, and it gives the homotopy extension property for maps into every space.

## Main definitions

* `Topology.Cofibred A`: the closed subset `A` is cofibred in its ambient space.

## Main results

* `Topology.Cofibred.exists_retraction`, `Topology.cofibred_of_retraction`: the retraction form.
* `Topology.exists_glue`: a map on `X × {0} ∪ A × [0, 1]` from its two parts.
* `Topology.Cofibred.exists_extension`: the homotopy extension property.
* `Topology.Cofibred.prod`: the product of two cofibred pairs.
-/

open unitInterval Set

namespace Topology

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The subset `A` of the space `X` is *cofibred*: there are a continuous function
`u : X → [0, 1]` with zero set `A` and a homotopy `h : X × [0, 1] → X` such that `h (x, 0) = x`,
the points of `A` are fixed by `h`, and `h (x, t)` lies in `A` as soon as `u x < t`.  This is
Strøm's description of the closed cofibrations. -/
def Cofibred (A : Set X) : Prop :=
  ∃ (u : C(X, I)) (h : C(X × I, X)), (∀ x, h (x, 0) = x) ∧
    (∀ a ∈ A, ∀ t, h (a, t) = a) ∧ (∀ x, u x = 0 ↔ x ∈ A) ∧ ∀ x t, u x < t → h (x, t) ∈ A

/-- A cofibred subset is closed. -/
theorem Cofibred.isClosed {A : Set X} (hA : Cofibred A) : IsClosed A := by
  obtain ⟨u, -, -, -, hu, -⟩ := hA
  have e : A = u ⁻¹' {0} := by
    ext x
    exact (hu x).symm
  rw [e]
  exact isClosed_singleton.preimage u.continuous

/-- The real number `c` cut off to the unit interval. -/
noncomputable def clampI (c : ℝ) : I :=
  projIcc (0 : ℝ) 1 zero_le_one c

/-- The cut-off is continuous. -/
theorem continuous_clampI : Continuous clampI := by
  unfold clampI
  exact continuous_projIcc

/-- The value of the cut-off. -/
theorem coe_clampI (c : ℝ) : (clampI c : ℝ) = max 0 (min 1 c) :=
  rfl

/-- The cut-off of a number of the unit interval is that number. -/
theorem clampI_coe (t : I) : clampI (t : ℝ) = t :=
  projIcc_val zero_le_one t

/-- The cut-off of a number that is not positive is zero. -/
theorem clampI_of_nonpos {c : ℝ} (hc : c ≤ 0) : clampI c = 0 :=
  projIcc_of_le_left zero_le_one hc

/-- The cut-off of a number that is at least one is one. -/
theorem clampI_of_one_le {c : ℝ} (hc : 1 ≤ c) : clampI c = 1 :=
  projIcc_of_right_le zero_le_one hc

/-- The cut-off vanishes only at the numbers that are not positive. -/
theorem clampI_eq_zero_iff {c : ℝ} : clampI c = 0 ↔ c ≤ 0 := by
  constructor
  · intro h
    have h1 : (clampI c : ℝ) = 0 := by rw [h]; rfl
    rw [coe_clampI] at h1
    rcases le_or_gt c 0 with hc | hc
    · exact hc
    · have h2 : 0 < min 1 c := lt_min one_pos hc
      have h3 := le_max_right 0 (min 1 c)
      linarith
  · exact clampI_of_nonpos

/-- A cofibred subset is a retract of the cylinder in Strøm's sense: there is a retraction of
`X × [0, 1]` onto `X × {0} ∪ A × [0, 1]`. -/
theorem Cofibred.exists_retraction {A : Set X} (hA : Cofibred A) :
    ∃ r : C(X × I, X × I), (∀ p, (r p).2 = 0 ∨ (r p).1 ∈ A) ∧ (∀ x, r (x, 0) = (x, 0)) ∧
      ∀ a ∈ A, ∀ t, r (a, t) = (a, t) := by
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hA
  refine ⟨⟨fun p => (h p, clampI ((p.2 : ℝ) - u p.1)), by
    have := continuous_clampI
    fun_prop⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    by_cases hxt : u x < t
    · exact Or.inr (hmem x t hxt)
    · refine Or.inl (clampI_of_nonpos ?_)
      have : (t : ℝ) ≤ u x := not_lt.1 hxt
      simpa using this
  · intro x
    refine Prod.ext (h0 x) (clampI_of_nonpos ?_)
    simpa using (u x).2.1
  · intro a ha t
    refine Prod.ext (hfix a ha t) ?_
    change clampI ((t : ℝ) - u a) = t
    rw [(hu a).2 ha]
    simpa using clampI_coe t

/-- The point `0` of the unit interval is a limit of positive numbers. -/
theorem zero_mem_closure_Ioi : (0 : I) ∈ closure (Ioi (0 : I)) := by
  rw [closure_Ioi' (⟨(1 : I), show (0 : I) < 1 from zero_lt_one⟩ : (Ioi (0 : I)).Nonempty)]
  exact self_mem_Ici

/-- A closed subset `A` such that `X × [0, 1]` retracts onto `X × {0} ∪ A × [0, 1]` is
cofibred. -/
theorem cofibred_of_retraction {A : Set X} (hA : IsClosed A) (r : C(X × I, X × I))
    (hr : ∀ p, (r p).2 = 0 ∨ (r p).1 ∈ A) (hr0 : ∀ x, r (x, 0) = (x, 0))
    (hrA : ∀ a ∈ A, ∀ t, r (a, t) = (a, t)) : Cofibred A := by
  -- the function `u x = sup_t (t - pr₂ (r (x, t)))`
  let f : X → I → ℝ := fun x t => (t : ℝ) - ((r (x, t)).2 : ℝ)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous fun p : X × I => (p.2 : ℝ) - ((r (p.1, p.2)).2 : ℝ)
    exact (continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp (continuous_snd.comp r.continuous))
  have hcont : Continuous fun x => sSup (f x '' univ) := isCompact_univ.continuous_sSup hf
  have hfx : ∀ x, Continuous (f x) := fun x => hf.comp (Continuous.prodMk_right x)
  have hbdd : ∀ x, BddAbove (f x '' univ) := fun x =>
    isCompact_univ.bddAbove_image (hfx x).continuousOn
  have hle : ∀ x t, f x t ≤ sSup (f x '' univ) := fun x t =>
    le_csSup (hbdd x) (mem_image_of_mem _ (mem_univ t))
  have h0 : ∀ x, 0 ≤ sSup (f x '' univ) := fun x => by
    have := hle x 0
    have e : f x 0 = 0 := by
      change ((0 : I) : ℝ) - ((r (x, 0)).2 : ℝ) = 0
      rw [hr0]
      simp
    linarith
  have h1 : ∀ x, sSup (f x '' univ) ≤ 1 := fun x => by
    refine csSup_le ((image_nonempty).2 univ_nonempty) ?_
    rintro _ ⟨t, -, rfl⟩
    have := t.2.2
    have := (r (x, t)).2.2.1
    change (t : ℝ) - ((r (x, t)).2 : ℝ) ≤ 1
    linarith
  -- a point at which the supremum is smaller than `t` is moved into `A` at the time `t`
  have hmem : ∀ x (t : I), sSup (f x '' univ) < (t : ℝ) → (r (x, t)).1 ∈ A := fun x t hxt => by
    rcases hr (x, t) with h | h
    · exfalso
      have h2 := hle x t
      have h3 : f x t = t := by
        change (t : ℝ) - ((r (x, t)).2 : ℝ) = t
        rw [h]
        simp
      linarith
    · exact h
  refine ⟨⟨fun x => ⟨sSup (f x '' univ), h0 x, h1 x⟩, hcont.subtype_mk _⟩,
    ⟨fun p => (r p).1, by fun_prop⟩, fun x => ?_, fun a ha t => ?_, fun x => ⟨fun hx => ?_,
      fun hx => ?_⟩, fun x t hxt => hmem x t hxt⟩
  · change (r (x, 0)).1 = x
    rw [hr0]
  · change (r (a, t)).1 = a
    rw [hrA a ha]
  · -- the supremum vanishes at `x`: then `x` is a limit of points of `A`
    have hx0 : sSup (f x '' univ) = 0 := congrArg Subtype.val hx
    have hcl : (r (x, 0)).1 ∈ closure ((fun s : I => (r (x, s)).1) '' Ioi (0 : I)) := by
      have hc : Continuous fun s : I => (r (x, s)).1 :=
        continuous_fst.comp (r.continuous.comp (Continuous.prodMk_right x))
      exact image_closure_subset_closure_image hc (mem_image_of_mem _ zero_mem_closure_Ioi)
    rw [hr0] at hcl
    refine hA.closure_subset_iff.2 ?_ hcl
    rintro _ ⟨s, hs, rfl⟩
    refine hmem x s ?_
    rw [hx0]
    exact hs
  · refine Subtype.ext (le_antisymm ?_ (h0 x))
    refine csSup_le ((image_nonempty).2 univ_nonempty) ?_
    rintro _ ⟨t, -, rfl⟩
    change (t : ℝ) - ((r (x, t)).2 : ℝ) ≤ 0
    rw [hrA x hx]
    simp

/-- **Gluing on `X × {0} ∪ A × [0, 1]`.**  Let `A` be closed in `X`.  A map `f : X → Y` and a
homotopy `H : A × [0, 1] → Y` that starts with the restriction of `f` are the two parts of a
function on `X × [0, 1]` that is continuous on `X × {0} ∪ A × [0, 1]`. -/
theorem exists_glue {A : Set X} (hA : IsClosed A) (f : C(X, Y)) (H : C(A × I, Y))
    (hH : ∀ a : A, H (a, 0) = f a) :
    ∃ g : X × I → Y, ContinuousOn g ({p : X × I | p.2 = 0} ∪ {p : X × I | p.1 ∈ A}) ∧
      (∀ x, g (x, 0) = f x) ∧ ∀ (a : A) (t : I), g ((a : X), t) = H (a, t) := by
  classical
  let g : X × I → Y := fun p => if hp : p.1 ∈ A then H (⟨p.1, hp⟩, p.2) else f p.1
  have hg0 : ∀ x, g (x, 0) = f x := fun x => by
    by_cases hx : x ∈ A
    · exact (dif_pos hx).trans (hH ⟨x, hx⟩)
    · exact dif_neg hx
  have hg1 : ContinuousOn g {p : X × I | p.1 ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : ({p : X × I | p.1 ∈ A}).domRestrict g =
        fun p : {p : X × I | p.1 ∈ A} => H (⟨p.1.1, p.2⟩, p.1.2) := by
      funext p
      exact dif_pos p.2
    rw [e]
    exact H.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hg2 : ContinuousOn g {p : X × I | p.2 = 0} := by
    refine (f.continuous.comp continuous_fst).continuousOn.congr ?_
    rintro ⟨x, t⟩ (ht : t = 0)
    subst ht
    exact hg0 x
  exact ⟨g, hg2.union_of_isClosed hg1 (isClosed_eq continuous_snd continuous_const)
    (hA.preimage continuous_fst), hg0, fun a t => dif_pos a.2⟩

/-- **The homotopy extension property.**  Let `A` be a cofibred subset of `X`.  A map
`f : X → Y` and a homotopy `H : A × [0, 1] → Y` that starts with the restriction of `f` extend to
a homotopy `G : X × [0, 1] → Y` that starts with `f`; moreover every value of `G` is a value of
`f` or of `H`. -/
theorem Cofibred.exists_extension {A : Set X} (hA : Cofibred A) (f : C(X, Y)) (H : C(A × I, Y))
    (hH : ∀ a : A, H (a, 0) = f a) :
    ∃ G : C(X × I, Y), (∀ x, G (x, 0) = f x) ∧ (∀ (a : A) (t : I), G ((a : X), t) = H (a, t)) ∧
      ∀ p, (∃ x, G p = f x) ∨ ∃ a t, G p = H (a, t) := by
  obtain ⟨r, hr, hr0, hrA⟩ := hA.exists_retraction
  obtain ⟨g, hg, hg0, hgA⟩ := exists_glue hA.isClosed f H hH
  refine ⟨⟨fun p => g (r p), hg.comp_continuous r.continuous hr⟩, fun x => ?_, fun a t => ?_,
    fun p => ?_⟩
  · change g (r (x, 0)) = f x
    rw [hr0]
    exact hg0 x
  · change g (r ((a : X), t)) = H (a, t)
    rw [hrA a a.2]
    exact hgA a t
  · change (∃ x, g (r p) = f x) ∨ ∃ a t, g (r p) = H (a, t)
    rcases hr p with h | h
    · refine Or.inl ⟨(r p).1, ?_⟩
      have e : r p = ((r p).1, 0) := Prod.ext rfl h
      rw [e]
      exact hg0 _
    · exact Or.inr ⟨⟨(r p).1, h⟩, (r p).2, hgA ⟨(r p).1, h⟩ (r p).2⟩

/-- The empty subset is cofibred. -/
theorem cofibred_empty : Cofibred (∅ : Set X) :=
  ⟨⟨fun _ => 1, continuous_const⟩, ⟨fun p => p.1, continuous_fst⟩, fun _ => rfl,
    fun _ h => h.elim, fun _ => ⟨fun h => (one_ne_zero h).elim, fun h => h.elim⟩,
    fun _ t hxt => (not_lt.2 t.2.2 hxt).elim⟩

/-- The whole space is cofibred in itself. -/
theorem cofibred_univ : Cofibred (univ : Set X) :=
  ⟨⟨fun _ => 0, continuous_const⟩, ⟨fun p => p.1, continuous_fst⟩, fun _ => rfl,
    fun _ _ _ => rfl, fun _ => ⟨fun _ => mem_univ _, fun _ => rfl⟩, fun _ _ _ => mem_univ _⟩

/-- In the description of a cofibred subset, the point `h (x, t)` lies in `A` also at the time
`t = u x`, if `u x < 1`. -/
theorem mem_of_le_of_lt_one {A : Set X} (hA : IsClosed A) {u : C(X, I)} {h : C(X × I, X)}
    (hmem : ∀ x t, u x < t → h (x, t) ∈ A) {x : X} {t : I} (hxt : u x ≤ t) (hx1 : u x < 1) :
    h (x, t) ∈ A := by
  rcases hxt.lt_or_eq with hlt | heq
  · exact hmem x t hlt
  · -- `t = u x < 1`: a limit of later times
    subst heq
    have hcl : h (x, u x) ∈ closure ((fun s : I => h (x, s)) '' Ioi (u x)) := by
      have hc : Continuous fun s : I => h (x, s) := h.continuous.comp (Continuous.prodMk_right x)
      have hmem' : u x ∈ closure (Ioi (u x)) := by
        rw [closure_Ioi' (⟨(1 : I), hx1⟩ : (Ioi (u x)).Nonempty)]
        exact self_mem_Ici
      exact image_closure_subset_closure_image hc (mem_image_of_mem _ hmem')
    refine hA.closure_subset_iff.2 ?_ hcl
    rintro _ ⟨s, hs, rfl⟩
    exact hmem x s hs

/-- **Product of cofibred pairs.**  If `A` is cofibred in `X` and `B` is cofibred in `Y`, then
`X × B ∪ A × Y` is cofibred in `X × Y`. -/
theorem Cofibred.prod {A : Set X} {B : Set Y} (hA : Cofibred A) (hB : Cofibred B) :
    Cofibred ((univ : Set X) ×ˢ B ∪ A ×ˢ (univ : Set Y)) := by
  have hAc := hA.isClosed
  have hBc := hB.isClosed
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hA
  obtain ⟨w, k, k0, kfix, hw, kmem⟩ := hB
  refine ⟨⟨fun p => min (u p.1) (w p.2), by fun_prop⟩,
    ⟨fun q => (h (q.1.1, min q.2 (w q.1.2)), k (q.1.2, min q.2 (u q.1.1))), by fun_prop⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    have e1 : min (0 : I) (w y) = 0 := min_eq_left (w y).2.1
    have e2 : min (0 : I) (u x) = 0 := min_eq_left (u x).2.1
    change (h (x, min 0 (w y)), k (y, min 0 (u x))) = (x, y)
    rw [e1, e2, h0, k0]
  · rintro ⟨x, y⟩ hxy t
    change (h (x, min t (w y)), k (y, min t (u x))) = (x, y)
    rcases hxy with ⟨-, hy⟩ | ⟨hx, -⟩
    · have hy' : y ∈ B := hy
      rw [(hw y).2 hy', min_eq_right (show (0 : I) ≤ t from t.2.1), h0, kfix y hy']
    · have hx' : x ∈ A := hx
      rw [(hu x).2 hx', min_eq_right (show (0 : I) ≤ t from t.2.1), k0, hfix x hx']
  · rintro ⟨x, y⟩
    change min (u x) (w y) = 0 ↔ _
    constructor
    · intro hmin
      rcases min_choice (u x) (w y) with e | e
      · exact Or.inr ⟨(hu x).1 (e ▸ hmin), mem_univ _⟩
      · exact Or.inl ⟨mem_univ _, (hw y).1 (e ▸ hmin)⟩
    · rintro (⟨-, hy⟩ | ⟨hx, -⟩)
      · rw [(hw y).2 hy]
        exact min_eq_right (u x).2.1
      · rw [(hu x).2 hx]
        exact min_eq_left (w y).2.1
  · rintro ⟨x, y⟩ t hxy
    have hxy' : min (u x) (w y) < t := hxy
    change (h (x, min t (w y)), k (y, min t (u x))) ∈ _
    rcases le_total (u x) (w y) with hle | hle
    · rw [min_eq_left hle] at hxy'
      refine Or.inr ⟨?_, mem_univ _⟩
      exact mem_of_le_of_lt_one hAc hmem (le_min hxy'.le hle) (hxy'.trans_le t.2.2)
    · rw [min_eq_right hle] at hxy'
      refine Or.inl ⟨mem_univ _, ?_⟩
      exact mem_of_le_of_lt_one hBc kmem (le_min hxy'.le hle) (hxy'.trans_le t.2.2)

/-- Being cofibred is carried along a homeomorphism. -/
theorem Cofibred.image_homeomorph {A : Set X} (hA : Cofibred A) (e : X ≃ₜ Y) :
    Cofibred (e '' A) := by
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hA
  refine ⟨⟨fun y => u (e.symm y), by fun_prop⟩,
    ⟨fun q => e (h (e.symm q.1, q.2)), by fun_prop⟩, fun y => ?_, ?_, fun y => ?_,
    fun y t hyt => ?_⟩
  · change e (h (e.symm y, 0)) = y
    rw [h0, e.apply_symm_apply]
  · rintro _ ⟨a, ha, rfl⟩ t
    change e (h (e.symm (e a), t)) = e a
    rw [e.symm_apply_apply, hfix a ha]
  · change u (e.symm y) = 0 ↔ _
    rw [hu, e.image_eq_preimage_symm]
    rfl
  · exact mem_image_of_mem _ (hmem _ t hyt)

/-- Being cofibred is carried back along a homeomorphism. -/
theorem Cofibred.preimage_homeomorph {B : Set Y} (hB : Cofibred B) (e : X ≃ₜ Y) :
    Cofibred (e ⁻¹' B) := by
  have h := hB.image_homeomorph e.symm
  rwa [e.symm.image_eq_preimage_symm] at h

end Topology
