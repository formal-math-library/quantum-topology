/-
The flux on a face for forms given slot by slot, with seen and unseen slots.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceReflection

/-!
# The flux on a face with seen and unseen edges

Let the forms of the edges on a face be given slot by slot, and let some of the edges inside a
finite block be **seen**: their forms are an odd function of the ray between their ends and of
the place of the block.  The other edges depend on the places alone; in a graph with colours
these are the edges out of the block and the edges that carry the part of the kernel pulled back
from the manifold.  Then the flux vanishes as soon as there are two blocks, a vertex without seen
edge, or a vertex of a block of three or more whose seen edges go to one vertex, and the
integral of the face vanishes at a vertex with exactly one unseen slot.

## Main definitions

* `Manifold3.KKT.BlockMap.HasSlotShape`: the shape of the forms.

## Main results

* `Manifold3.KKT.BlockMap.slotFlux_map`
* `Manifold3.KKT.BlockMap.slotFlux_eq_zero_of_two_blocks`
* `Manifold3.KKT.BlockMap.slotFlux_eq_zero_of_unseen`
* `Manifold3.KKT.BlockMap.slotFlux_eq_zero_of_neighbour`
* `Manifold3.KKT.BlockMap.integral_eq_zero_of_one_unseen`
* `Manifold3.KKT.BlockMap.hasSlotShape_pairForms`: for forms of pairs, seen is inside the block.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters

noncomputable section

namespace Manifold3.KKT

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}

/-- The forms of the slots see, on the seen edges inside the blocks, the place and the ray of
their difference, and on the other edges the places alone. -/
structure HasSlotShape (p : Fin m × Fin 3 → Fin m × Fin 3) (seen : Fin m × Fin 3 → Prop)
    (δ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (t : ℝ) (U : Set (Fin m → R3)) : Prop where
  /-- No block contains the point at infinity. -/
  finite : ∀ a, f.first (some a) ≠ none
  /-- The two slots of an edge are seen together. -/
  seen_pair : ∀ h, seen h → seen (p h)
  /-- A seen edge is inside a block. -/
  seen_block : ∀ h, seen h → f.first (some (p h).1) = f.first (some h.1)
  /-- The two slots of an edge agree, the arguments exchanged. -/
  symm : ∀ q ∈ f.genericSet U, ∀ h x y, δ (p h) (t, q) x y = δ h (t, q) y x
  /-- An edge kills the motions of the offsets that keep the places and, if it is seen, its
  ray. -/
  killed : ∀ q ∈ f.genericSet U, ∀ h (u : Fin m → R3),
    (∀ a, position (f.first a) u = 0) →
    (seen h → ∃ c : ℝ, f.offsetVector (some h.1, some (p h).1) u =
      c • f.offsetVector (some h.1, some (p h).1) q) →
    δ h (t, q) (0, u) = 0
  /-- The seen edges of a block are one odd function of place and ray. -/
  ray : ∀ h h', seen h → seen h' → f.first (some h'.1) = f.first (some h.1) →
    ∀ (g : (Fin m → R3) →L[ℝ] Fin m → R3) (σ : ℝ), σ ≠ 0 →
      (∀ w, position (f.first (some h.1)) (g w) = position (f.first (some h.1)) w ∧
        f.offsetVector (some h'.1, some (p h').1) (g w) =
          σ • f.offsetVector (some h.1, some (p h).1) w) →
      ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
        δ h' (t, g q) (x.1, g x.2) (y.1, g y.2) = Real.sign σ * δ h (t, q) x y
  /-- An unseen edge depends on the places alone. -/
  place : ∀ h, ¬seen h → ∀ g : (Fin m → R3) →L[ℝ] Fin m → R3,
    (∀ w, position (f.first (some h.1)) (g w) = position (f.first (some h.1)) w ∧
      position (f.first (some (p h).1)) (g w) = position (f.first (some (p h).1)) w) →
    ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
      δ h (t, g q) (x.1, g x.2) (y.1, g y.2) = δ h (t, q) x y

/-- An integrand on a face vanishes almost everywhere if the flux vanishes at generic offsets. -/
theorem faceDensity_ae_eq_zero (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {δ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {t : ℝ} {U : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U)
    (h : ∀ q ∈ f.genericSet U, ∀ ℓ, fluxDensity hp hT δ (t, q) ℓ = 0) :
    f.faceDensity hp hT W δ t =ᵐ[volume] 0 := by
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hb
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [faceDensity, hW0]
  · simp [faceDensity, h q ⟨hWU (subset_tsupport _ hW0), hb, hc⟩]

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {seen : Fin m × Fin 3 → Prop}
  {δ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {t : ℝ} {U : Set (Fin m → R3)} (hδ : f.HasSlotShape p seen δ t U)
  {q : Fin m → R3} (hq : q ∈ f.genericSet U)

include hp hδ hq

omit hp in
theorem slotShape_killed_left {u : Fin m → R3} (hu : ∀ a, position (f.first a) u = 0)
    {h : Fin m × Fin 3} (hs : seen h → ∃ c : ℝ, f.offsetVector (some h.1, some (p h).1) u =
      c • f.offsetVector (some h.1, some (p h).1) q)
    (x : ℝ × (Fin m → R3)) : δ h (t, q) (0, u) x = 0 := by
  rw [hδ.killed q hq h u hu hs]
  rfl

omit hp in
/-- A motion invisible to every edge is killed by all forms, on both sides. -/
theorem formsAt_slot_killed {u : Fin m → R3} (hu : ∀ a, position (f.first a) u = 0)
    (hs : ∀ h, seen h → ∃ c : ℝ, f.offsetVector (some h.1, some (p h).1) u =
      c • f.offsetVector (some h.1, some (p h).1) q)
    (h : Fin m × Fin 3) (x : ℝ × (Fin m → R3)) :
    formsAt δ (t, q) h (0, u) x = 0 ∧ formsAt δ (t, q) h x (0, u) = 0 := by
  refine ⟨f.slotShape_killed_left hδ hq hu (hs h) x, ?_⟩
  rw [formsAt_apply, ← hδ.symm q hq h]
  exact f.slotShape_killed_left hδ hq hu (hs _) x

omit hp in
theorem formsAt_slot_movedPart (h : Fin m × Fin 3) (x : ℝ × (Fin m → R3)) :
    formsAt δ (t, q) h (0, f.movedPart q) x = 0 ∧
      formsAt δ (t, q) h x (0, f.movedPart q) = 0 :=
  f.formsAt_slot_killed hδ hq (fun a => f.position_movedPart a q)
    (fun h _ => ⟨1, by simp [offsetVector, offset_movedPart]⟩) h x

/-- **The flux sees a differential only on the radial vector.** -/
theorem slotFlux_eq_mul (hf : f.Nontrivial) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT δ (t, q) ℓ =
      ℓ (f.movedPart q) * fluxDensity hp hT δ (t, q) (radialDual (f.movedPart q)) := by
  have hk := f.formsAt_slot_movedPart hδ hq
  rw [fluxDensity, fluxDensity, fluxForm_eq_smul_of_killed hp hT _ (slotBasis m)
    (ℓ : (Fin m → R3) →ₗ[ℝ] ℝ) (radialDual (f.movedPart q) : (Fin m → R3) →ₗ[ℝ] ℝ)
    (v := f.movedPart q) (radialDual_self (f.movedPart_ne_zero hf hq))
    (fun h _ x => (hk h x).1) (fun h _ x => (hk h x).2)]
  rfl

/-- **The flux follows a map that respects the shape.** -/
theorem slotFlux_map (hf : f.Nontrivial) (g : (Fin m → R3) →L[ℝ] Fin m → R3)
    (π : Equiv.Perm (Fin m × Fin 3)) (hπ : ∀ h, p (π h) = π (p h)) (c : Fin m × Fin 3 → ℝ)
    (hc : ∏ h ∈ T, c h = 1) (hgq : g q ∈ f.genericSet U)
    (hcomm : f.movedPart (g q) = g (f.movedPart q))
    (hrel : ∀ h ∈ T, ∀ x y, δ (π h) (t, g q) (x.1, g x.2) (y.1, g y.2) =
      c h * δ h (t, q) x y) :
    g.det * fluxDensity hp hT δ (t, g q) (radialDual (f.movedPart (g q))) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) *
        fluxDensity hp hT δ (t, q) (radialDual (f.movedPart q)) := by
  set B := formsAt δ (t, g q) with hB
  set A : (ℝ × (Fin m → R3)) →ₗ[ℝ] ℝ × (Fin m → R3) :=
    LinearMap.id.prodMap (g : (Fin m → R3) →ₗ[ℝ] Fin m → R3) with hA
  set φ := radialDual (f.movedPart (g q)) with hφ
  have h1 := congrFun (congrArg DFunLike.coe (fluxForm_comp hp hT B (slotBasis m)
    (g : (Fin m → R3) →ₗ[ℝ] Fin m → R3) (φ : (Fin m → R3) →ₗ[ℝ] ℝ))) screenVector
  have hsym : ∀ h x y, (B (p h)).compl₁₂ A A x y = (B h).compl₁₂ A A y x := fun h x y => by
    simp only [LinearMap.compl₁₂_apply, hB, formsAt_apply]
    exact hδ.symm _ hgq h _ _
  rw [fluxForm_perm hp hT hp hT π hπ (fun h => (B h).compl₁₂ A A) hsym] at h1
  have h2 : fluxForm hp hT (fun h => (B (π h)).compl₁₂ A A)
      ((φ : (Fin m → R3) →ₗ[ℝ] ℝ).comp (g : (Fin m → R3) →ₗ[ℝ] Fin m → R3)) screenVector =
      fluxDensity hp hT δ (t, q) (φ.comp g) := by
    show edgeForm hp hT _ _ - edgeForm hp hT _ _ = _
    have he : ∀ w, edgeForm hp hT (fun h => (B (π h)).compl₁₂ A A) w =
        edgeForm hp hT (formsAt δ (t, q)) w := fun w => by
      rw [edgeForm_congr hp hT (β' := fun h => c h • formsAt δ (t, q) h) (w' := w)
          fun h hh a b => ?_,
        edgeForm_smul_forms, hc, one_mul]
      exact hrel h hh (w a) (w b)
    rw [he, he]
    rfl
  rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply, h2,
    f.slotFlux_eq_mul hp hT hδ hq hf, ContinuousLinearMap.comp_apply,
    ← hcomm, hφ, radialDual_self (f.movedPart_ne_zero hf hgq), one_mul, smul_eq_mul,
    smul_eq_mul] at h1
  exact h1.symm

/-- The radial vectors of two blocks are independent and killed. -/
theorem slotFlux_eq_zero_of_two_blocks {a b : Option (Fin m)} (ha : f.first a ≠ a)
    (hb : f.first b ≠ b) (hab : f.first a ≠ f.first b) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT δ (t, q) ℓ = 0 := by
  set e : Option (Fin m) → Fin m → R3 := fun B u =>
    if f.first (some u) = B then f.movedPart q u else 0 with he
  have hoff : ∀ B d, f.offset d (e B) = if f.first d = B then f.offset d q else 0 := fun B d => by
    cases d with
    | none => simp [offset, first_none]
    | some u =>
      by_cases h : f.first (some u) = some u
      · simp [offset, h]
      · rw [offset, if_neg h, position_apply, position_apply]
        have hmv : f.movedPart q u = q u := by simp [movedPart, dilation, h]
        simp only [he, Option.elim_some, hmv]
  have hpos : ∀ B d, position (f.first d) (e B) = 0 := fun B d => by
    have h := f.idem d
    cases hd : f.first d with
    | none => simp [position_apply]
    | some u =>
      rw [hd] at h
      simp [position_apply, he, movedPart, dilation, h]
  have hk := fun B => f.formsAt_slot_killed hδ hq (hpos B) fun h hs =>
    ⟨if f.first (some h.1) = B then 1 else 0, by
      simp only [offsetVector, sub_apply, hoff, hδ.seen_block h hs]
      split_ifs <;> simp⟩
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_two_killed hp hT _ (slotBasis m) _
    (v := e (f.first a)) (v' := e (f.first b)) ?_
    (fun h _ x => ⟨(hk _ h x).1, (hk _ h x).1⟩) fun h _ x => ⟨(hk _ h x).2, (hk _ h x).2⟩) _
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 := congrArg (f.offset a) hxy
  have h2 := congrArg (f.offset b) hxy
  simp only [map_add, map_smul, hoff, map_zero, if_true, if_neg hab, if_neg (Ne.symm hab),
    smul_zero, add_zero, zero_add, smul_eq_zero] at h1 h2
  exact ⟨h1.resolve_right (f.offset_ne_zero hq ha), h2.resolve_right (f.offset_ne_zero hq hb)⟩

/-- A vertex of a block without a seen edge kills the flux. -/
theorem slotFlux_eq_zero_of_unseen {v w : Fin m} (hwv : w ≠ v)
    (hw : f.first (some w) = f.first (some v)) (hno : ∀ i, ¬seen (v, i))
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) : fluxDensity hp hT δ (t, q) ℓ = 0 := by
  set o := f.offsetVector (some v, some w) q with ho
  obtain ⟨c, hc⟩ : ∃ c : R3, c ∉ (ℝ ∙ o) := by
    by_contra! hall
    have h := finrank_span_le_card (R := ℝ) ({o} : Set R3)
    rw [Submodule.eq_top_iff'.2 hall, finrank_top, finrank_euclideanSpace_fin] at h
    simp at h
  have hfin := hδ.finite
  have hk := f.formsAt_slot_killed hδ hq (fun a => f.position_relShift v a c) fun h hs =>
    ⟨0, by
      have h1 : h.1 ≠ v := fun e => hno h.2 (by rwa [← e, Prod.mk.eta])
      have h2 : (p h).1 ≠ v := fun e => hno (p h).2 (by
        rw [← e, Prod.mk.eta]; exact hδ.seen_pair h hs)
      rw [f.offsetVector_relShift (hfin v) (hδ.seen_block h hs).symm]
      simp [h1, h2]⟩
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_two_killed hp hT _ (slotBasis m) _
    (v := f.movedPart q) (v' := f.relShift v c) ?_
    (fun h _ x => ⟨(f.formsAt_slot_movedPart hδ hq h x).1, (hk h x).1⟩)
    fun h _ x => ⟨(f.formsAt_slot_movedPart hδ hq h x).2, (hk h x).2⟩) _
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h2 := congrArg (f.offsetVector (some v, some w)) hxy
  have hvec : f.offsetVector (some v, some w) (f.movedPart q) = o := by
    simp [ho, offsetVector, offset_movedPart]
  simp only [map_add, map_smul, hvec, map_zero, f.offsetVector_relShift (hfin v) hw.symm,
    Option.some_inj, hwv, if_false, if_true, sub_zero] at h2
  have hy : y = 0 := by
    by_contra hy
    refine hc (Submodule.mem_span_singleton.2 ⟨-(y⁻¹ * x), ?_⟩)
    rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_left h2, smul_neg, neg_neg,
      inv_smul_smul₀ hy]
  rw [hy, zero_smul, add_zero, smul_eq_zero] at h2
  exact ⟨h2.resolve_right (hq.2.1 _ (Finset.mem_filter.2
    ⟨(mem_clusterPairs cl).2 ⟨fun e => hwv (Option.some_inj.1 e).symm, f.cluster_eq hw.symm⟩,
      hw.symm⟩)), hy⟩

/-- A vertex whose seen edges go to one vertex of a block of three or more kills the flux. -/
theorem slotFlux_eq_zero_of_neighbour {v w u : Fin m}
    (hw : f.first (some w) = f.first (some v)) (hu : f.first (some u) = f.first (some v))
    (hwv : w ≠ v) (huv : u ≠ v) (huw : u ≠ w) (hnb : ∀ i, seen (v, i) → (p (v, i)).1 = w)
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) : fluxDensity hp hT δ (t, q) ℓ = 0 := by
  set c := f.offsetVector (some v, some w) q with hcdef
  have hfin := hδ.finite
  have hk := f.formsAt_slot_killed hδ hq (fun a => f.position_relShift v a c) fun h hs => by
    have hp' := hδ.seen_pair h hs
    rw [f.offsetVector_relShift (hfin v) (hδ.seen_block h hs).symm]
    by_cases h1 : h.1 = v
    · have h2 : (p h).1 = w := by
        have := hnb h.2 (by rwa [← h1, Prod.mk.eta])
        rwa [← h1, Prod.mk.eta] at this
      exact ⟨1, by simp [h1, h2, hwv, hcdef]⟩
    · by_cases h2 : (p h).1 = v
      · have h3 : h.1 = w := by
          have := hnb (p h).2 (by rwa [← h2, Prod.mk.eta])
          rwa [← h2, Prod.mk.eta, hp] at this
        exact ⟨1, by simp [h2, h3, hwv, hcdef, offsetVector]⟩
      · exact ⟨0, by simp [h1, h2]⟩
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_two_killed hp hT _ (slotBasis m) _
    (v := f.movedPart q) (v' := f.relShift v c) ?_
    (fun h _ x => ⟨(f.formsAt_slot_movedPart hδ hq h x).1, (hk h x).1⟩)
    fun h _ x => ⟨(f.formsAt_slot_movedPart hδ hq h x).2, (hk h x).2⟩) _
  have hvec : ∀ (a b : Option (Fin m)), f.offsetVector (a, b) (f.movedPart q) =
      f.offsetVector (a, b) q := fun a b => by simp [offsetVector, offset_movedPart]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 := congrArg (f.offsetVector (some u, some w)) hxy
  have h2 := congrArg (f.offsetVector (some v, some w)) hxy
  simp only [map_add, map_smul, hvec, map_zero, f.offsetVector_relShift (hfin v) (hu.trans hw.symm),
    f.offsetVector_relShift (hfin v) hw.symm, Option.some_inj, huv, hwv, if_false, if_true,
    sub_zero, sub_self, smul_zero, add_zero] at h1 h2
  have hne : ∀ {a b : Fin m}, a ≠ b → f.first (some a) = f.first (some b) →
      f.offsetVector (some a, some b) q ≠ 0 := fun {a b} hab e => hq.2.1 _ (Finset.mem_filter.2
    ⟨(mem_clusterPairs cl).2 ⟨fun h => hab (Option.some_inj.1 h), f.cluster_eq e⟩, e⟩)
  have hx : x = 0 := (smul_eq_zero.1 h1).resolve_right (hne huw (hu.trans hw.symm))
  rw [hx, zero_smul, zero_add, hcdef] at h2
  exact ⟨hx, (smul_eq_zero.1 h2).resolve_right (hne hwv.symm hw.symm)⟩

omit hq in
/-- **A vertex with exactly one unseen slot makes the integral of the face vanish.**  Its other
two slots go by seen edges to `a` and `b`; moving the vertex to `a + b - v` exchanges them. -/
theorem integral_eq_zero_of_one_unseen {v : Fin m} {i₀ : Fin 3} (hi₀ : ¬seen (v, i₀))
    (hin : ∀ k, k ≠ i₀ → seen (v, k)) (hloop : ∀ k, (p (v, k)).1 ≠ v) {W : (Fin m → R3) → ℝ}
    (hWU : tsupport W ⊆ U) (hi : Integrable (f.faceDensity hp hT W δ t)) :
    ∫ q, f.faceDensity hp hT W δ t q = 0 := by
  classical
  have hfin := hδ.finite
  set i := i₀.succAbove 0 with hidef
  set j := i₀.succAbove 1 with hjdef
  have hij : i ≠ j := fun e => by simpa using Fin.succAbove_right_injective e
  have hk3 : ∀ k : Fin 3, k = i₀ ∨ k = i ∨ k = j := fun k => by
    rcases eq_or_ne k i₀ with h | h
    · exact Or.inl h
    · obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq h
      fin_cases x
      · exact Or.inr (Or.inl hx.symm)
      · exact Or.inr (Or.inr hx.symm)
  have hsi : seen (v, i) := hin i (Fin.succAbove_ne i₀ 0)
  have hsj : seen (v, j) := hin j (Fin.succAbove_ne i₀ 1)
  set a := (p (v, i)).1 with hadef
  set b := (p (v, j)).1 with hbdef
  have ha : f.first (some a) = f.first (some v) := hδ.seen_block _ hsi
  have hb : f.first (some b) = f.first (some v) := hδ.seen_block _ hsj
  have hav : a ≠ v := hloop i
  have hbv : b ≠ v := hloop j
  have hv := hfin v
  have hf : f.Nontrivial := by
    by_contra h
    simp only [Nontrivial, not_exists, not_not] at h
    rw [h, h] at ha
    exact hav (Option.some_inj.1 ha)
  set R := f.reflect v a b with hRdef
  -- renaming the two seen edges
  set π : Equiv.Perm (Fin m × Fin 3) :=
    Equiv.swap (v, i) (v, j) * Equiv.swap (p (v, i)) (p (v, j)) with hπdef
  have hvij : (v, i) ≠ (v, j) := fun e => hij (Prod.ext_iff.1 e).2
  have hpij : p (v, i) ≠ p (v, j) := hp.injective.ne hvij
  have hne : ∀ k l : Fin 3, p (v, k) ≠ (v, l) := fun k l e => hloop k (by rw [e])
  have hπ1 : π (v, i) = (v, j) := by
    rw [hπdef, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (hne _ _).symm,
      Equiv.swap_apply_left]
  have hπ2 : π (v, j) = (v, i) := by
    rw [hπdef, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (hne _ _).symm,
      Equiv.swap_apply_right]
  have hπ3 : π (p (v, i)) = p (v, j) := by
    rw [hπdef, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
  have hπ4 : π (p (v, j)) = p (v, i) := by
    rw [hπdef, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
  set S4 : Finset (Fin m × Fin 3) := {(v, i), (v, j), p (v, i), p (v, j)} with hS4
  have hπ5 : ∀ h ∉ S4, π h = h := fun h hh => by
    simp only [hS4, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    rw [hπdef, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hh.2.2.1 hh.2.2.2,
      Equiv.swap_apply_of_ne_of_ne hh.1 hh.2.1]
  have hS4p : ∀ h, h ∈ S4 → p h ∈ S4 := fun h hh => by
    simp only [hS4, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl | rfl <;> simp [hp _]
  have hπ : ∀ h, p (π h) = π (p h) := fun h => by
    by_cases hh : h ∈ S4
    · simp only [hS4, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> simp [hπ1, hπ2, hπ3, hπ4, hp _]
    · have hh' : p h ∉ S4 := fun h' => hh (by simpa [hp h] using hS4p _ h')
      rw [hπ5 h hh, hπ5 _ hh']
  have hsign : Equiv.Perm.sign π = 1 := by
    rw [hπdef, map_mul, Equiv.Perm.sign_swap hvij, Equiv.Perm.sign_swap hpij]
    decide
  set c : Fin m × Fin 3 → ℝ := fun h => if h ∈ S4 then -1 else 1 with hcdef
  have hc : ∏ h ∈ T, c h = 1 := by
    set τ : Fin 3 → Fin m × Fin 3 := fun k => if (v, k) ∈ T then (v, k) else p (v, k) with hτ
    have hτne : τ i ≠ τ j := by
      simp only [hτ]
      split_ifs
      · exact hvij
      · exact (hne j i).symm
      · exact hne i j
      · exact hpij
    have hset : T.filter (· ∈ S4) = {τ i, τ j} := by
      ext h
      simp only [hS4, hτ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hhT, rfl | rfl | rfl | rfl⟩
        · simp [hhT]
        · simp [hhT]
        · have : (v, i) ∉ T := fun e => (hT _).1 e hhT
          simp [this]
        · have : (v, j) ∉ T := fun e => (hT _).1 e hhT
          simp [this]
      · rintro (rfl | rfl)
        · split_ifs with e
          · exact ⟨e, Or.inl rfl⟩
          · exact ⟨by rw [hT, hp]; exact e, Or.inr (Or.inr (Or.inl rfl))⟩
        · split_ifs with e
          · exact ⟨e, Or.inr (Or.inl rfl)⟩
          · exact ⟨by rw [hT, hp]; exact e, Or.inr (Or.inr (Or.inr rfl))⟩
    simp only [hcdef]
    rw [← Finset.prod_filter, Finset.prod_const, hset, Finset.card_pair hτne]
    norm_num
  have hrel : ∀ q ∈ f.genericSet U, R q ∈ f.genericSet U → ∀ h, ∀ x y,
      δ (π h) (t, R q) (x.1, R x.2) (y.1, R y.2) = c h * δ h (t, q) x y := by
    intro q hq hRq h x y
    have hsgn : Real.sign (-1) = -1 := Real.sign_of_neg (by norm_num)
    have hoff : ∀ w, f.offsetVector (some v, some b) (R w) =
          (-1 : ℝ) • f.offsetVector (some v, some a) w ∧
        f.offsetVector (some v, some a) (R w) = (-1 : ℝ) • f.offsetVector (some v, some b) w ∧
        f.offsetVector (some b, some v) (R w) = (-1 : ℝ) • f.offsetVector (some a, some v) w ∧
        f.offsetVector (some a, some v) (R w) = (-1 : ℝ) • f.offsetVector (some b, some v) w := by
      intro w
      simp only [hRdef, f.offsetVector_reflect hv hb.symm, f.offsetVector_reflect hv ha.symm,
        f.offsetVector_reflect hv hb, f.offsetVector_reflect hv ha, Option.some_inj,
        if_neg hav, if_neg hbv, if_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [offsetVector] <;> abel
    have hpos : ∀ x w, position (f.first x) (R w) = position (f.first x) w :=
      fun x w => f.position_reflect x w
    have hspi := hδ.seen_pair _ hsi
    have hspj := hδ.seen_pair _ hsj
    by_cases hh : h ∈ S4
    · simp only [hcdef, if_pos hh]
      simp only [hS4, Finset.mem_insert, Finset.mem_singleton] at hh
      rw [← hsgn]
      rcases hh with rfl | rfl | rfl | rfl
      · rw [hπ1]
        exact hδ.ray _ _ hsi hsj rfl R (-1) (by norm_num)
          (fun w => ⟨hpos _ w, (hoff w).1⟩) q hq hRq x y
      · rw [hπ2]
        exact hδ.ray _ _ hsj hsi rfl R (-1) (by norm_num)
          (fun w => ⟨hpos _ w, (hoff w).2.1⟩) q hq hRq x y
      · rw [hπ3]
        exact hδ.ray _ _ hspi hspj (hb.trans ha.symm) R (-1) (by norm_num)
          (fun w => ⟨hpos _ w, by simpa [hp _] using (hoff w).2.2.1⟩) q hq hRq x y
      · rw [hπ4]
        exact hδ.ray _ _ hspj hspi (ha.trans hb.symm) R (-1) (by norm_num)
          (fun w => ⟨hpos _ w, by simpa [hp _] using (hoff w).2.2.2⟩) q hq hRq x y
    · simp only [hcdef, if_neg hh, one_mul, hπ5 h hh]
      by_cases hs : seen h
      · have hS4' : ∀ k, seen (v, k) → (v, k) ∈ S4 := fun k hk => by
          rcases hk3 k with rfl | rfl | rfl
          · exact absurd hk hi₀
          all_goals simp [hS4]
        have h1 : h.1 ≠ v := fun e => hh (by
          have := hS4' h.2 (by rwa [← e, Prod.mk.eta])
          rwa [← e, Prod.mk.eta] at this)
        have h2 : (p h).1 ≠ v := fun e => hh (by
          have := hS4' (p h).2 (by rw [← e, Prod.mk.eta]; exact hδ.seen_pair h hs)
          rw [← e, Prod.mk.eta] at this
          simpa [hp h] using hS4p _ this)
        have := hδ.ray h h hs hs rfl R 1 one_ne_zero (fun w => ⟨hpos _ w, by
            rw [hRdef, f.offsetVector_reflect hv (hδ.seen_block h hs).symm,
              if_neg (by simpa using h1), if_neg (by simpa using h2)]
            simp⟩) q hq hRq x y
        rwa [Real.sign_one, one_mul] at this
      · exact hδ.place h hs R (fun w => ⟨hpos _ w, hpos _ w⟩) q hq hRq x y
  -- the dilations
  have hdil : ∀ r, 0 < r → ∀ q ∈ f.genericSet U, f.dilation r q ∈ f.genericSet U →
      (f.dilation r).det *
          fluxDensity hp hT δ (t, f.dilation r q) (radialDual (f.movedPart (f.dilation r q))) =
        fluxDensity hp hT δ (t, q) (radialDual (f.movedPart q)) := by
    intro r hr q hq hgq
    refine (f.slotFlux_map hp hT hδ hq hf (f.dilation r) 1 (fun h => rfl) (fun _ => 1)
      Finset.prod_const_one hgq ?_ fun h _ x y => ?_).trans (by simp)
    · funext u
      by_cases h : f.first (some u) = some u <;> simp [movedPart, dilation, h]
    · simp only [Equiv.Perm.one_apply, one_mul]
      by_cases hs : seen h
      · have := hδ.ray h h hs hs rfl (f.dilation r) r hr.ne'
          (fun w => ⟨f.position_dilation _ r w, f.offsetVector_dilation _ r w⟩) q hq hgq x y
        rwa [Real.sign_of_pos hr, one_mul] at this
      · exact hδ.place h hs (f.dilation r)
          (fun w => ⟨f.position_dilation _ r w, f.position_dilation _ r w⟩) q hq hgq x y
  -- the measure is kept
  have hinv : Function.Involutive R := fun q => f.reflect_reflect hv ha hb hav hbv q
  have hemb : MeasurableEmbedding R := ((Homeomorph.mk ⟨R, R, hinv, hinv⟩ R.continuous
    R.continuous)).measurableEmbedding
  have hmp : MeasurePreserving R := by
    refine ⟨R.continuous.measurable, ?_⟩
    have hd : LinearMap.det (R : (Fin m → R3) →ₗ[ℝ] Fin m → R3) = -1 :=
      f.det_reflect hv ha hb hav hbv
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin m → R3)))
      (f := (R : (Fin m → R3) →ₗ[ℝ] Fin m → R3)) (by rw [hd]; norm_num)
    simpa [hd] using h
  -- the density with the differential taken out
  set G : (Fin m → R3) → ℝ := (f.genericSet U).indicator fun q =>
    W (f.scaleMap 0 q) * fluxDensity hp hT δ (t, q) (radialDual (f.movedPart q)) with hG
  set P : (Fin m → R3) → ℝ := bumpProduct f.blockPairs f.offsetVector with hP
  have hface : f.faceDensity hp hT W δ t =ᵐ[volume]
      fun q => G q * fderiv ℝ P q (f.movedPart q) := by
    filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hb'
    show W (f.scaleMap 0 q) * _ = G q * fderiv ℝ f.blockCutoff q (f.movedPart q)
    by_cases hW0 : W (f.scaleMap 0 q) = 0
    · simp [hG, hW0, indicator_apply]
    · have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hb', hc⟩
      rw [hG, indicator_of_mem hq, f.slotFlux_eq_mul hp hT hδ hq hf]
      ring
  have hscale : ∀ (g : (Fin m → R3) → Fin m → R3),
      (∀ x q, position (f.first x) (g q) = position (f.first x) q) →
      ∀ q, f.scaleMap 0 (g q) = f.scaleMap 0 q := fun g hg q =>
    f.scaleMap_zero_eq fun x => hg x q
  have hgdil : ∀ r, 0 < r → ∀ q, (f.dilation r).det * G (f.dilation r q) = G q := by
    intro r hr q
    have hL := hscale (f.dilation r) (fun x w => f.position_dilation x r w) q
    have hiff : f.dilation r q ∈ f.genericSet U ↔ q ∈ f.genericSet U := by
      simp [genericSet, hL, offsetVector_dilation, hr.ne']
    by_cases hq : q ∈ f.genericSet U
    · rw [hG, indicator_of_mem hq, indicator_of_mem (hiff.2 hq), hL, ← mul_assoc,
        mul_comm (f.dilation r).det, mul_assoc, hdil r hr q hq (hiff.2 hq)]
    · rw [hG, indicator_of_notMem hq, indicator_of_notMem (mt hiff.1 hq), mul_zero]
  have hgR : ∀ᵐ q, G (R q) = -G q := by
    filter_upwards [f.ae_block_ne, hmp.quasiMeasurePreserving.ae f.ae_block_ne] with q hb1 hb2
    have hL := hscale R (fun x w => f.position_reflect x w) q
    by_cases hq : q ∈ f.genericSet U
    · have hRq : R q ∈ f.genericSet U := ⟨hL.symm ▸ hq.1, hb2, hL.symm ▸ hq.2.2⟩
      have h := f.slotFlux_map hp hT hδ hq hf R π hπ c hc hRq
        (f.reflect_movedPart q) fun h _ => hrel q hq hRq h
      rw [hsign, f.det_reflect hv ha hb hav hbv] at h
      rw [hG, indicator_of_mem hq, indicator_of_mem hRq, hL]
      simp only [Units.val_one, Int.cast_one, one_mul, neg_mul] at h
      rw [← h]
      ring
    · have hRq : R q ∉ f.genericSet U := fun h => hq ⟨hL ▸ h.1, hb1, hL ▸ h.2.2⟩
      rw [hG, indicator_of_notMem hq, indicator_of_notMem hRq, neg_zero]
  set F : (Fin m → R3) → ℝ := fun q => G q * fderiv ℝ P q (f.movedPart q) with hF
  have hPR : ∀ q, fderiv ℝ (bumpProduct f.blockPairs fun k => (f.offsetVector k).comp R) q
      (f.movedPart q) = fderiv ℝ P (R q) (f.movedPart (R q)) := fun q => by
    have e : bumpProduct f.blockPairs (fun k => (f.offsetVector k).comp R) = P ∘ R := rfl
    rw [e, fderiv_comp q ((contDiff_bumpProduct.differentiable (by simp)) _) R.differentiableAt,
      R.fderiv, ContinuousLinearMap.comp_apply, hRdef, f.reflect_movedPart]
  have hF' : (fun q => G q * fderiv ℝ (bumpProduct f.blockPairs fun k => (f.offsetVector k).comp R)
      q (f.movedPart q)) =ᵐ[volume] fun q => -F (R q) := by
    filter_upwards [hgR] with q hq
    simp only [hF, hPR, hq]
    ring
  have hFi : Integrable F := hi.congr hface
  have hblock : f.blockPairs.Nonempty := ⟨(some a, some v), Finset.mem_filter.2
    ⟨(mem_clusterPairs cl).2 ⟨fun e => hav (Option.some_inj.1 e), f.cluster_eq ha⟩, ha⟩⟩
  have hhom : ∀ k ∈ f.blockPairs, ∀ r q, ((f.offsetVector k).comp R) (f.dilation r q) =
      r • ((f.offsetVector k).comp R) q := fun k hk r q => by
    obtain ⟨x, y⟩ := k
    have hxy : f.first x = f.first y := (Finset.mem_filter.1 hk).2
    simp only [ContinuousLinearMap.comp_apply, hRdef, f.offsetVector_reflect hv hxy,
      offsetVector_dilation, smul_add, smul_sub, smul_ite, smul_zero]
  have heq := f.integral_mul_radial_eq (fun k _ r q => f.offsetVector_dilation k r q) hhom hblock
    hblock f.ae_block_ne (hmp.quasiMeasurePreserving.ae f.ae_block_ne) hgdil hFi
    (((hmp.integrable_comp_emb hemb).2 hFi).fun_neg.congr hF'.symm)
  rw [integral_congr_ae hface]
  have h0 : (∫ q, F q) = -∫ q, F q :=
    calc (∫ q, F q) = ∫ q, -F (R q) := heq.trans (integral_congr_ae hF')
      _ = -∫ q, F q := by rw [integral_neg, hmp.integral_comp hemb]
  linarith

end BlockMap

namespace BlockMap

/-! ### Forms of pairs: every edge inside a block is seen -/

section Pairs

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (hloop : ∀ h, (p h).1 ≠ h.1)
  {γ : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hγ : f.HasFaceShape γ I U) {t : ℝ} (ht : t ∈ I)
  (hfin : ∀ a, f.first (some a) ≠ none)

include hp hloop hγ ht hfin

/-- Forms of pairs with the shape of a face have the shape of a face slot by slot. -/
theorem hasSlotShape_pairForms : f.HasSlotShape p
    (fun h => f.first (some (p h).1) = f.first (some h.1)) (pairForms p γ) t U where
  finite := hfin
  seen_pair h hs := by rw [hp h]; exact hs.symm
  seen_block _ hs := hs
  symm q hq h x y := by
    simp only [pairForms, hp h]
    exact hγ.symm t ht q hq h.1 (p h).1 (hloop h).symm x y
  killed q hq h u hu hs := by
    refine hγ.killed t ht q hq _ _ (hloop h).symm _ ?_
    unfold Invisible
    rw [if_neg (not_or.2 ⟨hfin _, hfin _⟩)]
    exact ⟨rfl, hu _, hu _, fun e => hs e.symm⟩
  ray h h' hs hs' hb g σ hσ hg q hq hgq x y :=
    hγ.inner t ht h.1 (p h).1 h'.1 (p h').1 (hloop h).symm (hloop h').symm hs hb (hs'.trans hb)
      (hfin _) g σ hσ hg q hq hgq x y
  place h hs g hg q hq hgq x y :=
    hγ.cross t ht h.1 (p h).1 h.1 (p h).1 (Ne.symm hs) (hfin _) (hfin _) rfl rfl g hg q hq hgq x y

/-- A vertex whose neighbours inside a block of three or more are one vertex kills the flux. -/
theorem fluxDensity_eq_zero_of_neighbour {v w u : Fin m} {q : Fin m → R3}
    (hq : q ∈ f.genericSet U)
    (hw : f.first (some w) = f.first (some v)) (hu : f.first (some u) = f.first (some v))
    (hwv : w ≠ v) (huv : u ≠ v) (huw : u ≠ w)
    (hnb : ∀ i, f.first (some (p (v, i)).1) = f.first (some v) → (p (v, i)).1 = w)
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) : fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0 :=
  f.slotFlux_eq_zero_of_neighbour hp hT (f.hasSlotShape_pairForms hp hloop hγ ht hfin) hq hw hu
    hwv huv huw hnb ℓ

/-- A block of two vertices without an edge between them kills the flux. -/
theorem fluxDensity_eq_zero_of_no_edge {v w : Fin m} {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) (hvw : v ≠ w) (hw : f.first (some w) = f.first (some v))
    (hS : ∀ u, f.first (some u) = f.first (some v) → u = v ∨ u = w)
    (hno : ∀ i, (p (v, i)).1 ≠ w) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0 :=
  f.slotFlux_eq_zero_of_unseen hp hT (f.hasSlotShape_pairForms hp hloop hγ ht hfin) hq hvw.symm hw
    (fun i hs => (hS _ hs).elim (hloop (v, i)) (hno i)) ℓ

/-- A vertex with one edge out of its block makes the integral of the face vanish. -/
theorem integral_faceDensity_eq_zero_of_one_out {v : Fin m} {W : (Fin m → R3) → ℝ}
    (hWU : tsupport W ⊆ U) (hone : ∃! i, f.first (some (p (v, i)).1) ≠ f.first (some v))
    (hi : Integrable (f.faceDensity hp hT W (pairForms p γ) t)) :
    ∫ q, f.faceDensity hp hT W (pairForms p γ) t q = 0 := by
  obtain ⟨i₀, hi₀, huniq⟩ := hone
  exact f.integral_eq_zero_of_one_unseen hp hT (f.hasSlotShape_pairForms hp hloop hγ ht hfin)
    (i₀ := i₀) hi₀ (fun k hk => by_contra fun h => hk (huniq k h)) (fun k => hloop (v, k)) hWU hi

end Pairs

end BlockMap

end Manifold3.KKT

end
