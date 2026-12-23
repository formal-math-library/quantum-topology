/-
Top pairs of ends at two different punctures give the same combination.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Resolutions

/-!
# Resolving at two punctures

A link with a standard highest pair at `v` and two ends at another puncture `w` has a standard
highest pair at `w` in a ball apart from the first one.  Resolving both pairs in either order
gives the same four links, so the relations for links with one arc less identify the two
combinations of resolutions, up to the variables of the punctures.

## Main statements

* `Skein.RogerYang.Quantum.exists_isTopResolution_commute`: the two orders agree.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]

section Sets

variable {α : Type*} {A A' B C X X' : Set α}

/-- Sets which agree outside `C` have the same part in a set apart from `C`. -/
theorem inter_eq_inter_of_diff_eq (h : A \ C = A' \ C) (hd : Disjoint B C) :
    A ∩ B = A' ∩ B := by
  ext x
  refine and_congr_left fun hx => ?_
  simpa [disjoint_left.1 hd hx] using Set.ext_iff.1 h x

/-- A change inside `B` and a change inside `C` lead to sets with one part outside `B`, as soon as
their parts in `C` agree. -/
theorem diff_eq_diff_of_parts (hA : A' \ C = A \ C) (hA' : X' \ B = A' \ B) (hX : X' \ C = X \ C)
    (hC : A ∩ C = X ∩ C) : X \ B = A \ B := by
  ext x
  refine and_congr_left fun hx => ?_
  have h1 := Set.ext_iff.1 hA x
  have h2 := Set.ext_iff.1 hA' x
  have h3 := Set.ext_iff.1 hX x
  have h4 := Set.ext_iff.1 hC x
  by_cases hC : x ∈ C
  · simpa [hC] using h4.symm
  · simp only [mem_sdiff, hC, hx, not_false_eq_true, and_true] at h1 h2 h3
    exact h3.symm.trans (h2.trans h1)

/-- An injective map which fixes the points of `B` keeps the part of a set in `B` and maps the rest
to the rest. -/
theorem image_inter_and_diff_eq {f : α → α} (hf : Function.Injective f)
    (hB : ∀ x ∈ B, f x = x) (A : Set α) :
    (f '' A) ∩ B = A ∩ B ∧ (f '' A) \ B = f '' (A \ B) := by
  have e : f '' B = B := (image_congr hB).trans (image_id' B)
  exact ⟨by conv_lhs => rw [← e, ← image_inter hf, image_congr fun x hx => hB x hx.2, image_id'],
    by conv_lhs => rw [← e, ← image_sdiff hf]⟩

end Sets

/-- The relation of a puncture triple is one of the relations of links with few arcs. -/
theorem puncture_relator_mem (s : Rˣ) (u : V → Rˣ) {v : V} {Lp Ll Lr : Link V} {N : ℕ}
    (h : IsPunctureTriple o v.1 Lp Ll Lr) (hN : HasArcsBelow N Lp) :
    (u v : R) • Finsupp.single (LinkClass.mk Lp) 1 - resolution s Ll Lr ∈
      Submodule.span R (relatorsBelow o R s u N) :=
  Submodule.subset_span
    (Or.inl (Or.inl (Or.inr ⟨v, Lp, Ll, Lr, h, hN, (sub_add_eq_sub_sub _ _ _)⟩)))

omit [T2Space Sbar] in
/-- A puncture ball does not meet the line over another puncture. -/
theorem notMem_image_standardBall_of_ne {v w : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : IsPunctureBall o V v φ) (hw : w ∈ V) (hne : v ≠ w) (y : ℝ) :
    (w, y) ∉ φ '' standardBall := by
  rintro ⟨p, hp, e⟩
  obtain ⟨-, ψ, η, -, hψ, hφe, hiff⟩ := hφ
  have hp' := (hiff p hp).1 (by rw [e]; exact hw)
  refine hne ?_
  rw [← hψ, show ψ (0, 0) = (φ p).1 by rw [hφe, hp'.1, hp'.2], e]

/-- **Top resolutions at two punctures commute.**  If a link has a top resolution at `v` and two
ends at another puncture `w`, it has a top resolution at `w` with the same combination, up to the
variables of the punctures and the relations for links with one arc less. -/
theorem exists_isTopResolution_commute (hV : V.Finite) (s : Rˣ) (u : V → Rˣ) {v w : V}
    (hvw : v ≠ w) {L Ll Lr : Link V} (h : IsTopResolution o v.1 L Ll Lr)
    (hw : 1 < endsIn L {w.1}) {N : ℕ} (hN : HasArcsBelow (N + 2) L) :
    ∃ Xl Xr, IsTopResolution o w.1 L Xl Xr ∧
      (u w : R) • resolution s Ll Lr - (u v : R) • resolution s Xl Xr ∈
        Submodule.span R (relatorsBelow o R s u (N + 1)) := by
  obtain ⟨hNl, hNr⟩ := h.hasArcsBelow hN
  obtain ⟨φ, L₀, h₀, ⟨hφ, hp, hl, hr, hdl, hdr⟩, -⟩ := h
  set B := φ '' standardBall
  rw [← endsIn_eq_of_mk_eq hV (singleton_subset_iff.2 w.2) h₀] at hw
  obtain ⟨n, m, c, a, q, q', hP, hL, hne, hq, hq'⟩ := exists_ends_of_one_lt_endsIn w.2 hw
  obtain ⟨Ξ, L₁, Xl, Xr, ψ, hΞ, hfix, hL₁, hψ, hdisj, htop, ⟨gp, gl, gr, gdl, gdr⟩, -⟩ :=
    exists_topTriple o hV w.2 hP hL hne hq hq'
      ((isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.1.continuous)
      (notMem_image_standardBall_of_ne hφ w.2 (Subtype.coe_ne_coe.2 hvw))
  set C := ψ '' standardBall
  obtain ⟨L'', hL'', hmk, -⟩ := hΞ.exists_link L₀
  obtain rfl : L'' = L₁ := Subtype.ext (hL''.trans hL₁.symm)
  have hX : IsTopResolution o w.1 L Xl Xr :=
    ⟨ψ, L'', hmk.symm.trans h₀, ⟨hψ, gp, gl, gr, gdl, gdr⟩, htop⟩
  obtain ⟨hNXl, hNXr⟩ := hX.hasArcsBelow hN
  refine ⟨Xl, Xr, hX, ?_⟩
  -- the resolutions at `v` moved along
  obtain ⟨Ll', hLl', hmkl, hbl⟩ := hΞ.exists_link Ll
  obtain ⟨Lr', hLr', hmkr, hbr⟩ := hΞ.exists_link Lr
  have hm : ∀ A, (Ξ 1 '' A) ∩ B = A ∩ B ∧ (Ξ 1 '' A) \ B = Ξ 1 '' (A \ B) :=
    image_inter_and_diff_eq (Ξ 1).injective (hfix 1)
  have hp' : L''.1 ∩ B = φ '' (punctureStrands ∩ standardBall) := by
    rw [hL₁, (hm _).1, hp]
  have hl' : Ll'.1 ∩ B = φ '' (punctureResolution 1 ∩ standardBall) := by
    rw [hLl', (hm _).1, hl]
  have hr' : Lr'.1 ∩ B = φ '' (punctureResolution (-1) ∩ standardBall) := by
    rw [hLr', (hm _).1, hr]
  have hdl' : L''.1 \ B = Ll'.1 \ B := by rw [hL₁, hLl', (hm _).2, (hm _).2, hdl]
  have hdr' : L''.1 \ B = Lr'.1 \ B := by rw [hL₁, hLr', (hm _).2, (hm _).2, hdr]
  -- both pairs resolved
  obtain ⟨All, Alr, hTl⟩ := exists_isBallTriple (o := o) (L := Ll') hV hψ
    ((inter_eq_inter_of_diff_eq hdl' hdisj).symm.trans gp)
  obtain ⟨Arl, Arr, hTr⟩ := exists_isBallTriple (o := o) (L := Lr') hV hψ
    ((inter_eq_inter_of_diff_eq hdr' hdisj).symm.trans gp)
  obtain ⟨-, -, all, alr, adll, adlr⟩ := hTl
  obtain ⟨-, -, arl, arr, adrl, adrr⟩ := hTr
  have hTXl : IsPunctureTriple o v.1 Xl All Arl :=
    ⟨φ, hφ, (inter_eq_inter_of_diff_eq gdl hdisj.symm).symm.trans hp',
      (inter_eq_inter_of_diff_eq adll hdisj.symm).symm.trans hl',
      (inter_eq_inter_of_diff_eq adrl hdisj.symm).symm.trans hr',
      diff_eq_diff_of_parts adll hdl' gdl (all.trans gl.symm),
      diff_eq_diff_of_parts adrl hdr' gdl (arl.trans gl.symm)⟩
  have hTXr : IsPunctureTriple o v.1 Xr Alr Arr :=
    ⟨φ, hφ, (inter_eq_inter_of_diff_eq gdr hdisj.symm).symm.trans hp',
      (inter_eq_inter_of_diff_eq adlr hdisj.symm).symm.trans hl',
      (inter_eq_inter_of_diff_eq adrr hdisj.symm).symm.trans hr',
      diff_eq_diff_of_parts adlr hdl' gdr (alr.trans gr.symm),
      diff_eq_diff_of_parts adrr hdr' gdr (arr.trans gr.symm)⟩
  -- the four relations
  have r₁ := puncture_relator_mem s u (v := w) (Lp := Ll') (Ll := All) (Lr := Alr)
    ⟨ψ, hψ, (inter_eq_inter_of_diff_eq hdl' hdisj).symm.trans gp, all, alr, adll, adlr⟩
    (hbl _ hNl)
  have r₂ := puncture_relator_mem s u (v := w) (Lp := Lr') (Ll := Arl) (Lr := Arr)
    ⟨ψ, hψ, (inter_eq_inter_of_diff_eq hdr' hdisj).symm.trans gp, arl, arr, adrl, adrr⟩
    (hbr _ hNr)
  have r₃ := puncture_relator_mem s u hTXl hNXl
  have r₄ := puncture_relator_mem s u hTXr hNXr
  convert sub_mem (add_mem (Submodule.smul_mem _ (s : R) r₁)
    (Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R) r₂))
    (add_mem (Submodule.smul_mem _ (s : R) r₃) (Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R) r₄)) using 1
  simp only [resolution, hmkl, hmkr]
  module

end Skein.RogerYang.Quantum
