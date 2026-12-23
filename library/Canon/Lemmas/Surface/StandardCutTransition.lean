/-
Transition loops of the cover of the cut standard surface by two thickened sheets.
-/
import Canon.Lemmas.Surface.StandardCutCover
import Canon.Lemmas.Surface.ChordSystem
import Canon.Lemmas.FundamentalGroup.CircleTrivial
import Canon.Lemmas.FundamentalGroup.PathClassCancel

/-!
# Transition loops between the two thickened sheets of the cut standard surface

The standard surface of genus `g` cut by the half-space `x ≤ level g` is covered by the two
thickened sheets `Surface.StandardCut.sheetNhd g N 1` and `Surface.StandardCut.sheetNhd g N (-1)`,
for a collar `N` of the zero set of the profile that deforms onto it.  Their intersection
consists of the points over the collar.  Such a point slides over the collar to a point over the
unit circle or over the boundary circle of a hole.  In the first case it is joined to the base
point, the point over `-1`, by one path over the collar.  In the second case it is joined to the
base point by two paths, inside the two thickened sheets, that differ by the sheet loop of a
path `δ` from the unit circle to the boundary circle of the hole: the loop that runs along the
first path and back along the second one is a conjugate of this sheet loop.

## Main statements

* `Path.forall_trans_mem`: a composite of two paths inside a set stays in the set.
* `Surface.StandardCut.exists_path_sheetNhd_monoidHom_eq_one`: a homomorphism to a commutative
  group that kills one sheet loop for every hole kills, for every point of the intersection of
  the two thickened sheets, a loop that runs to the point inside one thickened sheet and back
  inside the other one.
-/

open Set Metric unitInterval Topology

/-- A composite of two paths inside a set stays in the set. -/
theorem Path.forall_trans_mem {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X}
    {γ : Path a b} {γ' : Path b c} (h : ∀ t, γ t ∈ S) (h' : ∀ t, γ' t ∈ S) (t : I) :
    (γ.trans γ') t ∈ S := by
  have ht : (γ.trans γ') t ∈ range (γ.trans γ') := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ h s
  · exact hs ▸ h' s

namespace Surface.StandardCut

open StandardModel FundamentalGroup

/-- **Transition loops of the cover by two thickened sheets.**  Let `N` be a collar of the zero
set of the profile in the cut holed disc, with a deformation `Φ` onto the zero set, and let `χ`
be a homomorphism from the fundamental group of the cut surface, based at the point over `-1`,
to a commutative group.  Suppose that for every hole `χ` kills the sheet loop of one path `δ`
from the unit circle to the boundary circle of the hole, carried to the base point along every
path.  Then every point `x` over the collar is joined to the base point by a path inside the
thickened upper sheet and by a path inside the thickened lower sheet such that `χ` kills the loop
that runs along the first path and back along the second one. -/
theorem exists_path_sheetNhd_monoidHom_eq_one {g : ℕ} {A : Type*} [CommGroup A] {N : Set ℂ}
    {Φ : ℂ × ℝ → ℂ} (hseam : ∀ w ∈ disc g, profile g w.re w.im = 0 → w ∈ N)
    (hΦc : ContinuousOn Φ ((N ∩ disc g) ×ˢ Icc (0 : ℝ) 1))
    (hΦ0 : ∀ w ∈ N ∩ disc g, Φ (w, 0) = w)
    (hΦm : ∀ w ∈ N ∩ disc g, ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) ∈ N ∩ disc g)
    (hΦ1 : ∀ w ∈ N ∩ disc g, profile g (Φ (w, 1)).re (Φ (w, 1)).im = 0)
    (χ : FundamentalGroup ↥(carrier g) (sheetMap g 1 (by norm_num) (arcBase g)) →* A)
    (hβ : ∀ k : Fin g, ∃ (u v : ↥(disc g)) (hu : 1 - (u : ℂ).re ^ 2 - (u : ℂ).im ^ 2 = 0)
      (hv : hole g k (v : ℂ).re (v : ℂ).im = 0) (δ : Path u v),
      ∀ q : Path (sheetMap g 1 (by norm_num) (arcBase g)) (sheetMap g 1 (by norm_num) u),
        χ (fromPath (Path.Homotopic.Quotient.mk (q.trans
          ((sheetLoop δ (profile_eq_zero_iff.2 (Or.inl hu))
            (profile_eq_zero_iff.2 (Or.inr ⟨k, hv⟩))).trans q.symm)))) = 1)
    (x : ↥(carrier g)) (hx : x ∈ sheetNhd g N 1 ∩ sheetNhd g N (-1)) :
    ∃ p p' : Path (sheetMap g 1 (by norm_num) (arcBase g)) x,
      (∀ t, p t ∈ sheetNhd g N 1) ∧ (∀ t, p' t ∈ sheetNhd g N (-1)) ∧
      χ (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm))) = 1 := by
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  -- the point `x` lies over the collar
  have hxN : (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ N := by
    rcases hx.1 with h | h
    · exact h
    · rcases hx.2 with h' | h'
      · exact h'
      · linarith
  obtain ⟨b, hb, θ, hθ⟩ := exists_path_profile_eq_zero hΦc hΦ0 hΦm hΦ1 x hxN
  -- the lift to the upper sheet of a path inside the zero set lies in both thickened sheets
  have hzero : ∀ (s : ℝ) {a a' : ↥(disc g)} (κ : Path a a'),
      (∀ t, profile g ((κ t : ↥(disc g)) : ℂ).re ((κ t : ↥(disc g)) : ℂ).im = 0) →
      ∀ t, (κ.map (sheetMap g 1 h1).continuous) t ∈ sheetNhd g N s := fun s _ _ κ hκ t =>
    sheetMap_mem_sheetNhd_of_mem s h1 (hseam _ (κ t).2 (hκ t))
  have hθs : ∀ (s : ℝ) (t : I), θ.symm t ∈ sheetNhd g N s := fun s t => Or.inl (hθ _)
  rcases profile_eq_zero_iff.1 hb with h0 | ⟨k, hk⟩
  · -- over the unit circle: one path over the collar
    obtain ⟨τ, hτ⟩ := exists_path_arc h0
    refine ⟨(τ.map (sheetMap g 1 h1).continuous).trans θ.symm,
      (τ.map (sheetMap g 1 h1).continuous).trans θ.symm,
      Path.forall_trans_mem (hzero 1 τ hτ) (hθs 1),
      Path.forall_trans_mem (hzero (-1) τ hτ) (hθs (-1)), ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]
    exact map_one χ
  · -- over the boundary circle of the hole `k`: two paths that differ by the sheet loop of `δ`
    obtain ⟨u, v, hu, hv, δ, hq⟩ := hβ k
    obtain ⟨τ, hτ⟩ := exists_path_arc hu
    obtain ⟨κ, hκ⟩ := exists_path_hole hv hk
    have hu' : profile g (u : ℂ).re (u : ℂ).im = 0 := profile_eq_zero_iff.2 (Or.inl hu)
    have hv' : profile g (v : ℂ).re (v : ℂ).im = 0 := profile_eq_zero_iff.2 (Or.inr ⟨k, hv⟩)
    let P : Path (sheetMap g 1 h1 (arcBase g)) (sheetMap g 1 h1 u) :=
      τ.map (sheetMap g 1 h1).continuous
    let D₁ : Path (sheetMap g 1 h1 u) (sheetMap g 1 h1 v) := δ.map (sheetMap g 1 h1).continuous
    let D₂ : Path (sheetMap g 1 h1 u) (sheetMap g 1 h1 v) :=
      (δ.map (sheetMap g (-1) h2).continuous).cast (sheetMap_eq_of_profile_eq_zero hu')
        (sheetMap_eq_of_profile_eq_zero hv')
    let R : Path (sheetMap g 1 h1 v) x := (κ.map (sheetMap g 1 h1).continuous).trans θ.symm
    have hR : ∀ (s : ℝ) (t : I), R t ∈ sheetNhd g N s := fun s =>
      Path.forall_trans_mem (hzero s κ hκ) (hθs s)
    have hD₁ : ∀ t, D₁ t ∈ sheetNhd g N 1 := fun t => sheetMap_mem_sheetNhd hseam h1 (δ t)
    have hD₂ : ∀ t, D₂ t ∈ sheetNhd g N (-1) := fun t => sheetMap_mem_sheetNhd hseam h2 (δ t)
    refine ⟨P.trans (D₁.trans R), P.trans (D₂.trans R),
      Path.forall_trans_mem (hzero 1 τ hτ) (Path.forall_trans_mem hD₁ (hR 1)),
      Path.forall_trans_mem (hzero (-1) τ hτ) (Path.forall_trans_mem hD₂ (hR (-1))), ?_⟩
    have key : Path.Homotopic.Quotient.mk
        ((P.trans (D₁.trans R)).trans (P.trans (D₂.trans R)).symm) =
        Path.Homotopic.Quotient.mk (P.trans ((D₁.trans D₂.symm).trans P.symm)) := by
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm_trans]
    rw [key]
    exact hq P

end Surface.StandardCut
