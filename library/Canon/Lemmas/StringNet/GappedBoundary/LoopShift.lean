/-
The loops of the model of graded vector spaces shift the labels.
-/
import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm
import Canon.Lemmas.StringNet.GappedBoundary.VacuumCoefficient
import Canon.Lemmas.StringNet.GappedBoundary.VecGModel

/-!
# Loops of graded vector spaces

For `C = M = Vec_G^ω` a loop of degree `x` in a plaquette takes the label `g` of an edge with the
plaquette on its left to `x g`, on its right to `g x⁻¹`, on both sides to `x g x⁻¹`, and keeps the
other labels; a boundary edge with the plaquette at it goes from `h` to `x h`. The loop does not
kill the vacuum.

* `StringNet.GappedBoundary.eq_of_relabel_plaquetteLoop_relabel_ne_zero`: the shift of the labels.
* `StringNet.GappedBoundary.plaquetteLoop_vacuum_ne_zero`: the vacuum is not killed.
-/

universe u

noncomputable section

namespace StringNet.GappedBoundary

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG SurfaceLattice

attribute [local instance] MonoidalCategory.selfLeftAction

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A resolution of a one-dimensional object has its degree. -/
theorem eq_of_resolution_ne_nil {T : VecG k ω} {g h : G} (e : T ≅ single k ω h)
    (hr : resolution k T (simpleClassEquiv k ω g).out ≠ []) : g = h := by
  classical
  obtain ⟨eg⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  by_contra hne
  refine hr (List.eq_nil_of_length_eq_zero ?_)
  rw [resolution, List.length_ofFn, (Linear.homCongr k eg e).finrank_eq,
    finrank_single_hom_single, if_neg hne]

variable {V W E : Type*} [Fintype W] [Fintype E] (L : SurfaceLattice V W E) (p : L.Plaquette)

open Classical in
/-- **A loop shifts the labels**: between two labellings it is zero unless the second is the
first shifted by the degree of the loop on the edges around the plaquette. -/
theorem eq_of_relabel_plaquetteLoop_relabel_ne_zero (x : G) (g g' : E → G) (h h' : W → G)
    (hne : L.siteMap k (VecG k ω) (VecG k ω)
        (fun e => relabel k (simpleClassEquiv k ω (g' e)) (simpleClassEquiv k ω (g' e)))
        (fun w => relabel k (simpleClassEquiv k ω (h' w)) (simpleClassEquiv k ω (h' w))) 1 1 *
      L.plaquetteLoop k (VecG k ω) (VecG k ω) p (simpleClassEquiv k ω x).out *
      L.siteMap k (VecG k ω) (VecG k ω)
        (fun e => relabel k (simpleClassEquiv k ω (g e)) (simpleClassEquiv k ω (g e)))
        (fun w => relabel k (simpleClassEquiv k ω (h w)) (simpleClassEquiv k ω (h w))) 1 1 ≠ 0) :
    (∀ e, (L.edgePos p e = .left → g' e = x * g e) ∧
        (L.edgePos p e = .right → g' e = g e * x⁻¹) ∧
        (L.edgePos p e = .both → g' e = x * (g e * x⁻¹)) ∧
        (L.edgePos p e = .away → g' e = g e)) ∧
      ∀ w, (L.boundaryEdgePos p w = true → h' w = x * h w) ∧
        (L.boundaryEdgePos p w = false → h' w = h w) := by
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  let s := simpleClassEquiv k ω
  obtain ⟨ex⟩ := nonempty_out_simpleClassEquiv_iso k ω x
  rw [plaquetteLoop_eq_sum] at hne
  simp only [Finset.mul_sum, Finset.sum_mul, siteMap_mul] at hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  refine ⟨fun e => ?_, fun w => ?_⟩
  · have h1 : (c e).1.1 = s (g e) := by
      by_contra hn
      exact hd (siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by
        simp only [Pi.mul_apply]
        rw [mul_assoc, relabel_mul, if_neg (Ne.symm hn), mul_zero]))
    have h2 : (c e).1.2 = s (g' e) := by
      by_contra hn
      exact hd (siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by
        simp only [Pi.mul_apply]
        rw [relabel_mul, if_neg hn, zero_mul]))
    obtain ⟨⟨⟨y, y'⟩, r⟩, hce⟩ : ∃ t, c e = t := ⟨_, rfl⟩
    rw [hce] at h1 h2
    subst h1 h2
    obtain ⟨eg⟩ := nonempty_out_simpleClassEquiv_iso k ω (g e)
    have hlt : 0 < (edgeResolution k (s x).out (s (g e)) (s (g' e)) (L.edgePos p e)).length :=
      Fin.pos r
    obtain ⟨d'⟩ := nonempty_rightDual_single_iso (k := k) (ω := ω) x
    obtain ⟨t₂⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (g e) x⁻¹
    let right : (s (g e)).out ⊗ ((s x).out)ᘁ ≅ single k ω (g e * x⁻¹) :=
      (eg ⊗ᵢ ((⟨rightAdjointMate ex.inv, rightAdjointMate ex.hom,
        by rw [← comp_rightAdjointMate, ex.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, ex.inv_hom_id, rightAdjointMate_id]⟩ :
          ((s x).out)ᘁ ≅ (single k ω x)ᘁ) ≪≫ d')) ≪≫ t₂
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x (g e)
      refine eq_of_resolution_ne_nil ((ex ⊗ᵢ eg) ≪≫ t) fun h0 => ?_
      rw [hq] at hlt
      exact hlt.ne' (congrArg List.length h0)
    · refine eq_of_resolution_ne_nil right fun h0 => ?_
      rw [hq] at hlt
      exact hlt.ne' (congrArg List.length h0)
    · obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x (g e * x⁻¹)
      refine eq_of_resolution_ne_nil ((ex ⊗ᵢ right) ≪≫ t) fun h0 => ?_
      rw [hq] at hlt
      exact hlt.ne' (congrArg List.length h0)
    · by_contra hn
      rw [hq] at hlt
      simp [edgeResolution, s, hn] at hlt
  · have h1 : (d w).1.1 = s (h w) := by
      by_contra hn
      exact hd (siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := w) (by
        simp only [Pi.mul_apply]
        rw [mul_assoc, relabel_mul, if_neg (Ne.symm hn), mul_zero]))
    have h2 : (d w).1.2 = s (h' w) := by
      by_contra hn
      exact hd (siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := w) (by
        simp only [Pi.mul_apply]
        rw [relabel_mul, if_neg hn, zero_mul]))
    obtain ⟨⟨⟨y, y'⟩, r⟩, hdw⟩ : ∃ t, d w = t := ⟨_, rfl⟩
    rw [hdw] at h1 h2
    subst h1 h2
    obtain ⟨eh⟩ := nonempty_out_simpleClassEquiv_iso k ω (h w)
    have hlt : 0 < (boundaryEdgeResolution k (s x).out (s (h w)) (s (h' w))
        (L.boundaryEdgePos p w)).length := Fin.pos r
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x (h w)
      refine eq_of_resolution_ne_nil ((ex ⊗ᵢ eh) ≪≫ t) fun h0 => ?_
      rw [hq] at hlt
      exact hlt.ne' (congrArg List.length h0)
    · by_contra hn
      rw [hq] at hlt
      simp [boundaryEdgeResolution, s, hn] at hlt

variable [Fintype V] [CharZero k]

/-- **A loop does not kill the vacuum.** -/
theorem plaquetteLoop_vacuum_ne_zero (m₀ : SimpleClass (VecG k ω)) (x : G) :
    L.plaquetteLoop k (VecG k ω) (VecG k ω) p (simpleClassEquiv k ω x).out
      (vacuum k (VecG k ω) L m₀) ≠ 0 := by
  classical
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  intro h0
  obtain ⟨ex⟩ := nonempty_out_simpleClassEquiv_iso k ω x
  obtain ⟨ey⟩ := nonempty_out_simpleClassEquiv_iso k ω x⁻¹
  obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x⁻¹ x
  obtain ⟨u⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
  have h1 := LinearMap.congr_fun
    (plaquetteLoop_mul (k := k) (M := VecG k ω) p (simpleClassEquiv k ω x⁻¹).out
      (simpleClassEquiv k ω x).out) (vacuum k (VecG k ω) L m₀)
  rw [Module.End.mul_apply, h0, map_zero, plaquetteLoop_eq_matchOperator L p
    ((ey ⊗ᵢ ex) ≪≫ t ≪≫ eqToIso (congrArg _ (inv_mul_cancel x)) ≪≫ u.symm),
    matchOperator_vacuum] at h1
  have h2 := vacuumFun_vacuum (k := k) (C := VecG k ω) L m₀
  rw [← h1, map_zero] at h2
  exact zero_ne_one h2

end StringNet.GappedBoundary
