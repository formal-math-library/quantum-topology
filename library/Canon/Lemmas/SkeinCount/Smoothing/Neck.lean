/-
The Euler characteristic of the necks of a smoothing.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SkeinCount.Smoothing.Basic
import Canon.Lemmas.Surface.EulerArcCut

/-!
# The Euler characteristic of the necks of a smoothing

Cutting a neck along its core changes its Euler characteristic by one over a hyperbolic boundary
node and not at all over other nodes.

## Main result

* `SkeinsOnBranes.NodalMap.eulerCharacteristic_compl_core`
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace SkeinsOnBranes.NodalMap

/-- The right half of the circle is an interval. -/
def halfCircleHomeomorph : {ζ : Circle | 0 ≤ (ζ : ℂ).re} ≃ₜ Icc (-1 : ℝ) 1 where
  toFun ζ := ⟨(ζ.1 : ℂ).im, abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le)⟩
  invFun y := ⟨⟨⟨√(1 - y.1 ^ 2), y⟩, by
    have h : 0 ≤ 1 - y.1 ^ 2 := by nlinarith [y.2.1, y.2.2]
    refine mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
    rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt h, sub_add_cancel]⟩,
    Real.sqrt_nonneg _⟩
  left_inv ζ := by
    refine Subtype.ext (Circle.ext (Complex.ext ?_ rfl))
    have h : (ζ.1 : ℂ).re ^ 2 + (ζ.1 : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    show √(1 - (ζ.1 : ℂ).im ^ 2) = (ζ.1 : ℂ).re
    rw [← h, add_sub_cancel_right, Real.sqrt_sq ζ.2]
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h : Continuous fun y : Icc (-1 : ℝ) 1 => (√(1 - y.1 ^ 2), y.1) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- An interval has homology of finite type. -/
theorem isHomologyFinite_of_convex {s : Set ℝ} (hs : Convex ℝ s) : IsHomologyFinite s 1 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact isHomologyFinite_of_isEmpty.mono zero_le_one
  · have := hs.contractibleSpace h
    exact isHomologyFinite_of_contractibleSpace

/-- The line without the origin has Euler characteristic two. -/
theorem eulerCharacteristic_compl_zero :
    IsHomologyFinite ↥({0}ᶜ : Set ℝ) 2 ∧ eulerCharacteristic ↥({0}ᶜ : Set ℝ) = 2 := by
  have : IsEmpty ↥(Iio (0 : ℝ) ∩ Ioi 0) := ⟨fun x => lt_asymm (mem_Iio.1 x.2.1) x.2.2⟩
  have h1 : ContractibleSpace (Iio (0 : ℝ)) := (convex_Iio 0).contractibleSpace nonempty_Iio
  have h2 : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace nonempty_Ioi
  have h := (isHomologyFinite_of_convex (convex_Iio 0)).union_of_isOpen isOpen_Iio isOpen_Ioi
    (isHomologyFinite_of_convex (convex_Ioi 0)) (isHomologyFinite_of_isEmpty.mono zero_le_one)
  rw [Iio_union_Ioi, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (Iio (0 : ℝ)),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (Ioi (0 : ℝ)),
    eulerCharacteristic_of_isEmpty (X := ↥(Iio (0 : ℝ) ∩ Ioi 0))] at h
  exact h

/-- A contractible factor does not change the Euler characteristic. -/
theorem eulerCharacteristic_prod_of_contractibleSpace {A Y : Type} [TopologicalSpace A]
    [ContractibleSpace A] [TopologicalSpace Y] {N : ℕ} (hY : IsHomologyFinite Y N) :
    IsHomologyFinite (A × Y) N ∧ eulerCharacteristic (A × Y) = eulerCharacteristic Y := by
  let e : ContinuousMap.HomotopyEquiv (A × Y) Y :=
    ((ContractibleSpace.hequiv_unit A).some.prodCongr (.refl Y)).trans
      (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv
  exact ⟨hY.of_homotopyEquiv e, eulerCharacteristic_eq_of_homotopyEquiv e⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

open Classical in
/-- Cutting a neck along its core changes the Euler characteristic by one over a hyperbolic boundary
node, and not at all over other nodes. -/
theorem eulerCharacteristic_compl_core {n : Sym2 u.carrier} (hn : n ∈ u.nodes) :
    IsHomologyFinite (u.neck n) 4 ∧ IsHomologyFinite ↥(u.core n)ᶜ 4 ∧
      eulerCharacteristic ↥(u.core n)ᶜ - eulerCharacteristic (u.neck n) =
        if ∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier then 1 else 0 := by
  set A : Set Circle := {ζ : Circle | (∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier) → 0 ≤ (ζ : ℂ).re}
  set B : Set ℝ := {t | n.IsDiag → 0 ≤ t}
  have hAB : u.neck n = A ×ˢ B := rfl
  let e : u.neck n ≃ₜ A × B := Homeomorph.Set.prod A B
  let e' : ↥(u.core n)ᶜ ≃ₜ A × ↥(B \ {0}) :=
    (SingularHomology.subspaceHomeomorph (T := A ×ˢ B) (W := A ×ˢ (B \ {0})) _
      (prod_mono_right sdiff_subset) fun x => ⟨fun h => ⟨x.2.1, x.2.2, h⟩, fun h => h.2.2⟩).trans
        (Homeomorph.Set.prod A (B \ {0}))
  rw [eulerCharacteristic_eq_of_homeomorph e, eulerCharacteristic_eq_of_homeomorph e']
  suffices IsHomologyFinite (A × B) 4 ∧ IsHomologyFinite (A × ↥(B \ {0})) 4 ∧
      eulerCharacteristic (A × ↥(B \ {0})) - eulerCharacteristic (A × B) =
        if ∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier then 1 else 0 from
    ⟨this.1.of_homeomorph e.symm, this.2.1.of_homeomorph e'.symm, this.2.2⟩
  split_ifs with h
  · have hA : ContractibleSpace A := by
      have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
        (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by norm_num))
      exact ((Homeomorph.setCongr (by simp [A, h])).trans halfCircleHomeomorph).contractibleSpace
    have hB : B = univ := by
      have : ¬ n.IsDiag := fun hd => by
        induction n with
        | _ p q =>
          obtain ⟨r, hr, hrb⟩ := h
          obtain rfl : p = q := hd
          obtain rfl : r = p := by simpa using hr
          exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨(u.isNodeSet r r hn).2.2.1 rfl, hrb⟩
      simp [B, this]
    have hu : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
    have h1 := eulerCharacteristic_prod_of_contractibleSpace (A := A)
      (isHomologyFinite_of_convex convex_univ)
    have h2 := eulerCharacteristic_prod_of_contractibleSpace (A := A)
      eulerCharacteristic_compl_zero.1
    rw [hB, ← compl_eq_univ_sdiff, h1.2, h2.2, eulerCharacteristic_compl_zero.2,
      BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (univ : Set ℝ)]
    exact ⟨h1.1.mono (by norm_num), h2.1.mono (by norm_num), by norm_num⟩
  · have hA : A = univ := by simp [A, h]
    let c : A ≃ₜ Circle := (Homeomorph.setCongr hA).trans (Homeomorph.Set.univ Circle)
    have key {Y : Set ℝ} (hY : IsHomologyFinite Y 2) :
        IsHomologyFinite (A × Y) 4 ∧ eulerCharacteristic (A × Y) = 0 := by
      have h0 := Manifold.eulerCharacteristic_circle_prod_eq_zero hY
      let f := c.prodCongr (Homeomorph.refl Y)
      exact ⟨h0.1.of_homeomorph f.symm, (eulerCharacteristic_eq_of_homeomorph f).trans h0.2⟩
    have hB : B = univ ∨ B = Ici 0 := by
      by_cases hd : n.IsDiag
      · exact Or.inr (by simp [B, hd, Ici])
      · exact Or.inl (by simp [B, hd])
    obtain ⟨h1, h2⟩ : IsHomologyFinite B 2 ∧ IsHomologyFinite ↥(B \ {0}) 2 := by
      rcases hB with hB | hB
      · rw [hB, ← compl_eq_univ_sdiff]
        exact ⟨(isHomologyFinite_of_convex convex_univ).mono one_le_two,
          eulerCharacteristic_compl_zero.1⟩
      · rw [hB, Ici_sdiff_left]
        exact ⟨(isHomologyFinite_of_convex (convex_Ici 0)).mono one_le_two,
          (isHomologyFinite_of_convex (convex_Ioi 0)).mono one_le_two⟩
    exact ⟨(key h1).1, (key h2).1, by rw [(key h1).2, (key h2).2, sub_zero]⟩

end SkeinsOnBranes.NodalMap
