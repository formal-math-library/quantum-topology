/-
Maps from a punctured ball to a punctured space up to homotopy.
-/
import Canon.Lemmas.LocalDegree.HopfDegree
import Canon.Lemmas.LocalDegree.LowDimension
import Canon.Lemmas.LocalDegree.PuncturedBallHomology

/-!
# Maps from a punctured ball to a punctured space up to homotopy

Let `E` be a real normed space of finite dimension at least two.  A punctured ball of `E` and the
complement of the origin of `E` are homotopy equivalent to the unit sphere of a Euclidean space.
So, by the Hopf degree theorem, maps from the punctured ball to the complement of the origin are
homotopic when they agree on homology.  It follows, in every finite dimension, that a map `g` from
`E` to `E` preserves orientation at `x` if it acts on the local homology at `x` as the translation
that carries `x` to `g x`.

## Main results

* `ComparisonTheorems.LocalDegree.nonempty_homotopyEquiv_sphere`,
  `ComparisonTheorems.LocalDegree.nonempty_homotopyEquiv_ball_diff_sphere`: the two homotopy
  equivalences.
* `ComparisonTheorems.LocalDegree.homotopic_of_homologyMap_eq`: maps from the punctured ball to the
  complement of the origin.
* `ComparisonTheorems.LocalDegree.isOrientationPreservingAt_of_map_eq`: the criterion for a map to
  preserve orientation.
-/

open CategoryTheory AlgebraicTopology Metric Set Module

namespace ComparisonTheorems.LocalDegree

universe u

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A punctured ball of a normed space is homeomorphic to the space without the origin. -/
theorem nonempty_homeomorph_ball_diff (x : E) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (↥(ball x ε \ {x}) ≃ₜ {z : E // z ≠ 0}) := by
  let e := OpenPartialHomeomorph.univBall (E := E) x ε
  have hs : ∀ z, z ∈ e.source := fun z => by
    rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ z
  have ht : e.target = ball x ε := OpenPartialHomeomorph.univBall_target x hε
  have hy : ∀ y : ↥(ball x ε \ {x}), (y : E) ∈ e.target := fun y => by
    rw [ht]; exact y.2.1
  have h0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x ε
  have hsx : e.symm x = 0 := OpenPartialHomeomorph.univBall_symm_apply_center x ε
  refine ⟨⟨⟨fun y => ⟨e.symm y, fun h => y.2.2 ?_⟩, fun z => ⟨e z, ?_, fun h => z.2 ?_⟩,
    fun y => Subtype.ext ?_, fun z => Subtype.ext ?_⟩, ?_, ?_⟩⟩
  · have := e.right_inv (hy y)
    rw [h, h0] at this
    exact this.symm
  · exact ht ▸ e.map_source (hs z)
  · have := e.left_inv (hs z)
    rw [mem_singleton_iff.1 h, hsx] at this
    exact this.symm
  · exact e.right_inv (hy y)
  · exact e.left_inv (hs z)
  · exact (e.symm.continuousOn.comp_continuous continuous_subtype_val hy).subtype_mk _
  · exact (e.continuousOn.comp_continuous continuous_subtype_val fun z => hs z).subtype_mk _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complement of the origin of a normed space is homotopy equivalent to the unit sphere of
each linearly homeomorphic normed space. -/
theorem nonempty_homotopyEquiv_sphere (L : E ≃L[ℝ] F) :
    Nonempty (ContinuousMap.HomotopyEquiv {z : E // z ≠ 0} (sphere (0 : F) 1)) := by
  obtain ⟨c⟩ := nonempty_homotopyEquiv_compl_zero_sphere (F := F)
  have e : {z : E // z ≠ 0} ≃ₜ ↥({0}ᶜ : Set F) :=
    L.toHomeomorph.subtype fun z => (L.map_ne_zero_iff (x := z)).symm
  exact ⟨e.toHomotopyEquiv.trans c⟩

/-- A punctured ball of a normed space is homotopy equivalent to the unit sphere of each linearly
homeomorphic normed space. -/
theorem nonempty_homotopyEquiv_ball_diff_sphere (L : E ≃L[ℝ] F) (x : E) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(ball x ε \ {x}) (sphere (0 : F) 1)) := by
  obtain ⟨c⟩ := nonempty_homotopyEquiv_sphere L
  obtain ⟨e⟩ := nonempty_homeomorph_ball_diff x hε
  exact ⟨e.toHomotopyEquiv.trans c⟩

end Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- Let `E` be a real normed space of dimension `d + 2`.  Two maps from a punctured ball of `E` to
`E` without the origin are homotopic if they induce the same map on integral homology in degree
`d + 1`. -/
theorem homotopic_of_homologyMap_eq (hE : finrank ℝ E = d + 2) {x : E} {ε : ℝ} (hε : 0 < ε)
    {φ ψ : C(↥(ball x ε \ {x}), {z : E // z ≠ 0})}
    (h : HomologicalComplex.homologyMap (singularChainMap ℤ φ) (d + 1) =
      HomologicalComplex.homologyMap (singularChainMap ℤ ψ) (d + 1)) : φ.Homotopic ψ := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  obtain ⟨a⟩ := nonempty_homotopyEquiv_ball_diff_sphere L x hε
  obtain ⟨b⟩ := nonempty_homotopyEquiv_sphere L
  exact homotopic_of_homology_map_eq (M := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv a b h

/-- **The homotopy from the homology.**  Let `g` be a map of a finite-dimensional real normed space
to itself that is continuous on an open neighbourhood `W` of `x` and takes the value `g x` there
only at `x`.  If `g` induces the same map of `H_n(W, W ∖ x)` to `H_n(E, E ∖ g x)`, where `n` is the
dimension, as the translation by `g x - x`, then `g` preserves orientation at `x`. -/
theorem isOrientationPreservingAt_of_map_eq {g : E → E} {W : Set E} (hW : IsOpen W) {x : W}
    {f t : C(W, E)} (hfg : ∀ y, f y = g y) (ht : ∀ y : W, t y = y + (g x - x))
    (hf : MapsTo f {x}ᶜ {g x}ᶜ) (htx : MapsTo t {x}ᶜ {g x}ᶜ)
    (h : relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf
        (finrank ℝ E) =
      relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) htx
        (finrank ℝ E)) :
    IsOrientationPreservingAt g x := by
  obtain h0 | h1 | ⟨d, hd⟩ : finrank ℝ E = 0 ∨ finrank ℝ E = 1 ∨ ∃ d, finrank ℝ E = d + 2 := by
    rcases finrank ℝ E with _ | _ | d
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨d, rfl⟩)]
  · have := finrank_zero_iff.1 h0
    exact isOrientationPreservingAt_of_subsingleton g x
  · rw [h1] at h
    exact isOrientationPreservingAt_of_map_eq_of_finrank_eq_one h1 hW hfg ht hf htx h
  · rw [hd] at h
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x x.2
    have hgc : ContinuousOn g W :=
      continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hfg)
    have hne : ∀ y : ↥(ball (x : E) ε \ {(x : E)}), g y - g x ≠ 0 := fun y =>
      sub_ne_zero.2 (hfg ⟨y, hεW y.2.1⟩ ▸ hf fun h => y.2.2 (congrArg Subtype.val h))
    let φ : C(↥(ball (x : E) ε \ {(x : E)}), {z : E // z ≠ 0}) := ⟨fun y => ⟨g y - g x, hne y⟩,
      ((hgc.comp_continuous continuous_subtype_val fun y => hεW y.2.1).sub
        continuous_const).subtype_mk _⟩
    let ψ : C(↥(ball (x : E) ε \ {(x : E)}), {z : E // z ≠ 0}) :=
      ⟨fun y => ⟨y - x, sub_ne_zero.2 y.2.2⟩, by fun_prop⟩
    refine ⟨hgc.continuousAt (hW.mem_nhds x.2), ε, hε, φ, ψ, fun _ => rfl, fun _ => rfl,
      homotopic_of_homologyMap_eq hd hε ?_⟩
    have hφ : ∀ y, (φ y : E) = f ⟨y, hεW y.2.1⟩ - g x := fun y => by rw [hfg]; rfl
    have hq : f x = g x := hfg x
    generalize g x = q at ht hf htx h hφ hq
    subst hq
    exact homologyMap_sub_eq_of_map_eq ℤ hf htx ht d.succ_ne_zero h hε hεW hφ fun _ => rfl

end ComparisonTheorems.LocalDegree
