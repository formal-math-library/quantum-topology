/-
The bilinear pairing on first homology of the polygon surface that counts crossings of loops, and
its uniqueness.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Crossings
import Canon.Lemmas.Surface.PolygonIntersection.Chords
import Canon.Lemmas.Surface.PolygonHomologyGeneration
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The crossing pairing of the polygon surface

The windings through the side pairs are linear on first homology, so their symplectic product is a
bilinear pairing of homology classes.  It counts the signed crossings of loops, and it is the only
one that does: chord loops generate, and two chord loops through different points cross
transversally.
-/

open Set Topology Complex Real CategoryTheory AlgebraicTopology
open Canon.Skein (Disc)

noncomputable section

namespace Surface.PolygonIntersection

variable {g : ℕ}

/-- The first integral homology of a space. -/
abbrev Homology (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The map induced on first homology. -/
def homologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Homology X →ₗ[ℤ] Homology Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom

/-- The class of the loop that runs once around the circle. -/
def circleClass : Homology Circle :=
  Hurewicz.loopClass (LinearEquiv.refl ℤ ℤ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ) (Circle.exp 0)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))))

/-- The class of a free loop. -/
def freeClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) : Homology X :=
  homologyMap γ circleClass

theorem homologyMap_freeClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (γ : C(Circle, X)) : homologyMap f (freeClass γ) = freeClass (f.comp γ) := by
  simp only [freeClass, homologyMap]
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem freeClass_eq_of_homotopic {X : Type} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (h : γ.Homotopic δ) : freeClass γ = freeClass δ :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{0} ℤ) (f := TopCat.ofHom γ) (g := TopCat.ofHom δ) h.some _ 1)) _

theorem freeClass_eq_loopClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    freeClass γ = Hurewicz.loopClass (LinearEquiv.refl ℤ ℤ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ)
      (γ (Circle.exp 0)) (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).map γ.continuous)))) :=
  Hurewicz.loopClass_map _ γ _ _

/-- The degree of a self-map of the circle is read by its class. -/
theorem circleHomologyOneEquiv_freeClass (h : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (LinearEquiv.refl ℤ ℤ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ)
      (freeClass h) = Circle.degree h := by
  obtain ⟨F, hF⟩ := Circle.exists_lift h
  have key := (Circle.fundamentalGroupEquiv_apply_eq_iff ((Circle.loop 0 1).map h.continuous)
    ⟨fun t => F (0 + ((1 : ℤ) : ℝ) * t * (2 * π)), by fun_prop⟩ (fun t => hF _)
    (Circle.degree h)).2 (by
      have h2 := Circle.lift_add_two_pi F.continuous hF 0
      simp only [ContinuousMap.coe_mk, Int.cast_one, one_mul, Set.Icc.coe_one, Set.Icc.coe_zero,
        zero_mul, zero_add] at h2 ⊢
      exact h2)
  rw [freeClass_eq_loopClass, Hurewicz.circleHomologyOneEquiv_loopClass, key]
  rfl

/-- The winding through a side pair, on first homology. -/
def windingHom (g k : ℕ) : Homology (Space g) →+ ℤ :=
  ((Hurewicz.circleHomologyOneEquiv
    (LinearEquiv.refl ℤ ℤ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ)).toLinearMap.comp
      (homologyMap (collapse g k))).toAddMonoidHom

theorem windingHom_freeClass (γ : C(Circle, Space g)) (k : ℕ) :
    windingHom g k (freeClass γ) = winding γ k := by
  show Hurewicz.circleHomologyOneEquiv _ (homologyMap (collapse g k) (freeClass γ)) = _
  rw [homologyMap_freeClass, circleHomologyOneEquiv_freeClass]
  rfl

/-- The symplectic product of the windings of two homology classes. -/
def pairing (g : ℕ) : Homology (Space g) →+ Homology (Space g) →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => symplectic g (fun k => windingHom g k x) (fun k => windingHom g k y))
      fun y y' => by
        simp only [map_add]
        rw [symplectic, symplectic, symplectic, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring)
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add]
      exact symplectic_add_left g _ _ _

/-- The pairing is antisymmetric. -/
theorem pairing_swap (x y : Homology (Space g)) : pairing g y x = -pairing g x y := by
  simp only [pairing, AddMonoidHom.mk'_apply]
  exact symplectic_swap g _ _

theorem pairing_freeClass (α β : C(Circle, Space g)) :
    pairing g (freeClass α) (freeClass β) = symplectic g (winding α) (winding β) :=
  congrArg₂ (symplectic g) (funext fun k => windingHom_freeClass α k)
    (funext fun k => windingHom_freeClass β k)

/-- **The pairing counts crossings.** -/
theorem pairing_eq_finsum {α β : C(Circle, Space g)} {v w : Circle → ℂ}
    (h : ∀ s t, α s = β t →
      CellVelocity α s (v s) ∧ CellVelocity β t (w t) ∧ det (v s) (w t) ≠ 0)
    (hfin : {p : Circle × Circle | α p.1 = β p.2}.Finite) :
    pairing g (freeClass α) (freeClass β) =
      ∑ᶠ p ∈ {p : Circle × Circle | α p.1 = β p.2}, (SignType.sign (det (v p.1) (w p.2)) : ℤ) := by
  rw [pairing_freeClass, finsum_sign_eq_symplectic_winding (fun s t e => ?_) hfin]
  obtain ⟨h1, h2, h3⟩ := h s t e
  exact ⟨h1.hasDerivAt.1, h1.hasDerivAt.2, h2.hasDerivAt.2, h3⟩

instance (g : ℕ) : PathConnectedSpace (Space g) :=
  have : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  Function.Surjective.pathConnectedSpace Quotient.mk_surjective continuous_quotient_mk'

/-- A homomorphism on first homology is zero if it kills the middle chord loops. -/
theorem hom_eq_zero_of_chord {A : Type} [AddCommGroup A] {f : Homology (Space g) →+ A}
    (h : ∀ k, k % 4 < 2 → k + 3 ≤ 4 * g → f (freeClass (chord g k (1 / 2))) = 0) : f = 0 := by
  let φ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  let x₀ : Space g := Quotient.mk _ (Canon.Skein.toDisc 0)
  let base : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  let c : ∀ {a b : Space g}, Path a b → A := fun {a b} γ =>
    f (Hurewicz.loopClass φ x₀ (Additive.ofMul (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk (base a)).trans
        ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (base b)).symm)))))
  have htrans : ∀ {a b d : Space g} (γ : Path a b) (δ : Path b d),
      c (γ.trans δ) = c γ + c δ := by
    intro a b d γ δ
    simp only [c]
    rw [add_comm, ← map_add, ← map_add, ← ofMul_mul]
    refine congrArg (fun q => f (Hurewicz.loopClass φ x₀ (Additive.ofMul q))) ?_
    have key : (Path.Homotopic.Quotient.mk (base a)).trans
        ((Path.Homotopic.Quotient.mk (γ.trans δ)).trans (Path.Homotopic.Quotient.mk (base d)).symm) =
        ((Path.Homotopic.Quotient.mk (base a)).trans
          ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (base b)).symm)).trans
          ((Path.Homotopic.Quotient.mk (base b)).trans
            ((Path.Homotopic.Quotient.mk δ).trans (Path.Homotopic.Quotient.mk (base d)).symm)) := by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (base b)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact key
  have hhom : ∀ {a b : Space g} {γ δ : Path a b}, γ.Homotopic δ → c γ = c δ := by
    intro a b γ δ e
    simp only [c, Path.Homotopic.Quotient.eq.2 e]
  have hloop : ∀ {x : Space g} (γ : Path x x),
      c γ = f (Hurewicz.loopClass φ x (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk γ)))) := by
    intro x γ
    simp only [c]
    rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath φ (base x).symm]
    refine congrArg (fun q => f (Hurewicz.loopClass φ x₀ (Additive.ofMul q))) ?_
    have key : (Path.Homotopic.Quotient.mk (base x)).trans
        ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (base x)).symm) =
        (Path.Homotopic.Quotient.mk (base x).symm).symm.trans
          ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (base x).symm)) := by
      rw [← Path.Homotopic.Quotient.mk_symm (base x).symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_symm]
    exact key
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective φ x₀ z
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  refine (hloop γ).symm.trans ?_
  refine Surface.polygonModel_loop_eq_zero g (c := c) htrans hhom (fun k hk hk2 x δ hδ => ?_) γ
  have hk' : k + 3 ≤ 4 * g := by omega
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt : ∀ t : unitInterval, δ t = chord g k (1 / 2) (Circle.loop 0 1 t) := by
    intro t
    show δ t = chord g k (1 / 2) (Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * π)))
    rw [chord_exp hk2 hk' hr, chordMap,
      show (0 + ((1 : ℤ) : ℝ) * t * (2 * π)) / (2 * π) = (t : ℝ) by push_cast; field_simp; ring]
    obtain ⟨w, hw, hδw⟩ := hδ t
    rcases t.2.2.lt_or_eq with ht | ht
    · rw [hδw, Int.fract_eq_self.2 ⟨t.2.1, ht⟩]
      refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      rw [toDisc_chordPoint g k _ t.2, hw, AffineMap.lineMap_apply_module', Complex.real_smul]
      simp only [chordPoint, sidePoint]
      rw [show (k : ℝ) + 3 - 1 / 2 = k + 2 + 1 / 2 by ring]
      ring
    · obtain ⟨w₀, hw₀, hδ₀⟩ := hδ 0
      have e1 : δ t = δ 0 := by
        rw [show t = 1 from Subtype.ext ht, δ.target, δ.source]
      rw [e1, hδ₀, ht, Int.fract_one]
      refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      rw [toDisc_chordPoint g k _ (left_mem_Icc.2 zero_le_one), hw₀]
      simp [chordPoint, sidePoint, AffineMap.lineMap_apply_module']
  obtain rfl : x = chord g k (1 / 2) (Circle.exp 0) := by
    have := hpt 0
    rwa [δ.source, (Circle.loop 0 1).source] at this
  rw [hloop, show δ = (Circle.loop 0 1).map (chord g k (1 / 2)).continuous from
    Path.ext (funext hpt), ← freeClass_eq_loopClass]
  exact h k hk2 hk'

/-- **The crossing pairing is unique.** -/
theorem pairing_unique {B : Homology (Space g) →+ Homology (Space g) →+ ℤ}
    (hB : ∀ (α β : C(Circle, Space g)) (v w : Circle → ℂ),
      (∀ s t, α s = β t → CellVelocity α s (v s) ∧ CellVelocity β t (w t) ∧ det (v s) (w t) ≠ 0) →
      {p : Circle × Circle | α p.1 = β p.2}.Finite →
      B (freeClass α) (freeClass β) =
        ∑ᶠ p ∈ {p : Circle × Circle | α p.1 = β p.2},
          (SignType.sign (det (v p.1) (w p.2)) : ℤ)) :
    B = pairing g := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine sub_eq_zero.1 (AddMonoidHom.ext fun x => hom_eq_zero_of_chord fun l hl hl' => ?_)
  rw [freeClass_eq_of_homotopic (homotopic_chord hl hl' h2 h3)]
  refine DFunLike.congr_fun (hom_eq_zero_of_chord
    (f := (B - pairing g).flip (freeClass (chord g l (1 / 3)))) fun k hk hk' => ?_) x
  obtain ⟨hX, hsub⟩ := chord_crossing hk hk' hl hl' h2 h3 (by norm_num) (by norm_num)
  have hfin := hsub.finite
  show (B - pairing g) (freeClass (chord g k (1 / 2))) (freeClass (chord g l (1 / 3))) = 0
  rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    hB _ _ (fun _ => chordVelocity g k (1 / 2)) (fun _ => chordVelocity g l (1 / 3)) hX hfin,
    pairing_eq_finsum (v := fun _ => chordVelocity g k (1 / 2))
      (w := fun _ => chordVelocity g l (1 / 3)) hX hfin, sub_self]

/-- Pairing with the chord loop of a side pair reads the winding through that side pair. -/
theorem pairing_chord {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (x : Homology (Space g)) :
    pairing g x (freeClass (chord g k r)) = windingHom g k x := by
  simp only [pairing, AddMonoidHom.mk'_apply]
  rw [symplectic, Finset.sum_eq_single (k / 4)]
  · rw [windingHom_freeClass, windingHom_freeClass,
      winding_chord hk hk' (by omega) (by omega) hr, winding_chord hk hk' (by omega) (by omega) hr]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1) with h | h
    · rw [show 4 * (k / 4) = k by omega, sideJump, sideJump]
      simp [h]
    · rw [show 4 * (k / 4) + 1 = k by omega, sideJump, sideJump]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      simp
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [windingHom_freeClass, windingHom_freeClass,
      winding_chord hk hk' (by omega) (by omega) hr, winding_chord hk hk' (by omega) (by omega) hr,
      sideJump, sideJump, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega : k / 4 < g)) h

/-- **The pairing is nondegenerate.** -/
theorem pairing_injective (g : ℕ) : Function.Injective (pairing g) := by
  let F : Homology (Space g) →+ Homology (Space g) := ∑ j ∈ Finset.range g,
    ((zmultiplesHom _ (freeClass (chord g (4 * j) (1 / 2)))).comp (windingHom g (4 * j + 1)) -
      (zmultiplesHom _ (freeClass (chord g (4 * j + 1) (1 / 2)))).comp (windingHom g (4 * j)))
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF : AddMonoidHom.id _ - F = 0 := hom_eq_zero_of_chord fun k hk hk' => by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero, AddMonoidHom.finsetSum_apply,
      Finset.sum_eq_single (k / 4)]
    · simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply,
        windingHom_freeClass]
      rw [winding_chord hk hk' (by omega) (by omega) h2, winding_chord hk hk' (by omega) (by omega) h2]
      rcases (by omega : k % 4 = 0 ∨ k % 4 = 1) with h | h
      · rw [show 4 * (k / 4) = k by omega, sideJump, sideJump]
        simp [h]
      · rw [show 4 * (k / 4) + 1 = k by omega, sideJump, sideJump]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        simp
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply,
        windingHom_freeClass]
      rw [winding_chord hk hk' (by omega) (by omega) h2, winding_chord hk hk' (by omega) (by omega) h2,
        sideJump, sideJump, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp
    · intro h
      exact absurd (Finset.mem_range.2 (by omega : k / 4 < g)) h
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hw : ∀ k, k % 4 < 2 → k + 3 ≤ 4 * g → windingHom g k x = 0 := fun k hk hk' => by
    rw [← pairing_chord hk hk' h2 x, hx, AddMonoidHom.zero_apply]
  have := DFunLike.congr_fun hF x
  rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
  rw [this, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp [hw (4 * j) (by omega) (by omega), hw (4 * j + 1) (by omega) (by omega)]

end Surface.PolygonIntersection
