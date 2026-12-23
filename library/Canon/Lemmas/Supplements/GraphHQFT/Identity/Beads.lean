/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Posts
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Bead
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Collar

/-!
# Coupons at the marked points of a surface

The arcs of a coloured `G`-graph that end on a coloured surface run there in a collar.  A coupon is
inserted in each of these arcs, three times as broad as the arc, in the middle of the collar.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.beadBox`: the box of such a coupon.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Beaded`: the graph with coupons at some marked
  points.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Beaded.cons`: one more coupon.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT Manifold
open FurtherTheorems.GraphHQFT (inward inward_inward inward_mem inward_level contDiff_inward IsEnd
  isEnd_incl₀ isEnd_incl₁ lift)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace MarkedSurface

variable {M : MarkedSurface X x}

/-- A square that is three times as large. -/
theorem tile_three (a : M.marks) (r s z : ℝ) :
    tile a (3 * r) (s, z / 3) = tile a r (3 * s - 1, z) := by
  refine congrArg (fun v => (extChartAt (𝓡 2) (a : M.M)).symm (extChartAt (𝓡 2) (a : M.M) a + v)) ?_
  simp only [place_apply, Prod.mk_sub_mk, smul_smul]
  ring_nf

/-- The place across the square of a marked point of a point of the coupon there. -/
def across (a : M.marks) (s : ℝ) : ℝ :=
  3 * turned (M.sign a) s - 1

/-- The broad squares around different marked points are disjoint. -/
theorem eq_of_tile_eq {r : M.marks → ℝ} (hr : M.AreSizes fun a => 3 * r a) {a b : M.marks}
    {s z s' z' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 2) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (h : tile a (r a) (s, z) = tile b (r b) (s', z')) : a = b := by
  have key : ∀ (a : M.marks) {s z : ℝ}, s ∈ Icc (-1 : ℝ) 2 → z ∈ Icc (-1 : ℝ) 1 →
      tile a (r a) (s, z) ∈ tile a (3 * r a) '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun a s z hs hz => by
    refine ⟨((s + 1) / 3, z / 3), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hz.1],
      by linarith [hz.2]⟩, (tile_three a (r a) _ _).trans ?_⟩
    ring_nf
  by_contra hab
  exact (hr.2 a b hab).ne_of_mem (key a hs hz) (key b hs' hz') h

theorem across_mem (a : M.marks) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    across a s ∈ Icc (-1 : ℝ) 2 := by
  have h := turned_mem (ε := M.sign a) hs
  exact ⟨by unfold across; linarith [h.1], by unfold across; linarith [h.2]⟩

end MarkedSurface

namespace ColouredSurface.EndIso

open MarkedSurface (across across_mem eq_of_tile_eq)

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)

theorem isEnd : IsEnd P.space M.toPointedClosedManifold o f.toFun := by
  cases o
  exacts [isEnd_incl₀.comp f.toDiffeomorph f.isPreserving,
    isEnd_incl₁.comp f.toDiffeomorph f.isPreserving]

namespace Collar

variable {f} {T : M.marks → ℝ × ℝ → M.M} (c : f.Collar T)

/-- **The cylinder in a collar**, whose heights are stretched. -/
theorem exists_cylinder {b : ℝ} (hb : 0 < b) : ∃ j : M.bare.cylinderCobordism.W → P.space.W,
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j ∧ Function.Injective j ∧
      M.bare.cylinderCobordism.orientation.IsPreserving P.space.orientation j ∧
        ∀ t m, j (M.bare.slice t m) = c.map (halfLineMk (b * inward o t), m) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => b * t := by fun_prop
  have hd : ∀ t, 0 < deriv (fun t : ℝ => b * t) t := fun t => by
    rwa [deriv_const_mul_id' b]
  have h0 : (fun t : ℝ => b * t) 0 = 0 := mul_zero b
  have hm : StrictMono fun t : ℝ => b * t := strictMono_of_deriv_pos hd
  obtain ⟨j, h₁, h₂, h₃, h₄⟩ := IsEnd.exists_cylinder_map (L := M.bare) f.isEnd
    (c := c.map ∘ Prod.map (halfLineMap fun t => b * t) id)
    (fun q => (isLocalDiffeomorph_prodMap_halfLineMap hs hd h0 q).comp _ _ (c.isLocalDiffeomorph _))
    (c.injective.comp ((injective_halfLineMap hm h0).prodMap Function.injective_id)) fun m => by
      show c.map (halfLineMap _ (halfLineMk 0), m) = f.toFun m
      rw [halfLineMap_mk _ le_rfl]
      exact (congrArg (fun t => c.map (halfLineMk t, m)) h0).trans (c.map_zero m)
  refine ⟨j, h₁, h₂, h₃, fun t m => (h₄ t m).trans ?_⟩
  show c.map (halfLineMap _ (halfLineMk (inward o t)), m) = _
  rw [halfLineMap_mk _ (inward_mem t.2).1]

end Collar

variable {f} {r : M.marks → ℝ} (hr : M.AreSizes fun a => 3 * r a)
  (c : f.Collar fun a => M.tile a (r a))

include hr in
/-- **The coupon at a marked point** is a thick box in the collar, above the square that is three
times as broad. -/
theorem exists_bead (a : M.marks) : ∃ D : ℝ × ℝ × ℝ → P.space.W, IsThick P.space ∅ D ∧
    ∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Icc (-1 : ℝ) 2 → D p =
      c.map (halfLineMk (3 / 4 + inward o p.2.1 / 2), M.tile a (r a) (across a p.1, p.2.2)) := by
  obtain ⟨j, hj, hji, hjp, hjs⟩ := c.exists_cylinder two_pos
  have hi : Function.Injective (turned (M.sign a)) :=
    Function.LeftInverse.injective (turned_turned _)
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (turned (M.sign a) p.1, turned (M.sign a) (3 / 8 + p.2.1 / 4), p.2.2 / 3)
  let v : ℝ := speed (M.sign a)
  have hv : v * v = 1 := by
    show speed _ * speed _ = 1
    cases M.sign a <;> norm_num [speed]
  have ht : ∀ t, HasDerivAt (turned (M.sign a)) v t := fun t => by
    show HasDerivAt (turned (M.sign a)) (speed (M.sign a)) t
    cases M.sign a
    exacts [(hasDerivAt_id t).const_sub 1, hasDerivAt_id t]
  have hA' : ∀ p, HasFDerivAt A ((v • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((v / 4) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((1 / 3 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      p := fun p => by
    have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 3 / 8 + p.2.1 / 4) ((1 / 4 : ℝ) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
      simpa [div_eq_inv_mul] using ((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_mul
        (1 / 4 : ℝ)).const_add (3 / 8 : ℝ)
    have h' : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2 / 3) ((1 / 3 : ℝ) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul (1 / 3 : ℝ)
    refine ((ht _).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      ((((ht _).comp_hasFDerivAt p h).congr_fderiv ?_).prodMk h')
    rw [smul_smul, mul_one_div]
  have hA : ContDiff ℝ ∞ A := by
    have h : ContDiff ℝ ∞ (turned (M.sign a)) := by
      cases M.sign a
      exacts [contDiff_const.sub contDiff_id, contDiff_id]
    exact (h.comp contDiff_fst).prodMk ((h.comp (by fun_prop)).prodMk (by fun_prop))
  have hAi : Function.Injective A := fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    have h₃ : p.2.2 / 3 = q.2.2 / 3 := h₃
    exact Prod.ext (hi h₁) (Prod.ext (by linarith [hi h₂]) (by linarith))
  have hAd : ∀ p, 0 < (fderiv ℝ A p).det := fun p => by
    rw [(hA' p).fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, spaceCoord]
    nlinarith
  have hAb : MapsTo A box box := fun p hp => by
    have h₁ := hp.2.1
    have h₂ := hp.2.2
    exact ⟨turned_mem hp.1, turned_mem ⟨by linarith [h₁.1], by linarith [h₁.2]⟩,
      ⟨by show -1 ≤ p.2.2 / 3; linarith [h₂.1], by show p.2.2 / 3 ≤ 1; linarith [h₂.2]⟩⟩
  have hAt : ∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Icc (-1 : ℝ) 2 → 3 / 8 + p.2.1 / 4 ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hAo : ∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Icc (-1 : ℝ) 2 → (A p).2.1 ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h₀, h₁⟩ := hAt p hp
    show turned (M.sign a) _ ∈ _
    cases M.sign a
    exacts [⟨sub_pos.2 h₁, sub_lt_self _ h₀⟩, ⟨h₀, h₁⟩]
  have h := ((MarkedSurface.isThick_tile (hr.1 a)).comp_of_det_pos hA hAi hAd hAb (F' := ∅)
    (V := {p | p.2.1 ∈ Ioo (-1 : ℝ) 2}) (isOpen_Ioo.preimage (by fun_prop))
      (fun p hp => ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩) fun p hp => by
        obtain ⟨h₀, h₁⟩ := hAo p (Ioo_subset_Icc_self hp.1)
        refine ⟨mem_within_univ.2 ⟨h₀.le, h₁.le⟩, iff_of_false ?_ fun ⟨_, h, _⟩ => h⟩
        rintro ⟨e, -, he⟩
        cases e
        exacts [h₀.ne' he, h₁.ne he]).comp isOpen_univ hj.contMDiffOn (fun w _ =>
          (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 hjp w) hji.injOn
      fun _ _ => trivial
  refine ⟨_, h, fun p hp => ?_⟩
  have e : boxOver M.bare (M.sign a) (M.tile a (3 * r a)) (A p) =
      M.bare.slice ⟨3 / 8 + p.2.1 / 4, Ioo_subset_Icc_self (hAt p hp)⟩
        (M.tile a (r a) (across a p.1, p.2.2)) := by
    refine (boxOver_eq_slice_iff (Ioo_subset_Icc_self (hAo p hp))).2 ⟨turned_turned _ _, ?_⟩
    exact MarkedSurface.tile_three a (r a) _ _
  refine (congrArg j e).trans ((hjs _ _).trans (congrArg (fun t => c.map (halfLineMk t, _)) ?_))
  cases o <;> simp only [inward, cond_false, cond_true] <;> ring

/-- The box of the coupon at a marked point. -/
def beadBox (a : M.marks) : ℝ × ℝ × ℝ → P.space.W :=
  (exists_bead hr c a).choose

theorem isThick_beadBox (a : M.marks) : IsThick P.space ∅ (beadBox hr c a) :=
  (exists_bead hr c a).choose_spec.1

theorem beadBox_apply (a : M.marks) {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (-1 : ℝ) 2) :
    beadBox hr c a p =
      c.map (halfLineMk (3 / 4 + inward o p.2.1 / 2), M.tile a (r a) (across a p.1, p.2.2)) :=
  (exists_bead hr c a).choose_spec.2 p hp

theorem exists_stubHeight : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧
    (∀ t ≤ 1 / 2, κ t = 1 * t + 0) ∧ ∀ t ≥ 9 / 10, κ t = 3 / 2 * t + -(3 / 4) :=
  SmoothReparam.exists_contDiff_deriv_pos_eq_affine (by norm_num) one_pos (by norm_num)
    (by norm_num)

/-- The heights in the collar of the arc that is left between the boundary and a coupon. -/
def stubHeight : ℝ → ℝ :=
  exists_stubHeight.choose

theorem contDiff_stubHeight : ContDiff ℝ ∞ stubHeight :=
  exists_stubHeight.choose_spec.1

theorem deriv_stubHeight_pos : ∀ t, 0 < deriv stubHeight t :=
  exists_stubHeight.choose_spec.2.1

theorem strictMono_stubHeight : StrictMono stubHeight :=
  strictMono_of_deriv_pos deriv_stubHeight_pos

theorem stubHeight_of_le {t : ℝ} (ht : t ≤ 1 / 2) : stubHeight t = t := by
  rw [stubHeight, exists_stubHeight.choose_spec.2.2.1 t ht, one_mul, add_zero]

theorem stubHeight_of_ge {t : ℝ} (ht : 9 / 10 ≤ t) : stubHeight t = 3 / 2 * t - 3 / 4 :=
  exists_stubHeight.choose_spec.2.2.2 t ht

theorem stubHeight_one : stubHeight 1 = 3 / 4 := by
  rw [stubHeight_of_ge (by norm_num)]
  norm_num

namespace Collar

variable {T : M.marks → ℝ × ℝ → M.M} (c : f.Collar T)

theorem strictMono_height : StrictMono c.height :=
  strictMono_of_deriv_pos c.deriv_height_pos

theorem exists_coreHeight : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧
    (∀ t ≥ 1 / 2, τ t = t) ∧ ∃ δ > 0, ∀ t ≤ δ, τ t = c.height (5 / 4 + 3 / 2 * t) := by
  have h₂ := c.height_lt 2
  have h₀ : 0 < c.height 2 := c.height_zero.symm.trans_lt (c.strictMono_height two_pos)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 5 / 4 + 3 / 2 * t) (3 / 2) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add (5 / 4)
  obtain ⟨τ, hτ, hd, h, h'⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := (c.height 2 + 1 / 2) / 2) (b := 1 / 2) (by linarith)
    (f₀ := fun t => c.height (5 / 4 + 3 / 2 * t)) (f₁ := id) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (c.contDiff_height.comp (by fun_prop)).contDiffOn
    contDiff_id.contDiffOn (fun t _ => by
      exact (mul_pos (c.deriv_height_pos _) (by norm_num)).trans_eq
        ((c.contDiff_height.differentiable (by simp) _).hasDerivAt.comp t (hl t)).deriv.symm)
    (fun t _ => by simp) fun t ht => by
        have h := c.strictMono_height.monotone (show 5 / 4 + 3 / 2 * t ≤ 2 by linarith [ht.2])
        show c.height _ ≤ t
        linarith [ht.1]
  exact ⟨τ, hτ, hd, h', _, by linarith, h⟩

/-- The heights of the arc beyond a coupon. -/
def coreHeight : ℝ → ℝ :=
  c.exists_coreHeight.choose

theorem contDiff_coreHeight : ContDiff ℝ ∞ c.coreHeight :=
  c.exists_coreHeight.choose_spec.1

theorem deriv_coreHeight_pos : ∀ t, 0 < deriv c.coreHeight t :=
  c.exists_coreHeight.choose_spec.2.1

theorem strictMono_coreHeight : StrictMono c.coreHeight :=
  strictMono_of_deriv_pos c.deriv_coreHeight_pos

theorem coreHeight_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : c.coreHeight t = t :=
  c.exists_coreHeight.choose_spec.2.2.1 t ht

theorem exists_coreHeight_eq : ∃ δ > 0, ∀ t ≤ δ, c.coreHeight t = c.height (5 / 4 + 3 / 2 * t) :=
  c.exists_coreHeight.choose_spec.2.2.2

theorem coreHeight_zero : c.coreHeight 0 = c.height (5 / 4) := by
  obtain ⟨δ, hδ, h⟩ := c.exists_coreHeight_eq
  rw [h 0 hδ.le, mul_zero, add_zero]

theorem coreHeight_lt {t : ℝ} (ht : t < 1 / 2) : c.coreHeight t < 1 / 2 :=
  (c.strictMono_coreHeight ht).trans_eq (c.coreHeight_of_ge le_rfl)

end Collar

/-- The point of an arc at a given height in the collar. -/
theorem map_tile (a : M.marks) {s z t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) : c.map (halfLineMk t, M.tile a (r a) (s, z)) =
      P.graph.arc (f.tip a).1 (s, inward (f.tip a).2 (c.height t), z) := by
  rw [c.map_square a (s, z) ⟨hs, hz⟩, halfLineCoord_mk_of_nonneg ht]

theorem joint_near (e o : Bool) (s t z : ℝ) :
    3 / 4 + inward o (joint 1 0 (!e) o s t z).2.1 / 2 =
        3 / 2 * inward e (level (!e) + t) - 3 / 4 ∧
      3 * turned (e == o) (joint 1 0 (!e) o s t z).1 - 1 = s ∧
        (joint 1 0 (!e) o s t z).2.2 = z := by
  cases e <;> cases o <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [joint, portPlace, inward, level, turned] <;> ring

theorem joint_far (e o : Bool) (s t z : ℝ) :
    3 / 4 + inward o (joint 1 0 e (!o) s t z).2.1 / 2 =
        5 / 4 + 3 / 2 * inward e (level e + t) ∧
      3 * turned (e == o) (joint 1 0 e (!o) s t z).1 - 1 = s ∧
        (joint 1 0 e (!o) s t z).2.2 = z := by
  cases e <;> cases o <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [joint, portPlace, inward, level, turned] <;> ring

/-- **A coupon can be inserted at a marked point**, if the arc there is still free and its other
coupons and arcs are not in the way. -/
def bead {Γ : RibbonGraph P.space} (a : M.marks) {b : Fin Γ.arcs}
    (hb : ∀ d top, (b, (f.tip a).2) ∉ Γ.legs d top)
    (harc : ∀ s t z, inward (f.tip a).2 t ≤ 1 / 2 →
      Γ.arc b (s, t, z) = P.graph.arc (f.tip a).1 (s, t, z))
    (hd : ∀ d, Disjoint (beadBox hr c a '' box) (Γ.coupon d '' box))
    (he : ∀ b', ∀ p ∈ box, ∀ q ∈ box, Γ.arc b' p = beadBox hr c a q → b' = b ∧
      inward (f.tip a).2 p.2.1 ∈ Icc (c.height (3 / 4)) (c.height (5 / 4))) :
    Γ.Bead b (f.tip a).2 o where
  free := hb
  coupon := beadBox hr c a
  isThick := isThick_beadBox hr c a
  near := c.height ∘ stubHeight
  contDiff_near := c.contDiff_height.comp contDiff_stubHeight
  deriv_near_pos t := (mul_pos (c.deriv_height_pos _) (deriv_stubHeight_pos t)).trans_eq
    ((c.contDiff_height.differentiable (by simp) _).hasDerivAt.comp t
      (contDiff_stubHeight.differentiable (by simp) _).hasDerivAt).deriv.symm
  near_zero := by
    show c.height (stubHeight 0) = 0
    rw [stubHeight_of_le (by norm_num), c.height_zero]
  far := c.coreHeight
  contDiff_far := c.contDiff_coreHeight
  deriv_far_pos := c.deriv_coreHeight_pos
  far_eq _ := c.coreHeight_of_ge
  middle t := c.height (3 / 4 + inward o t / 2)
  continuous_middle := c.contDiff_height.continuous.comp
    (((contDiff_inward o).continuous.div_const 2).const_add (3 / 4))
  middle_near := by
    show c.height _ = c.height (stubHeight 1)
    rw [inward_level, Bool.xor_self, level_false, stubHeight_of_ge (by norm_num)]
    norm_num
  middle_far := by
    rw [inward_level, Bool.xor_not_self, level_true, c.coreHeight_zero]
    norm_num
  middle_mem t ht := by
    obtain ⟨h₀, h₁⟩ := inward_mem (e := o) ht
    rw [c.coreHeight_zero, Function.comp_apply, stubHeight_one]
    exact ⟨c.strictMono_height.monotone (by linarith), c.strictMono_height.monotone (by linarith)⟩
  near_lt_far := by
    rw [c.coreHeight_zero, Function.comp_apply, stubHeight_one]
    exact c.strictMono_height (by norm_num)
  coupon_middle t ht z hz := by
    have h₀ := (inward_mem (e := o) ht).1
    have h₁ : across a (1 / 2) = 1 / 2 := by
      rw [across]
      cases M.sign a <;> norm_num [turned]
    rw [beadBox_apply hr c a ⟨by linarith [ht.1], by linarith [ht.2]⟩, h₁,
      map_tile c a (by norm_num) hz (by linarith), harc _ _ _
        ((congrArg (· ≤ _) (inward_inward _ _)).mpr (c.height_lt _).le)]
  near_joint := by
    refine ⟨1 / 10, by norm_num, fun s hs z hz t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := joint_near (f.tip a).2 o s t z
    have h₄ : |inward (f.tip a).2 (level (!(f.tip a).2) + t) - 1| = |t| := by
      cases (f.tip a).2 <;> simp [inward, level]
    obtain ⟨h₅, h₆⟩ := abs_lt.1 (h₄.trans_lt ht)
    have h₇ : (joint 1 0 (!(f.tip a).2) o s t z).2.1 ∈ Icc (-1 : ℝ) 2 := by
      obtain ⟨h₅, h₆⟩ := abs_lt.1 ht
      cases (f.tip a).2 <;> cases o <;> constructor <;> simp [joint, level] <;> linarith
    rw [beadBox_apply hr c a h₇, h₁, across, f.sign_eq, h₂, h₃, map_tile c a hs hz (by linarith),
      fromTip, Function.comp_apply, stubHeight_of_ge (by linarith),
      harc _ _ _ ((congrArg (· ≤ _) (inward_inward _ _)).mpr (c.height_lt _).le)]
  far_joint := by
    obtain ⟨δ, hδ, h⟩ := c.exists_coreHeight_eq
    refine ⟨min δ (1 / 10), by positivity, fun s hs z hz t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := joint_far (f.tip a).2 o s t z
    have h₄ : |inward (f.tip a).2 (level (f.tip a).2 + t)| = |t| := by
      cases (f.tip a).2 <;> simp [inward, level]
    obtain ⟨h₅, h₆⟩ := abs_lt.1 (h₄.trans_lt (lt_min_iff.1 ht).1)
    obtain ⟨h₅', h₆'⟩ := abs_lt.1 (h₄.trans_lt (lt_min_iff.1 ht).2)
    have h₇ : (joint 1 0 (f.tip a).2 (!o) s t z).2.1 ∈ Icc (-1 : ℝ) 2 := by
      obtain ⟨h₅, h₆⟩ := abs_lt.1 (lt_min_iff.1 ht).2
      cases (f.tip a).2 <;> cases o <;> constructor <;> simp [joint, level] <;> linarith
    rw [beadBox_apply hr c a h₇, h₁, across, f.sign_eq, h₂, h₃, map_tile c a hs hz (by linarith),
      fromTip, h _ h₆.le,
      harc _ _ _ ((congrArg (· ≤ _) (inward_inward _ _)).mpr (c.height_lt _).le)]
  coupon_disjoint := hd
  eq_of_arc_eq b' p hp q hq h := by
    rw [c.coreHeight_zero, Function.comp_apply, stubHeight_one]
    exact he b' p hp q hq h

theorem disjoint_beadBox {a b : M.marks} (hab : a ≠ b) :
    Disjoint (beadBox hr c a '' box) (beadBox hr c b '' box) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  rw [beadBox_apply hr c b ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩,
    beadBox_apply hr c a ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩] at h
  exact hab (eq_of_tile_eq hr (across_mem a hp.1) hp.2.2 (across_mem b hq.1) hq.2.2
    (congrArg Prod.snd (c.injective h)).symm)

/-- Where an arc meets the coupon at a marked point. -/
theorem eq_of_arc_eq_beadBox {a : M.marks} {b : Fin P.graph.arcs} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : P.graph.arc b p = beadBox hr c a q) : (f.tip a).1 = b ∧
      inward (f.tip a).2 p.2.1 ∈ Icc (c.height (3 / 4)) (c.height (5 / 4)) := by
  have h₀ := inward_mem (e := o) hq.2.1
  rw [beadBox_apply hr c a ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩] at h
  obtain ⟨a', h₁, h₂, h₃⟩ := c.exists_of_map_eq _ _ b p hp h.symm
  obtain rfl := eq_of_tile_eq hr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2.2
    (across_mem a hq.1) hq.2.2 h₂
  refine ⟨h₁, ?_⟩
  rw [h₃, inward_inward, halfLineCoord_mk_of_nonneg (by linarith [h₀.1])]
  exact ⟨c.strictMono_height.monotone (by linarith [h₀.1]),
    c.strictMono_height.monotone (by linarith [h₀.2])⟩

theorem beadBox_notMem_coupon (a : M.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (d) :
    beadBox hr c a p ∉ P.graph.coupon d '' box := by
  rw [beadBox_apply hr c a ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩]
  exact c.notMem_coupon _ _ d

theorem beadBox_notMem_points (a : M.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    beadBox hr c a p ∉ P.points := by
  rw [beadBox_apply hr c a ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩]
  exact c.notMem_points _ _

theorem stub_mem (a : M.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ((p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1, p.2.2) : ℝ × ℝ × ℝ) ∈ box := by
  refine ⟨hp.1, fromTip_mem (fun t ht => ?_) hp.2.1, hp.2.2⟩
  have h := strictMono_stubHeight.monotone ht.1
  rw [stubHeight_of_le (by norm_num)] at h
  have h' := c.strictMono_height.monotone h
  rw [c.height_zero] at h'
  exact ⟨h', (c.height_lt _).le.trans (by norm_num)⟩

/-- The graph of `P` with **coupons at the marked points** in `A`. -/
structure Beaded (A : Finset M.marks) where
  graph : RibbonGraph P.space
  /-- The rest of an arc of `P`. -/
  core : Fin P.graph.arcs → Fin graph.arcs
  /-- A coupon of `P`. -/
  old : Fin P.graph.coupons → Fin graph.coupons
  /-- The heights of the rest of an arc of `P` in this arc. -/
  height : Fin P.graph.arcs → ℝ → ℝ
  arcs_eq : graph.arcs = P.graph.arcs + A.card
  coupons_eq : graph.coupons = P.graph.coupons + A.card
  legs_old : ∀ d top, graph.legs (old d) top = (P.graph.legs d top).map (Prod.map core id)
  coupon_old : ∀ d, graph.coupon (old d) = P.graph.coupon d
  arc_core : ∀ b p, graph.arc (core b) p = P.graph.arc b (p.1, height b p.2.1, p.2.2)
  height_of_mem : ∀ a ∈ A, ∀ t, inward (f.tip a).2 t ≤ 1 / 2 →
    inward (f.tip a).2 (height (f.tip a).1 t) = c.coreHeight (inward (f.tip a).2 t)
  height_of_notMem : ∀ b e, (∀ a ∈ A, f.tip a ≠ (b, e)) → ∀ t, inward e t ≤ 1 / 2 → height b t = t
  exists_bead : ∀ a ∈ A, ∃ b d,
    (∀ p, graph.arc b p = P.graph.arc (f.tip a).1
      (p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1, p.2.2)) ∧
    graph.coupon d = beadBox hr c a ∧
    ∀ top, graph.legs d top =
      [if top = o then (b, !(f.tip a).2) else (core (f.tip a).1, (f.tip a).2)]
  exists_arc : ∀ b, b ∈ range core ∨ ∃ a ∈ A, ∀ p, graph.arc b p = P.graph.arc (f.tip a).1
    (p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1, p.2.2)
  exists_coupon : ∀ d, d ∈ range old ∨ ∃ a ∈ A, graph.coupon d = beadBox hr c a

namespace Beaded

/-- The graph without new coupons. -/
def base : Beaded hr c ∅ where
  graph := P.graph
  core := id
  old := id
  height _ := id
  arcs_eq := rfl
  coupons_eq := rfl
  legs_old d top := by
    rw [show Prod.map id id = (id : Fin P.graph.arcs × Bool → _) from Prod.map_id, List.map_id]
    rfl
  coupon_old _ := rfl
  arc_core _ _ := rfl
  height_of_mem := by simp
  height_of_notMem _ _ _ _ _ := rfl
  exists_bead := by simp
  exists_arc b := .inl ⟨b, rfl⟩
  exists_coupon d := .inl ⟨d, rfl⟩

variable {hr c} {A : Finset M.marks} (B : Beaded hr c A)

theorem height_mem {b : Fin P.graph.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.height b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨e, he⟩ : ∃ e, inward e t ≤ 1 / 2 := (le_total t (1 / 2)).elim (fun h => ⟨false, h⟩)
    fun h => ⟨true, by show 1 - t ≤ 1 / 2; linarith⟩
  by_cases h : ∀ a ∈ A, f.tip a ≠ (b, e)
  · rwa [B.height_of_notMem b e h t he]
  push Not at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  have h₁ := B.height_of_mem a ha t he
  have h₂ := c.strictMono_coreHeight.monotone (inward_mem (e := (f.tip a).2) ht).1
  have h₃ := c.strictMono_coreHeight.monotone he
  have h₄ : 0 < c.height (5 / 4) := c.height_zero.symm.trans_lt (c.strictMono_height (by norm_num))
  rw [c.coreHeight_zero] at h₂
  rw [c.coreHeight_of_ge le_rfl] at h₃
  rw [← inward_inward (f.tip a).2 (B.height _ t), h₁]
  exact inward_mem ⟨by linarith, by linarith⟩

theorem core_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (b : Fin P.graph.arcs) :
    ((p.1, B.height b p.2.1, p.2.2) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨hp.1, B.height_mem hp.2.1, hp.2.2⟩

theorem injective_core : Function.Injective B.core := fun b b' h => by
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  by_contra hb
  refine (P.graph.arc_disjoint b b' hb).ne_of_mem (mem_image_of_mem _ (B.core_mem hp b))
    (mem_image_of_mem _ (B.core_mem hp b')) ?_
  rw [← B.arc_core, ← B.arc_core, h]

theorem inward_height {b : Fin P.graph.arcs} {e : Bool} (h : ∀ a ∈ A, f.tip a ≠ (b, e)) {t : ℝ}
    (ht : inward e (B.height b t) < 1 / 2) : B.height b t = t := by
  have hn : ∀ t, inward (!e) t = 1 - inward e t := fun t => by cases e <;> simp [inward]
  by_cases he : inward e t ≤ 1 / 2
  · exact B.height_of_notMem b e h t he
  have he' : inward (!e) t < 1 / 2 := by
    rw [hn]
    linarith
  by_cases h' : ∀ a ∈ A, f.tip a ≠ (b, !e)
  · exact B.height_of_notMem b _ h' t he'.le
  push Not at h'
  obtain ⟨a, ha, h'⟩ := h'
  have h₁ := B.height_of_mem a ha t (h' ▸ he'.le)
  have h₂ := c.coreHeight_lt he'
  rw [h', hn (B.height b t)] at h₁
  linarith

/-- The short arc at a treated marked point is not the rest of an arc. -/
theorem ne_core {a : M.marks} (ha : a ∈ A) {b : Fin B.graph.arcs}
    (hb : ∀ p, B.graph.arc b p = P.graph.arc (f.tip a).1
      (p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1, p.2.2)) (b') : b ≠ B.core b' := by
  rintro rfl
  set e := (f.tip a).2 with he
  have h0 : inward e (level e) = 0 := by rw [inward_level, Bool.xor_self, level_false]
  have h₁ : fromTip e (c.height ∘ stubHeight) (level e) = level e := by
    rw [fromTip, h0, Function.comp_apply, stubHeight_of_le (by norm_num), c.height_zero, ← h0,
      inward_inward]
  have hp : ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, level_mem e, by norm_num⟩
  have h₂ := (B.arc_core b' _).symm.trans (hb (1 / 2, level e, 0))
  rw [h₁] at h₂
  obtain rfl : b' = (f.tip a).1 := by_contra fun h => (P.graph.arc_disjoint _ _ h).ne_of_mem
    (mem_image_of_mem _ (B.core_mem hp b')) (mem_image_of_mem _ hp) h₂
  have h₃ : B.height _ (level e) = level e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (P.graph.injOn_thick (.inl (f.tip a).1) (B.core_mem hp _) hp h₂)
  have h₄ := B.height_of_mem a ha (level e) (h0.trans_le (by norm_num))
  rw [h₃, h0, c.coreHeight_zero, ← c.height_zero] at h₄
  exact absurd (c.strictMono_height.injective h₄) (by norm_num)

/-- A coupon can be inserted at one more marked point. -/
def place {a : M.marks} (ha : a ∉ A) : B.graph.Bead (B.core (f.tip a).1) (f.tip a).2 o :=
  have hA : ∀ a' ∈ A, f.tip a' ≠ ((f.tip a).1, (f.tip a).2) := fun a' ha' h =>
    ha (f.injective_tip h ▸ ha')
  bead hr c a (fun d top h => by
      rcases B.exists_coupon d with ⟨d, rfl⟩ | ⟨a', ha', hd⟩
      · rw [B.legs_old, List.mem_map] at h
        obtain ⟨⟨b, e⟩, hb, h⟩ := h
        obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
        obtain rfl := B.injective_core h₁
        exact f.tip_notMem a d top hb
      · obtain ⟨b, d', hb, hd', hl⟩ := B.exists_bead a' ha'
        obtain rfl : d = d' := by
          by_contra hne
          have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box :=
            ⟨by norm_num, by norm_num, by norm_num⟩
          exact (B.graph.coupon_disjoint _ _ hne).ne_of_mem (mem_image_of_mem _ hp)
            (mem_image_of_mem _ hp) (by rw [hd, hd'])
        rw [hl, List.mem_singleton] at h
        split_ifs at h
        · exact B.ne_core ha' hb _ (congrArg Prod.fst h).symm
        · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
          exact hA a' ha' (Prod.ext (B.injective_core h₁).symm h₂.symm))
    (fun s t z ht => (B.arc_core _ _).trans (by rw [B.height_of_notMem _ _ hA t ht]))
    (fun d => by
      rcases B.exists_coupon d with ⟨d, rfl⟩ | ⟨a', ha', hd⟩
      · rw [B.coupon_old]
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩
        exact beadBox_notMem_coupon hr c a hp d
      · rw [hd]
        exact disjoint_beadBox hr c fun h => ha (h ▸ ha'))
    (fun b' p hp q hq h => by
      have h₀ := c.height_lt (5 / 4)
      rcases B.exists_arc b' with ⟨b', rfl⟩ | ⟨a', ha', hb⟩
      · rw [B.arc_core] at h
        obtain ⟨rfl, h₁⟩ := eq_of_arc_eq_beadBox hr c (B.core_mem hp b') hq h
        refine ⟨rfl, ?_⟩
        have h₂ := B.inward_height hA (t := p.2.1) (h₁.2.trans_lt h₀)
        rwa [h₂] at h₁
      · rw [hb] at h
        have h₁ := c.height_lt (stubHeight (inward (f.tip a').2 p.2.1))
        obtain ⟨h₂, h₃⟩ := eq_of_arc_eq_beadBox hr c (stub_mem c a' hp) hq h
        have h₄ : (f.tip a').2 = !(f.tip a).2 := by
          have := mt (Prod.ext h₂.symm) (hA a' ha')
          generalize (f.tip a').2 = e' at this ⊢
          generalize (f.tip a).2 = e at this ⊢
          cases e <;> cases e' <;> simp at this ⊢
        have h₅ : ∀ e t, inward e (inward (!e) t) = 1 - t := fun e t => by
          cases e <;> simp [inward]
        rw [fromTip, h₄, h₅, Function.comp_apply, ← h₄] at h₃
        linarith [h₃.2])

variable {a : M.marks} (ha : a ∉ A)

theorem arc_place_of_ne {b : Fin B.graph.arcs} (hb : b ≠ B.core (f.tip a).1) (p : ℝ × ℝ × ℝ) :
    (B.place ha).graph.arc b.castSucc p = B.graph.arc b p := by
  show B.graph.arc (RibbonGraph.Bead.old _ b.castSucc) (lift ((B.place ha).height b.castSucc) p) = _
  rw [RibbonGraph.Bead.old_castSucc, (B.place ha).height_of_ne hb]
  rfl

theorem arc_place_self (p : ℝ × ℝ × ℝ) :
    (B.place ha).graph.arc (B.core (f.tip a).1).castSucc p =
      B.graph.arc (B.core (f.tip a).1) (p.1, fromTip (f.tip a).2 c.coreHeight p.2.1, p.2.2) := by
  show B.graph.arc (RibbonGraph.Bead.old _ (Fin.castSucc _))
    (lift ((B.place ha).height (Fin.castSucc _)) p) = _
  rw [RibbonGraph.Bead.old_castSucc, (B.place ha).height_self]
  rfl

theorem arc_place_last (p : ℝ × ℝ × ℝ) : (B.place ha).graph.arc (Fin.last _) p =
    P.graph.arc (f.tip a).1 (p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1, p.2.2) := by
  have hA : ∀ a' ∈ A, f.tip a' ≠ ((f.tip a).1, (f.tip a).2) := fun a' ha' h =>
    ha (f.injective_tip h ▸ ha')
  show B.graph.arc (RibbonGraph.Bead.old _ (Fin.last _))
    (lift ((B.place ha).height (Fin.last _)) p) = _
  rw [RibbonGraph.Bead.old_last, (B.place ha).height_last, B.arc_core]
  refine congrArg (fun t => P.graph.arc (f.tip a).1 (p.1, t, p.2.2))
    (B.height_of_notMem _ _ hA _ ?_)
  exact ((congrArg (· ≤ _) (inward_inward _ _)).mpr (c.height_lt _).le)

/-- Near the other end of an arc its heights are kept. -/
theorem fromTip_eq {b : Fin P.graph.arcs} {e : Bool} (h : (b, e) ≠ f.tip a) (hb : b = (f.tip a).1)
    {t : ℝ} (ht : inward e t ≤ 1 / 2) : fromTip (f.tip a).2 c.coreHeight t = t := by
  have he : e = !(f.tip a).2 := by
    have := mt (Prod.ext (x := (b, e)) hb) h
    generalize (f.tip a).2 = e' at this ⊢
    cases e <;> cases e' <;> simp at this ⊢
  have hn : inward (f.tip a).2 t = 1 - inward e t := by
    rw [he]
    cases (f.tip a).2 <;> simp [inward]
  rw [fromTip, c.coreHeight_of_ge (by linarith), inward_inward]

/-- The graph with a coupon at one more marked point. -/
def cons : Beaded hr c (A.cons a ha) where
  graph := (B.place ha).graph
  core := Fin.castSucc ∘ B.core
  old := Fin.castSucc ∘ B.old
  height := Function.update B.height (f.tip a).1
    (B.height (f.tip a).1 ∘ fromTip (f.tip a).2 c.coreHeight)
  arcs_eq := by
    show B.graph.arcs + 1 = _
    rw [B.arcs_eq, Finset.card_cons, add_assoc]
  coupons_eq := by
    show B.graph.coupons + 1 = _
    rw [B.coupons_eq, Finset.card_cons, add_assoc]
  legs_old d top := ((B.place ha).legs_castSucc _ top).trans (by
    rw [B.legs_old, List.map_map]
    rfl)
  coupon_old d := ((B.place ha).coupons_castSucc _).trans (B.coupon_old d)
  arc_core b p := by
    by_cases hb : b = (f.tip a).1
    · subst hb
      refine (B.arc_place_self ha p).trans ((B.arc_core _ _).trans ?_)
      rw [Function.update_self]
      rfl
    · refine (B.arc_place_of_ne ha (B.injective_core.ne hb) p).trans ((B.arc_core _ _).trans ?_)
      rw [Function.update_of_ne hb]
  height_of_mem a' ha' t ht := by
    have hA : ∀ a' ∈ A, f.tip a' ≠ ((f.tip a).1, (f.tip a).2) := fun a' ha' h =>
      ha (f.injective_tip h ▸ ha')
    rcases Finset.mem_cons.1 ha' with rfl | ha'
    · have h := c.strictMono_coreHeight.monotone ht
      rw [c.coreHeight_of_ge le_rfl] at h
      rw [Function.update_self, Function.comp_apply, B.height_of_notMem _ _ hA, fromTip,
        inward_inward]
      rwa [fromTip, inward_inward]
    · by_cases hb : (f.tip a').1 = (f.tip a).1
      · rw [hb, Function.update_self, Function.comp_apply, ← hb, fromTip_eq (hA a' ha') hb ht]
        exact B.height_of_mem a' ha' t ht
      · rw [Function.update_of_ne hb]
        exact B.height_of_mem a' ha' t ht
  height_of_notMem b e h t ht := by
    have h' : ∀ a' ∈ A, f.tip a' ≠ (b, e) := fun a' ha' => h a' (Finset.mem_cons_of_mem ha')
    by_cases hb : b = (f.tip a).1
    · rw [hb, Function.update_self, Function.comp_apply, ← hb,
        fromTip_eq (h a (Finset.mem_cons_self a A)).symm hb ht]
      exact B.height_of_notMem b e h' t ht
    · rw [Function.update_of_ne hb]
      exact B.height_of_notMem b e h' t ht
  exists_bead a' ha' := by
    rcases Finset.mem_cons.1 ha' with rfl | ha'
    · exact ⟨Fin.last _, Fin.last _, B.arc_place_last ha, (B.place ha).coupons_last,
        (B.place ha).legs_last⟩
    · obtain ⟨b, d, hb, hd, hl⟩ := B.exists_bead a' ha'
      refine ⟨b.castSucc, d.castSucc, fun p => (B.arc_place_of_ne ha (B.ne_core ha' hb _) p).trans
        (hb p), ((B.place ha).coupons_castSucc d).trans hd, fun top =>
          ((B.place ha).legs_castSucc d top).trans ?_⟩
      rw [hl]
      by_cases ht : top = o <;> simp [ht] <;> rfl
  exists_arc b := by
    induction b using Fin.lastCases with
    | last => exact .inr ⟨a, Finset.mem_cons_self a A, B.arc_place_last ha⟩
    | cast b =>
      rcases B.exists_arc b with ⟨b, rfl⟩ | ⟨a', ha', hb⟩
      · exact .inl ⟨b, rfl⟩
      · exact .inr ⟨a', Finset.mem_cons_of_mem ha', fun p =>
          (B.arc_place_of_ne ha (B.ne_core ha' hb _) p).trans (hb p)⟩
  exists_coupon d := by
    induction d using Fin.lastCases with
    | last => exact .inr ⟨a, Finset.mem_cons_self a A, (B.place ha).coupons_last⟩
    | cast d =>
      rcases B.exists_coupon d with ⟨d, rfl⟩ | ⟨a', ha', hd⟩
      · exact .inl ⟨d, rfl⟩
      · exact .inr ⟨a', Finset.mem_cons_of_mem ha', ((B.place ha).coupons_castSucc d).trans hd⟩

end Beaded

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
