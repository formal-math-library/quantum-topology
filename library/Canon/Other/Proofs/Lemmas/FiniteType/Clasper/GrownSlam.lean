import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowTaming
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteFor

/-!
# A slam of the new edges in the coordinates of a leaf model

A surgery in space on the four new ovals of the star, squeezed into the box of the leaf of a
model and followed by the map of the model, is a smooth embedding off the grown cores. Points in
the planes of the ovals at the node that pass between such an oval and far out miss all four
ovals.

## Main results

* `Canon.Clasper.LeafModel.grownMap_props`
* `Canon.Clasper.LeafModel.notMem_squeezed_starOvals`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (shadow)
open ClasperModels (starEdge starEdge_apply nodeTurn_one nodeTurn_two)
open ClaspModel (clamp clamp_props contDiff_clamp)

/-- The four ovals of the two new edges of the star. -/
def starOvals : Set V := ⋃ x : Fin 2 × Bool, starEdge x.1.succ '' oval x.2

/-- Where the four ovals are. -/
theorem starOvals_bounds {p : V} (hp : p ∈ starOvals) :
    |p 0| ≤ 1 ∧ (|p 2| ≤ 1 ∧ -3 / 2 ≤ p 1 ∨ |p 1| ≤ 1 ∧ -3 / 2 ≤ p 2) := by
  obtain ⟨⟨j, b⟩, x, hx, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := (oval_subset b hx).1
  fin_cases j <;> cases b <;>
    simp [endCoord] at h0 h0' h1 h2 <;>
    simp [starEdge_apply, nodeTurn_one, nodeTurn_two, h2, h1] <;>
    first
      | exact .inl (by linarith)
      | exact .inr (by linarith)

/-- A point of a plane of the ovals at the node, farther out than the oval at its height, is on
no oval. -/
theorem nodeTurn_notMem_starOvals {j : Fin 2} {w t g : ℝ}
    (hright : ∀ x ∈ ClaspModel.leftOval, x 1 = t → x 0 + 10 < g) (h5 : 5 ≤ g) (hgw : g ≤ w)
    (hw : w ≤ 21) : nodeTurn j.succ (planePoint w t) ∉ starOvals := by
  intro hp
  obtain ⟨⟨i, b⟩, x, hx, e⟩ := mem_iUnion.1 hp
  obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := (oval_subset b hx).1
  have e0 := congrArg (fun r : V => r 0) e
  have e1 := congrArg (fun r : V => r 1) e
  have e2 := congrArg (fun r : V => r 2) e
  cases b
  · have hl : x ∈ ClaspModel.leftOval := oval_eq.1 ▸ hx
    fin_cases i <;> fin_cases j <;>
      simp [endCoord] at h1 h2 <;>
      simp [starEdge_apply, nodeTurn_one, nodeTurn_two, planePoint, h2] at e0 e1 e2
    · linarith [hright x hl e2]
    · linarith [(abs_le.1 h1).2]
    · linarith [(abs_le.1 h1).2]
    · linarith [hright x hl e0]
  · fin_cases i <;> fin_cases j <;>
      simp [endCoord] at h0 h0' h1 h2 <;>
      simp [starEdge_apply, nodeTurn_one, nodeTurn_two, planePoint, h2] at e0 e1 e2
    rotate_left
    · linarith
    · linarith [(abs_le.1 h1).2]
    rotate_left
    all_goals
      -- the two ends of the oval of the far half on the axis
      have hx2 : x 2 = 0 := by linarith
      have ht : t = 0 := by linarith
      have hend := hright (planePoint (3 / 2) 0)
        (ClaspModel.mem_leftOval.2 ⟨by simp [planePoint], by simp [planePoint]; norm_num⟩)
        (by simp [planePoint, ht])
      have hr : (10 - x 0 - 5) ^ 2 = 169 / 4 := by
        have h : ((!₂[(endCoord true true x) 0, (√(ovalFactor (endCoord true true x 0)))⁻¹ *
            endCoord true true x 1, endCoord true true x 2] : V) 0 - 5) ^ 2 +
            (!₂[(endCoord true true x) 0, (√(ovalFactor (endCoord true true x 0)))⁻¹ *
            endCoord true true x 1, endCoord true true x 2] : V) 1 ^ 2 = 169 / 4 := hx.2
        simpa [endCoord, hx2] using h
      simp [planePoint] at hend
      nlinarith

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

/-- The squeeze of the box is injective. -/
theorem injective_boxSqueeze : Injective (boxSqueeze δ) :=
  injOn_univ.1 ((boxSqueeze_props hδ).1 isOpen_univ).injOn

/-- The squeeze on a plane of an oval at the node, in low heights. -/
theorem boxSqueeze_nodeTurn (j : Fin 2) {w t : ℝ} (ht : |t| ≤ 2) :
    boxSqueeze δ (nodeTurn j.succ (planePoint w t)) =
      nodeTurn j.succ (planePoint (clamp 2 (2 + δ) w) t) := by
  have h2 := fun s (hs : |s| ≤ (2 : ℝ)) =>
    (clamp_props (by norm_num) (show (2 : ℝ) < 2 + δ by linarith) s).1 hs
  have h9 := fun s (hs : |s| ≤ (9 / 2 : ℝ)) =>
    (clamp_props (by norm_num) (show (9 / 2 : ℝ) < 9 / 2 + δ by linarith) s).1 hs
  obtain ⟨h', h''⟩ := abs_le.1 ht
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [boxSqueeze, nodeTurn_one, nodeTurn_two, planePoint, h2 0 (by simp), h2 t ht,
      h9 (t - 3 / 2) (abs_le.2 ⟨by linarith, by linarith⟩),
      h9 (-(3 / 2)) (by norm_num)]

omit hδ

namespace LeafModel

open RouteData (strictMono_clamp abs_clamp_lt)

variable {M : LeafModel}

theorem grownCores_eq : M.grownCores = M.cores ∪ boxSqueeze M.δ '' starOvals := rfl

/-- Where the squeezed ovals are. -/
theorem squeezed_starOvals_bounds {p : V} (hp : p ∈ boxSqueeze M.δ '' starOvals) :
    |p 0| ≤ 1 ∧ -3 / 2 ≤ p 1 ∧ (|p 2| ≤ 1 ∨ |p 1| ≤ 1) ∧ |p 2| < 2 + M.δ := by
  obtain ⟨o, ho, rfl⟩ := hp
  obtain ⟨h0, hc⟩ := starOvals_bounds ho
  have h2 := fun s (hs : |s| ≤ (2 : ℝ)) =>
    (clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith [M.delta_mem.1]) s).1 hs
  refine ⟨?_, ?_, ?_, by simpa [boxSqueeze] using abs_clamp_lt (M := M) (o 2)⟩
  · simp [boxSqueeze]
    rw [(clamp_props (by norm_num) (show (9 / 2 : ℝ) < 9 / 2 + M.δ by linarith [M.delta_mem.1])
      _).1 (abs_le.2 ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩)]
    simpa using h0
  · have h : -3 / 2 ≤ o 1 := by
      rcases hc with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, by linarith [(abs_le.1 h).1]]
    have := (strictMono_clamp (M := M)).monotone h
    rw [h2 _ (by norm_num [abs_le])] at this
    simpa [boxSqueeze] using this
  · rcases hc with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (by simp [boxSqueeze, h2 _ (h.trans one_le_two), h])
    · exact .inr (by simp [boxSqueeze, h2 _ (h.trans one_le_two), h])

/-- Between the squeezes of two distances past the oval at its height, a point of a plane of an
oval at the node misses the squeezed ovals. -/
theorem notMem_squeezed_starOvals {j : Fin 2} {v t g h : ℝ}
    (hright : ∀ x ∈ ClaspModel.leftOval, x 1 = t → x 0 + 10 < g) (h5 : 5 ≤ g) (hgh : g ≤ h)
    (hh : h ≤ 21) (hv : v ∈ Icc (clamp 2 (2 + M.δ) g) (clamp 2 (2 + M.δ) h)) :
    nodeTurn j.succ (planePoint v t) ∉ boxSqueeze M.δ '' starOvals := by
  intro hp
  have hδ := M.delta_mem.1
  obtain ⟨b0, -, b2, -⟩ := squeezed_starOvals_bounds hp
  have hv2 : 2 < v := by
    have := (strictMono_clamp (M := M)) (show (2 : ℝ) < g by linarith)
    rw [(clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith) 2).1 (by norm_num)] at this
    linarith [hv.1]
  have ht : |t| ≤ 2 := by
    fin_cases j <;> simp [nodeTurn_one, nodeTurn_two, planePoint] at b0 b2
    · rcases b2 with b2 | b2
      · linarith
      · linarith [le_abs_self v]
    · linarith
  obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ :=
    intermediate_value_Icc hgh contDiff_clamp.continuous.continuousOn hv
  rw [← boxSqueeze_nodeTurn hδ j ht, (injective_boxSqueeze hδ).mem_set_image] at hp
  exact nodeTurn_notMem_starOvals hright h5 hw (hw'.trans hh) hp

variable {τ σ : Fin 2 × Bool → Circle × ℂ → V} {χ : V → V} {B : Set V}

/-- The squeeze of a set short of the new leaves and off the hairpin misses the old cores. -/
theorem squeeze_notMem_cores (hB2 : ∀ p ∈ B, p 0 ≤ 2) (hBd : Disjoint hairpin B) {p : V}
    (hp : p ∈ B) : boxSqueeze M.δ p ∉ M.cores := by
  intro hm
  have hδ := M.delta_mem
  obtain ⟨⟨h0, -⟩, ⟨h1, h1'⟩, -⟩ := ((boxSqueeze_props hδ.1).2.1 p).2
  have hx : boxSqueeze M.δ p 0 ≤ 2 := by
    have hm9 : StrictMono (clamp (9 / 2) (9 / 2 + M.δ)) := strictMono_of_deriv_pos fun t => by
      obtain ⟨d, hd, h⟩ := ClaspModel.exists_hasDerivAt_clamp (b := 9 / 2) (B := 9 / 2 + M.δ)
        (by norm_num) (by linarith [hδ.1]) t
      rwa [h.deriv]
    have := hm9.monotone (show p 0 - 3 / 2 ≤ 1 / 2 by linarith [hB2 p hp])
    rw [(clamp_props (by norm_num) (show (9 / 2 : ℝ) < 9 / 2 + M.δ by linarith [hδ.1]) (1 / 2)).1
      (by norm_num)] at this
    simp [boxSqueeze]
    linarith
  have hh := M.cores_column _ hm ⟨⟨by simp [shadow]; linarith [hδ.2], by simp [shadow]; linarith⟩,
    abs_le.2 ⟨by simp [shadow]; linarith [hδ.2], by simp [shadow]; linarith [hδ.2]⟩⟩ hx
  have e := ((boxSqueeze_props hδ.1).2.1 _).1
    (hairpinBox_subset_slab (hairpin_bounds hh).1)
  exact disjoint_left.1 hBd hh ((injective_boxSqueeze hδ.1 e).symm ▸ hp)

/-- The map of the model after a slam of the new edges is a smooth embedding off the grown
cores; the slam is the identity off the squeezed support. -/
theorem grownMap_props
    (g : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ χ)
    (hB : IsCompact B) (hB2 : ∀ p ∈ B, p 0 ≤ 2) (hBd : Disjoint hairpin B)
    (hfix : ∀ p ∉ B, χ p = p)
    (hτ : ∀ x, range (τ x) ⊆ B ∧ coreCircle (τ x) = starEdge x.1.succ '' oval x.2) :
    IsClosed M.grownCores ∧ ContDiffOn ℝ ∞ (M.grownMap χ) M.grownCoresᶜ ∧
      InjOn (M.grownMap χ) M.grownCoresᶜ ∧
      (∀ x ∈ M.grownCoresᶜ, Injective (fderiv ℝ (M.grownMap χ) x)) ∧
      MapsTo (Function.extend (boxSqueeze M.δ) (boxSqueeze M.δ ∘ χ) id) M.grownCoresᶜ M.coresᶜ ∧
      ∀ x ∉ boxSqueeze M.δ '' B,
        Function.extend (boxSqueeze M.δ) (boxSqueeze M.δ ∘ χ) id x = x := by
  have hδ := M.delta_mem.1
  have hs := (boxSqueeze_props (δ := M.δ) hδ).1 isOpen_univ
  have hinj := injective_boxSqueeze hδ
  set f := Function.extend (boxSqueeze M.δ) (boxSqueeze M.δ ∘ χ) id
  obtain ⟨f', gf, hf's, hf'out⟩ := hs.exists_gluing g hB (fun x => (hτ x).1) hfix
  obtain rfl : f' = f := funext fun x => by
    by_cases hx : x ∈ range (boxSqueeze M.δ)
    · obtain ⟨p, rfl⟩ := hx
      rw [hf's]
      exact (hinj.extend_apply (boxSqueeze M.δ ∘ χ) id p).symm
    · rw [hf'out x fun hm => hx (image_subset_range _ _ hm)]
      exact (extend_apply' (boxSqueeze M.δ ∘ χ) id x (by rwa [mem_range] at hx)).symm
  have hcore : (⋃ x, coreCircle (boxSqueeze M.δ ∘ τ x)) = boxSqueeze M.δ '' starOvals := by
    rw [starOvals, image_iUnion]
    exact iUnion_congr fun x => by
      rw [← (hτ x).2]
      exact range_comp (boxSqueeze M.δ) fun z : Circle => τ x (z, 0)
  have hsub : M.grownCoresᶜ ⊆ (⋃ x, coreCircle (boxSqueeze M.δ ∘ τ x))ᶜ := by
    rw [hcore, grownCores_eq]
    exact compl_subset_compl.2 subset_union_right
  have hclosed : IsClosed M.grownCores := by
    rw [grownCores_eq, ← hcore]
    exact M.isClosed_cores.union (isOpen_compl_iff.1 gf.isOpen_compl_core)
  have hmaps : MapsTo f M.grownCoresᶜ M.coresᶜ := fun x hx => by
    by_cases hm : x ∈ boxSqueeze M.δ '' B
    · obtain ⟨p, hp, rfl⟩ := hm
      rw [hf's]
      refine squeeze_notMem_cores hB2 hBd (g.mem_support (fun k => (hτ k).1) hfix hp fun k hk => ?_)
      exact hx (.inr ⟨p, mem_iUnion.2 ⟨k, (hτ k).2 ▸ hk⟩, rfl⟩)
    · rw [hf'out x hm]
      exact fun h => hx (.inl h)
  refine ⟨hclosed, M.contDiffOn_psi.comp (fun x hx => ?_) hmaps, fun x hx y hy e =>
    gf.injOn (hsub hx) (hsub hy) (M.injOn_psi (hmaps hx) (hmaps hy) e), fun x hx => ?_, hmaps,
    hf'out⟩
  · exact (contMDiffAt_iff_contDiffAt.1 (gf.isLocalDiffeomorphAt (hsub hx)).contMDiffAt
      ).contDiffWithinAt
  · have hb := bijective_differential (gf.isLocalDiffeomorphAt (hsub hx)) (by simp)
    rw [differential, mfderiv_eq_fderiv] at hb
    rw [LeafModel.grownMap, fderiv_comp x
      ((M.contDiffOn_psi.contDiffAt (M.isClosed_cores.isOpen_compl.mem_nhds
        (hmaps hx))).differentiableAt (by simp))
      ((contMDiffAt_iff_contDiffAt.1 (gf.isLocalDiffeomorphAt (hsub hx)).contMDiffAt
        ).differentiableAt (by simp))]
    exact (M.injective_fderiv_psi _ (hmaps hx)).comp hb.1

end LeafModel

end Canon.Clasper
