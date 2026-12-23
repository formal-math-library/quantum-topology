/-
The framings of the solid tori of the states of a family of null claspers.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.StateLink
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.StateLinking

/-!
# The framings of the solid tori of the states

The parallels of the solid tori at the nodes reach to the boundary in the charts of the nodes, so
their framings are zero; the solid tori at the leaves are those of all states.  So one family of
framings serves all states.

## Main results

* `SkeinStructure.NullType.exists_link_stateTubes_parallel`: a core at a node and its parallel on
  the boundary form a link.
* `SkeinStructure.NullType.exists_stateFraming`: the framings.
-/

open Set Function Clasper
open scoped Manifold ContDiff unitInterval Topology
open Metric (sphere)

noncomputable section

namespace SkeinStructure.NullType

variable {m : ℕ} {γ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {node : Fin m → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {leaf : Fin m → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {twist : Fin m → Fin 3 → Bool}

/-- The solid torus at a node of a state preserves orientation also on its boundary. -/
theorem preservesAt_stateTubes_node
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (S : Finset (Fin m)) (i : Fin m) (k : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.sphereOrientation 3) (stateTubes node leaf S (i, k, false)) (t, w) ∧
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (stateTubes node leaf S (i, k, false)) (t, w) := by
  set a := stateLift (decide (i ∈ S)) k
  have he : stateTubes node leaf S (i, k, false) =
      node i ∘ (slotRot k ∘ (liftHeight a ∘ stdTube)) :=
    funext fun q => stateTube_false_eq _ k q
  have hmem : slotRot k (liftHeight a (stdTube (t, w))) ∈ nodeDomain := by
    obtain ⟨h1, h2⟩ := layeredTube_mem_nodeDomain k t hw
    cases h : decide (i ∈ S)
    · simpa [a, h, stateLift, layeredTube] using h1
    · simpa [a, h, stateLift, liftHeight_zero] using h2
  have hl : ContDiff ℝ ∞ (liftHeight a) :=
    contDiff_liftHeight.comp (contDiff_const.prodMk contDiff_id)
  have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) stdTube (t, w) :=
    contDiff_stdTube.contMDiff.mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (liftHeight a) (stdTube (t, w)) :=
    hl.contMDiff.mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (slotRot k)
      (liftHeight a (stdTube (t, w))) :=
    (contDiff_slotRot k).contMDiff.mdifferentiableAt (by simp)
  have d4 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (node i)
      (slotRot k (liftHeight a (stdTube (t, w)))) :=
    ((hF i).smooth_node.contMDiffAt (isOpen_nodeDomain.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hre : -40 < w.re := by
    have := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    linarith
  have d12 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (liftHeight a ∘ stdTube) (t, w) :=
    d2.comp _ d1
  have d123 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (slotRot k ∘ (liftHeight a ∘ stdTube))
      (t, w) := MDifferentiableAt.comp (f := liftHeight a ∘ stdTube) (t, w) d3 d12
  rw [he]
  refine ⟨?_,
    MDifferentiableAt.comp (f := slotRot k ∘ (liftHeight a ∘ stdTube)) (t, w) d4 d123⟩
  exact Manifold.Orientation.PreservesAt.comp (f := slotRot k ∘ (liftHeight a ∘ stdTube))
    (g := node i) ((hF i).preserves_node _ hmem).2
    (Manifold.Orientation.PreservesAt.comp (f := liftHeight a ∘ stdTube) (g := slotRot k)
      (preservesAt_slotRot k _)
      ((Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_liftHeight_pos a _)).comp
        (preservesAt_stdTube (p := (t, w)) hre) d2 d1) d3 d12) d4 d123

/-- **A core at a node and its parallel on the boundary form a link.** -/
theorem exists_link_stateTubes_parallel
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    {S : Finset (Fin m)}
    (hT : IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S)) (i : Fin m)
    (k : Fin 3) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, L 0 t = stateTubes node leaf S (i, k, false) (t, 0)) ∧
        ∀ t, L 1 t = stateTubes node leaf S (i, k, false) (t, 1) := by
  have hw : ∀ j, ‖(![0, 1] : Fin 2 → ℂ) j‖ ≤ 1 := fun j => by fin_cases j <;> simp
  refine ⟨
    { toFun := fun j t => stateTubes node leaf S (i, k, false) (t, (![0, 1] : Fin 2 → ℂ) j)
      contMDiff' := fun j => ?_
      periodic' := fun j t => hT.periodic _ t (hw j)
      mfderiv_ne_zero' := fun j t => ?_
      injective' := fun j j' s t hst => ?_ }, fun t => rfl, fun t => rfl⟩
  · exact (hT.2.1 _).comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff
      fun t => ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw j)⟩
  · obtain ⟨hpr, hd⟩ := preservesAt_stateTubes_node hF S i k t (hw j)
    have hgd : HasFDerivAt (fun s : ℝ => (s, (![0, 1] : Fin 2 → ℂ) j))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ t)
    refine mfderiv_comp_ne_zero_of_preservesAt
      (g := fun s : ℝ => (s, (![0, 1] : Fin 2 → ℂ) j)) hpr hd
      hgd.differentiableAt.mdifferentiableAt ?_
    rw [mfderiv_eq_fderiv, hgd.fderiv]
    intro h0
    have h1 : ((1 : ℝ), (0 : ℂ)) = 0 := DFunLike.congr_fun h0 (1 : ℝ)
    exact one_ne_zero (congrArg Prod.fst h1)
  · obtain ⟨-, h2, h3⟩ := (hT.apply_eq_iff (hw j) (hw j')).1 hst
    refine ⟨?_, exists_int_of_exp_mul_I_eq h3⟩
    fin_cases j <;> fin_cases j' <;> simp_all

/-- **One family of framings serves all states**: zero at the nodes. -/
theorem exists_stateFraming
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hT : ∀ S, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S)) :
    ∃ f : Fin m × Fin 3 × Bool → ℤ, (∀ x, x.2.2 = false → f x = 0) ∧
      ∀ S x (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (w : ℂ),
        0 < ‖w‖ → ‖w‖ < 1 → (∀ t, P 0 t = stateTubes node leaf S x (t, 0)) →
        (∀ t, P 1 t = stateTubes node leaf S x (t, w)) → P.sphereLinkingNumber 0 1 = f x := by
  obtain ⟨g, hg⟩ := exists_tubeFraming (hT ∅)
  refine ⟨fun x => if x.2.2 then g x else 0, fun x hx => by simp [hx], ?_⟩
  rintro S ⟨i, k, _ | _⟩ P w hw0 hw1 hP0 hP1
  · show _ = (0 : ℤ)
    obtain ⟨L, hL0, hL1⟩ := exists_link_stateTubes_parallel hF (hT S) i k
    rw [← sphereLinkingNumber_stateTubes_parallel hF S i k L hL0 hL1]
    let v : I → ℂ := fun u => (((1 - (u : ℝ)) * ‖w‖ + u : ℝ) : ℂ) *
      Complex.exp ((((1 - (u : ℝ)) * Complex.arg w : ℝ) : ℂ) * Complex.I)
    have hr : ∀ u : I, 0 < (1 - (u : ℝ)) * ‖w‖ + u ∧ (1 - (u : ℝ)) * ‖w‖ + u ≤ 1 := fun u => by
      obtain ⟨h0, h1⟩ := u.2
      constructor <;> nlinarith
    have hvn : ∀ u, ‖v u‖ = (1 - (u : ℝ)) * ‖w‖ + u := fun u => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr u).1.le]
    have hv1 : ∀ u, ‖v u‖ ≤ 1 := fun u => by rw [hvn]; exact (hr u).2
    refine sphereLinkingNumber_eq_of_homotopy P L (fun t => (hP0 t).trans (hL0 t).symm)
      (G := fun p => stateTubes node leaf S (i, k, false) (p.2, v p.1))
      (((hT S).2.1 _).continuousOn.comp_continuous
        (f := fun p : I × ℝ => ((p.2, v p.1) : ℝ × ℂ)) (by fun_prop)
        fun p => ⟨mem_univ _, mem_closedBall_zero_iff.2 (hv1 p.1)⟩)
      (fun u t => (hT S).periodic _ t (hv1 u)) ?_ ?_ ?_
    · rintro ⟨u, t⟩ ⟨s, hs⟩
      rw [hP0] at hs
      have := (((hT S).apply_eq_iff (by simp) (hv1 u)).1 hs).2.1
      have hn := hvn u
      rw [← this, norm_zero] at hn
      linarith [(hr u).1]
    · intro t
      rw [hP1 t]
      simp [v, Complex.norm_mul_exp_arg_mul_I]
    · intro t
      rw [hL1 t]
      simp [v]
  · exact hg _ P w hw0 hw1 hP0 hP1

end SkeinStructure.NullType

end
