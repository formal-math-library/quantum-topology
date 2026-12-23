import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairSides
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.Topology.MovePoint

/-!
# The marked points of a bounding pair lie on one side

As the cores of a bounding pair are homologous away from the marked points, the subsurface they
bound holds all the marked points or none: points on both sides are moved next to the first core,
and a map to the circle that winds once round that core separates the classes.

## Main results

* `Canon.IsBoundingPair.points_mem_side`, `Canon.IsBoundingPair.exists_isPairSide_mem_iff`.
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

/-- One turn of the circle and a constant loop have different classes. -/
theorem loopCycleClass_circlePath_ne :
    loopCycleClass circlePath ≠ loopCycleClass (Path.refl (1 : Circle)) := by
  intro h
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace (by fun_prop)
  have e : abelianizedClass (FundamentalGroup.fromPath ⟦circlePath⟧) =
      abelianizedClass (FundamentalGroup.fromPath ⟦Path.refl (1 : Circle)⟧) :=
    (EulerSpider.bijective_hurewiczHom (x := (1 : Circle))).1 h
  refine not_isNullHomologousCurve_of_winds_once (ContinuousMap.id Circle) (ContinuousMap.id Circle)
    (fun _ => rfl) ?_
  exact ((congrArg (fun p => abelianizedClass (FundamentalGroup.fromPath ⟦p⟧))
    (Path.map_id circlePath)).trans e).trans (congrArg Additive.ofMul (map_one Abelianization.of))

/-- A loop that makes one turn and a constant loop in the circle have different classes. -/
private lemma loopCycleClass_turn_ne {u v : Circle} (p : Path u u) (q : Path v v)
    (hp : ∀ t, p t = circlePath t) (hq : ∀ t, q t = 1) : loopCycleClass p ≠ loopCycleClass q := by
  obtain rfl : u = 1 := by rw [← p.source, hp 0, circlePath.source]
  obtain rfl : v = 1 := by rw [← q.source, hq 0]
  obtain rfl : p = circlePath := Path.ext (funext hp)
  obtain rfl : q = Path.refl 1 := Path.ext (funext hq)
  exact loopCycleClass_circlePath_ne

/-- A function on the cylinder that is one far from the axis, winds once along it and vanishes
only on the two points over one half at heights one and minus one. -/
private def vortex (q : ℝ × ℝ) : ℂ :=
  (1 - max 0 (1 - |q.2| / 2) : ℝ) + max 0 (1 - |q.2| / 2) * (Circle.exp (2 * π * q.1) : ℂ)

private lemma vortex_add_int (q : ℝ × ℝ) (m : ℤ) : vortex (q.1 + m, q.2) = vortex q := by
  simp only [vortex]
  rw [show 2 * π * (q.1 + m) = 2 * π * q.1 + m * (2 * π) by ring, Circle.exp_add]
  simp

private lemma continuous_vortex : Continuous vortex := by
  unfold vortex
  fun_prop

private lemma vortex_eq_zero {q : ℝ × ℝ} (h : vortex q = 0) :
    (q.2 = 1 ∨ q.2 = -1) ∧ ∃ n : ℤ, q.1 = 1 / 2 + n := by
  set t := max 0 (1 - |q.2| / 2) with ht
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [vortex, ← ht, Circle.coe_exp, Complex.exp_re, Complex.exp_im] at hre him
  rcases him with h0 | hsin
  · rw [h0] at hre
    simp at hre
  rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with hc | hc
  · rw [hc] at hre
    simp at hre
  rw [hc] at hre
  have ht' : t = 1 / 2 := by linarith
  refine ⟨?_, ?_⟩
  · have : |q.2| = 1 := by
      rcases max_cases (0 : ℝ) (1 - |q.2| / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rw [← ht, ht'] at e <;> linarith
    exact (abs_eq zero_le_one).1 this
  · obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.1 hc
    exact ⟨n, by nlinarith [pi_pos]⟩

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {h : ℕ}
  {a b : ℝ × ℝ → S.carrier} {W : Set S.carrier}

/-- The marked points of a bounding pair on a connected surface lie all in its subsurface or all
outside it. -/
theorem IsBoundingPair.points_mem_side [ConnectedSpace S.carrier]
    (hab : IsBoundingPair S.orientation P h a b) (hW : IsPairSide h a b W) :
    P ⊆ W ∨ Disjoint P W := by
  rw [or_iff_not_imp_left, not_subset, disjoint_left]
  rintro ⟨q, hqP, hqW⟩ p hpP hpW
  have hA := hab.isBand_left
  have hne : ∀ {s : ℝ}, s ≠ 0 → a (1 / 2, s) ∈ coreCompl ![a, b] := fun {s} hs =>
    mem_coreCompl_pair.2 ⟨fun ⟨_, ht⟩ => hs (hA.injective_mod _ _ ht).1.symm,
      fun ⟨_, ht⟩ => disjoint_left.1 hab.disjoint (mem_range_self _) ⟨_, ht⟩⟩
  have hpc : p ∈ coreCompl ![a, b] := mem_coreCompl_pair.2
    ⟨fun ⟨_, ht⟩ => disjoint_right.1 hab.disjoint_left_marked hpP ⟨_, ht⟩,
      fun ⟨_, ht⟩ => disjoint_right.1 hab.disjoint_right_marked hpP ⟨_, ht⟩⟩
  -- move the two points to the two sides of the first core
  obtain ⟨θ₁, h₁, h₁'⟩ := exists_homeomorph_move (EuclideanSpace ℝ (Fin 2)) hW.isOpen_inter
    (hW.isConnected_inter hab.disjoint hA).isPreconnected
    (x := a (1 / 2, 1)) ⟨(hW.mem_left _).2 zero_le_one, hne one_ne_zero⟩ (y := p) ⟨hpW, hpc⟩
  have hneg : a (1 / 2, -1) ∉ W := fun h' => absurd ((hW.mem_left _).1 h') (by norm_num)
  obtain ⟨θ₂, h₂, h₂'⟩ := exists_homeomorph_move (EuclideanSpace ℝ (Fin 2))
    hW.isClosed.isOpen_compl (hab.isConnected_compl_side hW).isPreconnected
    (x := a (1 / 2, -1)) hneg (y := q) hqW
  let θ := θ₁.trans θ₂
  have hfix : ∀ c : ℝ → S.carrier, (∀ x, c x ∉ coreCompl ![a, b]) → (∀ x : ℝ, c x ∈ W) →
      ∀ x : ℝ, θ.symm (c x) = c x := fun c hc hcW x => θ.symm_apply_eq.2 (by
    show c x = θ₂ (θ₁ (c x))
    rw [h₁' _ fun h' => hc x h'.2, h₂' _ (not_not.2 (hcW x))])
  have hθa : ∀ x : ℝ, θ.symm (a (x, 0)) = a (x, 0) := hfix (fun x => a (x, 0))
    (fun x h' => (mem_coreCompl_pair.1 h').1 ⟨x, rfl⟩) fun x => (hW.mem_left _).2 le_rfl
  have hθb : ∀ x : ℝ, θ.symm (b (x, 0)) = b (x, 0) := hfix (fun x => b (x, 0))
    (fun x h' => (mem_coreCompl_pair.1 h').2 ⟨x, rfl⟩) fun x => (hW.mem_right _).2 le_rfl
  -- the vortex on the first band, one elsewhere
  let G : S.carrier → ℂ := Function.extend a vortex 1
  have hGa : ∀ z, G (a z) = vortex z := fun z => FactorsThrough.extend_apply (fun z₁ z₂ e => by
    obtain ⟨hs, m, hm⟩ := hA.injective_mod _ _ e
    rw [← vortex_add_int z₁ m, show z₂ = (z₁.1 + m, z₁.2) from Prod.ext hm hs.symm]) _ _
  have hG1 : ∀ y ∉ range a, G y = 1 := fun y hy => Function.extend_apply' _ _ _ hy
  let K := a '' (Icc 0 1 ×ˢ Icc (-2) 2)
  have hKc : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image hA.contMDiff.continuous).isClosed
  have hGK : ∀ y ∉ K, G y = 1 := fun y hy => by
    by_cases hy' : y ∈ range a
    · obtain ⟨z, rfl⟩ := hy'
      have hs : 2 < |z.2| := by
        by_contra hs
        refine hy ⟨(z.1 + ((-⌊z.1⌋ : ℤ) : ℝ), z.2),
          ⟨⟨?_, ?_⟩, abs_le.1 (not_lt.1 hs)⟩, hA.apply_add_int _ _ _⟩
        · push_cast
          linarith [Int.floor_le z.1]
        · push_cast
          linarith [Int.lt_floor_add_one z.1]
      rw [hGa]
      simp [vortex, max_eq_left (show 1 - |z.2| / 2 ≤ 0 by linarith)]
    · exact hG1 y hy'
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range a
    · obtain ⟨z, rfl⟩ := hy
      refine Tendsto.mono_left ?_ (hA.isLocalDiffeomorph.isOpenMap.nhds_le z)
      rw [hGa, tendsto_map'_iff, show G ∘ a = vortex from funext hGa]
      exact continuous_vortex.tendsto z
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds fun h' => hy (image_subset_range _ _ h')]
        with y' hy'
      exact (hGK y' hy').symm
  have hG0 : ∀ y : ↥Pᶜ, G (θ.symm y) ≠ 0 := fun y h0 => by
    by_cases hy : θ.symm y.1 ∈ range a
    · obtain ⟨z, hz⟩ := hy
      rw [← hz, hGa] at h0
      obtain ⟨hs, n, hn⟩ := vortex_eq_zero h0
      have hy' : θ (a (1 / 2, z.2)) = y := by
        rw [← θ.apply_symm_apply y.1, ← hz, show z = (1 / 2 + (n : ℝ), z.2) from Prod.ext hn rfl,
          hA.apply_add_int]
      rcases hs with hs | hs <;> rw [hs] at hy' <;> apply y.2
      · rwa [← hy', show θ (a (1 / 2, 1)) = p from (congrArg θ₂ h₁).trans (h₂' p (not_not.2 hpW))]
      · rwa [← hy', show θ (a (1 / 2, -1)) = q from
          (congrArg θ₂ (h₁' _ fun h' => hneg h'.1)).trans h₂]
    · exact one_ne_zero ((hG1 _ hy).symm.trans h0)
  let F : C(↥Pᶜ, Circle) := ⟨fun y => ⟨G (θ.symm y) / ‖G (θ.symm y)‖,
      mem_sphere_zero_iff_norm.2 (by simp [hG0 y])⟩,
    ((hGc.comp (θ.symm.continuous.comp continuous_subtype_val)).div
      (Complex.continuous_ofReal.comp (hGc.comp (θ.symm.continuous.comp
        continuous_subtype_val)).norm) fun y => by simp [hG0 y]).subtype_mk _⟩
  have key := congrArg (singularHomologyMap 1 F)
    (show loopCycleClass (Band.coreLoop hab.isBand_left hab.disjoint_left_marked) =
      loopCycleClass (Band.coreLoop hab.isBand_right hab.disjoint_right_marked) from hab.homologous)
  rw [singularHomologyMap_loopCycleClass, singularHomologyMap_loopCycleClass] at key
  have hlA : ∀ t, F (Band.coreLoop hA hab.disjoint_left_marked t) = circlePath t := fun t =>
    Subtype.ext (by
      show G (θ.symm (a (t, 0))) / ‖G (θ.symm (a (t, 0)))‖ = (Circle.exp (2 * π * t) : ℂ)
      rw [hθa, hGa, show vortex (↑t, 0) = (Circle.exp (2 * π * t) : ℂ) by simp [vortex],
        Circle.norm_coe]
      simp)
  have hlB : ∀ t, F (Band.coreLoop hab.isBand_right hab.disjoint_right_marked t) = 1 := fun t =>
    Subtype.ext (by
      show G (θ.symm (b (t, 0))) / ‖G (θ.symm (b (t, 0)))‖ = 1
      rw [hθb, hG1 _ (disjoint_right.1 hab.disjoint (mem_range_self _))]
      simp)
  exact loopCycleClass_turn_ne _ _ hlA hlB key

/-- A bounding pair on a connected surface has a subsurface that holds all or none of the marked
points. -/
theorem IsBoundingPair.exists_isPairSide_mem_iff [ConnectedSpace S.carrier]
    (hab : IsBoundingPair S.orientation P h a b) :
    ∃ W, IsPairSide h a b W ∧ ∃ inside : Bool, ∀ p ∈ P, p ∈ W ↔ inside = true := by
  obtain ⟨W, hW⟩ := hab.exists_isPairSide
  refine ⟨W, hW, ?_⟩
  rcases hab.points_mem_side hW with hs | hs
  · exact ⟨true, fun p hp => iff_of_true (hs hp) rfl⟩
  · exact ⟨false, fun p hp => iff_of_false (disjoint_left.1 hs hp) Bool.false_ne_true⟩

end Canon

end
