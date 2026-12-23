/-
The two sides of a cap of a filling.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Blocks
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two sides of a cap

In a filling of a ball the rim of a cap divides the sphere of the ball, with the two parts at the
cap on different sides and each other part on one of them.  So the parts form a tree: no two
parts of one colour both touch two parts of the other colour.

## Main results

* `NormalSurfaces.BallFilling.exists_cap_sides`: the two sides.
* `NormalSurfaces.BallFilling.eq_of_touch`: there is no cycle of four parts.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {R : Set X} {side : Bool → Set X}
  (F : BallFilling R side)

omit [T2Space X] in
/-- Two parts that meet another part are of one colour. -/
theorem colour_eq_of_touch {i j k : F.index} (hij : i ≠ j) (hik : i ≠ k)
    (hj : (F.block i ∩ F.block j).Nonempty) (hk : (F.block i ∩ F.block k).Nonempty) :
    F.colour j = F.colour k := by
  have h1 := F.colour_ne hij hj
  have h2 := F.colour_ne hik hk
  revert h1 h2
  cases F.colour i <;> cases F.colour j <;> cases F.colour k <;> simp

/-- A part without the rim of one of its caps is connected. -/
theorem isPreconnected_part_diff {i j : F.index} (hij : i ≠ j)
    (hne : (F.part i ∩ F.part j).Nonempty) : IsPreconnected (F.part i \ F.part j) := by
  have := F.finite
  have hr2 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [← Module.finrank_eq_rank]
  obtain ⟨φ, hφ, hφB, hφS⟩ := exists_isEmbedding_of_isBallPair (F.isBallPair_block i)
  obtain ⟨f, hf, hfK, hfΓ⟩ := exists_isEmbedding_of_isBallPair (F.isBallPair_cap i j hij hne)
  set S := F.block i ∩ (F.part i ∪ ⋃ k : {k // k ≠ i}, F.block i ∩ F.block k)
  have hKS : range f ⊆ φ '' {p | ‖p.1‖ = 1} := by
    rw [hφS, hfK]
    exact fun x hx => ⟨hx.1, .inr (mem_iUnion.2 ⟨⟨j, hij.symm⟩, hx⟩)⟩
  obtain ⟨g, hg, hgC, hfg, hun⟩ := Canon.exists_disc_complement hφ hf hKS
  rw [hφS] at hun
  -- the sphere without the cap is an open disc
  set U₀ := range g \ g '' {p | ‖p.1‖ = 1} with hU₀def
  have hU₀ : U₀ = S \ range f := by
    rw [← hun, union_sdiff_left]
    exact subset_antisymm (fun x hx => ⟨hx.1, fun h => hx.2 (hgC ▸ hfg ⟨h, hx.1⟩)⟩)
      fun x hx => ⟨hx.1, fun h => hx.2 (image_subset_range _ _ (hgC.symm.subset h))⟩
  have hU₀c : IsPreconnected U₀ := by
    have ho : IsPreconnected {p : Canon.planeDisc | ‖p.1‖ < 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected using 1
      ext v
      exact ⟨fun ⟨p, hp, e⟩ => e ▸ mem_ball_zero_iff.2 hp, fun hv =>
        ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
    convert ho.image g hg.continuous.continuousOn using 1
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h => hp ⟨p, h, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, fun ⟨q, hq, e⟩ =>
        (show ‖p.1‖ < 1 from hp).ne (hg.injective e ▸ hq)⟩
  let κ := {k // k ≠ i ∧ k ≠ j ∧ (F.block i ∩ F.block k).Nonempty}
  have hjne : (F.block i ∩ F.block j).Nonempty :=
    hne.mono (inter_subset_inter (F.part_subset_block i) (F.part_subset_block j))
  have hoff : ∀ k : κ, Disjoint (F.block j) (F.block k.1) := fun k =>
    F.disjoint_block_of_colour (Ne.symm k.2.2.1)
      (F.colour_eq_of_touch hij (Ne.symm k.2.1) hjne k.2.2.2)
  have hpre := isPreconnected_of_union_iUnion
    (A := ((↑) : U₀ → X) ⁻¹' F.part i)
    (D := fun k : κ => ((↑) : U₀ → X) ⁻¹' (F.block i ∩ F.block k.1))
    ((F.isClosed_part i).preimage continuous_subtype_val)
    (fun k => ((F.isBallPair_block i).isClosed.inter
      (F.isBallPair_block k.1).isClosed).preimage continuous_subtype_val)
    (fun k l hkl => ((F.disjoint_block_of_colour (fun e => hkl (Subtype.ext e))
      (F.colour_eq_of_touch (Ne.symm k.2.1) (Ne.symm l.2.1) k.2.2.2 l.2.2.2)).mono
      inter_subset_right inter_subset_right).preimage _)
    (fun k => ?_) ?_
  · have himg := hpre.image (Subtype.val) continuous_subtype_val.continuousOn
    convert himg using 1
    rw [Subtype.image_preimage_coe, hU₀, hfK]
    ext x
    constructor
    · exact fun hx => ⟨⟨⟨F.part_subset_block i hx.1, .inl hx.1⟩, fun h => hx.2
        ((F.block_inter j).subset ⟨h.2, F.part_subset i hx.1⟩)⟩, hx.1⟩
    · exact fun hx => ⟨hx.2, fun h => hx.1.2 ⟨F.part_subset_block i hx.2, F.part_subset_block j h⟩⟩
  · have hkne := F.part_inter_nonempty (Ne.symm k.2.1) k.2.2.2
    have hrim := isConnected_rim hr2 (F.isBallPair_cap i k.1 (Ne.symm k.2.1) hkne)
    have hsub : F.block i ∩ F.block k.1 ∩ (F.part i ∩ F.part k.1) ⊆ U₀ := fun x hx => by
      rw [hU₀, hfK]
      exact ⟨⟨hx.1.1, .inl hx.2.1⟩, fun h => disjoint_left.1 (hoff k) h.2 hx.1.2⟩
    have hval : Subtype.val '' ((((↑) : U₀ → X) ⁻¹' (F.block i ∩ F.block k.1)) ∩
        ((↑) : U₀ → X) ⁻¹' F.part i) = F.block i ∩ F.block k.1 ∩ (F.part i ∩ F.part k.1) := by
      rw [← preimage_inter, Subtype.image_preimage_coe]
      refine subset_antisymm (fun x hx => ⟨hx.2.1, hx.2.2,
        (F.block_inter k.1).subset ⟨hx.2.1.2, F.part_subset i hx.2.2⟩⟩)
        fun x hx => ⟨hsub hx, hx.1, hx.2.1⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hrim.nonempty
      exact ⟨⟨x, hsub hx⟩, hx.1, hx.2.1⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image, hval]
      exact hrim.isPreconnected
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert hU₀c using 1
    refine subset_antisymm (Subtype.coe_image_subset _ _) fun x hx => ⟨⟨x, hx⟩, ?_, rfl⟩
    have hxS := hU₀.subset hx
    rcases hxS.1.2 with h | h
    · exact .inl h
    · obtain ⟨⟨k, hk⟩, hxk⟩ := mem_iUnion.1 h
      exact .inr (mem_iUnion.2 ⟨⟨k, hk, fun e => hxS.2 (hfK.superset (e ▸ hxk)), x, hxk⟩, hxk⟩)

/-- **The rim of a cap divides the sphere**, with the two parts at the cap on different sides. -/
theorem exists_cap_sides (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) univ R) {i j : F.index}
    (hij : i ≠ j)
    (hne : (F.part i ∩ F.part j).Nonempty) :
    ∃ D D' : Set X, IsClosed D ∧ IsClosed D' ∧ D ∪ D' = R ∧ D ∩ D' ⊆ F.part i ∩ F.part j ∧
      F.part i ⊆ D ∧ F.part j ⊆ D' ∧
      ∀ k, k ≠ i → k ≠ j → F.part k ⊆ D ∧ Disjoint (F.part k) D' ∨
        F.part k ⊆ D' ∧ Disjoint (F.part k) D := by
  have := F.finite
  obtain ⟨e⟩ := nonempty_rim_homeomorph hW
  rw [univ_inter] at e
  set Γ := F.part i ∩ F.part j
  obtain ⟨f, hf, hfK, hfΓ⟩ := exists_isEmbedding_of_isBallPair (F.isBallPair_cap i j hij hne)
  rw [inter_eq_right.2 (inter_subset_inter (F.part_subset_block i) (F.part_subset_block j))] at hfΓ
  let l := Complex.orthonormalBasisOneI.repr
  let γ : Circle → X := fun z => f ⟨l z, mem_closedBall_zero_iff.2
    ((l.norm_map _).trans (Circle.norm_coe z)).le⟩
  have hγ : Continuous γ := hf.continuous.comp
    ((l.continuous.comp continuous_subtype_val).subtype_mk _)
  have hγi : Function.Injective γ := fun z w h => Subtype.ext
    (l.injective (congrArg Subtype.val (hf.injective h)))
  have hγr : range γ = Γ := by
    rw [show Γ = f '' {p | ‖p.1‖ = 1} from hfΓ.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨l z, mem_closedBall_zero_iff.2 ((l.norm_map _).trans (Circle.norm_coe z)).le⟩,
        (l.norm_map _).trans (Circle.norm_coe z), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨l.symm p.1, mem_sphere_zero_iff_norm.2 ((l.symm.norm_map _).trans hp)⟩, ?_⟩
      simp [γ]
  obtain ⟨f₁, f₂, hf₁, hf₂, hf₁C, hf₂C, hint, hun⟩ := Canon.exists_discs_of_homeomorph_sphere e hγ
    hγi (hγr ▸ inter_subset_left.trans (F.part_subset i))
  rw [hγr] at hf₁C hf₂C hint
  have : CompactSpace Canon.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl₁ := (isCompact_range hf₁.continuous).isClosed
  have hcl₂ := (isCompact_range hf₂.continuous).isClosed
  have hside : ∀ {P : Set X}, IsPreconnected P → P ⊆ R → Disjoint P Γ →
      P ⊆ range f₁ ∧ Disjoint P (range f₂) ∨ P ⊆ range f₂ ∧ Disjoint P (range f₁) :=
    fun hP hPR hd => by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hP _ _ hcl₁ hcl₂
      (hPR.trans hun.superset) (eq_empty_of_forall_notMem fun x hx =>
        disjoint_left.1 hd hx.1 (hint hx.2))).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hd hx (hint ⟨h hx, hx'⟩)
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hd hx (hint ⟨hx', h hx⟩)
  have hother : ∀ k, k ≠ i → k ≠ j → Disjoint (F.part k) Γ := fun k hki hkj => by
    have hc := F.colour_ne hij (hne.mono
      (inter_subset_inter (F.part_subset_block i) (F.part_subset_block j)))
    by_cases h : F.colour k = F.colour i
    · exact (F.disjoint_part k i hki h).mono_right inter_subset_left
    · refine (F.disjoint_part k j hkj ?_).mono_right inter_subset_right
      revert h hc
      cases F.colour k <;> cases F.colour i <;> cases F.colour j <;> simp
  have hP : ∀ {p q : F.index}, p ≠ q → F.part p ∩ F.part q = Γ →
      F.part p ⊆ range f₁ ∨ F.part p ⊆ range f₂ := fun {p q} hpq he => by
    have hcov : F.part p ⊆ F.part p \ F.part q ∪ Γ := fun x hx => (em (x ∈ F.part q)).symm.imp
      (fun h => ⟨hx, h⟩) fun h => he ▸ ⟨hx, h⟩
    refine (hside (F.isPreconnected_part_diff hpq (he ▸ hne)) (sdiff_subset.trans (F.part_subset p))
      (disjoint_left.2 fun x hx hx' => hx.2 (he.symm.subset hx').2)).imp (fun h => hcov.trans ?_)
      fun h => hcov.trans ?_
    · exact union_subset h.1 (hf₁C.superset.trans (image_subset_range _ _))
    · exact union_subset h.1 (hf₂C.superset.trans (image_subset_range _ _))
  -- both parts are not on one side
  have hboth : ∀ {g : Canon.planeDisc → X} {D : Set X}, IsEmbedding g →
      g '' {p | ‖p.1‖ = 1} = Γ → range g ⊆ R → range g ∩ D ⊆ Γ →
      ¬(F.part i ⊆ D ∧ F.part j ⊆ D) := by
    intro g D hg hgΓ hgR hgD hb
    obtain ⟨x, hx⟩ := hne
    have hO : IsClosed (⋃ k : {k // k ≠ i ∧ k ≠ j}, F.part k) :=
      isClosed_iUnion_of_finite fun k => F.isClosed_part k.1
    have hxO : x ∉ ⋃ k : {k // k ≠ i ∧ k ≠ j}, F.part k := fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hother k.1 k.2.1 k.2.2) hk hx
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 (subset_closure_diff_of_isEmbedding hg
      (image_subset_range _ _ (hgΓ.superset hx))) _ hO.isOpen_compl hxO
    obtain ⟨k, hk⟩ := mem_iUnion.1 (F.iUnion_part_eq.superset (hgR hy.1))
    refine hy.2 (hgΓ.superset (hgD ⟨hy.1, ?_⟩))
    by_cases hki : k = i
    · exact hb.1 (hki ▸ hk)
    by_cases hkj : k = j
    · exact hb.2 (hkj ▸ hk)
    exact absurd (mem_iUnion.2 ⟨⟨k, hki, hkj⟩, hk⟩) hyO
  have hk : ∀ k, k ≠ i → k ≠ j → F.part k ⊆ range f₁ ∧ Disjoint (F.part k) (range f₂) ∨
      F.part k ⊆ range f₂ ∧ Disjoint (F.part k) (range f₁) := fun k hki hkj =>
    hside (F.isConnected_part k).isPreconnected (F.part_subset k) (hother k hki hkj)
  rcases hP hij rfl with hi | hi <;> rcases hP hij.symm (inter_comm _ _) with hj | hj
  · exact absurd ⟨hi, hj⟩ (hboth hf₂ hf₂C (hun ▸ subset_union_right) (inter_comm _ _ ▸ hint))
  · exact ⟨_, _, hcl₁, hcl₂, hun, hint, hi, hj, hk⟩
  · exact ⟨_, _, hcl₂, hcl₁, union_comm _ _ ▸ hun, inter_comm _ _ ▸ hint, hi, hj,
      fun k hki hkj => (hk k hki hkj).symm⟩
  · exact absurd ⟨hi, hj⟩ (hboth hf₁ hf₁C (hun ▸ subset_union_left) hint)

/-- **No cycle of four parts**: two parts of one colour do not both touch two others. -/
theorem eq_of_touch (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) univ R) {i k p q : F.index}
    (hik : F.colour i = F.colour k) (hpq : F.colour p = F.colour q) (hne : i ≠ k)
    (hip : (F.part i ∩ F.part p).Nonempty) (hiq : (F.part i ∩ F.part q).Nonempty)
    (hkp : (F.part k ∩ F.part p).Nonempty) (hkq : (F.part k ∩ F.part q).Nonempty)
    (hc : F.colour i ≠ F.colour p) : p = q := by
  by_contra hpq'
  obtain ⟨D, D', -, -, -, hDD, hi, hp, hk⟩ :=
    F.exists_cap_sides hW (fun e => hc (congrArg F.colour e)) hip
  have hqi : q ≠ i := fun e => hc (e ▸ hpq).symm
  have hkp' : k ≠ p := fun e => hc (hik.trans (congrArg F.colour e))
  obtain ⟨x, hx⟩ := hiq
  obtain ⟨y, hy⟩ := hkp
  obtain ⟨z, hz⟩ := hkq
  rcases hk q hqi (Ne.symm hpq') with h | h
  · rcases hk k hne.symm hkp' with h' | h'
    · exact disjoint_left.1 h'.2 hy.1 (hp hy.2)
    · exact disjoint_left.1 h'.2 hz.1 (h.1 hz.2)
  · exact disjoint_left.1 h.2 hx.2 (hi hx.1)

end NormalSurfaces.BallFilling
