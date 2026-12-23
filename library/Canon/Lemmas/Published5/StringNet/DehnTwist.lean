import Canon.Lemmas.Published5.StringNet.CollarMap

/-!
# Dehn twists along collars

A surface can be twisted along its collars: a band of each collar is turned once against the rest.

## Main definitions and results

* `Published5.StringNet.dehnTwist`: the twist of the cylinder.
* `Published5.StringNet.Collars.twist`: the twist of a surface along its collars.
* `Published5.StringNet.Collars.isSurfaceEmbedding_twist`: it is an embedding of surfaces.
* `Published5.StringNet.Collars.exists_agreeOutside_twist`: twisted graphs have the same legs.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

/-- The angle by which the circle at a height is turned: it grows from `0` to a full turn. -/
noncomputable def twistAngle (y : ℝ) : ℝ :=
  min 1 (max 0 (8 * y + -(1 / 2)))

/-- A **Dehn twist** of the cylinder: the circles below the height `1 / 16` stay, those above the
height `3 / 16` are turned once, and those between them in proportion to the height. -/
noncomputable def dehnTwist (x : Cylinder) : Cylinder :=
  (x.1 + (twistAngle x.2 : AddCircle (1 : ℝ)), x.2)

/-- Outside a band nothing moves. -/
theorem dehnTwist_of_not_mem {x : Cylinder} (h : x.2 ∉ Icc (1 / 16 : ℝ) (3 / 16)) :
    dehnTwist x = x := by
  have hx : twistAngle x.2 = 0 ∨ twistAngle x.2 = 1 := by
    rcases lt_or_ge x.2 (1 / 16) with h' | h'
    · exact .inl (by rw [twistAngle, max_eq_left (by linarith), min_eq_right zero_le_one])
    · have : 3 / 16 < x.2 := not_le.1 fun h'' => h ⟨h', h''⟩
      exact .inr (min_eq_left (le_max_of_le_right (by linarith)))
  refine Prod.ext ?_ rfl
  change x.1 + (twistAngle x.2 : AddCircle (1 : ℝ)) = x.1
  rcases hx with h | h
  · rw [h, AddCircle.coe_zero, add_zero]
  · rw [h, AddCircle.coe_period, add_zero]

/-- **Dehn twists preserve the oriented cylinder.** -/
theorem isSurfaceEmbedding_dehnTwist :
    IsSurfaceEmbedding orientation orientation dehnTwist := by
  classical
  have hc : Continuous twistAngle := by unfold twistAngle; fun_prop
  obtain ⟨A, -, hA⟩ : HasPieces (fun _ => True) twistAngle :=
    .min (.of_affine (α := 0) (β := 1) trivial fun y => by ring)
      (.max (.of_affine (α := 0) (β := 0) trivial fun y => by ring)
        (.of_affine (α := 8) trivial fun _ => rfl))
  have h : ∀ p q : ℝ, ∃ a : ℂ →ᵃ[ℝ] ℂ, LinearMap.det a.linear = 1 ∧
      ∀ z, a z = ⟨z.re + (p * z.im + q), z.im⟩ := fun p q => by
    refine ⟨(Complex.reLm.smulRight (⟨1, 0⟩ : ℂ) +
      Complex.imLm.smulRight (⟨p, 1⟩ : ℂ)).toAffineMap + AffineMap.const ℝ ℂ ⟨q, 0⟩, ?_,
        fun z => ?_⟩
    · rw [det_eq_cross]
      simp [cross]
    · apply Complex.ext
      · simp
        ring
      · simp
  choose a hdet ha using h
  have hq : Continuous fun x : Cylinder => (twistAngle x.2 : AddCircle (1 : ℝ)) :=
    (AddCircle.continuous_mk' 1).comp (hc.comp continuous_snd)
  refine isSurfaceEmbedding_of_lift (F := fun z => ⟨z.re + twistAngle z.im, z.im⟩)
    ((continuous_fst.add hq).prodMk continuous_snd) (fun x y h => ?_)
    (Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_re.add
      (hc.comp Complex.continuous_im)).prodMk Complex.continuous_im)) (fun _ => rfl)
    fun z => ⟨univ, Filter.univ_mem, A.image fun p => a p.1 p.2, fun b hb => ?_, fun w _ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    change x.2 = y.2 at h₂
    change x.1 + (twistAngle x.2 : AddCircle (1 : ℝ)) = y.1 + (twistAngle y.2 : _) at h₁
    rw [h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) h₂
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
    rw [hdet]
    exact one_pos
  · obtain ⟨p, hp, h⟩ := hA w.im
    exact ⟨_, Finset.mem_image_of_mem _ hp, by rw [ha, h]⟩

namespace Collars

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {A : Type}
  (c : Collars σ A)

/-- The **twist of a surface along its collars**. -/
noncomputable def twist : S → S :=
  c.extend fun _ => dehnTwist

/-- The bands that are turned. -/
def twistBand : Set S :=
  ⋃ a, c.map a '' {x | x.2 ∈ Icc (1 / 16 : ℝ) (3 / 16)}

theorem twist_of_not_mem {x : S} (h : x ∉ c.twistBand ∨ c.twist x ∉ c.twistBand) :
    c.twist x = x := by
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
  · have e : c.twist (c.map a y) = c.map a (dehnTwist y) := c.extend_map _ a y
    rw [e, dehnTwist_of_not_mem fun hy => ?_]
    rcases h with h | h
    · exact h (mem_iUnion.2 ⟨a, y, hy, rfl⟩)
    · exact h (mem_iUnion.2 ⟨a, dehnTwist y, hy, e.symm⟩)
  · exact c.extend_of_forall _ hx

theorem isCompact_twistBand [Finite A] : IsCompact c.twistBand :=
  isCompact_iUnion fun a => (isCompact_annulus _ _).image (c.isSurfaceEmbedding a).continuous

theorem twistBand_subset : c.twistBand ⊆ c.interior := by
  refine iUnion_subset fun a => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (c.map_mem_interior a x).2 (lt_of_lt_of_le (by norm_num) hx.1)

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Finite A]

theorem isSurfaceEmbedding_twist : IsSurfaceEmbedding σ σ c.twist :=
  c.isSurfaceEmbedding_extend (fun _ => isSurfaceEmbedding_dehnTwist) fun _ _ h =>
    dehnTwist_of_not_mem fun h' => by linarith [h'.2]

/-- A twisted graph has the same legs. -/
theorem exists_agreeOutside_twist {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {U : Set S} (G : ColouredGraph C σ U) {L : GraphData C S}
    (h : ∃ K ⊆ c.interior, IsCompact K ∧ G.AgreeOutside L K) :
    ∃ K ⊆ c.interior, IsCompact K ∧ (mapData c.twist G.toGraphData).AgreeOutside L K := by
  have := σ.t2Space
  obtain ⟨K, hK, hKc, h⟩ := h
  exact ⟨c.twistBand ∪ K, union_subset c.twistBand_subset hK, c.isCompact_twistBand.union hKc,
    AgreeOutside.trans (agreeOutside_mono subset_union_left (agreeOutside_mapData G
      c.isSurfaceEmbedding_twist.continuous continuous_id c.isCompact_twistBand.isClosed
      (fun _ h => c.twist_of_not_mem (.inr h)) fun _ h => c.twist_of_not_mem (.inl h)))
        (agreeOutside_mono subset_union_right h)⟩

end Collars

end Published5.StringNet
