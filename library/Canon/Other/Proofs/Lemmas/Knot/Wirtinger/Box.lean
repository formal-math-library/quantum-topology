import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperRegion

/-!
# Boxes in the complement of a link

A box over a small square of the coordinates of a frame is an open set of the complement that is
simply connected, in which two points are joined by a path that is straight in the coordinates.
Boxes exist in every neighbourhood of a point over the centre of the frame.

## Main results

* `Canon.PlaneFrame.exists_box`: boxes exist in every neighbourhood.
* `Canon.Link.groundPoint_push`, `Canon.Link.eventually_push_mem`: small horizontal moves across
  a strand.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

/-- An affine function of the unit interval with values of one sign at the ends does not vanish. -/
lemma lineMap_ne_zero_of_mul_pos {a b : ℝ} (h : 0 < a * b) (τ : I) :
    AffineMap.lineMap a b (τ : ℝ) ≠ 0 := by
  rw [AffineMap.lineMap_apply_ring']
  intro h0
  have h1 := τ.2.1
  have h2 := τ.2.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · nlinarith [lt_min ha hb, mul_nonneg h1 (sub_nonneg.2 (min_le_right a b)),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (min_le_left a b))]
  · nlinarith [max_lt ha hb, mul_nonneg h1 (sub_nonneg.2 (le_max_right a b)),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (le_max_left a b))]

namespace Link

variable (L : Link)

/-- A box of a frame: an open simply connected set of the complement with continuous coordinates
over a square. -/
structure Box (F : PlaneFrame) where
  /-- The points of the box. -/
  carrier : Set ↥L.complement
  /-- The coordinates. -/
  coord : ↥L.complement → ℝ × ℝ
  /-- Half the side of the square. -/
  radius : ℝ
  radius_pos : 0 < radius
  isOpen : IsOpen carrier
  isSimplyConnected : IsSimplyConnected carrier
  continuousOn : ContinuousOn coord carrier
  coord_mem : ∀ p ∈ carrier, coord p ∈ F.square radius
  map_coord : ∀ p ∈ carrier, F.map (coord p) = groundPoint p.1
  joined : ∀ p ∈ carrier, ∀ p' ∈ carrier, ∃ γ : Path p p', ∀ τ,
    γ τ ∈ carrier ∧ coord (γ τ) = AffineMap.lineMap (coord p) (coord p') (τ : ℝ)
  exists_coord : ∀ x ∈ F.square radius, ∃ p ∈ carrier, coord p = x

/-- A vector of the plane turned a right angle to the left. -/
def turnLeft (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- A move of size `u` to the left of component `i` at parameter `t`, at constant height. -/
def push (i : Fin L.numComponents) (t u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (groundPoint q + u • turnLeft (deriv (L.shadow i) t), q 2)

lemma groundPoint_push (i : Fin L.numComponents) (t u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    groundPoint (L.push i t u q) = groundPoint q + u • turnLeft (deriv (L.shadow i) t) :=
  (groundPoint_planeHeightHomeomorph _).1

lemma planeCross_turnLeft_pos {v : ℝ × ℝ} (h : v ≠ 0) : 0 < planeCross v (turnLeft v) := by
  simp only [planeCross, turnLeft]
  rcases eq_or_ne v.1 0 with h1 | h1
  · nlinarith [mul_self_pos.2 (show v.2 ≠ 0 from fun h2 => h (Prod.ext h1 h2))]
  · nlinarith [mul_self_pos.2 h1, mul_self_nonneg v.2]

@[simp] lemma push_zero (i : Fin L.numComponents) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    L.push i t 0 q = q := by
  rw [push, zero_smul, add_zero]
  exact planeHeightHomeomorph.apply_symm_apply q

@[fun_prop]
lemma continuous_push (i : Fin L.numComponents) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun u => L.push i t u q := by
  unfold push; fun_prop

lemma eventually_push_mem {i : Fin L.numComponents} {t : ℝ} {O : Set ↥L.complement}
    (hO : IsOpen O) {q : ↥L.complement} (hq : q ∈ O) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∃ h : L.push i t u q.1 ∈ L.complement,
      (⟨_, h⟩ : ↥L.complement) ∈ O := by
  have := (L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val O hO).mem_nhds
    (mem_image_of_mem Subtype.val hq)
  filter_upwards [(L.continuous_push i t q.1).continuousAt.preimage_mem_nhds
    (by simpa using this)] with u ⟨p, hp, hpu⟩
  have hpu : (p : EuclideanSpace ℝ (Fin 3)) = L.push i t u q.1 := hpu
  exact ⟨hpu ▸ p.2, Eq.mp (congrArg (· ∈ O) (Subtype.ext hpu)) hp⟩

end Link

namespace PlaneFrame

variable (F : PlaneFrame)

lemma center_mem_square {ρ : ℝ} (hρ : 0 < ρ) : (F.fstTime, F.sndTime) ∈ F.square ρ :=
  F.mem_square_of_pos (by simpa using hρ)

lemma square_mono {r ρ : ℝ} (h : r ≤ ρ) : F.square r ⊆ F.square ρ :=
  prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
    (Ioo_subset_Ioo (by linarith) (by linarith))

/-- There are boxes in every neighbourhood of a point over the centre, and the coordinates of a
point of a box are the only ones in a fixed square. -/
theorem exists_box (L : Link) : ∃ r₀ > 0, ∀ q : ↥L.complement,
    groundPoint q.1 = F.fst F.fstTime → ∀ O ∈ 𝓝 q, ∀ ρ > 0, ∃ B : L.Box F,
      q ∈ B.carrier ∧ B.carrier ⊆ O ∧ B.radius ≤ ρ ∧ B.coord q = (F.fstTime, F.sndTime) ∧
        ∀ p ∈ B.carrier, ∀ x ∈ F.square r₀, F.map x = groundPoint p.1 → B.coord p = x := by
  obtain ⟨r₀, hr₀, e, hsrc, he⟩ := F.exists_chart
  refine ⟨r₀, hr₀, fun q hq O hO ρ hρ => ?_⟩
  have inj : ∀ p ∈ e.source, ∀ x ∈ F.square r₀, F.map x = groundPoint (e p) → p.1 = x := by
    intro p hp x hx hxp
    have hx' : (x, p.2) ∈ e.source := hsrc ▸ mk_mem_prod hx (mem_univ _)
    have h : e (x, p.2) = e p := planeHeightHomeomorph.symm.injective <| by
      refine Prod.ext ?_ ((he _ hx').2.trans (he p hp).2.symm)
      exact ((he _ hx').1).trans hxp
    exact (congrArg Prod.fst (e.injOn hx' hp h)).symm
  set c : (ℝ × ℝ) × ℝ := ((F.fstTime, F.sndTime), q.1 2)
  have hc : c ∈ e.source := hsrc ▸ mk_mem_prod (F.center_mem_square hr₀) (mem_univ _)
  have hec : e c = q.1 := planeHeightHomeomorph.symm.injective <| by
    refine Prod.ext ?_ (he c hc).2
    refine ((he c hc).1).trans ?_
    show F.map (F.fstTime, F.sndTime) = groundPoint q.1
    rw [F.map_fst_axis, hq]
  have hW : Subtype.val '' O ∈ 𝓝 q.1 :=
    L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val.image_mem_nhds hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (e.open_source.mem_nhds hc)
    ((e.continuousAt hc).preimage_mem_nhds (hec.symm ▸ hW)))
  set r := min ε ρ
  have hr : 0 < r := lt_min hε hρ
  set S : Set ((ℝ × ℝ) × ℝ) := F.square r ×ˢ Ioo (q.1 2 - r) (q.1 2 + r)
  have hS : ∀ p ∈ S, p ∈ e.source ∧ e p ∈ Subtype.val '' O := by
    intro p hp
    refine hball ?_
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
    have := min_le_left ε ρ
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, c]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hSopen : IsOpen S := (F.isOpen_square r).prod isOpen_Ioo
  have hSc : Convex ℝ S := ((convex_Ioo _ _).prod (convex_Ioo _ _)).prod (convex_Ioo _ _)
  have hcS : c ∈ S := ⟨F.center_mem_square hr, by simp [c, hr], by simp [c, hr]⟩
  let N : Set ↥L.complement := Subtype.val ⁻¹' (e '' S)
  have hSX : e '' S ⊆ L.complement := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨o, _, ho⟩ := (hS p hp).2
    exact ho ▸ o.2
  have hNO : N ⊆ O := fun p hp => by
    obtain ⟨x, hx, hxp⟩ := hp
    obtain ⟨o, ho, hop⟩ := (hS x hx).2
    rwa [← Subtype.ext (hop.trans hxp)]
  have hsymm : ∀ p ∈ N, e.symm p.1 ∈ S ∧ e (e.symm p.1) = p.1 := by
    rintro p ⟨x, hx, hxp⟩
    rw [← hxp, e.left_inv (hS x hx).1]
    exact ⟨hx, rfl⟩
  have hsc : IsSimplyConnected N := by
    refine Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hSX]
    have : ContractibleSpace ↥S := hSc.contractibleSpace ⟨c, hcS⟩
    exact (e.homeomorphOfImageSubsetSource (fun p hp => (hS p hp).1) rfl).toHomotopyEquiv
      |>.simplyConnectedSpace_iff.1 inferInstance
  refine ⟨{ carrier := N
            coord := fun p => (e.symm p.1).1
            radius := r
            radius_pos := hr
            isOpen := (e.isOpen_image_of_subset_source hSopen fun p hp => (hS p hp).1).preimage
              continuous_subtype_val
            isSimplyConnected := hsc
            continuousOn := continuous_fst.comp_continuousOn
              (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun p hp => by
                obtain ⟨x, hx, hxp⟩ := hp
                exact hxp ▸ e.map_source (hS x hx).1)
            coord_mem := fun p hp => (hsymm p hp).1.1
            map_coord := fun p hp => by
              rw [← (he _ (hS _ (hsymm p hp).1).1).1, (hsymm p hp).2]
            joined := ?_
            exists_coord := ?_ }, ⟨c, hcS, hec⟩, hNO, min_le_right _ _, ?_, ?_⟩
  · intro p hp p' hp'
    let g : I → (ℝ × ℝ) × ℝ := fun τ => AffineMap.lineMap (e.symm p.1) (e.symm p'.1) (τ : ℝ)
    have hg : ∀ τ, g τ ∈ S := fun τ => hSc.lineMap_mem (hsymm p hp).1 (hsymm p' hp').1 τ.2
    refine ⟨{ toFun := fun τ => ⟨e (g τ), hSX (mem_image_of_mem e (hg τ))⟩
              continuous_toFun := (e.continuousOn.comp_continuous
                (AffineMap.lineMap_continuous.comp continuous_subtype_val)
                fun τ => (hS _ (hg τ)).1).subtype_mk _
              source' := Subtype.ext (by simpa [g] using (hsymm p hp).2)
              target' := Subtype.ext (by simpa [g] using (hsymm p' hp').2) },
      fun τ => ⟨mem_image_of_mem e (hg τ), ?_⟩⟩
    show (e.symm (e (g τ))).1 = _
    rw [e.left_inv (hS _ (hg τ)).1]
    exact ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toLinearMap.toAffineMap.apply_lineMap _ _ _)
  · intro x hx
    have hxS : (x, q.1 2) ∈ S := ⟨hx, by simp [hr], by simp [hr]⟩
    exact ⟨⟨_, hSX (mem_image_of_mem e hxS)⟩, mem_image_of_mem e hxS, by
      show (e.symm (e (x, q.1 2))).1 = x
      rw [e.left_inv (hS _ hxS).1]⟩
  · show (e.symm q.1).1 = _
    rw [← hec, e.left_inv hc]
  · intro p hp x hx hxp
    exact inj _ (hS _ (hsymm p hp).1).1 x hx (by rwa [(hsymm p hp).2])

end PlaneFrame

end Canon
