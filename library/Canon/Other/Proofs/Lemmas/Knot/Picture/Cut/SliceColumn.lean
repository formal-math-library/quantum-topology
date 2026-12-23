import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CalmOutside
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints

/-!
# The slices during a column

The moving link of the slices during a column crosses the rim cleanly and is calm outside the
disc. The motion of a cut of the column carries the numbered ends at the disc to numbered ends of
every slice in between.

## Main results

* `LinkCobordism.IsSliceFamily.crossesCleanly`, `LinkCobordism.IsSliceFamily.isCalmOutside`;
* `LinkCobordism.ColumnCut.isRimList_at`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {F : CurveFamily}

section

variable (hF : T.IsSliceFamily a b F) (hcol : T.IsColumn c r a b)
include hF hcol

omit hcol in
private theorem mem_Icc_time {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : a + τ * (b - a) ∈ Icc a b :=
  ⟨by nlinarith [hF.1, hτ.1], by nlinarith [hF.1, hτ.2]⟩

omit hcol in
/-- A velocity of a slice is a horizontal tangent vector. -/
private theorem velocity_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (s : ℝ) :
    ((deriv ((F.link hτ).curve i) s, 0) : SpaceTime) ∈
        tangentSpan T.carrier ((F.link hτ).curve i s, a + τ * (b - a)) ∧
      shadowPoint (deriv ((F.link hτ).curve i) s, (0 : ℝ)) = partialParam (F.plane i) (τ, s) := by
  refine ⟨let ⟨_, _, hw⟩ := (hF.2 τ hτ).2 i s; (mem_tangentSpan_of_isPositiveFrame T hw).2, ?_⟩
  rw [← CurveFamily.deriv_link_shadow hτ i s]
  have hd := (((F.link hτ).smooth i).differentiable (by simp) s).hasDerivAt
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv.symm

omit hcol in
private theorem curve_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (s : ℝ) :
    (((F.link hτ).curve i s, a + τ * (b - a)) : SpaceTime) ∈ T.carrier ∧
      shadowPoint ((F.link hτ).curve i s, a + τ * (b - a)) = F.plane i (τ, s) :=
  ⟨(hF.2 τ hτ).1.ge (mem_iUnion.2 ⟨i, s, rfl⟩), congrFun (CurveFamily.link_shadow hτ i) s⟩

/-- The slices cross the rim of a column cleanly. -/
theorem IsSliceFamily.crossesCleanly : F.CrossesCleanly c r := by
  refine ⟨fun τ hτ i s hs h0 => ?_, fun τ hτ i s hs q hq => ?_⟩ <;>
    obtain ⟨hp, hsh⟩ := curve_mem hF hτ i s
  · obtain ⟨hv, hsv⟩ := velocity_mem hF hτ i s
    rw [CurveFamily.sqDist, ← hsh] at hs
    refine (F.link hτ).deriv_ne_zero i s (congrArg Prod.fst
      (hcol.rim_transverse _ hp (mem_Icc_time hF hτ) hs _ hv rfl ?_))
    rw [CurveFamily.radialSpeed, ← hsh, ← hsv] at h0
    exact h0
  · obtain ⟨hq', hsh'⟩ := curve_mem hF hτ q.1 q.2
    rw [CurveFamily.sqDist, ← hsh] at hs
    exact (F.link hτ).eq_imp _ _ _ _ (congrArg Prod.fst (hcol.rim_injective _ hp _ hq'
      (mem_Icc_time hF hτ) hs rfl (hsh.trans (hq.trans hsh'.symm))))

/-- The slices are calm outside the disc of a column. -/
theorem IsSliceFamily.isCalmOutside : F.IsCalmOutside c r := fun τ hτ p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := hcol.generic_outside _ (mem_Icc_time hF hτ)
  have hX : ∀ {q : Fin F.numComponents × ℝ}, F.plane q.1 (τ, q.2) = F.plane p.1 (τ, p.2) →
      (((F.link hτ).curve q.1 q.2, a + τ * (b - a)) : SpaceTime) ∈
        {x ∈ T.carrier | x.2 = a + τ * (b - a) ∧ shadowPoint x ∈ (openRoundDisc c r)ᶜ} :=
    fun {q} hq => by
      refine ⟨(curve_mem hF hτ q.1 q.2).1, rfl, fun h => ?_⟩
      rw [(curve_mem hF hτ q.1 q.2).2, hq] at h
      exact (show F.sqDist c p.1 (τ, p.2) < r ^ 2 from h).not_ge hp
  have hne : ∀ (q : Fin F.numComponents × ℝ),
      ((deriv ((F.link hτ).curve q.1) q.2, 0) : SpaceTime) ≠ 0 := fun q h =>
    (F.link hτ).deriv_ne_zero q.1 q.2 (congrArg Prod.fst h)
  have hdist : ∀ {x y : Fin F.numComponents × ℝ}, ¬SameParam x y →
      (((F.link hτ).curve x.1 x.2, a + τ * (b - a)) : SpaceTime) ≠
        ((F.link hτ).curve y.1 y.2, a + τ * (b - a)) := fun h e =>
    h ((F.link hτ).eq_imp _ _ _ _ (congrArg Prod.fst e))
  have hsh : ∀ {x y : Fin F.numComponents × ℝ}, F.plane x.1 (τ, x.2) = F.plane y.1 (τ, y.2) →
      shadowPoint ((F.link hτ).curve x.1 x.2, a + τ * (b - a)) =
        shadowPoint ((F.link hτ).curve y.1 y.2, a + τ * (b - a)) := fun h =>
    (curve_mem hF hτ _ _).2.trans (h.trans (curve_mem hF hτ _ _).2.symm)
  refine ⟨fun h0 => hne p ?_, fun q hq h0 => ?_, fun q q' hq hq' => by_contra fun hne' => ?_⟩
  · obtain ⟨hv, hsv⟩ := velocity_mem hF hτ p.1 p.2
    exact (h₁ _ (hX rfl)).2 _ hv rfl (hsv.trans h0)
  · obtain ⟨hv, hsv⟩ := velocity_mem hF hτ p.1 p.2
    obtain ⟨hw, hsw⟩ := velocity_mem hF hτ q.1 q.2
    rw [CurveFamily.cross, ← hsv, ← hsw] at h0
    rcases h₂ _ (hX rfl) _ (hX hq.1.symm) (hsh hq.1) (hdist hq.2) _ hv _ hw rfl rfl h0 with e | e
    exacts [hne p e, hne q e]
  · rcases h₃ _ (hX rfl) _ (hX hq.1.symm) _ (hX hq'.1.symm) (hsh hq.1) (hsh hq'.1) with e | e | e
    exacts [hdist hq.2 e, hdist hq'.2 e, hdist hne' e]

end

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- A motion of a column is one up to a time at which the picture is not in general position. -/
private def motionUpTo {t : ℝ} (ht : t ∈ Icc a b) (hn : ¬ T.IsGenericOver t univ) :
    T.ColumnMotion c r (0, 0) K.largeRadius a t :=
  have hmov : ∀ {P}, T.IsMovingPart c r a t P → T.IsMovingPart c r a b P :=
    fun h => h.imp_right fun h' => absurd (h' t ⟨ht.1, le_rfl⟩) hn
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  { K.motion with
    field_mem := fun p hp hpt h => K.motion.field_mem p hp (hsub hpt) (hmov h)
    eventually_flow_mem := fun p hp hpt h =>
      (K.motion.eventually_flow_mem p hp (hsub hpt) (hmov h)).mono
        fun _ hq hqT hqt σ hσ => hq hqT (hsub hqt) σ (hsub hσ) }

/-- **The numbered ends at the disc go along to every slice.** -/
theorem isRimList_at (hcol : T.IsColumn c r a b) (hL₀ : T.IsSliceAt a X.link) {t : ℝ}
    (ht : t ∈ Icc a b) {L : Link} (hL : T.IsSliceAt t L) :
    L.IsRimList c r (K.holeAt t (Fin.castAdd K.numOutside 0)) := by
  by_cases hg : T.IsGenericOver t univ
  · have h := (K.isPiece_at hcol hL₀ ht hg hL).isHoleList (Fin.castAdd K.numOutside 0)
    rwa [K.regionAt_hole_disc] at h
  have hat : a < t := ht.1.lt_of_ne fun h => hg (h ▸ hcol.generic_start)
  have he := K.isPiece.isHoleList (Fin.castAdd K.numOutside 0)
  rw [K.region_hole_disc] at he
  exact (K.motionUpTo ht hg).isRimList_map_of_keeps hat hL₀ hL hcol.radius_pos
    (fun _ hP => .inl fun h => lt_irrefl _ (hP.symm.trans_lt h))
    (fun p hp hpt => hcol.rim_transverse p hp ⟨hpt.1, hpt.2.trans ht.2⟩)
    ⟨K.motion.mem_openRoundDisc_iff, K.motion.mem_roundDisc_iff, K.motion.exists_angle⟩ he

end ColumnCut

end Canon.LinkCobordism

end
