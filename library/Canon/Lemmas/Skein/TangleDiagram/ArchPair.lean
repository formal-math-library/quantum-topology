/-
Two crossing arches in the thickened half-plane: a stated diagram with one double point.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.UTurnStates
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.TangleDiagram.Fibres
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs
import Canon.Lemmas.Topology.SumComponentCount

/-!
# Two crossing arches

In the half-plane `x₀ ≥ 0` the arches `t ↦ (t (1 - t), t)` and `t ↦ (t (1 - t), t + 1 / 4)`,
`0 ≤ t ≤ 1`, cross once, at the point `(15 / 64, 5 / 8)`.  The first arch is given the heights
`12 - 8 t` and the second the heights `8 - 8 t`, so that the first passes over the second, at
the heights `7` and `5`, and the four ends, over the boundary points `(0, 0)`, `(0, 1 / 4)`,
`(0, 1)` and `(0, 5 / 4)`, have the heights `12`, `8`, `4` and `0`: the heights increase in the
direction of the boundary, which is that of decreasing `x₁`.  The vertical bands of half-width
`1 / 2` over the two arches form a stated tangle in diagram position, positively ordered, with
one double point, two components and four boundary points.

## Main definitions and statements

* `Skein.HalfPlaneBoundary.boundaryPrecedes_bpt_iff`: the boundary point `(0, u)` comes before
  `(0, v)` exactly when `v < u`.
* `Skein.linearIndependent_arch`: two arches cross transversally where a determinant of
  derivatives does not vanish.
* `Skein.ArchPair.tangle σ`: the stated tangle of the two arches with the states `σ`.
* `Skein.ArchPair.isDiagramPosition`, `Skein.ArchPair.isPositivelyOrdered_tangle`,
  `Skein.ArchPair.doublePoints_tangle`, `Skein.ArchPair.card_connectedComponents_tangle`,
  `Skein.ArchPair.ncard_boundaryPoints_tangle`, `Skein.ArchPair.ncard_endPairs`: the tangle is a
  positively ordered diagram, and the four terms of its degree.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace HalfPlaneBoundary

/-- On the boundary line of the half-plane with its standard orientation, the point `(0, u)`
comes before the point `(0, v)` exactly when `v < u`. -/
theorem boundaryPrecedes_bpt_iff {u v : ℝ} :
    BoundaryPrecedes halfPlaneOrientation (bpt u) (bpt v) ↔ v < u := by
  refine ⟨?_, boundaryPrecedes_bpt⟩
  rintro ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, hxv, hyv⟩
  have h := snd_lt_snd_of_isOrientedHalfDisc hψ hx hy hyx
  rwa [hxv, hyv, bpt_val_one, bpt_val_one] at h

/-- The boundary points `(0, u)` for different `u` are different. -/
theorem bpt_injective : Function.Injective bpt := by
  intro u v h
  have := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) h
  simpa [bpt_val_one] using this

end HalfPlaneBoundary

open HalfPlaneBoundary

/-- An arch starts at the boundary point `(0, g 0)`. -/
theorem arch_zero (g : ℝ → ℝ) : arch g 0 = bpt (g 0) := by
  apply Subtype.ext
  simp [arch, bpt]

/-- An arch ends at the boundary point `(0, g 1)`. -/
theorem arch_one (g : ℝ → ℝ) : arch g 1 = bpt (g 1) := by
  apply Subtype.ext
  simp [arch, bpt]

/-- The first coordinate of an arch has the derivative `1 - 2 t` at `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_arch_val_zero (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt ((fun y : EuclideanHalfSpace 2 => y.val 0) ∘ arch g) (1 - 2 * t)
      (Icc 0 1) t := by
  have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have a2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
    a1.mul (a1.const_sub 1)
  have e : (1 : ℝ) * (1 - t) + t * -1 = 1 - 2 * t := by ring
  rw [e] at a2
  refine a2.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
    simp [arch_val_zero, max_eq_left this]
  · have : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    simp [arch_val_zero, max_eq_left this]

/-- The second coordinate of the arch of a differentiable function `g` has the derivative of
`g`. -/
theorem hasDerivWithinAt_arch_val_one {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    HasDerivWithinAt ((fun y : EuclideanHalfSpace 2 => y.val 1) ∘ arch g) (deriv g t)
      (Icc 0 1) t :=
  (hg t).hasDerivAt.hasDerivWithinAt

/-- **Transversal crossings of arches.**  Where two arches of smooth functions `g` and `g'`
meet, at the parameters `t` and `t'`, their velocities are linearly independent as soon as the
determinant `(1 - 2 t) g'(t') - g(t)' (1 - 2 t')` of their derivatives does not vanish. -/
theorem linearIndependent_arch {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (heq : arch g t = arch g' t')
    (hdet : (1 - 2 * t) * deriv g' t' - deriv g t * (1 - 2 * t') ≠ 0) :
    LinearIndependent ℝ (![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch g) (Icc 0 1) t (1 : ℝ),
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch g') (Icc 0 1) t' (1 : ℝ)] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
  Manifold.linearIndependent_velocities heq
    (Manifold.mdifferentiableAt_halfSpace_coord 0 _)
    (Manifold.mdifferentiableAt_halfSpace_coord 1 _)
    ((contMDiffOn_arch hg).mdifferentiableOn (by simp) t ht)
    ((contMDiffOn_arch hg').mdifferentiableOn (by simp) t' ht')
    (uniqueDiffOn_Icc zero_lt_one t ht) (uniqueDiffOn_Icc zero_lt_one t' ht')
    (hasDerivWithinAt_arch_val_zero g ht)
    (hasDerivWithinAt_arch_val_one (hg.differentiable (by simp)) t)
    (hasDerivWithinAt_arch_val_zero g' ht')
    (hasDerivWithinAt_arch_val_one (hg'.differentiable (by simp)) t') hdet

namespace ArchPair

/-- The second coordinate of the `j`-th arch: `t` for the first arch and `t + 1 / 4` for the
second one. -/
def coord (j : Fin 2) (t : ℝ) : ℝ :=
  t + (j : ℝ) / 4

/-- The height of the `j`-th arch: `12 - 8 t` for the first arch and `8 - 8 t` for the second
one. -/
def height (j : Fin 2) (t : ℝ) : ℝ :=
  12 - 4 * (j : ℝ) - 8 * t

/-- The two arches `t ↦ (t (1 - t), t)` and `t ↦ (t (1 - t), t + 1 / 4)` of the half-plane. -/
def curve (j : Fin 2) : ℝ → EuclideanHalfSpace 2 :=
  arch (coord j)

/-- The vertical bands of half-width `1 / 2` over the two arches. -/
def bands : Fin 2 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  fun j => verticalBand (curve j) (height j) (1 / 2)

/-- The point `(15 / 64, 5 / 8)` where the two arches cross. -/
def crossPoint : EuclideanHalfSpace 2 :=
  curve 0 (5 / 8)

/-- An index of an arch is `0` or `1`, also as a real number. -/
theorem cast_cases (j : Fin 2) : (j = 0 ∧ (j : ℝ) = 0) ∨ (j = 1 ∧ (j : ℝ) = 1) := by
  fin_cases j <;> simp

/-- The second coordinates of the arches are smooth. -/
theorem contDiff_coord (j : Fin 2) : ContDiff ℝ ∞ (coord j) := by
  unfold coord
  fun_prop

/-- The second coordinates of the arches have the derivative `1`. -/
theorem deriv_coord (j : Fin 2) (t : ℝ) : deriv (coord j) t = 1 := by
  have h : HasDerivAt (coord j) (1 + 0) t := (hasDerivAt_id' t).add (hasDerivAt_const t _)
  rw [h.deriv, add_zero]

/-- Two points of the arches with parameters in `[0, 1]` coincide only if they are the same point
of the same arch, or the point with parameter `5 / 8` of the first arch and the point with
parameter `3 / 8` of the second one. -/
theorem eq_or_of_curve_eq {j j' : Fin 2} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : curve j t = curve j' t') :
    (j = j' ∧ t = t') ∨ (j = 0 ∧ j' = 1 ∧ t = 5 / 8 ∧ t' = 3 / 8) ∨
      (j = 1 ∧ j' = 0 ∧ t = 3 / 8 ∧ t' = 5 / 8) := by
  obtain ⟨e0, e1⟩ := (eq_arch_iff (coord j') ht' (curve j t)).1 h
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  rw [curve, arch_val_zero, max_eq_left h0] at e0
  rw [curve, arch_val_one] at e1
  unfold coord at e1
  have key : (t - t') * (1 - t - t') = 0 := by linear_combination e0
  rcases cast_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    rcases cast_cases j' with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩
  · left
    rw [hj] at e1
    exact ⟨rfl, by linarith⟩
  · right; left
    rw [hj, hj'] at e1
    have hne : t - t' ≠ 0 := by linarith
    have h1 : 1 - t - t' = 0 := (mul_eq_zero.1 key).resolve_left hne
    exact ⟨rfl, rfl, by linarith, by linarith⟩
  · right; right
    rw [hj, hj'] at e1
    have hne : t - t' ≠ 0 := by linarith
    have h1 : 1 - t - t' = 0 := (mul_eq_zero.1 key).resolve_left hne
    exact ⟨rfl, rfl, by linarith, by linarith⟩
  · left
    rw [hj] at e1
    exact ⟨rfl, by linarith⟩

/-- The two arches pass through the crossing point. -/
theorem curve_one_eq_crossPoint : curve 1 (3 / 8) = crossPoint := by
  have h38 : (3 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h58 : (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ((eq_arch_iff (coord 0) h58 _).2 ⟨?_, ?_⟩)
  · have h0 : (0 : ℝ) ≤ 3 / 8 * (1 - 3 / 8) := by norm_num
    rw [curve, arch_val_zero, max_eq_left h0]
    norm_num
  · rw [curve, arch_val_one]
    norm_num [coord]

/-- The parameters `5 / 8` and `3 / 8` lie in `[0, 1]`. -/
theorem five_eighths_mem : (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (3 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The vertical bands over the two arches parametrise a stated tangle of the half-plane. -/
theorem isTangleParam (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c bands := by
  refine isTangleParam_verticalArcs (γ := curve) (η := height) (r := fun _ => 1 / 2)
    (isBandFamily_fin_zero _ c) ?_ (fun j => contMDiffOn_arch (contDiff_coord j)) ?_
    (fun j => by unfold height; fun_prop) (fun _ => by norm_num) ?_
    (fun j t ht => arch_mem_boundary_iff (coord j) ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j t ht
    exact mfderivWithin_arch_ne_zero (contDiff_coord j) ht
      (Or.inr (by rw [deriv_coord]; exact one_ne_zero))
  · intro j j' t ht t' ht' e
    rcases eq_or_of_curve_eq ht ht' e with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      norm_num [height]
    · right
      norm_num [height]
  · intro j
    exact ⟨(arch_mem_boundary_iff (coord j) (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (arch_mem_boundary_iff (coord j) (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · rintro j j' t (rfl | rfl) t' (rfl | rfl) - <;>
      rcases cast_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      rcases cast_cases j' with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;>
      first
        | exact Or.inl ⟨rfl, rfl⟩
        | (right; norm_num [height])

/-- **The two crossing arches stand in diagram position.** -/
theorem isDiagramPosition (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c bands := by
  refine isDiagramPosition_verticalArcs (γ := curve) (η := height) (r := fun _ => 1 / 2) c
    (isTangleParam c) ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_arch_ne_zero (contDiff_coord j) ht
      (Or.inr (by rw [deriv_coord]; exact one_ne_zero))
  · refine (finite_singleton crossPoint).subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    rcases eq_or_of_curve_eq ht ht' (hz.trans hz'.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact hz.symm
    · exact hz.symm.trans curve_one_eq_crossPoint
  · intro j j' t ht t' ht' hne heq
    have hcross : ∀ j'' : Fin 2, ∀ t'' ∈ Icc (0 : ℝ) 1, curve j'' t'' = crossPoint →
        (j'', t'') = ((0 : Fin 2), (5 / 8 : ℝ)) ∨ (j'', t'') = ((1 : Fin 2), (3 / 8 : ℝ)) := by
      intro j'' t'' ht'' h''
      rcases eq_or_of_curve_eq ht'' five_eighths_mem.1 h'' with
        ⟨rfl, rfl⟩ | ⟨-, h1, -, -⟩ | ⟨rfl, -, rfl, -⟩
      · exact Or.inl rfl
      · exact absurd h1 (by decide)
      · exact Or.inr rfl
    rcases eq_or_of_curve_eq ht ht' heq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · refine ⟨fun hb => ?_, ?_, hcross⟩
      · have := (arch_mem_boundary_iff (coord 0) ht).1 hb
        norm_num at this
      · exact linearIndependent_arch (contDiff_coord 0) (contDiff_coord 1) ht ht' heq
          (by rw [deriv_coord, deriv_coord]; norm_num)
    · refine ⟨fun hb => ?_, ?_, fun j'' t'' ht'' h'' => ?_⟩
      · have := (arch_mem_boundary_iff (coord 1) ht).1 hb
        norm_num at this
      · exact linearIndependent_arch (contDiff_coord 1) (contDiff_coord 0) ht ht' heq
          (by rw [deriv_coord, deriv_coord]; norm_num)
      · exact (hcross j'' t'' ht'' (h''.trans curve_one_eq_crossPoint)).symm

/-! ### The stated tangle -/

/-- The stated tangle of the two crossing arches: the end `t = 0` of the `j`-th arch has the
label `σ j false` and its end `t = 1` the label `σ j true`. -/
def tangle {L : Type*} (σ : Fin 2 → Bool → L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) bands, bandEnds bands σ),
    ⟨0, 2, fun i => i.elim0, bands, σ, isTangleParam _, rfl, rfl⟩⟩

variable {L : Type*} (σ : Fin 2 → Bool → L)

/-- The tangle of the two crossing arches stands in diagram position. -/
theorem isInDiagramPosition_tangle : (tangle σ).IsInDiagramPosition :=
  ⟨0, 2, fun i => i.elim0, bands, σ, isDiagramPosition _, rfl⟩

/-- The points of the tangle of the two crossing arches: those over a point of one of the
arches whose height differs from the height of the arch by at most `1 / 2`. -/
theorem mem_tangle_iff (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (tangle σ).1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, p.1 = curve j t ∧ |p.2 - height j t| ≤ 1 / 2 := by
  change p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) bands ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [bands, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
  rfl

/-- The tangle of the two crossing arches has exactly one double point, the crossing point of
the arches. -/
theorem doublePoints_tangle : (tangle σ).doublePoints = {crossPoint} := by
  rw [(isDiagramPosition _).doublePoints_eq rfl]
  ext z
  constructor
  · rintro ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    rcases κ with i | j
    · exact i.elim0
    rcases κ' with i' | j'
    · exact i'.elim0
    have hz1 : curve j t = z := hz
    have hz2 : curve j' t' = z := hz'
    rcases eq_or_of_curve_eq ht ht' (hz1.trans hz2.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact hz1.symm
    · exact hz1.symm.trans curve_one_eq_crossPoint
  · rintro rfl
    refine ⟨Sum.inr 0, Sum.inr 1, 5 / 8, five_eighths_mem.1, 3 / 8, five_eighths_mem.2, ?_, rfl,
      curve_one_eq_crossPoint⟩
    intro h
    have := (Prod.ext_iff.1 h).2
    norm_num at this

/-- The tangle of the two crossing arches has two components. -/
theorem card_connectedComponents_tangle :
    Nat.card (ConnectedComponents (tangle σ).1.1) = 2 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have h := (isTangleParam fun i : Fin 0 => i.elim0).card_connectedComponents
  rw [zero_add] at h
  exact h

/-- The tangle of the two crossing arches has four boundary points. -/
theorem ncard_boundaryPoints_tangle :
    (Prod.fst '' (tangle σ).1.1 ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)).ncard = 4 :=
  (isDiagramPosition fun i : Fin 0 => i.elim0).ncard_boundaryPoints

/-- The projection of the tangle of the two crossing arches is the union of the two arches. -/
theorem fst_image_tangle :
    Prod.fst '' (tangle σ).1.1 = curve 0 '' Icc (0 : ℝ) 1 ∪ curve 1 '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, t, ht, e, -⟩ := (mem_tangle_iff σ p).1 hp
    rcases cast_cases j with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨t, ht, e.symm⟩
    · exact Or.inr ⟨t, ht, e.symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨(curve 0 t, height 0 t), (mem_tangle_iff σ _).2 ⟨0, t, ht, rfl, by norm_num⟩, rfl⟩
    · exact ⟨(curve 1 t, height 1 t), (mem_tangle_iff σ _).2 ⟨1, t, ht, rfl, by norm_num⟩, rfl⟩

/-- The projection of the tangle of the two crossing arches is connected: it has one connected
component, although the tangle has two. -/
theorem card_connectedComponents_shadow :
    Nat.card (ConnectedComponents (Prod.fst '' (tangle σ).1.1)) = 1 := by
  have hc : ∀ j, IsConnected (curve j '' Icc (0 : ℝ) 1) := fun j =>
    (isConnected_Icc zero_le_one).image _ (contMDiffOn_arch (contDiff_coord j)).continuousOn
  have h : IsConnected (Prod.fst '' (tangle σ).1.1) := by
    rw [fst_image_tangle]
    exact IsConnected.union ⟨crossPoint, ⟨5 / 8, five_eighths_mem.1, rfl⟩,
      ⟨3 / 8, five_eighths_mem.2, curve_one_eq_crossPoint⟩⟩ (hc 0) (hc 1)
  have := isConnected_iff_connectedSpace.1 h
  exact card_connectedComponents_eq_one

/-! ### The ends -/

/-- The second coordinate of the boundary point under an end of the two arches: `0` and `1` for
the ends of the first arch, `1 / 4` and `5 / 4` for those of the second one. -/
def endPos (e : Fin 2 × Bool) : ℝ :=
  coord e.1 (endParam e.2)

/-- The height of the core at an end of the two arches: `12` and `4` for the ends of the first
arch, `8` and `0` for those of the second one. -/
def endHeight (e : Fin 2 × Bool) : ℝ :=
  height e.1 (endParam e.2)

/-- The place of an end of the two arches along the boundary line, in the order of increasing
second coordinate. -/
def endRank (e : Fin 2 × Bool) : ℕ :=
  2 * (bif e.2 then 1 else 0) + e.1

/-- The ends of the two arches are ordered along the boundary line as their ranks. -/
theorem endPos_lt_iff (e e' : Fin 2 × Bool) : endPos e < endPos e' ↔ endRank e < endRank e' := by
  obtain ⟨j, b⟩ := e
  obtain ⟨j', b'⟩ := e'
  rcases cast_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    rcases cast_cases j' with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;> cases b <;> cases b' <;>
    norm_num [endPos, endRank, coord, endParam]

/-- Different ends of the two arches have different ranks. -/
theorem endRank_injective : Function.Injective endRank := by decide

/-- Different ends of the two arches lie over different boundary points. -/
theorem endPos_injective : Function.Injective endPos := by
  intro e e' h
  refine endRank_injective (le_antisymm ?_ ?_)
  · exact not_lt.1 fun h' => ((endPos_lt_iff e' e).2 h').ne' h
  · exact not_lt.1 fun h' => ((endPos_lt_iff e e').2 h').ne h

/-- Of two ends of the two arches, the one that comes first along the boundary line, in the
order of increasing second coordinate, is higher by more than `1`. -/
theorem endHeight_add_one_lt {e e' : Fin 2 × Bool} (h : endPos e' < endPos e) :
    endHeight e + 1 < endHeight e' := by
  obtain ⟨j, b⟩ := e
  obtain ⟨j', b'⟩ := e'
  rcases cast_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    rcases cast_cases j' with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;> cases b <;> cases b' <;>
    first
      | (norm_num [endHeight, height, endParam]; done)
      | (exfalso; norm_num [endPos, coord, endParam] at h)

/-- The arches end at the boundary points `(0, endPos e)`. -/
theorem curve_endParam (e : Fin 2 × Bool) : curve e.1 (endParam e.2) = bpt (endPos e) := by
  obtain ⟨j, b⟩ := e
  cases b
  · exact arch_zero (coord j)
  · exact arch_one (coord j)

/-- A point of the tangle of the two crossing arches over a boundary point of the half-plane
lies on an end: over the boundary point `(0, endPos e)`, at a height that differs from
`endHeight e` by at most `1 / 2`. -/
theorem exists_end_of_mem_tangle {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ (tangle σ).1.1)
    (hb : p.1.1 0 = 0) :
    ∃ e : Fin 2 × Bool, p.1 = bpt (endPos e) ∧ |p.2 - endHeight e| ≤ 1 / 2 := by
  obtain ⟨j, t, ht, e, hh⟩ := (mem_tangle_iff σ p).1 hp
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have e0 : t * (1 - t) = 0 := by
    have := congrArg (fun y : EuclideanHalfSpace 2 => y.1 0) e
    simp only [curve] at this
    rw [show (arch (coord j) t).1 0 = max (t * (1 - t)) 0 from rfl, max_eq_left h0] at this
    rw [← this]
    exact hb
  rcases mul_eq_zero.1 e0 with h | h
  · refine ⟨(j, false), ?_, ?_⟩
    · rw [e, h]
      exact curve_endParam (j, false)
    · rw [h] at hh
      exact hh
  · have h1 : t = 1 := by linarith
    refine ⟨(j, true), ?_, ?_⟩
    · rw [e, h1]
      exact curve_endParam (j, true)
    · rw [h1] at hh
      exact hh

/-- **The tangle of the two crossing arches is positively ordered**: the heights of its ends
increase in the direction of the boundary line, that of decreasing second coordinate. -/
theorem isPositivelyOrdered_tangle (σ : Fin 2 → Bool → ℤˣ) :
    (tangle σ).IsPositivelyOrdered halfPlaneOrientation := by
  rintro p hp q hq hpq
  have hpq' := hpq
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxp, hyq⟩ := hpq'
  have hpb : p.1.1 0 = 0 :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hxp ▸ (hψ.2.2.2 x).2 hx)
  have hqb : q.1.1 0 = 0 :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hyq ▸ (hψ.2.2.2 y).2 hy)
  obtain ⟨e, he, hh⟩ := exists_end_of_mem_tangle σ hp hpb
  obtain ⟨e', he', hh'⟩ := exists_end_of_mem_tangle σ hq hqb
  rw [he, he', boundaryPrecedes_bpt_iff] at hpq
  have := endHeight_add_one_lt hpq
  rw [abs_le] at hh hh'
  linarith [hh.2, hh'.1]

/-- An end with the label `l` of the tangle of the two crossing arches lies over a boundary
point `x` exactly when `x` is the point under an end `e` of an arch that carries the label
`l`. -/
theorem exists_mem_ends_iff (l : L) (x : EuclideanHalfSpace 2) :
    (∃ h, (x, h) ∈ (tangle σ).1.2 l) ↔ ∃ e : Fin 2 × Bool, σ e.1 e.2 = l ∧ x = bpt (endPos e) := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨e, he, s, -, heq⟩ := mem_bandEnds_iff.1 hh
    refine ⟨e, he, ?_⟩
    rw [← curve_endParam e]
    exact (congrArg Prod.fst heq).symm
  · rintro ⟨e, he, rfl⟩
    refine ⟨endHeight e, mem_bandEnds_iff.2 ⟨e, he, 0, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    rw [← curve_endParam e]
    simp [bands, endHeight]

/-- **Counting pairs of ends.**  The pairs `(x, y)` of boundary points of the half-plane such
that the tangle of the two crossing arches has an end labelled `l` over `x` and an end labelled
`l'` over `y`, and `y` comes before `x` in the direction of the boundary, correspond to the
pairs of ends of the arches with these labels, the first of which has the smaller rank. -/
theorem ncard_endPairs [DecidableEq L] (l l' : L) :
    {p : EuclideanHalfSpace 2 × EuclideanHalfSpace 2 | (∃ h, (p.1, h) ∈ (tangle σ).1.2 l) ∧
      (∃ h, (p.2, h) ∈ (tangle σ).1.2 l') ∧
      BoundaryPrecedes halfPlaneOrientation p.2 p.1}.ncard =
    (Finset.univ.filter fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
      σ q.1.1 q.1.2 = l ∧ σ q.2.1 q.2.2 = l' ∧ endRank q.1 < endRank q.2).card := by
  have hinj : Function.Injective fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
      (bpt (endPos q.1), bpt (endPos q.2)) := by
    intro q q' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (endPos_injective (bpt_injective h1)) (endPos_injective (bpt_injective h2))
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext p
  simp only [mem_ofPred_eq, exists_mem_ends_iff, mem_image, Finset.coe_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨e, he, h1⟩, ⟨e', he', h2⟩, hprec⟩
    rw [h1, h2, boundaryPrecedes_bpt_iff, endPos_lt_iff] at hprec
    exact ⟨(e, e'), ⟨he, he', hprec⟩, Prod.ext h1.symm h2.symm⟩
  · rintro ⟨⟨e, e'⟩, ⟨he, he', hlt⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ⟨e', he', rfl⟩, ?_⟩
    rw [boundaryPrecedes_bpt_iff, endPos_lt_iff]
    exact hlt

/-- **Counting pairs of ends, the other way.**  The pairs `(x, y)` of boundary points of the
half-plane such that the tangle of the two crossing arches has an end labelled `l` over `x` and
an end labelled `l'` over `y`, and `x` comes before `y` in the direction of the boundary,
correspond to the pairs of ends of the arches with these labels, the first of which has the
larger rank. -/
theorem ncard_endPairs_reversed [DecidableEq L] (l l' : L) :
    {p : EuclideanHalfSpace 2 × EuclideanHalfSpace 2 | (∃ h, (p.1, h) ∈ (tangle σ).1.2 l) ∧
      (∃ h, (p.2, h) ∈ (tangle σ).1.2 l') ∧
      BoundaryPrecedes halfPlaneOrientation p.1 p.2}.ncard =
    (Finset.univ.filter fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
      σ q.1.1 q.1.2 = l ∧ σ q.2.1 q.2.2 = l' ∧ endRank q.2 < endRank q.1).card := by
  have hinj : Function.Injective fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
      (bpt (endPos q.1), bpt (endPos q.2)) := by
    intro q q' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (endPos_injective (bpt_injective h1)) (endPos_injective (bpt_injective h2))
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext p
  simp only [mem_ofPred_eq, exists_mem_ends_iff, mem_image, Finset.coe_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨e, he, h1⟩, ⟨e', he', h2⟩, hprec⟩
    rw [h1, h2, boundaryPrecedes_bpt_iff, endPos_lt_iff] at hprec
    exact ⟨(e, e'), ⟨he, he', hprec⟩, Prod.ext h1.symm h2.symm⟩
  · rintro ⟨⟨e, e'⟩, ⟨he, he', hlt⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ⟨e', he', rfl⟩, ?_⟩
    rw [boundaryPrecedes_bpt_iff, endPos_lt_iff]
    exact hlt

end ArchPair

end Skein
