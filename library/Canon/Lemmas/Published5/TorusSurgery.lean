/-
Surgery on a knot in a closed 3-manifold, along any homeomorphism of the boundary torus.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.Manifold.Regluing
import Canon.Lemmas.Published5.TorusKnotLevels.Coordinates
import Canon.Lemmas.TopManifold.Closed

/-!
# Surgery on a knot

An open embedding `ν` of `S¹ × ℂ` in a closed 3-manifold is a tubular neighbourhood of a knot.
Surgery takes the neighbourhood out and glues it in again by a homeomorphism `φ` of the torus.  The
exterior of the knot is then the exterior of the core of the new neighbourhood.

## Main definitions and results

* `Published5.Surgery`: the new manifold.
* `Published5.Surgery.tube`: the new neighbourhood.
* `Published5.Surgery.exterior`: the exteriors of the two knots are homeomorphic.
* `Published5.Surgery.isClosedManifold`: the new manifold is closed.
-/

open Metric Set Topology

noncomputable section

namespace Published5

open TorusKnotLevels

/-- The map of `S¹ × ℂ` that applies `φ` to the two angles of a point off the core. -/
def turn (φ : Circle × Circle → Circle × Circle) (p : Circle × ℂ) : Circle × ℂ :=
  open Classical in
  if p.2 = 0 then p else ((φ (p.1, direction p.2)).1, (‖p.2‖ : ℂ) * (φ (p.1, direction p.2)).2)

variable {φ ψ : Circle × Circle → Circle × Circle}

theorem norm_snd_turn (p : Circle × ℂ) : ‖(turn φ p).2‖ = ‖p.2‖ := by
  rw [turn]
  split_ifs with h
  · rfl
  · exact norm_mul_circle (norm_nonneg _) _

theorem turn_coe (p : Circle × Circle) : turn φ (p.1, (p.2 : ℂ)) = ((φ p).1, ((φ p).2 : ℂ)) := by
  have h : direction (p.2 : ℂ) = p.2 := by simpa using direction_mul_circle one_pos p.2
  rw [turn, if_neg (Circle.coe_ne_zero _), h, Circle.norm_coe, Complex.ofReal_one, one_mul]

theorem turn_turn (h : Function.LeftInverse ψ φ) (p : Circle × ℂ) : turn ψ (turn φ p) = p := by
  by_cases hp : p.2 = 0
  · rw [turn, turn, if_pos hp, if_pos hp]
  · have h1 : turn φ p = ((φ (p.1, direction p.2)).1, (‖p.2‖ : ℂ) * (φ (p.1, direction p.2)).2) :=
      if_neg hp
    have h2 : (turn φ p).2 ≠ 0 := by
      rwa [← norm_ne_zero_iff, norm_snd_turn, norm_ne_zero_iff]
    rw [turn, if_neg h2, norm_snd_turn, h1, direction_mul_circle (norm_pos_iff.2 hp), Prod.mk.eta,
      h, norm_mul_direction]

theorem continuousOn_turn (h : Continuous φ) : ContinuousOn (turn φ) {p | p.2 ≠ 0} := by
  have h1 : ContinuousOn (fun p : Circle × ℂ => φ (p.1, direction p.2)) {p | p.2 ≠ 0} :=
    h.comp_continuousOn (continuousOn_fst.prodMk
      (continuousOn_direction.comp continuousOn_snd fun _ hp => hp))
  refine ContinuousOn.congr ?_ fun p (hp : p.2 ≠ 0) => if_neg hp
  exact (continuous_fst.comp_continuousOn h1).prodMk ((Continuous.continuousOn (by fun_prop)).mul
    (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn h1)))

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ν : Circle × ℂ → M} (hν : IsOpenEmbedding ν)

theorem isClosed_core (hν : Continuous ν) : IsClosed (ν '' {p | p.2 = 0}) := by
  have h : {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} := by
    ext p
    exact ⟨fun hp => ⟨mem_univ _, hp⟩, fun hp => hp.2⟩
  rw [h]
  exact ((isCompact_univ.prod isCompact_singleton).image hν).isClosed

/-- The map of the manifold that applies `φ` to the angles of the points in the neighbourhood. -/
def turnIn (ν : Circle × ℂ → M) (φ : Circle × Circle → Circle × Circle) : M → M :=
  Function.extend ν (ν ∘ turn φ) id

omit [T2Space M] in
include hν in
theorem turnIn_apply (p : Circle × ℂ) : turnIn ν φ (ν p) = ν (turn φ p) :=
  hν.injective.extend_apply _ _ p

omit [T2Space M] in
include hν in
theorem turnIn_turnIn (h : Function.LeftInverse ψ φ) (y : M) : turnIn ν ψ (turnIn ν φ y) = y := by
  by_cases hy : ∃ p, ν p = y
  · obtain ⟨p, rfl⟩ := hy
    rw [turnIn_apply hν, turnIn_apply hν, turn_turn h]
  · have h1 : ∀ φ, turnIn ν φ y = y := fun φ => Function.extend_apply' _ _ _ hy
    rw [h1, h1]

omit [T2Space M] in
include hν in
theorem continuousOn_turnIn (h : Continuous φ) :
    ContinuousOn (turnIn ν φ) {y | y ∈ (ν '' {p | p.2 = 0})ᶜ ∧ y ∈ range ν} := by
  rintro _ ⟨hp, p, rfl⟩
  have hp' : p.2 ≠ 0 := fun h1 => hp ⟨p, h1, rfl⟩
  refine ContinuousAt.continuousWithinAt (hν.continuousAt_iff.1 ?_)
  have hopen : IsOpen {p : Circle × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  exact (hν.continuous.continuousAt.comp
    ((continuousOn_turn h).continuousAt (hopen.mem_nhds hp'))).congr
    (.of_forall fun q => (turnIn_apply hν q).symm)

/-- The neighbourhood is glued in again by `φ`. -/
def regluing (φ : Circle × Circle ≃ₜ Circle × Circle) : Manifold.Regluing M where
  U := ⟨(ν '' {p | p.2 = 0})ᶜ, (isClosed_core hν.continuous).isOpen_compl⟩
  Z := ⟨range ν, hν.isOpen_range⟩
  σ := turnIn ν φ
  τ := turnIn ν φ.symm
  cover y := by
    by_cases hy : y ∈ range ν
    · exact Or.inr hy
    · exact Or.inl fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
  τ_σ := turnIn_turnIn hν φ.left_inv
  σ_τ := turnIn_turnIn hν φ.right_inv
  σ_mem := by
    rintro _ hp ⟨p, rfl⟩
    rw [turnIn_apply hν]
    refine ⟨?_, mem_range_self _⟩
    rintro ⟨q, hq, h⟩
    rw [hν.injective h] at hq
    refine hp ⟨p, ?_, rfl⟩
    rwa [mem_ofPred_eq, ← norm_eq_zero, norm_snd_turn, norm_eq_zero] at hq
  σ_of_notMem y hy := by
    by_cases h : ∃ p, ν p = y
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 = 0 := by
        by_contra hp
        refine hy ⟨?_, mem_range_self _⟩
        rintro ⟨q, hq, h⟩
        exact hp (hν.injective h ▸ hq)
      rw [turnIn_apply hν, turn, if_pos hp]
    · exact Function.extend_apply' _ _ _ h
  continuousOn_σ := continuousOn_turnIn hν φ.continuous
  continuousOn_τ := continuousOn_turnIn hν φ.symm.continuous

/-- The result of surgery on a knot. -/
abbrev Surgery (φ : Circle × Circle ≃ₜ Circle × Circle) : Type _ := (regluing hν φ).Space

namespace Surgery

variable (φ : Circle × Circle ≃ₜ Circle × Circle)

/-- The new tubular neighbourhood. -/
def tube (p : Circle × ℂ) : Surgery hν φ := (regluing hν φ).inZ ⟨ν p, mem_range_self p⟩

theorem isOpenEmbedding_tube : IsOpenEmbedding (tube hν φ) :=
  (regluing hν φ).isOpenEmbedding_inZ.comp hν.toIsEmbedding.toHomeomorph.isOpenEmbedding

theorem tube_eq (p : Circle × ℂ) : tube hν φ p = ⟨ν (turn φ p)⟩ :=
  congrArg Manifold.Regluing.Space.mk (turnIn_apply hν p)

theorem mk_mem_neighbourhoodExterior_iff (y : M) :
    (⟨y⟩ : Surgery hν φ) ∈ Knot.neighbourhoodExterior (tube hν φ) ↔
    y ∈ Knot.neighbourhoodExterior ν := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    rw [tube_eq] at h
    exact ⟨turn φ p, by rwa [mem_ofPred_eq, norm_snd_turn], congrArg Manifold.Regluing.Space.val h⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨turn φ.symm p, by rwa [mem_ofPred_eq, norm_snd_turn], ?_⟩
    rw [tube_eq, turn_turn φ.apply_symm_apply]

/-- The exterior of the knot is the exterior of the core of the new neighbourhood. -/
def exterior : Knot.neighbourhoodExterior ν ≃ₜ Knot.neighbourhoodExterior (tube hν φ) :=
  let j (y : Knot.neighbourhoodExterior ν) : (regluing hν φ).U :=
    ⟨y, fun ⟨p, hp, h⟩ => y.2 ⟨p, by simp [show p.2 = 0 from hp], h⟩⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val .subtypeVal
  ((regluing hν φ).isOpenEmbedding_inU.isEmbedding.comp hj).toHomeomorph.trans (.setCongr (by
    ext ⟨y⟩
    rw [mk_mem_neighbourhoodExterior_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    have hxy : (x : M) = y := congrArg Manifold.Regluing.Space.val hx
    exact hxy ▸ x.2))

theorem coe_exterior (y : Knot.neighbourhoodExterior ν) : (exterior hν φ y : Surgery hν φ) = ⟨y⟩ :=
  rfl

/-- In the coordinates of the new neighbourhood, the point `p` of the boundary torus is the point
`φ p` in those of the old one. -/
theorem coe_exterior_eq_tube {y : Knot.neighbourhoodExterior ν} {p : Circle × Circle}
    (h : (y : M) = ν ((φ p).1, (φ p).2)) :
    (exterior hν φ y : Surgery hν φ) = tube hν φ (p.1, p.2) := by
  rw [coe_exterior, tube_eq, turn_coe, h]

/-- The result of surgery on a knot in a closed 3-manifold is a closed 3-manifold. -/
theorem isClosedManifold (hM : TopManifold.IsClosedManifold 3 M) :
    TopManifold.IsClosedManifold 3 (Surgery hν φ) := by
  have := hM.compactSpace
  have := hM.chartedSpace
  have hopen : IsOpen (ν '' {p | ‖p.2‖ < 1}) :=
    hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hcompact : IsCompact (ν '' {p | ‖p.2‖ ≤ 1}) := by
    have h : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by
      ext p
      simp
    rw [h]
    exact (isCompact_univ.prod (isCompact_closedBall 0 1)).image hν.continuous
  have hcore : ν '' {p | p.2 = 0} ⊆ ν '' {p | ‖p.2‖ < 1} :=
    image_mono fun p hp => by simp [show p.2 = 0 from hp]
  have : T2Space (Surgery hν φ) := (regluing hν φ).t2Space fun a b _ ha _ hb => by
    refine ⟨(ν '' {p | ‖p.2‖ ≤ 1})ᶜ, ν '' {p | ‖p.2‖ < 1}, hcompact.isClosed.isOpen_compl, hopen,
      fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩, hcore (not_not.1 hb), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ - -
    refine not_not.2 ⟨turn φ p, ?_, (turnIn_apply hν p).symm⟩
    rw [mem_ofPred_eq, norm_snd_turn]
    exact le_of_lt hp
  have : CompactSpace (Surgery hν φ) := (regluing hν φ).compactSpace (K₁ := (ν '' {p | ‖p.2‖ < 1})ᶜ)
    hopen.isClosed_compl.isCompact hcompact (compl_subset_compl.2 hcore) (image_subset_range _ _)
    fun y => by
      by_cases hy : y ∈ ν '' {p | ‖p.2‖ < 1}
      · obtain ⟨p, hp, rfl⟩ := hy
        refine Or.inr ⟨turn φ.symm p, ?_, (turnIn_apply hν p).symm⟩
        rw [mem_ofPred_eq, norm_snd_turn]
        exact le_of_lt hp
      · exact Or.inl hy
  exact .of_chartedSpace

end Surgery

end Published5
