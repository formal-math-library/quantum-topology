/-
Cable spaces as manifolds with torus ends.
-/
import Canon.Lemmas.Kirby.CableSpace.Tube
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Drilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndShrink

/-!
# Cable spaces

An open solid torus in a manifold, with the outer end which meets the compressed complement of
its core in a thickened torus, is a manifold with one end.  Less the cores of `k` thinner solid
tori parallel to its core it is a cable space.

## Main definitions

* `SeibergWitten.TorsionSide.PlanePattern`: the holes of a disc with holes.
* `SeibergWitten.TorsionSide.outerCoordinates`: the coordinates of the outer end.
* `SeibergWitten.TorsionSide.TorusTubes.solidPiece`: one solid torus as a piece.
* `SeibergWitten.TorsionSide.TorusTubes.cableSpace`: the cable space.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot.Tube

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Disjoint smoothly embedded planes in the middle disc of radius one half. -/
structure PlanePattern (k : ℕ) where
  /-- The embeddings. -/
  plug : Fin k → ℂ → ℂ
  contDiff : ∀ j, ContDiff ℝ ∞ (plug j)
  injective_fderiv : ∀ j w, Function.Injective (fderiv ℝ (plug j) w)
  eq_and_eq : ∀ i j v w, plug i v = plug j w → i = j ∧ v = w
  norm_lt : ∀ j w, ‖plug j w‖ < 1 / 2

/-- The `k` holes on the real axis. -/
def PlanePattern.straight (k : ℕ) : PlanePattern k where
  plug := cablePlug k
  contDiff := contDiff_cablePlug
  injective_fderiv := injective_fderiv_cablePlug
  eq_and_eq _ _ _ _ := cablePlug_injective
  norm_lt := norm_cablePlug_lt

namespace PlanePattern

variable {k : ℕ} (P : PlanePattern k)

/-- A hole, times the circle. -/
def plugMap (j : Fin k) : C(Circle × ℂ, Circle × ℂ) :=
  ⟨fun q => (q.1, P.plug j q.2),
    continuous_fst.prodMk ((P.contDiff j).continuous.comp continuous_snd)⟩

/-- A hole times the circle is smoothly embedded. -/
theorem isLocalDiffeomorph_plugMap (j : Fin k) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (P.plugMap j) := by
  refine (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap fun w => ?_
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall (P.contDiff j).contMDiff) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨P.injective_fderiv j w,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ (P.plug j) w : ℂ →ₗ[ℝ] ℂ))).1
      (P.injective_fderiv j w)⟩

/-- Different holes are disjoint. -/
theorem plugMap_inj {i j : Fin k} {p q : Circle × ℂ} (h : P.plugMap i p = P.plugMap j q) :
    i = j ∧ p = q := by
  obtain ⟨h₁, h₂⟩ := P.eq_and_eq _ _ _ _ (congrArg Prod.snd h)
  exact ⟨h₁, Prod.ext (congrArg Prod.fst h :) h₂⟩

end PlanePattern

/-- The coordinates of the outer end: growing outwards, below radius one compressed. -/
def outerCoordinates (ρ : EndProfile) : C(Torus × ℝ, Circle × ℂ) :=
  coreCoordinates.comp
    ⟨fun p => (p.1, ρ.toFun (-p.2)),
      continuous_fst.prodMk (ρ.contDiff.continuous.comp continuous_snd.neg)⟩

/-- The outer coordinates through those of the core. -/
theorem outerCoordinates_apply (ρ : EndProfile) (p : Torus × ℝ) :
    outerCoordinates ρ p = coreCoordinates (p.1, ρ.toFun (-p.2)) :=
  rfl

/-- The outer end stays away from the holes. -/
theorem half_lt_norm_snd_outerCoordinates (ρ : EndProfile) (p : Torus × ℝ) :
    1 / 2 < ‖(outerCoordinates ρ p).2‖ := by
  rw [outerCoordinates_apply, norm_snd_coreCoordinates,
    show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num,
    Real.exp_lt_exp, neg_lt_neg_iff]
  exact (ρ.lt_bound _).trans_le ρ.bound_le

/-- The outer coordinates are smooth, as are their inverses. -/
theorem isLocalDiffeomorph_outerCoordinates (ρ : EndProfile) :
    IsLocalDiffeomorph endModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (outerCoordinates ρ) := fun p =>
  IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
    (((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph.prodMap
      fun t : ℝ => IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ
        ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph t)
        (ρ.isLocalDiffeomorph (-t))) p)
    (isLocalDiffeomorph_coreCoordinates _)

/-- The outer coordinates are injective. -/
theorem injective_outerCoordinates (ρ : EndProfile) :
    Function.Injective (outerCoordinates ρ) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_coreCoordinates h)
  exact Prod.ext h₁ (neg_injective (ρ.strictMono.injective h₂))

/-- The closed half of the outer end is what lies outside the open unit discs. -/
theorem image_outerCoordinates_nonneg (ρ : EndProfile) :
    outerCoordinates ρ '' {p | 0 ≤ p.2} = {q | 1 ≤ ‖q.2‖} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show 1 ≤ ‖_‖
    rw [outerCoordinates_apply, norm_snd_coreCoordinates,
      ρ.apply_of_nonpos _ (neg_nonpos.2 hp), neg_neg]
    exact Real.one_le_exp hp
  · intro hq
    obtain ⟨⟨a, t⟩, rfl⟩ := range_coreCoordinates.ge
      (show q.2 ≠ 0 from norm_pos_iff.1 (zero_lt_one.trans_le hq))
    rw [mem_ofPred_eq, norm_snd_coreCoordinates, Real.one_le_exp_iff, neg_nonneg] at hq
    refine ⟨(a, -t), neg_nonneg.2 hq, ?_⟩
    rw [outerCoordinates_apply, neg_neg, ρ.apply_of_nonpos t hq]

/-- The open half of the outer end is what lies outside the closed unit discs. -/
theorem image_outerCoordinates_pos (ρ : EndProfile) :
    outerCoordinates ρ '' {p | 0 < p.2} = {q | 1 < ‖q.2‖} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show 1 < ‖_‖
    rw [outerCoordinates_apply, norm_snd_coreCoordinates,
      ρ.apply_of_nonpos _ (neg_nonpos.2 (le_of_lt hp)), neg_neg]
    exact Real.one_lt_exp_iff.2 hp
  · intro hq
    obtain ⟨⟨a, t⟩, rfl⟩ := range_coreCoordinates.ge
      (show q.2 ≠ 0 from norm_pos_iff.1 (zero_lt_one.trans hq))
    rw [mem_ofPred_eq, norm_snd_coreCoordinates, Real.one_lt_exp_iff, neg_pos] at hq
    refine ⟨(a, -t), neg_pos.2 hq, ?_⟩
    rw [outerCoordinates_apply, neg_neg, ρ.apply_of_nonpos t hq.le]

namespace TorusTubes

variable {A : TorusManifold} {n : ℕ} (T : TorusTubes A n) (i : Fin n) (ρ : EndProfile)

/-- One of the solid tori, as an open set. -/
def solidOpens : TopologicalSpace.Opens A.carrier :=
  ⟨range (T.tube i), (T.isOpenEmbedding_tube i).isOpen_range⟩

/-- The solid torus into its open set. -/
def solidLift : C(Circle × ℂ, T.solidOpens i) :=
  ⟨fun q => ⟨T.tube i q, mem_range_self q⟩, (T.tube i).continuous.subtype_mk _⟩

/-- The solid torus is embedded in its open set. -/
theorem isOpenEmbedding_solidLift : Topology.IsOpenEmbedding (T.solidLift i) :=
  .of_comp _ (T.solidOpens i).2.isOpenEmbedding_subtypeVal (T.isOpenEmbedding_tube i)

/-- The solid torus is smoothly embedded in its open set. -/
theorem isLocalDiffeomorph_solidLift :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T.solidLift i) :=
  isLocalDiffeomorph_of_comp_left (T.solidLift i).continuous
    (Manifold.isLocalDiffeomorph_subtype_val (T.solidOpens i)) (T.isLocalDiffeomorph_tube i)

/-- The solid torus fills its open set. -/
theorem surjective_solidLift : Function.Surjective (T.solidLift i) := by
  rintro ⟨_, q, rfl⟩
  exact ⟨q, rfl⟩

/-- **One solid torus as a piece**, with its outer end. -/
def solidPiece : TorusManifold where
  carrier := T.solidOpens i
  orientation := A.orientation.restrictOpens (T.solidOpens i)
  numEnds := 1
  torusEnd _ := (T.solidLift i).comp (outerCoordinates ρ)
  isOpenEmbedding_torusEnd _ := (T.isOpenEmbedding_solidLift i).comp
    ((isLocalDiffeomorph_outerCoordinates ρ).isOpenEmbedding' (injective_outerCoordinates ρ))
  isLocalDiffeomorph_torusEnd _ p := IsLocalDiffeomorphAt.comp (𝓡 3) (T.solidOpens i)
    (isLocalDiffeomorph_outerCoordinates ρ p) (T.isLocalDiffeomorph_solidLift i _)
  disjoint_torusEnd a b h := absurd (Subsingleton.elim a b) h
  isClosed_image_torusEnd _ := by
    show IsClosed ((T.solidLift i ∘ outerCoordinates ρ) '' _)
    rw [image_comp, image_outerCoordinates_nonneg, ← isOpen_compl_iff,
      ← image_compl_eq ⟨(T.isOpenEmbedding_solidLift i).injective, T.surjective_solidLift i⟩]
    refine (T.isOpenEmbedding_solidLift i).isOpenMap _ ?_
    simp only [compl_ofPred, not_le]
    exact isOpen_lt continuous_snd.norm continuous_const
  isCompact_compl := by
    rw [iUnion_const]
    show IsCompact ((T.solidLift i ∘ outerCoordinates ρ) '' _)ᶜ
    rw [image_comp, image_outerCoordinates_pos,
      ← image_compl_eq ⟨(T.isOpenEmbedding_solidLift i).injective, T.surjective_solidLift i⟩]
    refine IsCompact.image ?_ (T.solidLift i).continuous
    rw [show {q : Circle × ℂ | 1 < ‖q.2‖}ᶜ = univ ×ˢ closedBall 0 1 by ext q; simp]
    exact isCompact_univ.prod (isCompact_closedBall 0 1)

variable {k : ℕ} (P : PlanePattern k)

/-- The parallel thinner solid tori in the solid torus. -/
def patternTubes : TorusTubes (T.solidPiece i ρ) k where
  tube j := (T.solidLift i).comp (P.plugMap j)
  isOpenEmbedding_tube j := (T.isOpenEmbedding_solidLift i).comp
    ((P.isLocalDiffeomorph_plugMap j).isOpenEmbedding' fun _ _ h => (P.plugMap_inj h).2)
  isLocalDiffeomorph_tube j q := IsLocalDiffeomorphAt.comp (𝓡 3) (T.solidOpens i)
    (P.isLocalDiffeomorph_plugMap j q) (T.isLocalDiffeomorph_solidLift i _)
  disjoint_tube a b h := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    h (P.plugMap_inj ((T.isOpenEmbedding_solidLift i).injective (hp.trans hq.symm))).1
  disjoint_tube_torusEnd j e := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => by
    have h : outerCoordinates ρ q = P.plugMap j p :=
      (T.isOpenEmbedding_solidLift i).injective (hq.trans hp.symm)
    have h₁ := half_lt_norm_snd_outerCoordinates ρ q
    rw [h] at h₁
    exact h₁.not_gt (P.norm_lt j p.2)

/-- **The cable space**: a solid torus less the cores of parallel thinner ones. -/
def cableSpace : TorusManifold :=
  (T.patternTubes i ρ P).drill

end TorusTubes

end SeibergWitten.TorsionSide

end
