import Canon.Other.Proofs.Lemmas.Manifold.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.FrameParity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The closed four-ball as a bordism from the three-sphere to nothing

`Ball` is the closed unit ball of `ℝ⁴`, on the model `ℝ³ × [0, ∞)` of collared 4-manifolds, with
the collar `S³ × [0, ∞)` given by `(u, s) ↦ (1 - collarProfile s) • u`.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology Metric Module
open scoped Quaternion

noncomputable section

namespace Canon.SpinBall

open Canon.Manifold

/-- An embedding of a connected collar that does not preserve an orientation preserves the
opposite one. -/
theorem isOrientationPreserving_neg_of_not {d : ℕ} {X : ClosedOrientedManifold d}
    [hX : PreconnectedSpace X.carrier] {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel d) 1 W] {o : ManifoldOrientation (collarModel d) W}
    {c : X.Collar → W} (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    (h : ¬IsOrientationPreserving X.collarOrientation o c) :
    IsOrientationPreserving X.collarOrientation (-o) c := by
  intro q
  obtain ⟨p, hp⟩ : ∃ p, ¬PreservesOrientationAt X.collarOrientation o c p := not_forall.1 h
  have hs : Surjective (Prod.map (id : X.carrier → X.carrier) halfLineMk) :=
    surjective_id.prodMap fun x ↦ ⟨_, halfLineMk_coord x⟩
  have hconn : IsPreconnected (univ : Set X.Collar) := by
    have := isPreconnected_range
      ((continuous_id (X := X.carrier)).prodMap continuous_halfLineMk)
    rwa [hs.range_eq] at this
  have hb := fun y : X.Collar ↦ bijective_differential (hc y) (by simp)
  exact PreservesOrientationAt.of_isPreconnected (o := X.collarOrientation) (o' := -o) hconn
    (fun y _ ↦ (hc.contMDiff y).of_le (WithTop.coe_le_coe.2 le_top)) (fun y _ ↦ hb y) (mem_univ p)
    ((preservesOrientation_or_neg (hb p) _ _).resolve_left hp) (mem_univ q)

/-- Euclidean four-space. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed unit ball of `ℝ⁴`, with boundary collared by the three-sphere. -/
def Ball : Type :=
  {z : V // ‖z‖ ≤ 1}

namespace Ball

instance : TopologicalSpace Ball :=
  inferInstanceAs (TopologicalSpace {z : V // ‖z‖ ≤ 1})

instance : T2Space Ball :=
  inferInstanceAs (T2Space {z : V // ‖z‖ ≤ 1})

instance : CompactSpace Ball :=
  isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : V) 1).of_isClosed_subset
    (isClosed_le continuous_norm continuous_const) fun _ hz ↦ mem_closedBall_zero_iff.2 hz)

/-- The inclusion of the ball into space. -/
def val (z : Ball) : V :=
  Subtype.val z

/-- The ball consists of vectors of norm at most one. -/
theorem norm_val_le (z : Ball) : ‖val z‖ ≤ 1 :=
  Subtype.property z

/-- The inclusion into space is injective. -/
theorem val_injective : Injective val :=
  Subtype.val_injective

/-- The inclusion into space is continuous. -/
theorem continuous_val : Continuous val :=
  continuous_subtype_val

/-- The inclusion into space is an embedding. -/
theorem isEmbedding_val : IsEmbedding val :=
  IsEmbedding.subtypeVal

/-- A map into space which is an open embedding and sends exactly a given open set into the
ball restricts to an open embedding into the ball. -/
theorem isOpenEmbedding_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {g : B → V}
    {i : A → B} {f : A → Ball} (hg : IsOpenEmbedding g) (hi : IsEmbedding i)
    (hgi : val ∘ f = g ∘ i) (hrange : ∀ b, ‖g b‖ ≤ 1 → b ∈ range i) : IsOpenEmbedding f := by
  have hf : IsEmbedding f := by
    refine (IsEmbedding.of_comp_iff isEmbedding_val).1 ?_
    rw [hgi]
    exact hg.isEmbedding.comp hi
  refine ⟨hf, ?_⟩
  have : range f = val ⁻¹' range g := by
    ext z
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact ⟨i a, (congrFun hgi a).symm⟩
    · obtain ⟨a, rfl⟩ := hrange b (hb ▸ z.norm_val_le)
      exact ⟨a, val_injective ((congrFun hgi a).trans hb)⟩
  rw [this]
  exact hg.isOpen_range.preimage continuous_val

/-! ### The collar -/

/-- The radius along the collar is positive. -/
theorem one_sub_collarProfile_pos (t : ℝ) : 0 < 1 - collarProfile t := by
  linarith [collarProfile_lt_half t]

/-- The extension of the collar to a map of `SphereThree × ℝ` onto the outside of the ball of radius
one half. -/
def spaceCollar (p : SphereThree × ℝ) : V :=
  (1 - collarProfile p.2) • (p.1 : V)

/-- The norm of a point of the extended collar. -/
theorem norm_spaceCollar (p : SphereThree × ℝ) : ‖spaceCollar p‖ = 1 - collarProfile p.2 := by
  rw [spaceCollar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_pos (one_sub_collarProfile_pos _)]

/-- The extended collar is smooth. -/
theorem contMDiff_spaceCollar : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ spaceCollar := by
  have : Fact (finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contMDiff_const.sub (contDiff_collarProfile.contMDiff.comp contMDiff_snd)).smul
    (contMDiff_coe_sphere.comp contMDiff_fst))

/-- The direction of a non-zero vector. -/
def direction (z : V) : SphereThree :=
  if h : z = 0 then SphereThree.northPole else ⟨‖z‖⁻¹ • z, by simp [norm_smul, h]⟩

/-- The direction of a non-zero vector is that vector normalised. -/
theorem coe_direction {z : V} (h : z ≠ 0) : (direction z : V) = ‖z‖⁻¹ • z := by
  simp [direction, h]

/-- The direction is smooth away from the origin. -/
theorem contMDiffOn_direction : ContMDiffOn 𝓘(ℝ, V) (𝓡 3) ∞ direction {0}ᶜ := by
  have : Fact (finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : Opens V := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ fun z : U ↦ ‖(z : V)‖⁻¹ • (z : V) := fun z ↦
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ fun z : U ↦ direction z :=
    (hU.codRestrict_sphere fun z ↦ by
      simp [norm_smul, show (z : V) ≠ 0 from z.2]).congr fun z ↦ Subtype.ext (coe_direction z.2)
  exact fun z hz ↦ (contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)).contMDiffWithinAt

/-- The extended collar is a diffeomorphism onto the outside of the ball of radius one half. -/
theorem isLocalDiffeomorph_spaceCollar :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ spaceCollar := fun p ↦ by
  have hne {z : V} (hz : 1 / 2 < ‖z‖) : z ≠ 0 := fun h ↦ by norm_num [h] at hz
  exact ⟨{ toFun := spaceCollar
           invFun := fun z ↦ (direction z, collarProfileInv (1 - ‖z‖))
           source := univ
           target := {z | 1 / 2 < ‖z‖}
           map_source' := fun q _ ↦ by
             rw [mem_ofPred_eq, norm_spaceCollar]
             linarith [collarProfile_lt_half q.2]
           map_target' := fun _ _ ↦ mem_univ _
           left_inv' := fun q _ ↦ by
             have h := one_sub_collarProfile_pos q.2
             refine Prod.ext (Subtype.ext ?_) ?_
             · have h' : spaceCollar q ≠ 0 := by
                 rw [← norm_pos_iff, norm_spaceCollar]
                 exact h
               rw [coe_direction h', norm_spaceCollar, spaceCollar, inv_smul_smul₀ h.ne']
             · rw [norm_spaceCollar, sub_sub_cancel, collarProfileInv_profile]
           right_inv' := fun z hz ↦ by
             rw [spaceCollar, coe_direction (hne hz),
               collarProfile_profileInv (by have : 1 / 2 < ‖z‖ := hz; linarith), sub_sub_cancel,
               smul_inv_smul₀ (norm_ne_zero_iff.2 (hne hz))]
           open_source := isOpen_univ
           open_target := isOpen_lt continuous_const continuous_norm
           contMDiffOn_toFun := contMDiff_spaceCollar.contMDiffOn
           contMDiffOn_invFun := by
             refine (contMDiffOn_direction.mono fun z hz ↦ hne hz).prodMk ?_
             exact (contDiffOn_collarProfileInv.comp
               ((contDiff_const (c := (1 : ℝ))).contDiffOn.sub fun z hz ↦
                 (contDiffAt_norm ℝ (hne hz)).contDiffWithinAt)
               fun z (hz : 1 / 2 < ‖z‖) ↦ show 1 - ‖z‖ < 1 / 2 by linarith).contMDiffOn },
    mem_univ p, fun _ _ ↦ rfl⟩

/-- The extended collar is injective. -/
theorem injective_spaceCollar : Injective spaceCollar := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_spaceCollar, norm_spaceCollar, sub_right_inj] at hn
  have h₂ : p.2 = q.2 := strictMono_collarProfile.injective hn
  refine Prod.ext (Subtype.ext ?_) h₂
  rw [spaceCollar, spaceCollar, h₂] at h
  exact smul_right_injective V (one_sub_collarProfile_pos q.2).ne' h

/-- The extended collar meets the ball exactly at non-negative heights. -/
theorem norm_spaceCollar_le_iff {p : SphereThree × ℝ} : ‖spaceCollar p‖ ≤ 1 ↔ 0 ≤ p.2 := by
  rw [norm_spaceCollar, sub_le_self_iff]
  conv_lhs => rw [← collarProfile_zero]
  exact strictMono_collarProfile.le_iff_le

/-- The collar of the boundary sphere: the point at distance `collarProfile s` from the boundary
in the direction `u`. -/
def collar (p : SphereThree × EuclideanHalfSpace 1) : Ball :=
  ⟨spaceCollar (p.1, halfLineCoord p.2),
    norm_spaceCollar_le_iff.2 (halfLineCoord_nonneg p.2)⟩

/-- The collar read in space. -/
theorem val_collar (p : SphereThree × EuclideanHalfSpace 1) :
    val (collar p) = spaceCollar (p.1, halfLineCoord p.2) :=
  rfl

/-- The collar is an open embedding. -/
theorem isOpenEmbedding_collar : IsOpenEmbedding collar := by
  refine isOpenEmbedding_mk (i := Prod.map id halfLineCoord)
    (isLocalDiffeomorph_spaceCollar.isOpenEmbedding injective_spaceCollar) ?_ rfl fun q hq ↦ ?_
  · refine IsEmbedding.id.prodMap (.of_comp continuous_halfLineCoord continuous_halfLineMk ?_)
    convert IsEmbedding.id
    exact funext halfLineMk_coord
  · exact ⟨(q.1, halfLineMk q.2),
      Prod.ext rfl ((halfLineCoord_mk _).trans (max_eq_left (norm_spaceCollar_le_iff.1 hq)))⟩

/-! ### The open ball -/

/-- The linear identification of `ℝ¹ × ℝ` with space. -/
def ballEquiv : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The open upper half-space, carried onto the open ball. -/
def inner (p : CollarGluing.strip (EuclideanSpace ℝ (Fin 3))) : Ball :=
  ⟨OpenPartialHomeomorph.univUnitBall (ballEquiv (CollarGluing.stripLog p)), by
    have := OpenPartialHomeomorph.univUnitBall.map_source
      (mem_univ (ballEquiv (CollarGluing.stripLog p)))
    exact (mem_ball_zero_iff.1 this).le⟩

/-- The map of the open upper half-space onto the open ball, read in space. -/
theorem isLocalDiffeomorph_val_inner :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, V) ∞ (val ∘ inner) := fun p ↦ by
  have hball : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
      (OpenPartialHomeomorph.univUnitBall : V → V) (ballEquiv (CollarGluing.stripLog p)) :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  refine ((CollarGluing.isLocalDiffeomorph_stripLog (J := 𝓡 3) p).comp _ _ ?_).comp _ _ hball
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ballEquiv.toDiffeomorph.isLocalDiffeomorph _

/-- The map onto the open ball is injective. -/
theorem injective_val_inner : Injective (val ∘ inner) := fun _ _ h ↦
  CollarGluing.stripLog_injective <| ballEquiv.injective <|
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h

/-- The map onto the open ball is an open embedding. -/
theorem isOpenEmbedding_inner : IsOpenEmbedding inner :=
  isOpenEmbedding_mk (i := id)
    (isLocalDiffeomorph_val_inner.isOpenEmbedding injective_val_inner) IsEmbedding.id rfl
    fun b _ ↦ ⟨b, rfl⟩

/-- The inner piece fills the open ball. -/
theorem exists_inner_eq {z : Ball} (hz : ‖val z‖ < 1) : ∃ p, inner p = z := by
  obtain ⟨p, hp⟩ := CollarGluing.stripLog_surjective
    (ballEquiv.symm (OpenPartialHomeomorph.univUnitBall.symm (val z)))
  refine ⟨p, val_injective ?_⟩
  show OpenPartialHomeomorph.univUnitBall (ballEquiv (CollarGluing.stripLog p)) = val z
  rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  exact OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hz)

/-- The inner piece lies in the open ball. -/
theorem norm_val_inner_lt (p : CollarGluing.strip (EuclideanSpace ℝ (Fin 3))) :
    ‖val (inner p)‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))

/-- The collar fills the points of norm above one half. -/
theorem exists_collar_eq {z : Ball} (hz : 1 / 2 < ‖val z‖) : ∃ p, collar p = z := by
  have hne : val z ≠ 0 := fun h ↦ by norm_num [h] at hz
  have hlt : 1 - ‖val z‖ < 1 / 2 := by linarith
  refine ⟨(direction (val z), halfLineMk (collarProfileInv (1 - ‖val z‖))), val_injective ?_⟩
  rw [val_collar, halfLineCoord_mk,
    max_eq_left (collarProfileInv_nonneg (by linarith [z.norm_val_le]) hlt), spaceCollar,
    coe_direction hne, collarProfile_profileInv hlt, sub_sub_cancel,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]

/-! ### The smooth structure -/

/-- The two pieces of the ball. -/
def cover : CollarGluing.strip (EuclideanSpace ℝ (Fin 3)) ⊕ SphereThree × EuclideanHalfSpace 1 →
    Ball :=
  Sum.elim inner collar

/-- The two pieces form a local homeomorphism. -/
theorem isLocalHomeomorph_cover : IsLocalHomeomorph cover := by
  intro x
  rcases x with p | p
  · have h : IsLocalHomeomorphOn (cover ∘ Sum.inl) univ :=
      isOpenEmbedding_inner.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩
  · have h : IsLocalHomeomorphOn (cover ∘ Sum.inr) univ :=
      isOpenEmbedding_collar.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩

/-- The two pieces cover the ball. -/
theorem surjective_cover : Surjective cover := fun z ↦ by
  rcases lt_or_ge ‖val z‖ 1 with hz | hz
  · obtain ⟨p, hp⟩ := exists_inner_eq hz
    exact ⟨.inl p, hp⟩
  · obtain ⟨p, hp⟩ := exists_collar_eq (z := z) (by linarith)
    exact ⟨.inr p, hp⟩

/-- Off its zero section the collar is a local diffeomorphism into space. -/
theorem isLocalDiffeomorphAt_val_collar {p : SphereThree × EuclideanHalfSpace 1}
    (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, V) ∞ (val ∘ collar) p :=
  (((Diffeomorph.refl (𝓡 3) SphereThree ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorphAt_halfLineCoord hp)).comp _ _ (isLocalDiffeomorph_spaceCollar _)

/-- The two pieces have smooth changes of chart. -/
theorem hasSmoothLifts_cover : HasSmoothLifts ((𝓡 3).prod (𝓡∂ 1)) ∞ cover := by
  refine HasSmoothLifts.sumElim isOpenEmbedding_inner.injective.hasSmoothLifts
    isOpenEmbedding_collar.injective.hasSmoothLifts fun q p h ↦ ?_
  have hq : 0 < halfLineCoord q.2 := by
    by_contra hq
    have h₁ := norm_val_inner_lt p
    rw [← h, val_collar, norm_spaceCollar, le_antisymm (not_lt.1 hq) (halfLineCoord_nonneg _),
      collarProfile_zero] at h₁
    norm_num at h₁
  have hv := congrArg val h
  have h₁ := isLocalDiffeomorph_val_inner p
  have h₂ := h₁.localInverse_isLocalDiffeomorphAt
  rw [show (val ∘ inner) p = (val ∘ collar) q from hv.symm] at h₂
  have hsrc : (val ∘ collar) q ∈ h₁.localInverse.source := by
    rw [show (val ∘ collar) q = (val ∘ inner) p from hv]
    exact h₁.localInverse_mem_source
  refine ⟨h₁.localInverse ∘ val ∘ collar,
    (isLocalDiffeomorphAt_val_collar hq).comp _ _ h₂, ?_, ?_⟩
  · refine injective_val_inner ?_
    exact (h₁.localInverse_right_inv hsrc).trans hv
  · filter_upwards [(continuous_val.comp isOpenEmbedding_collar.continuous).continuousAt
      |>.preimage_mem_nhds (h₁.localInverse.open_source.mem_nhds hsrc)] with z hz
    exact val_injective (h₁.localInverse_right_inv hz)

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1))
    Ball :=
  isLocalHomeomorph_cover.chartedSpace surjective_cover

instance : IsManifold ((𝓡 3).prod (𝓡∂ 1)) ∞ Ball :=
  hasSmoothLifts_cover.isManifold isLocalHomeomorph_cover surjective_cover

/-- The two pieces form a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) ((𝓡 3).prod (𝓡∂ 1)) ∞ cover :=
  hasSmoothLifts_cover.isLocalDiffeomorph isLocalHomeomorph_cover surjective_cover

/-- The inner piece is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inner :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) ((𝓡 3).prod (𝓡∂ 1)) ∞ inner := fun p ↦
  (isLocalDiffeomorph_inl (M' := SphereThree × EuclideanHalfSpace 1) p).comp _ _
    (isLocalDiffeomorph_cover _)

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) ((𝓡 3).prod (𝓡∂ 1)) ∞ collar := fun p ↦
  (isLocalDiffeomorph_inr (M' := CollarGluing.strip (EuclideanSpace ℝ (Fin 3))) p).comp _ _
    (isLocalDiffeomorph_cover _)

/-- The inclusion into space is smooth. -/
theorem contMDiff_val : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, V) ∞ val := fun z ↦ by
  obtain ⟨p | p, rfl⟩ := surjective_cover z
  · exact (isLocalDiffeomorph_inner p).contMDiffAt_comp_iff_o.1
      (isLocalDiffeomorph_val_inner p).contMDiffAt
  · exact (isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1
      ((contMDiff_spaceCollar.comp
        (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd))) p)

/-- In the open ball the inclusion into space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {z : Ball} (hz : ‖val z‖ < 1) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, V) ∞ val z := by
  obtain ⟨p, rfl⟩ := exists_inner_eq hz
  exact (isLocalDiffeomorph_inner p).of_comp_right (isLocalDiffeomorph_val_inner p)

/-- Points of norm below one are interior points. -/
theorem isInteriorPoint_of_norm_lt {z : Ball} (hz : ‖val z‖ < 1) :
    ((𝓡 3).prod (𝓡∂ 1)).IsInteriorPoint z :=
  ((isLocalDiffeomorphAt_val hz).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint

/-- The collar meets the sphere in its zero section. -/
theorem norm_val_collar_eq_one_iff {p : SphereThree × EuclideanHalfSpace 1} :
    ‖val (collar p)‖ = 1 ↔ p.2 = 0 := by
  rw [val_collar, norm_spaceCollar, sub_eq_self]
  dsimp only
  rw [← collarProfile_zero, strictMono_collarProfile.injective.eq_iff, halfLineCoord_eq_zero]

/-- The boundary of the ball is the zero section of the collar. -/
theorem boundary_eq :
    ((𝓡 3).prod (𝓡∂ 1)).boundary Ball = collar '' {p | p.2 = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h : ¬‖val z‖ < 1 := fun h ↦ ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
      _).1 (isInteriorPoint_of_norm_lt h)) hz
    obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by linarith)
    exact ⟨p, norm_val_collar_eq_one_iff.1 (le_antisymm (norm_val_le _) (not_lt.1 h)), rfl⟩
  · rintro ⟨⟨u, s⟩, hs, rfl⟩
    refine ((isLocalDiffeomorph_collar (u, s)).isBoundaryPoint_iff (by simp)).1 ?_
    have : (u, s) ∈ ((𝓡 3).prod (𝓡∂ 1)).boundary (SphereThree × EuclideanHalfSpace 1) := by
      rw [boundary_prod_halfLine]
      exact halfLineCoord_eq_zero.2 hs
    exact this

/-- The points of norm one are boundary points. -/
theorem mem_boundary_of_norm_eq_one {z : Ball} (hz : ‖val z‖ = 1) :
    z ∈ (collarModel 3).boundary Ball := by
  obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by rw [hz]; norm_num)
  rw [boundary_eq]
  exact ⟨p, norm_val_collar_eq_one_iff.1 hz, rfl⟩

/-- Interior points have norm less than one. -/
theorem norm_val_lt_one {z : Ball} (hz : (collarModel 3).IsInteriorPoint z) : ‖val z‖ < 1 :=
  lt_of_le_of_ne z.norm_val_le fun h ↦
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hz
      (mem_boundary_of_norm_eq_one h)

/-- The inclusion of the ball into space has bijective differentials, also on the boundary. -/
theorem bijective_differential_val (z : Ball) :
    Bijective (differential (collarModel 3) 𝓘(ℝ, V) val z) := by
  by_cases hz : ‖val z‖ < 1
  · exact bijective_differential (isLocalDiffeomorphAt_val hz) (by simp)
  obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by linarith)
  have hcoord : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero
  have hd : Bijective (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) := by
    have h : halfLineCoord = (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ) ∘ (𝓡∂ 1) := rfl
    have h' : differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 = EuclideanSpace.proj (0 : Fin 1) := by
      rw [h]
      refine (((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp p.2
        (𝓡∂ 1).hasMFDerivAt).mfderiv.trans ?_
      exact ContinuousLinearMap.comp_id _
    rw [h']
    exact ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
      fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) id p.1 := mdifferentiableAt_id
  have hprod : differential (collarModel 3) ((𝓡 3).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p =
      (ContinuousLinearMap.id ℝ _).prodMap (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) :=
    (((hasMFDerivAt_id (I := 𝓡 3) p.1)).prodMap hcoord.hasMFDerivAt).mfderiv.trans
      (by rw [mfderiv_id]; rfl)
  have hcomp : differential (collarModel 3) 𝓘(ℝ, V) (val ∘ collar) p =
      (differential ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) spaceCollar (p.1, halfLineCoord p.2)).comp
        (differential (collarModel 3) ((𝓡 3).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p) :=
    differential_comp (f := Prod.map id halfLineCoord)
      ((isLocalDiffeomorph_spaceCollar _).mdifferentiableAt (by simp))
      (hid.prodMap hcoord)
  have hbij : Bijective (differential (collarModel 3) 𝓘(ℝ, V) (val ∘ collar) p) := by
    rw [hcomp, hprod]
    exact (bijective_differential (isLocalDiffeomorph_spaceCollar _) (by simp)).comp
      (bijective_id.prodMap hd)
  rw [differential_comp ((contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))] at hbij
  exact ((bijective_differential (isLocalDiffeomorph_collar p) (by simp)).of_comp_iff _).1 hbij

/-- The orientation of the ball pulled back from `ℝ⁴`. -/
def spaceOrientation : ManifoldOrientation (collarModel 3) Ball :=
  (standardOrientation 4).comap val (contMDiff_val.of_le (WithTop.coe_le_coe.2 le_top))
    bijective_differential_val

open scoped Classical in
/-- The orientation of the ball that bounds the oriented three-sphere. -/
def orientation : ManifoldOrientation (collarModel 3) Ball :=
  if IsOrientationPreserving orientedSphereThree.collarOrientation spaceOrientation collar
  then spaceOrientation else -spaceOrientation

/-- The collar preserves the orientation of the ball. -/
theorem isOrientationPreserving_collar :
    IsOrientationPreserving orientedSphereThree.collarOrientation orientation collar := by
  unfold orientation
  split_ifs with h
  · exact h
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPathConnected_sphere (by simp [← finrank_eq_rank]) (0 : V)
      zero_le_one).isConnected.isPreconnected
  exact isOrientationPreserving_neg_of_not (X := orientedSphereThree)
    (hX := inferInstanceAs (PreconnectedSpace SphereThree)) isLocalDiffeomorph_collar h

end Ball

/-- The closed four-ball as a bordism from the three-sphere to nothing. -/
def ballBordism : Bordism orientedSphereThree (ClosedOrientedManifold.empty 3) where
  carrier := Ball
  orientation := Ball.orientation
  inCollar := Ball.collar
  outCollar := isEmptyElim
  isOpenEmbedding_inCollar := Ball.isOpenEmbedding_collar
  isOpenEmbedding_outCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isLocalDiffeomorph_inCollar := Ball.isLocalDiffeomorph_collar
  isLocalDiffeomorph_outCollar := isEmptyElim
  isOrientationPreserving_inCollar := Ball.isOrientationPreserving_collar
  isOrientationReversing_outCollar := isEmptyElim
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by
    refine Ball.boundary_eq.trans ?_
    simp [Set.eq_empty_of_isEmpty]
    rfl

/-- The spin structure of the four-ball given by its immersion in the quaternions. -/
def ballSpinStructure : ManifoldSpinStructure ballBordism.orientation 4 :=
  let L : V ≃L[ℝ] ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  have hL : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℍ[ℝ]) ∞ L := L.contDiff.contMDiff
  spinStructure (o := Ball.orientation) (f := L ∘ Ball.val)
    ((hL.comp Ball.contMDiff_val).of_le (WithTop.coe_le_coe.2 le_top))
    (fun x ↦ by
      rw [differential_comp ((hL _).mdifferentiableAt (by simp))
        ((Ball.contMDiff_val x).mdifferentiableAt (by simp))]
      have h : differential 𝓘(ℝ, V) 𝓘(ℝ, ℍ[ℝ]) L (Ball.val x) = (L : V →L[ℝ] ℍ[ℝ]) := by
        rw [differential, mfderiv_eq_fderiv, L.fderiv]
      rw [h]
      exact L.bijective.comp (Ball.bijective_differential_val x))
    (by simp)

end Canon.SpinBall
