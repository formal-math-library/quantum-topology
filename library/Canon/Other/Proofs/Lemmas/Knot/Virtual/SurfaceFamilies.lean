import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Diagram
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussOrder
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MovingLink
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation

/-!
# Gauss diagrams of moving links over a closed surface

A link moving in a thickened closed oriented surface is a moving link over the surface in the
coordinates of a fibre atlas. At a crossing the corner is marked exactly when the upper velocity
followed by the lower one is a positive frame, so a list of the crossings of a time of general
position, read with the marks as signs, gives the Gauss diagrams of the link at that time.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- A thickened surface is three-dimensional. -/
theorem finrank_thickenedModel : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp

/-- Oriented coordinates of the thickening of a closed oriented surface. -/
abbrev SurfaceAtlas (S : ClosedOrientedManifold 2) :=
  FibreAtlas (𝓡 2) thickenedModel finrank_thickenedModel
    (Skein.thickeningOrientation S.orientation) (Prod.fst : ThickenedSurface S → S.carrier)

/-- A parameter is equivalent to itself. -/
theorem sameParam_self {n : ℕ} (a : Fin n × ℝ) : SameParam a a := ⟨rfl, 0, by simp⟩

/-- An upward or downward vertical vector completes a frame of the surface to a positive frame of
the thickening as the frame is positive or negative. -/
theorem isPositiveFrame_vertical_iff (x : S.carrier) (t : openUnitInterval)
    (v w : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    IsPositiveFrame ((Skein.thickeningOrientation S.orientation).orient (x, t))
        (fun k => ![((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), (w, 0), (0, c)]
          (Fin.cast finrank_thickenedModel k)) ↔
      IsPositiveFrame (S.orientation.orient x) (planeFrame v w) ∧ 0 < c ∨
        IsPositiveFrame (-S.orientation.orient x) (planeFrame v w) ∧ c < 0 := by
  have hfr : (fun k => ![((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), (w, 0), (0, c)]
      (Fin.cast finrank_thickenedModel k)) = prodFrame (planeFrame v w) fun _ => c := by
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · obtain ⟨j, rfl⟩ : ∃ k : Fin 2, Fin.cast finrank_euclideanSpace_fin.symm k = j :=
        ⟨Fin.cast finrank_euclideanSpace_fin j, rfl⟩
      have hidx : Fin.cast finrank_thickenedModel (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ
          (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm j))) = Fin.castSucc j := Fin.ext rfl
      rw [hidx]
      fin_cases j <;> rfl
    · have hj : j.val = 0 := by
        have := j.isLt
        simp only [finrank_self] at this
        omega
      have hidx : Fin.cast finrank_thickenedModel
          (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inr j)) = 2 :=
        Fin.ext (by simp [prodFrameEquiv, hj])
      rw [hidx]
      rfl
  have hr : Skein.heightOrientation.orient t = realOrientation :=
    Skein.heightOrientation_orient t
  rw [hfr, show (Skein.thickeningOrientation S.orientation).orient (x, t) =
    prodOrientation (S.orientation.orient x) (Skein.heightOrientation.orient t) from rfl,
    isPositiveFrame_prodOrientation_iff, hr]
  have hb : ∀ b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ, b.det (fun _ => c) = c * b.det fun _ => 1 := by
    intro b
    rw [show (fun _ : Fin (finrank ℝ ℝ) => c) = fun k => (fun _ => c) k • (1 : ℝ) from
      funext fun _ => (mul_one c).symm, b.det.map_smul_univ]
    simp
  rw [realOrientation, Basis.isPositiveFrame_orientation,
    show -((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
      -rayOfNeZero ℝ _ (Basis.det_ne_zero _) from rfl,
    isPositiveFrame_neg_rayOfNeZero, hb, Basis.det_reindex]
  simp [Basis.det_apply, Basis.toMatrix_apply]

/-- An independent pair is a positive or a negative frame. -/
theorem isPositiveFrame_or_neg (x : S.carrier) {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) :
    IsPositiveFrame (S.orientation.orient x) (planeFrame v w) ∨
      IsPositiveFrame (-S.orientation.orient x) (planeFrame v w) := by
  generalize S.orientation.orient x = o
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero]
  have hli : LinearIndependent ℝ (planeFrame v w) :=
    h.comp _ (Fin.cast_injective finrank_euclideanSpace_fin)
  have hne := (f.map_basis_ne_zero_iff
    (basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _))).2 hf
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hne
  exact hne.gt_or_lt.imp id id

namespace SurfaceFamily

variable {A : SurfaceAtlas S} (G : SurfaceFamily A)

/-- The height of a moving point in the thickening. -/
def level (i : Fin G.numComponents) (z : ℝ × ℝ) : ℝ := (G.curve i z).2

variable {G} {τ : ℝ}

/-- Equivalent parameters have one height. -/
theorem level_eq_of_sameParam {a b : Fin G.numComponents × ℝ} (h : SameParam a b) (τ : ℝ) :
    G.level b.1 (τ, b.2) = G.level a.1 (τ, a.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [level, level, ← h₁, hk, curve_add_int]

/-- Distinct parameters over one point of the surface have different heights. -/
theorem level_ne (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) : G.level a.1 (τ, a.2) ≠ G.level b.1 (τ, b.2) := fun h =>
  hm.2 (G.injective τ hτ _ _ _ _ (Prod.ext hm.1 (Subtype.ext h)))

/-- A corner is marked exactly when the velocities form a positive frame just in the case that
the second branch is the lower one. -/
theorem isMarkedAt_iff_positiveFrame (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) (hli : LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b]) :
    G.IsMarkedAt τ a b ↔
      (IsPositiveFrame (S.orientation.orient (G.shadow a.1 (τ, a.2)))
          (planeFrame (G.velocity τ a) (G.velocity τ b)) ↔
        G.level b.1 (τ, b.2) < G.level a.1 (τ, a.2)) := by
  set x := G.shadow a.1 (τ, a.2) with hx_def
  set v := G.velocity τ a
  set w := G.velocity τ b
  have hx : x ∈ A.base x := A.mem_base x
  have hbx : G.shadow b.1 (τ, b.2) = x := hm.1.symm
  -- the height in the thickening as a function of the height in the coordinates at `x`
  set r : ℝ → ℝ := fun h => ((A.point x x h).2 : ℝ) with hr_def
  set c : ℝ → ℝ := fun h => (A.vertical x x h).2
  have hsnd : ∀ y : ThickenedSurface S, MDifferentiableAt thickenedModel 𝓘(ℝ)
      (fun z : ThickenedSurface S => (z.2 : ℝ)) y := fun y =>
    ((contMDiff_subtype_val.comp contMDiff_snd) y).mdifferentiableAt (n := ∞) (by simp)
  have hval : ∀ (y : ThickenedSurface S) (z : EuclideanSpace ℝ (Fin 2) × ℝ),
      differential thickenedModel 𝓘(ℝ) (fun z : ThickenedSurface S => (z.2 : ℝ)) y z = z.2 :=
    fun y z => by
    have h := mfderiv_comp (I' := 𝓘(ℝ)) (g := (Subtype.val : openUnitInterval → ℝ))
      (f := (Prod.snd : ThickenedSurface S → openUnitInterval)) y
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_snd (n := ∞) (I := 𝓡 2) (J := 𝓘(ℝ))).mdifferentiableAt (by simp))
    rw [mfderiv_snd] at h
    refine (DFunLike.congr_fun h z).trans ?_
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) y.2 z.2 = z.2
    rw [mfderiv_opens_val]
    rfl
  have hder : ∀ h ∈ Ioo (-1 : ℝ) 1, HasDerivAt r (c h) h := fun h hh => by
    have h₁ := hasDerivAt_comp_curve (hsnd (A.point x x h))
      ((A.contMDiffAt_fibre hx hh).mdifferentiableAt (by simp))
    exact h₁.congr_deriv (hval _ _)
  have hfst : ∀ (y : ThickenedSurface S) (z : EuclideanSpace ℝ (Fin 2) × ℝ),
      differential thickenedModel (𝓡 2) (Prod.fst : ThickenedSurface S → S.carrier) y z = z.1 :=
    fun y z => by
    rw [differential, mfderiv_fst]
    rfl
  have hvert : ∀ h ∈ Ioo (-1 : ℝ) 1, A.vertical x x h = (0, c h) := fun h hh =>
    Prod.ext (by have := A.proj_vertical hx hh; rwa [hfst] at this) rfl
  have hne : ∀ h ∈ Ioo (-1 : ℝ) 1, c h ≠ 0 := fun h hh h0 => by
    have h1 := A.height_vertical hx hh
    rw [hvert h hh, h0] at h1
    exact zero_ne_one ((map_zero _).symm.trans h1)
  have hsign : ∀ h ∈ Ioo (-1 : ℝ) 1,
      (0 < A.coordCross x x v w ↔ (IsPositiveFrame (S.orientation.orient x) (planeFrame v w) ↔
        0 < c h)) := fun h hh => by
    have hp : (A.point x x h).1 = x := A.proj_point x x hx h hh
    have h1 := A.positive x (A.point x x h) (by rwa [hp]) ((v, 0)) ((w, 0))
      (A.vertical x x h) (A.proj_vertical hx hh)
    rw [A.height_vertical hx hh, mul_one, hfst, hfst, hp, hvert h hh] at h1
    rw [show A.point x x h = (x, (A.point x x h).2) from Prod.ext hp rfl] at h1
    rw [isPositiveFrame_vertical_iff] at h1
    rw [FibreAtlas.coordCross, FibreAtlas.coordDiff, ← h1]
    rcases lt_or_gt_of_ne (hne h hh) with hc | hc <;>
      rcases isPositiveFrame_or_neg x hli with hf | hf
    · exact iff_of_false (fun e => e.elim (fun e => hc.not_gt e.2) fun e => hf.not_neg e.1)
        fun e => hc.not_gt (e.1 hf)
    · exact iff_of_true (Or.inr ⟨hf, hc⟩)
        (iff_of_false (fun e => e.not_neg hf) hc.not_gt)
    · exact iff_of_true (Or.inl ⟨hf, hc⟩) (iff_of_true hf hc)
    · exact iff_of_false (fun e => e.elim (fun e => e.1.not_neg hf) fun e => hc.not_gt e.2)
        fun e => (e.2 hc).not_neg hf
  -- the two heights
  set ha := G.height x a.1 (τ, a.2)
  set hb := G.height x b.1 (τ, b.2)
  have hma : ha ∈ Ioo (-1 : ℝ) 1 := A.height_mem x _ hx
  have hmb : hb ∈ Ioo (-1 : ℝ) 1 := A.height_mem x _ (show G.shadow b.1 (τ, b.2) ∈ _ by rwa [hbx])
  have hra : r ha = G.level a.1 (τ, a.2) := by
    have h := A.point_height x (G.curve a.1 (τ, a.2)) hx
    exact congrArg (fun y : ThickenedSurface S => (y.2 : ℝ)) h
  have hrb : r hb = G.level b.1 (τ, b.2) := by
    have h := A.point_height x (G.curve b.1 (τ, b.2))
      (show G.shadow b.1 (τ, b.2) ∈ _ by rwa [hbx])
    rw [show (G.curve b.1 (τ, b.2)).1 = x from hbx] at h
    exact congrArg (fun y : ThickenedSurface S => (y.2 : ℝ)) h
  have hlev := level_ne hτ hm
  have hne' : hb ≠ ha := fun e => hlev (by rw [← hra, ← hrb, e])
  have hcross : A.coordCross x x v w ≠ 0 := fun e => (A.coordCross_eq_zero_iff hx v w).1 e hli
  have hpart : G.IsMarkedAt τ a b ↔ (0 < A.coordCross x x v w ↔ hb < ha) := by
    rw [IsMarkedAt, and_iff_right hm, G.partialParam_plane hx,
      G.partialParam_plane (show G.shadow b.1 (τ, b.2) ∈ _ by rwa [hbx]), hbx,
      ← FibreAtlas.coordCross, mul_pos_iff, sub_pos, sub_neg]
    change 0 < A.coordCross x x v w ∧ hb < ha ∨ A.coordCross x x v w < 0 ∧ ha < hb ↔ _
    rcases lt_or_gt_of_ne hcross with e | e <;> rcases lt_or_gt_of_ne hne' with e' | e' <;>
      simp [e, e', e.not_gt, e'.not_gt]
  have hmono : (hb < ha ↔ (0 < c ha ↔ G.level b.1 (τ, b.2) < G.level a.1 (τ, a.2))) := by
    rw [← hra, ← hrb]
    have hs : ∀ h ∈ Ioo (-1 : ℝ) 1, (0 < c h ↔ 0 < c ha) := fun h hh => by
      have e₁ := hsign h hh
      have e₂ := hsign ha hma
      revert e₁ e₂
      generalize (0 < A.coordCross x x v w) = p, (0 < c h) = q, (0 < c ha) = r,
        IsPositiveFrame (S.orientation.orient x) (planeFrame v w) = u
      intro e₁ e₂
      tauto
    have hcont : ContinuousOn r (Ioo (-1) 1) := fun h hh =>
      (hder h hh).continuousAt.continuousWithinAt
    by_cases hp : 0 < c ha
    · have hmr : StrictMonoOn r (Ioo (-1) 1) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) hcont
          (fun h hh => (hder h (interior_subset hh)).hasDerivWithinAt)
          fun h hh => (hs h (interior_subset hh)).2 hp
      simp [hp, hmr.lt_iff_lt hmb hma]
    · have hmr : StrictAntiOn r (Ioo (-1) 1) :=
        strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _) hcont
          (fun h hh => (hder h (interior_subset hh)).hasDerivWithinAt) fun h hh =>
            (not_lt.1 fun e => hp ((hs h (interior_subset hh)).1 e)).lt_of_ne
              (hne h (interior_subset hh))
      simp only [hp, false_iff, hmr.lt_iff_gt hmb hma, not_lt]
      exact ⟨le_of_lt, fun e => e.lt_of_ne hne'⟩
  rw [hpart, hsign ha hma, hmono]
  by_cases q : IsPositiveFrame (S.orientation.orient x) (planeFrame v w) <;>
    by_cases q₁ : 0 < c ha <;>
      by_cases q₂ : G.level b.1 (τ, b.2) < G.level a.1 (τ, a.2) <;> simp [q, q₁, q₂]

/-- The link at one time has a regular projection exactly when the moving link is in general
position then. -/
theorem isGeneric_linkAt_iff (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (G.linkAt hτ).IsGeneric ↔ G.IsGenericAt τ := by
  have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hs : ∀ a : Fin G.numComponents × ℝ, SameParam (a.1, Int.fract a.2) a :=
    (G.linkAt hτ).sameParam_fract
  refine ⟨fun h => ⟨fun a => h.immersed a.1 a.2, fun a b hab => ?_, fun a b c hab hac => ?_⟩,
    fun h => h.isGeneric_linkAt hτ⟩
  · have hm := hab.congr (hs a).symm (hs b).symm
    rw [velocity_eq_of_sameParam (hs a), velocity_eq_of_sameParam (hs b)]
    exact h.transverse _ _ (hI _) (hI _) (fun e => hm.2 (e ▸ sameParam_self _)) hm.1
  · have hm := hab.congr (hs a).symm (hs b).symm
    have hm' := hac.congr (hs a).symm (hs c).symm
    rcases h.double _ _ _ (hI a.2) (hI b.2) (hI c.2) hm.1 hm'.1 with e | e | e
    exacts [absurd (e ▸ sameParam_self _) hm.2, absurd (e ▸ sameParam_self _) hm'.2,
      (hs b).symm.trans (e ▸ hs c)]

/-- A parameter of the link at one time is a double point exactly when it meets another. -/
theorem isDoublePoint_linkAt_iff (hτ : τ ∈ Icc (0 : ℝ) 1) (a : Fin G.numComponents × ℝ) :
    (G.linkAt hτ).IsDoublePoint a ↔ ∃ b, G.IsMeeting τ a b := by
  constructor
  · rintro ⟨b, -, hne, he⟩
    exact ⟨b, he.symm, fun e => hne ⟨e.1.symm, by obtain ⟨-, k, hk⟩ := e.symm; exact ⟨k, hk⟩⟩⟩
  · rintro ⟨b, hm⟩
    have hb : Int.fract b.2 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hb' : SameParam (b.1, Int.fract b.2) b := (G.linkAt hτ).sameParam_fract b
    have hm' := hm.congr (sameParam_self a) hb'.symm
    exact ⟨_, hb, fun ⟨e, k, hk⟩ => hm'.2 (SameParam.symm ⟨e, k, hk⟩), hm'.1.symm⟩

variable (G) in
/-- `P` lists every meeting at the time `τ` once, the upper branch first, and `s` records which
of them are marked. -/
structure IsListing (τ : ℝ) {C : Type*} (P : C × Bool → Fin G.numComponents × ℝ)
    (s : C → Bool) : Prop where
  isMeeting : ∀ c, G.IsMeeting τ (P (c, true)) (P (c, false))
  level_lt : ∀ c, G.level (P (c, false)).1 (τ, (P (c, false)).2) <
    G.level (P (c, true)).1 (τ, (P (c, true)).2)
  eq_of_sameParam : ∀ x y, SameParam (P x) (P y) → x = y
  exists_of_isMeeting : ∀ a b, G.IsMeeting τ a b →
    ∃ c β, SameParam (P (c, β)) a ∧ SameParam (P (c, !β)) b
  isPositive_iff : ∀ c, s c = true ↔ G.IsMarkedAt τ (P (c, true)) (P (c, false))

/-- The Gauss diagrams of the link at a time of general position are those read from a list of
its crossings. -/
theorem IsListing.isGaussDiagramOf_linkAt_iff {C : Type*}
    {P : C × Bool → Fin G.numComponents × ℝ} {s : C → Bool} (hP : G.IsListing τ P s)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hgen : G.IsGenericAt τ) {D : GaussDiagram} :
    D.IsGaussDiagramOf (G.linkAt hτ) ↔ D.IsReadFrom P s := by
  have hmark : ∀ c, s c = true ↔ IsPositiveFrame
      (S.orientation.orient (G.shadow (P (c, true)).1 (τ, (P (c, true)).2)))
      (planeFrame (G.velocity τ (P (c, true))) (G.velocity τ (P (c, false)))) := fun c => by
    rw [hP.isPositive_iff, isMarkedAt_iff_positiveFrame hτ (hP.isMeeting c)
      (hgen.transverse _ _ (hP.isMeeting c))]
    simp [hP.level_lt c]
  have hdouble : ∀ x, ∃ b, G.IsMeeting τ (P x) b := by
    rintro ⟨c, _ | _⟩
    exacts [⟨_, (hP.isMeeting c).symm⟩, ⟨_, hP.isMeeting c⟩]
  constructor
  · rintro ⟨-, v, hinj, hrange, harr, hnext, hempty⟩
    have hmem : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
    have hsep : ∀ x y, SameParam (v x) (v y) → x = y := fun x y e =>
      hinj ((G.linkAt hτ).eq_of_sameParam_of_mem (hmem x) (hmem y) e)
    have hmeet : ∀ a, G.IsMeeting τ (v (a, true)) (v (a, false)) := fun a =>
      ⟨(harr a).1, fun e => by simpa using hsep _ _ e⟩
    have hlow : ∀ a, G.level (v (a, false)).1 (τ, (v (a, false)).2) <
        G.level (v (a, true)).1 (τ, (v (a, true)).2) := fun a => (harr a).2.1
    -- the listed crossing of an arrow
    have hex : ∀ a, ∃ c, ∀ β, SameParam (P (c, β)) (v (a, β)) := fun a => by
      obtain ⟨c, β, h₁, h₂⟩ := hP.exists_of_isMeeting _ _ (hmeet a)
      cases β
      · exact absurd ((level_eq_of_sameParam h₁ τ).trans_lt
          ((hP.level_lt c).trans_eq (level_eq_of_sameParam h₂ τ).symm)) (hlow a).not_gt
      · exact ⟨c, fun β => by cases β; exacts [h₂, h₁]⟩
    choose f hf using hex
    have hfb : Function.Bijective f := by
      refine ⟨fun a b he => congrArg Prod.fst
        (hsep (a, true) (b, true) ((hf a true).symm.trans (he ▸ hf b true))), fun c => ?_⟩
      obtain ⟨b, hb⟩ := hdouble (c, true)
      have hu : Int.fract (P (c, true)).2 ∈ Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hu' : SameParam ((P (c, true)).1, Int.fract (P (c, true)).2) (P (c, true)) :=
        (G.linkAt hτ).sameParam_fract _
      obtain ⟨⟨a, β⟩, ha⟩ := (hrange _).2 ⟨hu, (isDoublePoint_linkAt_iff hτ _).2
        ⟨b, hb.congr hu'.symm (sameParam_self b)⟩⟩
      exact ⟨a, congrArg Prod.fst
        (hP.eq_of_sameParam (f a, β) (c, true) ((hf a β).trans (ha ▸ hu')))⟩
    set e := Equiv.ofBijective f hfb
    have hread : D.IsReadFrom (fun x => v (e.symm x.1, x.2)) s := by
      refine ⟨e, fun a => ?_, ?_⟩
      · rw [Bool.eq_iff_iff, hmark, (harr a).2.2]
        show IsPositiveFrame (S.orientation.orient (G.shadow (v (a, true)).1 (τ, (v (a, true)).2)))
          (planeFrame (G.velocity τ (v (a, true))) (G.velocity τ (v (a, false)))) ↔ _
        rw [shadow_eq_of_sameParam (hf a true) τ, velocity_eq_of_sameParam (hf a true) τ,
          velocity_eq_of_sameParam (hf a false) τ]
        rfl
      · rw [show ((fun x : C × Bool => v (e.symm x.1, x.2)) ∘ Prod.map e id) = v from
          funext fun x => by simp [Prod.map]]
        refine ⟨hsep, fun x => (hnext x).1, fun x z hz => ?_, hempty⟩
        obtain ⟨-, δ, h0, h1, hk, hno⟩ := hnext x
        rw [circleGap_eq h0 h1 hk]
        by_contra hlt
        push Not at hlt
        refine hno ((v x).2 + circleGap (v x).2 (v z).2)
          ⟨by linarith [circleGap_pos (v x).2 (v z).2], by linarith⟩
          ((isDoublePoint_linkAt_iff hτ _).2 ?_)
        obtain ⟨k, hk'⟩ := exists_add_circleGap (v x).2 (v z).2
        obtain ⟨b, hb⟩ := (isDoublePoint_linkAt_iff hτ _).1 ((hrange _).1 ⟨z, rfl⟩).2
        exact ⟨b, hb.congr ⟨hz, k, hk'⟩ (sameParam_self b)⟩
    refine hread.congr fun x => ?_
    obtain ⟨a, ha⟩ := hfb.2 x.1
    rw [show e.symm x.1 = a from e.symm_apply_eq.2 ha.symm, show x = (f a, x.2) from
      Prod.ext ha.symm rfl]
    exact (hf a x.2).symm
  · rintro ⟨e, hs, hF⟩
    set v : Fin D.numArrows × Bool → Fin G.numComponents × ℝ := fun x =>
      ((P (Prod.map e id x)).1, Int.fract (P (Prod.map e id x)).2)
    have hv : ∀ x, SameParam (v x) (P (Prod.map e id x)) := fun x =>
      (G.linkAt hτ).sameParam_fract _
    have hmem : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hmap : Function.Bijective (Prod.map e (id : Bool → Bool)) :=
      ⟨e.injective.prodMap Function.injective_id, fun y => ⟨(e.symm y.1, y.2), by simp⟩⟩
    refine ⟨(isGeneric_linkAt_iff hτ).2 hgen, v, fun x y he => hmap.1 (hP.eq_of_sameParam _ _
      ((hv x).symm.trans (he ▸ hv y))), fun p => ⟨?_, ?_⟩, fun a => ⟨?_, ?_, ?_⟩,
      fun x => ⟨hF.next_component x, ?_⟩, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨b, hb⟩ := hdouble (Prod.map e id x)
      exact ⟨hmem x, (isDoublePoint_linkAt_iff hτ _).2
        ⟨b, hb.congr (hv x).symm (sameParam_self b)⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨b, hb⟩ := (isDoublePoint_linkAt_iff hτ _).1 hd
      obtain ⟨c, β, h₁, -⟩ := hP.exists_of_isMeeting _ _ hb
      obtain ⟨x, hx⟩ := hmap.2 (c, β)
      exact ⟨x, (G.linkAt hτ).eq_of_sameParam_of_mem (hmem x) hp ((hv x).trans (hx ▸ h₁))⟩
    · exact ((hP.isMeeting (e a)).congr (hv (a, true)).symm (hv (a, false)).symm).1
    · show G.level (v (a, false)).1 (τ, (v (a, false)).2) <
        G.level (v (a, true)).1 (τ, (v (a, true)).2)
      rw [← level_eq_of_sameParam (hv (a, false)), ← level_eq_of_sameParam (hv (a, true))]
      exact hP.level_lt (e a)
    · rw [hs, hmark]
      show _ ↔ IsPositiveFrame
        (S.orientation.orient (G.shadow (v (a, true)).1 (τ, (v (a, true)).2)))
        (planeFrame (G.velocity τ (v (a, true))) (G.velocity τ (v (a, false))))
      rw [← shadow_eq_of_sameParam (hv (a, true)) τ, ← velocity_eq_of_sameParam (hv (a, true)) τ,
        ← velocity_eq_of_sameParam (hv (a, false)) τ]
      rfl
    · refine ⟨circleGap (v x).2 (v (D.next x)).2, circleGap_pos _ _, circleGap_le_one _ _,
        exists_add_circleGap _ _, fun u hu hd => ?_⟩
      obtain ⟨b, hb⟩ := (isDoublePoint_linkAt_iff hτ _).1 hd
      obtain ⟨c, β, h₁, -⟩ := hP.exists_of_isMeeting _ _ hb
      obtain ⟨z, hz⟩ := hmap.2 (c, β)
      obtain ⟨hc, k, hk⟩ := (hv z).trans (hz ▸ h₁)
      have hle := hF.next_le x z hc
      have hgap : circleGap (v x).2 (v z).2 = u - (v x).2 :=
        circleGap_eq (by linarith [hu.1])
          (by linarith [hu.2, circleGap_le_one (v x).2 (v (D.next x)).2]) ⟨k, by linarith⟩
      have hsame : ∀ y w, circleGap (v y).2 (v w).2 =
          circleGap (P (Prod.map e id y)).2 (P (Prod.map e id w)).2 := fun y w => by
        obtain ⟨-, l, hl⟩ := hv y
        obtain ⟨-, m, hm⟩ := hv w
        rw [hl, hm, circleGap_add_int_left, circleGap_add_int_right]
      rw [hsame] at hgap
      have hu₂ := hu.2
      rw [hsame] at hu₂
      simp only [Function.comp_apply] at hle
      linarith
    · exact hF.numEmptyCircles_eq

end SurfaceFamily

/-- Isotopic links are the ends of a moving link, whose Gauss diagrams at the ends include
theirs. -/
theorem SurfaceLink.IsIsotopic.exists_surfaceFamily {L L' : SurfaceLink S} (h : L.IsIsotopic L')
    (A : SurfaceAtlas S) :
    ∃ G : SurfaceFamily A,
      (∀ D : GaussDiagram, D.IsGaussDiagramOf L →
        D.IsGaussDiagramOf (G.linkAt (τ := 0) (left_mem_Icc.2 zero_le_one))) ∧
      ∀ D : GaussDiagram, D.IsGaussDiagramOf L' →
        D.IsGaussDiagramOf (G.linkAt (τ := 1) (right_mem_Icc.2 zero_le_one)) := by
  obtain ⟨e, ψ, Φ, hΦ, hfam, h₀, h₁⟩ := h
  let G : SurfaceFamily A :=
    { numComponents := L.numComponents
      curve := Φ
      contMDiff := hΦ
      periodic := fun i τ => (hfam τ).periodic i
      isInteriorPoint := fun _ _ _ _ => BoundarylessManifold.isInteriorPoint
      injective := fun τ _ => (hfam τ).eq_imp
      immersed := fun τ _ => (hfam τ).velocity_ne_zero }
  have hid : ∀ x ∈ (univ : Set S.carrier), PreservesOrientation
      (differential (𝓡 2) (𝓡 2) id x).toLinearMap (S.orientation.orient x)
      (S.orientation.orient (id x)) := fun x _ => by
    rw [differential, mfderiv_id]
    exact preservesOrientation_id _
  refine ⟨G, fun D hD => ?_, fun D hD => ?_⟩
  · exact hD.map (L' := G.linkAt (τ := 0) (left_mem_Icc.2 zero_le_one)) isOpen_univ (subset_univ _)
      contMDiffOn_id (injOn_id _) hid (Equiv.refl _) (fun _ => CircleReparam.id)
      fun i t => h₀ i t
  · refine hD.map (L' := G.linkAt (τ := 1) (right_mem_Icc.2 zero_le_one)) isOpen_univ (subset_univ _)
      contMDiffOn_id (injOn_id _) hid e.symm (fun i => (ψ (e.symm i)).symm) fun i t => ?_
    show Φ (e.symm i) (1, (ψ (e.symm i)).symm.toFun t) = L'.curve i t
    rw [h₁, e.apply_symm_apply]
    simp [CircleReparam.symm, CircleReparam.toFun_symm]

end Canon
