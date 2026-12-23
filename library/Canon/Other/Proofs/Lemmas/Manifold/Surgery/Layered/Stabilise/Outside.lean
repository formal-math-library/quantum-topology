import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Frame

/-!
# The part of the bent surface over which nothing is bent

A parametrisation of a bent level reads the outside of the bend as an open part of the bent
surface, by a map which is a local diffeomorphism and injective there. It carries curves, bands
and words lying in the outside along, and commutes with their twists.

## Main definitions

* `IsLevelMap π h B k`: `k` parametrises the bent level;
* `outsideLift k`: the outside in the bent surface.

## Main results

* `IsLevelMap.isLocalDiffeomorphAt_lift`;
* `IsLevelMap.exists_curve`, `IsLevelMap.meetsOnce`, `IsLevelMap.exists_word`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']

/-- The map parametrises the level zero of the bent level over the plane. -/
structure IsLevelMap (π : EuclideanSpace ℝ (Fin 2) → F) (h : PlaneLine → ℝ) (B : ℝ)
    (k : F' → F × ℝ) : Prop where
  isLocalDiffeomorph_plane : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π
  injective_plane : Injective π
  isBentPlane : IsBentPlane h B
  contMDiff : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ k
  injective : Injective k
  immersion : ∀ q, Injective (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q)
  range_eq : range k = {y | bentLevel π h y = 0}

/-- The point of the bent surface over a point of the surface at level zero. -/
def outsideLift [Nonempty F'] (k : F' → F × ℝ) (p : F) : F' := invFun k (p, 0)

/-- A word carried along a map: the bands are composed with it, the signs kept. -/
def IsPushedWord (ι : F → F') (w : List (SignedBand F)) (w' : List (SignedBand F')) : Prop :=
  List.Forall₂ (fun b b' => b'.band = ι ∘ b.band ∧ b'.sign = b.sign) w w'

namespace IsLevelMap

variable {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ} {k : F' → F × ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The outside is open. -/
theorem isOpen_bentOutside [TopologicalSpace F] [T2Space F]
    {π : EuclideanSpace ℝ (Fin 2) → F} (hπ : Continuous π) (B : ℝ) : IsOpen (bentOutside π B) :=
  (isClosed_image_bendBall hπ (B + 2)).isOpen_compl

/-- Over the outside the parametrised level is at height zero. -/
theorem snd_eq_zero (K : IsLevelMap π h B k) {q : F'} (hq : (k q).1 ∈ bentOutside π B) :
    (k q).2 = 0 :=
  ((K.isBentPlane.bentLevel_sign K.injective_plane (notMem_bendDisc_of_mem_bentOutside hq)).2).1
    (K.range_eq.le (mem_range_self q))

variable [Nonempty F']

/-- The lift is parametrised at level zero. -/
theorem apply_lift (K : IsLevelMap π h B k) {p : F} (hp : p ∈ bentOutside π B) :
    k (outsideLift k p) = (p, 0) :=
  invFun_eq (K.range_eq.ge (((K.isBentPlane.bentLevel_sign (y := (p, 0)) K.injective_plane
    (notMem_bendDisc_of_mem_bentOutside hp)).2).2 rfl))

/-- A point over the outside is the lift of its projection. -/
theorem lift_fst (K : IsLevelMap π h B k) {q : F'} (hq : (k q).1 ∈ bentOutside π B) :
    outsideLift k (k q).1 = q := by
  rw [outsideLift, ← K.snd_eq_zero hq, Prod.mk.eta, leftInverse_invFun K.injective q]

/-- The lift is injective on the outside. -/
theorem injOn_lift (K : IsLevelMap π h B k) : InjOn (outsideLift k) (bentOutside π B) :=
  fun p hp p' hp' e => by
    have := congrArg k e
    rw [K.apply_lift hp, K.apply_lift hp'] at this
    exact (Prod.ext_iff.1 this).1

variable [IsManifold (𝓡 2) ∞ F'] [T2Space F]

/-- The lift is a local diffeomorphism at the points of the outside. -/
theorem isLocalDiffeomorphAt_lift (K : IsLevelMap π h B k) {p : F} (hp : p ∈ bentOutside π B) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (outsideLift k) p := by
  set O' : Set F' := (fun q => (k q).1) ⁻¹' bentOutside π B
  have hO' : IsOpen O' :=
    (isOpen_bentOutside K.isLocalDiffeomorph_plane.contMDiff.continuous B).preimage
    (continuous_fst.comp K.contMDiff.continuous)
  have hbij : ∀ q ∈ O', Bijective (mfderiv (𝓡 2) (𝓡 2) (fun q => (k q).1) q) := by
    intro q hq
    set dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q
    have hdk : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q dk :=
      (K.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hzero : (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp dk = 0 :=
      hasMFDerivAt_unique ((hasMFDerivAt_snd _).comp q hdk)
        ((hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq
          (eventually_of_mem (hO'.mem_nhds hq) fun q' hq' => K.snd_eq_zero hq'))
    rw [show mfderiv (𝓡 2) (𝓡 2) (fun q => (k q).1) q = _ from
      ((hasMFDerivAt_fst (k q)).comp q hdk).mfderiv]
    have hinj : Injective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp dk) :=
      fun a b hab => K.immersion q (Prod.ext hab ((ContinuousLinearMap.ext_iff.1 hzero a).trans
        (ContinuousLinearMap.ext_iff.1 hzero b).symm))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp dk).toLinearMap) rfl).1 hinj⟩
  have hq : (k (outsideLift k p)).1 = p := by rw [K.apply_lift hp]
  have hmem : outsideLift k p ∈ O' := show (k (outsideLift k p)).1 ∈ _ from hq.symm ▸ hp
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun q => (k q).1) (outsideLift k p) :=
    isLocalDiffeomorphAt_of_injOn hO' (contMDiff_fst.comp K.contMDiff).contMDiffOn
      (fun a ha b hb hab => by
        rw [← K.lift_fst ha, ← K.lift_fst hb]
        exact congrArg (outsideLift k) hab) hbij hmem
  have hid : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (outsideLift k ∘ fun q => (k q).1)
      (outsideLift k p) :=
    ((Diffeomorph.refl (𝓡 2) F' ∞).isLocalDiffeomorph _).congr_of_eventuallyEq
      (eventually_of_mem (hO'.mem_nhds hmem) fun q' hq' => K.lift_fst hq')
  exact hq ▸ hloc.of_comp_right hid

/-- A curve in the outside has a lift. -/
theorem exists_curve (K : IsLevelMap π h B k) (γ : SimpleClosedCurve (𝓡 2) F)
    (hγ : γ.range ⊆ bentOutside π B) : ∃ γ' : SimpleClosedCurve (𝓡 2) F',
      γ'.toFun = outsideLift k ∘ γ.toFun ∧ γ'.range = outsideLift k '' γ.range ∧
      ∀ t, γ'.velocity t = differential (𝓡 2) (𝓡 2) (outsideLift k) (γ t) (γ.velocity t) := by
  have hl : ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (outsideLift k) (γ t) := fun t =>
    K.isLocalDiffeomorphAt_lift (hγ (mem_range_self t))
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (outsideLift k ∘ γ.toFun) t (1 : ℝ) =
      differential (𝓡 2) (𝓡 2) (outsideLift k) (γ t) (γ.velocity t) := fun t => by
    rw [mfderiv_comp t ((hl t).mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))]
    rfl
  refine ⟨{ toFun := outsideLift k ∘ γ.toFun
            contMDiff_toFun := fun t => (hl t).contMDiffAt.comp t (γ.contMDiff_toFun t)
            periodic := fun t => congrArg (outsideLift k) (γ.periodic t)
            injective_mod := fun s t e => γ.injective_mod s t
              (K.injOn_lift (hγ (mem_range_self s)) (hγ (mem_range_self t)) e)
            immersion := fun t h0 => γ.immersion t ((bijective_differential (hl t) (by simp)).1
              (((hd t).symm.trans h0).trans (map_zero _).symm)) },
    rfl, Set.range_comp (outsideLift k) γ.toFun, hd⟩

/-- Lifts of curves of the outside meeting once meet once. -/
theorem meetsOnce (K : IsLevelMap π h B k) {γ δ : SimpleClosedCurve (𝓡 2) F}
    (hγ : γ.range ⊆ bentOutside π B) (hδ : δ.range ⊆ bentOutside π B)
    {γ' δ' : SimpleClosedCurve (𝓡 2) F'} (eγ : γ'.toFun = outsideLift k ∘ γ.toFun)
    (eδ : δ'.toFun = outsideLift k ∘ δ.toFun) (hm : γ.MeetsOnce δ) : γ'.MeetsOnce δ' := by
  obtain ⟨γ₁, eγ₁, rγ, vγ⟩ := K.exists_curve γ hγ
  obtain ⟨δ₁, eδ₁, rδ, vδ⟩ := K.exists_curve δ hδ
  obtain rfl : γ' = γ₁ := SimpleClosedCurve.ext_toFun (eγ.trans eγ₁.symm)
  obtain rfl : δ' = δ₁ := SimpleClosedCurve.ext_toFun (eδ.trans eδ₁.symm)
  refine ⟨fun s t hst => ?_, ?_⟩
  · have hst' : γ s = δ t := K.injOn_lift (hγ (mem_range_self s)) (hδ (mem_range_self t)) (by
      have : γ'.toFun s = δ'.toFun t := hst
      rwa [eγ, eδ] at this)
    rw [vγ, vδ, ← hst']
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      differential (𝓡 2) (𝓡 2) (outsideLift k) (γ s)
    have hb : Bijective L := bijective_differential
      (K.isLocalDiffeomorphAt_lift (hγ (mem_range_self s)))
      (by simp)
    show Submodule.span ℝ {L (γ.velocity s), L (δ.velocity t)} = ⊤
    rw [show ({L (γ.velocity s), L (δ.velocity t)} : Set (EuclideanSpace ℝ (Fin 2))) =
      L.toLinearMap '' {γ.velocity s, δ.velocity t} from (image_pair _ _ _).symm,
      ← Submodule.map_span, hm.1 s t hst', Submodule.map_top, LinearMap.range_eq_top.2 hb.2]
  · rw [rγ, rδ, ← K.injOn_lift.image_inter hγ hδ,
      (K.injOn_lift.mono (inter_subset_left.trans hγ)).ncard_image]
    exact hm.2

/-- A word in the outside has a lift. -/
theorem exists_word (K : IsLevelMap π h B k) (w : List (SignedBand F))
    (hw : ∀ b ∈ w, range b.band ⊆ bentOutside π B) :
    ∃ w' : List (SignedBand F'), IsPushedWord (outsideLift k) w w' := by
  induction w with
  | nil => exact ⟨[], .nil⟩
  | cons b w ih =>
    obtain ⟨w', hw'⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have hO := hw b List.mem_cons_self
    have hl : ∀ p, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (outsideLift k) (b.band p) := fun p =>
      K.isLocalDiffeomorphAt_lift (hO (mem_range_self p))
    refine ⟨⟨outsideLift k ∘ b.band,
      ⟨fun p => (hl p).contMDiffAt.comp p (b.isAnnularBand.contMDiff p),
      fun x s => congrArg (outsideLift k) (b.isAnnularBand.periodic x s),
      fun p q e => b.isAnnularBand.injective_mod p q
        (K.injOn_lift (hO (mem_range_self p)) (hO (mem_range_self q)) e), fun p => ?_⟩,
          b.sign⟩ :: w',
      .cons ⟨rfl, rfl⟩ hw'⟩
    rw [mfderiv_comp p ((hl p).mdifferentiableAt (by simp))
      (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))]
    exact (bijective_differential (hl p) (by simp)).comp (b.isAnnularBand.bijective_mfderiv p)

omit [IsManifold (𝓡 2) ∞ F'] [T2Space F] in
/-- Twists of pushed bands commute with the lift and fix what is not lifted. -/
theorem toDiffeomorph_lift [T2Space F] [T2Space F'] (K : IsLevelMap π h B k)
    {w : List (SignedBand F)} {w' : List (SignedBand F')}
    (hp : IsPushedWord (outsideLift k) w w') (hw : ∀ b ∈ w, range b.band ⊆ bentOutside π B) :
    (∀ x ∈ bentOutside π B, TwistWord.toDiffeomorph w x ∈ bentOutside π B ∧
      TwistWord.toDiffeomorph w' (outsideLift k x) = outsideLift k (TwistWord.toDiffeomorph w x)) ∧
    ∀ q, (∀ x ∈ bentOutside π B, outsideLift k x ≠ q) → TwistWord.toDiffeomorph w' q = q := by
  induction hp with
  | nil => exact ⟨fun x hx => ⟨hx, rfl⟩, fun q _ => rfl⟩
  | @cons b b' w w' hb hrest ih =>
    obtain ⟨ih1, ih2⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    obtain ⟨hband, hsign⟩ := hb
    have hO := hw b List.mem_cons_self
    have htw : ∀ y, b'.twist y = Band.twist (outsideLift k ∘ b.band) (b.sign : ℤ) y := fun y => by
      show Band.twist b'.band (b'.sign : ℤ) y = _
      rw [hband, hsign]
    have he' : IsAnnularBand (𝓡 2) (outsideLift k ∘ b.band) := hband ▸ b'.isAnnularBand
    refine ⟨fun x hx => ?_, fun q hq => ?_⟩
    · have h1 : b.twist x ∈ bentOutside π B ∧ b'.twist (outsideLift k x) =
          outsideLift k (b.twist x) := by
        rw [htw]
        show Band.twist b.band (b.sign : ℤ) x ∈ _ ∧
          _ = outsideLift k (Band.twist b.band (b.sign : ℤ) x)
        by_cases hxb : x ∈ range b.band
        · obtain ⟨p, rfl⟩ := hxb
          rw [Band.twist_apply b.isAnnularBand,
            show outsideLift k (b.band p) = (outsideLift k ∘ b.band) p from rfl,
              Band.twist_apply he']
          exact ⟨hO (mem_range_self _), rfl⟩
        · rw [Band.twist_of_notMem hxb, Band.twist_of_notMem]
          · exact ⟨hx, rfl⟩
          · rintro ⟨p, hp⟩
            exact hxb ⟨p, K.injOn_lift (hO (mem_range_self p)) hx hp⟩
      obtain ⟨h2, h3⟩ := ih1 _ h1.1
      refine ⟨h2, ?_⟩
      show TwistWord.toDiffeomorph w' (b'.twist (outsideLift k x)) = _
      rw [h1.2, h3]
      rfl
    · show TwistWord.toDiffeomorph w' (b'.twist q) = q
      rw [htw, Band.twist_of_notMem (e := outsideLift k ∘ b.band) fun ⟨p, hp⟩ =>
        hq _ (hO (mem_range_self p)) hp, ih2 q hq]

end IsLevelMap

end Canon
