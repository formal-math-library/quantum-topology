/-
Isotopies in which half-edges pass each other undo a full twist, over every surface.
-/
import Canon.Lemmas.Skein.BallExistence.Basic
import Canon.Lemmas.Skein.SLnCut.StackPosition
import Canon.Lemmas.Skein.SLnWeb.BeltCurve
import Canon.Lemmas.Skein.SLnWeb.OrderedWeb

/-!
# Half-edges that pass each other undo a full twist, over every surface

Edges from a source to a sink form an `n`-web in a ball of the thickened surface.  If one of them
has a full twist, then the belt trick undoes it: during the motion of
`Canon.Lemmas.Skein.SLnWeb.BeltCurve` the directions of this edge at the source and at the sink pass
the directions of the others.

The half-edges of `Canon.Lemmas.Skein.SLnWeb.StarPassage` pass each other next to a wall.  Here no
wall is needed, so this holds over closed surfaces as well.

## Main results

* `Skein.OrderedWeb.exists_isotopic_univ_twist`: two `n`-webs that differ by a full twist are
  isotopic through all `n`-webs with cyclic orders as data.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BeltTrick

open WebPicture

/-- An injective map carries the framed points inside and outside a set to those inside and outside
its image. -/
theorem image_inter_sdiff {E E' H H' P N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace P]
    [ChartedSpace H P] [TopologicalSpace N] [ChartedSpace H' N] {φ : P → N}
    (hi : Function.Injective φ) (A : Set (TangentPair J P)) (B : Set P) :
    tangentPairMap (J' := J') φ '' A ∩ pairsOver (φ '' B) =
        tangentPairMap φ '' (A ∩ pairsOver B) ∧
      tangentPairMap (J' := J') φ '' A \ pairsOver (φ '' B) =
        tangentPairMap φ '' (A \ pairsOver B) := by
  have h : pairsOver B = tangentPairMap (J := J) (J' := J') φ ⁻¹' pairsOver (φ '' B) :=
    ext fun x => hi.mem_set_image.symm
  rw [h, image_inter_preimage, image_sdiff_preimage]
  exact ⟨rfl, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-! ### Edges in space as edges in a thickened surface -/

/-- The image in a thickened surface of the piece over `[-5, 5]` of a framed curve in space. -/
def imageEdge (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  fun s => tangentMap (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (F (affineTime (-5) 5 s))

/-- The change of the time is smooth. -/
theorem contDiff_affineTime : ContDiff ℝ ∞ (affineTime (-5) 5) := by
  unfold affineTime
  fun_prop

/-- The velocity of the image. -/
theorem curveVelocity_imageEdge (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    {F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hF : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (F t).proj) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    @Eq (E × ℝ) (curveVelocity (imageEdge (I := I) φ F) (Icc 0 1) s)
      (mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (F (affineTime (-5) 5 s)).proj
        ((10 : ℝ) • curveVelocity F univ (affineTime (-5) 5 s))) := by
  refine (curveVelocity_comp_map (φ := φ) (F := fun u => F (affineTime (-5) 5 u))
    (fun p => hφ.mdifferentiable (by simp) p) (uniqueDiffOn_Icc zero_lt_one s hs) hs
    ((hF.comp contDiff_affineTime.contMDiff).mdifferentiable (by simp) s).mdifferentiableWithinAt
    fun _ _ => rfl).trans ?_
  refine congrArg (mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (F (affineTime (-5) 5 s)).proj) ?_
  refine (curveVelocity_comp_affine (F := F) (s := univ) (by norm_num) hs (subset_univ _)
    (hF.mdifferentiable (by simp) _).mdifferentiableWithinAt).trans ?_
  exact congrArg₂ (· • ·) (by norm_num) rfl

/-- **Edges from a source to a sink form a loose web**, whose half-edges may leave in the same
direction. -/
theorem IsTheta.isLooseWebParam [IsManifold I ∞ S]
    {F : Fin n → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsTheta F)
    (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ) (hi : Function.Injective φ)
    (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ p))
    (hS : ∀ p, (φ p).1 ∈ I.interior S) :
    IsLooseWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      fun j => imageEdge φ (F j) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, affineTime (-5) 5 s ∈ Icc (-5 : ℝ) 5 := fun s hs => by
    unfold affineTime
    constructor <;> linarith [hs.1, hs.2]
  have hb : ∀ p, (φ p).1 ∉ I.boundary S := fun p hp => by
    rw [← I.compl_interior] at hp
    exact hp (hS p)
  have he : ∀ x : Fin n × Bool, endFrame (fun j => imageEdge (I := I) φ (F j)) x =
      tangentMap (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (F x.1 (bif x.2 then 5 else -5)) := by
    rintro ⟨j, _ | _⟩ <;> norm_num [endFrame, imageEdge, endTime, affineTime]
  have hend : ∀ x y : Fin n × Bool, (endFrame (fun j => imageEdge (I := I) φ (F j)) y).proj =
      (endFrame (fun j => imageEdge (I := I) φ (F j)) x).proj ↔ y.2 = x.2 := by
    rintro ⟨i, b⟩ ⟨j, b'⟩
    rw [he, he]
    refine ⟨fun e => ?_, fun (e : b' = b) => ?_⟩
    · have := (h.apart j i _ (by cases b' <;> simp) _ (by cases b <;> simp) (hi e)).1
      cases b <;> cases b' <;> first | rfl | norm_num at this
    · subst e
      cases b'
      · exact congrArg (fun X => φ (Bundle.TotalSpace.proj X)) (h.ends j i).1
      · exact congrArg (fun X => φ (Bundle.TotalSpace.proj X)) (h.ends j i).2
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun s hs => ?_⟩, fun _ _ => hS _⟩, fun i => i.elim0,
    fun i => i.elim0, fun i j s hs s' hs' e => ?_, fun x hx => absurd hx (hb _),
    fun x y hx => absurd hx (hb _), fun x _ => ⟨?_, fun y hy => ⟨(hend x y).1 hy, ?_⟩⟩⟩
  · exact (hφ.comp ((h.smooth j).comp contDiff_affineTime.contMDiff)).contMDiffOn
  · exact ((hφ.continuous_tangentMap (by simp)).comp
      ((h.continuous j).comp contDiff_affineTime.continuous)).continuousOn
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hl : a • ((10 : ℝ) • curveVelocity (F j) univ (affineTime (-5) 5 s)) +
        b • (F j (affineTime (-5) 5 s)).2 = 0 := by
      refine hd _ ?_
      rw [map_zero, map_add, map_smul _ a, map_smul _ b]
      exact (congrArg₂ (fun x y : E × ℝ => a • x + b • y)
        (curveVelocity_imageEdge hφ (h.smooth j) hs).symm rfl).trans hab
    rw [smul_smul] at hl
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.regular j _) _ _ hl
    exact ⟨by linarith, h2⟩
  · obtain ⟨h1, h2⟩ := h.apart i j _ (hm s hs) _ (hm s' hs') (hi e)
    obtain rfl : s = s' := by
      simp only [affineTime] at h1
      linarith
    refine h2.imp (fun h3 => ⟨h3, rfl⟩) fun h3 => ?_
    have h4 : s = 0 ∨ s = 1 := h3.imp (fun h3 => by simp only [affineTime] at h3; linarith)
      fun h3 => by simp only [affineTime] at h3; linarith
    exact ⟨h4, h4, hS _⟩
  · have hset : {y | (endFrame (fun j => imageEdge (I := I) φ (F j)) y).proj =
        (endFrame (fun j => imageEdge (I := I) φ (F j)) x).proj} = (fun j => (j, x.2)) '' univ := by
      ext y
      rw [mem_ofPred_eq, hend]
      exact ⟨fun e => ⟨y.1, trivial, Prod.ext rfl e.symm⟩, fun ⟨j, _, e⟩ => e ▸ rfl⟩
    rw [hset, ncard_image_of_injective _ fun a c e => (Prod.mk.inj e).1, ncard_univ]
    simp
  · have h1 := (hend x y).1 hy
    rw [he, he, h1]
    cases x.2
    · exact congrArg _ (h.ends _ _).1
    · exact congrArg _ (h.ends _ _).2

/-! ### The two webs -/

/-- The ends of the edges do not depend on the stage. -/
theorem endFrame_theta (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (u : ℝ) (x : Fin n × Bool) :
    endFrame (fun j => imageEdge (I := I) φ (thetaCurve u j)) x =
      tangentMap (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (axisCurve (bif x.2 then 5 else -5)) := by
  obtain ⟨j, _ | _⟩ := x
  · rw [cond_false, ← (thetaCurve_ends u j).1]
    norm_num [endFrame, imageEdge, endTime, affineTime]
  · rw [cond_true, ← (thetaCurve_ends u j).2]
    norm_num [endFrame, imageEdge, endTime, affineTime]

/-- The velocities at the ends of the edges, at the two ends of the motion. -/
theorem endVelocity_theta [IsManifold I ∞ S] (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ) {u : ℝ}
    (hu : u = 0 ∨ u = 1) (x : Fin n × Bool) :
    endVelocity (fun j => imageEdge (I := I) φ (thetaCurve u j)) x =
      mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (axisCurve (bif x.2 then 5 else -5)).proj
        ((10 : ℝ) • thetaVelocity x.1 (bif x.2 then 5 else -5)) := by
  have hu0 : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hs : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
  have ht : affineTime (-5) 5 (endTime x.2) = bif x.2 then 5 else -5 := by
    cases x.2 <;> norm_num [endTime, affineTime]
  have he : thetaCurve u x.1 (bif x.2 then 5 else -5) = axisCurve (bif x.2 then 5 else -5) := by
    cases x.2
    · exact (thetaCurve_ends u x.1).1
    · exact (thetaCurve_ends u x.1).2
  have h1 := curveVelocity_imageEdge hφ ((isTheta_thetaCurve hu0).smooth x.1) hs
  rw [ht] at h1
  refine h1.trans ?_
  rw [he]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ
    (axisCurve (bif x.2 then 5 else -5)).proj ((10 : ℝ) • v))
      (curveVelocity_thetaCurve hu x.1 (bif x.2 then 5 else -5))

/-- **At the two ends of the motion the edges form a web.** -/
theorem isWebParam_theta [IsManifold I ∞ S] (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hi : Function.Injective φ) (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ p))
    (hS : ∀ p, (φ p).1 ∈ I.interior S) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      fun j : Fin n => imageEdge φ (thetaCurve u j) := by
  have hu0 : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hl := (isTheta_thetaCurve (n := n) hu0).isLooseWebParam hφ hi hd hS
  refine isWebParam_iff_isLooseWebParam.2 ⟨hl, fun x hx y hxy hne a r ha e => hne ?_⟩
  have hb : y.2 = x.2 := ((hl.2.2.2.2.2.2.2 x hx).2 y hxy).1
  have hf : endFraming (fun j => imageEdge (I := I) φ (thetaCurve u j)) x =
      mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (axisCurve (bif x.2 then 5 else -5)).proj
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    unfold endFraming
    rw [endFrame_theta]
    rfl
  rw [endVelocity_theta hφ hu, endVelocity_theta hφ hu, hf, hb] at e
  set t : ℝ := bif x.2 then 5 else -5 with ht
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E × ℝ :=
    mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) φ (axisCurve t).proj
  have e' : (10 : ℝ) • thetaVelocity y.1 t =
      a • (10 : ℝ) • thetaVelocity x.1 t + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    hd (axisCurve t).proj (e.trans ((map_add D _ _).trans
      (congrArg₂ _ (map_smul D _ _) (map_smul D _ _))).symm)
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e'
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e'
  simp only [thetaVelocity, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, PiLp.single_apply] at e0 e1
  rw [if_neg (by decide), mul_zero, add_zero] at e0 e1
  obtain rfl : a = 1 := by linarith
  have ht0 : t ≠ 0 := by rw [ht]; cases x.2 <;> norm_num
  refine Prod.ext (Fin.ext (Nat.cast_injective (R := ℝ) (mul_right_cancel₀ ht0 ?_))) hb
  linarith

/-- The oriented framed points of the edges are the images of those in space. -/
theorem webFrames_theta (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ) {u : ℝ} (hu : 0 ≤ u) :
    webFrames (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (fun j : Fin n => imageEdge φ (thetaCurve u j)) =
      tangentPairMap φ '' ⋃ j : Fin n, pieceFrames (thetaCurve u j) := by
  rw [webFrames, iUnion_of_empty, empty_union, image_iUnion]
  refine iUnion_congr fun j => ?_
  have h := (isTheta_thetaCurve (n := n) hu).smooth j
  rw [show pieceFrames (thetaCurve u j) =
      framedPoints (fun s => thetaCurve u j (affineTime (-5) 5 s)) (Icc 0 1) from
    (framedPoints_comp_affine (s := univ) (by norm_num) (subset_univ _) fun t _ =>
      (h.mdifferentiable (by simp) t).mdifferentiableWithinAt).symm]
  exact (image_framedPoints (fun p => hφ.mdifferentiable (by simp) p) (uniqueDiffOn_Icc zero_lt_one)
    fun t _ => ((h.comp contDiff_affineTime.contMDiff).mdifferentiable (by simp)
      t).mdifferentiableWithinAt).symm

end BeltTrick

open BeltTrick WebPicture

/-- **Isotopy through all `n`-webs undoes a full twist.**  Over every oriented surface there are two
`n`-webs in the position of the diagrams that differ by a full twist of an edge and are isotopic
through all `n`-webs, in which half-edges may pass each other. -/
theorem OrderedWeb.exists_isotopic_univ_twist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [Nonempty S] (o : Manifold.Orientation I S) {n : ℕ} (hn : n ≠ 0) :
    ∃ P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o}, P.1.Isotopic univ P'.1 ∧
      FramedWeb.IsBallMove o ![toFramedWeb P, toFramedWeb P'] ![twist, straight] fun _ => ∅ := by
  have : NeZero n := ⟨hn⟩
  -- a ball in the thickened surface
  obtain ⟨x, hx⟩ := (I.dense_interior (M := S)).nonempty
  have hint : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (x, (0 : ℝ)) := by
    show (x, (0 : ℝ)) ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨φ, hφ, hi, hp, -, hr⟩ := exists_contMDiff_injective_preserves (thickenedOrientation o)
    (by rw [Module.finrank_prod, hE, Module.finrank_self]) hint
    (U := {m : S × ℝ | m.1 ∈ I.interior S})
    (((I.isOpen_interior (M := S) (n := ∞) (by simp)).preimage continuous_fst).mem_nhds hx)
  have hS : ∀ p, (φ p).1 ∈ I.interior S := fun p => hr ⟨p, rfl⟩
  have hd := injective_mfderiv_of_preserves hp
  let e (u : ℝ) (j : Fin n) := imageEdge (I := I) φ (thetaCurve u j)
  let s : Fin n → Bool → Fin n := fun j _ => j
  have hw : ∀ {u : ℝ}, u = 0 ∨ u = 1 → IsWebParam n Fin.elim0 (e u) := isWebParam_theta hφ hi hd hS
  -- the motion
  have he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
      (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1) := fun j => by
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, affineTime (-5) 5 p.2) :=
      contDiff_fst.prodMk (contDiff_affineTime.comp contDiff_snd)
    have h := contMDiff_thetaCurve (n := n) j
    exact ⟨(hφ.comp (h.1.comp hT.contMDiff)).contMDiffOn,
      ((hφ.continuous_tangentMap (by simp)).comp (h.2.comp hT.continuous)).continuousOn⟩
  -- the cyclic orders
  have hf : ∀ u, endFrame (e u) = endFrame (e 0) := fun u => funext fun y =>
    (endFrame_theta φ u y).trans (endFrame_theta φ 0 y).symm
  have hv : endVelocity (e 1) = endVelocity (e 0) := funext fun y =>
    (endVelocity_theta hφ (.inr rfl) y).trans (endVelocity_theta hφ (.inl rfl) y).symm
  obtain ⟨τ, hτ⟩ := (hw (.inl rfl)).exists_isCounterclockwise hE o
  have hτu : ∀ u, IsCyclicOrder (e u) τ := fun u => by simpa only [IsCyclicOrder, hf] using hτ.1
  have hτ1 : Skein.IsCounterclockwise o (e 1) τ := by
    obtain ⟨-, V, hV, hc⟩ := hτ
    refine ⟨hτu 1, V, fun y hy => ?_, by simpa only [HasCyclicOrder, endAngle, hf 1, hv] using hc⟩
    rw [hf 1] at hy ⊢
    exact hV y hy
  -- the two webs
  let W {u : ℝ} (hu : u = 0 ∨ u = 1) : FramedWeb I S n :=
    ⟨webFrames Fin.elim0 (e u), webVertices (e u), webStates (e u) s, 0, n, _, _, s, hw hu, rfl,
      rfl, rfl⟩
  obtain ⟨P, hP, hP₀⟩ := exists_toFramedWeb_eq (W := W (.inl rfl)) (hw (.inl rfl)) hτ rfl rfl rfl
  obtain ⟨P', hP', hP₁⟩ := exists_toFramedWeb_eq (W := W (.inr rfl)) (hw (.inr rfl)) hτ1 rfl rfl rfl
  refine ⟨P, P', .rel _ _ ⟨0, n, fun _ => Fin.elim0, e, s, τ, fun i => i.elim0, he, fun u hu =>
    (exists_isParam ((isTheta_thetaCurve hu.1).isLooseWebParam hφ hi hd hS) s (hτu u)).imp
      fun _ h => ⟨trivial, h⟩, hP₀, hP₁⟩, ?_⟩
  rw [hP, hP']
  -- their pictures in the ball
  have hWv : ∀ {u : ℝ} (hu : u = 0 ∨ u = 1), (W hu).vertices = webVertices (e 0) := fun {u} _ => by
    show webVertices (e u) = webVertices (e 0)
    simp only [webVertices, hf u]
  have hWs : ∀ {u : ℝ} (hu : u = 0 ∨ u = 1) k, (W hu).states k = ∅ := fun {u} _ k => by
    refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, y, hy, _⟩ => ?_
    rw [← hy, hf u, endFrame_theta, ← I.compl_interior] at hp
    exact hp (hS _)
  have hWB : webVertices (e 0) ∩ φ '' standardBall = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p ⟨⟨_, y, hy⟩, q, hq, hqp⟩ => ?_
    rw [← hy, endFrame_theta] at hqp
    have h1 := hq 0
    rw [hi hqp] at h1
    revert h1
    cases y.2 <;> norm_num [axisCurve, graphCurve, spaceCurve]
  have hpic : ∀ {u : ℝ} (hu : u = 0 ∨ u = 1)
      {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))},
      pieceFrames (beltCurve u) ∩ pairsOver standardBall = A ∩ pairsOver standardBall →
        (W hu).HasPicture φ standardBall A ∅ fun _ => ∅ := fun {u} hu A hA => by
    refine ⟨?_, by rw [hWv hu, hWB, empty_inter, image_empty], fun k => by
      rw [hWs hu, empty_inter, empty_inter, image_empty]⟩
    show webFrames Fin.elim0 (e u) ∩ _ = _
    rw [webFrames_theta hφ (by rcases hu with rfl | rfl <;> norm_num), (image_inter_sdiff hi _ _).1,
      iUnion_pieceFrames_inter, hA]
  have hout : FramedWeb.AgreeOutside (φ '' standardBall) (W (.inl rfl)) (W (.inr rfl)) := by
    refine ⟨?_, by rw [hWv (.inl rfl), hWv (.inr rfl)], fun k => by
      rw [hWs (.inl rfl), hWs (.inr rfl)]⟩
    show webFrames Fin.elim0 (e 0) \ _ = webFrames Fin.elim0 (e 1) \ _
    rw [webFrames_theta hφ le_rfl, webFrames_theta hφ zero_le_one, (image_inter_sdiff hi _ _).2,
      (image_inter_sdiff hi _ _).2, iUnion_pieceFrames_sdiff]
  refine ⟨φ, ⟨hφ, hp, hi.injOn⟩, Fin.forall_fin_two.2 ⟨hpic (.inl rfl) ?_, hpic (.inr rfl) ?_⟩,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨rfl, rfl, fun _ => rfl⟩, hout⟩,
      Fin.forall_fin_two.2 ⟨⟨hout.1.symm, hout.2.1.symm, fun k => (hout.2.2 k).symm⟩,
        ⟨rfl, rfl, fun _ => rfl⟩⟩⟩⟩
  · rw [show beltCurve 0 = twistCurve from funext beltCurve_zero, twist_eq]
    exact pieceFrames_inter fun t => by simp [twistCurve]
  · rw [show beltCurve 1 = axisCurve from funext beltCurve_one, straight_eq]
    exact pieceFrames_inter fun t => by simp [axisCurve, graphCurve, spaceCurve]

end Skein

end
