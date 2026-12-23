/-
Webs carried by a map of thickened surfaces.
-/
import Canon.Lemmas.Skein.SLnCut.StackPosition
import Canon.Skein.SLn.Relations

/-!
# Webs carried by a map of thickened surfaces

A map of thickened surfaces that is smooth, injective with injective differentials, carries walls
to walls and interior to interior, keeps upward vertical vectors upward over the walls and keeps
the ends on one wall apart in height carries webs to webs, with the images of the oriented
framed points, vertices and end points.  It respects isotopies, and two such maps joined by a
smooth family of them give isotopic images.

## Main definitions

* `Skein.SLnTriangle.IsPushMap Γ`: the maps.
* `Skein.SLnTriangle.IsPushMap.pushWeb`: the image of a web.

## Main results

* `Skein.SLnTriangle.IsPushMap.pushWeb_isotopic`, `Skein.SLnTriangle.isotopic_pushWeb_of_family`.
* `Skein.SLnTriangle.IsPushMap.hasPicture`, `Skein.SLnTriangle.IsPushMap.agreeOutside`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H' T] [IsManifold I' ∞ T] {n nC nE : ℕ}

variable (I I') in
/-- A map of thickened surfaces along which webs can be carried. -/
structure IsPushMap (Γ : S × ℝ → T × ℝ) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Γ
  /-- It is injective. -/
  injective : Injective Γ
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ x)
  /-- It carries exactly the walls to the walls. -/
  boundary_iff : ∀ x, (Γ x).1 ∈ I'.boundary T ↔ x.1 ∈ I.boundary S
  /-- Over the walls it keeps upward vertical vectors upward vertical. -/
  vertical : ∀ x : S × ℝ, x.1 ∈ I.boundary S → ∀ r : ℝ, 0 < r → ∃ r' : ℝ, 0 < r' ∧
    @Eq (E' × ℝ) (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ x ((0 : E), r)) ((0 : E'), r')
  /-- Points on one wall with equal images in height come from one wall and one height. -/
  separated : ∀ x y : S × ℝ, x.1 ∈ I.boundary S → y.1 ∈ I.boundary S →
    connectedComponentIn (I'.boundary T) (Γ x).1 = connectedComponentIn (I'.boundary T) (Γ y).1 →
      (Γ x).2 = (Γ y).2 →
        connectedComponentIn (I.boundary S) x.1 = connectedComponentIn (I.boundary S) y.1 ∧
          x.2 = y.2

namespace IsPushMap

variable {Γ : S × ℝ → T × ℝ}

omit [IsManifold I ∞ S] [IsManifold I' ∞ T] in
/-- The map is differentiable. -/
theorem mdifferentiableAt (h : IsPushMap I I' Γ) (x : S × ℝ) :
    MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ x :=
  h.contMDiff.mdifferentiableAt (by simp)

omit [IsManifold I ∞ S] [IsManifold I' ∞ T] in
/-- The map carries exactly the interior to the interior. -/
theorem interior_iff (h : IsPushMap I I' Γ) (x : S × ℝ) :
    (Γ x).1 ∈ I'.interior T ↔ x.1 ∈ I.interior S := by
  rw [← I'.compl_boundary, ← I.compl_boundary, mem_compl_iff, mem_compl_iff, h.boundary_iff]

omit [IsManifold I ∞ S] [IsManifold I' ∞ T] in
/-- The induced map on pairs of tangent vectors is injective. -/
theorem tangentPairMap_injective (h : IsPushMap I I' Γ) :
    Injective (tangentPairMap (J := I.prod 𝓘(ℝ, ℝ)) (J' := I'.prod 𝓘(ℝ, ℝ)) Γ) := by
  rintro ⟨p, v, w⟩ ⟨q, v', w'⟩ he
  obtain rfl : p = q := h.injective (congrArg Sigma.fst he)
  exact Skein.tangentPairMap_injective (h.injective_mfderiv p) he

/-- The image of a path of tangent vectors. -/
abbrev pushCurve (Γ : S × ℝ → T × ℝ) (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ℝ → TangentBundle (I'.prod 𝓘(ℝ, ℝ)) (T × ℝ) :=
  fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ (F t)

variable {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **The images of the circles and edges of a web form a web.** -/
theorem isWebParam (h : IsPushMap I I' Γ) (hp : IsWebParam n c e) :
    IsWebParam n (fun i => pushCurve (I' := I') Γ (c i)) fun j => pushCurve (I' := I') Γ (e j) := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := hp
  have hcurve : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ),
      UniqueMDiffOn 𝓘(ℝ, ℝ) s → IsFramedCurve F s →
      IsFramedCurve (pushCurve (I' := I') Γ F) s := by
    intro F s hs hF
    refine ⟨h.contMDiff.comp_contMDiffOn hF.1,
      (h.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1, fun t ht => ?_⟩
    rw [curveVelocity_tangentMap (h.mdifferentiableAt _)
      ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b ?_
    refine h.injective_mfderiv (F t).proj ?_
    rw [map_zero, map_add, map_smul, map_smul]
    exact hab
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hvel : ∀ x, endVelocity (fun j => pushCurve (I' := I') Γ (e j)) x =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ (endFrame e x).proj (endVelocity e x) :=
    fun x => curveVelocity_tangentMap (h.mdifferentiableAt _)
      (((he x.1).1.1 _ (endTime_mem_Icc x.2)).mdifferentiableWithinAt (by simp))
      (hI _ (endTime_mem_Icc x.2))
  refine ⟨fun i => ⟨hcurve _ _ uniqueMDiffOn_univ (hc i).1,
      fun t => by simp only [pushCurve, (hc i).2.1 t],
      fun t => (h.interior_iff _).2 ((hc i).2.2 t)⟩,
    fun j => ⟨hcurve _ _ hI (he j).1, fun t ht => (h.interior_iff _).2 ((he j).2 t ht)⟩,
    fun i i' t t' heq => hcc i i' t t' (h.injective heq),
    fun i j t t' ht' heq => hce i j t t' ht' (h.injective heq),
    fun j j' t ht t' ht' heq => (hee j j' t ht t' ht' (h.injective heq)).imp_right fun h' =>
      ⟨h'.1, h'.2.1, (h.interior_iff _).2 h'.2.2⟩,
    fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, heq⟩ := hbd x ((h.boundary_iff _).1 hx)
    obtain ⟨r', hr', heq'⟩ := h.vertical _ ((h.boundary_iff _).1 hx) r hr
    refine ⟨r', hr', ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ (endFrame e x).proj (endFraming e x) = _
    rw [heq]
    exact heq'
  · obtain ⟨h1', h2'⟩ := h.separated _ _ ((h.boundary_iff _).1 hx) ((h.boundary_iff _).1 hy) h1 h2
    exact hht x y ((h.boundary_iff _).1 hx) ((h.boundary_iff _).1 hy) h1' h2'
  · obtain ⟨hcard, hall⟩ := hv x ((h.interior_iff _).1 hx)
    have hiff : ∀ y, (endFrame (fun j => pushCurve (I' := I') Γ (e j)) y).proj =
        (endFrame (fun j => pushCurve (I' := I') Γ (e j)) x).proj ↔
          (endFrame e y).proj = (endFrame e x).proj := fun y =>
      ⟨fun heq => h.injective heq, fun heq => congrArg Γ heq⟩
    refine ⟨by simp only [hiff, hcard], fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall y ((hiff y).1 hy)
    refine ⟨h1, congrArg (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Γ) h2,
      h3.imp_right fun h3 a r ha heq => h3 a r ha ?_⟩
    rw [hvel, hvel, (hiff y).1 hy] at heq
    refine h.injective_mfderiv (endFrame e x).proj ?_
    rw [heq]
    exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

omit [IsManifold I' ∞ T] in
/-- The oriented framed points of the images are the images. -/
theorem webFrames_push (h : IsPushMap I I' Γ) (hp : IsWebParam n c e) :
    webFrames (fun i => pushCurve (I' := I') Γ (c i)) (fun j => pushCurve (I' := I') Γ (e j)) =
      tangentPairMap Γ '' webFrames c e := by
  rw [webFrames, webFrames, image_union, image_iUnion, image_iUnion]
  exact congrArg₂ (· ∪ ·)
    (iUnion_congr fun i => (image_framedPoints h.mdifferentiableAt uniqueDiffOn_univ
      fun t ht => ((hp.1 i).1.1 t ht).mdifferentiableWithinAt (by simp)).symm)
    (iUnion_congr fun j => (image_framedPoints h.mdifferentiableAt (uniqueDiffOn_Icc zero_lt_one)
      fun t ht => ((hp.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)).symm)

omit [IsManifold I ∞ S] [IsManifold I' ∞ T] in
/-- The vertices of the images are the images of the vertices. -/
theorem webVertices_push (h : IsPushMap I I' Γ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    webVertices (fun j => pushCurve (I' := I') Γ (e j)) = Γ '' webVertices e := by
  ext q
  constructor
  · rintro ⟨hq, x, rfl⟩
    exact ⟨(endFrame e x).proj, ⟨(h.interior_iff _).1 hq, x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hq, x, rfl⟩, rfl⟩
    exact ⟨(h.interior_iff _).2 hq, x, rfl⟩

omit [IsManifold I ∞ S] [IsManifold I' ∞ T] in
/-- The end points of the images are the images of the end points. -/
theorem webStates_push (h : IsPushMap I I' Γ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n) :
    webStates (fun j => pushCurve (I' := I') Γ (e j)) s = fun k => Γ '' webStates e s k := by
  ext k q
  constructor
  · rintro ⟨hq, x, rfl, hk⟩
    exact ⟨(endFrame e x).proj, ⟨(h.boundary_iff _).1 hq, x, rfl, hk⟩, rfl⟩
  · rintro ⟨_, ⟨hq, x, rfl, hk⟩, rfl⟩
    exact ⟨(h.boundary_iff _).2 hq, x, rfl, hk⟩

/-- The image of a web. -/
def pushWeb (h : IsPushMap I I' Γ) (W : FramedWeb I S n) : FramedWeb I' T n where
  frames := tangentPairMap Γ '' W.frames
  vertices := Γ '' W.vertices
  states k := Γ '' W.states k
  exists_param := by
    obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
    refine ⟨nC, nE, _, _, s, h.isWebParam hp, ?_, ?_, ?_⟩
    · rw [hf, h.webFrames_push hp]
    · rw [hv, h.webVertices_push]
    · rw [hs, h.webStates_push]

/-- The points of the image are the images of the points. -/
theorem pushWeb_carrier (h : IsPushMap I I' Γ) (W : FramedWeb I S n) :
    (h.pushWeb W).carrier = Γ '' W.carrier := by
  rw [FramedWeb.carrier, FramedWeb.carrier, image_image]
  exact image_image _ _ _

/-- The image of the empty web is empty. -/
theorem pushWeb_empty (h : IsPushMap I I' Γ) : h.pushWeb (∅ : FramedWeb I S n) = ∅ :=
  FramedWeb.ext (image_empty _) (image_empty _) (funext fun _ => image_empty _)

/-- An isotopy step is carried to one. -/
theorem pushWeb_deformation (h : IsPushMap I I' Γ) {W W' : FramedWeb I S n}
    (hW : W.Deformation W') : (h.pushWeb W).Deformation (h.pushWeb W') := by
  obtain ⟨nC, nE, c, e, st, hc, he, hce, hf, hv, hs, hf', hv', hs'⟩ := hW
  have hT := h.contMDiff.continuous_tangentMap (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨nC, nE, fun u i => pushCurve (I' := I') Γ (c u i),
    fun u j => pushCurve (I' := I') Γ (e u j), st,
    fun i => ⟨h.contMDiff.comp (hc i).1, hT.comp (hc i).2⟩,
    fun j => ⟨h.contMDiff.comp_contMDiffOn (he j).1, hT.comp_continuousOn (he j).2⟩,
    fun u hu => h.isWebParam (hce u hu), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.webFrames_push (hce 0 h0), ← hf]; rfl
  · rw [h.webVertices_push, ← hv]; rfl
  · rw [h.webStates_push, ← hs]; rfl
  · rw [h.webFrames_push (hce 1 h1), ← hf']; rfl
  · rw [h.webVertices_push, ← hv']; rfl
  · rw [h.webStates_push, ← hs']; rfl

/-- **Isotopic webs have isotopic images.** -/
theorem pushWeb_isotopic (h : IsPushMap I I' Γ) {W W' : FramedWeb I S n}
    (hW : W.Isotopic W') : (h.pushWeb W).Isotopic (h.pushWeb W') := by
  induction hW with
  | rel W W' hd => exact .rel _ _ (h.pushWeb_deformation hd)
  | refl W => exact .refl _
  | symm W W' _ ih => exact .symm _ _ ih
  | trans W W' W'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The images agree outside the image of a set outside which the webs agree. -/
theorem agreeOutside (h : IsPushMap I I' Γ) {B : Set (S × ℝ)} {W W' : FramedWeb I S n}
    (hW : FramedWeb.AgreeOutside B W W') :
    FramedWeb.AgreeOutside (Γ '' B) (h.pushWeb W) (h.pushWeb W') := by
  have hk : ∀ X : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      tangentPairMap (J' := I'.prod 𝓘(ℝ, ℝ)) Γ '' X \ pairsOver (Γ '' B) =
        tangentPairMap Γ '' (X \ pairsOver B) := fun X => by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun hxB => hy ⟨x.1, hxB, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨p, hp, hpx⟩
      obtain rfl : p = x.1 := h.injective hpx
      exact hxB hp
  refine ⟨?_, ?_, fun k => ?_⟩
  · simp only [pushWeb, hk, hW.1]
  · simp only [pushWeb, ← image_sdiff h.injective, hW.2.1]
  · simp only [pushWeb, ← image_sdiff h.injective, hW.2.2 k]

/-- A picture is carried to a picture, through any map that agrees with the composite near it. -/
theorem hasPicture (h : IsPushMap I I' Γ) {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H₀ P] {W : FramedWeb I S n} {φ : P → S × ℝ}
    {φ' : P → T × ℝ} {B : Set P} {A : Set (TangentPair J P)} {V : Set P} {V' : Fin n → Set P}
    (hφ : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ) (heq : ∀ q ∈ B, φ' =ᶠ[𝓝 q] Γ ∘ φ)
    (hW : W.HasPicture φ B A V V') : (h.pushWeb W).HasPicture φ' B A V V' := by
  have hB : φ' '' B = Γ '' (φ '' B) := by
    rw [image_image]
    exact image_congr fun q hq => (heq q hq).self_of_nhds
  have hpair : ∀ y : TangentPair J P, y.1 ∈ B →
      tangentPairMap (J' := I'.prod 𝓘(ℝ, ℝ)) φ' y =
        tangentPairMap (J' := I'.prod 𝓘(ℝ, ℝ)) Γ
          (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ y) := by
    rintro ⟨q, v, w⟩ hq
    unfold tangentPairMap
    refine tangentPair_ext (heq q hq).self_of_nhds ?_ ?_ <;>
    · rw [(heq q hq).mfderiv_eq, mfderiv_comp q (h.mdifferentiableAt _) (hφ q)]
      rfl
  have hset : ∀ X : Set P, φ' '' (X ∩ B) = Γ '' (φ '' (X ∩ B)) := fun X => by
    rw [image_image]
    exact image_congr fun q hq => (heq q hq.2).self_of_nhds
  refine ⟨?_, ?_, fun k => ?_⟩
  · have hover : pairsOver (J := I'.prod 𝓘(ℝ, ℝ)) (φ' '' B) ∩ tangentPairMap Γ '' W.frames =
        tangentPairMap Γ '' (W.frames ∩ pairsOver (φ '' B)) := by
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        rw [hB] at hy
        obtain ⟨p, hp, hpx⟩ := hy
        obtain rfl : p = x.1 := h.injective hpx
        exact ⟨x, ⟨hx, hp⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
        exact ⟨by rw [hB]; exact ⟨x.1, hxB, rfl⟩, x, hx, rfl⟩
    show tangentPairMap Γ '' W.frames ∩ pairsOver (φ' '' B) = _
    rw [inter_comm, hover, hW.1, image_image]
    exact image_congr fun y hy => (hpair y hy.2).symm
  · show Γ '' W.vertices ∩ φ' '' B = _
    rw [hB, ← image_inter h.injective, hW.2.1, hset]
  · show Γ '' W.states k ∩ φ' '' B = _
    rw [hB, ← image_inter h.injective, hW.2.2 k, hset]

end IsPushMap

/-- **A smooth family of push maps gives isotopic images.** -/
theorem isotopic_pushWeb_of_family {Ψ : ℝ → S × ℝ → T × ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I'.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2) (h : ∀ u ∈ Icc (0 : ℝ) 1, IsPushMap I I' (Ψ u))
    (W : FramedWeb I S n) :
    ((h 0 (left_mem_Icc.2 zero_le_one)).pushWeb W).Isotopic
      ((h 1 (right_mem_Icc.2 zero_le_one)).pushWeb W) := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine Relation.EqvGen.rel _ _ ⟨nC, nE, fun u i => IsPushMap.pushCurve (I' := I') (Ψ u) (c i),
    fun u j => IsPushMap.pushCurve (I' := I') (Ψ u) (e j), s, fun i => ⟨?_, ?_⟩,
    fun j => ⟨?_, ?_⟩, fun u hu => (h u hu).isWebParam hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hΨ.comp (f := fun p : ℝ × ℝ => (p.1, (c i p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiffOn_univ.1 (hp.1 i).1.1).comp contMDiff_snd)
  · exact (continuous_tangentMap_family hΨ).comp
      (continuous_fst.prodMk ((continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd))
  · refine hΨ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e j p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((hp.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
  · exact (continuous_tangentMap_family hΨ).comp_continuousOn
      (continuousOn_fst.prodMk ((hp.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
  · rw [(h 0 h0).webFrames_push hp, ← hf]; rfl
  · rw [(h 0 h0).webVertices_push, ← hv]; rfl
  · rw [(h 0 h0).webStates_push, ← hs]; rfl
  · rw [(h 1 h1).webFrames_push hp, ← hf]; rfl
  · rw [(h 1 h1).webVertices_push, ← hv]; rfl
  · rw [(h 1 h1).webStates_push, ← hs]; rfl

end Skein.SLnTriangle
