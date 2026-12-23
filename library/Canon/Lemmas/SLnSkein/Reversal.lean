/-
Webs with all their edges and circles traversed backwards.
-/
import Canon.Skein.SLn.Relations
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Reversal of `n`-webs

Traversing every circle and edge of a web backwards gives a web with the same points, framing,
vertices and end points: sources become sinks.  A move at a wall stays one, with the pictures of
the other orientation.

## Main results

* `Skein.FramedWeb.reversed`: the reversed web; reversing twice gives the web back.
* `Skein.FramedWeb.IsWallMove.reversed`: reversed webs of a move at a wall form such a move.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The curve `F` traversed backwards, at the time `t` where `F` is at `a - t`. -/
def backwards (a : ℝ) (F : ℝ → TangentBundle J M) : ℝ → TangentBundle J M :=
  fun t => F (a - t)

/-- Going backwards changes the sign of the velocity. -/
theorem curveVelocity_backwards {a : ℝ} {F : ℝ → TangentBundle J M} {s : Set ℝ}
    (hs : MapsTo (a - ·) s s) (hu : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun u => (F u).proj) s (a - t)) :
    (curveVelocity (backwards a F) s t : E) = -(curveVelocity F s (a - t) : E) := by
  have hd : HasFDerivWithinAt (fun u : ℝ => a - u) (-(ContinuousLinearMap.id ℝ ℝ)) s t :=
    (hasFDerivWithinAt_id t s).const_sub a
  have hm := hd.hasMFDerivWithinAt
  have h := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := J) t hF
    hm.mdifferentiableWithinAt hs (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu t ht))
  rw [hm.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu t ht))] at h
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  exact map_neg (mfderivWithin 𝓘(ℝ, ℝ) J (fun u => (F u).proj) s (a - t)) (1 : ℝ)

omit [ChartedSpace H M] in
/-- Reversing directions twice changes nothing. -/
theorem reverseDirection_reverseDirection [ChartedSpace H M] (A : Set (TangentPair J M)) :
    reverseDirection (reverseDirection A) = A := by
  ext ⟨p, u, w⟩
  simp [reverseDirection]

/-- Reversing a velocity reverses the direction and leaves the set of framings. -/
theorem neg_smul_pair {v v' : E} (h : v = -v') (f : E) (k l m : ℝ) :
    (-(k • v), l • f + m • v) = (k • v', l • f + -m • v') := by
  subst h
  simp

/-- The framed points of a curve traversed backwards are those of the curve with the directions
reversed. -/
theorem framedPoints_backwards {a : ℝ} {F : ℝ → TangentBundle J M} {s : Set ℝ}
    (hs : MapsTo (a - ·) s s) (hu : UniqueDiffOn ℝ s)
    (hF : MDifferentiableOn 𝓘(ℝ, ℝ) J (fun u => (F u).proj) s) :
    framedPoints (backwards a F) s = reverseDirection (framedPoints F s) := by
  ext ⟨p, u, w⟩
  constructor
  · rintro ⟨t, ht, k, l, m, hk, hl, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h'
    exact ⟨a - t, hs ht, k, l, -m, hk, hl, Sigma.ext rfl (heq_of_eq
      (neg_smul_pair (E := E) (curveVelocity_backwards hs hu ht (hF _ (hs ht))) (F (a - t)).2
        k l m))⟩
  · rintro ⟨t, ht, k, l, m, hk, hl, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hu', rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h'
    refine ⟨a - t, hs ht, k, l, -m, hk, hl, Sigma.ext (by simp [backwards]) (heq_of_eq ?_)⟩
    have hv : (curveVelocity F s t : E) = -(curveVelocity (backwards a F) s (a - t) : E) := by
      have := curveVelocity_backwards hs hu (hs ht) (by rw [sub_sub_cancel]; exact hF _ ht)
      rw [sub_sub_cancel] at this
      exact (neg_eq_iff_eq_neg.2 this).symm
    have hf : ((backwards a F (a - t)).2 : E) = (F t).2 :=
      congrArg (fun r => ((F r).2 : E)) (sub_sub_cancel a t)
    have h2 := neg_smul_pair (E := E) hv ((backwards a F (a - t)).2 : E) k l m
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (congrArg (fun f : E => (-(k • (curveVelocity F s t : E)),
      HAdd.hAdd (α := E) (β := E) (l • f) (m • (curveVelocity F s t : E)))) hf.symm)
    exact Prod.ext (neg_eq_iff_eq_neg.1 hu') rfl

section Webs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- A regular framed curve stays one when traversed backwards. -/
theorem IsFramedCurve.backwards {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    {a : ℝ} (h : IsFramedCurve F s) (hs : MapsTo (a - ·) s s) (hu : UniqueDiffOn ℝ s) :
    IsFramedCurve (Skein.backwards a F) s := by
  refine ⟨h.1.comp (contDiffOn_const.sub contDiffOn_id).contMDiffOn hs,
    h.2.1.comp (by fun_prop) hs, fun t ht => ?_⟩
  change LinearIndependent ℝ ![(curveVelocity (Skein.backwards a F) s t : E × ℝ),
    ((F (a - t)).2 : E × ℝ)]
  rw [curveVelocity_backwards hs hu ht (h.1.mdifferentiableOn (by simp) _ (hs ht))]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have key : ∀ v f : E × ℝ, x • -v + y • f = 0 → -x • v + y • f = 0 := fun v f h' => by
    rwa [neg_smul, ← smul_neg]
  exact (LinearIndependent.pair_iff.1 (h.2.2 _ (hs ht)) (-x) y
    (key _ _ hxy)).imp_left neg_eq_zero.1

/-- `t ↦ 1 - t` preserves the unit interval. -/
theorem mapsTo_one_sub : MapsTo ((1 : ℝ) - ·) (Icc 0 1) (Icc 0 1) :=
  fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit [IsManifold I ∞ S] in
/-- The end of a backwards edge is the other end of the edge. -/
theorem endFrame_backwards (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (x : Fin nE × Bool) :
    endFrame (fun j => backwards 1 (e j)) x = endFrame e (x.1, !x.2) := by
  obtain ⟨j, b⟩ := x
  cases b <;> simp [endFrame, endTime, backwards]

/-- The velocity at an end of a backwards edge is opposite to that at the other end of the
edge. -/
theorem endVelocity_backwards {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {x : Fin nE × Bool} (h : IsFramedCurve (e x.1) (Icc 0 1)) :
    endVelocity (fun j => backwards 1 (e j)) x = -endVelocity e (x.1, !x.2) := by
  obtain ⟨j, b⟩ := x
  have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  have e₁ : 1 - endTime b = endTime (!b) := by cases b <;> simp [endTime]
  show (curveVelocity (backwards 1 (e j)) (Icc 0 1) (endTime b) : E × ℝ) =
    -(curveVelocity (e j) (Icc 0 1) (endTime !b) : E × ℝ)
  rw [← e₁]
  exact curveVelocity_backwards mapsTo_one_sub (uniqueDiffOn_Icc zero_lt_one) ht
    (h.1.mdifferentiableOn (by simp) _ (mapsTo_one_sub ht))

/-- The circles and edges of a web traversed backwards form a web. -/
theorem IsWebParam.backwards {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e) :
    IsWebParam n (fun i => Skein.backwards 0 (c i)) fun j => Skein.backwards 1 (e j) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have hf : ∀ x, endFraming (fun j => Skein.backwards 1 (e j)) x = endFraming e (x.1, !x.2) :=
    fun x => congrArg (fun T : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (T.2 : E × ℝ))
      (endFrame_backwards e x)
  have hflip : Function.Injective fun x : Fin nE × Bool => (x.1, !x.2) := fun x y h => by
    obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    simpa using h
  refine ⟨fun i => ⟨(h₁ i).1.backwards (mapsTo_univ _ _) uniqueDiffOn_univ, fun t => ?_,
      fun t => (h₁ i).2.2 _⟩,
    fun j => ⟨(h₂ j).1.backwards mapsTo_one_sub (uniqueDiffOn_Icc zero_lt_one), fun t ht =>
      (h₂ j).2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    fun i i' t t' e' => ?_, fun i j t t' ht' => h₄ i j _ _ (mapsTo_one_sub ht'),
    fun j j' t ht t' ht' e' => ?_, fun x hx => ?_, fun x y hx hy hc e' => ?_, fun x hx => ?_⟩
  · show c i (0 - (t + 1)) = c i (0 - t)
    rw [← (h₁ i).2.1 (0 - (t + 1))]
    ring_nf
  · obtain ⟨rfl, k, hk⟩ := h₃ i i' _ _ e'
    exact ⟨rfl, -k, by push_cast; linarith⟩
  · refine (h₅ j j' _ (mapsTo_one_sub ht) _ (mapsTo_one_sub ht') e').imp ?_ ?_
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by linarith⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨ha.symm.imp (fun h => by linarith) (fun h => by linarith),
        hb.symm.imp (fun h => by linarith) (fun h => by linarith), hc⟩
  · rw [endFrame_backwards] at hx
    rw [hf]
    exact h₆ _ hx
  · simp only [endFrame_backwards] at hx hy hc e'
    exact hflip (h₇ _ _ hx hy hc e')
  · simp only [endFrame_backwards] at hx ⊢
    obtain ⟨hn, hv⟩ := h₈ _ hx
    refine ⟨?_, fun y hy => ?_⟩
    · rw [← hn, ← Set.ncard_image_of_injective _ hflip]
      congr 1
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · exact fun hz => ⟨(z.1, !z.2), by simpa using hz, by simp⟩
    · obtain ⟨hb, he, hor⟩ := hv (y.1, !y.2) hy
      refine ⟨by simpa using hb, he, hor.imp (fun h => hflip h) fun h a r ha h' => ?_⟩
      refine h a (-r) ha ?_
      rw [endVelocity_backwards (h₂ y.1).1, endVelocity_backwards (h₂ x.1).1, hf] at h'
      rw [eq_comm, ← neg_inj, ← h'.symm]
      simp [add_comm]

namespace FramedWeb

/-- The web with all circles and edges traversed backwards: the same points, framing, vertices
and end points with their states. -/
def reversed (W : FramedWeb I S n) : FramedWeb I S n where
  frames := reverseDirection W.frames
  vertices := W.vertices
  states := W.states
  exists_param := by
    obtain ⟨nC, nE, c, e, s, hP, hF, hV, hS⟩ := W.exists_param
    refine ⟨nC, nE, fun i => Skein.backwards 0 (c i), fun j => Skein.backwards 1 (e j),
      fun j b => s j (!b), hP.backwards, ?_, ?_, ?_⟩
    · have hc : ∀ i, framedPoints (Skein.backwards 0 (c i)) univ =
          reverseDirection (framedPoints (c i) univ) := fun i =>
        framedPoints_backwards (mapsTo_univ _ _) uniqueDiffOn_univ
          ((hP.1 i).1.1.mdifferentiableOn (by simp))
      have he : ∀ j, framedPoints (Skein.backwards 1 (e j)) (Icc 0 1) =
          reverseDirection (framedPoints (e j) (Icc 0 1)) := fun j =>
        framedPoints_backwards mapsTo_one_sub (uniqueDiffOn_Icc zero_lt_one)
          ((hP.2.1 j).1.1.mdifferentiableOn (by simp))
      ext x
      simp [hF, webFrames, hc, he, reverseDirection]
    · rw [hV]
      ext p
      simp only [webVertices, endFrame_backwards, mem_ofPred_eq, Prod.exists]
      exact and_congr_right fun _ => exists_congr fun j => by simp [or_comm]
    · rw [hS]
      funext k
      ext p
      simp only [webStates, endFrame_backwards, mem_ofPred_eq, Prod.exists]
      exact and_congr_right fun _ => exists_congr fun j => by simp [or_comm]

/-- Reversing twice gives the web back. -/
@[simp]
theorem reversed_reversed (W : FramedWeb I S n) : W.reversed.reversed = W :=
  FramedWeb.ext (reverseDirection_reverseDirection _) rfl rfl

/-- The reversed web has the same points. -/
@[simp]
theorem carrier_reversed (W : FramedWeb I S n) : W.reversed.carrier = W.carrier := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, -x.2.1, x.2.2⟩, hx, rfl⟩
  · rintro ⟨⟨q, u, w⟩, hx, rfl⟩
    exact ⟨⟨q, -u, w⟩, show (⟨q, - -u, w⟩ : TangentPair _ _) ∈ W.frames by rwa [neg_neg], rfl⟩

omit [IsManifold I ∞ S] in
/-- Reversing directions commutes with maps of tangent pairs. -/
theorem reverseDirection_image {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] (φ : P → S × ℝ) (A : Set (TangentPair J P)) :
    reverseDirection (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ '' A) =
      tangentPairMap φ '' reverseDirection A := by
  ext x
  obtain ⟨p, u, w⟩ := x
  constructor
  · rintro ⟨⟨q, v, z⟩, hq, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hv, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h'
    refine ⟨⟨q, -v, z⟩, show (⟨q, - -v, z⟩ : TangentPair J P) ∈ A by rwa [neg_neg],
      Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))⟩
    exact (map_neg _ v).trans (neg_eq_iff_eq_neg.2 hv)
  · rintro ⟨⟨q, v, z⟩, hq, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hv, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h'
    exact ⟨⟨q, -v, z⟩, hq, Sigma.ext rfl
      (heq_of_eq (Prod.ext ((map_neg _ v).trans (congrArg Neg.neg hv)) rfl))⟩

/-- The reversed web has the reversed picture. -/
theorem HasPicture.reversed {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {W : FramedWeb I S n} {φ : P → S × ℝ} {B : Set P}
    {A : Set (TangentPair J P)} {V : Set P} {T : Fin n → Set P} (h : W.HasPicture φ B A V T) :
    W.reversed.HasPicture φ B (reverseDirection A) V T := by
  refine ⟨?_, h.2⟩
  rw [show W.reversed.frames ∩ pairsOver (φ '' B) =
    reverseDirection (W.frames ∩ pairsOver (φ '' B)) from rfl, h.1, reverseDirection_image]
  rfl

end FramedWeb

/-- Reversing the direction of the picture with orientation `b` gives that with `!b`. -/
theorem reverseDirection_oriented (b : Bool) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] (A : Set (TangentPair J P)) :
    reverseDirection (WebPicture.oriented b A) = WebPicture.oriented (!b) A := by
  cases b
  · exact reverseDirection_reverseDirection A
  · rfl

variable {o : Manifold.Orientation I S} {ι : Type*}

/-- Reversing all webs of a move at a wall gives the move with the reversed pictures. -/
theorem FramedWeb.IsWallMove.reversed {W : ι → FramedWeb I S n}
    {A A' : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : FramedWeb.IsWallMove o W A V T) (hA : ∀ i, reverseDirection (A i) = A' i) :
    FramedWeb.IsWallMove o (fun i => (W i).reversed) A' V T := by
  obtain ⟨ψ, f, hψ, hf, hP, hO, hN⟩ := h
  refine ⟨ψ, f, hψ, hf, fun i => hA i ▸ (hP i).reversed,
    fun i j => ⟨congrArg reverseDirection (hO i j).1, (hO i j).2⟩, fun i => ?_⟩
  rw [FramedWeb.carrier_reversed]
  exact hN i

end Webs

end Skein

end
