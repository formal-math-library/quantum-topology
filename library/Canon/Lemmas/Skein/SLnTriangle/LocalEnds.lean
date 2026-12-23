/-
The words of the ends of webs that agree outside a closed set, and the ends of the pictures at a
wall.
-/
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.SLnSkein.WebCurve
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Skein.SLnCut.CapRemoval
import Canon.Lemmas.Skein.SLnTriangle.WebStates
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.SLn.Relations

/-!
# Ends inside and outside a closed set

Webs that agree outside a closed set have the same ends on the wall outside it, with the same
directions.  So, when the ends inside are at heights between those of the others, the words of
their ends differ only in a middle part, which lists the ends inside.  For the pictures of the
relations at a wall this part is read off the picture.

## Main definitions

* `Skein.SLnTriangle.ListsEndsIn P B u`: `u` lists the ends of `P` in `B`.
* `Skein.SLnTriangle.wallEnds ψ f d`: the ends of a wall picture with the directions `d`.

## Main results

* `Skein.SLnTriangle.exists_endSplit`: the words of ends of webs that agree outside a closed set.
* `Skein.SLnTriangle.isEndWord_of_agreeOutside`: away from the wall a change keeps the end words.
* `Skein.SLnTriangle.listsEndsIn_of_hasPicture`: the ends of a picture at the wall, with the
  cases `listsEndsIn_wallStrands`, `listsEndsIn_twoAtWall`, `listsEndsIn_capAtWall`,
  `listsEndsIn_crossingAtWall`, `listsEndsIn_vertexNearWall`, `listsEndsIn_capNearWall`,
  `listsEndsIn_empty`.
-/

open scoped Manifold ContDiff Topology
open Set Real SLnSkein

noncomputable section

namespace Skein.SLnTriangle

open WebPicture

section Agree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- The word `u` lists the end points in `B` of the web `P` by increasing height, each with `true`
for a tail and `false` for a head. -/
def ListsEndsIn (P : FramedWeb I S n) (B : Set (S × ℝ)) (u : Word ((S × ℝ) × Bool)) : Prop :=
  u.leaves.Pairwise (fun p q => p.1.2 < q.1.2) ∧ (∀ x ∈ u.leaves, x.1 ∈ B) ∧
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsWebParam n c e ∧ P.frames = webFrames c e ∧
        ∀ p ∈ B, ∀ d, (p, d) ∈ u.leaves ↔
          p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e x).proj = p ∧ d = !x.2

variable [T2Space S]

/-- Webs with the same oriented framed points outside a closed set have the same ends outside
it. -/
theorem isEnd_iff_of_agree {nC nE nC' nE' : ℕ}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsWebParam n c e) (h' : IsWebParam n c' e') {B : Set (S × ℝ)} (hB : IsClosed B)
    (heq : webFrames c e \ pairsOver B = webFrames c' e' \ pairsOver B) {p : S × ℝ} (hp : p ∉ B)
    (d : Bool) :
    (p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e x).proj = p ∧ d = !x.2) ↔
      p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e' x).proj = p ∧ d = !x.2 := by
  constructor
  · rintro ⟨hb, x, rfl, rfl⟩
    obtain ⟨y, hy, hy'⟩ := exists_endFrame_eq_of_agree h h' hB heq hb hp
    exact ⟨hb, y, hy, by rw [hy']⟩
  · rintro ⟨hb, x, rfl, rfl⟩
    obtain ⟨y, hy, hy'⟩ := exists_endFrame_eq_of_agree h' h hB heq.symm hb hp
    exact ⟨hb, y, hy, by rw [hy']⟩

/-- **The words of ends of webs that agree outside a closed set** have the same parts below and
above the middle one, which lists the ends inside. -/
theorem exists_endSplit (hpc : IsPreconnected (I.boundary S)) {ι : Type*} [Nonempty ι]
    (P : ι → FramedWeb I S n) (u : ι → Word ((S × ℝ) × Bool)) {B : Set (S × ℝ)} (hB : IsClosed B)
    {a b : ℝ} (hagree : ∀ i j, FramedWeb.AgreeOutside B (P i) (P j))
    (hin : ∀ i, ∀ x ∈ (u i).leaves, x.1.2 ∈ Icc a b)
    (hout : ∀ i, ∀ p ∈ (P i).carrier \ B, p.1 ∈ I.boundary S → p.2 ∉ Icc a b)
    (hu : ∀ i, ListsEndsIn (P i) B (u i)) :
    ∃ lo hi : Word ((S × ℝ) × Bool), (∀ x ∈ lo.leaves, x.1 ∉ B ∧ x.1.2 < a) ∧
      (∀ x ∈ hi.leaves, x.1 ∉ B ∧ b < x.1.2) ∧
      ∀ i, IsEndWord (P i) (.tensor lo (.tensor (u i) hi)) := by
  classical
  inhabit ι
  obtain ⟨L, hs, nC₀, nE₀, c₀, e₀, hp₀, hf₀, hL⟩ := exists_isEndWord hpc (P default)
  let lo := Word.ofList (L.leaves.filter fun x => decide (x.1 ∉ B ∧ x.1.2 < a))
  let hi := Word.ofList (L.leaves.filter fun x => decide (x.1 ∉ B ∧ ¬x.1.2 < a))
  have hlo : ∀ x, x ∈ lo.leaves ↔ x ∈ L.leaves ∧ x.1 ∉ B ∧ x.1.2 < a := fun x => by
    simp [lo, Word.leaves_ofList]
  have hhi : ∀ x, x ∈ hi.leaves ↔ x ∈ L.leaves ∧ x.1 ∉ B ∧ ¬x.1.2 < a := fun x => by
    simp [hi, Word.leaves_ofList]
  have hab : ∀ x ∈ hi.leaves, a ≤ x.1.2 ∧ b < x.1.2 := fun x hx => by
    obtain ⟨hxL, hxB, hxa⟩ := (hhi x).1 hx
    obtain ⟨hb, z, hz, -⟩ := (hL x.1 x.2).1 hxL
    refine ⟨not_lt.1 hxa, lt_of_not_ge fun hle => hout default x.1 ⟨?_, hxB⟩ hb
      ⟨not_lt.1 hxa, hle⟩⟩
    rw [← hz]
    exact FramedWeb.endFrame_mem_carrier hf₀ z
  refine ⟨lo, hi, fun x hx => ((hlo x).1 hx).2, fun x hx => ⟨((hhi x).1 hx).2.1, (hab x hx).2⟩,
    fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨husorted, -, -⟩ := hu i
    simp only [Word.leaves]
    refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨husorted, ?_, ?_⟩, ?_⟩
    · rw [Word.leaves_ofList]
      exact hs.sublist List.filter_sublist
    · rw [Word.leaves_ofList]
      exact hs.sublist List.filter_sublist
    · exact fun x hx y hy => lt_of_le_of_lt (hin i x hx).2 (hab y hy).2
    · intro x hx y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ((hlo x).1 hx).2.2.trans_le (hin i y hy).1
      · exact ((hlo x).1 hx).2.2.trans_le (hab y hy).1
  · obtain ⟨-, huB, nC, nE, c, e, hp, hf, hiff⟩ := hu i
    refine ⟨nC, nE, c, e, hp, hf, fun p d => ?_⟩
    by_cases hpB : p ∈ B
    · rw [← hiff p hpB d]
      simp only [Word.leaves, List.mem_append, hlo, hhi]
      tauto
    · have heq : webFrames c e \ pairsOver B = webFrames c₀ e₀ \ pairsOver B := by
        rw [← hf, ← hf₀]
        exact (hagree i default).1
      rw [isEnd_iff_of_agree hp hp₀ hB heq hpB d, ← hL]
      simp only [Word.leaves, List.mem_append, hlo, hhi]
      constructor
      · rintro (h | h | h)
        exacts [h.1, absurd (huB _ h) hpB, h.1]
      · intro h
        by_cases ha : p.2 < a
        · exact Or.inl ⟨h, hpB, ha⟩
        · exact Or.inr (Or.inr ⟨h, hpB, ha⟩)

/-- **A change away from the wall keeps the words of ends.** -/
theorem isEndWord_of_agreeOutside {B : Set (S × ℝ)} (hB : IsClosed B)
    (hBb : ∀ p ∈ B, p.1 ∉ I.boundary S) {P P' : FramedWeb I S n}
    (hagree : FramedWeb.AgreeOutside B P P') {L : Word ((S × ℝ) × Bool)} (h : IsEndWord P L) :
    IsEndWord P' L := by
  obtain ⟨hs, nC, nE, c, e, hp, hf, hL⟩ := h
  obtain ⟨nC', nE', c', e', s', hp', hf', -, -⟩ := P'.exists_param
  refine ⟨hs, nC', nE', c', e', hp', hf', fun p d => (hL p d).trans ?_⟩
  by_cases hpB : p ∈ B
  · exact ⟨fun h => absurd h.1 (hBb p hpB), fun h => absurd h.1 (hBb p hpB)⟩
  · exact isEnd_iff_of_agree hp hp' hB (by rw [← hf, ← hf']; exact hagree.1) hpB d

end Agree

/-! ### The direction of an end at the wall of the half-plane -/

/-- At an end on the wall the velocity does not point out of the half-plane at a tail, nor into
it at a head. -/
theorem endVelocity_sign {n nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hp : IsWebParam n c e) (x : Fin nE × Bool)
    (hb : (endFrame e x).proj.1.1 0 = 0) :
    0 ≤ (bif x.2 then (-1 : ℝ) else 1) *
      (curveVelocity (e x.1) (Icc 0 1) (endTime x.2) : ModelVec).1 0 := by
  set G : ℝ → ModelVec := fun t => ((e x.1 t).proj.1.1, (e x.1 t).proj.2) with hG
  have hxI : endTime x.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc x.2
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => (e x.1 t).proj) (Icc 0 1) (endTime x.2) :=
    ((hp.2.1 x.1).1.1 _ hxI).mdifferentiableWithinAt (by simp)
  have hv : HasDerivWithinAt G (curveVelocity (e x.1) (Icc 0 1) (endTime x.2) : ModelVec)
      (Icc 0 1) (endTime x.2) := by
    have h := hd.hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend] at h
    simp only [mfld_simps] at h
    have h2 : ∀ M : ℝ →L[ℝ] ModelVec, HasFDerivWithinAt G M (Icc 0 1) (endTime x.2) →
        HasDerivWithinAt G (M 1) (Icc 0 1) (endTime x.2) := fun M hM => hM.hasDerivWithinAt
    exact h2 _ h
  have h0 : HasDerivWithinAt (fun t => (G t).1 0)
      ((curveVelocity (e x.1) (Icc 0 1) (endTime x.2) : ModelVec).1 0) (Icc 0 1) (endTime x.2) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt.comp_hasDerivWithinAt _ hv
  have hmin : IsLocalMinOn (fun t => (G t).1 0) (Icc (0 : ℝ) 1) (endTime x.2) :=
    Filter.Eventually.of_forall fun t => le_of_eq_of_le hb (e x.1 t).proj.1.2
  have hseg : segment ℝ (endTime x.2) (endTime x.2 + bif x.2 then -1 else 1) ⊆ Icc 0 1 :=
    (convex_Icc (0 : ℝ) 1).segment_subset hxI (by cases x.2 <;> simp [endTime])
  simpa using hmin.hasFDerivWithinAt_nonneg h0.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)

/-- The differential of a chart at the wall multiplies the inward coordinate by a positive
number. -/
theorem exists_pos_mfderiv_coord {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) {z : EuclideanHalfSpace 2}
    (hz : z.1 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ z v) 0 = r * v 0 := by
  obtain ⟨D, hD, -, h1, h0⟩ := BoundaryDirection.exists_mfderiv_boundary hψ (z.1 1)
  rw [← HalfPlaneBoundary.eq_bpt hz] at hD
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 2),
      D v 0 = D (EuclideanSpace.single 0 1) 0 * v 0 := fun v => by
    conv_lhs => rw [show v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) by ext i; fin_cases i <;> simp]
    simp [h1, mul_comm]
  refine ⟨_, lt_of_le_of_ne h0 fun h => ?_, fun v => ?_⟩
  · obtain ⟨A, hA, -⟩ := hψ.2.1 z
    obtain ⟨w, hw⟩ := A.surjective (show EuclideanSpace ℝ (Fin 2) from EuclideanSpace.single 0 1)
    have e : D (show EuclideanSpace ℝ (Fin 2) from w) = EuclideanSpace.single 0 (1 : ℝ) :=
      ((congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L w)
        hD).symm.trans (hA w).symm).trans hw
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) e
    rw [hlin, ← h] at this
    simp at this
  · rw [← hlin]
    exact congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v 0) hD

/-! ### Pictures at the wall -/

/-- The places of the strands of a picture increase. -/
theorem strandPos_lt {m : ℕ} {i j : Fin m} (h : i < j) : strandPos m i < strandPos m j :=
  div_lt_div_of_pos_right (by linarith [(Nat.cast_lt.2 h : (i : ℝ) < j)]) (Nat.cast_pos.2 i.pos)

/-- The places of the strands are inside `(-1, 1)`. -/
theorem abs_strandPos_lt_one {m : ℕ} (i : Fin m) : |strandPos m i| < 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 i.pos
  have h1 : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [strandPos, abs_lt, lt_div_iff₀ hm, div_lt_iff₀ hm]
  exact ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], by linarith⟩

/-- The end points of the pictures at the wall are in the standard half-ball. -/
theorem wallPoint_mem_standardHalfBall {m : ℕ} (i : Fin m) :
    wallPoint (strandPos m i) ∈ standardHalfBall := by
  have h := abs_lt.1 (abs_strandPos_lt_one i)
  refine ⟨fun k => ?_, by simp only [wallPoint]; constructor <;> linarith⟩
  simp only [wallPoint, coe_halfPoint le_rfl]
  fin_cases k
  · simp
  · simp [abs_le]
    constructor <;> linarith

/-- The end points of a wall picture with the directions `d`, by increasing height. -/
def wallEnds (ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (f : ℝ → ℝ) {m : ℕ}
    (d : Fin m → Bool) : List ((EuclideanHalfSpace 2 × ℝ) × Bool) :=
  List.ofFn fun i => (Prod.map ψ f (wallPoint (strandPos m i)), d i)

variable {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {f : ℝ → ℝ} {n m : ℕ}

/-- The image of the standard half-ball is closed. -/
theorem isClosed_image_standardHalfBall (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ)
    (hf : IsHeightChange f) : IsClosed (Prod.map ψ f '' standardHalfBall) :=
  ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
    (hψ.1.continuous.prodMap hf.1.continuous)).isClosed

/-- The ends of a wall picture are between the heights `f (-1)` and `f 1`. -/
theorem height_mem_of_mem_wallEnds (hf : IsHeightChange f) {d : Fin m → Bool}
    {x : (EuclideanHalfSpace 2 × ℝ) × Bool} (hx : x ∈ wallEnds ψ f d) :
    x.1.2 ∈ Icc (f (-1)) (f 1) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  have h := abs_lt.1 (abs_strandPos_lt_one i)
  exact ⟨((strictMono_of_deriv_pos hf.2) h.1).le, ((strictMono_of_deriv_pos hf.2) h.2).le⟩

/-- **The ends of a picture at the wall.**  If the points of the picture on the wall are those
listed, with velocities pointing into the half-plane exactly at the tails, then they are the ends
of the web in the image of the half-ball. -/
theorem listsEndsIn_of_hasPicture (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ)
    (hf : IsHeightChange f) {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : Set (EuclideanHalfSpace 2 × ℝ)} {T : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall A V T) {d : Fin m → Bool}
    (hA : ∀ y ∈ A, y.1 ∈ standardHalfBall → y.1.1.1 0 = 0 → ∃ i,
      y.1 = wallPoint (strandPos m i) ∧
        0 < (bif d i then (1 : ℝ) else -1) * (show ModelVec from y.2.1).1 0)
    (hA' : ∀ i, wallPoint (strandPos m i) ∈ Sigma.fst '' A)
    {u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hu : u.leaves = wallEnds ψ f d) :
    ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  have hmono := strictMono_of_deriv_pos hf.2
  obtain ⟨nC, nE, c, e, s, hp, hfr, -, -⟩ := P.exists_param
  have hb : ∀ i, (Prod.map ψ f (wallPoint (strandPos m i))).1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun i =>
    (hψ.2.2.2 _).2 (by simp [coe_halfPoint])
  -- an end inside is listed
  have key : ∀ x, (endFrame e x).proj ∈ Prod.map ψ f '' standardHalfBall →
      (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      ∃ i, (endFrame e x).proj = Prod.map ψ f (wallPoint (strandPos m i)) ∧ d i = !x.2 := by
    intro x hxK hxb
    have hw : (⟨(endFrame e x).proj, (1 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2),
        (1 : ℝ) • (e x.1 (endTime x.2)).2 +
          (0 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2)⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) ∈
        P.frames ∩ pairsOver (Prod.map ψ f '' standardHalfBall) :=
      ⟨hfr ▸ Or.inr (mem_iUnion.2 ⟨x.1, endTime x.2, endTime_mem_Icc x.2, 1, 1, 0, one_pos,
        one_pos, rfl⟩), hxK⟩
    rw [hP.1] at hw
    obtain ⟨y, ⟨hyA, hyB⟩, he⟩ := hw
    have hpt : Prod.map ψ f y.1 = (endFrame e x).proj := congrArg Sigma.fst he
    have hy0 : y.1.1.1 0 = 0 := (hψ.2.2.2 _).1 (by rw [← hpt] at hxb; exact hxb)
    obtain ⟨i, hi, hsign⟩ := hA y hyA hyB hy0
    refine ⟨i, hpt.symm.trans (congrArg _ hi), ?_⟩
    obtain ⟨r, hr, hD⟩ := exists_pos_mfderiv_coord hψ hy0
    have hvel : (show ModelVec from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map ψ f) y.1 y.2.1).1 0 =
        (curveVelocity (e x.1) (Icc 0 1) (endTime x.2) : ModelVec).1 0 := by
      have h2 := congrArg (fun w : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (EuclideanHalfSpace 2 × ℝ) => (show ModelVec from w.2.1).1 0) he
      simpa [tangentPairMap] using h2
    rw [mfderiv_prodMap (hψ.1.mdifferentiableAt (by simp))
      ((hf.1.contMDiff.mdifferentiableAt (by simp)))] at hvel
    change (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y.1.1 (show ModelVec from y.2.1).1) 0 = _ at hvel
    rw [hD] at hvel
    have hsgn := endVelocity_sign hp x ((mem_boundary_halfPlane _).1 hxb)
    rw [← hvel] at hsgn
    cases hd : d i <;> cases hx2 : x.2 <;> simp [hd, hx2] at hsign hsgn ⊢ <;> nlinarith
  refine ⟨?_, ?_, nC, nE, c, e, hp, hfr, fun p hpK dir => ?_⟩
  · rw [hu, wallEnds, List.pairwise_ofFn]
    exact fun i j hij => hmono (strandPos_lt hij)
  · intro x hx
    rw [hu] at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨_, wallPoint_mem_standardHalfBall i, rfl⟩
  · rw [hu, wallEnds, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      obtain ⟨y, hyA, hy⟩ := hA' i
      have hw : tangentPairMap (Prod.map ψ f) y ∈
          P.frames ∩ pairsOver (Prod.map ψ f '' standardHalfBall) := by
        rw [hP.1]
        exact mem_image_of_mem _ ⟨hyA, show y.1 ∈ standardHalfBall from
          hy ▸ wallPoint_mem_standardHalfBall i⟩
      obtain ⟨x, hx⟩ := FramedWeb.exists_endFrame_eq hp hfr
        (p := Prod.map ψ f (wallPoint (strandPos m i))) ⟨_, hw.1, congrArg (Prod.map ψ f) hy⟩ (hb i)
      obtain ⟨j, hj, hdj⟩ := key x (hx.symm ▸ hpK) (hx.symm ▸ hb i)
      have h2 : f (strandPos m i) = f (strandPos m j) := congrArg Prod.snd (hx.symm.trans hj)
      obtain rfl : i = j := by
        rcases lt_trichotomy i j with h | h | h
        · exact absurd h2 (hmono (strandPos_lt h)).ne
        · exact h
        · exact absurd h2 (hmono (strandPos_lt h)).ne'
      exact ⟨hb i, x, hx, hdj⟩
    · rintro ⟨hpb, x, rfl, rfl⟩
      obtain ⟨i, hi, hdi⟩ := key x hpK hpb
      exact ⟨i, Prod.ext hi.symm hdi⟩

/-- A point of a strand ending on the wall that is over the wall, and its inward velocity. -/
theorem exists_of_mem_wallStrand {a c h : ℝ}
    {y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} {b : Bool}
    (hy : y ∈ oriented b (WebPicture.wallStrand a c h)) (h0 : y.1.1.1 0 = 0) :
    y.1 = (halfPoint 0 a, h) ∧
      0 < (bif b then (1 : ℝ) else -1) * (show ModelVec from y.2.1).1 0 := by
  rw [oriented_wallStrand] at hy
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
  have hpt := fst_of_mem_upPairs hy
  have hco : ((modelPoint (wallStrandPoint a c h t)).1.1, h * smoothTransition (5 / 2 - t)) =
      wallStrandPoint a c h t := coe_modelPoint (x := wallStrandPoint a c h t) ht
  have hco' : (modelPoint (wallStrandPoint a c h t)).1.1 = (wallStrandPoint a c h t).1 :=
    congrArg Prod.fst hco
  rw [hpt, hco'] at h0
  obtain rfl : t = 0 := h0
  refine ⟨?_, ?_⟩
  · rw [hpt, wallStrandPoint, modelPoint]
    simp [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le, halfPoint,
      show (1 : ℝ) ≤ 5 / 2 by norm_num]
  · obtain ⟨α, β, γ, hα, -, rfl⟩ := hy
    have hd : (deriv (wallStrandPoint a c h) 0).1 0 = 1 := by
      have h1 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((contDiff_wallStrandPoint a c h).differentiable (by simp) 0).hasDerivAt
      exact h1.unique (hasDerivAt_id 0)
    show (0 : ℝ) < _ * (α • ((bif b then (1 : ℝ) else -1) •
      deriv (wallStrandPoint a c h) 0) : ModelVec).1 0
    cases b <;> simp [hd] <;> linarith

/-- The strand ending on the wall reaches its end. -/
theorem wallPoint_mem_wallStrand (b : Bool) (a c : ℝ) :
    wallPoint a ∈ Sigma.fst '' oriented b (WebPicture.wallStrand a c a) := by
  obtain ⟨y, hy⟩ := upPairs_nonempty (wallStrandPoint a c a 0)
    ((bif b then (1 : ℝ) else -1) • deriv (wallStrandPoint a c a) 0)
  refine ⟨y, ?_, ?_⟩
  · rw [oriented_wallStrand]
    exact mem_iUnion₂.2 ⟨0, self_mem_Ici, hy⟩
  · rw [fst_of_mem_upPairs hy, wallStrandPoint, modelPoint]
    simp [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le, wallPoint, halfPoint,
      show (1 : ℝ) ≤ 5 / 2 by norm_num]

/-- The two places of a picture with two ends. -/
theorem strandPos_two : strandPos 2 0 = -1 / 2 ∧ strandPos 2 1 = 1 / 2 := by
  norm_num [strandPos]

variable {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
  {V : Set (EuclideanHalfSpace 2 × ℝ)} {T : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
  {u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ)
  (hf : IsHeightChange f)

include hψ hf

/-- The ends of strands that end on the wall. -/
theorem listsEndsIn_wallStrands {b : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (WebPicture.wallStrands m b) V T)
    (hu : u.leaves = wallEnds ψ f fun _ : Fin m => b) :
    ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  have hmem : ∀ y, y ∈ WebPicture.wallStrands m b ↔ ∃ i,
      y ∈ oriented b (WebPicture.wallStrand (strandPos m i) (strandPos m i) (strandPos m i)) :=
    fun y => by
    simp [WebPicture.wallStrands, mem_oriented_iff]
  refine listsEndsIn_of_hasPicture hψ hf hP (fun y hy _ h0 => ?_) (fun i => ?_) hu
  · obtain ⟨i, hi⟩ := (hmem y).1 hy
    exact ⟨i, exists_of_mem_wallStrand hi h0⟩
  · obtain ⟨y, hy, h⟩ := wallPoint_mem_wallStrand b (strandPos m i) (strandPos m i)
    exact ⟨y, (hmem y).2 ⟨i, hy⟩, h⟩

/-- The ends of two strands that end on the wall. -/
theorem listsEndsIn_twoAtWall {b b' : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (twoAtWall b b') V T)
    (hu : u.leaves = wallEnds ψ f ![b, b']) :
    ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  obtain ⟨h₀, h₁⟩ := strandPos_two
  refine listsEndsIn_of_hasPicture hψ hf hP (fun y hy _ h0 => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    hu
  · rcases hy with hy | hy
    · exact ⟨0, h₀ ▸ exists_of_mem_wallStrand hy h0⟩
    · exact ⟨1, h₁ ▸ exists_of_mem_wallStrand hy h0⟩
  · rw [h₀, twoAtWall, image_union]
    exact Or.inl (wallPoint_mem_wallStrand b _ _)
  · rw [h₁, twoAtWall, image_union]
    exact Or.inr (wallPoint_mem_wallStrand b' _ _)

/-- The ends of two strands that cross before ending on the wall. -/
theorem listsEndsIn_crossingAtWall {b : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (crossingAtWall b) V T)
    (hu : u.leaves = wallEnds ψ f ![b, b]) :
    ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  obtain ⟨h₀, h₁⟩ := strandPos_two
  have hA : crossingAtWall b = oriented b (WebPicture.wallStrand (1 / 2) (-1 / 2) (1 / 2)) ∪
      oriented b (WebPicture.wallStrand (-1 / 2) (1 / 2) (-1 / 2)) := by
    ext y
    simp [crossingAtWall, mem_oriented_iff]
  rw [hA] at hP
  refine listsEndsIn_of_hasPicture hψ hf hP (fun y hy _ h0 => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    hu
  · rcases hy with hy | hy
    · exact ⟨1, h₁ ▸ exists_of_mem_wallStrand hy h0⟩
    · exact ⟨0, h₀ ▸ exists_of_mem_wallStrand hy h0⟩
  · rw [h₀, image_union]
    exact Or.inr (wallPoint_mem_wallStrand b _ _)
  · rw [h₁, image_union]
    exact Or.inl (wallPoint_mem_wallStrand b _ _)

/-- The ends of a trivial arc at the wall. -/
theorem listsEndsIn_capAtWall {b : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (capAtWall b) V T)
    (hu : u.leaves = wallEnds ψ f ![b, !b]) :
    ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  obtain ⟨h₀, h₁⟩ := strandPos_two
  rw [oriented_capAtWall] at hP
  have hmem : ∀ t : ℝ, t = -1 / 2 ∨ t = 1 / 2 → wallPoint t = modelPoint (capPoint t) := by
    rintro t (rfl | rfl) <;> norm_num [wallPoint, capPoint, modelPoint, halfPoint]
  refine listsEndsIn_of_hasPicture hψ hf hP (fun y hy _ h0 => ?_) (fun i => ?_) hu
  · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    have hpt := fst_of_mem_upPairs hy
    rw [hpt, show (modelPoint (capPoint t)).1.1 = (capPoint t).1 from
      congrArg Prod.fst (coe_modelPoint (capPoint_mem_box ht).1)] at h0
    have ht' : t = -1 / 2 ∨ t = 1 / 2 := by
      have h2 : (t - -1 / 2) * (t - 1 / 2) = 0 := by
        have : (1 : ℝ) / 4 - t ^ 2 = 0 := h0
        nlinarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    obtain ⟨α, β, γ, hα, -, rfl⟩ := hy
    rcases ht' with rfl | rfl
    · refine ⟨0, by rw [h₀]; exact (hmem _ (Or.inl rfl)).symm, ?_⟩
      show (0 : ℝ) < _ * (α • ((bif b then (1 : ℝ) else -1) • capVelocity (-1 / 2)) : ModelVec).1 0
      cases b <;> simp [capVelocity] <;> linarith
    · refine ⟨1, by rw [h₁]; exact (hmem _ (Or.inr rfl)).symm, ?_⟩
      show (0 : ℝ) < _ * (α • ((bif b then (1 : ℝ) else -1) • capVelocity (1 / 2)) : ModelVec).1 0
      cases b <;> simp [capVelocity] <;> linarith
  · have ht : strandPos 2 i = -1 / 2 ∨ strandPos 2 i = 1 / 2 := by
      fin_cases i <;> simp [h₀, h₁]
    obtain ⟨y, hy⟩ := upPairs_nonempty (capPoint (strandPos 2 i))
      ((bif b then (1 : ℝ) else -1) • capVelocity (strandPos 2 i))
    refine ⟨y, mem_iUnion₂.2 ⟨_, ?_, hy⟩, (fst_of_mem_upPairs hy).trans (hmem _ ht).symm⟩
    rcases ht with h | h <;> rw [h] <;> norm_num

/-- A picture that does not reach the wall has no ends there. -/
theorem listsEndsIn_of_pos
    {A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall A V T) (hA : ∀ y ∈ A, 0 < y.1.1.1 0)
    (hu : u.leaves = []) : ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u :=
  listsEndsIn_of_hasPicture (m := 0) (d := Fin.elim0) hψ hf hP
    (fun y hy _ h0 => absurd h0 (hA y hy).ne') (fun i => i.elim0) (by simpa [wallEnds] using hu)

/-- A vertex near the wall has no ends there. -/
theorem listsEndsIn_vertexNearWall {b : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (vertexNearWall m b) V T)
    (hu : u.leaves = []) : ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  refine listsEndsIn_of_pos hψ hf hP (fun y hy => ?_) hu
  rw [vertexNearWall, mem_oriented_iff] at hy
  obtain ⟨i, t, ht, α, β, γ, -, -, he⟩ := mem_iUnion.1 hy
  have hpt : y.1 = (halfPoint t (strandPos m i * fan (t - 1)), 0) := by
    cases b <;> exact congrArg Sigma.fst he
  rw [hpt, coe_halfPoint (zero_le_one.trans ht)]
  exact lt_of_lt_of_le one_pos ht

/-- An arc turning back in front of the wall has no ends there. -/
theorem listsEndsIn_capNearWall {b : Bool}
    (hP : P.HasPicture (Prod.map ψ f) standardHalfBall (capNearWall b) V T)
    (hu : u.leaves = []) : ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u := by
  refine listsEndsIn_of_pos hψ hf hP (fun y hy => ?_) hu
  rw [capNearWall, mem_oriented_iff] at hy
  obtain ⟨t, -, α, β, γ, -, -, he⟩ := hy
  set x : ℝ := 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2) with hx
  have hpt : y.1 = (halfPoint x (smoothTransition ((t + 1) / 2) - 1 / 2), 0) := by
    cases b <;> exact congrArg Sigma.fst he
  have hpos : 0 < x := by
    rcases le_or_gt 1 t with h1 | h1
    · rw [hx, smoothTransition.one_of_one_le (by linarith)]
      linarith
    rcases le_or_gt t (-1) with h2 | h2
    · rw [hx, smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    have hS0 := smoothTransition.nonneg ((t + 1) / 2)
    have hS1 := smoothTransition.le_one ((t + 1) / 2)
    rcases le_total 0 t with h3 | h3
    · nlinarith [mul_nonneg h3 hS0]
    · nlinarith [mul_nonneg (neg_nonneg.2 h3) (sub_nonneg.2 hS1)]
  rw [hpt, coe_halfPoint hpos.le]
  exact hpos

/-- An empty picture has no ends. -/
theorem listsEndsIn_empty (hP : P.HasPicture (Prod.map ψ f) standardHalfBall
    (∅ : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) V T)
    (hu : u.leaves = []) : ListsEndsIn P (Prod.map ψ f '' standardHalfBall) u :=
  listsEndsIn_of_pos hψ hf hP (fun y hy => absurd hy (notMem_empty y)) hu

end Skein.SLnTriangle
