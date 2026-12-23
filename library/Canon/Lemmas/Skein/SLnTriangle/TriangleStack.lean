/-
The image of a stack is the product of the images.
-/
import Canon.Lemmas.Skein.SLnTriangle.TriangleInvariance

/-!
# The image of a stack

A band map carries a web at positive heights over a web at negative heights to one web lying over
another whose ends are above in every band, so the image of a stack is the product of the images
when transports across the two corners exchange.

## Main results

* `Skein.SLnTriangle.IsTriangleImage.eq_mul`: banded webs, one over the other.
* `Skein.SLnTriangle.IsBandModel.triangleImage_eq_mul`: the image of a stack.
* `Skein.SLnTriangle.IsBandModel.triangleImage_empty`: the image of the empty web.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}

/-- The ends of a union of two webs are those of the two. -/
theorem isEndWord_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {U U' W : FramedWeb I S n}
    {L L' K : Word ((S × ℝ) × Bool)} (hW : W.frames = U.frames ∪ U'.frames)
    (hL : IsEndWord U L) (hL' : IsEndWord U' L')
    (hK : K.leaves.Pairwise fun p q => p.1.2 < q.1.2)
    (hmem : ∀ x, x ∈ K.leaves ↔ x ∈ L.leaves ∨ x ∈ L'.leaves) : IsEndWord W K := by
  obtain ⟨nC, nE, c, e, -, hp, hf, -, -⟩ := W.exists_param
  have hcar : W.carrier = U.carrier ∪ U'.carrier := by
    rw [FramedWeb.carrier, hW, image_union]
    rfl
  have key : ∀ (V : FramedWeb I S n) (M : Word ((S × ℝ) × Bool)), IsEndWord V M →
      V.frames ⊆ W.frames → ∀ p d, p ∈ V.carrier →
        ((p, d) ∈ M.leaves ↔ p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e x).proj = p ∧ d = !x.2) := by
    intro V M hM hsub p d hpV
    obtain ⟨-, nC', nE', c', e', hp', hf', hiff⟩ := hM
    rw [hiff p d]
    have hid : ∀ y : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (id : S × ℝ → S × ℝ) y = y := fun y => by
      obtain ⟨q, a, b⟩ := y
      simp only [tangentPairMap, mfderiv_id]
      rfl
    have hdir : ∀ {y : Fin nE × Bool} {z : Fin nE' × Bool},
        (endFrame e y).proj = (endFrame e' z).proj → (endFrame e y).proj.1 ∈ I.boundary S →
          z.2 = y.2 := fun hyz hb =>
      hp.snd_eq_of_tangentPairMap hp' (J := id) (fun w hw => by
        rw [mem_preimage, hid, ← hf]
        exact hsub (hf' ▸ hw)) mdifferentiableAt_id hyz.symm hb
    constructor
    · rintro ⟨hb, z, rfl, rfl⟩
      obtain ⟨y, hy⟩ := FramedWeb.exists_endFrame_eq hp hf
        (image_mono hsub hpV : (endFrame e' z).proj ∈ W.carrier) hb
      exact ⟨hb, y, hy, by rw [hdir hy (hy ▸ hb)]⟩
    · rintro ⟨hb, y, rfl, rfl⟩
      obtain ⟨z, hz⟩ := FramedWeb.exists_endFrame_eq hp' hf' hpV hb
      exact ⟨hb, z, hz, by rw [hdir hz.symm hb]⟩
  have hsubU : U.frames ⊆ W.frames := hW ▸ subset_union_left
  have hsubU' : U'.frames ⊆ W.frames := hW ▸ subset_union_right
  refine ⟨hK, nC, nE, c, e, hp, hf, fun p d => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases (hmem _).1 h with h | h
    · exact (key U L hL hsubU p d (hL.mem_carrier h).1).1 h
    · exact (key U' L' hL' hsubU' p d (hL'.mem_carrier h).1).1 h
  · obtain ⟨hb, x, rfl, rfl⟩ := h
    rcases (hcar ▸ FramedWeb.endFrame_mem_carrier hf x :
      (endFrame e x).proj ∈ U.carrier ∪ U'.carrier) with hx | hx
    · exact (hmem _).2 (Or.inl ((key U L hL hsubU _ _ hx).2 ⟨hb, x, rfl, rfl⟩))
    · exact (hmem _).2 (Or.inr ((key U' L' hL' hsubU' _ _ hx).2 ⟨hb, x, rfl, rfl⟩))

/-- **The image of one banded web over another.** -/
theorem IsTriangleImage.eq_mul (hε : IsEvaluation ε) (hex : ∀ u u', IsExchange v T T' u u')
    {P U U' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hP : IsBanded P)
    (hf : P.frames = U.frames ∪ U'.frames) (hv : P.vertices = U.vertices ∪ U'.vertices)
    (hs : ∀ k, P.states k = U.states k ∪ U'.states k)
    (hover : ∀ z ∈ U.carrier, ∀ z' ∈ U'.carrier, z.1 = z'.1 → z'.2 < z.2)
    (habove : ∀ z ∈ U.carrier, ∀ z' ∈ U'.carrier, z.1.1 0 = 0 → z'.1.1 0 = 0 →
      bandValue (z.1.1 1) = bandValue (z'.1.1 1) → z'.2 < z.2)
    {X Y Z : B} (hX : IsTriangleImage ε T T' P X) (hY : IsTriangleImage ε T T' U Y)
    (hZ : IsTriangleImage ε T T' U' Z) : X = Y * Z := by
  obtain ⟨A', M', C', G, a', b', c', hw', hG, hj', rfl⟩ := hY
  obtain ⟨A, M, C, G', a, b, c, hw, hG', hj, rfl⟩ := hZ
  have hPc : P.carrier = U.carrier ∪ U'.carrier := by
    rw [FramedWeb.carrier, hf, image_union]
    rfl
  have hin : ∀ {V : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
      {D : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}, IsEndWord V D →
      ∀ {p}, p ∈ D.leaves → p.1 ∈ V.carrier ∧ p.1.1.1 0 = 0 := fun hV _ hp =>
    ⟨(hV.mem_carrier hp).1, (mem_boundary_iff _).1 (hV.mem_carrier hp).2⟩
  have hband : ∀ {p : (EuclideanHalfSpace 2 × ℝ) × Bool}, p.1 ∈ P.carrier → p.1.1.1 0 = 0 →
      |p.1.2 - bandValue (p.1.1.1 1)| < Real.pi / 2 := fun hp h0 => (hP _ hp h0).2.2
  have hlt : ∀ {p q : (EuclideanHalfSpace 2 × ℝ) × Bool}, p.1 ∈ P.carrier → q.1 ∈ P.carrier →
      p.1.1.1 0 = 0 → q.1.1.1 0 = 0 →
      bandValue (p.1.1.1 1) + Real.pi ≤ bandValue (q.1.1.1 1) → p.1.2 < q.1.2 := by
    intro p q hp hq hp0 hq0 hpq
    linarith [abs_lt.1 (hband hp hp0), abs_lt.1 (hband hq hq0)]
  have hlow : ∀ {p}, p ∈ (Word.tensor A (.tensor M C)).leaves →
      p.1 ∈ P.carrier ∧ p.1.1.1 0 = 0 ∧ p.1 ∈ U'.carrier := fun hp =>
    ⟨hPc ▸ Or.inr (hin hw.isEndWord hp).1, (hin hw.isEndWord hp).2, (hin hw.isEndWord hp).1⟩
  have hhigh : ∀ {p}, p ∈ (Word.tensor A' (.tensor M' C')).leaves →
      p.1 ∈ P.carrier ∧ p.1.1.1 0 = 0 ∧ p.1 ∈ U.carrier := fun hp =>
    ⟨hPc ▸ Or.inl (hin hw'.isEndWord hp).1, (hin hw'.isEndWord hp).2, (hin hw'.isEndWord hp).1⟩
  have b₀ : ∀ {t : ℝ}, t < -1 → bandValue t = -Real.pi := fun h => by simp [bandValue, h]
  have b₁ : ∀ {t : ℝ}, -1 < t ∧ t < 0 → bandValue t = 0 := fun h => by
    simp [bandValue, h.2, h.1.not_gt]
  have b₂ : ∀ {t : ℝ}, 0 < t → bandValue t = Real.pi := fun h => by
    simp [bandValue, h.not_gt, (show ¬_ < (-1 : ℝ) by linarith)]
  have hpi := Real.pi_pos
  obtain ⟨hwA, hwMC, hwAMC⟩ := List.pairwise_append.1 hw.isEndWord.1
  obtain ⟨hwA', hwMC', hwAMC'⟩ := List.pairwise_append.1 hw'.isEndWord.1
  obtain ⟨hwM, hwC, -⟩ := List.pairwise_append.1 hwMC
  obtain ⟨hwM', hwC', -⟩ := List.pairwise_append.1 hwMC'
  have hA : ∀ p ∈ A.leaves, p ∈ (Word.tensor A (.tensor M C)).leaves := fun p h =>
    List.mem_append_left _ h
  have hM : ∀ p ∈ M.leaves, p ∈ (Word.tensor A (.tensor M C)).leaves := fun p h =>
    List.mem_append_right _ (List.mem_append_left _ h)
  have hC : ∀ p ∈ C.leaves, p ∈ (Word.tensor A (.tensor M C)).leaves := fun p h =>
    List.mem_append_right _ (List.mem_append_right _ h)
  have hA' : ∀ p ∈ A'.leaves, p ∈ (Word.tensor A' (.tensor M' C')).leaves := fun p h =>
    List.mem_append_left _ h
  have hM' : ∀ p ∈ M'.leaves, p ∈ (Word.tensor A' (.tensor M' C')).leaves := fun p h =>
    List.mem_append_right _ (List.mem_append_left _ h)
  have hC' : ∀ p ∈ C'.leaves, p ∈ (Word.tensor A' (.tensor M' C')).leaves := fun p h =>
    List.mem_append_right _ (List.mem_append_right _ h)
  have hup : ∀ {p q}, p ∈ (Word.tensor A (.tensor M C)).leaves →
      q ∈ (Word.tensor A' (.tensor M' C')).leaves →
      bandValue (p.1.1.1 1) = bandValue (q.1.1.1 1) → p.1.2 < q.1.2 := fun hp hq he =>
    habove _ (hhigh hq).2.2 _ (hlow hp).2.2 (hhigh hq).2.1 (hlow hp).2.1 he.symm
  have hword : IsBandWord P (.tensor A A') (.tensor M M') (.tensor C C') := by
    refine ⟨isEndWord_union hf hw'.isEndWord hw.isEndWord ?_ fun x => ?_, ?_, ?_, ?_⟩
    · simp only [Word.leaves]
      have hcar : ∀ p ∈ A.leaves ++ A'.leaves ++
          (M.leaves ++ M'.leaves ++ (C.leaves ++ C'.leaves)),
          p.1 ∈ P.carrier ∧ p.1.1.1 0 = 0 := by
        simp only [List.mem_append]
        rintro p ((h | h) | (h | h) | h | h)
        exacts [⟨(hlow (hA p h)).1, (hlow (hA p h)).2.1⟩,
          ⟨(hhigh (hA' p h)).1, (hhigh (hA' p h)).2.1⟩, ⟨(hlow (hM p h)).1, (hlow (hM p h)).2.1⟩,
          ⟨(hhigh (hM' p h)).1, (hhigh (hM' p h)).2.1⟩, ⟨(hlow (hC p h)).1, (hlow (hC p h)).2.1⟩,
          ⟨(hhigh (hC' p h)).1, (hhigh (hC' p h)).2.1⟩]
      refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hwA, hwA', fun p hp q hq =>
          hup (hA p hp) (hA' q hq) ((b₀ (hw.first p hp)).trans (b₀ (hw'.first q hq)).symm)⟩,
        List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hwM, hwM', fun p hp q hq =>
            hup (hM p hp) (hM' q hq) ((b₁ (hw.middle p hp)).trans (b₁ (hw'.middle q hq)).symm)⟩,
          List.pairwise_append.2 ⟨hwC, hwC', fun p hp q hq =>
            hup (hC p hp) (hC' q hq) ((b₂ (hw.last p hp)).trans (b₂ (hw'.last q hq)).symm)⟩,
          fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
      · obtain ⟨hpP, hp0⟩ := hcar p (List.mem_append_right _ (List.mem_append_left _ hp))
        obtain ⟨hqP, hq0⟩ := hcar q (List.mem_append_right _ (List.mem_append_right _ hq))
        refine hlt hpP hqP hp0 hq0 ?_
        rw [(List.mem_append.1 hp).elim (fun h => b₁ (hw.middle p h))
            (fun h => b₁ (hw'.middle p h)),
          (List.mem_append.1 hq).elim (fun h => b₂ (hw.last q h)) (fun h => b₂ (hw'.last q h))]
        linarith
      · obtain ⟨hpP, hp0⟩ := hcar p (List.mem_append_left _ hp)
        obtain ⟨hqP, hq0⟩ := hcar q (List.mem_append_right _ hq)
        refine hlt hpP hqP hp0 hq0 ?_
        rw [(List.mem_append.1 hp).elim (fun h => b₀ (hw.first p h))
          (fun h => b₀ (hw'.first p h))]
        rcases List.mem_append.1 hq with hq | hq
        · rw [(List.mem_append.1 hq).elim (fun h => b₁ (hw.middle q h))
            (fun h => b₁ (hw'.middle q h))]
          linarith
        · rw [(List.mem_append.1 hq).elim (fun h => b₂ (hw.last q h))
            (fun h => b₂ (hw'.last q h))]
          linarith
    · simp only [Word.leaves, List.mem_append]
      tauto
    · exact fun p hp => (List.mem_append.1 hp).elim (hw.first p) (hw'.first p)
    · exact fun p hp => (List.mem_append.1 hp).elim (hw.middle p) (hw'.middle p)
    · exact fun p hp => (List.mem_append.1 hp).elim (hw.last p) (hw'.last p)
  have hval := hε.stack P U U' A M C A' M' C' (-1) 0 G G' (by norm_num) hf hv hover hw.isEndWord
    hw'.isEndWord
    hword.isEndWord hword.first hword.middle hword.last hG' hG
  have hst : P.states = endStates (R := R) (v := v)
      (.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C')))
      (((a, a'), ((b, b'), (c, c')))) := funext fun k => by
    rw [hs, hj, hj']
    show (endStates A' a' k ∪ (endStates M' b' k ∪ endStates C' c' k)) ∪
        (endStates A a k ∪ (endStates M b k ∪ endStates C c k)) =
      (endStates A a k ∪ endStates A' a' k) ∪
        ((endStates M b k ∪ endStates M' b' k) ∪ (endStates C c k ∪ endStates C' c' k))
    ext q
    simp only [mem_union]
    tauto
  rw [hX.unique ⟨.tensor A A', .tensor M M', .tensor C C', _, (a, a'), (b, b'), (c, c'), hword,
    hval, hst, rfl⟩]
  exact triangleValue_sortedStack hex G' G (a, a') (b, b') (c, c')

/-- **The image of the empty web.** -/
theorem IsTriangleImage.eq_one (hε : IsEvaluation ε) {X : B}
    (hX : IsTriangleImage ε T T' (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) X) : X = 1 := by
  obtain ⟨nC, nE, c, e, -, hp, hf, -, hs⟩ :=
    (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).exists_param
  have hcar : (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).carrier = ∅ := image_empty _
  have hw : IsBandWord (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) .unit .unit .unit := by
    refine ⟨⟨List.Pairwise.nil, nC, nE, c, e, hp, hf, fun p d => ⟨fun h => absurd h
      (List.not_mem_nil (a := (p, d))), fun ⟨_, x, hx, _⟩ => ?_⟩⟩, ?_, ?_, ?_⟩
    · exact absurd (FramedWeb.endFrame_mem_carrier hf x) (by simp [hcar])
    all_goals exact fun p hp => absurd hp (List.not_mem_nil (a := p))
  obtain ⟨G, hG⟩ := hε.exists_isValue _ _ hw.isEndWord
  have hst : (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).states =
      endStates (R := R) (v := v) (.tensor .unit (.tensor .unit .unit))
        (PUnit.unit, (PUnit.unit, PUnit.unit)) := funext fun k => by
    show (∅ : Set _) = ∅ ∪ (∅ ∪ ∅)
    simp
  rw [hX.unique ⟨.unit, .unit, .unit, G, _, _, _, hw, hG, hst, rfl⟩]
  refine (triangleValue_eq_sum (A := .unit) (M := .unit) (C := .unit) G PUnit.unit PUnit.unit
    PUnit.unit).trans ?_
  have h1 : mat G PUnit.unit (PUnit.unit, (PUnit.unit, PUnit.unit)) = 1 := by
    rw [← hG _ _ rfl rfl hst]
    refine (congrArg ε ?_).trans hε.map_one
    exact (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  have hsum : ∀ f : PUnit → B, ∀ inst : Fintype PUnit, (@Finset.univ PUnit inst).sum f = f .unit :=
    fun f inst => Finset.sum_eq_single _ (fun _ _ h => absurd rfl h)
      fun h => absurd (Finset.mem_univ _) h
  refine (hsum _ _).trans ((hsum _ _).trans ((hsum _ _).trans ((hsum _ _).trans ?_)))
  show mat G PUnit.unit (PUnit.unit, (PUnit.unit, PUnit.unit)) •
    ((1 : R) * 1) • ((1 : B) * 1) = 1
  simp [h1]

namespace IsBandModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ι : S → EuclideanHalfSpace 2}

/-- **The image of a stack is the product.** -/
theorem triangleImage_eq_mul (hn : 2 ≤ n) (hι : IsBandModel o ι) (hε : IsEvaluation ε)
    (hex : ∀ u u', IsExchange v T T' u u') {W₁ W₂ W : FramedWeb (𝓡∂ 2) S n}
    (h : FramedWeb.IsStack W₁ W₂ W) :
    hι.triangleImage ε T T' W = hι.triangleImage ε T T' W₁ * hι.triangleImage ε T T' W₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, hpos, hneg, hf, hv, hs⟩ := h
  rw [hι.triangleImage_eq_of_isotopic hn hε h₁, hι.triangleImage_eq_of_isotopic hn hε h₂]
  have hg := hι.isBandHeight_bandAngle
  have hcmp : ∀ {p q : S × ℝ}, p ∈ U₁.carrier → q ∈ U₂.carrier → ∀ {r r' : ℝ}, r = r' →
      Real.arctan q.2 + r' < Real.arctan p.2 + r := fun hp hq r r' he => by
    have := Real.arctan_strictMono ((hneg _ hq).trans (hpos _ hp))
    linarith
  refine (hι.isTriangleImage_triangleImage hε hg W).eq_mul hε hex (hι.isBanded_pushWeb hg W)
    ?_ ?_ (fun k => ?_) ?_ ?_ (hι.isTriangleImage_triangleImage hε hg U₁)
    (hι.isTriangleImage_triangleImage hε hg U₂)
  · show tangentPairMap _ '' W.frames = tangentPairMap _ '' U₁.frames ∪ tangentPairMap _ '' U₂.frames
    rw [hf, image_union]
  · show _ '' W.vertices = _ '' U₁.vertices ∪ _ '' U₂.vertices
    rw [hv, image_union]
  · show _ '' W.states k = _ '' U₁.states k ∪ _ '' U₂.states k
    rw [hs, image_union]
  · rw [IsPushMap.pushWeb_carrier, IsPushMap.pushWeb_carrier]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    exact hcmp hp hq (congrArg (fun x => bandAngle (ι x)) (hι.injective he))
  · rw [IsPushMap.pushWeb_carrier, IsPushMap.pushWeb_carrier]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hp0 hq0 he
    refine hcmp hp hq ?_
    beta_reduce
    rw [hg.eq_bandValue _ ((hι.boundary_iff _).2 hp0), hg.eq_bandValue _ ((hι.boundary_iff _).2 hq0)]
    exact he

/-- **The image of the empty web is `1`.** -/
theorem triangleImage_empty (hι : IsBandModel o ι) (hε : IsEvaluation ε) :
    hι.triangleImage ε T T' (∅ : FramedWeb (𝓡∂ 2) S n) = 1 := by
  have hg := hι.isBandHeight_bandAngle
  have := hι.isTriangleImage_triangleImage (T := T) (T' := T') hε hg (∅ : FramedWeb (𝓡∂ 2) S n)
  rw [IsPushMap.pushWeb_empty] at this
  exact this.eq_one hε

end IsBandModel

end Skein.SLnTriangle
