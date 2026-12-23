import Canon.Other.Proofs.Lemmas.FiniteType.Proper.BraidMove
import Canon.Other.Proofs.Lemmas.Manifold.Link.Move

/-!
# Putting strands in the place of straight ones, by a map

Substituting strands inside a ball for straight ones is the restriction of a move on a
neighbourhood of the link: near each straight strand a horizontal translation, outside the ball
the identity. So the substitution commutes with small isotopies.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- Strands stay off the sides of the box and apart, by a margin. -/
theorem exists_margin {P : Fin m → ℝ → V} (hP : IsStrands P)
    (hin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z 0 ∈ Ioo (0 : ℝ) (m + 1) ∧ P p z 1 ∈ Ioo (-1 : ℝ) 1) :
    ∃ r, 0 < r ∧ r < 1 / 2 ∧ ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      P p z 0 ∈ Icc r ((m : ℝ) + 1 - r) ∧ P p z 1 ∈ Icc (-1 + r) (1 - r) ∧
        ∀ q, q ≠ p → 3 * r ≤ ‖P p z - P q z‖ := by
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ z ∈ Icc (0 : ℝ) 1, 0 < f z) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1, r ≤ f z := fun f hf h => by
    obtain ⟨b, hb, hle⟩ := isCompact_Icc.exists_forall_le' hf.continuousOn h
    filter_upwards [Ioc_mem_nhdsGT hb] with r hr z hz
    exact hr.2.trans (hle z hz)
  have hc : ∀ p (j : Fin 3), Continuous fun z => P p z j := fun p j =>
    (PiLp.continuous_apply 2 _ j).comp (hP.contDiff p).continuous
  have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 2 ∧ ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      (r ≤ P p z 0 ∧ r ≤ (m : ℝ) + 1 - P p z 0) ∧ (r ≤ 1 + P p z 1 ∧ r ≤ 1 - P p z 1) ∧
        ∀ q, q ≠ p → r ≤ ‖P p z - P q z‖ / 3 := by
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))).and
      (eventually_all.2 fun p => ?_)
    have hq : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, q ≠ p → ∀ z ∈ Icc (0 : ℝ) 1,
        r ≤ ‖P p z - P q z‖ / 3 := by
      refine eventually_all.2 fun q => ?_
      by_cases hqp : q = p
      · exact Eventually.of_forall fun r h => absurd hqp h
      · filter_upwards [key _ ((((hP.contDiff p).continuous.sub
          (hP.contDiff q).continuous).norm).div_const 3) fun z hz => div_pos
          (norm_pos_iff.2 (sub_ne_zero.2 fun h => hqp (hP.injective p q z hz h).symm))
          (by norm_num)] with r hr _ using hr
    filter_upwards [key _ (hc p 0) fun z hz => (hin p z hz).1.1,
      key _ (continuous_const.sub (hc p 0)) fun z hz => sub_pos.2 (hin p z hz).1.2,
      key _ (continuous_const.add (hc p 1)) fun z hz =>
        (show (0 : ℝ) < 1 + P p z 1 by linarith [(hin p z hz).2.1]),
      key _ (continuous_const.sub (hc p 1)) fun z hz => sub_pos.2 (hin p z hz).2.2, hq]
      with r h₁ h₂ h₃ h₄ h₅ z hz
    exact ⟨⟨h₁ z hz, h₂ z hz⟩, ⟨h₃ z hz, h₄ z hz⟩, fun q hqp => h₅ q hqp z hz⟩
  obtain ⟨r, ⟨hr, h⟩, hr0⟩ := (e.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, hr, fun p z hz => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := h p z hz
  exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩, fun q hq => by linarith [h₅ q hq]⟩

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- The thin tubes around the straight strands, of all heights. -/
def tubes (m : ℕ) (r : ℝ) : Set V :=
  {y | ∃ p : Fin m, |y 0 - ((p : ℝ) + 1)| < r ∧ |y 1| < r}

open Classical in
/-- The map of space that translates the tube around each straight strand horizontally onto a
neighbourhood of the new strand. -/
def tubeShift (P : Fin m → ℝ → V) (r : ℝ) (y : V) : V :=
  if h : y ∈ tubes m r then bend (P h.choose) (strand ([] : BraidWord m) h.choose) y else y

omit [TopologicalSpace H] in
lemma tube_unique {r : ℝ} (hr : r < 1 / 2) {y : V} {p q : Fin m}
    (hp : |y 0 - ((p : ℝ) + 1)| < r) (hq : |y 0 - ((q : ℝ) + 1)| < r) : p = q := by
  rw [abs_lt] at hp hq
  rcases lt_trichotomy (p : ℕ) q with h | h | h
  · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
    linarith
  · exact Fin.ext h
  · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
    linarith

/-- Bending along smooth graphs is smooth. -/
lemma contDiff_bend {Q S : ℝ → V} (hQ : ContDiff ℝ ∞ Q) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (bend Q S) :=
  contDiff_id.add ((hQ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub
    (hS.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

lemma tubeShift_of_mem {P : Fin m → ℝ → V} {r : ℝ} (hr : r < 1 / 2) {y : V} {p : Fin m}
    (hp : |y 0 - ((p : ℝ) + 1)| < r ∧ |y 1| < r) :
    tubeShift P r y = bend (P p) (strand ([] : BraidWord m) p) y := by
  have h : y ∈ tubes m r := ⟨p, hp⟩
  rw [tubeShift, dif_pos h, tube_unique hr h.choose_spec.1 hp.1]

lemma tubeShift_of_notMem_Ioo {P : Fin m → ℝ → V} (hP : IsGraphs P) {r : ℝ} {y : V}
    (hy : y 2 ∉ Ioo (0 : ℝ) 1) : tubeShift P r y = y := by
  unfold tubeShift
  split
  · simp [bend, hP.straight _ _ hy]
  · rfl

namespace SeesBraidIn

variable {e : V → M} {g : ProperLink J M c a}

/-- Putting strands in the place of straight ones is a move on a neighbourhood of the link. -/
theorem exists_isMoveOn (h : SeesBraidIn e ([] : BraidWord m) g) {P : Fin m → ℝ → V}
    (hP : IsStrands P)
    (hin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z 0 ∈ Ioo (0 : ℝ) (m + 1) ∧ P p z 1 ∈ Ioo (-1 : ℝ) 1) :
    ∃ (O : Set M) (R : M → M), IsMoveOn J O R ∧ g.image ⊆ O ∧ (e '' box m)ᶜ ⊆ O ∧
      (∀ x ∈ g.image, R x = relink e (strand ([] : BraidWord m)) P x) ∧
      ∀ x ∉ e '' box m, R x = x := by
  classical
  obtain ⟨r, hr0, hr2, hr⟩ := exists_margin hP hin
  set T := tubes m r with hT
  have hinv : ∀ y, Function.invFun e (e y) = y :=
    Function.leftInverse_invFun h.isOpenEmbedding.injective
  have hTp : ∀ p : Fin m, IsOpen {y : V | |y 0 - ((p : ℝ) + 1)| < r ∧ |y 1| < r} := fun p =>
    (isOpen_lt (f := fun y : V => |y 0 - ((p : ℝ) + 1)|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun y : V => |y 1|) (by fun_prop) continuous_const)
  have hTo : IsOpen T := by
    rw [show T = ⋃ p : Fin m, {y : V | |y 0 - ((p : ℝ) + 1)| < r ∧ |y 1| < r} by
      ext y; simp [hT, tubes]]
    exact isOpen_iUnion hTp
  set R := extendById e (tubeShift P r) with hR
  have hout : ∀ x ∉ e '' box m, R x = x := fun x hx => by
    by_cases hxr : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxr
      rw [hR, extendById_apply h.isOpenEmbedding.injective]
      by_cases hyT : y ∈ T
      · obtain ⟨p, hp⟩ := hyT
        refine congrArg e (tubeShift_of_notMem_Ioo hP.toIsGraphs fun hz => hx ⟨y, ⟨?_, ?_,
          Ioo_subset_Icc_self hz⟩, rfl⟩)
        · obtain ⟨h₁, -⟩ := hp
          rw [abs_lt] at h₁
          have : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
          have := (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)
          constructor <;> linarith
        · obtain ⟨-, h₂⟩ := hp
          rw [abs_lt] at h₂
          constructor <;> linarith
      · rw [tubeShift, dif_neg hyT]
    · rw [hR, extendById, extend_apply' _ _ _ hxr, id]
  set O := (e '' box m)ᶜ ∪ e '' T with hO
  have hOo : IsOpen O :=
    h.isClosed_image_box.isOpen_compl.union (h.isOpenEmbedding.isOpenMap _ hTo)
  have hRid : ∀ x ∉ e '' box m, R =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [h.isClosed_image_box.isOpen_compl.mem_nhds hx] with y hy
    exact hout y hy
  have hRloc : ∀ y p, (|y 0 - ((p : Fin m) : ℝ) - 1| < r ∧ |y 1| < r) → R =ᶠ[𝓝 (e y)]
      fun x => e (bend (P p) (strand ([] : BraidWord m) p) (Function.invFun e x)) := by
    intro y p hy
    have hy' : y ∈ {y : V | |y 0 - ((p : ℝ) + 1)| < r ∧ |y 1| < r} := by
      simpa [sub_sub] using hy
    filter_upwards [h.isOpenEmbedding.isOpenMap.image_mem_nhds ((hTp p).mem_nhds hy')]
      with x ⟨v, hv, hvx⟩
    subst hvx
    rw [hR, extendById_apply h.isOpenEmbedding.injective, hinv, tubeShift_of_mem hr2 hv]
  have hinside : ∀ y ∈ T, y 2 ∈ Icc (0 : ℝ) 1 → tubeShift P r y ∈ box m := by
    rintro y ⟨p, hp⟩ hz
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, -⟩ := hr p _ hz
    rw [tubeShift_of_mem hr2 hp]
    obtain ⟨h₁, h₂⟩ := hp
    rw [abs_lt] at h₁ h₂
    refine ⟨?_, ?_, ?_⟩ <;> simp [bend, strand_nil, hP.height]
    · constructor <;> linarith
    · constructor <;> linarith
    · exact hz
  have hsub : g.image ⊆ O := fun x hx => by
    rcases h.inside_or_outside hx with ⟨p, z, -, rfl⟩ | hx
    · exact Or.inr ⟨_, ⟨p, by simpa [strand_nil] using hr0⟩, rfl⟩
    · exact Or.inl hx
  refine ⟨O, R, ⟨hOo, fun x hx => ?_, ?_, fun x hx => ?_, fun x _ hxi => ?_,
    fun x _ hxb => hRid x fun ⟨y, _, hy⟩ =>
      (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hxb (hy ▸ h.isInteriorPoint y)⟩,
    hsub, fun x hx => Or.inl hx, fun x hx => ?_, hout⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hx with hx | ⟨y, ⟨p, hp⟩, rfl⟩
    · exact contMDiffAt_id.congr_of_eventuallyEq (hRid x hx)
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hRloc y p (by simpa [sub_sub] using hp))
      exact h.contMDiff.contMDiffAt.comp _ ((contDiff_bend (hP.contDiff p)
        (contDiff_strand _ p)).contMDiff.contMDiffAt.comp _ (h.contMDiffAt_invFun y))
  · -- injectivity
    intro x hx x' hx' hxx'
    have hcase : ∀ u ∈ O, u ∈ e '' box m → ∃ y ∈ T, y 2 ∈ Icc (0 : ℝ) 1 ∧ e y = u := by
      rintro u (hu | ⟨y, hy, rfl⟩) ⟨v, hv, hvu⟩
      · exact absurd ⟨v, hv, hvu⟩ hu
      · obtain rfl := h.isOpenEmbedding.injective hvu
        exact ⟨v, hy, hv.2.2, rfl⟩
    by_cases hb : x ∈ e '' box m <;> by_cases hb' : x' ∈ e '' box m
    · obtain ⟨y, hy, hz, rfl⟩ := hcase x hx hb
      obtain ⟨y', hy', hz', rfl⟩ := hcase x' hx' hb'
      rw [hR, extendById_apply h.isOpenEmbedding.injective,
        extendById_apply h.isOpenEmbedding.injective] at hxx'
      have he := h.isOpenEmbedding.injective hxx'
      obtain ⟨p, hp⟩ := hy
      obtain ⟨q, hq⟩ := hy'
      rw [tubeShift_of_mem hr2 hp, tubeShift_of_mem hr2 hq] at he
      have hzz : y 2 = y' 2 := by
        simpa [bend, strand_nil, hP.height] using congrArg (fun v : V => v 2) he
      by_cases hpq : p = q
      · subst hpq
        refine congrArg e ?_
        simp only [bend, hzz] at he
        exact add_right_cancel he
      · exfalso
        have hsm : ∀ (v : V) (s : Fin m), |v 0 - ((s : ℝ) + 1)| < r ∧ |v 1| < r →
            ‖v - strand ([] : BraidWord m) s (v 2)‖ < 3 / 2 * r := by
          intro v s ⟨h₁, h₂⟩
          rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by linarith)]
          simp [Fin.sum_univ_three, strand_nil]
          nlinarith [sq_abs (v 0 - ((s : ℝ) + 1)), sq_abs (v 1),
            abs_nonneg (v 0 - ((s : ℝ) + 1)), abs_nonneg (v 1)]
        have hdist := (hr p _ hz).2.2 q (Ne.symm hpq)
        have h₁ := hsm y p hp
        have h₂ := hsm y' q hq
        have : P p (y 2) - P q (y 2) = (y' - strand ([] : BraidWord m) q (y' 2)) -
            (y - strand ([] : BraidWord m) p (y 2)) := by
          simp only [bend, ← hzz] at he ⊢
          rw [eq_comm, ← sub_eq_zero] at he
          rw [← sub_eq_zero, ← neg_eq_zero, ← he]
          abel
        rw [this] at hdist
        linarith [norm_sub_le (y' - strand ([] : BraidWord m) q (y' 2))
          (y - strand ([] : BraidWord m) p (y 2))]
    · obtain ⟨y, hy, hz, rfl⟩ := hcase x hx hb
      rw [hout x' hb', hR, extendById_apply h.isOpenEmbedding.injective] at hxx'
      exact absurd ⟨_, hinside y hy hz, hxx'⟩ hb'
    · obtain ⟨y, hy, hz, rfl⟩ := hcase x' hx' hb'
      rw [hout x hb, hR, extendById_apply h.isOpenEmbedding.injective] at hxx'
      exact absurd ⟨_, hinside y hy hz, hxx'.symm⟩ hb
    · rwa [hout x hb, hout x' hb'] at hxx'
  · rcases hx with hx | ⟨y, ⟨p, hp⟩, rfl⟩
    · rw [(hRid x hx).mfderiv_eq, mfderiv_id]
      exact injective_id
    have hev := hRloc y p (by simpa [sub_sub] using hp)
    set G : M → M := fun x => e (bend (P p) (strand ([] : BraidWord m) p) (Function.invFun e x))
    set F : M → M := fun x => e (bend (strand ([] : BraidWord m) p) (P p) (Function.invFun e x))
    have hsm : ∀ Q S : ℝ → V, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ S → ∀ v,
        ContMDiffAt J J ∞ (fun x => e (bend Q S (Function.invFun e x))) (e v) := fun Q S hQ hS v =>
      h.contMDiff.contMDiffAt.comp _ ((contDiff_bend hQ hS).contMDiff.contMDiffAt.comp _
        (h.contMDiffAt_invFun v))
    have hG : MDifferentiableAt J J G (e y) :=
      (hsm _ _ (hP.contDiff p) (contDiff_strand _ p) y).mdifferentiableAt (by simp)
    have hF : MDifferentiableAt J J F (G (e y)) :=
      (hsm _ _ (contDiff_strand _ p) (hP.contDiff p) _).mdifferentiableAt (by simp)
    have hid : F ∘ G =ᶠ[𝓝 (e y)] id := by
      filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _)] with u ⟨v, hv⟩
      subst hv
      simp [F, G, hinv, bend_bend (hP.height p) (strand_two _ p)]
    have hcomp := (mfderiv_comp _ hF hG).symm.trans (hid.mfderiv_eq.trans mfderiv_id)
    rw [hev.mfderiv_eq]
    intro u v huv
    have := congrArg (mfderiv J J F (G (e y))) huv
    exact ((DFunLike.congr_fun hcomp u).symm.trans this).trans (DFunLike.congr_fun hcomp v)
  · by_cases hb : x ∈ e '' box m
    · obtain ⟨y, -, rfl⟩ := hb
      rw [hR, extendById_apply h.isOpenEmbedding.injective]
      exact h.isInteriorPoint _
    · rwa [hout x hb]
  · rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx
    · rw [h.relink_strand P p hz, hR, extendById_apply h.isOpenEmbedding.injective,
        tubeShift_of_mem hr2 (p := p) (by simpa [strand_nil] using hr0)]
      simp [bend, strand_nil]
    · rw [hout x hx, relink_of_notMem _ hx]

end SeesBraidIn

end Canon.BraidWord
