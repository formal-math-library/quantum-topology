/-
Changes of the framing of cut drawings.
-/
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse

/-!
# Changes of the framing of a cut drawing

Adding multiples of the velocity to the framing, and scaling it by positive factors, keeps the
oriented framed points of a framed curve.  A cut drawing stays one when this is done on its
pieces, with positive factors at the ends over the cut and no change at the other ends.  In
particular the pieces of a drawing with crossings are framed curves.

## Main definitions

* `Skein.reframe F w m`: the curve `F` with the framing `w` times the sum of the old one and `m`
  times the velocity.

## Main results

* `Skein.IsFramedCurve.reframe`, `Skein.framedPoints_reframe`, `Skein.IsCutDrawing.reframe`.
* `Skein.IsCrossingData.isFramedCurve_pieces`: the pieces are framed curves.
* `Skein.IsCutDrawing.eq_or_eq_endTime`: points near an end over the cut.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The curve `F` on `[0, 1]` with the framing `w` times the sum of the old framing and `m` times
the velocity. -/
def reframe (F : ℝ → TangentBundle J M) (w m : ℝ → ℝ) (t : ℝ) : TangentBundle J M :=
  ⟨(F t).proj, w t • ((F t).2 + m t • curveVelocity F (Icc 0 1) t)⟩

variable {F : ℝ → TangentBundle J M} {w m : ℝ → ℝ}

/-- The velocity of a reframed curve is the old one. -/
theorem curveVelocity_reframe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    @Eq E (curveVelocity (reframe F w m) (Icc 0 1) t) (curveVelocity F (Icc 0 1) t) :=
  curveVelocity_congr ht fun _ _ => rfl

/-- A reframed curve has the same oriented framed points. -/
theorem framedPoints_reframe (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t) :
    framedPoints (reframe F w m) (Icc 0 1) = framedPoints F (Icc 0 1) :=
  framedPoints_eq_of_framing (a := fun t => w t * m t) (b := w) hw (fun _ _ => rfl) fun t _ => by
    show w t • ((F t).2 + m t • curveVelocity F (Icc 0 1) t) = _
    rw [smul_add, smul_smul]

/-- The velocities of a smooth curve form a continuous family of tangent vectors. -/
theorem continuousOn_velocity [IsManifold J ∞ M]
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun t => (F t).proj) (Icc 0 1)) :
    ContinuousOn (fun t => (⟨(F t).proj, curveVelocity F (Icc 0 1) t⟩ : TangentBundle J M))
      (Icc 0 1) :=
  (continuousOn_curveVelocity (F := fun p : ℝ × ℝ => F p.2) uniqueDiffOn_Icc_zero_one
    (hF.comp (contDiff_snd.contMDiff.contMDiffOn) fun _ hp => hp.2)).comp
    (Continuous.prodMk_right (0 : ℝ)).continuousOn fun _ ht => ⟨mem_univ _, ht⟩

section Thick

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- A reframed framed curve is one. -/
theorem IsFramedCurve.reframe {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : IsFramedCurve F (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t) (hm : ContinuousOn m (Icc 0 1)) :
    IsFramedCurve (Skein.reframe F w m) (Icc 0 1) := by
  refine ⟨hF.1, fun t ht => ?_, fun t ht => ?_⟩
  · refine ((Manifold.continuousWithinAt_smul_add_smul (p := fun t => (F t).proj) (hF.2.1 t ht)
      (continuousOn_velocity hF.1 t ht) (hw t ht) ((hw.mul hm) t ht)).congr (fun r _ => ?_) ?_) <;>
    · refine tangentBundle_ext rfl ?_
      exact (smul_add _ _ _).trans (congrArg (_ + ·) (smul_smul _ _ _))
  · have key : ∀ (w m : ℝ) (v f x y : E × ℝ), 0 < w → x = v → y = w • (f + m • v) →
        LinearIndependent ℝ ![v, f] → LinearIndependent ℝ ![x, y] := by
      rintro w m v f x y hw rfl rfl hli
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := hli (a + b * w * m) (b * w) (by rw [← hab]; module)
      obtain rfl : b = 0 := (mul_eq_zero.1 h2).resolve_right hw.ne'
      exact ⟨by simpa using h1, rfl⟩
    exact key _ _ _ _ _ _ (hw0 t ht) (curveVelocity_reframe ht) rfl (hF.2.2 t ht)

/-- The pieces of a drawing with crossings are framed curves. -/
theorem IsCrossingData.isFramedCurve_pieces {A : Set S}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {rC : Fin nC → ℕ}
    {rE : Fin nE → ℕ} {s₀ : Fin nC → ℝ} {τC αC : ∀ i, Fin (rC i) → ℝ}
    {τE αE : ∀ j, Fin (rE j) → ℝ} (h : IsCrossingData A c e rC rE s₀ τC αC τE αE)
    (hp : IsWebParam n c e) (p : Fin (CutCurve.pieceNumber rC rE)) :
    IsFramedCurve (CutCurve.pieces c e s₀ τC αC τE αE p) (Icc 0 1) := by
  set β := (CutCurve.pieceIndex rC rE p).1
  set k := (CutCurve.pieceIndex rC rE p).2
  set lo := CutCurve.times s₀ τC τE β k.castSucc
  set hi := CutCurve.times s₀ τC τE β k.succ
  set l : ℝ → ℝ := fun t => (1 - t) * CutCurve.coeff αC αE β k.castSucc +
    t * CutCurve.coeff αC αE β k.succ with hl
  have hlt : lo < hi := h.times_lt β k
  have hsub := (h.piece_subset β k).trans (IsCrossingData.times_subset β)
  have hcur : ∀ β' : CutCurve rC nE,
      IsFramedCurve (CutCurve.curve c e β') (CutCurve.domain β') := by
    rintro (j | i)
    · exact (hp.2.1 j).1
    · exact (hp.1 i.1).1
  set G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    fun t => CutCurve.curve c e β (affineTime lo hi t) with hG
  have hm : MapsTo (affineTime lo hi) (Icc 0 1) (CutCurve.domain β) := fun t ht =>
    hsub (image_affineTime hlt ▸ mem_image_of_mem _ ht)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, @Eq (E × ℝ) (curveVelocity G (Icc 0 1) t)
      ((hi - lo) • (show E × ℝ from
        curveVelocity (CutCurve.curve c e β) (CutCurve.domain β) (affineTime lo hi t))) :=
    fun t ht => curveVelocity_comp_affine hlt ht hsub
      (((hcur β).1 _ (hm ht)).mdifferentiableWithinAt (by simp))
  have hGf : IsFramedCurve G (Icc 0 1) := by
    have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (affineTime lo hi) := by
      refine ContDiff.contMDiff ?_
      unfold affineTime
      fun_prop
    refine ⟨(hcur β).1.comp ha.contMDiffOn hm, (hcur β).2.1.comp ha.continuous.continuousOn hm,
      fun t ht => ?_⟩
    have key : ∀ (L : ℝ) (v x f : E × ℝ), 0 < L → x = L • v → LinearIndependent ℝ ![v, f] →
        LinearIndependent ℝ ![x, f] := by
      rintro L v x f hL rfl hli
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := hli (a * L) b (by rw [← hab, smul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right hL.ne', h2⟩
    exact key _ _ _ _ (sub_pos.2 hlt) (hv t ht) ((hcur β).2.2 _ (hm ht))
  have hr := hGf.reframe (w := fun _ => 1) (m := fun t => -(l t / (hi - lo))) continuousOn_const
    (fun _ _ => one_pos) (by simp only [hl]; fun_prop)
  have heq : EqOn (CutCurve.pieces c e s₀ τC αC τE αE p)
      (Skein.reframe G (fun _ => 1) fun t => -(l t / (hi - lo))) (Icc 0 1) := by
    intro t ht
    refine tangentBundle_ext rfl ?_
    show (show E × ℝ from (G t).2) - l t • (show E × ℝ from
      curveVelocity (CutCurve.curve c e β) (CutCurve.domain β) (affineTime lo hi t)) =
        (1 : ℝ) • ((show E × ℝ from (G t).2) + -(l t / (hi - lo)) •
          (show E × ℝ from curveVelocity G (Icc 0 1) t))
    rw [hv t ht, smul_smul, neg_mul, div_mul_cancel₀ _ (sub_pos.2 hlt).ne', neg_smul, one_smul,
      sub_eq_add_neg]
  refine ⟨hr.1.congr fun t ht => congrArg Bundle.TotalSpace.proj (heq ht), hr.2.1.congr heq,
    fun t ht => ?_⟩
  have hv' : @Eq (E × ℝ) (curveVelocity (CutCurve.pieces c e s₀ τC αC τE αE p) (Icc 0 1) t)
      (curveVelocity (Skein.reframe G (fun _ => 1) fun t => -(l t / (hi - lo))) (Icc 0 1) t) :=
    curveVelocity_congr ht fun r hr => congrArg Bundle.TotalSpace.proj (heq hr)
  have key : ∀ v f x y : E × ℝ, x = v → y = f → LinearIndependent ℝ ![v, f] →
      LinearIndependent ℝ ![x, y] := by
    rintro v f x y rfl rfl hli
    exact hli
  exact key _ _ _ _ hv'
    (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (heq ht))
    (hr.2.2 t ht)

variable {A : Set S} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Reframing the pieces of a cut drawing.**  If the change is a scaling by positive factors at
the ends over `A` and nothing at the other ends, the drawing stays cut. -/
theorem IsCutDrawing.reframe (hD : IsCutDrawing A n c e) {w m : Fin nE → ℝ → ℝ}
    (hw : ∀ j, ContinuousOn (w j) (Icc 0 1)) (hw0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w j t)
    (hm : ∀ j, ContinuousOn (m j) (Icc 0 1))
    (hend : ∀ x : Fin nE × Bool, m x.1 (endTime x.2) = 0 ∧
      ((endFrame e x).proj.1 ∉ A → w x.1 (endTime x.2) = 1)) :
    IsCutDrawing A n c fun j => Skein.reframe (e j) (w j) (m j) := by
  have hvel : ∀ x : Fin nE × Bool, @Eq (E × ℝ)
      (endVelocity (fun j => Skein.reframe (e j) (w j) (m j)) x) (endVelocity e x) :=
    fun x => curveVelocity_reframe (endTime_mem_Icc x.2)
  have hfr : ∀ x : Fin nE × Bool, @Eq (E × ℝ)
      (endFraming (fun j => Skein.reframe (e j) (w j) (m j)) x)
      (w x.1 (endTime x.2) • (show E × ℝ from endFraming e x)) := by
    intro x
    show w x.1 (endTime x.2) • ((show E × ℝ from endFraming e x) +
      m x.1 (endTime x.2) • (show E × ℝ from endVelocity e x)) = _
    rw [(hend x).1, zero_smul, add_zero]
  have hkeep : ∀ x : Fin nE × Bool, (endFrame e x).proj.1 ∉ A →
      endFrame (fun j => Skein.reframe (e j) (w j) (m j)) x = endFrame e x := fun x hx =>
    tangentBundle_ext rfl (by
      refine (hfr x).trans ?_
      rw [(hend x).2 hx, one_smul]
      rfl)
  refine ⟨hD.circle, fun j => ⟨(hD.edge j).1.reframe (hw j) (hw0 j) (hm j), (hD.edge j).2⟩,
    hD.circle_inj, hD.circle_edge, hD.edge_inj, fun x hx => ?_, hD.heights_boundary,
    hD.heights_cut, fun x hi hA => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hD.vertical x hx
    refine ⟨w x.1 (endTime x.2) * r, mul_pos (hw0 _ _ (endTime_mem_Icc x.2)) hr, ?_⟩
    rw [hfr x, hr']
    exact Prod.ext (smul_zero _) rfl
  · obtain ⟨hcard, hv⟩ := hD.vertex x hi hA
    refine ⟨hcard, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv y hy
    have hy' : (endFrame e y).proj.1 ∉ A := by
      rw [show (endFrame e y).proj = (endFrame e x).proj from hy]
      exact hA
    refine ⟨h1, (hkeep y hy').trans (h2.trans (hkeep x hA).symm), h3.imp_right fun h a r ha => ?_⟩
    rw [hvel y, hvel x, hfr x, (hend x).2 hA, one_smul]
    exact h a r ha
  · obtain ⟨y, hne, hz, ⟨a, ha, hay⟩, hU⟩ := hD.partner x hx
    exact ⟨y, hne, hz, ⟨a, ha, by rw [hvel y, hvel x]; exact hay⟩, hU⟩

omit [IsManifold I ∞ S] in
/-- The oriented framed points of a reframed drawing. -/
theorem webFrames_reframe {w m : Fin nE → ℝ → ℝ} (hw0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w j t) :
    webFrames c (fun j => Skein.reframe (e j) (w j) (m j)) = webFrames c e := by
  rw [webFrames, webFrames]
  exact congrArg _ (iUnion_congr fun j => framedPoints_reframe (hw0 j))

/-- A point of a cut drawing which is a point near the end `x` over `A` is a point near `x`, or
the end of the partner `y`. -/
theorem IsCutDrawing.eq_or_eq_endTime (hD : IsCutDrawing A n c e) {x y : Fin nE × Bool}
    (hne : x ≠ y) (hxy : (endFrame e x).proj = (endFrame e y).proj)
    (hA : (endFrame e x).proj.1 ∈ A) {j : Fin nE} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hnear : t' ≠ endTime (!x.2))
    (h : (e j t).proj = (e x.1 t').proj) :
    (j = x.1 ∧ t = t') ∨ (t' = endTime x.2 ∧ j = y.1 ∧ t = endTime y.2) := by
  rcases hD.edge_inj j x.1 t ht t' ht' h with heq | ⟨h0, h0', -⟩
  · exact .inl heq
  · have hx : t' = endTime x.2 := by
      cases hb : x.2 <;> rw [hb] at hnear <;> rcases h0' with rfl | rfl <;>
        simp [endTime] at hnear ⊢
    subst hx
    obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases h0 with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨z, hzx, hz, -⟩ := hD.partner x hA
    obtain rfl : y = z := ((hz y).1 hxy.symm).resolve_left hne.symm
    rcases (hz (j, b)).1 h with h1 | h1
    · exact .inl ⟨congrArg Prod.fst h1, by rw [← h1]⟩
    · exact .inr ⟨rfl, congrArg Prod.fst h1, by rw [← h1]⟩

end Thick

end Skein
