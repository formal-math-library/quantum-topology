/-
Spin bordisms with the marks of one end changed, and the spin flip.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Bordism.SpinBordism.Sanity

/-!
# The spin flip

Exchanging the two sheets over all frames of one end of a spin bordism gives another spin bordism
between the same spin surfaces.  On a product cylinder this is the spin flip, the nontrivial
automorphism of a spin surface that is the identity on points.
-/

open scoped Manifold ContDiff
open Module Set Manifold Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

variable {M N P : ClosedOrientedManifold 2}

/-- The frames of the incoming end of a bordism. -/
def inFrames (W : BordismB M N) : Set (Manifold.OrientedFrameBundle W.orientation) :=
  {a | ∃ p, W.IsEndFrame W.inCollar 1 p a}

/-- The frames of the outgoing end of a bordism. -/
def outFrames (W : BordismB M N) : Set (Manifold.OrientedFrameBundle W.orientation) :=
  {a | ∃ p, W.IsEndFrame W.outCollar (-1) p a}

/-- No frame belongs to both ends. -/
theorem disjoint_inFrames_outFrames (W : BordismB M N) : Disjoint W.inFrames W.outFrames := by
  refine Set.disjoint_left.2 ?_
  rintro a ⟨p, hp⟩ ⟨p', hp'⟩
  exact Set.disjoint_left.1 W.disjoint_range ⟨_, hp.1.symm⟩ ⟨_, hp'.1.symm⟩

/-- Marks changed by one sign on the frames of an end leave the restriction to the end. -/
theorem IsSpinRestriction.gauge {W : BordismB M N}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {q : RigidSpinStructure W.orientation} {σ : RigidSpinStructure P.orientation}
    (h : W.IsSpinRestriction c s q σ) {u : Manifold.OrientedFrameBundle W.orientation → ℤˣ} (e : ℤˣ)
    (hu : ∀ p a, W.IsEndFrame c s p a → u a = e) : W.IsSpinRestriction c s (q.gauge u) σ := by
  intro p₁ p₂ γ
  obtain ⟨a, b, γ', hγ', hv⟩ := h p₁ p₂ γ
  refine ⟨a, b, γ', hγ', ?_⟩
  have ha : u a = e := hu p₁ a (by simpa using hγ' 0)
  have hb : u b = e := hu p₂ b (by simpa using hγ' 1)
  show (u a)⁻¹ * q.toFun γ' * u b = _
  rw [ha, hb, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul, hv]

/-- The sign that is `-1` on a set of frames and `1` elsewhere. -/
def signOn {X : Type*} (A : Set X) (a : X) : ℤˣ :=
  haveI := Classical.dec (a ∈ A)
  if a ∈ A then -1 else 1

theorem signOn_of_mem {X : Type*} {A : Set X} {a : X} (h : a ∈ A) : signOn A a = -1 :=
  if_pos h

theorem signOn_of_notMem {X : Type*} {A : Set X} {a : X} (h : a ∉ A) : signOn A a = 1 :=
  if_neg h

namespace ExtendedSpinBordism

variable {S T U : ExtendedSpinSurface}

/-- A spin bordism is its bordism, weight and spin structure. -/
theorem mk_congr {B : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface}
    {q q' : RigidSpinStructure B.toBordismB.orientation} (h : q = q') {h₀ h₁ h₀' h₁'} :
    (⟨B, q, h₀, h₁⟩ : ExtendedSpinBordism S T) = ⟨B, q', h₀', h₁'⟩ := by
  subst h
  rfl

/-- The spin bordism with the two sheets over the frames of the incoming end exchanged. -/
def flipIn (W : ExtendedSpinBordism S T) : ExtendedSpinBordism S T where
  toExtendedBordismB := W.toExtendedBordismB
  spin := W.spin.gauge (signOn W.toExtendedBordismB.toBordismB.inFrames)
  restricts_in := W.restricts_in.gauge (-1) fun p _ h => signOn_of_mem ⟨p, h⟩
  restricts_out := W.restricts_out.gauge 1 fun p _ h => signOn_of_notMem fun h' =>
    Set.disjoint_left.1 (disjoint_inFrames_outFrames _) h' ⟨p, h⟩

/-- The spin bordism with the two sheets over the frames of the outgoing end exchanged. -/
def flipOut (W : ExtendedSpinBordism S T) : ExtendedSpinBordism S T where
  toExtendedBordismB := W.toExtendedBordismB
  spin := W.spin.gauge (signOn W.toExtendedBordismB.toBordismB.outFrames)
  restricts_in := W.restricts_in.gauge 1 fun p _ h => signOn_of_notMem fun h' =>
    Set.disjoint_left.1 (disjoint_inFrames_outFrames _) ⟨p, h⟩ h'
  restricts_out := W.restricts_out.gauge (-1) fun p _ h => signOn_of_mem ⟨p, h⟩

/-- Every frame of the source gives a frame of the incoming end. -/
theorem exists_isEndFrame_in (W : ExtendedSpinBordism S T)
    (p : Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    ∃ a, W.toExtendedBordismB.toBordismB.IsEndFrame W.toExtendedBordismB.toBordismB.inCollar 1 p
      a := by
  obtain ⟨a, b, γ', h, -⟩ := W.restricts_in p p (Path.refl p)
  exact ⟨_, h 0⟩

/-- Every frame of the target gives a frame of the outgoing end. -/
theorem exists_isEndFrame_out (W : ExtendedSpinBordism S T)
    (p : Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    ∃ a, W.toExtendedBordismB.toBordismB.IsEndFrame W.toExtendedBordismB.toBordismB.outCollar (-1) p
      a := by
  obtain ⟨a, b, γ', h, -⟩ := W.restricts_out p p (Path.refl p)
  exact ⟨_, h 0⟩

/-- The sign on a set of frames after a map of frames. -/
theorem _root_.BordismB.signOn_congr {X Y : Type*} {A : Set X} {B : Set Y} {a : X} {b : Y}
    (h : a ∈ A ↔ b ∈ B) : signOn A a = signOn B b := by
  by_cases ha : a ∈ A
  · rw [signOn_of_mem ha, signOn_of_mem (h.1 ha)]
  · rw [signOn_of_notMem ha, signOn_of_notMem (mt h.2 ha)]

variable {W₁ : ExtendedSpinBordism S T} {W₂ : ExtendedSpinBordism T U}
  {X : ExtendedSpinBordism S U}
  {j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
  {j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}

/-- **Flipping the incoming end of a gluing flips that of the first piece.** -/
theorem IsGluing.flipIn (h : W₁.IsGluing W₂ X j₁ j₂) : W₁.flipIn.IsGluing W₂ X.flipIn j₁ j₂ := by
  have hg := h.1.1
  have hc₁ := hg.contMDiff_left.of_le (m := 1) (by simp)
  have hc₂ := hg.contMDiff_right.of_le (m := 1) (by simp)
  have hin := hg.2.2.2.2.2.2.1
  refine ⟨h.1, ?_, h.2.2.gauge_right hg.preserves_right hc₂ fun a _ => signOn_of_notMem ?_⟩
  · obtain ⟨m, hm, e⟩ := (RigidSpinStructure.isPullback_iff hg.preserves_left hc₁).1 h.2.1
    refine (RigidSpinStructure.isPullback_iff hg.preserves_left hc₁).2 ⟨m, hm, ?_⟩
    show W₁.spin.transport.gauge _ = ((X.spin.transport.gauge _).comap _).gauge _
    rw [e, PathTransport.comap_gauge, PathTransport.gauge_gauge, PathTransport.gauge_gauge]
    refine congrArg _ (funext fun a => (mul_comm _ _).trans (congrArg (· * m a) ?_))
    refine signOn_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, SpinBordismSanity.isEndFrame_push hg.preserves_left hc₁
        (W₁.toExtendedBordismB.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
        hin hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨a₀, h₀⟩ := W₁.exists_isEndFrame_in p
      have h₁ := SpinBordismSanity.isEndFrame_push hg.preserves_left hc₁
        (W₁.toExtendedBordismB.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
        hin h₀
      have he := hg.1.1.isClosedEmbedding hg.2.1.1
      exact ⟨p, (isEmbedding_push hg.preserves_left hc₁ he.isEmbedding).injective (h₁.eq hp) ▸ h₀⟩
  · rintro ⟨p, hp⟩
    obtain ⟨ε, hε, he⟩ := hin
    have hb := hp.1.trans (he (halfLineMk 0, p.1.1) (by simpa [halfLineMk] using hε)).symm
    obtain ⟨y, hy, -⟩ := (hg.2.2.1.2 _ _).1 hb.symm
    exact Set.disjoint_left.1 W₁.toExtendedBordismB.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩

/-- **Flipping the outgoing end of a gluing flips that of the second piece.** -/
theorem IsGluing.flipOut (h : W₁.IsGluing W₂ X j₁ j₂) :
    W₁.IsGluing W₂.flipOut X.flipOut j₁ j₂ := by
  have hg := h.1.1
  have hc₁ := hg.contMDiff_left.of_le (m := 1) (by simp)
  have hc₂ := hg.contMDiff_right.of_le (m := 1) (by simp)
  have hout := hg.2.2.2.2.2.2.2
  refine ⟨h.1, h.2.1.gauge_right hg.preserves_left hc₁ fun a _ => signOn_of_notMem ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨ε, hε, he⟩ := hout
    have hb := hp.1.trans (he (halfLineMk 0, p.1.1) (by simpa [halfLineMk] using hε)).symm
    obtain ⟨y, -, hy⟩ := (hg.2.2.1.2 _ _).1 hb
    exact Set.disjoint_right.1 W₂.toExtendedBordismB.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
  · obtain ⟨m, hm, e⟩ := (RigidSpinStructure.isPullback_iff hg.preserves_right hc₂).1 h.2.2
    refine (RigidSpinStructure.isPullback_iff hg.preserves_right hc₂).2 ⟨m, hm, ?_⟩
    show W₂.spin.transport.gauge _ = ((X.spin.transport.gauge _).comap _).gauge _
    rw [e, PathTransport.comap_gauge, PathTransport.gauge_gauge, PathTransport.gauge_gauge]
    refine congrArg _ (funext fun a => (mul_comm _ _).trans (congrArg (· * m a) ?_))
    refine signOn_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, SpinBordismSanity.isEndFrame_push hg.preserves_right hc₂
        (W₂.toExtendedBordismB.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
        hout hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨a₀, h₀⟩ := W₂.exists_isEndFrame_out p
      have h₁ := SpinBordismSanity.isEndFrame_push hg.preserves_right hc₂
        (W₂.toExtendedBordismB.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
        hout h₀
      have he := hg.1.2.isClosedEmbedding hg.2.1.2
      exact ⟨p, (isEmbedding_push hg.preserves_right hc₂ he.isEmbedding).injective (h₁.eq hp) ▸ h₀⟩

end ExtendedSpinBordism

/-- Marks changed by one sign everywhere are not changed. -/
theorem gauge_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
    (q : RigidSpinStructure o) (e : ℤˣ) (u : Manifold.OrientedFrameBundle o → ℤˣ) :
    q.gauge (fun a => e * u a) = q.gauge u := by
  refine RigidSpinStructure.transport_injective (PathTransport.ext' fun {a b} γ => ?_)
  show (e * u a)⁻¹ * q.transport.toFun γ * (e * u b) = (u a)⁻¹ * q.transport.toFun γ * u b
  rw [mul_inv, mul_comm e (u b), mul_comm e⁻¹, mul_assoc, mul_assoc, ← mul_assoc _ _ e,
    mul_comm e⁻¹, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc]

/-- The restriction of a spin structure of a cylinder to the outgoing end is its pull-back to the
adapted frames at the time one. -/
theorem IsSpinRestriction.comap_timeFrame_one {q : RigidSpinStructure (cylinder M).orientation}
    {σ : RigidSpinStructure M.orientation}
    (h : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ) :
    q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport := by
  refine PathTransport.ext' fun γ => ?_
  obtain ⟨a, b, γ', hγ', hv⟩ := h _ _ γ
  exact (q.transport.toFun_congr _ γ' fun t => (isEndFrame_cylinderFrame_one (γ t)).eq (hγ' t)).trans
    hv

/-- The contraction of the segment to its end. -/
def contractToOne : C(unitInterval × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun z := ⟨1 - z.1 * (1 - z.2), by
    have h1 := z.1.2
    have h2 := z.2.2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  continuous_toFun := by fun_prop

/-- **A spin structure of a cylinder is a product up to marks**: the marks at the outgoing end are
kept. -/
theorem exists_gauge_isProductSpin {q : RigidSpinStructure (cylinder M).orientation}
    {σ : RigidSpinStructure M.orientation}
    (h : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ) :
    ∃ w : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ,
      (∀ p, w (cylinderFrame M (⟨1, by simp⟩, p)) = 1) ∧ IsProductSpin σ (q.gauge w) := by
  let f₀ := (timeFrame M ⟨1, by simp⟩).comp
    (ContinuousMap.snd : C(Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.orientation, _))
  let H : f₀.Homotopy (cylinderFrame M) :=
    { toContinuousMap := (cylinderFrame M).comp
        ((contractToOne.comp (ContinuousMap.fst.prodMk (ContinuousMap.fst.comp ContinuousMap.snd))).prodMk
          (ContinuousMap.snd.comp ContinuousMap.snd))
      map_zero_left := fun z => congrArg (cylinderFrame M) (Prod.ext (Subtype.ext (by
        simp [contractToOne])) rfl)
      map_one_left := fun z => congrArg (cylinderFrame M) (Prod.ext (Subtype.ext (by
        simp [contractToOne])) rfl) }
  let g := fun z => q.transport.toFun (H.evalAt z)
  have hq : q.transport.comap (cylinderFrame M) = (σ.transport.comap ContinuousMap.snd).gauge g := by
    rw [q.transport.comap_eq_gauge_of_homotopy H, PathTransport.comap_comp, h.comap_timeFrame_one]
  let w := Function.extend (cylinderFrame M) g fun _ => 1
  have hw : ∀ z, w (cylinderFrame M z) = g z := fun z =>
    (cylinderFrame_injective M).extend_apply g _ z
  refine ⟨w, fun p => (hw _).trans ?_, ?_⟩
  · refine (q.transport.toFun_congr _ (Path.refl (cylinderFrame M (⟨1, by simp⟩, p))) fun s => ?_).trans
      (q.map_refl _)
    show cylinderFrame M (contractToOne (s, ⟨1, by simp⟩), p) = cylinderFrame M (⟨1, by simp⟩, p)
    exact congrArg _ (Prod.ext (Subtype.ext (by simp [contractToOne])) rfl)
  · intro a b γ' p₁ p₂ γ hA
    let θ : Path (cylinderDiffeomorph M a.1.1).1 (cylinderDiffeomorph M b.1.1).1 :=
      (γ'.map (f := fun c => (cylinderDiffeomorph M c.1.1).1) (continuous_fst.comp
        ((cylinderDiffeomorph M).continuous.comp (continuous_fst.comp continuous_subtype_val))))
    have he : ∀ t, γ' t = cylinderFrame M ((θ.prod γ) t) := fun t => eq_cylinderFrame (hA t)
    have ea : a = cylinderFrame M ((cylinderDiffeomorph M a.1.1).1, p₁) := by simpa using he 0
    have eb : b = cylinderFrame M ((cylinderDiffeomorph M b.1.1).1, p₂) := by simpa using he 1
    have ha : w a = g ((cylinderDiffeomorph M a.1.1).1, p₁) := (congrArg w ea).trans (hw _)
    have hb : w b = g ((cylinderDiffeomorph M b.1.1).1, p₂) := (congrArg w eb).trans (hw _)
    have hv : q.toFun γ' = (g ((cylinderDiffeomorph M a.1.1).1, p₁))⁻¹ * σ.toFun γ *
        g ((cylinderDiffeomorph M b.1.1).1, p₂) :=
      (q.transport.toFun_congr γ' ((θ.prod γ).map (cylinderFrame M).continuous) he).trans
        (congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun (θ.prod γ)) hq)
    show (w a)⁻¹ * q.toFun γ' * w b = σ.toFun γ
    rw [ha, hb, hv, Int.units_inv_eq_self, mul_assoc, mul_assoc, Int.units_mul_self, mul_one,
      ← mul_assoc, Int.units_mul_self, one_mul]

/-- Two spin structures of a cylinder with one restriction to the outgoing end differ by marks away
from this end. -/
theorem exists_gauge_of_outCollar {q q' : RigidSpinStructure (cylinder M).orientation}
    {σ : RigidSpinStructure M.orientation}
    (h : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ)
    (h' : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q' σ) :
    ∃ u : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ,
      (∀ p, u (cylinderFrame M (⟨1, by simp⟩, p)) = 1) ∧ q' = q.gauge u := by
  obtain ⟨w, hw, hq⟩ := exists_gauge_isProductSpin h
  obtain ⟨w', hw', hq'⟩ := exists_gauge_isProductSpin h'
  obtain ⟨v, hv, e⟩ := hq.exists_gauge two_pos hq'
  refine ⟨fun a => w a * v a * w' a, fun p => by simp only [hw, hv, hw', one_mul],
    RigidSpinStructure.transport_injective ?_⟩
  have e' := congrArg (fun τ => PathTransport.gauge τ w') e
  simp only [RigidSpinStructure.transport_gauge, PathTransport.gauge_gauge, Int.units_mul_self] at e'
  exact (PathTransport.gauge_one _).symm.trans e'

/-- Marks between two spin structures with one restriction to a connected end are one sign on its
frames. -/
theorem IsSpinRestriction.exists_sign [ConnectedSpace P.carrier] {W : BordismB M N}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {q : RigidSpinStructure W.orientation} {σ : RigidSpinStructure P.orientation}
    {u : Manifold.OrientedFrameBundle W.orientation → ℤˣ}
    (h : W.IsSpinRestriction c s q σ) (h' : W.IsSpinRestriction c s (q.gauge u) σ) :
    ∃ e : ℤˣ, ∀ p a, W.IsEndFrame c s p a → u a = e := by
  by_cases hn : ∃ (p₀ : _) (a₀ : _), W.IsEndFrame c s p₀ a₀
  · obtain ⟨p₀, a₀, h₀⟩ := hn
    refine ⟨u a₀, fun p a ha => ?_⟩
    obtain ⟨γ⟩ := OrientedFrameBundle.joined p₀ p
    obtain ⟨b₀, b, δ, hδ, hv⟩ := h p₀ p γ
    obtain ⟨b₀', b', δ', hδ', hv'⟩ := h' p₀ p γ
    have e₀ : b₀ = a₀ := IsEndFrame.eq (by simpa using hδ 0) h₀
    have e₀' : b₀' = a₀ := IsEndFrame.eq (by simpa using hδ' 0) h₀
    have e₁ : b = a := IsEndFrame.eq (by simpa using hδ 1) ha
    have e₁' : b' = a := IsEndFrame.eq (by simpa using hδ' 1) ha
    subst e₀ e₁ e₀' e₁'
    have hd : q.toFun δ' = q.toFun δ := q.transport.toFun_congr δ' δ fun t => (hδ' t).eq (hδ t)
    have e := hv'.trans hv.symm
    change (u b₀')⁻¹ * q.toFun δ' * u b' = _ at e
    rw [hd, mul_comm, ← mul_assoc, mul_eq_right, mul_inv_eq_one] at e
    exact e
  · exact ⟨1, fun p a ha => (hn ⟨p, a, ha⟩).elim⟩

/-- **Two spin structures on a mapping cylinder over a connected surface, with the same restrictions
to both ends, differ by one sign on the incoming end.** -/
theorem exists_sign_of_relabelIn [ConnectedSpace N.carrier]
    (f : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hf : N.orientation.Preserves M.orientation f)
    {q q' : RigidSpinStructure ((cylinder M).relabelIn f hf).orientation}
    {σ : RigidSpinStructure M.orientation} {τ : RigidSpinStructure N.orientation}
    (h₀ : ((cylinder M).relabelIn f hf).IsSpinRestriction ((cylinder M).relabelIn f hf).inCollar 1
      q τ)
    (h₁ : ((cylinder M).relabelIn f hf).IsSpinRestriction ((cylinder M).relabelIn f hf).outCollar
      (-1) q σ)
    (h₀' : ((cylinder M).relabelIn f hf).IsSpinRestriction ((cylinder M).relabelIn f hf).inCollar 1
      q' τ)
    (h₁' : ((cylinder M).relabelIn f hf).IsSpinRestriction ((cylinder M).relabelIn f hf).outCollar
      (-1) q' σ) :
    ∃ (e : ℤˣ) (u : _ → ℤˣ), q' = q.gauge u ∧
      (∀ a ∈ ((cylinder M).relabelIn f hf).inFrames, u a = e) ∧
        ∀ a ∈ ((cylinder M).relabelIn f hf).outFrames, u a = 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_gauge_of_outCollar h₁ h₁'
  obtain ⟨e, he⟩ := h₀.exists_sign h₀'
  exact ⟨e, u, rfl, fun a ⟨p, hp⟩ => he p a hp, fun a ⟨p, hp⟩ =>
    (congrArg u (IsEndFrame.eq hp (isEndFrame_cylinderFrame_one p))).trans (hu p)⟩

namespace SpinFunctor

variable (F : SpinFunctor) {S T : ExtendedSpinSurface}

/-- Marks changed by one sign on all frames of the ends leave the map of a spin bordism. -/
theorem map_gauge (W : ExtendedSpinBordism S T) {u : Manifold.OrientedFrameBundle
      W.toExtendedBordismB.toBordismB.orientation → ℤˣ} (e : ℤˣ)
    (hu : ∀ a ∈ W.toExtendedBordismB.toBordismB.endFrames, u a = e) (h₀ h₁) :
    F.map ⟨W.toExtendedBordismB, W.spin.gauge u, h₀, h₁⟩ = F.map W := by
  refine F.map_congr _ _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl
    (RigidSpinStructure.isPullback_id_iff.2
      ⟨fun a => e * u a, fun a ha => (congrArg (e * ·) (hu a ha)).trans (Int.units_mul_self e),
        (gauge_const_mul _ e u).symm⟩)

/-- The two ends of a spin bordism may be flipped alike. -/
theorem map_flipIn (W : ExtendedSpinBordism S T) : F.map W.flipIn = F.map W.flipOut := by
  let B := W.toExtendedBordismB.toBordismB
  let u := fun a => signOn B.outFrames a * signOn B.inFrames a
  have hs : W.flipOut.spin.gauge u = W.flipIn.spin := by
    refine RigidSpinStructure.transport_injective ?_
    show (W.spin.transport.gauge _).gauge _ = W.spin.transport.gauge _
    rw [PathTransport.gauge_gauge]
    refine congrArg _ (funext fun a => ?_)
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  have hu : ∀ a ∈ B.endFrames, u a = -1 := by
    rintro a (⟨p, h⟩ | ⟨p, h⟩)
    · have h' : a ∈ B.inFrames := ⟨p, h⟩
      show signOn B.outFrames a * signOn B.inFrames a = -1
      rw [signOn_of_mem h', signOn_of_notMem (Set.disjoint_left.1 (disjoint_inFrames_outFrames _) h'),
        one_mul]
    · have h' : a ∈ B.outFrames := ⟨p, h⟩
      show signOn B.outFrames a * signOn B.inFrames a = -1
      rw [signOn_of_mem h', signOn_of_notMem (Set.disjoint_right.1 (disjoint_inFrames_outFrames _) h'),
        mul_one]
  exact (congrArg F.map (ExtendedSpinBordism.mk_congr hs.symm)).trans (F.map_gauge W.flipOut (-1) hu
    (hs ▸ W.flipIn.restricts_in) (hs ▸ W.flipIn.restricts_out))

/-- Every product cylinder gives the identity. -/
theorem map_eq_id_of_isCylinder {C : ExtendedSpinBordism S S} (hC : C.IsCylinder) :
    F.map C = LinearMap.id := by
  obtain ⟨C', hC', h⟩ := F.map_cylinder S
  rw [← h]
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hC
  obtain ⟨q', h₀', h₁', hq', rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hC'
  exact F.map_congr _ _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl
    (SpinBordismSanity.isPullback_id_of_isProductSpin hq' hq)

/-- Flipping an end is composing with the flipped cylinder of the source. -/
theorem map_flipIn_eq_comp {C : ExtendedSpinBordism S S} (hC : C.IsCylinder)
    (W : ExtendedSpinBordism S T) : F.map W.flipIn = F.map W ∘ₗ F.map C.flipIn := by
  obtain ⟨X, j₁, j₂, h⟩ := SpinBordismSanity.exists_isGluing_extended C W
  rw [← F.map_gluing _ _ _ _ _ h.flipIn, F.map_flipIn X, F.map_gluing _ _ _ _ _ h.flipOut,
    F.map_eq_id_of_isCylinder hC, LinearMap.comp_id, F.map_flipIn]

/-- Flipping an end is composing with the flipped cylinder of the target. -/
theorem map_flipIn_eq_comp' {C : ExtendedSpinBordism T T} (hC : C.IsCylinder)
    (W : ExtendedSpinBordism S T) : F.map W.flipIn = F.map C.flipIn ∘ₗ F.map W := by
  obtain ⟨X, j₁, j₂, h⟩ := SpinBordismSanity.exists_isGluing_extended W C
  rw [F.map_flipIn C, ← F.map_gluing _ _ _ _ _ h.flipOut, ← F.map_flipIn X,
    F.map_gluing _ _ _ _ _ h.flipIn, F.map_eq_id_of_isCylinder hC, LinearMap.id_comp]

/-- The spin flip is an involution. -/
theorem map_flipIn_comp_self {C : ExtendedSpinBordism S S} (hC : C.IsCylinder) :
    F.map C.flipIn ∘ₗ F.map C.flipIn = LinearMap.id := by
  rw [← F.map_flipIn_eq_comp hC, ← F.map_eq_id_of_isCylinder hC]
  refine congrArg F.map (ExtendedSpinBordism.mk_congr (RigidSpinStructure.transport_injective ?_))
  exact (PathTransport.gauge_gauge _ _ _).trans
    ((congrArg _ (funext fun a => Int.units_mul_self _)).trans (PathTransport.gauge_one _))

/-- The spin structure of a spin bordism can be carried to every bordism of its class. -/
theorem exists_map_eq_of_mk_eq (W : ExtendedSpinBordism S T)
    {B : BordismB S.toExtendedSurface.surface T.toExtendedSurface.surface}
    (h : Hom.mk W.toExtendedBordismB.toBordismB = Hom.mk B) :
    ∃ q h₀ h₁, F.map (⟨⟨B, W.toExtendedBordismB.weight⟩, q, h₀, h₁⟩ : ExtendedSpinBordism S T) =
      F.map W := by
  obtain ⟨ψ, hψ, hi, ho⟩ := Hom.mk_eq_mk_iff.1 h
  let A := W.toExtendedBordismB.toBordismB
  have hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 ψ.symm := ψ.symm.contMDiff.of_le (by simp)
  have hs : B.orientation.Preserves A.orientation ψ.symm :=
    hψ.of_inverse ψ.apply_symm_apply (ψ.mdifferentiable (by simp)) (ψ.symm.mdifferentiable (by simp))
  let q := RigidSpinStructure.comap hs hd W.spin
  have e : RigidSpinStructure.comap hψ hc q = W.spin := by
    refine RigidSpinStructure.transport_injective ?_
    show (W.spin.transport.comap (push hs hd)).comap (push hψ hc) = W.spin.transport
    have hi : (push hs hd).comp (push hψ hc) = ContinuousMap.id _ := ContinuousMap.ext fun p => by
      have hid : (ψ.symm : B.carrier → A.carrier) ∘ ψ = id := funext ψ.symm_apply_apply
      refine (push_push hψ hs (hid ▸ Manifold.Orientation.Preserves.id _) hc hd p).trans
        ((isImageFrame_push _ _ p).eq ⟨(ψ.symm_apply_apply _).symm, fun i => ?_⟩)
      rw [hid, tangentMap_id]
      rfl
    rw [← PathTransport.comap_comp, hi]
    rfl
  have aux : ∀ {P : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × P.carrier → A.carrier}
      {c' : EuclideanHalfSpace 1 × P.carrier → B.carrier} {t : ℝ} {τ : RigidSpinStructure P.orientation}
      (_ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
      (_ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε → ψ (c p) = c' p),
      A.IsSpinRestriction c t W.spin τ → B.IsSpinRestriction c' t q τ := by
    intro P c c' t τ hcc hε h p₁ p₂ γ
    obtain ⟨a, b, γ', hγ', hv⟩ := h p₁ p₂ γ
    refine ⟨_, _, γ'.map (push hψ hc).continuous,
      fun u => SpinBordismSanity.isEndFrame_push hψ hc hcc hε (hγ' u), ?_⟩
    exact (congrArg (fun r : RigidSpinStructure A.orientation => r.toFun γ') e).trans hv
  have h₀ := aux (A.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) hi W.restricts_in
  have h₁ := aux (A.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) ho W.restricts_out
  refine ⟨q, h₀, h₁, (F.map_congr W ⟨⟨B, W.toExtendedBordismB.weight⟩, q, h₀, h₁⟩ ψ hψ hi ho rfl
    ?_).symm⟩
  exact (e ▸ RigidSpinStructure.isPullback_comap hψ hc q).mono (Set.subset_univ _)

/-- **Over a connected source, the map of a mapping cylinder is determined up to the spin flip.** -/
theorem map_eq_or_eq_flipIn_comp [ConnectedSpace S.toExtendedSurface.surface.carrier]
    {f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier}
    {hf : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation f}
    {W W' : ExtendedSpinBordism S T}
    (h : Hom.mk W.toExtendedBordismB.toBordismB = Hom.ofDiffeo f hf)
    (h' : Hom.mk W'.toExtendedBordismB.toBordismB = Hom.ofDiffeo f hf)
    (hw : W.toExtendedBordismB.weight = W'.toExtendedBordismB.weight)
    {C : ExtendedSpinBordism T T} (hC : C.IsCylinder) :
    F.map W = F.map W' ∨ F.map W = F.map C.flipIn ∘ₗ F.map W' := by
  have e := Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)
  obtain ⟨q, h₀, h₁, hq⟩ := F.exists_map_eq_of_mk_eq W (h.trans e)
  obtain ⟨q', h₀', h₁', hq'⟩ := F.exists_map_eq_of_mk_eq W' (h'.trans e)
  obtain ⟨s, u, rfl, hin, hout⟩ := exists_sign_of_relabelIn f hf h₀' h₁' h₀ h₁
  rw [← hq, ← hq', ← F.map_flipIn_eq_comp' hC, hw]
  let B := (cylinder T.toExtendedSurface.surface).relabelIn f hf
  let V : ExtendedSpinBordism S T := ⟨⟨B, W'.toExtendedBordismB.weight⟩, q', h₀', h₁'⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl (F.map_gauge V 1 (by rintro a (⟨p, h⟩ | ⟨p, h⟩); exacts [hin a ⟨p, h⟩, hout a ⟨p, h⟩]) h₀ h₁)
  · right
    have hv : V.flipIn.spin.gauge (fun a => signOn B.inFrames a * u a) = q'.gauge u := by
      refine RigidSpinStructure.transport_injective ((PathTransport.gauge_gauge _ _ _).trans
        (congrArg _ (funext fun a => ?_)))
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    have hs : ∀ a, a ∈ B.inFrames ∨ a ∈ B.outFrames → signOn B.inFrames a * u a = 1 := by
      rintro a (h | h)
      · rw [signOn_of_mem h, hin a h, Int.units_mul_self]
      · rw [signOn_of_notMem (Set.disjoint_right.1 (disjoint_inFrames_outFrames _) h), hout a h,
          one_mul]
    exact (congrArg F.map (ExtendedSpinBordism.mk_congr hv.symm)).trans
      (F.map_gauge V.flipIn 1 (fun a h => hs a h) (hv ▸ h₀) (hv ▸ h₁))

/-- A composite of two maps is the map of a spin bordism in the composite class. -/
theorem exists_comp {U : ExtendedSpinSurface} (W₁ : ExtendedSpinBordism S T)
    (W₂ : ExtendedSpinBordism T U) : ∃ X : ExtendedSpinBordism S U,
      Hom.mk X.toExtendedBordismB.toBordismB =
          (Hom.mk W₁.toExtendedBordismB.toBordismB).comp
            (Hom.mk W₂.toExtendedBordismB.toBordismB) ∧
        F.map X = F.map W₂ ∘ₗ F.map W₁ := by
  obtain ⟨X, j₁, j₂, h⟩ := SpinBordismSanity.exists_isGluing_extended W₁ W₂
  exact ⟨X, (Hom.mk_comp_mk_eq_of_isGluing h.1.1).symm, F.map_gluing _ _ _ _ _ h⟩

end SpinFunctor

end BordismB

end
