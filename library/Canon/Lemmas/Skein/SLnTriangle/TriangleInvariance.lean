/-
The image of a web under the band maps is invariant under isotopy.
-/
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnTriangle.DeformationEnds
import Canon.Lemmas.Skein.SLnTriangle.TriangleImage

/-!
# Invariance of the image

A web carried into the half-plane by a band map is banded.  Its image does not depend on the band
height and is the same for isotopic webs.

## Main results

* `Skein.SLnTriangle.IsBandModel.isBanded_pushWeb`.
* `Skein.SLnTriangle.IsBandModel.image_eq_of_bandHeight`: independence of the band height.
* `Skein.SLnTriangle.IsBandModel.image_eq_of_deformation`: invariance under a deformation.
* `Skein.SLnTriangle.IsBandModel.triangleImage_eq_of_isotopic`: invariance under isotopy.

## Main definitions

* `Skein.SLnTriangle.IsBandModel.triangleImage ε T T'`: the image of a web.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}

/-- The leaves of a mapped word. -/
theorem leaves_map {α β : Type*} (f : α → β) : ∀ L : Word α, (L.map f).leaves = L.leaves.map f
  | .unit => rfl
  | .gen _ => rfl
  | .tensor l r => by simp [Word.map, Word.leaves, leaves_map f l, leaves_map f r]

/-- **A family of banded webs keeps the image.** -/
theorem IsTriangleImage.eq_of_family (hn : 2 ≤ n) {nC nE : ℕ}
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hpunct : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
        (endFrame (e u) x).proj.1.1 1 ≠ 0 ∧ (endFrame (e u) x).proj.1.1 1 ≠ -1)
    {P P' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hf : P.frames = webFrames (c 0) (e 0)) (hv : P.vertices = webVertices (e 0))
    (hs : P.states = webStates (e 0) s)
    (hf' : P'.frames = webFrames (c 1) (e 1)) (hv' : P'.vertices = webVertices (e 1))
    (hs' : P'.states = webStates (e 1) s) {X X' : B} (hX : IsTriangleImage ε T T' P X)
    (hX' : IsTriangleImage ε T T' P' X') : X = X' := by
  have hx := continuous_endFrame_family fun j => (he j).1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let K : EuclideanHalfSpace 2 × ℝ → Fin nE × Bool → Prop := fun q x =>
    (endFrame (e 0) x).proj = q ∧ q.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
  classical
  let φ : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ := fun q =>
    if h : ∃ x, K q x then (endFrame (e 1) h.choose).proj else q
  have hbd : ∀ x {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      ((endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
        (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
    fun x u hu => mem_boundary_iff_of_family hn hp hx x hu
  have hφ : ∀ x, (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      φ (endFrame (e 0) x).proj = (endFrame (e 1) x).proj := by
    intro x hb
    have h : ∃ y, K (endFrame (e 0) x).proj y := ⟨x, rfl, hb⟩
    simp only [φ, dif_pos h]
    obtain ⟨h2, -⟩ := h.choose_spec
    rw [(hp 0 h0).2.2.2.2.2.2.1 h.choose x (by rw [h2]; exact hb) hb (by rw [h2]) (by rw [h2])]
  have himg : ∀ (t : Fin nE → Bool → Fin n) k,
      webStates (e 1) t k = φ '' webStates (e 0) t k := by
    intro t k
    ext q
    constructor
    · rintro ⟨hb, x, rfl, hk⟩
      exact ⟨_, ⟨(hbd x h1).1 hb, x, rfl, hk⟩, hφ x ((hbd x h1).1 hb)⟩
    · rintro ⟨_, ⟨hb, x, rfl, hk⟩, rfl⟩
      rw [hφ x hb]
      exact ⟨(hbd x h1).2 hb, x, rfl, hk⟩
  refine hX.congr hX' (fun k => by rw [hs', hs, himg]) (fun A M C hw => ?_)
    fun W W' hWf hWv hW'f hW'v hWs => ?_
  · obtain ⟨hpw, nC', nE', c', e', hp', hf'', hL⟩ := hw.isEndWord
    have hleaf : ∀ q d, (q, d) ∈ (Word.tensor A (.tensor M C)).leaves ↔
        q.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
          ∃ x, (endFrame (e 0) x).proj = q ∧ d = !x.2 := by
      intro q d
      rw [hL q d]
      constructor
      · rintro ⟨hb, y, rfl, rfl⟩
        obtain ⟨x, hx', hd⟩ := exists_endFrame_eq hp' (hp 0 h0) (hf''.symm.trans hf) hb
        exact ⟨hb, x, hx', by rw [hd]⟩
      · rintro ⟨hb, y, rfl, rfl⟩
        obtain ⟨x, hx', hd⟩ := exists_endFrame_eq (hp 0 h0) hp' (hf.symm.trans hf'') hb
        exact ⟨hb, x, hx', by rw [hd]⟩
    have hend : ∀ p ∈ (Word.tensor A (.tensor M C)).leaves, ∃ x,
        (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
          p.1 = (endFrame (e 0) x).proj ∧ φ p.1 = (endFrame (e 1) x).proj := by
      rintro ⟨q, d⟩ h
      obtain ⟨hb, x, rfl, -⟩ := (hleaf q d).1 h
      exact ⟨x, hb, rfl, hφ x hb⟩
    have hsign : ∀ p ∈ (Word.tensor A (.tensor M C)).leaves, ∀ a : ℝ, (a = 0 ∨ a = -1) →
        ((φ p.1).1.1 1 < a ↔ p.1.1.1 1 < a) := by
      intro p hpm a ha
      obtain ⟨x, hb, hp0, hp1⟩ := hend p hpm
      have := neg_iff_of_ne_zero (f := fun u => (endFrame (e u) x).proj.1.1 1 - a)
        (((PiLp.continuous_apply 2 _ (1 : Fin 2)).comp
          (continuous_subtype_val.comp (continuous_fst.comp (hx x)))).sub continuous_const)
        (fun u hu h => ?_) h1
      · rw [hp1, hp0]
        simpa only [sub_neg] using this
      · have := hpunct u hu x ((hbd x hu).2 hb)
        rcases ha with rfl | rfl
        · exact this.1 (by simpa using h)
        · exact this.2 (by linarith [sub_eq_zero.1 h])
    have hmem : ∀ p ∈ A.leaves ++ (M.leaves ++ C.leaves),
        p ∈ (Word.tensor A (.tensor M C)).leaves := fun _ h => h
    have hpos : ∀ p ∈ (Word.tensor A (.tensor M C)).leaves, (φ p.1).1.1 1 ≠ 0 ∧
        (φ p.1).1.1 1 ≠ -1 := by
      intro p hpm
      obtain ⟨x, hb, -, hp1⟩ := hend p hpm
      rw [hp1]
      exact hpunct 1 h1 x ((hbd x h1).2 hb)
    refine ⟨⟨?_, nC, nE, c 1, e 1, hp 1 h1, hf', fun q d => ?_⟩, ?_, ?_, ?_⟩
    · show (Word.map (Prod.map φ id) (.tensor A (.tensor M C))).leaves.Pairwise _
      rw [leaves_map, List.pairwise_map]
      refine hpw.imp_of_mem fun {p q} hp' hq' h => ?_
      obtain ⟨x, hbx, hx0, hx1⟩ := hend p hp'
      obtain ⟨y, hby, hy0, hy1⟩ := hend q hq'
      show (φ p.1).2 < (φ q.1).2
      rw [hx1, hy1, height_lt_of_family hn hp hx isPreconnected_boundary_halfPlane hbx hby h1,
        ← hx0, ← hy0]
      exact h
    · show (q, d) ∈ (Word.map (Prod.map φ id) (.tensor A (.tensor M C))).leaves ↔ _
      rw [leaves_map, List.mem_map]
      constructor
      · rintro ⟨⟨q₀, d₀⟩, hmem', heq⟩
        obtain ⟨hb, x, rfl, rfl⟩ := (hleaf q₀ d₀).1 hmem'
        simp only [Prod.map_apply, Prod.mk.injEq, hφ x hb, id] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨(hbd x h1).2 hb, x, rfl, rfl⟩
      · rintro ⟨hb, x, rfl, rfl⟩
        refine ⟨((endFrame (e 0) x).proj, !x.2), (hleaf _ _).2 ⟨(hbd x h1).1 hb, x, rfl, rfl⟩, ?_⟩
        simp [hφ x ((hbd x h1).1 hb)]
    · rw [leaves_map]
      intro p hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      exact (hsign q (hmem q (List.mem_append_left _ hq)) (-1) (.inr rfl)).2 (hw.first q hq)
    · rw [leaves_map]
      intro p hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      have hm := hmem q (List.mem_append_right _ (List.mem_append_left _ hq))
      exact ⟨lt_of_le_of_ne (not_lt.1 fun h => lt_asymm (hw.middle q hq).1
        ((hsign q hm (-1) (.inr rfl)).1 h)) (hpos q hm).2.symm,
        (hsign q hm 0 (.inl rfl)).2 (hw.middle q hq).2⟩
    · rw [leaves_map]
      intro p hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      have hm := hmem q (List.mem_append_right _ (List.mem_append_right _ hq))
      exact lt_of_le_of_ne (not_lt.1 fun h => lt_asymm (hw.last q hq)
        ((hsign q hm 0 (.inl rfl)).1 h)) (hpos q hm).1.symm
  · obtain ⟨t, ht⟩ := exists_webStates_eq (hp 0 h0) s (hWf.trans hf)
    refine congrArg ε (StatedSLnSkein.mk_eq_of_isotopic (.rel _ _
      ⟨nC, nE, c, e, t, hc, he, hp, hWf.trans hf, hWv.trans hv, ht, hW'f.trans hf',
        hW'v.trans hv', funext fun k => ?_⟩))
    rw [hWs k, ht, himg]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ι : S → EuclideanHalfSpace 2}
  {g g' : S → ℝ}

namespace IsBandModel

/-- **A pushed web is banded.** -/
theorem isBanded_pushWeb (hι : IsBandModel o ι) (hg : IsBandHeight (𝓡∂ 2) ι g)
    (W : FramedWeb (𝓡∂ 2) S n) : IsBanded ((hι.isPushMap hg).pushWeb W) := by
  intro z hz h0
  rw [IsPushMap.pushWeb_carrier] at hz
  obtain ⟨p, -, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := hι.ne_puncture p.1 h0
  refine ⟨h1, h2, ?_⟩
  simp only [bandMap, hg.eq_bandValue p.1 ((hι.boundary_iff p.1).2 h0), add_sub_cancel_right]
  exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan p.2, Real.arctan_lt_pi_div_two p.2⟩

/-- A web of the half-plane with the frames and vertices of a pushed web is a pushed web. -/
theorem exists_pushWeb_eq [T2Space S] {Γ : S × ℝ → EuclideanHalfSpace 2 × ℝ}
    (h : IsPushMap (𝓡∂ 2) (𝓡∂ 2) Γ) (W : FramedWeb (𝓡∂ 2) S n)
    {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hf : P.frames = (h.pushWeb W).frames)
    (hv : P.vertices = (h.pushWeb W).vertices) :
    ∃ W₀ : FramedWeb (𝓡∂ 2) S n,
      W₀.frames = W.frames ∧ W₀.vertices = W.vertices ∧ h.pushWeb W₀ = P := by
  obtain ⟨nC, nE, c, e, s, hp, hWf, hWv, hWs⟩ := W.exists_param
  have hPf : P.frames = webFrames (fun i => IsPushMap.pushCurve (I' := 𝓡∂ 2) Γ (c i))
      (fun j => IsPushMap.pushCurve (I' := 𝓡∂ 2) Γ (e j)) := by
    rw [hf, h.webFrames_push hp, ← hWf]
    rfl
  obtain ⟨t, ht⟩ := exists_webStates_eq (h.isWebParam hp) s hPf
  refine ⟨⟨webFrames c e, webVertices e, webStates e t, nC, nE, c, e, t, hp, rfl, rfl, rfl⟩,
    hWf.symm, hWv.symm, FramedWeb.ext ?_ ?_ ?_⟩
  · rw [hf]
    show tangentPairMap Γ '' webFrames c e = tangentPairMap Γ '' W.frames
    rw [hWf]
  · rw [hv]
    show Γ '' webVertices e = Γ '' W.vertices
    rw [hWv]
  · rw [ht, h.webStates_push]
    rfl

/-- **The image does not depend on the band height.** -/
theorem image_eq_of_bandHeight [T2Space S] (hι : IsBandModel o ι)
    (hg : IsBandHeight (𝓡∂ 2) ι g) (hg' : IsBandHeight (𝓡∂ 2) ι g')
    (W : FramedWeb (𝓡∂ 2) S n) {X X' : B}
    (hX : IsTriangleImage ε T T' ((hι.isPushMap hg).pushWeb W) X)
    (hX' : IsTriangleImage ε T T' ((hι.isPushMap hg').pushWeb W) X') : X = X' := by
  have heq : ∀ p : S × ℝ, p.1 ∈ (𝓡∂ 2).boundary S → bandMap ι g' p = bandMap ι g p := fun p hp => by
    simp only [bandMap, hg.eq_bandValue _ hp, hg'.eq_bandValue _ hp]
  have hst : ∀ (W₀ : FramedWeb (𝓡∂ 2) S n) k, ((hι.isPushMap hg').pushWeb W₀).states k =
      id '' ((hι.isPushMap hg).pushWeb W₀).states k := fun W₀ k => by
    rw [image_id]
    exact image_congr fun p hp => heq p (W₀.states_subset hp).2
  refine hX.congr hX' (φ := id) (hst W) (fun A M C hw => ?_)
    fun P P' hPf hPv hP'f hP'v hPs => ?_
  · obtain ⟨nC, nE, c, e, s, hp, hWf, -, -⟩ := W.exists_param
    have hid : ∀ L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool), L.map (Prod.map id id) = L :=
      fun L => by induction L <;> simp_all [Word.map]
    rw [hid, hid, hid]
    obtain ⟨hpw, nC', nE', c', e', hp', hf', hL⟩ := hw.isEndWord
    have h := (hι.isPushMap hg).isWebParam hp
    have hfr : webFrames c' e' = webFrames
        (fun i => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g) (c i))
        fun j => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g) (e j) := by
      rw [← hf', (hι.isPushMap hg).webFrames_push hp, ← hWf]
      rfl
    refine ⟨⟨hpw, nC, nE, _, _, (hι.isPushMap hg').isWebParam hp, ?_, fun q d => ?_⟩,
      hw.first, hw.middle, hw.last⟩
    · rw [(hι.isPushMap hg').webFrames_push hp, ← hWf]
      rfl
    · rw [hL q d]
      constructor
      · rintro ⟨hb, y, rfl, rfl⟩
        obtain ⟨x, hx', hd⟩ := exists_endFrame_eq hp' h hfr hb
        refine ⟨hb, x, ?_, by rw [hd]⟩
        rw [← hx']
        refine heq _ (((hι.isPushMap hg).boundary_iff _).1 ?_)
        rw [← hx'] at hb
        exact hb
      · rintro ⟨hb, x, rfl, rfl⟩
        have hb' : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S :=
          ((hι.isPushMap hg').boundary_iff _).1 hb
        obtain ⟨y, hy, hd⟩ := exists_endFrame_eq h hp' hfr.symm
          (((hι.isPushMap hg).boundary_iff _).2 hb')
        exact ⟨hb, y, hy.trans (heq _ hb').symm, by rw [hd]⟩
  · obtain ⟨W₀, h₁, h₂, rfl⟩ := exists_pushWeb_eq (hι.isPushMap hg) W hPf hPv
    have : P' = (hι.isPushMap hg').pushWeb W₀ := by
      refine FramedWeb.ext ?_ ?_ (funext fun k => ?_)
      · rw [hP'f]
        show tangentPairMap _ '' W.frames = tangentPairMap _ '' W₀.frames
        rw [h₁]
      · rw [hP'v]
        show _ '' W.vertices = _ '' W₀.vertices
        rw [h₂]
      · rw [hPs k, hst]
    rw [this, StatedSLnSkein.mk_eq_of_isotopic (hι.isotopic_pushWeb hg hg' W₀)]

/-- **A deformation keeps the image.** -/
theorem image_eq_of_deformation (hn : 2 ≤ n) (hι : IsBandModel o ι)
    (hg : IsBandHeight (𝓡∂ 2) ι g) {W W' : FramedWeb (𝓡∂ 2) S n} (hW : W.Deformation W')
    {X X' : B} (hX : IsTriangleImage ε T T' ((hι.isPushMap hg).pushWeb W) X)
    (hX' : IsTriangleImage ε T T' ((hι.isPushMap hg).pushWeb W') X') : X = X' := by
  obtain ⟨nC, nE, c, e, st, hc, he, hce, hf, hv, hs, hf', hv', hs'⟩ := hW
  have h := hι.isPushMap hg
  have hT := h.contMDiff.continuous_tangentMap (by simp)
  refine hX.eq_of_family hn
    (c := fun u i => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g) (c u i))
    (e := fun u j => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι g) (e u j)) (s := st)
    (fun i => ⟨h.contMDiff.comp (hc i).1, hT.comp (hc i).2⟩)
    (fun j => ⟨h.contMDiff.comp_contMDiffOn (he j).1, hT.comp_continuousOn (he j).2⟩)
    (fun u hu => h.isWebParam (hce u hu)) (fun u _ x hb => ?_) ?_ ?_ ?_ ?_ ?_ ?_ hX'
  · exact hι.ne_puncture _ ((mem_boundary_iff _).1 hb)
  · rw [h.webFrames_push (hce 0 (left_mem_Icc.2 zero_le_one)), ← hf]; rfl
  · rw [h.webVertices_push, ← hv]; rfl
  · rw [h.webStates_push, ← hs]; rfl
  · rw [h.webFrames_push (hce 1 (right_mem_Icc.2 zero_le_one)), ← hf']; rfl
  · rw [h.webVertices_push, ← hv']; rfl
  · rw [h.webStates_push, ← hs']; rfl

variable (ε T T') in
/-- The image of a web: that of its push along the band map of the angle. -/
def triangleImage (hι : IsBandModel o ι) (W : FramedWeb (𝓡∂ 2) S n) : B :=
  Classical.epsilon (IsTriangleImage ε T T' ((hι.isPushMap hι.isBandHeight_bandAngle).pushWeb W))

/-- **Every band height gives the image.** -/
theorem isTriangleImage_triangleImage [T2Space S] (hι : IsBandModel o ι) (hε : IsEvaluation ε)
    (hg : IsBandHeight (𝓡∂ 2) ι g) (W : FramedWeb (𝓡∂ 2) S n) :
    IsTriangleImage ε T T' ((hι.isPushMap hg).pushWeb W) (hι.triangleImage ε T T' W) := by
  obtain ⟨X, hX⟩ := exists_isTriangleImage (T := T) (T' := T') hε (hι.isBanded_pushWeb hg W)
  rwa [triangleImage, hι.image_eq_of_bandHeight hι.isBandHeight_bandAngle hg W
    (Classical.epsilon_spec
      (exists_isTriangleImage hε (hι.isBanded_pushWeb hι.isBandHeight_bandAngle W))) hX]

/-- The image of a web from a band height. -/
theorem triangleImage_eq [T2Space S] (hι : IsBandModel o ι) (hε : IsEvaluation ε)
    (hg : IsBandHeight (𝓡∂ 2) ι g) (W : FramedWeb (𝓡∂ 2) S n) {X : B}
    (hX : IsTriangleImage ε T T' ((hι.isPushMap hg).pushWeb W) X) :
    hι.triangleImage ε T T' W = X :=
  (hι.isTriangleImage_triangleImage hε hg W).unique hX

/-- **Isotopic webs have the same image.** -/
theorem triangleImage_eq_of_isotopic [T2Space S] (hn : 2 ≤ n) (hι : IsBandModel o ι)
    (hε : IsEvaluation ε) {W W' : FramedWeb (𝓡∂ 2) S n} (h : W.Isotopic W') :
    hι.triangleImage ε T T' W = hι.triangleImage ε T T' W' := by
  induction h with
  | rel _ _ h =>
    exact hι.image_eq_of_deformation (ε := ε) (T := T) (T' := T') hn hι.isBandHeight_bandAngle h
      (hι.isTriangleImage_triangleImage hε hι.isBandHeight_bandAngle _)
      (hι.isTriangleImage_triangleImage hε hι.isBandHeight_bandAngle _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end IsBandModel

end Skein.SLnTriangle
