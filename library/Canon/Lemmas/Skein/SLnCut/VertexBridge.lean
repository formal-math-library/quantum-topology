import Canon.Lemmas.Skein.SLnCut.BoxTurning
import Canon.Lemmas.Skein.SLnCut.VertexBox
import Canon.Lemmas.Skein.SLnCut.VertexFrames
import Canon.Lemmas.Skein.SLnCut.VertexSplice

/-!
# The sums of the two standard positions of a vertex

Let the vertex of a web in a window be put into the two standard positions in a box at a clear
level.  One angle of turning serves both webs and leaves the box alone, so after pushing and
turning the two webs are a vertex pair and have the same sum over lifts.

## Main results

* `Skein.SLnCut.IsVertexGerms.hasSweepSum_eq_of_isVertexModels`: their sums are equal.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle WebPicture

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S}
  {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {p : S × ℝ} {b : Bool}
  {J : Fin n → Fin nE} {ρ R d μ : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ}
  {γ φ Φ Tp Tm : Fin n → ℝ → Coords} {B : Set Coords} {z : Coords} {k : Fin n → ℝ}

/-- **The two standard positions of a vertex have one sum.** -/
theorem IsVertexGerms.hasSweepSum_eq_of_isVertexModels (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hF : IsVertexGerms ψ U Kc c e p b J ρ R N a γ φ B) (hp : IsWebParam n c e)
    (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
    (hclear : IsClearLevel ψ U c e N a z d 0)
    (hiff : ∀ q ∈ Kc, (wallPush ψ χ a q).1 ∈ A ↔ ∃ r ∈ U, ψ r = q ∧ r 0 + a.1 = 0)
    (hd : ∃ Ψ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Ψ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Ψ x = x)
    (hj : IsCutMap pr A) (ho : o₀.Preserves o pr) (hn : 0 < n)
    (hS : IsVertexModels ρ μ z k Φ Tp Tm) (hd8 : 8 * μ < d)
    (hTp : IsVertexData γ φ ρ R B z d (0, Tp, Φ)) (hTm : IsVertexData γ φ ρ R B z d (0, Tm, Φ))
    (hcube : ∀ m ∈ foldCube, foldBox z μ μ μ m ∈ B)
    {Rg : Type*} [CommRing Rg] (v : Rgˣ) {s : Fin nE → Bool → Fin n}
    {W W' : FramedWeb (𝓡∂ 2) S n} (hW : HasVertexDrawing ψ c e p b J R a (0, Tp, Φ) s W)
    (hW' : HasVertexDrawing ψ c e p b J R a (0, Tm, Φ) s W') {m m' : StatedSLnSkein n o₀ Rg v}
    (hm : HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W m)
    (hm' : HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W' m') : m = m' := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set i₀ : Fin n := ⟨0, hn⟩
  have hj₀ : (endFrame e (J i₀, b)).proj = p := (hF.ends _).2 ⟨i₀, rfl⟩
  have hψ := hw.isWallChart
  have hFc := hψ.isFibreChart
  have hz := hS.level
  have hμ := hS.width_pos
  have hd0 : 0 < d := by linarith
  have hρ : ρ ≤ 1 := by linarith [hF.window.lt_half]
  obtain ⟨Ψ, hΨ, hΨb⟩ := hd
  set P := wallPush ψ χ a with hP
  have hPinj : Function.Injective P := hΨ ▸ Ψ.injective
  have hPψ : ∀ q ∈ U, P (ψ q) = ψ (pushCoords a q) := fun q hq => hw.wallPush_apply a hq
  set Box := foldRegion ψ z μ μ μ with hBox
  set r : ℝ := bif b then -1 else 1 with hr
  set Out := tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P '' outerEndFrames c e p b ρ with hOut
  have hnotBox : ∀ x : S × ℝ, x ∉ N → P x ∉ Box := by
    rintro x hx ⟨_, ⟨m, hmc, rfl⟩, he⟩
    have hB := hF.mem _ (hcube m hmc)
    obtain ⟨q, hqU, hq⟩ := (hF.subset hB).1
    have h1 : P (ψ (pushCoords (-a) (foldBox z μ μ μ m))) = P x := by
      rw [← hq, hPψ q hqU, hFc.injective hq, pushCoords_pushCoords_neg]
      exact he
    exact hx (hPinj h1 ▸ hB)
  have hOutBox : ∀ x ∈ Out, x.1 ∉ Box := by
    rintro _ ⟨x, hx, rfl⟩
    exact hnotBox _ (fst_notMem_of_mem_outerEndFrames hF.window hx)
  set Vout := P '' (webVertices e \ {p}) with hVout
  have hVoutBox : ∀ q ∈ Vout, q ∉ Box := by
    rintro _ ⟨_, ⟨⟨-, w, rfl⟩, hne⟩, rfl⟩
    refine hnotBox _ fun hN => hne ?_
    obtain ⟨h1, h2⟩ := hF.window.only w.1 (endTime w.2) (endTime_mem_Icc w.2) hN
    obtain ⟨j, b'⟩ := w
    obtain rfl : b' = b := eq_of_ne_endTime (by linarith [hF.window.lt_half]) h2
    exact h1
  set ray : (Fin n → ℝ → Coords) → Fin n → ℝ →
      Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) := fun T i u =>
    coordRays ψ (T i u) (r • derivWithin (T i) (Ico 0 ρ) u) (Φ i u) with hray
  -- the pushed web of a standard position
  have hweb : ∀ (T : Fin n → ℝ → Coords) (W₀ : FramedWeb (𝓡∂ 2) S n),
      IsVertexData γ φ ρ R B z d (0, T, Φ) → HasVertexDrawing ψ c e p b J R a (0, T, Φ) s W₀ →
      ∃ (c₁ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (e₁ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (W₁ : FramedWeb (𝓡∂ 2) S n),
        IsWebParam n c₁ e₁ ∧ IsTransversePosition A c₁ e₁ ∧ W₁.frames = webFrames c₁ e₁ ∧
        W₁.vertices = webVertices e₁ ∧ W₁.frames = tangentPairMap P '' W₀.frames ∧
        W₁.vertices = P '' W₀.vertices ∧ (∀ k, W₁.states k = P '' W₀.states k) ∧
        W₁.frames = Out ∪ ⋃ i, ⋃ u ∈ Ico 0 ρ, ray T i u ∧
        W₁.vertices = Vout ∪ {ψ (T i₀ 0)} ∧ (∀ k, W₁.states k = P '' webStates e s k) ∧
        (∀ q ∈ Sigma.fst '' W₁.frames, q.1 ∈ A → q ∈ range ψ) := by
    intro T W₀ hT hW₀
    have hcur := hT.curves
    dsimp only at hcur
    have hG := hF.isVertexPatch hw hcur
    set G := vertexPatch ψ e J b a T Φ
    set e' := spliceEnds e p b R G
    have hgood := hF.isSweepGood hw hp hK hT hclear (x := (0, T, Φ))
      (fun q hq => by simpa using hiff q hq)
    have hpa : IsWebParam n (moved P c) (moved P e') := by
      rw [← hΨ]
      exact hgood.1.tangentMap_diffeomorph Ψ hΨb
    have hTr : IsTransversePosition A (moved P c) (moved P e') := by
      have h := hgood.2.2 _ rfl
      simpa using h
    have hfr : webFrames (moved P c) (moved P e') = tangentPairMap P '' W₀.frames := by
      rw [hW₀.1, ← hΨ]
      exact webFrames_moved hgood.1 Ψ
    have hvx : webVertices (moved P e') = P '' W₀.vertices := by
      rw [hW₀.2.1, ← hΨ]
      exact webVertices_moved Ψ
    have hst : webStates (moved P e') s = fun k => P '' W₀.states k := by
      rw [hW₀.2.2, ← hΨ]
      exact webStates_moved Ψ s
    let W₁ : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, _, _, s, hpa, rfl, rfl, rfl⟩
    -- the curves in the window of the sweep
    have hU : ∀ i, ∀ u ∈ Ico 0 ρ, pushCoords (-a) (T i u) ∈ U := by
      intro i u hu
      by_cases huR : u < R
      · obtain ⟨q, hq, hqs⟩ := (hF.subset (hF.mem _ (hcur.mem i u ⟨hu.1, huR⟩))).1
        rwa [← hFc.injective hqs]
      · obtain ⟨t, ht, rfl⟩ := exists_mem_endTimes b hρ hu
        obtain ⟨q, hq, hqs⟩ := hF.mem_window i t ht
        rw [hF.eq i t ht] at hqs
        rw [(hcur.eq_of_le i _ hu (not_lt.1 huR)).1]
        exact (hFc.injective hqs : q = pushCoords (-a) (γ i (depth b t))) ▸ hq
    have hGJ : ∀ i, G (J i) = fun t => foldPatch ψ a (T i) (Φ i) (depth b t) := fun i =>
      vertexPatch_apply ψ hF.inj b a T Φ i
    have hval : ∀ i, ∀ t ∈ endTimes b ρ,
        tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G (J i) t) =
          coordFrame ψ (T i (depth b t)) (Φ i (depth b t)) := by
      intro i t ht
      rw [hGJ i]
      refine (hw.tangentMap_wallPush_coordFrame a (hU i _ (depth_mem_Ico ht))
        (pushCoords (0, -a.2) (Φ i (depth b t)))).trans (congrArg₂ (coordFrame ψ) ?_ ?_)
      · exact pushCoords_pushCoords_neg a _
      · ext l
        fin_cases l <;> simp [pushCoords]
    refine ⟨_, _, W₁, hpa, hTr, rfl, rfl, hfr, hvx, congrFun hst, ?_, ?_, fun k => ?_, ?_⟩
    · show webFrames (moved P c) (moved P e') = _
      rw [hfr, hW₀.1]
      show tangentPairMap P '' webFrames c e' = _
      rw [hG.webFrames_spliceEnds, image_union]
      refine congrArg (Out ∪ ·) ?_
      have hmd : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P :=
        hΨ ▸ Ψ.mdifferentiable (by simp)
      have hone : ∀ i, tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P ''
          framedPoints (G (J i)) (endTimes b ρ) = ⋃ u ∈ Ico 0 ρ, ray T i u := by
        intro i
        have hfc := hG.isFramedCurve (J i) ((hF.ends _).2 ⟨i, rfl⟩)
        rw [← framedPoints_tangentMap hmd
          (fun t ht => (uniqueDiffOn_endTimes hρ t ht).uniqueMDiffWithinAt)
          fun t ht => (hfc.1 t ht).mdifferentiableWithinAt (by simp),
          ← framedPoints_coordFrame_depth hψ hρ ((hcur.contDiffOn i).differentiableOn (by simp))]
        have hvel : ∀ t ∈ endTimes b ρ, @Eq ModelVec
            (curveVelocity (fun t =>
              tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G (J i) t))
              (endTimes b ρ) t)
            (curveVelocity (fun t => coordFrame ψ (T i (depth b t)) (Φ i (depth b t)))
              (endTimes b ρ) t) := fun t ht =>
          curveVelocity_congr ht fun t ht => congrArg TotalSpace.proj (hval i t ht)
        have hsnd : ∀ t ∈ endTimes b ρ, @Eq ModelVec
            (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G (J i) t)).2
            (coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T i (depth b t)) (Φ i (depth b t))).2 :=
          fun t ht => congrArg
            (fun x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (x.2 : ModelVec)) (hval i t ht)
        ext x
        simp only [framedPoints, mem_ofPred_eq]
        constructor
        · rintro ⟨t, ht, α, β, δ, hα, hβ, rfl⟩
          refine ⟨t, ht, α, β, δ, hα, hβ, tangentPair_ext (congrArg TotalSpace.proj (hval i t ht))
            (congrArg (α • · : ModelVec → ModelVec) (hvel t ht)) ?_⟩
          exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) (hsnd t ht) (hvel t ht)
        · rintro ⟨t, ht, α, β, δ, hα, hβ, rfl⟩
          refine ⟨t, ht, α, β, δ, hα, hβ,
            tangentPair_ext (congrArg TotalSpace.proj (hval i t ht)).symm
            (congrArg (α • · : ModelVec → ModelVec) (hvel t ht).symm) ?_⟩
          exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) (hsnd t ht).symm (hvel t ht).symm
      ext x
      simp only [mem_image, mem_iUnion, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨j, hj', hy⟩, rfl⟩
        obtain ⟨i, rfl⟩ := (hF.ends j).1 hj'
        have h := (hone i).subset (mem_image_of_mem _ hy)
        simp only [mem_iUnion, exists_prop] at h
        exact ⟨i, h⟩
      · rintro ⟨i, hx⟩
        obtain ⟨y, hy, rfl⟩ := (hone i).superset (by simpa using hx)
        exact ⟨y, ⟨J i, (hF.ends _).2 ⟨i, rfl⟩, hy⟩, rfl⟩
    · show webVertices (moved P e') = _
      rw [hvx, hW₀.2.1]
      show P '' webVertices e' = _
      rw [hG.webVertices_spliceEnds hF.window hj₀, image_union, image_singleton]
      refine congrArg (fun q => Vout ∪ {q}) ?_
      show (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G (J i₀) (endTime b))).proj =
        _
      rw [hval i₀ _ hG.endTime_mem_endTimes, depth_endTime]
      rfl
    · show webStates (moved P e') s k = _
      rw [congrFun hst k, hW₀.2.2]
      exact congrArg (fun f => P '' f k) (hG.webStates_spliceEnds hF.window s)
    · intro q hq hqA
      rw [show W₁.frames = tangentPairMap P '' W₀.frames from hfr] at hq
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
      refine hw.wallPush_mem_range a (interior_subset (hgood.2.1 ?_)) hqA
      rw [← hW₀.1]
      exact mem_image_of_mem _ hx
  obtain ⟨cp, ep, Wp, hpp, hTrp, hfp, hvp, hfP, hvP, hsP, hUp, hVp, hSp, -⟩ := hweb Tp W hTp hW
  obtain ⟨cm, em, Wm, hpm, hTrm, hfm, hvm, hfM, hvM, hsM, hUm, hVm, hSm, hran⟩ :=
    hweb Tm W' hTm hW'
  -- the rays in the box
  have hmem : ∀ q, ψ q ∈ Box → ∃ m ∈ foldCube, foldBox z μ μ μ m = q := by
    rintro q ⟨_, ⟨m, hm, rfl⟩, he⟩
    exact ⟨m, hm, hFc.injective he⟩
  have model : ∀ (T M : Fin n → ℝ → Coords) (x₀ : ℝ)
      (F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))),
      -1 ≤ x₀ → (∀ i, Differentiable ℝ (M i)) → (∀ i x, M i x 0 = x) →
      (∀ i x, x₀ ≤ x → (M i x ∈ foldCube ↔ x ≤ 3)) →
      (∀ i, DifferentiableOn ℝ (T i) (Ico 0 ρ)) →
      (∀ i u, 0 ≤ u → k i * u ≤ 4 * μ →
        T i u = foldBox z μ μ μ (M i (k i * u / μ + x₀))) →
      (∀ i, ∀ u ∈ Ico 0 ρ, 4 * μ < k i * u → 3 * μ < T i u 0) →
      F = Out ∪ ⋃ i, ⋃ u ∈ Ico 0 ρ, ray T i u →
      F ∩ pairsOver Box = boxRays ψ z μ μ μ r (Ici x₀) M ∧
        ∀ i, ∀ u ∈ Ico 0 ρ, ψ (T i u) ∉ Box → 3 * μ < T i u 0 := by
    intro T M x₀ F hx₀ hM hM0 hMc hdT hTM hfar hFd
    have hk := hS.speed_pos
    have hxge : ∀ i u, 0 ≤ u → x₀ ≤ k i * u / μ + x₀ := fun i u hu =>
      le_add_of_nonneg_left (div_nonneg (mul_nonneg (hk i).le hu) hμ.le)
    have hin : ∀ i, ∀ u ∈ Ico 0 ρ, ψ (T i u) ∈ Box → k i * u ≤ 4 * μ ∧
        M i (k i * u / μ + x₀) ∈ foldCube := by
      intro i u hu hB
      obtain ⟨m, hm, hme⟩ := hmem _ hB
      have hle : k i * u ≤ 4 * μ := by
        by_contra hgt
        have h1 := hfar i u hu (not_le.1 hgt)
        rw [← hme, (foldBox_apply _ _ _ _ _).1, hz, zero_add] at h1
        linarith [mul_le_mul_of_nonneg_left (le_of_abs_le (hm 0)) hμ.le]
      rw [hTM i u hu.1 hle] at hme
      exact ⟨hle, foldBox_injective hμ.ne' hμ.ne' hμ.ne' hme ▸ hm⟩
    have hlt : ∀ i u, 0 ≤ u → k i * u ≤ 4 * μ → u < ρ := fun i u hu h => (hS.box i u hu h).1
    have hrayeq : ∀ i, ∀ u, 0 ≤ u → k i * u ≤ 4 * μ → ray T i u =
        upRays ψ (foldBox z μ μ μ (M i (k i * u / μ + x₀)))
          (r • foldLin μ μ μ (deriv (M i) (k i * u / μ + x₀))) := by
      intro i u hu hle
      have hc : 0 < 4 * μ / k i := div_pos (by linarith) (hk i)
      have huI : u ∈ Icc 0 (4 * μ / k i) := ⟨hu, by rw [le_div_iff₀ (hk i)]; linarith⟩
      have hsub : Icc 0 (4 * μ / k i) ⊆ Ico 0 ρ := fun w hw' => ⟨hw'.1, hlt i w hw'.1 (by
        have := hw'.2; rw [le_div_iff₀ (hk i)] at this; linarith)⟩
      have hg : HasDerivAt (fun w => z + foldLin μ μ μ (M i (k i * w / μ + x₀)))
          ((k i / μ) • foldLin μ μ μ (deriv (M i) (k i * u / μ + x₀))) u :=
        (((foldLin μ μ μ).hasFDerivAt.comp_hasDerivAt u ((hM i _).hasDerivAt.scomp u
          ((((hasDerivAt_id' u).const_mul (k i)).div_const μ).add_const x₀))).const_add z
          ).congr_deriv (by rw [map_smul, mul_one])
      have hder : derivWithin (T i) (Ico 0 ρ) u =
          (k i / μ) • foldLin μ μ μ (deriv (M i) (k i * u / μ + x₀)) := by
        refine (uniqueDiffOn_Icc hc u huI).eq_deriv _
          ((hdT i u (hsub huI)).hasDerivWithinAt.mono hsub) (hg.hasDerivWithinAt.congr
            (fun w hw' => ?_) ?_)
        · rw [hTM i w hw'.1 (by have := hw'.2; rw [le_div_iff₀ (hk i)] at this; linarith),
            foldBox_eq_add]
        · rw [hTM i u hu hle, foldBox_eq_add]
      show coordRays ψ _ _ _ = _
      rw [hder, (hS.box i u hu hle).2.1, smul_comm, coordRays_smul _ _ _ (div_pos (hk i) hμ),
        coordRays_up hψ, hTM i u hu hle]
    refine ⟨?_, fun i u hu hB => ?_⟩
    · ext y
      simp only [hFd, boxRays, mem_inter_iff, mem_union, mem_iUnion, exists_prop, pairsOver,
        mem_ofPred_eq]
      constructor
      · rintro ⟨hy | ⟨i, u, hu, hy⟩, hyB⟩
        · exact absurd hyB (hOutBox y hy)
        · rw [fst_of_mem_coordRays hy] at hyB
          obtain ⟨hle, hm⟩ := hin i u hu hyB
          exact ⟨i, _, ⟨hxge i u hu.1, hm⟩, hrayeq i u hu.1 hle ▸ hy⟩
      · rintro ⟨i, x, ⟨hx, hxm⟩, hy⟩
        set u := (x - x₀) * μ / k i with hudef
        have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (sub_nonneg.2 hx) hμ.le) (hk i).le
        have hxu : k i * u / μ + x₀ = x := by
          rw [hudef, mul_div_cancel₀ _ (hk i).ne', mul_div_cancel_right₀ _ hμ.ne', sub_add_cancel]
        have hle : k i * u ≤ 4 * μ := by
          rw [hudef, mul_div_cancel₀ _ (hk i).ne']
          have := (hMc i x hx).1 hxm
          nlinarith
        refine ⟨.inr ⟨i, u, ⟨hu0, hlt i u hu0 hle⟩, by rwa [hrayeq i u hu0 hle, hxu]⟩, ?_⟩
        rw [fst_of_mem_upRays hy]
        exact mem_image_of_mem _ (mem_image_of_mem _ hxm)
    · rcases lt_or_ge (4 * μ) (k i * u) with h4 | h4
      · exact hfar i u hu h4
      · rw [hTM i u hu.1 h4] at hB ⊢
        rw [(foldBox_apply _ _ _ _ _).1, hz, zero_add, hM0]
        have h3 : 3 < k i * u / μ + x₀ := not_le.1 fun h => hB
          (mem_image_of_mem _ (mem_image_of_mem _ ((hMc i _ (hxge i u hu.1)).2 h)))
        calc 3 * μ = μ * 3 := mul_comm _ _
          _ < μ * (k i * u / μ + x₀) := mul_lt_mul_of_pos_left h3 hμ
  obtain ⟨hPbox, hPfar⟩ := model Tp vertexFront 1 _ (by norm_num)
    (fun i => (contDiff_vertexFront i).differentiable (by simp)) (fun i x => rfl)
    (fun i x hx => vertexFront_mem_foldCube_iff i hx)
    (fun i => (hTp.curves.contDiffOn i).differentiableOn (by simp))
    (fun i u hu h => (hS.box i u hu h).2.2.2) (fun i u hu h => (hS.far i u hu h).2) hUp
  obtain ⟨hMbox, hMfar⟩ := model Tm vertexBehind (-1) _ le_rfl
    (fun i => (contDiff_vertexBehind i).differentiable (by simp)) (fun i x => rfl)
    (fun i x hx => vertexBehind_mem_foldCube_iff i hx)
    (fun i => (hTm.curves.contDiffOn i).differentiableOn (by simp))
    (fun i u hu h => by rw [← sub_eq_add_neg]; exact (hS.box i u hu h).2.2.1)
    (fun i u hu h => (hS.far i u hu h).1) hUm
  -- outside the box the webs are equal
  have halong : ∀ T T' : Fin n → ℝ → Coords, RunsAlong ρ μ Φ T T' →
      ∀ i, ∀ u ∈ Ico 0 ρ, 3 * μ < T i u 0 → ∀ y ∈ ray T i u, ∃ u' ∈ Ico 0 ρ, y ∈ ray T' i u' := by
    intro T T' h i u hu h3 y hy
    obtain ⟨u', hu', h1, h2, l, hl, h3'⟩ := h i u hu h3
    refine ⟨u', hu', ?_⟩
    show y ∈ coordRays ψ _ _ _
    rw [h1, h2, h3', smul_comm, coordRays_smul _ _ _ hl]
    exact hy
  have hdiff : Wp.frames \ pairsOver Box = Wm.frames \ pairsOver Box := by
    ext y
    rw [hUp, hUm]
    simp only [Set.mem_sdiff, mem_union, mem_iUnion, exists_prop, pairsOver, mem_ofPred_eq]
    constructor <;> rintro ⟨hy | ⟨i, u, hu, hy⟩, hyB⟩ <;> refine ⟨?_, hyB⟩
    · exact .inl hy
    · obtain ⟨u', hu', hy'⟩ := halong Tp Tm hS.alongP i u hu
        (hPfar i u hu fun h => hyB (fst_of_mem_coordRays hy ▸ h)) y hy
      exact .inr ⟨i, u', hu', hy'⟩
    · exact .inl hy
    · obtain ⟨u', hu', hy'⟩ := halong Tm Tp hS.alongM i u hu
        (hMfar i u hu fun h => hyB (fst_of_mem_coordRays hy ▸ h)) y hy
      exact .inr ⟨i, u', hu', hy'⟩
  -- the vertices
  have hTp0 : Tp i₀ 0 = foldBox z μ μ μ (EuclideanSpace.single 0 1) := by
    rw [(hS.box i₀ 0 le_rfl (by linarith [mul_zero (k i₀)])).2.2.2, mul_zero, zero_div, zero_add]
    congr 1
    ext l
    fin_cases l <;> simp [vertexFront, fan_zero]
  have hTm0 : Tm i₀ 0 = foldBox z μ μ μ (EuclideanSpace.single 0 (-1)) := by
    rw [(hS.box i₀ 0 le_rfl (by linarith [mul_zero (k i₀)])).2.2.1, mul_zero, zero_div, zero_sub]
    congr 1
    ext l
    fin_cases l <;> simp [vertexBehind, fan_zero]
  have hvtx : ∀ (V : Set (S × ℝ)) (m : Coords), m ∈ foldCube →
      V = Vout ∪ {ψ (foldBox z μ μ μ m)} →
      V ∩ Box = {ψ (foldBox z μ μ μ m)} ∧ V \ Box = Vout := by
    rintro V m hm rfl
    have hq : ψ (foldBox z μ μ μ m) ∈ Box := mem_image_of_mem _ (mem_image_of_mem _ hm)
    constructor <;> ext x <;> simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_singleton_iff]
    · exact ⟨fun h => h.1.resolve_left fun hV => hVoutBox x hV h.2,
        fun h => ⟨.inr h, h ▸ hq⟩⟩
    · exact ⟨fun h => h.1.resolve_right fun he => h.2 (he ▸ hq),
        fun h => ⟨.inl h, hVoutBox x h⟩⟩
  have hunit : ∀ σ : ℝ, |σ| ≤ 3 → EuclideanSpace.single (0 : Fin 3) σ ∈ foldCube := fun σ hσ l => by
    fin_cases l <;> simp [hσ]
  obtain ⟨hPV, hPV'⟩ := hvtx Wp.vertices _ (hunit 1 (by norm_num)) (hTp0 ▸ hVp)
  obtain ⟨hMV, hMV'⟩ := hvtx Wm.vertices _ (hunit (-1) (by norm_num)) (hTm0 ▸ hVm)
  have hboxh : ∀ q, ψ q ∈ Box → |q 2 - z 2| ≤ 3 * μ := fun q hq => by
    obtain ⟨m, hm, rfl⟩ := hmem q hq
    rw [(foldBox_apply _ _ _ _ _).2.2, add_sub_cancel_left, abs_mul, abs_of_pos hμ, mul_comm]
    exact mul_le_mul_of_nonneg_right (hm 2) hμ.le
  have hrays : ∀ (M : Fin n → ℝ → Coords) (K : Set ℝ)
      (F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))),
      F ∩ pairsOver Box = boxRays ψ z μ μ μ r K M → ∀ y ∈ F, y.1 ∈ Box →
      ∃ i x, x ∈ K ∧ y ∈ upRays ψ (foldBox z μ μ μ (M i x))
        (r • foldLin μ μ μ (deriv (M i) x)) := fun M K F hFb y hy hyB => by
    obtain ⟨i, hyi⟩ := mem_iUnion.1 (hFb.subset ⟨hy, hyB⟩)
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyi
    exact ⟨i, x, hx.1, hyx⟩
  -- a turning for both
  obtain ⟨K, β, θ, Zp, Zm, hTp', hTm', hZp, hZm, hLp, hLm, hP1, hM1, hout, hcons⟩ :=
    exists_turned_boxPair (Box := Box) (h := z 2) (ν := 3 * μ) (δ := μ) (d := d) hψ hj hn hpp
      hTrp hfp hvp hpm hTrm hfm hvm hran (by linarith) (by linarith) hμ
      (image_subset_range _ _) hboxh
      (fun y hy hyB => by
        obtain ⟨i, x, -, h⟩ := hrays _ _ _ hPbox y hy hyB
        exact ⟨_, _, h⟩)
      (fun y hy hyB => by
        obtain ⟨i, x, -, h⟩ := hrays _ _ _ hMbox y hy hyB
        exact ⟨_, _, h⟩)
      (fun q hqB hq => by
        rcases hq with ⟨y, hy, hye⟩ | hqV
        · obtain ⟨i, x, hx, hyx⟩ := hrays _ _ _ hPbox y hy
            (by rw [hye]; exact hqB : y.1 ∈ Box)
          obtain rfl : q = foldBox z μ μ μ (vertexFront i x) :=
            hFc.injective (hye.symm.trans (fst_of_mem_upRays hyx))
          rw [(foldBox_apply _ _ _ _ _).1, hz, zero_add, show vertexFront i x 0 = x from rfl]
          exact (le_mul_of_one_le_right hμ.le hx).trans (le_abs_self _)
        · obtain rfl : q = foldBox z μ μ μ (EuclideanSpace.single 0 1) :=
            hFc.injective (hPV.subset ⟨hqV, hqB⟩)
          rw [(foldBox_apply _ _ _ _ _).1, hz]
          simp [abs_of_pos hμ])
      hdiff (hPV'.trans hMV'.symm)
      (fun y hy hyA hyB q hq => by
        rw [hUm] at hy
        rcases hy with hy | hy
        · obtain ⟨x, hx, rfl⟩ := hy
          have hxw : x.1 ∈ Sigma.fst '' webFrames c e :=
            mem_image_of_mem _ (outerEndFrames_subset hx)
          obtain ⟨r', hrU, hr', hr0⟩ := (hiff x.1 (interior_subset (hK hxw))).1 hyA
          have hfar := hclear.far r' ⟨hrU, hr' ▸ hxw, by simpa using hr0⟩
            (hr' ▸ fst_notMem_of_mem_outerEndFrames hF.window hx)
          have he : q = pushCoords a r' := hFc.injective (hq.trans (by
            show P x.1 = _
            rw [← hr', hPψ r' hrU]))
          rwa [he, (pushCoords_apply a r').2.2]
        · exfalso
          obtain ⟨i, hy⟩ := mem_iUnion.1 hy
          obtain ⟨u, hu, hy⟩ := mem_iUnion₂.1 hy
          have hqT : q = Tm i u := hFc.injective (hq.trans (fst_of_mem_coordRays hy))
          have h3 := hMfar i u hu fun h => hyB (by rw [fst_of_mem_coordRays hy]; exact h)
          rw [← hq] at hyA
          have h0 := (hψ.mem_wall_iff _ (hFc.proj_mem_source q)).1 hyA
          rw [hFc.chart_proj] at h0
          simp [hqT] at h0
          linarith)
  rw [← hm hfP hvP hsP hTp' hZp, ← hm' hfM hvM hsM hTm' hZm]
  obtain ⟨ψd, ψp, ψm, f, hpair⟩ := exists_isVertexPair (Vp := Zp) (Vm := Zm) hj ho hψ hz
    (mul_pos hμ hμ) hμ b hLp hLm (hP1.trans hPbox) (hM1.trans hMbox) hout
    (by rw [hZp.2.1]; exact hPV) (by rw [hZm.2.1]; exact hMV)
    (by rw [hZp.2.1, hZm.2.1]; exact hPV'.trans hMV'.symm)
    (by rw [hZp.2.2, hZm.2.2]; exact funext fun l => (hSp l).trans (hSm l).symm)
    (fun q hq hqd => hcons q hq (by linarith))
  exact hpair.finsum_lifts_eq hj v

end Skein.SLnCut
