import Canon.Lemmas.Skein.SLnCut.SweepValue

/-!
# The sum of a transverse web

The framing of a transverse drawing is upward at the crossings, so it can be turned there by
contraction alone, and this keeps the drawing transverse all the way.  Hence the sum of a web with
a transverse drawing at the parameter zero is the sum over its own lifts.

## Main results

* `Skein.SLnCut.IsSweepWindow.finsum_lifts_eq_of_hasSweepSum_zero`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}

/-- The upward vertical vector has the coordinates of the height axis. -/
theorem fibreCoord_vertical (hψ : IsWallChart o A ch ψ) (q : Coords) (r : ℝ)
    {z : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q)} (hz : @Eq (E × ℝ) z ((0 : E), r)) :
    fibreCoord ψ (ψ q) z = r • EuclideanSpace.single (2 : Fin 3) 1 :=
  (congrArg (fun w : E × ℝ => fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (ψ q) w)
    (hz.trans (fibreVec_single_two hψ q r).symm)).trans
      (fibreCoord_mfderiv hψ.isFibreChart q _)

/-- An upward vertical framing, up to the velocity, has the part `(0, r)` in the plane. -/
theorem planePart_of_vertical (hψ : IsWallChart o A ch ψ) {q : Coords}
    {v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q)} (hv : fibreCoord ψ (ψ q) v 0 ≠ 0) {a r : ℝ}
    (hf : @Eq (E × ℝ) f (a • (show E × ℝ from v) + ((0 : E), r))) :
    planePart (fibreCoord ψ (ψ q) v) (fibreCoord ψ (ψ q) f) = (0, r) := by
  obtain ⟨z, hz⟩ : ∃ z : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q), @Eq (E × ℝ) z ((0 : E), r) :=
    ⟨(show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q) from ((0 : E), r)), rfl⟩
  have hf' : f = a • v + z :=
    hf.trans (congrArg (fun w : E × ℝ => a • (show E × ℝ from v) + w) hz.symm)
  have hlin : fibreCoord ψ (ψ q) (a • v + z) =
      a • fibreCoord ψ (ψ q) v + fibreCoord ψ (ψ q) z := by
    simp [fibreCoord]; rfl
  rw [hf', hlin, fibreCoord_vertical hψ q r hz]
  simp only [planePart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring

/-- A contraction does not move an upward vertical framing. -/
theorem turnFraming_of_vertical (hψ : IsWallChart o A ch ψ) (β : Coords → ℝ) {x : S × ℝ}
    (hx : x ∈ range ψ) {v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x}
    (hv : fibreCoord ψ x v 0 ≠ 0) {a r : ℝ}
    (hf : @Eq (E × ℝ) f (a • (show E × ℝ from v) + ((0 : E), r))) :
    turnFraming ψ β (fun _ => 0) x v f = f := by
  obtain ⟨q, rfl⟩ := hx
  refine injective_fibreCoord hψ.isFibreChart (mem_range_self q) ?_
  rw [fibreCoord_turnFraming hψ.isFibreChart]
  simp [turnCoord, turnLin, planePart_of_vertical hψ hv hf]

/-- A contraction keeps a crossing of a framed curve upward vertical. -/
theorem exists_eq_turnCurve_of_vertical (hψ : IsWallChart o A ch ψ) (β : Coords → ℝ)
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hx : (F t).proj ∈ range ψ) (hv : fibreCoord ψ (F t).proj (curveVelocity F s t) 0 ≠ 0)
    (hf : ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) (F t).2
      (a • (show E × ℝ from curveVelocity F s t) + ((0 : E), r))) :
    ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) (turnCurve ψ β (fun _ => 0) F s t).2
      (a • (show E × ℝ from curveVelocity (turnCurve ψ β (fun _ => 0) F s) s t) +
        ((0 : E), r)) := by
  obtain ⟨a, r, hr, he⟩ := hf
  have hvel : @Eq (E × ℝ) (curveVelocity (turnCurve ψ β (fun _ => 0) F s) s t)
      (curveVelocity F s t) := curveVelocity_congr ht fun _ _ => rfl
  exact ⟨a, r, hr, (turnFraming_of_vertical hψ β hx hv he).trans
    (he.trans (congrArg (fun w : E × ℝ => a • w + ((0 : E), r)) hvel.symm))⟩

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S} {pr : S₀ → S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {n nC nE : ℕ} {M : Type*} [AddCommMonoid M] {f : FramedWeb (𝓡∂ 2) S₀ n → M}

omit [T2Space S₀] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- A transverse drawing with crossings in the chart is turned by a contraction alone. -/
theorem exists_isTurning_zero (hψ : IsWallChart o A ch ψ) (hA : IsClosed A)
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : IsWebParam n c e) (hT : IsTransverseDrawing A c e)
    (hran : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → p ∈ range ψ) :
    ∃ K β, IsTurning A ψ K β (fun _ => 0) (webFrames c e) (webVertices e) := by
  have hvel : (∀ i t, ((c i t).proj).1 ∈ A →
      fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0) ∧
      ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, ((e j t).proj).1 ∈ A →
        fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0 :=
    ⟨fun i t ht => fibreCoord_zero_ne_zero hψ univ_mem (hp.1 i).1.1
        (hran _ (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)) ht) ht (hT.circle i t ht).1,
      fun j t ht htA => fibreCoord_zero_ne_zero hψ (Icc_mem_nhds ht.1 ht.2) (hp.2.1 j).1.1
        (hran _ (mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) htA) htA
        (hT.edge j t ht htA).1⟩
  have hint : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj.1 ∈ A → t ∈ Ioo (0 : ℝ) 1 := fun j t ht hA =>
    ⟨lt_of_le_of_ne ht.1 fun h => hT.end_notMem (j, false) (by subst h; exact hA),
      lt_of_le_of_ne ht.2 fun h => hT.end_notMem (j, true) (by subst h; exact hA)⟩
  -- the framings over the wall are upward
  have hup : ∀ x ∈ webFrames c e, x.1.1 ∈ A → ∀ q, ψ q = x.1 →
      fibreCoord ψ x.1 x.2.1 0 ≠ 0 ∧
        0 < upPart 0 (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2) := by
    intro x hx
    have key : ∀ (y : S × ℝ) (v g : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y) (a b d : ℝ),
        0 < a → 0 < b → fibreCoord ψ y v 0 ≠ 0 →
        (∃ r₁ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) g
          (r₁ • (show EuclideanSpace ℝ (Fin 2) × ℝ from v) + ((0 : EuclideanSpace ℝ (Fin 2)), r))) →
        ∀ q, ψ q = y → fibreCoord ψ y (a • v) 0 ≠ 0 ∧
          0 < upPart 0 (fibreCoord ψ y (a • v)) (fibreCoord ψ y (b • g + d • v)) := by
      rintro _ v g a b d ha hb hv ⟨r₁, r, hr, hg⟩ q rfl
      have hsm : fibreCoord ψ (ψ q) (a • v) = a • fibreCoord ψ (ψ q) v := by
        simp [fibreCoord]; rfl
      have hlin : fibreCoord ψ (ψ q) (b • g + d • v) =
          b • fibreCoord ψ (ψ q) g + d • fibreCoord ψ (ψ q) v := by
        simp [fibreCoord]; rfl
      rw [hsm, hlin, upPart_smul_add hv ha.ne']
      refine ⟨by simp [ha.ne', hv], mul_pos hb ?_⟩
      rw [upPart, planePart_of_vertical hψ hv hg]
      simpa [turnLin] using hr
    rcases hx with hx | hx <;> obtain ⟨i, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
    · intro hA
      exact key _ _ _ a b d ha hb (hvel.1 i t hA) (hT.circle i t hA).2
    · intro hA
      exact key _ _ _ a b d ha hb (hvel.2 i t (hint i t ht hA) hA)
        (hT.edge i t (hint i t ht hA) hA).2
  obtain ⟨K, β, θ, h, -, hθ⟩ := exists_isTurning hψ hA hp
    hT.isTransversePosition hran (α := fun _ => 0) continuous_const hup isOpen_univ
    fun q _ _ => mem_univ q
  exact ⟨K, β,
    ⟨h.isCompact, h.continuous_β, continuous_const, h.mem_Icc,
      fun q hq => ⟨(h.eq_zero q hq).1, rfl⟩, h.notMem_vertices,
      fun x hx q hq hqx => ⟨(h.frames x hx q hq hqx).1, fun hb => by
        have := (h.frames x hx q hq hqx).2 hb
        rwa [hθ q (by rw [hb]; exact one_ne_zero)] at this⟩, h.one⟩⟩

/-- The sum over the lifts of a transverse drawing is kept by a turning which contracts alone. -/
theorem finsum_lifts_eq_of_isTurned_zero (hψ : IsWallChart o A ch ψ) (hj : IsCutMap pr A)
    (hn : 2 ≤ n) (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {W W₂ : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e)
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) (hT : IsTransverseDrawing A c e)
    (hran : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → p ∈ range ψ) {K : Set Coords}
    {β : Coords → ℝ} (h0 : IsTurning A ψ K β (fun _ => 0) (webFrames c e) (webVertices e))
    (hW₂ : IsTurned ψ β (fun _ => 0) W W₂) :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W₂.lifts pr, f V := by
  have hvel : (∀ i t, ((c i t).proj).1 ∈ A →
      fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0) ∧
      ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, ((e j t).proj).1 ∈ A →
        fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0 :=
    ⟨fun i t ht => fibreCoord_zero_ne_zero hψ univ_mem (hp.1 i).1.1
        (hran _ (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)) ht) ht (hT.circle i t ht).1,
      fun j t ht htA => fibreCoord_zero_ne_zero hψ (Icc_mem_nhds ht.1 ht.2) (hp.2.1 j).1.1
        (hran _ (mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) htA) htA
        (hT.edge j t ht htA).1⟩
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hturn : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTurnableDrawing ψ (fun q => u * β q) (fun _ => 0) c e := by
    intro u hu
    have hT' : ∀ (x : S × ℝ) (v g : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x),
        IsTurnable ψ β (fun _ => 0) x v g → IsTurnable ψ (fun q => u * β q) (fun _ => 0) x v g := by
      intro x v g hx q hq hne
      obtain ⟨h1, h2⟩ := hx q hq (hne.imp right_ne_zero_of_mul id)
      refine ⟨h1, fun h3 => ?_⟩
      have hb : β q = 1 := le_antisymm (h0.mem_Icc q).2 (by
        have := mul_le_of_le_one_left (h0.mem_Icc q).1 hu.2
        linarith)
      have hu1 : u = 1 := by simpa [hb] using h3
      subst hu1
      simpa using h2 hb
    have hbase := h0.isTurnableDrawing hψ
    exact ⟨fun i t => hT' _ _ _ (hbase.circle i t), fun j t ht => hT' _ _ _ (hbase.edge j t ht),
      fun x q hq => by simp [hbase.ends x q hq]⟩
  obtain ⟨hC, hD⟩ := continuous_turnFamily hψ (C := fun _ => c) (D := fun _ => e)
    (B := fun u q => u * β q) (Θ := fun _ _ => 0)
    (fun i => ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩)
    (fun j => ⟨(hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
      (hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
    (continuous_fst.mul (h0.continuous_β.comp continuous_snd)) continuous_const h0.isCompact
    (fun u q hq => by simp [h0.eq_zero q hq])
    (fun _ _ => h0.velocity_circle) (fun _ _ => h0.velocity_edge)
  have hdraw : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTransverseDrawing A (fun i => turnCurve ψ (fun q => u * β q) (fun _ => 0) (c i) univ)
        fun j => turnCurve ψ (fun q => u * β q) (fun _ => 0) (e j) (Icc 0 1) :=
    fun u hu => ⟨fun x => ?_, fun i t ht => ⟨(hT.circle i t ht).1, ?_⟩,
      fun j t ht hA => ⟨(hT.edge j t ht hA).1, ?_⟩, ?_⟩
  · refine hj.finsum_lifts_eq_of_isTransverseDrawing hn (s := s)
      (c := fun u i => turnCurve ψ (fun q => σ u * β q) (fun _ => 0) (c i) univ)
      (e := fun u j => turnCurve ψ (fun q => σ u * β q) (fun _ => 0) (e j) (Icc 0 1)) hC hD
      (fun u _ => (hturn _ (hσ u)).isWebParam hψ hp (continuous_const.mul h0.continuous_β)
        continuous_const h0.isCompact (fun q hq => by simp [h0.eq_zero q hq])
        h0.velocity_circle h0.velocity_edge)
      (fun u _ => hdraw _ (hσ u)) ?_ ?_ ?_ ?_ ?_ ?_ f hfun
    all_goals
      simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
    · rw [(hturn 0 (by norm_num)).webFrames_turn hψ, hf]
      simp only [zero_mul]
      rw [funext (turnPair_zero (I := 𝓡∂ 2) hψ), image_id']
    · exact hv
    · exact hs
    · rw [(hturn 1 (by norm_num)).webFrames_turn hψ, hW₂.1, hf]
      simp only [one_mul]
    · exact hW₂.2.1.trans hv
    · exact hW₂.2.2.trans hs
  · rw [endFrame_turn hψ (hturn _ hu).ends]
    exact hT.end_notMem x
  · exact exists_eq_turnCurve_of_vertical hψ (fun q => u * β q) (mem_univ t)
      (hran _ (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)) ht) (hvel.1 i t ht) (hT.circle i t ht).2
  · exact exists_eq_turnCurve_of_vertical hψ (fun q => u * β q) (Ioo_subset_Icc_self ht)
      (hran _ (mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) hA)
      (hvel.2 j t ht hA) (hT.edge j t ht hA).2
  · rw [(hturn _ hu).webFrames_turn hψ, image_image]
    exact hT.heights

/-- **The sum at zero of a transverse web.**  If a web in the window has a transverse drawing,
its sum at the parameter zero is the sum over its lifts. -/
theorem IsSweepWindow.finsum_lifts_eq_of_hasSweepSum_zero
    (hw : IsSweepWindow o A ch ψ χ U Kc) (hj : IsCutMap pr A) (hn : 2 ≤ n)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    {W : FramedWeb (𝓡∂ 2) S n}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s)
    (hK : Sigma.fst '' W.frames ⊆ Kc) (hT : IsTransverseDrawing A c e) {m : M}
    (hm : HasSweepSum pr A ψ χ f 0 W m) : ∑ᶠ V ∈ W.lifts pr, f V = m := by
  have hψ := hw.isWallChart
  have hran : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → p ∈ range ψ := fun p hp' hA =>
    image_subset_range _ _ (hw.mem_image p (hK (hf ▸ hp')) hA)
  obtain ⟨K, β, h0⟩ := exists_isTurning_zero hψ hj.isClosed_wall hp hT hran
  obtain ⟨W₂, -, hW₂⟩ := IsTurning.exists_turned hψ (W := W) (by rw [hf, hv]; exact h0)
  have hid : wallPush ψ χ (0 : ℝ × ℝ) = id := funext fun x => hw.wallPush_zero x
  have hpair : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (id : S × ℝ → S × ℝ) x = x := fun x => by
    simp [tangentPairMap, mfderiv_id]
  rw [← hm (W₁ := W) (by rw [hid, funext hpair, image_id']) (by rw [hid, image_id])
    (fun k => by rw [hid, image_id]) (by rw [hf, hv]; exact h0) hW₂]
  exact finsum_lifts_eq_of_isTurned_zero hψ hj hn hfun hp hf hv hs hT hran h0 hW₂

end Skein.SLnCut
