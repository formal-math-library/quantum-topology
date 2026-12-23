import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Spin structures of the levels of a filling

A spin structure on a filling restricts to exactly one spin structure of each regular level, the
frames of the level being completed by any descending vector. At the boundary this is the
restriction of `Bordism.IsSpinExtension`, and it is transported along families of embeddings.

## Main results

* `Canon.closedCurveClass_eq_of_forall_ne`: curves of frames that differ in one vector only have
  the same class;
* `Canon.Bordism.exists_descendingField`;
* `Canon.Bordism.IsRegularLevel.existsUnique_restrictsTo`;
* `Canon.Bordism.IsSpinExtension.restrictsTo`, `Canon.Bordism.restrictsTo_inCollar_iff`;
* `Canon.Bordism.restrictsTo_iff_of_frameFamily`, `Canon.Bordism.restrictsTo_iff_of_levels`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The components of a tangent vector. -/
private def components (z : TangentBundle I M) : E := z.2

/-- A combination of two continuous families of tangent vectors with the same feet is
continuous. -/
theorem continuous_tangentVector_combination {X : Type*} [TopologicalSpace X] {b : X → M}
    {v w : X → E} {a c : X → ℝ} (hv : Continuous fun p => (⟨b p, v p⟩ : TangentBundle I M))
    (hw : Continuous fun p => (⟨b p, w p⟩ : TangentBundle I M)) (ha : Continuous a)
    (hc : Continuous c) :
    Continuous fun p => (⟨b p, a p • v p + c p • w p⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hb, hv'⟩ := (FiberBundle.continuousAt_totalSpace E _).1 (hv.continuousAt (x := p₀))
  obtain ⟨-, hw'⟩ := (FiberBundle.continuousAt_totalSpace E _).1 (hw.continuousAt (x := p₀))
  refine (FiberBundle.continuousAt_totalSpace E _).2 ⟨hb, ?_⟩
  refine ((ha.continuousAt.smul hv').add (hc.continuousAt.smul hw')).congr ?_
  set T := trivializationAt E (TangentSpace I) (b p₀)
  filter_upwards [hb.preimage_mem_nhds (T.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) (b p₀)))] with p hp
  have hl := T.linear ℝ hp
  exact ((hl.map_add _ _).trans (congrArg₂ (· + ·) (hl.map_smul _ _) (hl.map_smul _ _))).symm

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {n : ℕ}

/-- Positive frames that differ in one vector only are joined by positive frames. -/
theorem IsPositiveTangentFrame.update_segment [NeZero n] {e e' : Fin n → TangentBundle I M}
    (he : IsPositiveTangentFrame o e) (he' : IsPositiveTangentFrame o e') (j : Fin n)
    (hne : ∀ i, i ≠ j → e i = e' i) (hfoot : (e j).proj = (e' j).proj) {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPositiveTangentFrame o (update e j
      ⟨(e j).proj, (1 - s) • components (e j) + s • components (e' j)⟩) := by
  obtain ⟨x, h, hx, hpos⟩ := he
  obtain ⟨x', h', hx', hpos'⟩ := he'
  obtain rfl : x' = x := by rw [← hx' j, ← hfoot, hx j]
  subst h
  refine ⟨x', rfl, fun i => ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi; simpa using hx i
    · simpa [hi] using hx i
  obtain ⟨f, hf, hfo, hfv⟩ := hpos
  simp only [Fin.cast_eq_self] at hfv hpos' ⊢
  rw [← hfo] at hpos'
  replace hpos' := (isPositiveFrame_rayOfNeZero hf).1 hpos'
  refine ⟨f, hf, hfo, ?_⟩
  set v : Fin (finrank ℝ E) → E := fun i => (e i).2
  set v' : Fin (finrank ℝ E) → E := fun i => (e' i).2
  have hvv : v' = update v j (v' j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [update_of_ne hi]
      exact (congrArg (fun z : TangentBundle I M => (z.2 : E)) (hne i hi)).symm
  have hnew : (fun i => ((update e j (⟨(e j).proj,
      (1 - s) • components (e j) + s • components (e' j)⟩ : TangentBundle I M) i).2 : E)) =
      update v j ((1 - s) • v j + s • v' j) := by
    funext i
    by_cases hi : i = j
    · subst hi; rw [update_self, update_self]; rfl
    · rw [update_of_ne hi, update_of_ne hi]
  show 0 < f _
  rw [hnew, f.map_update_add, f.map_update_smul, f.map_update_smul, update_eq_self, ← hvv,
    smul_eq_mul, smul_eq_mul]
  rcases hs.2.lt_or_eq with h1 | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hfv) (mul_nonneg hs.1 hpos'.le)
  · simpa using hpos'

/-- Maps into the frames that differ in one vector only are homotopic. -/
theorem PositiveFrames.homotopic_of_forall_ne [NeZero n] {X : Type*} [TopologicalSpace X]
    (δ δ' : C(X, PositiveFrames o n)) (j : Fin n) (hne : ∀ x i, i ≠ j → (δ x).1 i = (δ' x).1 i)
    (hfoot : ∀ x, ((δ x).1 j).proj = ((δ' x).1 j).proj) : δ.Homotopic δ' := by
  have hc : Continuous fun p : unitInterval × X => (⟨((δ p.2).1 j).proj,
      (1 - (p.1 : ℝ)) • components ((δ p.2).1 j) + (p.1 : ℝ) • components ((δ' p.2).1 j)⟩ :
        TangentBundle I M) := by
    refine continuous_tangentVector_combination ?_ ?_ (by fun_prop) (by fun_prop)
    · exact (continuous_apply j).comp (continuous_subtype_val.comp
        (δ.continuous.comp continuous_snd))
    · refine ((continuous_apply j).comp
        (continuous_subtype_val.comp (δ'.continuous.comp continuous_snd))).congr fun p => ?_
      exact TotalSpace.ext (hfoot p.2).symm (heq_of_eq rfl)
  refine ⟨{
    toFun := fun p => ⟨update (δ p.2).1 j ⟨((δ p.2).1 j).proj,
        (1 - (p.1 : ℝ)) • components ((δ p.2).1 j) + (p.1 : ℝ) • components ((δ' p.2).1 j)⟩,
      (δ p.2).2.update_segment (δ' p.2).2 j (hne p.2) (hfoot p.2) p.1.2⟩
    continuous_toFun := ((continuous_subtype_val.comp (δ.continuous.comp continuous_snd)).update j
      hc).subtype_mk _
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · refine Subtype.ext ((update_eq_iff).2 ⟨?_, fun i _ => rfl⟩)
    exact TotalSpace.ext rfl
      (heq_of_eq (show (1 - ((0 : unitInterval) : ℝ)) • components ((δ x).1 j) +
      ((0 : unitInterval) : ℝ) • components ((δ' x).1 j) = components ((δ x).1 j) by simp))
  · refine Subtype.ext ((update_eq_iff).2 ⟨?_, fun i hi => hne x i hi⟩)
    exact TotalSpace.ext (hfoot x) (heq_of_eq (show (1 - ((1 : unitInterval) : ℝ)) •
      components ((δ x).1 j) + ((1 : unitInterval) : ℝ) • components ((δ' x).1 j) =
        components ((δ' x).1 j) by simp))

/-- Closed curves of frames that differ in one vector only have the same class. -/
theorem closedCurveClass_eq_of_forall_ne [NeZero n] (δ δ' : C(Circle, PositiveFrames o n))
    (j : Fin n) (hne : ∀ z i, i ≠ j → (δ z).1 i = (δ' z).1 i)
    (hfoot : ∀ z, ((δ z).1 j).proj = ((δ' z).1 j).proj) :
    closedCurveClass δ = closedCurveClass δ' :=
  closedCurveClass_eq_of_homotopic (PositiveFrames.homotopic_of_forall_ne δ δ' j hne hfoot)

end Frames

namespace Bordism

variable {M N : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))

/-- The vectors on which a functional is negative form a convex set. -/
private theorem convex_setOf_imp_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (p : Prop) : Convex ℝ {v | p → L v < 0} := fun v hv w hw a b ha hb hab hp => by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.lt_or_eq with ha | rfl
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha (hv hp))
      (mul_nonpos_of_nonneg_of_nonpos hb (hw hp).le)
  · rw [zero_add] at hab
    subst hab
    simpa using hw hp

/-- Over a closed set without critical points some continuous field descends. -/
theorem exists_descendingField {f : W.carrier → ℝ}
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {K : Set W.carrier} (hK : IsClosed K)
    (hreg : ∀ x ∈ K, ¬ IsCriticalPoint (collarModel 3) f x) :
    ∃ V : (x : W.carrier) → TangentSpace (collarModel 3) x,
      Continuous (fun x => (⟨x, V x⟩ : TangentBundle (collarModel 3) W.carrier)) ∧
      ∀ x ∈ K, differential (collarModel 3) 𝓘(ℝ, ℝ) f x (V x) < 0 := by
  let t : ∀ x : W.carrier, Set (TangentSpace (collarModel 3) x) := fun x =>
    {v | x ∈ K → differential (collarModel 3) 𝓘(ℝ, ℝ) f x v < 0}
  have ht : ∀ x, Convex ℝ (t x) := fun x =>
    convex_setOf_imp_neg (differential (collarModel 3) 𝓘(ℝ, ℝ) f x) (x ∈ K)
  suffices Hloc : ∀ x₀ : W.carrier, ∃ U ∈ 𝓝 x₀,
      ∃ s : (x : W.carrier) → TangentSpace (collarModel 3) x,
      ContMDiffOn (collarModel 3) (collarModel 3).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle (collarModel 3) W.carrier)) U ∧ ∀ y ∈ U, s y ∈ t y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
      (collarModel 3) (F_fiber := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))
      (TangentSpace (collarModel 3) : W.carrier → Type _) t ht Hloc
    exact ⟨s, s.contMDiff.continuous, fun x hx => hs x hx⟩
  intro x₀
  by_cases hx₀ : x₀ ∈ K
  swap
  · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (collarModel 3) : W.carrier → Type _)).contMDiffOn,
      fun y hy h => absurd h hy⟩
  obtain ⟨v, hv⟩ : ∃ v, differential (collarModel 3) 𝓘(ℝ, ℝ) f x₀ v < 0 := by
    by_contra! h
    let L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      differential (collarModel 3) 𝓘(ℝ, ℝ) f x₀
    refine hreg x₀ hx₀ ⟨hf.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
    have h1 : (0 : ℝ) ≤ L v := h v
    have h2 : (0 : ℝ) ≤ -L v := (h (-v)).trans_eq (L.map_neg v)
    exact (le_antisymm (neg_nonneg.1 h2) h1 : L v = 0)
  set T := trivializationAt (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))
    (TangentSpace (collarModel 3)) x₀ with hT
  have hx : x₀ ∈ T.baseSet := mem_baseSet_trivializationAt _ _ x₀
  let c := T.continuousLinearMapAt ℝ x₀ v
  let s : (x : W.carrier) → TangentSpace (collarModel 3) x := fun y => T.symm y c
  have hs : ContMDiffOn (collarModel 3) (collarModel 3).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle (collarModel 3) W.carrier)) T.baseSet :=
    (T.contMDiffOn_section_iff T.open_baseSet subset_rfl).2
      ((contMDiffOn_const (c := c)).congr fun y hy => by
        exact congrArg Prod.snd (T.apply_mk_symm hy c))
  have hdc : ContinuousAt (fun y => differential (collarModel 3) 𝓘(ℝ, ℝ) f y (s y)) x₀ :=
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
      (hf.continuous_tangentMap (by simp))).continuousAt.comp
        (hs.continuousOn.continuousAt (T.open_baseSet.mem_nhds hx))
  have hsx : s x₀ = v := by
    exact (T.symmL_apply (R := ℝ) hx _).symm.trans (T.symmL_continuousLinearMapAt hx v)
  refine ⟨_, Filter.inter_mem (T.open_baseSet.mem_nhds hx)
    (hdc.eventually
      (gt_mem_nhds ((congrArg (differential (collarModel 3) 𝓘(ℝ, ℝ) f x₀) hsx).trans_lt hv))), s,
        hs.mono inter_subset_left,
    fun y hy _ => hy.2⟩

variable {W} {τ : ManifoldSpinStructure W.orientation 4} {f : W.carrier → ℝ}
  {ι : N.carrier → W.carrier}

/-- A completion of the frames of `N` gives the restriction. -/
theorem restrictsTo_iff_monodromy (Φ : C(PositiveFrames N.orientation 3,
    PositiveFrames W.orientation 4))
    (hΦ : ∀ e i, (Φ e).1 (Fin.castSucc i) = tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
    (hd : ∀ e, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((Φ e).1 (Fin.last 3)).proj
      ((Φ e).1 (Fin.last 3)).2 < 0)
    {s : ManifoldSpinStructure N.orientation 3} :
    W.RestrictsTo τ f ι s ↔ τ.monodromy.comp (singularHomologyMap 1 Φ) = s.monodromy := by
  constructor
  · refine fun h => addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact h γ (Φ.comp γ) (fun z i => hΦ (γ z) i) fun z => hd (γ z)
  · intro h γ δ hδ _
    rw [← h, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    refine congrArg _ (closedCurveClass_eq_of_forall_ne δ (Φ.comp γ) (Fin.last 3) (fun z i hi => ?_)
      fun z => ?_)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact (hδ z j).trans (hΦ (γ z) j).symm
    · have hp : ∀ (e : PositiveFrames W.orientation 4) (i j : Fin 4), (e.1 i).proj = (e.1 j).proj :=
        fun e i j => by
          obtain ⟨x, -, hx, -⟩ := e.2
          rw [hx i, hx j]
      rw [hp _ _ (Fin.castSucc 0), hp ((Φ.comp γ) z) _ (Fin.castSucc 0), hδ z 0]
      exact congrArg _ (hΦ (γ z) 0).symm

/-- A continuous descending field along an embedding completes the frames. -/
def completion (hι : Continuous (tangentMap (𝓡 3) (collarModel 3) ι))
    (w : C(N.carrier, TangentBundle (collarModel 3) W.carrier))
    (hpos : ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
        (w (PositiveFrames.foot N.orientation 3 e)))) :
    C(PositiveFrames N.orientation 3, PositiveFrames W.orientation 4) :=
  ⟨fun e => ⟨_, hpos e⟩, Continuous.subtype_mk (continuous_pi fun i => Fin.lastCases
    (by simp only [Fin.snoc_last]; exact w.continuous.comp (PositiveFrames.foot _ 3).continuous)
    (fun j => by
      simp only [Fin.snoc_castSucc]
      exact hι.comp ((continuous_apply j).comp continuous_subtype_val)) i) _⟩

/-- The first vectors of a completed frame are those of the frame. -/
theorem completion_castSucc {hι : Continuous (tangentMap (𝓡 3) (collarModel 3) ι)}
    {w : C(N.carrier, TangentBundle (collarModel 3) W.carrier)}
    {hpos : ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
        (w (PositiveFrames.foot N.orientation 3 e)))}
    (e : PositiveFrames N.orientation 3) (j : Fin 3) :
    (completion hι w hpos e).1 j.castSucc = tangentMap (𝓡 3) (collarModel 3) ι (e.1 j) :=
  by
  show Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
    (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
      (w (PositiveFrames.foot N.orientation 3 e))
    j.castSucc = _
  simp

/-- The last vector of a completed frame is that of the field. -/
theorem completion_last {hι : Continuous (tangentMap (𝓡 3) (collarModel 3) ι)}
    {w : C(N.carrier, TangentBundle (collarModel 3) W.carrier)}
    {hpos : ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
        (w (PositiveFrames.foot N.orientation 3 e)))}
    (e : PositiveFrames N.orientation 3) :
    (completion hι w hpos e).1 (Fin.last 3) = w (PositiveFrames.foot N.orientation 3 e) :=
  by
  show Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
    (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
      (w (PositiveFrames.foot N.orientation 3 e))
    (Fin.last 3) = _
  rw [Fin.snoc_last]

/-- The completion of a full turn is a full turn. -/
theorem isPlaneTurn_completion {hι : Continuous (tangentMap (𝓡 3) (collarModel 3) ι)}
    {w : C(N.carrier, TangentBundle (collarModel 3) W.carrier)}
    {hpos : ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
        (w (PositiveFrames.foot N.orientation 3 e)))}
    {γ : C(Circle, PositiveFrames N.orientation 3)} (hγ : IsPlaneTurn γ) :
    IsPlaneTurn ((completion hι w hpos).comp γ) := by
  obtain ⟨e, he⟩ := hγ
  refine ⟨completion hι w hpos e, fun t i => ?_⟩
  have hp : ∀ j k, (e.1 j).proj = (e.1 k).proj := fun j k => by
    obtain ⟨x, -, hx, -⟩ := e.2
    rw [hx j, hx k]
  have hfoot : PositiveFrames.foot N.orientation 3 (γ (Circle.exp t)) =
      PositiveFrames.foot N.orientation 3 e := (he t 0).1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine ⟨?_, ?_⟩
    · show ((completion hι w hpos (γ _)).1 _).proj = _
      rw [completion_last, completion_last, hfoot]
    · intro v
      simp only [show Fin.last 3 ≠ (0 : Fin 4) by decide, show Fin.last 3 ≠ (1 : Fin 4) by decide,
        if_false]
      show ((completion hι w hpos (γ _)).1 _).2 = ((completion hι w hpos e).1 _).2
      rw [completion_last, completion_last, hfoot]
  · obtain ⟨hpj, hvj⟩ := he t j
    refine ⟨?_, ?_⟩
    · show ((completion hι w hpos (γ _)).1 _).proj = _
      rw [completion_castSucc, completion_castSucc]
      exact congrArg ι hpj
    intro v
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
      differential (𝓡 3) (collarModel 3) ι (e.1 0).proj
    let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => (e.1 k).2
    have hv : ∀ k : Fin 3, v k.castSucc = L (u k) := fun k => by
      show ((completion hι w hpos e).1 k.castSucc).2 = _
      rw [completion_castSucc]
      show differential (𝓡 3) (collarModel 3) ι (e.1 k).proj (e.1 k).2 = _
      rw [hp k 0]
    have hl : ((completion hι w hpos (γ (Circle.exp t))).1 j.castSucc).2 =
        L (if j = 0 then Real.cos t • u 0 + Real.sin t • u 1
          else if j = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u j) := by
      rw [completion_castSucc]
      show differential (𝓡 3) (collarModel 3) ι ((γ (Circle.exp t)).1 j).proj _ = _
      rw [hpj, hp j 0, hvj]
    refine hl.trans ?_
    rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
      show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl, hv, hv, hv]
    simp only [Fin.castSucc_inj]
    split_ifs
    · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
    · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
    · rfl

/-- The restriction along a completion exists and is unique. -/
theorem existsUnique_restrictsTo_of_completion
    (hι : Continuous (tangentMap (𝓡 3) (collarModel 3) ι))
    (w : C(N.carrier, TangentBundle (collarModel 3) W.carrier))
    (hpos : ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
        (w (PositiveFrames.foot N.orientation 3 e))))
    (hd : ∀ x, differential (collarModel 3) 𝓘(ℝ, ℝ) f (w x).proj (w x).2 < 0)
    (τ : ManifoldSpinStructure W.orientation 4) :
    ∃! s, W.RestrictsTo τ f ι s := by
  let Φ := completion hι w hpos
  have hΦ : ∀ e i, (Φ e).1 (Fin.castSucc i) = tangentMap (𝓡 3) (collarModel 3) ι (e.1 i) :=
    fun e i => completion_castSucc e i
  have hΦd : ∀ e, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((Φ e).1 (Fin.last 3)).proj
      ((Φ e).1 (Fin.last 3)).2 < 0 := fun e => by
    rw [completion_last]
    exact hd _
  refine ⟨⟨finrank_euclideanSpace_fin, τ.monodromy.comp (singularHomologyMap 1 Φ), fun γ hγ => ?_⟩,
    (restrictsTo_iff_monodromy Φ hΦ hΦd).2 rfl, fun s hs => ManifoldSpinStructure.ext ?_⟩
  · rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact τ.monodromy_planeTurn _ (isPlaneTurn_completion hγ)
  · exact ((restrictsTo_iff_monodromy Φ hΦ hΦd).1 hs).symm

/-- A regular level has continuous descending completions of its frames. -/
theorem IsRegularLevel.exists_completion {c : ℝ} (h : W.IsRegularLevel f c ι)
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ w : C(N.carrier, TangentBundle (collarModel 3) W.carrier),
      (∀ x, (w x).proj = ι x) ∧
      (∀ x, differential (collarModel 3) 𝓘(ℝ, ℝ) f (w x).proj (w x).2 < 0) ∧
      ∀ e : PositiveFrames N.orientation 3, IsPositiveTangentFrame W.orientation
        (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e.1 i))
          (w (PositiveFrames.foot N.orientation 3 e))) := by
  obtain ⟨V, hV, hd⟩ := W.exists_descendingField hf
    (isClosed_singleton.preimage hf.continuous) fun x hx => h.regular x hx
  have hmem : ∀ x, ι x ∈ f ⁻¹' {c} := fun x => h.range_eq ▸ mem_range_self x
  refine ⟨⟨fun x => ⟨ι x, V (ι x)⟩, hV.comp h.contMDiff.continuous⟩, fun x => rfl,
    fun x => hd _ (hmem x), fun e => ?_⟩
  obtain ⟨x, h3, hx, hp⟩ := e.2
  refine h.oriented x e.1 _ hx ⟨x, h3, hx, hp⟩ ?_ (hd _ (hmem _))
  exact congrArg ι (hx 0)

/-- A spin structure of a filling restricts to exactly one spin structure of a regular level. -/
theorem IsRegularLevel.existsUnique_restrictsTo {c : ℝ} (h : W.IsRegularLevel f c ι)
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) (τ : ManifoldSpinStructure W.orientation 4) :
    ∃! s, W.RestrictsTo τ f ι s := by
  obtain ⟨w, -, hd, hpos⟩ := h.exists_completion hf
  exact existsUnique_restrictsTo_of_completion (h.contMDiff.continuous_tangentMap (by simp)) w hpos
    hd τ

/-- The collar at height zero carries a tangent vector by its differential. -/
theorem tangentMap_inCollar_zero (v : TangentBundle (𝓡 3) M.carrier) :
    tangentMap (𝓡 3) (collarModel 3) (fun x => W.inCollar (x, 0)) v = W.collarTangent v 0 := by
  have hg : MDifferentiable (𝓡 3) (collarModel 3)
      (fun x : M.carrier => (x, (0 : EuclideanHalfSpace 1))) :=
    mdifferentiable_id.prodMk mdifferentiable_const
  refine (tangentMap_comp_at v ((W.isLocalDiffeomorph_inCollar.contMDiff).mdifferentiable
    (by simp) _) (hg _)).trans (congrArg (tangentMap (collarModel 3) (collarModel 3) W.inCollar) ?_)
  refine tangentMap_prod_left.trans ?_
  exact TotalSpace.ext rfl (heq_of_eq (congrArg (Prod.mk _) (zero_smul ℝ halfLineUnit).symm))

/-- A spin extension restricts to the spin structure at the incoming boundary. -/
theorem IsSpinExtension.restrictsTo {σ : ManifoldSpinStructure M.orientation 3}
    (h : W.IsSpinExtension τ σ) (f : W.carrier → ℝ) :
    W.RestrictsTo τ f (fun x => W.inCollar (x, 0)) σ := by
  intro γ δ hδ _
  rw [← h, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  refine congrArg _ (closedCurveClass_eq_of_forall_ne δ (W.boundaryFrame.comp γ) (Fin.last 3)
    (fun z i hi => ?_) fun z => ?_)
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [hδ, tangentMap_inCollar_zero]
    show _ = W.boundaryTuple (γ z).1 j.castSucc
    rw [boundaryTuple, Fin.snoc_castSucc]
  · obtain ⟨x, -, hx, -⟩ := (δ z).2
    rw [hx (Fin.last 3), ← hx (Fin.castSucc 0), hδ z 0]
    show _ = (W.boundaryTuple (γ z).1 (Fin.last 3)).proj
    rw [boundaryTuple, Fin.snoc_last, collarTangent_proj]
    rfl

/-- At the boundary, where the inward normal descends, restricting means extending. -/
theorem restrictsTo_inCollar_iff {σ : ManifoldSpinStructure M.orientation 3}
    (hd : ∀ x, differential (collarModel 3) 𝓘(ℝ, ℝ) f (W.inCollar (x, 0))
      (W.collarTangent ⟨x, 0⟩ 1).2 < 0) :
    W.RestrictsTo τ f (fun x => W.inCollar (x, 0)) σ ↔ W.IsSpinExtension τ σ := by
  refine ⟨fun h => ?_, fun h => h.restrictsTo f⟩
  refine (restrictsTo_iff_monodromy W.boundaryFrame (fun e i => ?_) fun e => ?_).1 h
  · show W.boundaryTuple e.1 i.castSucc = _
    rw [boundaryTuple, Fin.snoc_castSucc, tangentMap_inCollar_zero]
  · show differential (collarModel 3) 𝓘(ℝ, ℝ) f (W.boundaryTuple e.1 (Fin.last 3)).proj
      (W.boundaryTuple e.1 (Fin.last 3)).2 < 0
    rw [boundaryTuple, Fin.snoc_last]
    exact hd _

/-- Two restrictions along a family of completed frames agree. -/
theorem restrictsTo_iff_of_frameFamily {f₀ f₁ : W.carrier → ℝ} {ι₀ ι₁ : N.carrier → W.carrier}
    (F : C(unitInterval × PositiveFrames N.orientation 3, PositiveFrames W.orientation 4))
    (h₀ : ∀ e i, (F (0, e)).1 (Fin.castSucc i) = tangentMap (𝓡 3) (collarModel 3) ι₀ (e.1 i))
    (d₀ : ∀ e, differential (collarModel 3) 𝓘(ℝ, ℝ) f₀ ((F (0, e)).1 (Fin.last 3)).proj
      ((F (0, e)).1 (Fin.last 3)).2 < 0)
    (h₁ : ∀ e i, (F (1, e)).1 (Fin.castSucc i) = tangentMap (𝓡 3) (collarModel 3) ι₁ (e.1 i))
    (d₁ : ∀ e, differential (collarModel 3) 𝓘(ℝ, ℝ) f₁ ((F (1, e)).1 (Fin.last 3)).proj
      ((F (1, e)).1 (Fin.last 3)).2 < 0)
    {s : ManifoldSpinStructure N.orientation 3} :
    W.RestrictsTo τ f₀ ι₀ s ↔ W.RestrictsTo τ f₁ ι₁ s := by
  let Φ : unitInterval → C(PositiveFrames N.orientation 3, PositiveFrames W.orientation 4) :=
    fun t =>
    F.comp ⟨fun e => (t, e), by fun_prop⟩
  rw [restrictsTo_iff_monodromy (Φ 0) h₀ d₀, restrictsTo_iff_monodromy (Φ 1) h₁ d₁]
  have : singularHomologyMap 1 (Φ 0) = singularHomologyMap 1 (Φ 1) :=
    AddMonoidHom.ext (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic
      ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩)
  rw [this]

/-- Restrictions are transported along an isotopy of embeddings through points without critical
points, oriented as levels. -/
theorem restrictsTo_iff_of_isotopy (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {ι : unitInterval → N.carrier → W.carrier}
    (hι : Continuous fun q : unitInterval × TangentBundle (𝓡 3) N.carrier =>
      tangentMap (𝓡 3) (collarModel 3) (ι q.1) q.2)
    (hreg : ∀ t x, ¬ IsCriticalPoint (collarModel 3) f (ι t x))
    (hor : ∀ t (x : N.carrier) (e : Fin 3 → TangentBundle (𝓡 3) N.carrier)
      (w : TangentBundle (collarModel 3) W.carrier), (∀ i, (e i).proj = x) →
        IsPositiveTangentFrame N.orientation e → w.proj = ι t x →
        differential (collarModel 3) 𝓘(ℝ, ℝ) f w.proj w.2 < 0 →
        IsPositiveTangentFrame W.orientation
          (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) (ι t) (e i)) w))
    {s : ManifoldSpinStructure N.orientation 3} :
    W.RestrictsTo τ f (ι 0) s ↔ W.RestrictsTo τ f (ι 1) s := by
  have hι₀ : Continuous fun q : unitInterval × N.carrier => ι q.1 q.2 :=
    (FiberBundle.continuous_proj _ _).comp (hι.comp (continuous_fst.prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) (n := 0) (IB := 𝓡 3)).continuous.comp
        continuous_snd)))
  obtain ⟨V, hV, hd⟩ := W.exists_descendingField hf (isCompact_range hι₀).isClosed
    (forall_mem_range.2 fun q => hreg q.1 q.2)
  have hpos : ∀ q : unitInterval × PositiveFrames N.orientation 3,
      IsPositiveTangentFrame W.orientation (Fin.snoc
        (fun i => tangentMap (𝓡 3) (collarModel 3) (ι q.1) (q.2.1 i))
        ⟨ι q.1 (PositiveFrames.foot N.orientation 3 q.2),
          V (ι q.1 (PositiveFrames.foot N.orientation 3 q.2))⟩) := fun q => by
    obtain ⟨x, h3, hx, hp⟩ := q.2.2
    exact hor q.1 x q.2.1 _ hx ⟨x, h3, hx, hp⟩ (congrArg (ι q.1) (hx 0))
      (hd _ ⟨(q.1, _), rfl⟩)
  let F : C(unitInterval × PositiveFrames N.orientation 3, PositiveFrames W.orientation 4) :=
    ⟨fun q => ⟨_, hpos q⟩, Continuous.subtype_mk (continuous_pi fun i => Fin.lastCases
      (by
        simp only [Fin.snoc_last]
        exact hV.comp (hι₀.comp (continuous_fst.prodMk
          ((PositiveFrames.foot _ 3).continuous.comp continuous_snd))))
      (fun j => by
        simp only [Fin.snoc_castSucc]
        exact hι.comp (continuous_fst.prodMk
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))) i) _⟩
  have hF : ∀ t e i, (F (t, e)).1 (Fin.castSucc i) =
      tangentMap (𝓡 3) (collarModel 3) (ι t) (e.1 i) := fun t e i => by
    show Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
      (fun i => tangentMap (𝓡 3) (collarModel 3) (ι t) (e.1 i)) _ i.castSucc = _
    simp
  have hFd : ∀ t e, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((F (t, e)).1 (Fin.last 3)).proj
      ((F (t, e)).1 (Fin.last 3)).2 < 0 := fun t e => by
    have hl : (F (t, e)).1 (Fin.last 3) = ⟨ι t (PositiveFrames.foot N.orientation 3 e),
        V (ι t (PositiveFrames.foot N.orientation 3 e))⟩ := by
      show Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
        (fun i => tangentMap (𝓡 3) (collarModel 3) (ι t) (e.1 i)) _ (Fin.last 3) = _
      rw [Fin.snoc_last]
      rfl
    rw [hl]
    exact hd _ ⟨(t, _), rfl⟩
  exact restrictsTo_iff_of_frameFamily F (hF 0) (hFd 0) (hF 1) (hFd 1)

/-- Restrictions are transported along a continuous family of regular levels. -/
theorem restrictsTo_iff_of_levels (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {ι : unitInterval → N.carrier → W.carrier} {c : unitInterval → ℝ}
    (hι : Continuous fun q : unitInterval × TangentBundle (𝓡 3) N.carrier =>
      tangentMap (𝓡 3) (collarModel 3) (ι q.1) q.2)
    (h : ∀ t, W.IsRegularLevel f (c t) (ι t)) {s : ManifoldSpinStructure N.orientation 3} :
    W.RestrictsTo τ f (ι 0) s ↔ W.RestrictsTo τ f (ι 1) s :=
  restrictsTo_iff_of_isotopy hf hι
    (fun t x => (h t).regular _ ((h t).range_eq ▸ mem_range_self x : ι t x ∈ f ⁻¹' {c t}))
    fun t => (h t).oriented

/-- Restrictions to two copies of a level correspond under the map between the copies. -/
theorem RestrictsTo.monodromy_eq {N' : ClosedOrientedManifold 3} {c : ℝ}
    {ι' : N'.carrier → W.carrier} {h : N.carrier → N'.carrier}
    {s : ManifoldSpinStructure N.orientation 3} {s' : ManifoldSpinStructure N'.orientation 3}
    (hs' : W.RestrictsTo τ f ι' s') (hs : W.RestrictsTo τ f (ι' ∘ h) s)
    (hl : W.IsRegularLevel f c ι') (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hh : MDifferentiable (𝓡 3) (𝓡 3) h)
    (γ : C(Circle, PositiveFrames N.orientation 3))
      (γ' : C(Circle, PositiveFrames N'.orientation 3))
    (hγ : ∀ z i, (γ' z).1 i = tangentMap (𝓡 3) (𝓡 3) h ((γ z).1 i)) :
    s'.monodromy (closedCurveClass γ') = s.monodromy (closedCurveClass γ) := by
  obtain ⟨w, -, hd, hpos⟩ := hl.exists_completion hf
  let Φ := completion (hl.contMDiff.continuous_tangentMap (by simp)) w hpos
  have hΦd : ∀ z, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((Φ (γ' z)).1 (Fin.last 3)).proj
      ((Φ (γ' z)).1 (Fin.last 3)).2 < 0 := fun z => by
    rw [completion_last]
    exact hd _
  rw [← hs' γ' (Φ.comp γ')
    (fun z i => completion_castSucc (hι := hl.contMDiff.continuous_tangentMap (by simp)) _ i) hΦd,
    hs γ (Φ.comp γ') (fun z i => ?_) hΦd]
  rw [tangentMap_comp (hl.contMDiff.mdifferentiable (by simp)) hh, comp_apply, ← hγ]
  exact completion_castSucc (hι := hl.contMDiff.continuous_tangentMap (by simp)) _ i

end Bordism

end Canon

end
