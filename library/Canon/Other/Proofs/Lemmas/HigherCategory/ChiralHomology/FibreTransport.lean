import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval

/-!
# Transport of fibres along paths of parameters

For a subset of `E × P` and a family of paths in `P`, a transport carries each fibre into the
fibres over the points of its path, injectively and with injective derivative on tangent spaces,
smoothly along the fibres. A retraction onto a compact part of a fibrewise submanifold which keeps
a subset there for nearby parameters gives one: the retraction is applied along small steps.

## Main definitions

* `Canon.Bordism.FibreTransport`: transports along a family of paths.

## Main results

* `Canon.Bordism.IsRetractionPreserving.exists_pos_injective`: retractions are injective on
  nearby fibres, uniformly.
* `Canon.Bordism.IsRetractionPreserving.exists_fibreTransport`: transports from retractions.
-/

open Set Filter
open scoped ContDiff Topology unitInterval

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*}

/-- A transport of the fibres of `S` along the paths `u ↦ path (s, u)`: it sends a point over `s`
and a time `u` to a point over `path (s, u)`. -/
structure FibreTransport [TopologicalSpace P] (S : Set (E × P)) (path : C(P × I, P)) where
  /-- The transported point. -/
  toFun : E × (P × I) → E
  /-- An open set on which the transport is smooth. -/
  domain : Set (E × (P × I))
  isOpen_domain : IsOpen domain
  isSmoothAlongFibres : IsSmoothAlongFibres toFun domain
  mem_domain : ∀ q ∈ S, ∀ u, (q.1, (q.2, u)) ∈ domain
  mem : ∀ q ∈ S, ∀ u, (toFun (q.1, (q.2, u)), path (q.2, u)) ∈ S
  apply_zero : ∀ q ∈ S, toFun (q.1, (q.2, 0)) = q.1
  stationary : ∀ q ∈ S, (∀ u, path (q.2, u) = q.2) → ∀ u, toFun (q.1, (q.2, u)) = q.1
  injOn : ∀ s u, InjOn (fun e ↦ toFun (e, (s, u))) {e | (e, s) ∈ S}
  injective_fibreDeriv : ∀ q ∈ S, ∀ u, ∀ v ∈ Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1), fibreDeriv toFun (q.1, (q.2, u)) v = 0 → v = 0

variable [FiniteDimensional ℝ E] [MetricSpace P] [CompactSpace P] {S : Set (E × P)}
  {τ : E →L[ℝ] ℝ} {U : Set (E × P)} {r : E × P → E}

/-- For nearby parameters a retraction is injective, with injective derivative on the tangent
spaces, on the fibres of a compact part of the submanifold. -/
theorem IsRetractionPreserving.exists_pos_injective (hr : IsRetractionPreserving S τ U r)
    {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) (hKU : K ⊆ U) :
    ∃ h > 0, ∀ q ∈ K, ∀ b, dist q.2 b < h → (q.1, b) ∈ U ∧
      (∀ e, (e, q.2) ∈ K → r (e, b) = r (q.1, b) → e = q.1) ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ K} q.1),
          fibreDeriv r (q.1, b) v = 0 → v = 0 := by
  obtain ⟨G, hGK, hGU, hG, hGs, hGs'⟩ := exists_blendHomeomorph hr hK hKS hKU
  obtain ⟨hU, hrs, -, hrid⟩ := hr
  obtain ⟨h, hh, hsrc⟩ := exists_pos_forall_dist_lt hK
    (Pr := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)) ∈ G.source) fun p hp c hc ↦
      (G.open_source.preimage (by fun_prop :
        Continuous fun x : (E × P) × ℝ × P ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)))).mem_nhds
          (hGK p hp c hc)
  refine ⟨h, hh, fun ⟨e, s⟩ hq b hb ↦ ?_⟩
  have hmem : ∀ e', (e', s) ∈ K → ((e', (1 : ℝ)), (s, b)) ∈ G.source := fun e' he' ↦
    hsrc (e', s) he' 1 ⟨zero_le_one, le_rfl⟩ b hb
  have hval : ∀ e', (e', s) ∈ K →
      blendPoint r ((e', (1 : ℝ)), (s, b)) = (r (e', b), 1) := fun e' he' ↦ by
    simp [blendPoint, hrid _ (hKU he') (hKS he')]
  have hbU : (e, b) ∈ U := by
    have := (hGU _ (hmem e hq)).2
    rwa [show r (e, s) = e from hrid (e, s) (hKU hq) (hKS hq)] at this
  refine ⟨hbU, fun e' he' heq ↦ ?_, fun v hv hzero ↦ ?_⟩
  · have := G.injOn (hmem e' he') (hmem e hq)
      (by rw [hG, hG, hval e' he', hval e hq, show r (e', b) = r (e, b) from heq])
    exact (Prod.ext_iff.1 (Prod.ext_iff.1 this).1).1
  · set x : (E × ℝ) × (P × P) := ((e, 1), (s, b))
    set A := fibreDeriv (blendPoint r) x
    have hA : HasFDerivAt (fun w ↦ blendPoint r (w, (s, b))) A (e, 1) :=
      hGs.hasFDerivAt (hmem e hq)
    have hι : HasFDerivAt (fun e' : E ↦ (e', (1 : ℝ))) (ContinuousLinearMap.inl ℝ E ℝ) e :=
      (hasFDerivAt_id e).prodMk (hasFDerivAt_const 1 e)
    have h₁ : HasFDerivWithinAt (fun e' ↦ (blendPoint r ((e', (1 : ℝ)), (s, b))).1)
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (A.comp (ContinuousLinearMap.inl ℝ E ℝ)))
          {e' | (e', s) ∈ K} e :=
      ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp e
        (HasFDerivAt.comp (g := fun w ↦ blendPoint r (w, (s, b))) e hA hι)).hasFDerivWithinAt
    have h₂ : HasFDerivWithinAt (fun e' ↦ (blendPoint r ((e', (1 : ℝ)), (s, b))).1)
        (fibreDeriv r (e, b)) {e' | (e', s) ∈ K} e :=
      ((hrs.hasFDerivAt hbU).hasFDerivWithinAt).congr (fun e' he' ↦ by rw [hval e' he'])
        (by rw [hval e hq])
    have h₃ : (A (v, 0)).1 = 0 :=
      (LinearMap.eqOn_span (f := ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (A.comp (ContinuousLinearMap.inl ℝ E ℝ))).toLinearMap)
          (g := (fibreDeriv r (e, b)).toLinearMap) (h₁.unique_on h₂) hv).trans hzero
    have h₄ : (A (v, 0)).2 = 0 :=
      hGs.fibreDeriv_section G.open_source (ContinuousLinearMap.snd ℝ E ℝ)
        (ι := ContinuousLinearMap.snd ℝ E ℝ) (fun _ _ ↦ rfl) (hmem e hq) (v, 0)
    have hy : (blendPoint r x, x.2) ∈ G.target := hG x ▸ G.map_source (hmem e hq)
    have hid := (((hGs'.hasFDerivAt hy).comp (e, (1 : ℝ)) hA).unique
      ((hasFDerivAt_id (e, (1 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
        ((G.open_source.preimage (Continuous.prodMk_left (s, b))).mem_nhds (hmem e hq))
          fun w hw ↦ by
            show (G.symm (blendPoint r (w, (s, b)), (s, b))).1 = w
            rw [← show G (w, (s, b)) = (blendPoint r (w, (s, b)), (s, b)) from hG _,
              G.left_inv hw])))
    have := DFunLike.congr_fun hid (v, 0)
    rw [ContinuousLinearMap.comp_apply, show A (v, 0) = 0 from Prod.ext h₃ h₄, map_zero] at this
    exact (congrArg Prod.fst this).symm

/-- A retraction near a compact part which, for nearby parameters, keeps a subset of that part
gives transports of the subset along every family of paths. -/
theorem IsRetractionPreserving.exists_fibreTransport (hr : IsRetractionPreserving S τ U r)
    {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) (hKU : K ⊆ U) {T : Set (E × P)}
    (hTK : T ⊆ K) {η : ℝ} (hη : 0 < η)
    (hT : ∀ q ∈ T, ∀ b, dist q.2 b < η → (q.1, b) ∈ U → (r (q.1, b), b) ∈ T)
    (path : C(P × I, P)) (hpath : ∀ s, path (s, 0) = s) :
    Nonempty (FibreTransport T path) := by
  obtain ⟨h, hh, hinj⟩ := hr.exists_pos_injective hK hKS hKU
  obtain ⟨hU, hrs, -, hrid⟩ := hr
  obtain ⟨ε, hε, hpε⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous path.continuous) (min h η) (lt_min hh hη)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  let t : ℕ → I → I := fun k u ↦ ⟨min ((k : ℝ) / (M + 1)) u,
    le_min (by positivity) u.2.1, (min_le_right _ _).trans u.2.2⟩
  have ht : ∀ k, Continuous (t k) := fun k ↦ by fun_prop
  let pos : ℕ → C(P × I, P) := fun k ↦ ⟨fun y ↦ path (y.1, t k y.2), by fun_prop⟩
  have hstep : ∀ k y, dist (pos k y) (pos (k + 1) y) < min h η := fun k y ↦ hpε (by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨hε, lt_of_le_of_lt ?_ hM⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← sub_div, Nat.cast_succ, sub_add_cancel_left, abs_div, abs_neg, abs_one,
        abs_of_pos (by positivity)]
    · rw [sub_self, abs_zero]
      positivity)
  have hpos0 : ∀ y : P × I, pos 0 y = y.1 := fun y ↦ by
    show path (y.1, t 0 y.2) = y.1
    rw [show t 0 y.2 = 0 from Subtype.ext (by simp [t, y.2.2.1]), hpath]
  have key : ∀ k, ∃ (F : E × (P × I) → E) (D : Set (E × (P × I))), IsOpen D ∧
      IsSmoothAlongFibres F D ∧ ∀ q ∈ T, ∀ u,
        (q.1, (q.2, u)) ∈ D ∧ (F (q.1, (q.2, u)), pos k (q.2, u)) ∈ T ∧
        ((∀ j, pos j (q.2, u) = q.2) → F (q.1, (q.2, u)) = q.1) ∧
        (∀ e, (e, q.2) ∈ T → F (e, (q.2, u)) = F (q.1, (q.2, u)) → e = q.1) ∧
        MapsTo (fibreDeriv F (q.1, (q.2, u))) (tangentConeAt ℝ {e | (e, q.2) ∈ T} q.1)
          (tangentConeAt ℝ {e | (e, pos k (q.2, u)) ∈ T} (F (q.1, (q.2, u)))) ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ T} q.1),
          fibreDeriv F (q.1, (q.2, u)) v = 0 → v = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun x ↦ x.1, univ, isOpen_univ,
        IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun q hq u ↦ ?_⟩
      have hd : fibreDeriv (fun x : E × (P × I) ↦ x.1) (q.1, (q.2, u)) =
          ContinuousLinearMap.id ℝ E := fderiv_fun_id
      refine ⟨trivial, by rwa [hpos0], fun _ ↦ rfl, fun _ _ h ↦ h, ?_, fun v _ hv ↦ ?_⟩
      · rw [hd, hpos0]
        exact mapsTo_id _
      · simpa [hd] using hv
    | succ k ih =>
      obtain ⟨F, D, hD, hF, hprop⟩ := ih
      let D' : Set (E × (P × I)) := D ∩ (fun x ↦ (F x, pos (k + 1) x.2)) ⁻¹' U
      have hD' : IsOpen D' := (hF.continuousOn.prodMk
        ((pos (k + 1)).continuous.comp continuous_snd).continuousOn).isOpen_inter_preimage hD hU
      have hF' : IsSmoothAlongFibres (fun x ↦ r (F x, pos (k + 1) x.2)) D' :=
        (hrs.pullback (pos (k + 1)).continuous).comp (hF.mono inter_subset_left) hD'
          (hU.preimage (continuous_fst.prodMk ((pos (k + 1)).continuous.comp continuous_snd)))
          fun x hx ↦ hx.2
      refine ⟨fun x ↦ r (F x, pos (k + 1) x.2), D', hD', hF', fun q hq u ↦ ?_⟩
      obtain ⟨hxD, hxT, hxs, hxi, hxm, hxd⟩ := hprop q hq u
      set y : P × I := (q.2, u)
      have hd₁ : dist (pos k y) (pos (k + 1) y) < h := (hstep k y).trans_le (min_le_left _ _)
      have hd₂ : dist (pos k y) (pos (k + 1) y) < η := (hstep k y).trans_le (min_le_right _ _)
      obtain ⟨hyU, hyi, hyd⟩ := hinj _ (hTK hxT) _ hd₁
      have hA : HasFDerivAt (fun e ↦ F (e, y)) (fibreDeriv F (q.1, y)) q.1 := hF.hasFDerivAt hxD
      have hB : HasFDerivAt (fun e ↦ r (e, pos (k + 1) y))
          (fibreDeriv r (F (q.1, y), pos (k + 1) y)) (F (q.1, y)) := hrs.hasFDerivAt hyU
      have hd : fibreDeriv (fun x ↦ r (F x, pos (k + 1) x.2)) (q.1, y) =
          (fibreDeriv r (F (q.1, y), pos (k + 1) y)).comp (fibreDeriv F (q.1, y)) :=
        (HasFDerivAt.comp (g := fun e ↦ r (e, pos (k + 1) y)) q.1 hB hA).fderiv
      refine ⟨⟨hxD, hyU⟩, hT _ hxT _ hd₂ hyU, fun hst ↦ ?_, fun e he heq ↦ ?_, ?_,
        fun v hv hv0 ↦ ?_⟩
      · show r (F (q.1, y), pos (k + 1) y) = q.1
        rw [hxs hst, hst]
        exact hrid q (hKU (hTK hq)) (hKS (hTK hq))
      · exact hxi e he (hyi _ (hTK (hprop (e, q.2) he u).2.1) heq)
      · rw [hd, ContinuousLinearMap.coe_comp]
        refine MapsTo.comp ?_ hxm
        refine hB.hasFDerivWithinAt.mapsTo_tangent_cone.mono_right (tangentConeAt_mono ?_)
        rintro _ ⟨e, he, rfl⟩
        exact hT (e, pos k y) he _ hd₂ (hinj (e, pos k y) (hTK he) _ hd₁).1
      · rw [hd] at hv0
        have hTK' : {e | (e, pos k y) ∈ T} ⊆ {e | (e, pos k y) ∈ K} := fun e he ↦ hTK he
        refine hxd v hv (hyd _ (Submodule.span_mono (tangentConeAt_mono hTK')
          ((Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (hxm hw) :
            _ ≤ (Submodule.span ℝ _).comap (fibreDeriv F (q.1, y)).toLinearMap) hv)) hv0)
  obtain ⟨F, D, hD, hF, hprop⟩ := key (M + 1)
  have hend : ∀ y : P × I, pos (M + 1) y = path y := fun y ↦ by
    show path (y.1, t (M + 1) y.2) = _
    rw [show t (M + 1) y.2 = y.2 from Subtype.ext ?_]
    show min (((M + 1 : ℕ) : ℝ) / (M + 1)) (y.2 : ℝ) = y.2
    rw [Nat.cast_succ, div_self (by positivity)]
    exact min_eq_right y.2.2.2
  exact ⟨{
    toFun := F
    domain := D
    isOpen_domain := hD
    isSmoothAlongFibres := hF
    mem_domain := fun q hq u ↦ (hprop q hq u).1
    mem := fun q hq u ↦ hend (q.2, u) ▸ (hprop q hq u).2.1
    apply_zero := fun q hq ↦ (hprop q hq 0).2.2.1 fun j ↦ by
      show path (q.2, t j 0) = q.2
      rw [show t j 0 = 0 from Subtype.ext
        (min_eq_right (by positivity : (0 : ℝ) ≤ (j : ℝ) / (M + 1))), hpath]
    stationary := fun q hq hst u ↦ (hprop q hq u).2.2.1 fun j ↦ hst _
    injOn := fun s u e he e' he' heq ↦ (hprop (e', s) he' u).2.2.2.1 e he heq
    injective_fibreDeriv := fun q hq u ↦ (hprop q hq u).2.2.2.2.2 }⟩

end Canon.Bordism
