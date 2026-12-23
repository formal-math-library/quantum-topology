/-
A compact part of a regular level has a tube with given normal coordinates.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Normal tubes with given coordinates

Let `u` be a map of a closed manifold `M` to a vector space, which is zero on the submanifold `F`
and is smooth and regular near a compact part `K` of `F`.  There is a tube about `K` on which `u` is
the normal coordinate.  It is the composite of the flows of dual fields.

## Main results

* `Manifold.exists_flows_dual_near`: the flows.
* `Manifold.exists_normalTube`: the tube.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {j : ℕ} {f : Fin j → M → ℝ} {C : Set M}

/-- Near `C` the flow `Θ i` moves the function `f i` at unit speed and keeps the others. -/
def IsDualNear (f : Fin j → M → ℝ) (C : Set M) (Θ : Fin j → ℝ → M → M) : Prop :=
  ∀ W, IsOpen W → C ⊆ W → ∃ δ > 0, ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ i s, |s| < δ → ∀ x ∈ V,
    Θ i s x ∈ W ∧ ∀ l, f l (Θ i s x) = f l x + (Pi.single i s : Fin j → ℝ) l

/-- **Dual flows near a compact set.** -/
theorem exists_flows_dual_near [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) (hint : ∀ x : M, I.IsInteriorPoint x)
    (hC : IsCompact C) (hreg : ∀ x ∈ C, ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l) :
    ∃ Θ : Fin j → ℝ → M → M,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ i p.1 p.2) ∧
      (∀ i x, Θ i 0 x = x) ∧ (∀ i s t x, Θ i (s + t) x = Θ i s (Θ i t x)) ∧
      IsDualNear f C Θ := by
  obtain ⟨O, hO, hCO, hOR⟩ := normal_exists_closure_subset hC.isClosed
    (isOpen_setOf_surjective_mfderiv hf) hreg
  choose X hXs hX using fun i => exists_fields_mfderiv_eq_single hf isClosed_closure hOR i
  choose Θ hΘs hΘ0 hΘc hΘadd _ _ _ using fun i => exists_contMDiff_flow (hXs i) isCompact_univ
    (fun x _ => hint x) fun x hx => (hx (mem_univ x)).elim
  refine ⟨Θ, hΘs, hΘ0, hΘadd, fun W hW hCW => ?_⟩
  obtain ⟨A, V, hA, hV, h0A, hCV, hAV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hC (n := {p : ℝ × M | ∀ i, Θ i p.1 p.2 ∈ W ∩ O}) (by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (hW.inter hO).preimage (hΘs i).continuous) (by
    rintro ⟨_, x⟩ ⟨rfl, hx⟩ i
    simp only [hΘ0]
    exact ⟨hCW hx, hCO hx⟩)
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hA 0 (h0A rfl)
  refine ⟨δ, hδ, V, hV, hCV, fun i s hs x hx => ?_⟩
  have hm : ∀ t ∈ ball (0 : ℝ) δ, Θ i t x ∈ W ∩ O := fun t ht => hAV (mk_mem_prod (hδA ht) hx) i
  have hs' : s ∈ ball (0 : ℝ) δ := by simpa using hs
  refine ⟨(hm s hs').1, fun l => ?_⟩
  let c : ℝ := (Pi.single i 1 : Fin j → ℝ) l
  have hu : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt (fun t => f l (Θ i t x) - t * c) 0 t := fun t ht => by
    have h1 : HasDerivAt (fun t => f l (Θ i t x))
        (mfderiv I 𝓘(ℝ, ℝ) (f l) (Θ i t x) (X i (Θ i t x))) t :=
      hasDerivAt_comp_of_hasMFDerivAt (f := f l)
        ((hf l _).mdifferentiableAt (by simp)) (hΘc i x t)
    rw [hX i _ (subset_closure (hm t ht).2) l] at h1
    exact (h1.fun_sub ((hasDerivAt_id' t).mul_const c)).congr_deriv (by rw [one_mul, sub_self])
  have h2 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected
    (fun t ht => (hu t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hu t ht).deriv)
    hs' (mem_ball_self hδ)
  simp only [hΘ0, zero_mul, sub_zero] at h2
  rw [← h2, Pi.single_apply]
  simp only [c, Pi.single_apply]
  split <;> simp

omit [ChartedSpace H M] in
/-- Near `C` a word in distinct dual flows moves each of its functions by its time. -/
theorem IsDualNear.apply_flowWord {Θ : Fin j → ℝ → M → M} (h : IsDualNear f C Θ) :
    ∀ l : List (Fin j), l.Nodup → ∀ W, IsOpen W → C ⊆ W → ∃ δ > 0, ∃ V, IsOpen V ∧ C ⊆ V ∧
      ∀ w : Fin j → ℝ, (∀ i, |w i| < δ) → ∀ x ∈ V, flowWord Θ l w x ∈ W ∧
        ∀ i, f i (flowWord Θ l w x) = if i ∈ l then f i x + w i else f i x := by
  intro l
  induction l with
  | nil => exact fun _ W hW hCW => ⟨1, one_pos, W, hW, hCW, fun w _ x hx => ⟨hx, fun i => by
      simp [flowWord]⟩⟩
  | cons a l ih =>
    intro hl W hW hCW
    obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨δ, hδ, V, hV, hCV, hd⟩ := h W hW hCW
    obtain ⟨δ', hδ', V', hV', hCV', hd'⟩ := ih hl' V hV hCV
    refine ⟨min δ δ', lt_min hδ hδ', V', hV', hCV', fun w hw x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hd' w (fun i => (hw i).trans_le (min_le_right _ _)) x hx
    obtain ⟨h3, h4⟩ := hd a (w a) ((hw a).trans_le (min_le_left _ _)) _ h1
    refine ⟨h3, fun i => ?_⟩
    show f i (Θ a (w a) (flowWord Θ l w x)) = _
    rw [h4, h2]
    rcases eq_or_ne i a with rfl | hia
    · simp [hal]
    · simp [hia]

variable {k : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
  [IsManifold (𝓡 k) ∞ F]

/-- **The tube of a compact part of a submanifold** on which a given map, which is zero on the
submanifold, is the normal coordinate. -/
theorem exists_normalTube [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (hint : ∀ x : M, I.IsInteriorPoint x) (hE : k + j = finrank ℝ E) {ι : F → M}
    (hι : ContMDiff (𝓡 k) I ∞ ι) (hd : ∀ p, Injective (mfderiv (𝓡 k) I ι p)) (hi : Injective ι)
    {u : M → EuclideanSpace ℝ (Fin j)} (h0 : ∀ p, u (ι p) = 0) {K : Set F} (hK : IsCompact K)
    (hu : ∀ p ∈ K, ∀ᶠ z in 𝓝 (ι p), ContMDiffAt I (𝓡 j) ∞ u z)
    (hr : ∀ p ∈ K, Surjective (mfderiv I (𝓡 j) u (ι p))) {W : Set M} (hW : IsOpen W)
    (hKW : MapsTo ι K W) :
    ∃ τ : F × EuclideanSpace ℝ (Fin j) → M, ContMDiff ((𝓡 k).prod (𝓡 j)) I ∞ τ ∧
      (∀ p, τ (p, 0) = ι p) ∧ ∃ ε > 0, InjOn τ (K ×ˢ ball 0 ε) ∧ ∀ q ∈ K ×ˢ ball 0 ε,
        IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 j)) I ∞ τ q ∧ τ q ∈ W ∧ u (τ q) = q.2 := by
  have hC : IsCompact (ι '' K) := hK.image hι.continuous
  let O : Set M := {x | ∀ᶠ z in 𝓝 x, ContMDiffAt I (𝓡 j) ∞ u z}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hCO : ι '' K ⊆ O := image_subset_iff.2 hu
  obtain ⟨A, hA, hCA, hAO⟩ := normal_exists_closure_subset hC.isClosed hO hCO
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hC.isClosed
    (t := A) (by rwa [hA.interior_eq])
  let f : Fin j → M → ℝ := fun l x => χ x * u x l
  have hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l) := fun l x => by
    by_cases hx : x ∈ O
    · exact (χ.contMDiff x).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).contMDiff.contMDiffAt.comp x hx.self_of_nhds)
    · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hAO h)] with y hy
      simp only [f, hχ0 y fun h => hy (subset_closure h), zero_mul]
  -- near the compact part the functions are the coordinates
  obtain ⟨B, hB, hCB, hχB⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hfu : ∀ x ∈ B, ∀ l, f l x = u x l := fun x hx l => by simp only [f, hχB x hx, one_mul]
  have hreg : ∀ x ∈ ι '' K, ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l := by
    rintro _ ⟨p, hp, rfl⟩ w
    obtain ⟨v, hv⟩ := hr p hp (WithLp.toLp 2 w)
    refine ⟨v, fun l => ?_⟩
    have h1 : f l =ᶠ[𝓝 (ι p)] fun x => u x l :=
      eventually_of_mem (hB.mem_nhds (hCB (mem_image_of_mem ι hp))) fun x hx => hfu x hx l
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => u x l) (ι p)
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (mfderiv I (𝓡 j) u (ι p))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasMFDerivAt.comp (ι p)
        ((hu p hp).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h1.mfderiv_eq, h2.mfderiv]
    exact congrArg (fun y : EuclideanSpace ℝ (Fin j) => y l) hv
  obtain ⟨Θ, hΘs, hΘ0, hΘadd, hΘ⟩ := exists_flows_dual_near hf hint hC hreg
  let L := List.finRange j
  obtain ⟨δ, hδ, V, hV, hCV, hδV⟩ := hΘ.apply_flowWord L (List.nodup_finRange j) _ (hW.inter hB)
    (subset_inter (image_subset_iff.2 hKW) hCB)
  let T : F × EuclideanSpace ℝ (Fin j) → M := fun q => flowWord Θ L q.2 (ι q.1)
  have hT : ContMDiff ((𝓡 k).prod (𝓡 j)) I ∞ T := (contMDiff_flowWord hΘs L).comp
    (((EuclideanSpace.equiv (Fin j) ℝ).contDiff.contMDiff.comp contMDiff_snd).prodMk
      (hι.comp contMDiff_fst))
  let G : Set (F × EuclideanSpace ℝ (Fin j)) := {q | ι q.1 ∈ V ∧ ‖q.2‖ < δ}
  have hG : IsOpen G := (hV.preimage (hι.continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hKG : K ×ˢ ball 0 δ ⊆ G := fun q hq =>
    ⟨hCV (mem_image_of_mem ι hq.1), mem_ball_zero_iff.1 hq.2⟩
  have hTW : ∀ q ∈ G, T q ∈ W ∩ B ∧ ∀ i, f i (T q) = q.2 i := fun q hq => by
    obtain ⟨h1, h2⟩ := hδV q.2 (fun i => (PiLp.norm_apply_le q.2 i).trans_lt hq.2) _ hq.1
    refine ⟨h1, fun i => ?_⟩
    rw [h2, if_pos (List.mem_finRange i)]
    simp [f, h0]
  let back : M → M := fun x => flowWord Θ L.reverse (-fun l => f l x) x
  have hback : ContMDiff I I ∞ back :=
    (contMDiff_flowWord hΘs L.reverse).comp
      ((contDiff_neg.contMDiff.comp (contMDiff_pi_space.2 hf)).prodMk contMDiff_id)
  have hbackT : ∀ q ∈ G, back (T q) = ι q.1 := fun q hq => by
    show flowWord Θ L.reverse (-fun l => f l (T q)) (T q) = _
    rw [funext (hTW q hq).2]
    exact flowWord_reverse_flowWord hΘ0 hΘadd _ L _
  refine ⟨T, hT, fun p => ?_, δ, hδ, fun q hq q' hq' h => ?_, fun q hq => ⟨?_, (hTW q (hKG hq)).1.1,
    PiLp.ext fun l => ?_⟩⟩
  · show flowWord Θ L 0 (ι p) = ι p
    induction L with
    | nil => rfl
    | cons a l ih =>
      show Θ a 0 (flowWord Θ l 0 (ι p)) = ι p
      rw [hΘ0]
      exact ih
  · refine Prod.ext (hi ?_) (PiLp.ext fun l => ?_)
    · rw [← hbackT q (hKG hq), h, hbackT q' (hKG hq')]
    · rw [← (hTW q (hKG hq)).2, h, (hTW q' (hKG hq')).2]
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hT q) ?_
    have hTq := ((hT q).mdifferentiableAt (by simp)).hasMFDerivAt
    have hq' := hG.mem_nhds (hKG hq)
    have h1 := hasMFDerivAt_unique
      (((hback (T q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hTq)
      ((((hι q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hasMFDerivAt_fst q)).congr_of_eventuallyEq (eventually_of_mem hq' hbackT))
    have h2 := fun l => hasMFDerivAt_unique
      (((hf l (T q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hTq)
      (((EuclideanSpace.proj (𝕜 := ℝ) l).hasMFDerivAt.comp q
        (hasMFDerivAt_snd q)).congr_of_eventuallyEq
          (eventually_of_mem hq' fun q hq => (hTW q hq).2 l))
    let D : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin j) →ₗ[ℝ] E :=
      (mfderiv ((𝓡 k).prod (𝓡 j)) I T q).toLinearMap
    have hD : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
      refine Prod.ext ((injective_iff_map_eq_zero _).1 (hd q.1) v.1 ?_) (PiLp.ext fun l => ?_)
      · refine (DFunLike.congr_fun h1 v).symm.trans ?_
        exact (congrArg (mfderiv I I back (T q)) hv).trans (map_zero _)
      · refine (DFunLike.congr_fun (h2 l) v).symm.trans ?_
        exact (congrArg (mfderiv I 𝓘(ℝ, ℝ) (f l) (T q)) hv).trans (map_zero _)
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by simpa using hE)).1 hD⟩
  · rw [← (hTW q (hKG hq)).2, hfu _ (hTW q (hKG hq)).1.2]

end Manifold
