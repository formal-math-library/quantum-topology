/-
Families of circle tubes in a simply connected open set.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.SpinCores
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement

/-!
# Families of circle tubes in a simply connected open set

Finitely many disjoint circle tubes in a simply connected open set are carried, near their cores,
to any others by one positive diffeomorphism with compact support in the set, provided that each
class of the set which is one on the turns takes equal values on corresponding tubes.  They are
moved one after the other, in the complements of the cores already in place.

## Main results

* `SimplyConnectedFour.exists_diffeomorph_tubes_within`: the diffeomorphism.
-/

open Set Function Filter Topology Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {Z : ClosedFour}

/-- The identity is supported in every set. -/
theorem isSupportedIn_refl (O : Set Z.carrier) :
    IsSupportedIn (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞) O :=
  ⟨fun x => Z.orientation.preservesAt_id x, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩

/-- Supports may grow. -/
theorem IsSupportedIn.mono {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} {O O' : Set Z.carrier}
    (hφ : IsSupportedIn φ O) (h : O ⊆ O') : IsSupportedIn φ O' :=
  let ⟨hp, C, hC, hCO, hfix⟩ := hφ
  ⟨hp, C, hC, hCO.trans h, hfix⟩

/-- A compact set off the core of a tube misses a neighbourhood of the core of uniform width. -/
theorem exists_width_disjoint {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    {C : Set Z.carrier} (hC : IsCompact C) (hd : Disjoint C (circleCore T)) :
    ∃ ε > (0 : ℝ), ∀ p : CircleModel, ‖p.1‖ ≤ ε → T p ∉ C := by
  obtain ⟨w, v, hw, -, hw0, hv, hwv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))) (isCompact_univ (X := Circle))
    (hC.isClosed.isOpen_compl.preimage hT.isLocalDiffeomorph.contMDiff.continuous)
    (fun p hp h => disjoint_left.1 hd h (hT.mem_core_iff.2 hp.1))
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hw0 rfl))
  exact ⟨r / 2, half_pos hr, fun p hp =>
    hwv (mk_mem_prod (hrw (mem_ball_zero_iff.2 (hp.trans_lt (half_lt_self hr)))) (hv trivial))⟩

/-- Removing the core of a tube from a simply connected open set keeps it simply connected. -/
theorem simplyConnectedSpace_diff_core {O : Set Z.carrier} (hO : IsOpen O)
    [SimplyConnectedSpace ↥O] {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    (hTO : ∀ p, T p ∈ O) : SimplyConnectedSpace ↥(O \ circleCore T) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let T₀ : CircleModel → ↥O := fun p => ⟨T p, hTO p⟩
  have hemb : IsOpenEmbedding T₀ := IsOpenEmbedding.of_comp T₀ hO.isOpenEmbedding_subtypeVal
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hT.isLocalDiffeomorph.contMDiff.continuous
      hT.injective hT.isLocalDiffeomorph.isOpenMap)
  have h := isSimplyConnected_compl_core (by rw [finrank_euclideanSpace_fin]; norm_num) hemb
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image] at h
  have e : Subtype.val '' (range fun θ => T₀ ((0 : EuclideanSpace ℝ (Fin 3)), θ))ᶜ =
      O \ circleCore T := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨⟨a, θ⟩, rfl : a = 0, hz⟩
      exact hy ⟨θ, Subtype.ext hz⟩
    · rintro ⟨hz, hzc⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      rintro ⟨θ, hθ⟩
      exact hzc ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, congrArg Subtype.val hθ⟩
  rwa [e] at h

/-- The values of two tubes in a set, read off a larger simply connected one. -/
theorem apply_frameLoop_restrict {O O' : Set Z.carrier} [SimplyConnectedSpace ↥O'] (h : O' ⊆ O)
    {v : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2} (hv : IsTurnOdd v)
    {u : singularHomology 1 ↥(framesOn Z.orientation O') →+ ZMod 2} (hu : IsTurnOdd u)
    {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) (hTO : ∀ θ, T (0, θ) ∈ O') :
    u (closedCurveClass (hT.frameLoop hTO)) =
      v (closedCurveClass (hT.frameLoop fun θ => h (hTO θ))) := by
  rw [eq_of_simplyConnected hu (hv.restrictHom h), restrictHom_closedCurveClass]
  exact congrArg (v ∘ closedCurveClass) (ContinuousMap.ext fun θ => rfl)

/-- **Families of tubes with equal values**: one positive diffeomorphism with compact support in
the simply connected open set carries each tube near its core to its partner. -/
theorem exists_diffeomorph_tubes_within : ∀ {n : ℕ} {T U : Fin n → CircleModel → Z.carrier}
    {O : Set Z.carrier} (hT : ∀ i, IsCircleTube Z (T i)) (hU : ∀ i, IsCircleTube Z (U i))
    (_ : Pairwise fun i j => Disjoint (range (T i)) (range (T j)))
    (_ : Pairwise fun i j => Disjoint (range (U i)) (range (U j)))
    (_ : IsOpen O) [SimplyConnectedSpace ↥O] (hTO : ∀ i p, T i p ∈ O) (hUO : ∀ i p, U i p ∈ O)
    (_ : ∀ u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2, IsTurnOdd u → ∀ i,
      u (closedCurveClass ((hT i).frameLoop fun θ => hTO i (0, θ))) =
        u (closedCurveClass ((hU i).frameLoop fun θ => hUO i (0, θ)))),
    ∃ (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsSupportedIn φ O ∧ 0 < ε ∧
      ∀ i, ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (U i p) = T i p := by
  intro n
  induction n with
  | zero => exact fun {T U O} _ _ _ _ _ _ _ _ _ =>
      ⟨Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞, 1, isSupportedIn_refl O, one_pos, fun i => i.elim0⟩
  | succ n ih =>
    intro T U O hT hU hdT hdU hO _ hTO hUO hval
    obtain ⟨φ, ε, hφ, hε, hφ0⟩ := exists_diffeomorph_tube_within (hT 0) (hU 0) hO
      (fun θ => hTO 0 (0, θ)) (fun θ => hUO 0 (0, θ)) fun u hu => hval u hu 0
    let O' : Set Z.carrier := O \ circleCore (T 0)
    have hO' : IsOpen O' := hO.sdiff (hT 0).isClosed_core
    have : SimplyConnectedSpace ↥O' := simplyConnectedSpace_diff_core hO (hT 0) (hTO 0)
    have hTO' : ∀ (i : Fin n) p, T i.succ p ∈ O' := fun i p => ⟨hTO _ p, fun h =>
      disjoint_left.1 (hdT (Fin.succ_ne_zero i)) (mem_range_self p) (image_subset_range _ _ h)⟩
    have hUO' : ∀ (i : Fin n) p, φ (U i.succ p) ∈ O' := fun i p => by
      refine ⟨hφ.mapsTo (hUO _ p), ?_⟩
      rintro ⟨⟨a, θ⟩, rfl : a = 0, he⟩
      rw [← hφ0 (0, θ) (by simpa using hε.le)] at he
      exact disjoint_left.1 (hdU (Fin.succ_ne_zero i)) (mem_range_self p) ⟨_, φ.injective he⟩
    obtain ⟨ψ, δ, hψ, hδ, hψ'⟩ := ih (T := fun i => T i.succ) (U := fun i => φ ∘ U i.succ)
      (fun i => hT _) (fun i => hφ.circleTube (hU _))
      (fun i j hij => hdT fun e => hij (Fin.succ_injective _ e))
      (fun i j hij => by
        show Disjoint (range (φ ∘ U i.succ)) (range (φ ∘ U j.succ))
        rw [range_comp, range_comp]
        exact disjoint_image_of_injective φ.injective
          (hdU fun e => hij (Fin.succ_injective _ e)))
      hO' hTO' hUO' fun u hu i => by
        obtain ⟨v, hv⟩ := isSpinOn_of_compl_core hO (hT 0) (range_subset_iff.2 (hTO 0)) ⟨u, hu⟩
        rw [apply_frameLoop_restrict sdiff_subset hv hu, apply_frameLoop_restrict sdiff_subset hv hu,
          hval v hv i.succ]
        exact (apply_frameLoop_map hO hv hφ (hU i.succ) fun θ => hUO _ (0, θ)).symm
    obtain ⟨-, C, hC, hCO, hCfix⟩ := id hψ
    obtain ⟨η, hη, hηC⟩ := exists_width_disjoint (hT 0) hC
      (disjoint_left.2 fun z hz => (hCO hz).2)
    refine ⟨φ.trans ψ, min δ (min ε η), hφ.trans (hψ.mono sdiff_subset),
      lt_min hδ (lt_min hε hη), Fin.cases (fun p hp => ?_) fun i p hp => ?_⟩
    · show ψ (φ (U 0 p)) = T 0 p
      rw [hφ0 p (hp.trans ((min_le_right _ _).trans (min_le_left _ _)))]
      exact hCfix _ (hηC p (hp.trans ((min_le_right _ _).trans (min_le_right _ _))))
    · exact hψ' i p (hp.trans (min_le_left _ _))

end SimplyConnectedFour

end
