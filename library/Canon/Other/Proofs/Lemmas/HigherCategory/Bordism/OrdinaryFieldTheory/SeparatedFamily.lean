import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EndsExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddedFamilyNear
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Families made embeddings away from the ends

A family of maps of a bordism which is injective and immersive where a cutoff vanishes becomes one
of embeddings once the cutoff, and the cutoff times an embedding of the bordism, are written into
fresh coordinates.

## Main definitions

* `Canon.Bordism.untruncate`: a point of `ℝ^R × ℝ` as one of `ℝ^∞ × ℝ`.

## Main results

* `Canon.Bordism.exists_separatedFamily`, `Canon.Bordism.exists_endsCutoff`,
  `Canon.Bordism.exists_collar_subset`, `Canon.Bordism.exists_width`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N Z : ClosedManifold d} {W : UnorientedBordism M N}

/-- A point of `ℝ^R × ℝ` as one of `ℝ^∞ × ℝ`. -/
def untruncate (R : ℕ) (q : (Fin R → ℝ) × ℝ) : (ℕ → ℝ) × ℝ :=
  (extendByZero q.1, q.2)

/-- Cutting off undoes extension by zero. -/
@[simp]
theorem truncate_untruncate (R : ℕ) (q : (Fin R → ℝ) × ℝ) : truncate R (untruncate R q) = q := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp [truncate, untruncate, extendByZero]

/-- Beyond the bound the extension by zero vanishes. -/
theorem untruncate_eq_zero (R : ℕ) (q : (Fin R → ℝ) × ℝ) {j : ℕ} (h : R ≤ j) :
    (untruncate R q).1 j = 0 := by
  simp [untruncate, extendByZero, not_lt.2 h]

/-- Extension by zero undoes cutting off where the cut coordinates vanish. -/
theorem untruncate_truncate {R : ℕ} {q : (ℕ → ℝ) × ℝ} (h : ∀ j, R ≤ j → q.1 j = 0) :
    untruncate R (truncate R q) = q := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < R
  · simp [truncate, untruncate, extendByZero, hj]
  · simp [truncate, untruncate, extendByZero, hj, h j (not_lt.1 hj)]

/-- A bordism has an injective immersion into some finitely many coordinates of `ℝ^∞`. -/
theorem exists_coordinates (W : UnorientedBordism M N) :
    ∃ (K : ℕ) (J : W.carrier → ℕ → ℝ), (∀ w j, K ≤ j → J w j = 0) ∧ Injective J ∧
      ContMDiff (collarModel d) 𝓘(ℝ, Fin K → ℝ) ∞ (fun w (j : Fin K) ↦ J w j) ∧
      ∀ w, Injective
        (mfderiv (collarModel d) 𝓘(ℝ, Fin K → ℝ) (fun w (j : Fin K) ↦ J w j) w) := by
  obtain ⟨n, e, he, hec, hed⟩ :=
    exists_embedding_euclidean_of_compact (I := collarModel d) (M := W.carrier)
  set L := (EuclideanSpace.equiv (Fin n) ℝ)
  set J : W.carrier → ℕ → ℝ := fun w j ↦ if h : j < n then L (e w) ⟨j, h⟩ else 0
  have hJe : (fun w (j : Fin n) ↦ J w j) = L ∘ e := by
    funext w j
    simp [J]
  refine ⟨n, J, fun w j hj ↦ dif_neg (not_lt.2 hj), fun v w h ↦ hec.injective (L.injective ?_),
    ?_, fun w ↦ ?_⟩
  · funext j
    simpa [J] using congrFun h j
  · rw [hJe]
    exact L.contDiff.contMDiff.comp he
  · rw [hJe, mfderiv_comp w L.differentiableAt.mdifferentiableAt
      ((he w).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
    exact L.injective.comp (hed w)

/-- A family which is injective and immersive where a weight vanishes, and everywhere at the
parameters at which the weight vanishes, becomes a family of embeddings which agrees with it
where the weight vanishes and has the same times. -/
theorem exists_separatedFamily {R : ℕ} {G : ℝ × W.carrier → (Fin R → ℝ) × ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G) {K : Set ℝ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {χ : W.carrier → ℝ}
    (hχ : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ χ)
    (hinj : ∀ t ∈ K, InjOn (fun w ↦ G (t, w)) {w | a t * χ w = 0})
    (hd : ∀ t ∈ K, ∀ w, a t * χ w = 0 →
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (fun v ↦ G (t, v)) w)) :
    ∃ (R' : ℕ) (F : ℝ → W.carrier → (ℕ → ℝ) × ℝ), (∀ t w j, R' ≤ j → (F t w).1 j = 0) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R' → ℝ) × ℝ) ∞
        (fun q : ℝ × W.carrier ↦ truncate R' (F q.1 q.2)) ∧
      (∀ t ∈ K, IsImmersedIn W R' (F t) ∧ Injective (F t)) ∧
      (∀ t w, a t * χ w = 0 → F t w = untruncate R (G (t, w))) ∧
      ∀ t w, (F t w).2 = (G (t, w)).2 := by
  obtain ⟨k, J, hJ, hJi, hJs, hJd⟩ := exists_coordinates W
  set f : ℝ → W.carrier → (ℕ → ℝ) × ℝ := fun t w ↦ untruncate R (G (t, w))
  have hf : ∀ t w j, R ≤ j → (f t w).1 j = 0 := fun t w j hj ↦ untruncate_eq_zero R _ hj
  set ρ : ℝ → W.carrier → ℝ := fun t w ↦ a t * χ w
  set F : ℝ → W.carrier → (ℕ → ℝ) × ℝ := fun t ↦ freshPerturb R (f t) (weighted (ρ t) J)
  have hρt : ∀ t, ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ (ρ t) := fun t ↦
    ((contDiff_const (c := a t)).mul contDiff_id).contMDiff.comp hχ
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × W.carrier ↦ ρ q.1 q.2 :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ x.1 * x.2).contMDiff.comp
      ((ha.contMDiff.comp contMDiff_fst).prodMk_space (hχ.comp contMDiff_snd))
  have hft : ∀ t, truncate R ∘ f t = fun w ↦ G (t, w) := fun t ↦ funext fun w ↦ by simp [f]
  have hfs : ∀ t, ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ f t) :=
    fun t ↦ (hG.comp (contMDiff_const.prodMk contMDiff_id)).congr fun w ↦ congrFun (hft t) w
  have hfd : ∀ t ∈ K, ∀ w, ρ t w = 0 →
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (truncate R ∘ f t) w) := by
    intro t ht w hw
    rw [hft]
    exact hd t ht w hw
  refine ⟨R + (k + 1), F, fun t w j hj ↦ freshPerturb_weighted_eq_zero hJ w hj, ?_,
    fun t ht ↦ ⟨isImmersedIn_freshPerturb (hfs t) hJ hJs (hρt t) hJd (hfd t ht),
      injective_freshPerturb hJi (hf t) fun v hv w hw h ↦
        hinj t ht hv hw (by simpa [f] using congrArg (truncate R) h)⟩,
    fun t w h ↦ freshPerturb_weighted_of_eq_zero (hf t) h, fun t w ↦ rfl⟩
  rw [contMDiff_prod_module_iff]
  refine ⟨contMDiff_pi_space.2 fun j ↦ ?_,
    (((contMDiff_prod_module_iff _).1 hG).2).congr fun q ↦ by
      simp [F, f, truncate, untruncate, extendByZero, freshPerturb]⟩
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · refine ((contMDiff_pi_space.1 (contDiff_fst.contMDiff.comp hG)) i).congr fun q ↦ ?_
    simp [F, f, truncate, untruncate, extendByZero, freshPerturb]
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine hρ.congr fun q ↦ ?_
      simp [F, truncate, freshPerturb, weighted]
    · refine ((contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ x.1 * x.2
        ).contMDiff.comp (hρ.prodMk_space
          ((contMDiff_pi_space.1 hJs i).comp contMDiff_snd))).congr fun q ↦ ?_
      simp [F, truncate, freshPerturb, weighted]

/-- A cutoff vanishing exactly on the collars up to a given height. -/
theorem exists_endsCutoff (W : UnorientedBordism M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : W.carrier → ℝ, ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ χ ∧
      ∀ w, χ w = 0 ↔ (∃ p, halfLineCoord p.2 ≤ δ ∧ W.inCollar p = w) ∨
        ∃ p, halfLineCoord p.2 ≤ δ ∧ W.outCollar p = w := by
  set f : M.Collar → ℝ := fun p ↦ endCutoff (halfLineCoord p.2 / (4 * δ))
  set g : N.Collar → ℝ := fun p ↦ endCutoff (halfLineCoord p.2 / (4 * δ))
  have hs : ∀ Z : ClosedManifold d, ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × Z.Collar ↦ endCutoff (halfLineCoord q.2.2 / (4 * δ)) := fun Z ↦
    (contDiff_endCutoff.comp (contDiff_id.div_const _)).contMDiff.comp
      (contMDiff_halfLineCoord.comp (contMDiff_snd.comp contMDiff_snd))
  have h0 : ∀ s : ℝ, 2 * δ ≤ s → endCutoff (s / (4 * δ)) = 0 := fun s hs ↦
    endCutoff_eq_zero ((le_div_iff₀ (by positivity)).2 (by linarith))
  have hone : ∀ s : ℝ, endCutoff (s / (4 * δ)) = 1 ↔ s ≤ δ := fun s ↦ by
    rw [endCutoff, sub_eq_self, Real.smoothTransition.zero_iff_nonpos, sub_nonpos,
      show 4 * (s / (4 * δ)) = s / δ by field_simp, div_le_one hδ]
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × W.carrier ↦ endsExtend W f g q.2 :=
    contMDiff_endsExtend (f := fun _ ↦ f) (g := fun _ ↦ g) (hs M) (hs N)
      (fun _ p hp ↦ h0 _ hp) (fun _ p hp ↦ h0 _ hp)
  refine ⟨fun w ↦ 1 - endsExtend W f g w,
    (contDiff_const.sub contDiff_id).contMDiff.comp
      (hE.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)), fun w ↦ ?_⟩
  rw [sub_eq_zero, eq_comm]
  by_cases hi : w ∈ range W.inCollar
  · obtain ⟨p, rfl⟩ := hi
    rw [endsExtend_inCollar, hone]
    refine ⟨fun h ↦ .inl ⟨p, h, rfl⟩, ?_⟩
    rintro (⟨q, hq, he⟩ | ⟨q, -, he⟩)
    · rwa [← W.isOpenEmbedding_inCollar.injective he]
    · exact absurd ⟨p, he.symm⟩ (disjoint_right.1 W.disjoint_collars ⟨q, rfl⟩)
  by_cases ho : w ∈ range W.outCollar
  · obtain ⟨p, rfl⟩ := ho
    rw [endsExtend_outCollar, hone]
    refine ⟨fun h ↦ .inr ⟨p, h, rfl⟩, ?_⟩
    rintro (⟨q, -, he⟩ | ⟨q, hq, he⟩)
    · exact absurd ⟨q, he⟩ hi
    · rwa [← W.isOpenEmbedding_outCollar.injective he]
  rw [endsExtend_of_notMem hi ho]
  refine ⟨fun h ↦ absurd h zero_ne_one, ?_⟩
  rintro (⟨q, -, he⟩ | ⟨q, -, he⟩)
  · exact absurd ⟨q, he⟩ hi
  · exact absurd ⟨q, he⟩ ho

/-- An open set containing the zero section of a collar contains it up to some height. -/
theorem exists_collar_subset {c : Z.Collar → W.carrier} (hc : Continuous c) {U : Set W.carrier}
    (hU : IsOpen U) (h0 : ∀ z, c (z, 0) ∈ U) :
    ∃ δ > 0, ∀ p, halfLineCoord p.2 ≤ δ → c p ∈ U := by
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (s := (univ : Set Z.carrier))
    isCompact_univ (t := {(0 : EuclideanHalfSpace 1)}) isCompact_singleton
    (hU.preimage hc) (by rintro ⟨z, s⟩ ⟨-, rfl⟩; exact h0 z)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
    ((continuous_halfLineMk.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (hB.mem_nhds (show halfLineMk 0 ∈ B by
        rw [show halfLineMk 0 = 0 from halfLineCoord_injective (by simp)]
        exact hB0 rfl)))
  refine ⟨ε / 2, by positivity, fun p hp ↦ hAB ⟨hA (mem_univ _), ?_⟩⟩
  rw [← halfLineMk_coord p.2]
  refine hεB (show halfLineCoord p.2 ∈ Metric.ball (0 : ℝ) ε from ?_)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]
  linarith

/-- A continuous function positive on a compact set for a compact set of parameters has a
positive lower bound there. -/
theorem exists_width {X : Type*} [TopologicalSpace X] {h : ℝ × X → ℝ} (hh : Continuous h)
    {K : Set ℝ} (hK : IsCompact K) {C : Set X} (hC : IsCompact C)
    (hpos : ∀ t ∈ K, ∀ x ∈ C, 0 < h (t, x)) : ∃ η > 0, ∀ t ∈ K, ∀ x ∈ C, η ≤ h (t, x) := by
  obtain ⟨η, hη, hle⟩ := (hK.prod hC).exists_forall_le' hh.continuousOn
    (fun q hq ↦ hpos q.1 hq.1 q.2 hq.2)
  exact ⟨η, hη, fun t ht x hx ↦ hle _ ⟨ht, hx⟩⟩

end Canon.Bordism
