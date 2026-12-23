import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Lipschitz
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.UnitInterval

/-!
# Motions of straight complexes by piecewise affine homeomorphisms

A straight complex in a finite-dimensional space is a finite set of simplices on named vertices,
two of which meet only in the face on their common vertices; a straight graph is one of
dimension one. A function given at the vertices extends from the simplices to a piecewise affine
Lipschitz function of bounded support, so every small displacement of the vertices is induced by
a piecewise affine perturbation of the identity. Hence a continuous motion of straight complexes
is induced by a piecewise affine homeomorphism of space of bounded support, and such a
homeomorphism is isotopic to the identity through homeomorphisms.

## Main results

* `Canon.IsStraightComplex.exists_interpolation`: extending functions given at the vertices.
* `Canon.IsPiecewiseAffineOn.homeomorph_symm`: inverses of piecewise affine homeomorphisms.
* `Canon.complexCarries_of_motion`: motions of complexes are induced by homeomorphisms of space.
* `Canon.exists_isotopy_of_eq_id_off_bounded`: the Alexander trick.
-/

open Set Filter
open scoped Topology NNReal

namespace Canon

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplices `Γ` at the positions `p` form a straight complex: distinct vertices are at
distinct places, the vertices of each simplex are independent, and two simplices meet only in the
face on their common vertices. -/
structure IsStraightComplex (Γ : Finset (Finset V)) (p : V → E) : Prop where
  injective : Function.Injective p
  independent : ∀ σ ∈ Γ, AffineIndependent ℝ fun v : σ => p v
  meet : ∀ σ ∈ Γ, ∀ τ ∈ Γ, σ ≠ τ →
    convexHull ℝ (p '' σ) ∩ convexHull ℝ (p '' τ) ⊆ convexHull ℝ (p '' (σ ∩ τ : Set V))

/-- A piecewise affine homeomorphism of space, the identity outside a bounded set, carries each
simplex of `Γ` at the positions `p` affinely to the same simplex at the positions `q`. -/
def ComplexCarries (Γ : Finset (Finset V)) (p q : V → E) : Prop :=
  ∃ G : E ≃ₜ E, IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
    (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧
    ∀ σ ∈ Γ, ∀ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
      G (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v • q v

/-- Two vertices at distinct places are independent. -/
theorem affineIndependent_image_pair [DecidableEq V] {p : V → E} {a b : V} (h : p a ≠ p b) :
    AffineIndependent ℝ fun v : ({a, b} : Finset V) => p v := by
  have hab : b ≠ a := fun e => h (e ▸ rfl)
  let e : ({a, b} : Finset V) ↪ Fin 2 := ⟨fun v => if v.1 = a then 0 else 1, fun v w hvw => by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all⟩
  refine (congrArg (AffineIndependent ℝ) (funext fun v => ?_)).mp
    ((affineIndependent_of_ne ℝ h).comp_embedding e)
  obtain ⟨v, hv⟩ := v
  change ![p a, p b] (if v = a then 0 else 1) = p v
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [hab]

/-- An affine function of a combination of total weight one. -/
theorem affine_apply_sum (g : E →ᴬ[ℝ] ℝ) (σ : Finset V) {w : V → ℝ} (hw : ∑ v ∈ σ, w v = 1)
    (p : V → E) : g (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v * g (p v) := by
  simpa using affine_map_finsetSum g σ hw p

section Functions

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A continuous affine function is Lipschitz. -/
theorem exists_lipschitzWith_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E →ᴬ[ℝ] F) : ∃ K : ℝ≥0, LipschitzWith K g :=
  ⟨‖g.contLinear‖₊, LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, congrFun g.decomp x, congrFun g.decomp y]
    simpa using g.contLinear.le_opNorm (x - y)⟩

omit [FiniteDimensional ℝ E] in
/-- The largest of finitely many affine functions is piecewise affine and Lipschitz. -/
theorem exists_lipschitzWith_sup {ι : Type*} [Fintype ι] [Nonempty ι] (l : ι → E →ᴬ[ℝ] ℝ) :
    IsPiecewiseAffineOn (fun x => Finset.univ.sup' Finset.univ_nonempty fun i => l i x) univ ∧
      ∃ K : ℝ≥0, LipschitzWith K fun x =>
        Finset.univ.sup' Finset.univ_nonempty fun i => l i x := by
  have key := Finset.sup'_induction (p := fun f : E → ℝ =>
      IsPiecewiseAffineOn f univ ∧ ∃ K : ℝ≥0, LipschitzWith K f) Finset.univ_nonempty
    (fun i => (l i : E → ℝ))
    (fun f hf g hg => ⟨hf.1.max hg.1, _, hf.2.choose_spec.max hg.2.choose_spec⟩)
    fun i _ => ⟨isPiecewiseAffineOn_continuousAffineMap _ _, exists_lipschitzWith_affine _⟩
  have e : (Finset.univ.sup' Finset.univ_nonempty fun i => (l i : E → ℝ)) =
      fun x => Finset.univ.sup' Finset.univ_nonempty fun i => l i x :=
    funext fun x => Finset.sup'_apply _ _ x
  exact e ▸ key

/-- An independent simplex is where its coordinates are non-negative and finitely many further
affine functions, which vanish on it, are zero. -/
theorem exists_simplex_functions {σ : Finset V} {p : V → E}
    (h : AffineIndependent ℝ fun v : σ => p v) :
    ∃ (coord : V → E →ᴬ[ℝ] ℝ) (n : ℕ) (κ : Fin n → E →ᴬ[ℝ] ℝ),
      (∀ v ∈ σ, coord v (p v) = 1) ∧ (∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → coord v (p w) = 0) ∧
      (∀ k, ∀ v ∈ σ, κ k (p v) = 0) ∧
      ∀ x, (∀ v ∈ σ, 0 ≤ coord v x) → (∀ k, κ k x = 0) → x ∈ convexHull ℝ (p '' σ) := by
  classical
  have hinj : ∀ v ∈ σ, ∀ w ∈ σ, p v = p w → v = w := fun v hv w hw e =>
    congrArg Subtype.val (h.injective (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) e)
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top h.range
  have hst' : ∀ v ∈ σ, p v ∈ t := fun v hv => hst ⟨⟨v, hv⟩, rfl⟩
  have := (finite_set_of_fin_dim_affineIndependent ℝ ht).fintype
  let b : AffineBasis t ℝ E := ⟨fun x => x, ht, by rwa [Subtype.range_coe_subtype, ofPred_mem_eq]⟩
  let A : t → E →ᴬ[ℝ] ℝ := fun i => ⟨b.coord i, continuous_barycentric_coord b i⟩
  let eι := Fintype.equivFin {i : t // (i : E) ∉ p '' σ}
  refine ⟨fun v => if hv : v ∈ σ then A ⟨p v, hst' v hv⟩ else 0, _,
    fun k => A (eι.symm k).1, fun v hv => ?_, fun v hv w hw hvw => ?_, fun k v hv => ?_,
    fun x hc hk => ?_⟩
  · simp only [dif_pos hv]
    exact b.coord_apply_eq ⟨p v, hst' v hv⟩
  · simp only [dif_pos hv]
    exact b.coord_apply_ne (i := ⟨p v, hst' v hv⟩) (j := ⟨p w, hst' w hw⟩)
      fun e => hvw (hinj v hv w hw (congrArg Subtype.val e))
  · exact b.coord_apply_ne (j := ⟨p v, hst' v hv⟩) fun e =>
      (eι.symm k).2 ⟨v, hv, (congrArg Subtype.val e).symm⟩
  · have hzero : ∀ i : t, (i : E) ∉ p '' σ → b.coord i x = 0 := fun i hi =>
      by simpa [A, eι] using hk (eι ⟨i, hi⟩)
    have hfilter : ∀ (f : t → E), (∀ i : t, (i : E) ∉ p '' σ → f i = 0) →
        ∑ i ∈ Finset.univ.filter (fun i : t => (i : E) ∈ p '' σ), f i = ∑ i, f i := fun f hf =>
      Finset.sum_filter_of_ne fun i _ hi => by_contra fun hn => hi (hf i hn)
    rw [← b.linear_combination_coord_eq_self x, ← hfilter _ fun i hi => by simp [hzero i hi]]
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_filter.1 hi).2
    · obtain ⟨v, hv, hvi⟩ := (Finset.mem_filter.1 hi).2
      have := hc v hv
      simp only [Finset.mem_coe.1 hv, ↓reduceDIte,
        show (⟨p v, hst' v hv⟩ : t) = i from Subtype.ext hvi] at this
      exact this
    · rw [Finset.sum_filter_of_ne fun i _ hi => by_contra fun hn => hi (hzero i hn)]
      exact b.sum_coord_apply_eq_one x

/-- If a point of one simplex of a straight complex lies in another, its weights at the vertices
outside the other are zero. -/
theorem IsStraightComplex.weight_eq_zero_of_mem {Γ : Finset (Finset V)} {p : V → E}
    (hΓ : IsStraightComplex Γ p) {σ τ : Finset V} (hσ : σ ∈ Γ) (hτ : τ ∈ Γ) {w : V → ℝ}
    (hw : ∀ v ∈ τ, 0 ≤ w v) (hw1 : ∑ v ∈ τ, w v = 1)
    (hmem : ∑ v ∈ τ, w v • p v ∈ convexHull ℝ (p '' σ)) {u : V} (huτ : u ∈ τ) (huσ : u ∉ σ) :
    w u = 0 := by
  classical
  obtain ⟨coord, -, -, hone, hzero, -, -⟩ := exists_simplex_functions (hΓ.independent τ hτ)
  have hcap := hΓ.meet σ hσ τ hτ (fun e => huσ (e ▸ huτ)) ⟨hmem, (convex_convexHull ℝ _).sum_mem
    hw hw1 fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
  refine le_antisymm ?_ (hw u huτ)
  have hle : coord u (∑ v ∈ τ, w v • p v) ≤ 0 := by
    refine convexHull_min (t := coord u ⁻¹' Iic 0) ?_ ?_ hcap
    · rintro _ ⟨v, ⟨hvσ, hvτ⟩, rfl⟩
      exact (hzero u huτ v hvτ fun e => huσ (e ▸ hvσ)).le
    · exact (convex_Iic (0 : ℝ)).affine_preimage (coord u : E →ᵃ[ℝ] ℝ)
  rwa [affine_apply_sum _ _ hw1, Finset.sum_eq_single u (fun v hv hvu => by
    rw [hzero u huτ v hv hvu.symm, mul_zero]) fun h => absurd huτ h, hone u huτ, mul_one] at hle

omit [FiniteDimensional ℝ E] in
/-- Finitely many functions of the vertices of a simplex, one of which is positive at each of its
points, have a common positive lower bound on the cone over it. -/
theorem exists_pos_mul_sum_le {ι : Type*} (J : Finset ι) (T : Finset V) (g : ι → V → ℝ)
    (h : ∀ a : V → ℝ, (∀ v ∈ T, 0 ≤ a v) → ∑ v ∈ T, a v = 1 →
      ∃ o ∈ J, 0 < ∑ v ∈ T, a v * g o v) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : V → ℝ, (∀ v ∈ T, 0 ≤ w v) → 0 < ∑ v ∈ T, w v →
      ∃ o ∈ J, (∑ v ∈ T, w v) * m ≤ ∑ v ∈ T, w v * g o v := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · refine ⟨1, one_pos, fun w hw h0 => ?_⟩
    obtain ⟨o, ho, -⟩ := h (fun v => w v / ∑ v ∈ T, w v) (fun v hv => div_nonneg (hw v hv) h0.le)
      (by rw [← Finset.sum_div, div_self h0.ne'])
    simp at ho
  obtain ⟨m, hm0, hm⟩ := (isCompact_stdSimplex ℝ T).exists_forall_le' (a := 0)
    (f := fun a : T → ℝ => J.sup' hJ fun o => ∑ v : T, a v * g o v)
    (Continuous.finset_sup'_apply hJ fun o _ => by fun_prop).continuousOn fun a ha => by
      obtain ⟨o, ho, hpos⟩ := h (fun v => if h : v ∈ T then a ⟨v, h⟩ else 0)
        (fun v hv => by simp [hv, ha.1]) (by rw [← ha.2, ← T.sum_coe_sort]; simp)
      refine (Finset.lt_sup'_iff _).2 ⟨o, ho, ?_⟩
      rw [← T.sum_coe_sort] at hpos
      simpa using hpos
  refine ⟨m, hm0, fun w hw h0 => ?_⟩
  have h1 := hm (fun v : T => w v / ∑ v ∈ T, w v) ⟨fun v => div_nonneg (hw v v.2) h0.le, by
    rw [← Finset.sum_div, T.sum_coe_sort w, div_self h0.ne']⟩
  obtain ⟨o, ho, ho'⟩ := (Finset.le_sup'_iff _).1 h1
  rw [T.sum_coe_sort fun v => w v / (∑ v ∈ T, w v) * g o v] at ho'
  refine ⟨o, ho, (mul_le_mul_of_nonneg_left ho' h0.le).trans_eq ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by field_simp

/-- For each bound there is a non-negative piecewise affine Lipschitz function of bounded
support that is at least `1` on the ball of that radius. -/
theorem exists_bump (r : ℝ) : ∃ (b : E → ℝ) (R : ℝ), IsPiecewiseAffineOn b univ ∧
    (∃ K : ℝ≥0, LipschitzWith K b) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, ‖x‖ ≤ r → 1 ≤ b x) ∧
      ∀ x, R < ‖x‖ → b x = 0 := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] Fin n → ℝ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let ξ : Option (Fin n × Bool) → E →ᴬ[ℝ] ℝ := fun o => o.elim (ContinuousAffineMap.const ℝ E 0)
    fun p => ((if p.2 then 1 else -1 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) p.1).comp
      (L : E →L[ℝ] Fin n → ℝ)).toContinuousAffineMap
  set N : E → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty fun o => ξ o x
  have hN : ∀ x, N x = ‖L x‖ := fun x => by
    refine le_antisymm (Finset.sup'_le _ _ fun o _ => ?_) ((pi_norm_le_iff_of_nonneg
      (Finset.le_sup'_of_le _ (Finset.mem_univ none) (by simp [ξ]))).2 fun i => ?_)
    · rcases o with _ | ⟨i, c⟩
      · simp [ξ]
      · refine le_trans ?_ ((norm_le_pi_norm (L x) i).trans' le_rfl)
        cases c <;> simp [ξ, Real.norm_eq_abs, le_abs_self, neg_le_abs]
    · rw [Real.norm_eq_abs, abs_le']
      exact ⟨Finset.le_sup'_of_le _ (Finset.mem_univ (some (i, true))) (by simp [ξ]),
        Finset.le_sup'_of_le _ (Finset.mem_univ (some (i, false))) (by simp [ξ])⟩
  obtain ⟨hPA, K, hK⟩ := exists_lipschitzWith_sup ξ
  set ρ : ℝ := ‖(L : E →L[ℝ] Fin n → ℝ)‖ * max r 0 + 1
  refine ⟨fun x => max 0 (ρ - N x), ‖(L.symm : (Fin n → ℝ) →L[ℝ] E)‖ * ρ, ?_, ⟨K, ?_⟩,
    fun x => le_max_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E 0) univ).congr
      fun _ _ => rfl).max (((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ ℝ ρ - ContinuousAffineMap.id ℝ ℝ) univ).comp hPA
          (mapsTo_univ _ _)).congr fun x _ => by simp [N])
  · refine LipschitzWith.of_dist_le_mul fun x y => le_trans ?_ (hK.dist_le_mul x y)
    simp only [Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp [abs_sub_comm (N x) (N y), N])
  · refine le_max_of_le_right ?_
    have : ‖L x‖ ≤ ‖(L : E →L[ℝ] Fin n → ℝ)‖ * max r 0 :=
      ((L : E →L[ℝ] Fin n → ℝ).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _))
    rw [hN]
    linarith
  · refine max_eq_left (sub_nonpos.2 (le_of_not_gt fun hlt => hx.not_ge ?_))
    rw [hN] at hlt
    have := (L.symm : (Fin n → ℝ) →L[ℝ] E).le_opNorm (L x)
    simp only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _))

variable {Γ : Finset (Finset V)} {p : V → E}

/-- A function given at the vertices of a straight complex is interpolated over the simplices by a
piecewise affine Lipschitz function of bounded support. -/
theorem IsStraightComplex.exists_interpolation (hΓ : IsStraightComplex Γ p) (c : V → ℝ) :
    ∃ f : E → ℝ, IsPiecewiseAffineOn f univ ∧ (∃ K : ℝ≥0, LipschitzWith K f) ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0) ∧
      ∀ σ ∈ Γ, ∀ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
        f (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v * c v := by
  classical
  choose coord n κ hone hzero hκ hmem using fun σ : {σ // σ ∈ Γ} =>
    exists_simplex_functions (hΓ.independent _ σ.2)
  have hcoord : ∀ (σ : {σ // σ ∈ Γ}), ∀ v ∈ σ.1, ∀ u ∈ σ.1,
      coord σ v (p u) = if v = u then 1 else 0 := fun σ v hv u hu => by
    rcases eq_or_ne v u with rfl | hne
    · rw [if_pos rfl, hone σ v hv]
    · rw [if_neg hne, hzero σ v hv u hu hne]
  -- the interpolation on the affine hull of a simplex and the functions measuring the distance
  let A : {σ // σ ∈ Γ} → E →ᴬ[ℝ] ℝ := fun σ => ∑ v ∈ σ.1, c v • coord σ v
  have hA : ∀ (σ : {σ // σ ∈ Γ}), ∀ u ∈ σ.1, A σ (p u) = c u := fun σ u hu => by
    rw [show A σ (p u) = ∑ v ∈ σ.1, c v * coord σ v (p u) from
      map_sum ({ toFun := fun f => f (p u), map_zero' := rfl, map_add' := fun _ _ => rfl } :
        (E →ᴬ[ℝ] ℝ) →+ ℝ) _ _,
      Finset.sum_congr rfl fun v hv => congrArg (c v * ·) (hcoord σ v hv u hu)]
    simp [hu]
  let I' := fun σ : {σ // σ ∈ Γ} => Option ({v // v ∈ σ.1} ⊕ (Fin (n σ) × Bool))
  let l : ∀ σ, I' σ → E →ᴬ[ℝ] ℝ := fun σ o => o.elim (ContinuousAffineMap.const ℝ E 0)
    (Sum.elim (fun v => -coord σ v) fun k => (if k.2 then (1 : ℝ) else -1) • κ σ k.1)
  have hneg : ∀ σ x, (∀ i, l σ i x ≤ 0) →
      (∀ v ∈ σ.1, 0 ≤ coord σ v x) ∧ ∀ k, κ σ k x = 0 := fun σ x h =>
    ⟨fun v hv => by simpa [l] using h (some (.inl ⟨v, hv⟩)),
      fun k => le_antisymm (by simpa [l] using h (some (.inr (k, true))))
        (by simpa [l] using h (some (.inr (k, false))))⟩
  have hsimplex : ∀ (σ : {σ // σ ∈ Γ}) (w : V → ℝ), (∀ v ∈ σ.1, 0 ≤ w v) →
      ∑ v ∈ σ.1, w v = 1 → ∑ v ∈ σ.1, w v • p v ∈ convexHull ℝ (p '' σ.1) := fun σ w hw h1 =>
    (convex_convexHull ℝ _).sum_mem hw h1 fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  set d : {σ // σ ∈ Γ} → E → ℝ := fun σ y =>
    Finset.univ.sup' Finset.univ_nonempty fun i => l σ i y
  have hd0 : ∀ σ y, 0 ≤ d σ y := fun σ y =>
    Finset.le_sup'_of_le _ (Finset.mem_univ none) (by simp [l])
  have pair : ∀ σ τ : {σ // σ ∈ Γ}, ∃ M, 0 ≤ M ∧ ∀ w : V → ℝ, (∀ v ∈ τ.1, 0 ≤ w v) →
      ∑ v ∈ τ.1, w v = 1 →
        A σ (∑ v ∈ τ.1, w v • p v) - A τ (∑ v ∈ τ.1, w v • p v) ≤
          M * d σ (∑ v ∈ τ.1, w v • p v) := by
    intro σ τ
    set T := τ.1 \ σ.1
    set S := τ.1 ∩ σ.1
    -- the functions vanishing on the common face
    have hvan : ∀ (o : I' σ), (∀ v ∈ S, l σ o (p v) = 0) → ∀ w : V → ℝ, ∑ v ∈ τ.1, w v = 1 →
        l σ o (∑ v ∈ τ.1, w v • p v) = ∑ v ∈ T, w v * l σ o (p v) := fun o ho w hw => by
      rw [affine_apply_sum _ _ hw, ← Finset.sum_inter_add_sum_sdiff τ.1 σ.1]
      simp [Finset.sum_eq_zero fun v hv => mul_eq_zero_of_right (w v) (ho v hv), S, T]
    let J := Finset.univ.filter fun o : I' σ => ∀ v ∈ S, l σ o (p v) = 0
    have hJ : J.Nonempty := ⟨none, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => by simp [l]⟩⟩
    have hdis : ∀ a : V → ℝ, (∀ v ∈ T, 0 ≤ a v) → ∑ v ∈ T, a v = 1 →
        ∃ o ∈ J, 0 < ∑ v ∈ T, a v * l σ o (p v) := by
      intro a ha ha1
      by_contra hcon
      push Not at hcon
      have hz : ∀ (g : E →ᴬ[ℝ] ℝ), g (∑ v ∈ T, a v • p v) = ∑ v ∈ T, a v * g (p v) :=
        fun g => affine_apply_sum g T ha1 p
      set z := ∑ v ∈ T, a v • p v
      have hκz : ∀ k, κ σ k z = 0 := fun k => by
        have hk : ∀ b, some (.inr (k, b)) ∈ J := fun b => Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun v hv => by
            cases b <;> simp [l, hκ σ k v (Finset.mem_inter.1 hv).2]⟩
        have h1 := hcon _ (hk true)
        have h2 := hcon _ (hk false)
        simp [l] at h1 h2
        rw [hz]
        linarith
      have hcz : ∀ v ∈ σ.1, v ∉ S → 0 ≤ coord σ v z := fun v hv hvS => by
        have h1 := hcon (some (.inl ⟨v, hv⟩)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun u hu => by
            have hne : v ≠ u := fun e => hvS (e ▸ hu)
            simp [l, hzero σ v hv u (Finset.mem_inter.1 hu).2 hne]⟩)
        simp [l] at h1
        rw [hz]
        exact h1
      obtain ⟨u, huT, hua⟩ : ∃ u ∈ T, 0 < a u := by
        by_contra h
        push Not at h
        linarith [Finset.sum_nonpos h]
      have huτ := Finset.mem_sdiff.1 huT
      have mkw : ∀ r : ℝ, 0 < r → r ≤ 1 → (S = ∅ → r = 1) →
          (∀ v ∈ S, 0 ≤ (1 - r) / S.card + r * coord σ v z) → False := by
        intro r hr hr1 hempty hS
        have hr0 := hr.le
        let w : V → ℝ := fun v =>
          if v ∈ S then (1 - r) / S.card else if v ∈ T then r * a v else 0
        have hdisj : ∀ v ∈ T, v ∉ S := fun v hv h =>
          (Finset.mem_sdiff.1 hv).2 (Finset.mem_inter.1 h).2
        have hw0 : ∀ v ∈ τ.1, 0 ≤ w v := fun v _ => by
          simp only [w]
          split_ifs with h1 h2
          · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
          · exact mul_nonneg hr0 (ha v h2)
          · exact le_rfl
        have hsumS : ∑ v ∈ S, w v = 1 - r := by
          rw [Finset.sum_congr rfl fun v hv => show w v = (1 - r) / S.card by simp [w, hv],
            Finset.sum_const, nsmul_eq_mul]
          rcases S.eq_empty_or_nonempty with h | h
          · simp [h, hempty h]
          · field_simp [Finset.card_ne_zero.2 h]
        have hsumT : ∀ g : V → ℝ, ∑ v ∈ T, w v * g v = r * ∑ v ∈ T, a v * g v := fun g => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv => by simp [w, hv, hdisj v hv]; ring
        have hw1 : ∑ v ∈ τ.1, w v = 1 := by
          rw [← Finset.sum_inter_add_sum_sdiff τ.1 σ.1, hsumS,
            show ∑ v ∈ T, w v = r by simpa [ha1] using hsumT fun _ => 1]
          ring
        set y := ∑ v ∈ τ.1, w v • p v
        have hy : ∀ g : E →ᴬ[ℝ] ℝ,
            g y = (∑ v ∈ S, (1 - r) / S.card * g (p v)) + r * g z := fun g => by
          rw [affine_apply_sum g _ hw1, ← Finset.sum_inter_add_sum_sdiff τ.1 σ.1, hsumT, hz]
          exact congrArg (· + _) (Finset.sum_congr rfl fun v hv => by simp [w, hv])
        have hyσ : y ∈ convexHull ℝ (p '' σ.1) := by
          refine hmem σ y (fun v hv => ?_) fun k => ?_
          · rw [hy]
            by_cases hvS : v ∈ S
            · rw [Finset.sum_eq_single v (fun u hu huv => by
                rw [hzero σ v hv u (Finset.mem_inter.1 hu).2 huv.symm, mul_zero])
                fun h => absurd hvS h, hone σ v hv, mul_one]
              exact hS v hvS
            · rw [Finset.sum_eq_zero fun u hu => by
                rw [hzero σ v hv u (Finset.mem_inter.1 hu).2 (fun e => hvS (e ▸ hu)), mul_zero],
                zero_add]
              exact mul_nonneg hr0 (hcz v hv hvS)
          · rw [hy, hκz, mul_zero, add_zero]
            exact Finset.sum_eq_zero fun u hu => by
              rw [hκ σ k u (Finset.mem_inter.1 hu).2, mul_zero]
        have hle := hΓ.weight_eq_zero_of_mem σ.2 τ.2 hw0 hw1 hyσ huτ.1 huτ.2
        simp [w, huT, hdisj u huT] at hle
        rcases hle with h | h <;> linarith
      rcases S.eq_empty_or_nonempty with h | h
      · exact mkw 1 zero_lt_one le_rfl (fun _ => rfl) fun v hv => by simp [h] at hv
      · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 ∧
            ∀ v ∈ S, 0 ≤ (1 - r) / S.card + r * coord σ v z :=
          (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr => hr.2).and <|
            (S.eventually_all).2 fun v _ =>
            ((Continuous.tendsto' (by fun_prop) 0 (1 / (S.card : ℝ)) (by simp)).eventually
              (le_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
        obtain ⟨r, ⟨hr1, hr⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
        exact mkw r hr0 hr1.le (fun h' => absurd h' h.ne_empty) hr
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨0, le_rfl, fun w hw hw1 => ?_⟩
      rw [zero_mul, affine_apply_sum _ _ hw1, affine_apply_sum _ _ hw1, sub_nonpos]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [hA τ v hv, hA σ v (by_contra fun h => (Finset.notMem_empty v) (hT ▸
        Finset.mem_sdiff.2 ⟨hv, h⟩))]
    obtain ⟨m, hm0, hm⟩ := exists_pos_mul_sum_le J T (fun o v => l σ o (p v)) hdis
    set C := ∑ v ∈ T, |A σ (p v) - A τ (p v)|
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨C / m, by positivity, fun w hw hw1 => ?_⟩
    set lam := ∑ v ∈ T, w v
    have hwT : ∀ v ∈ T, 0 ≤ w v := fun v hv => hw v (Finset.mem_sdiff.1 hv).1
    have hdiff : A σ (∑ v ∈ τ.1, w v • p v) - A τ (∑ v ∈ τ.1, w v • p v) =
        ∑ v ∈ T, w v * (A σ (p v) - A τ (p v)) := by
      rw [affine_apply_sum _ _ hw1, affine_apply_sum _ _ hw1, ← Finset.sum_sub_distrib,
        ← Finset.sum_inter_add_sum_sdiff τ.1 σ.1, Finset.sum_eq_zero (s := τ.1 ∩ σ.1) fun v hv => by
          rw [hA σ v (Finset.mem_inter.1 hv).2, hA τ v (Finset.mem_inter.1 hv).1, sub_self],
        zero_add]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hdiff]
    have hlamC : ∑ v ∈ T, w v * (A σ (p v) - A τ (p v)) ≤ lam * C := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun v => |A σ (p v) - A τ (p v)|)
          (fun _ _ => abs_nonneg _) hv)) (hwT v hv)
    have hlamD : lam * m ≤ d σ (∑ v ∈ τ.1, w v • p v) := by
      rcases (show 0 ≤ lam from Finset.sum_nonneg hwT).eq_or_lt with h | hlam
      · rw [← h, zero_mul]
        exact hd0 _ _
      obtain ⟨o, ho, ho'⟩ := hm w hwT hlam
      refine ho'.trans ((hvan o (Finset.mem_filter.1 ho).2 w hw1).ge.trans ?_)
      exact Finset.le_sup' (fun o => l σ o (∑ v ∈ τ.1, w v • p v)) (Finset.mem_univ o)
    refine hlamC.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    calc lam * C * m = C * (lam * m) := by ring
      _ ≤ C * d σ (∑ v ∈ τ.1, w v • p v) := mul_le_mul_of_nonneg_left hlamD hC
  choose M hM hMb using pair
  set μ := ∑ σ, ∑ τ, M σ τ
  have hμ : ∀ σ τ, M σ τ ≤ μ := fun σ τ =>
    le_trans (Finset.single_le_sum (f := M σ) (fun τ _ => hM σ τ) (Finset.mem_univ τ))
      (Finset.single_le_sum (f := fun σ => ∑ τ, M σ τ)
        (fun σ _ => Finset.sum_nonneg fun τ _ => hM σ τ) (Finset.mem_univ σ))
  rcases isEmpty_or_nonempty {σ // σ ∈ Γ} with hemp | hne
  · exact ⟨fun _ => 0, (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E 0)
      univ).congr fun _ _ => rfl, ⟨0, LipschitzWith.const' 0⟩, ⟨0, fun _ _ => rfl⟩,
      fun σ hσ => (hemp.false ⟨σ, hσ⟩).elim⟩
  set F : E → ℝ := fun y => Finset.univ.sup' Finset.univ_nonempty fun σ => A σ y - μ * d σ y
  have hF : IsPiecewiseAffineOn F univ ∧ ∃ K : ℝ≥0, LipschitzWith K F := by
    have key := Finset.sup'_induction (p := fun f : E → ℝ =>
        IsPiecewiseAffineOn f univ ∧ ∃ K : ℝ≥0, LipschitzWith K f)
      (Finset.univ_nonempty (α := {σ // σ ∈ Γ})) (fun σ y => A σ y - μ * d σ y)
      (fun f hf g hg => ⟨hf.1.max hg.1, _, hf.2.choose_spec.max hg.2.choose_spec⟩) fun σ _ => by
      obtain ⟨hPA, K, hK⟩ := exists_lipschitzWith_sup (l σ)
      obtain ⟨K', hK'⟩ := exists_lipschitzWith_affine (A σ)
      let g : ℝ × ℝ →ᴬ[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ - μ • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      obtain ⟨K'', hK''⟩ := exists_lipschitzWith_affine g
      exact ⟨((isPiecewiseAffineOn_continuousAffineMap g univ).comp
        ((isPiecewiseAffineOn_continuousAffineMap (A σ) univ).prodMk hPA)
          (mapsTo_univ _ _)).congr fun y _ => by simp [g, d],
        _, by simpa [g, d, Function.comp_def] using hK''.comp (hK'.prodMk hK)⟩
    rwa [show (Finset.univ.sup' Finset.univ_nonempty fun σ y => A σ y - μ * d σ y) = F from
      funext fun y => Finset.sup'_apply _ _ y] at key
  set C := ∑ σ : {σ // σ ∈ Γ}, ∑ v ∈ σ.1, |c v|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set r := ∑ σ : {σ // σ ∈ Γ}, ∑ v ∈ σ.1, ‖p v‖
  obtain ⟨b, R, hbPA, ⟨Kb, hKb⟩, hb0, hb1, hbR⟩ := exists_bump (E := E) r
  have hCb : ∀ f, IsPiecewiseAffineOn (fun y => f * b y) univ ∧
      ∃ K : ℝ≥0, LipschitzWith K fun y => f * b y := fun f => by
    let g : ℝ →ᴬ[ℝ] ℝ := (f • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
    obtain ⟨K, hK⟩ := exists_lipschitzWith_affine g
    exact ⟨((isPiecewiseAffineOn_continuousAffineMap g univ).comp hbPA
      (mapsTo_univ _ _)).congr fun y _ => by simp [g],
      _, by simpa [g, Function.comp_def] using hK.comp hKb⟩
  refine ⟨fun y => max (-C * b y) (min (F y) (C * b y)), (hCb (-C)).1.max (hF.1.min (hCb C).1),
    ⟨_, (hCb (-C)).2.choose_spec.max (hF.2.choose_spec.min (hCb C).2.choose_spec)⟩,
    ⟨R, fun y hy => ?_⟩, fun σ hσ w hw hw1 => ?_⟩
  · dsimp only
    rw [hbR y hy, mul_zero, mul_zero]
    exact max_eq_left (min_le_right _ _)
  set x := ∑ v ∈ σ, w v • p v
  have hval : A ⟨σ, hσ⟩ x = ∑ v ∈ σ, w v * c v := by
    rw [affine_apply_sum _ _ hw1]
    exact Finset.sum_congr rfl fun v hv => by rw [hA ⟨σ, hσ⟩ v hv]
  have hdx : d ⟨σ, hσ⟩ x = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun o _ => ?_) (hd0 _ _)
    rcases o with _ | ⟨v, hv⟩ | ⟨k, e⟩
    · simp [l]
    · simp only [l, Option.elim, Sum.elim_inl, ContinuousAffineMap.coe_neg, Pi.neg_apply,
        neg_nonpos]
      rw [affine_apply_sum _ _ hw1]
      refine Finset.sum_nonneg fun u hu => mul_nonneg (hw u hu) ?_
      rw [hcoord ⟨σ, hσ⟩ v hv u hu]
      split_ifs <;> norm_num
    · simp only [l, Option.elim, Sum.elim_inr]
      rw [affine_apply_sum _ _ hw1]
      exact (Finset.sum_eq_zero fun u hu => by cases e <;> simp [hκ ⟨σ, hσ⟩ k u hu]).le
  have hFx : F x = ∑ v ∈ σ, w v * c v := by
    refine le_antisymm (Finset.sup'_le _ _ fun τ _ => ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨σ, hσ⟩) (by rw [hdx, hval]; simp))
    have := hMb τ ⟨σ, hσ⟩ w hw hw1
    nlinarith [mul_le_mul_of_nonneg_right (hμ τ ⟨σ, hσ⟩) (hd0 τ x)]
  have hwle : ∀ v ∈ σ, w v ≤ 1 := fun v hv => hw1 ▸ Finset.single_le_sum hw hv
  have hle : |∑ v ∈ σ, w v * c v| ≤ C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun v hv => ?_)
      (Finset.single_le_sum (f := fun σ : {σ // σ ∈ Γ} => ∑ v ∈ σ.1, |c v|)
        (fun σ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨σ, hσ⟩)))
    rw [abs_mul, abs_of_nonneg (hw v hv)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hwle v hv)
  have hbx : 1 ≤ b x := by
    refine hb1 x ((norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun v hv => ?_)
      (Finset.single_le_sum (f := fun σ : {σ // σ ∈ Γ} => ∑ v ∈ σ.1, ‖p v‖)
        (fun σ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ⟨σ, hσ⟩))))
    rw [norm_smul, Real.norm_of_nonneg (hw v hv)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hwle v hv)
  show max (-C * b x) (min (F x) (C * b x)) = _
  rw [hFx, min_eq_left ((abs_le.1 hle).2.trans (le_mul_of_one_le_right hC0 hbx)),
    max_eq_right (le_trans (by nlinarith) (abs_le.1 hle).1)]

/-- The inverse of a piecewise affine homeomorphism of a finite-dimensional space is piecewise
affine. -/
theorem IsPiecewiseAffineOn.homeomorph_symm {G : E ≃ₜ E} (hG : IsPiecewiseAffineOn G univ) :
    IsPiecewiseAffineOn G.symm univ := by
  refine ⟨G.symm.continuous.continuousOn, fun y _ => ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hG.2 (G.symm y) trivial
  rw [nhdsWithin_univ] at hU
  obtain ⟨W, hWU, hW, hyW⟩ := mem_nhds_iff.1 hU
  set A' := {g ∈ A | (interior {z | G z = g z}).Nonempty}
  -- the maps that agree with `G` on an open set cover a neighbourhood
  have hsub : W ⊆ ⋃ g ∈ A', {z | G z = g z} := by
    have hcl : IsClosed (⋃ g ∈ A', {z : E | G z = g z}) :=
      (hA.subset fun g hg => hg.1).isClosed_biUnion fun g _ =>
        isClosed_eq G.continuous g.continuous
    have hnd : interior (⋃ g ∈ A \ A', {z : E | G z = g z}) = ∅ := by
      suffices ∀ B : Set (E →ᴬ[ℝ] E), B.Finite → B ⊆ A \ A' →
          interior (⋃ g ∈ B, {z : E | G z = g z}) = ∅ from this _ hA.sdiff Subset.rfl
      intro B hB
      induction B, hB using Set.Finite.induction_on with
      | empty => simp
      | @insert g B hg hB ih =>
        intro hsub
        rw [biUnion_insert, interior_union_isClosed_of_interior_empty
          (isClosed_eq G.continuous g.continuous) (ih ((subset_insert _ _).trans hsub))]
        exact not_nonempty_iff_eq_empty.1 fun h =>
          (hsub (mem_insert _ _)).2 ⟨(hsub (mem_insert _ _)).1, h⟩
    intro z hz
    by_contra hz'
    have hopen : IsOpen (W \ ⋃ g ∈ A', {z : E | G z = g z}) := hW.sdiff hcl
    have hin : W \ (⋃ g ∈ A', {z : E | G z = g z}) ⊆ ⋃ g ∈ A \ A', {z : E | G z = g z} := by
      rintro w ⟨hw, hw'⟩
      obtain ⟨g, hg, hwg⟩ := hUA w (hWU hw)
      exact mem_biUnion ⟨hg, fun h => hw' (mem_biUnion h hwg)⟩ hwg
    exact (hnd.le (hopen.subset_interior_iff.2 hin ⟨hz, hz'⟩))
  -- such maps have affine inverses
  have hinv : ∀ g ∈ A', ∃ h : E →ᴬ[ℝ] E, ∀ z, h (g z) = z := by
    rintro g ⟨-, z₀, hz₀⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz₀)
    have hinj : Function.Injective g.contLinear := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => ?_
      set c := ε / 2 / ‖v‖
      have hc : 0 < c := by positivity
      have hmem : z₀ + c • v ∈ Metric.ball z₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0)]
        linarith
      have h1 : G (z₀ + c • v) = g (z₀ + c • v) := hball hmem
      have h2 : G z₀ = g z₀ := hball (Metric.mem_ball_self hε)
      have : G (z₀ + c • v) = G z₀ := by
        rw [h1, h2, congrFun g.decomp (z₀ + c • v), congrFun g.decomp z₀]
        simp only [Pi.add_apply, Function.const_apply, map_add, map_smul, hv, smul_zero, add_zero]
      simpa [hc.ne', hv0] using G.injective this
    let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (g.contLinear : E →ₗ[ℝ] E)
      hinj).toContinuousLinearEquiv
    refine ⟨(L.symm : E →L[ℝ] E).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (L.symm (g 0)), fun z => ?_⟩
    have hgz : g z = L z + g 0 := congrFun g.decomp z
    simp [hgz, map_add]
  choose! h hh using hinv
  refine ⟨G.symm ⁻¹' W, by
    rw [nhdsWithin_univ]
    exact G.symm.continuous.continuousAt (hW.mem_nhds hyW), h '' A',
    (hA.subset fun g hg => hg.1).image h, fun w hw => ?_⟩
  obtain ⟨g, hg, hgw⟩ := mem_iUnion₂.1 (hsub hw)
  refine ⟨h g, mem_image_of_mem h hg, ?_⟩
  rw [mem_ofPred_eq, Homeomorph.apply_symm_apply] at hgw
  exact ((congrArg (h g) hgw).trans (hh g hg _)).symm

end Functions

section Motion

variable {Γ : Finset (Finset V)} {p q r : V → E}

/-- The identity carries a complex to itself. -/
theorem complexCarries_refl : ComplexCarries Γ p p :=
  ⟨Homeomorph.refl E, (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E)
    univ).congr fun _ _ => rfl, (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousAffineMap.id ℝ E) univ).congr fun _ _ => rfl, ⟨0, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl⟩

/-- Being carried is symmetric. -/
theorem ComplexCarries.symm (h : ComplexCarries Γ p q) : ComplexCarries Γ q p := by
  obtain ⟨G, hG, hG', ⟨R, hR⟩, hΓ⟩ := h
  refine ⟨G.symm, hG', by simpa using hG, ⟨R, fun x hx => ?_⟩, fun σ hσ w hw hw1 => ?_⟩
  · exact G.symm_apply_eq.2 (hR x hx).symm
  · exact G.symm_apply_eq.2 (hΓ σ hσ w hw hw1).symm

/-- Being carried is transitive. -/
theorem ComplexCarries.trans (h : ComplexCarries Γ p q) (h' : ComplexCarries Γ q r) :
    ComplexCarries Γ p r := by
  obtain ⟨G, hG, hG', ⟨R, hR⟩, hΓ⟩ := h
  obtain ⟨H, hH, hH', ⟨R', hR'⟩, hΓ'⟩ := h'
  refine ⟨G.trans H, hH.comp hG (mapsTo_univ _ _), hG'.comp hH' (mapsTo_univ _ _),
    ⟨max R R', fun x hx => ?_⟩, fun σ hσ w hw hw1 => ?_⟩
  · show H (G x) = x
    rw [hR x ((le_max_left _ _).trans_lt hx), hR' x ((le_max_right _ _).trans_lt hx)]
  · show H (G _) = _
    rw [hΓ σ hσ w hw hw1, hΓ' σ hσ w hw hw1]

variable [FiniteDimensional ℝ E] [Fintype V]

/-- A straight complex is carried to every complex with nearby vertices by a homeomorphism whose
difference from the identity has as small a Lipschitz constant as wanted. -/
theorem IsStraightComplex.eventually_exists_homeomorph (hΓ : IsStraightComplex Γ p) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∃ G : E ≃ₜ E, IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧ LipschitzWith ε (fun x => G x - x) ∧
      ∀ σ ∈ Γ, ∀ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
        G (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v • q v := by
  classical
  choose φ hφ hLip hsupp hval using fun v : V =>
    hΓ.exists_interpolation fun w => if w = v then 1 else 0
  choose K hK using hLip
  choose R hR using hsupp
  have htend : Tendsto (fun q : V → E => ∑ v, K v * ‖q v - p v‖₊) (𝓝 p) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) p 0 (by simp)
  filter_upwards [htend.eventually_lt_const zero_lt_one, htend.eventually_lt_const hε] with q hq hqε
  set ψ : E → E := fun x => ∑ v, φ v x • (q v - p v)
  have hψ : LipschitzWith (∑ v, K v * ‖q v - p v‖₊) ψ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [Real.dist_eq] using (hK v).dist_le_mul x y
  obtain ⟨G, hG⟩ := exists_homeomorph_add_of_lipschitzWith hψ hq
  have hψPA : IsPiecewiseAffineOn ψ univ :=
    isPiecewiseAffineOn_sum _ fun v _ => (hφ v).smul_vector _
  have hGPA : IsPiecewiseAffineOn G univ :=
    ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap
      univ).comp (((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E)
        univ).congr fun _ _ => rfl).prodMk hψPA) (mapsTo_univ _ _)).congr fun x _ => by
      simp [hG]
  refine ⟨G, hGPA, hGPA.homeomorph_symm, ⟨∑ v, |R v|, fun x hx => ?_⟩,
    by simpa [hG] using hψ.weaken hqε.le, fun σ hσ w hw hw1 => ?_⟩
  · rw [hG, add_eq_left]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hR v x (((le_abs_self _).trans (Finset.single_le_sum (f := fun v => |R v|)
      (fun v _ => abs_nonneg _) (Finset.mem_univ v))).trans_lt hx), zero_smul]
  · have hψσ : ψ (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v • (q v - p v) := by
      simp only [ψ, hval _ σ hσ w hw hw1, Finset.sum_smul, mul_ite, mul_one, mul_zero, ite_smul,
        zero_smul]
      rw [Finset.sum_comm]
      simp
    rw [hG, hψσ]
    simp [smul_sub]

/-- A straight complex is carried to every complex with nearby vertices. -/
theorem IsStraightComplex.eventually_complexCarries (hΓ : IsStraightComplex Γ p) :
    ∀ᶠ q in 𝓝 p, ComplexCarries Γ p q :=
  (hΓ.eventually_exists_homeomorph one_pos).mono fun _ ⟨G, h₁, h₂, h₃, _, h₅⟩ =>
    ⟨G, h₁, h₂, h₃, h₅⟩

/-- A continuous motion through straight complexes is induced by a piecewise affine homeomorphism of
space that is the identity outside a bounded set. -/
theorem complexCarries_of_motion {P : unitInterval → V → E} (hP : Continuous P)
    (hΓ : ∀ u, IsStraightComplex Γ (P u)) (u v : unitInterval) : ComplexCarries Γ (P u) (P v) := by
  have hloc : ∀ w, ∀ᶠ w' in 𝓝 w, ComplexCarries Γ (P w) (P w') := fun w =>
    hP.continuousAt.eventually (hΓ w).eventually_complexCarries
  have hopen : IsOpen {w | ComplexCarries Γ (P u) (P w)} := isOpen_iff_eventually.2 fun w hw =>
    (hloc w).mono fun w' hw' => ComplexCarries.trans hw hw'
  have hclosed : IsClosed {w | ComplexCarries Γ (P u) (P w)} := by
    rw [← isOpen_compl_iff]
    exact isOpen_iff_eventually.2 fun w hw =>
      (hloc w).mono fun w' hw' h => hw (ComplexCarries.trans h hw'.symm)
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨u, complexCarries_refl⟩).ge (mem_univ v)

/-- The Alexander trick: a homeomorphism of space that is the identity outside a bounded set is
joined to the identity by homeomorphisms, all the identity outside that set. -/
theorem exists_isotopy_of_eq_id_off_bounded (G : E ≃ₜ E) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → G x = x) :
    ∃ H : ℝ → E → E, Continuous (Function.uncurry H) ∧ (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = G x) ∧
      (∀ t, Function.Bijective (H t)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, max R 0 < ‖x‖ → H t x = x := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖G y - y‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) R).image
      (f := fun y => G y - y) (by fun_prop)).isBounded.exists_norm_le
    refine ⟨max C 0, fun y => ?_⟩
    rcases le_or_gt ‖y‖ R with hy | hy
    · exact (hC _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy))).trans (le_max_left _ _)
    · simp [hR y hy]
  let H : ℝ → E → E := fun t x => x + t • (G (t⁻¹ • x) - t⁻¹ • x)
  refine ⟨H, ?_, fun x => by simp [H], fun x => by simp [H], fun t => ?_, fun t ht x hx => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · have hsmall : Tendsto (fun z : ℝ × E => z.1 • (G (z.1⁻¹ • z.2) - z.1⁻¹ • z.2))
          (𝓝 (0, x)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun z : ℝ × E => ‖z.1‖ * C) (fun z => ?_)
          (Continuous.tendsto' (by fun_prop) _ _ (by simp))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      have h := (continuous_snd.tendsto ((0 : ℝ), x)).add hsmall
      simpa [ContinuousAt, Function.uncurry_def, H] using h
    · exact continuousAt_snd.add (continuousAt_fst.smul (((G.continuous.continuousAt).comp
        ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)).sub
          ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)))
  · rcases eq_or_ne t 0 with rfl | ht
    · convert Function.bijective_id using 1
      funext x
      simp [H]
    · have e : H t = (Homeomorph.smulOfNeZero t ht) ∘ G ∘
          (Homeomorph.smulOfNeZero t ht).symm := by
        funext x
        simp [H, Homeomorph.smulOfNeZero, Units.smul_def, smul_sub, ht]
      rw [e]
      exact (Homeomorph.bijective _).comp (G.bijective.comp (Homeomorph.bijective _))
  · rcases eq_or_ne t 0 with rfl | h0
    · simp [H]
    · have : R < ‖t⁻¹ • x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1]
        refine ((le_max_left R 0).trans_lt hx).trans_le (le_mul_of_one_le_left (norm_nonneg _) ?_)
        exact (one_le_inv₀ (ht.1.lt_of_ne h0.symm)).2 ht.2
      simp [H, hR _ this]

end Motion

end Canon
