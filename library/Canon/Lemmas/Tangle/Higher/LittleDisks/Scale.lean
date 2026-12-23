import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.Tangle.Higher.Colimit.TangFamily

/-!
# Scaling framed tangles between their walls

A framed tangle in `ℝ^N × ℝ^k` whose first `N` directions carry walls is scaled in these
directions together with its walls.  The factor is the exponential of a smooth function of the
parameter, so that a family of tangles is scaled to a family.

## Main definitions

* `HigherBord.IntSimplex.scale`: the scaled intervals.
* `HigherTangle.expV w`: the linear automorphism that multiplies the coordinate `i` by `exp (w i)`.
* `HigherTangle.TangSimplex.scaleHead u σ`: the scaled family of tangles.
-/

open Filter Topology

open scoped ContDiff

namespace HigherBord

variable {k l l' : ℕ}

/-- Smooth families of intervals multiplied by the exponential of a smooth function. -/
noncomputable def IntSimplex.scale (u : ExtSimplex l → ℝ) (hu : ExtSimplex.IsSmooth u)
    (I : IntSimplex k l) : IntSimplex k l where
  a j s := Real.exp (u s) * I.a j s
  b j s := Real.exp (u s) * I.b j s
  smooth_a j := (hu.comp_contDiff Real.contDiff_exp).mul (I.smooth_a j)
  smooth_b j := (hu.comp_contDiff Real.contDiff_exp).mul (I.smooth_b j)
  lt j s := mul_lt_mul_of_pos_left (I.lt j s) (Real.exp_pos _)
  a_mono i j h s := mul_le_mul_of_nonneg_left (I.a_mono i j h s) (Real.exp_pos _).le
  b_mono i j h s := mul_le_mul_of_nonneg_left (I.b_mono i j h s) (Real.exp_pos _).le

/-- Points in a gap of intervals are scaled into the gap of the scaled intervals. -/
theorem IntSimplex.InGap.scale {u : ExtSimplex l → ℝ} (hu : ExtSimplex.IsSmooth u)
    {I : IntSimplex k l} {c : Fin k} {s : ExtSimplex l} {t : ℝ} (h : I.InGap c s t) :
    (I.scale u hu).InGap c s (Real.exp (u s) * t) :=
  ⟨mul_lt_mul_of_pos_left h.1 (Real.exp_pos _), mul_lt_mul_of_pos_left h.2 (Real.exp_pos _)⟩

end HigherBord

namespace HigherTangle

open HigherBord

section Automorphism

variable {ι : Type*} [Fintype ι]

/-- The linear automorphism of a Euclidean space that multiplies each coordinate by the
exponential of a weight. -/
noncomputable def expV (w : ι → ℝ) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => Real.exp (w i) * v i
      invFun := fun v => WithLp.toLp 2 fun i => Real.exp (-w i) * v i
      map_add' := fun v v' => by
        ext i
        simp [mul_add]
      map_smul' := fun a v => by
        ext i
        simp [mul_left_comm]
      left_inv := fun v => by
        ext i
        simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun v => by
        ext i
        simp [← mul_assoc, ← Real.exp_add] }

@[simp]
theorem expV_apply (w : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    expV w v i = Real.exp (w i) * v i :=
  rfl

@[simp]
theorem expV_symm_apply (w : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (expV w).symm v i = Real.exp (-w i) * v i :=
  rfl

/-- The automorphism with the opposite weights is the inverse transpose. -/
theorem inner_expV_neg (w : ι → ℝ) (v v' : EuclideanSpace ℝ ι) :
    inner ℝ (expV (-w) v) (expV w v') = inner ℝ v v' := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, expV_apply, expV_apply,
    Pi.neg_apply, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The automorphism depends continuously on the weights. -/
theorem continuous_expV {X : Type*} [TopologicalSpace X] {w : X → ι → ℝ} (hw : Continuous w) :
    Continuous fun x => (expV (w x) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
  refine continuous_clm_apply.2 fun v => ?_
  refine (PiLp.homeomorph 2 fun _ : ι => ℝ).isInducing.continuous_iff.2 ?_
  exact continuous_pi fun i =>
    (Real.continuous_exp.comp ((continuous_apply i).comp hw)).mul continuous_const

end Automorphism

variable {N k l l' : ℕ} {K : Fin (N + k) → ℕ}

/-- The weights of the scaling of the first `N` of `N + k` coordinates. -/
def headWeight (N k : ℕ) (u : ℝ) : Fin 0 ⊕ Fin (N + k) → ℝ :=
  Sum.elim 0 (Fin.addCases (fun _ => u) fun _ => 0)

@[simp]
theorem headWeight_castAdd (u : ℝ) (i : Fin N) :
    headWeight N k u (Sum.inr (Fin.castAdd k i)) = u := by
  simp [headWeight]

@[simp]
theorem headWeight_natAdd (u : ℝ) (j : Fin k) :
    headWeight N k u (Sum.inr (Fin.natAdd N j)) = 0 := by
  simp [headWeight]

/-- The weights depend continuously on the exponent. -/
theorem continuous_headWeight : Continuous (headWeight N k) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · exact i.elim0
  · induction i using Fin.addCases with
    | left i => simpa using continuous_id'
    | right j => simpa using continuous_const

/-- Multiplying the coordinates preserves the base plane. -/
theorem map_expV_basePlane (r e n : ℕ) (w : Fin r ⊕ Fin (e + n) → ℝ) :
    (basePlane r e n).map (expV w : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = basePlane r e n := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    change Real.exp _ * z _ = 0
    rw [hz j, mul_zero]
  · refine fun hv => ⟨(expV w).symm v, fun j => ?_, (expV w).apply_symm_apply v⟩
    change Real.exp _ * v _ = 0
    rw [hv j, mul_zero]

variable (u : ExtSimplex l → ℝ) (hu : ExtSimplex.IsSmooth u)

/-- The first coordinates of a point scaled by the exponential of a function of its parameter. -/
noncomputable def headScale (y : Total N k l) : Fin N → ℝ :=
  Real.exp (u y.2.2) • y.1

/-- Scaled points determine the points. -/
theorem injective_headScale :
    Function.Injective fun y : Total N k l => ((headScale u y, y.2) : Total N k l) := by
  intro y y' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext ?_ h2
  simp only [headScale] at h1 h2
  rw [h2] at h1
  exact smul_right_injective _ (Real.exp_ne_zero _) h1

include hu in
/-- Near each point the scaling is smooth with injective derivative. -/
theorem exists_headScale_local (y : Total N k l) :
    ∃ G : Ambient N k l → Fin N → ℝ, ContDiff ℝ ∞ G ∧
      (∀ v, fderiv ℝ G y.toAmbient (v, 0, 0) = 0 → v = 0) ∧
        ∀ z : Total N k l, headScale u z = G z.toAmbient := by
  obtain ⟨U, hU, hUu⟩ := hu
  have hG : ContDiff ℝ ∞ fun z : Ambient N k l => Real.exp (U z.2.2) • z.1 :=
    (Real.contDiff_exp.comp (hU.comp (contDiff_snd.comp contDiff_snd))).smul contDiff_fst
  refine ⟨_, hG, fun v hv => ?_, fun z => ?_⟩
  · have hl : HasFDerivAt (fun v : Fin N → ℝ => ((v, y.toAmbient.2) : Ambient N k l))
        (ContinuousLinearMap.inl ℝ _ _) y.toAmbient.1 := hasFDerivAt_prodMk_left _ _
    have h1 := ((hG.differentiable (by simp) y.toAmbient).hasFDerivAt.comp
      (f := fun v : Fin N → ℝ => ((v, y.toAmbient.2) : Ambient N k l)) y.toAmbient.1 hl).unique
        ((hasFDerivAt_id y.toAmbient.1).const_smul (Real.exp (U y.toAmbient.2.2)))
    have h2 := congrArg (fun L : (Fin N → ℝ) →L[ℝ] Fin N → ℝ => L v) h1
    exact smul_right_injective _ (Real.exp_ne_zero _) ((h2.symm.trans hv).trans (smul_zero _).symm)
  · rw [headScale, ← hUu]
    rfl

variable (σ : TangSimplex 0 N k K l)

/-- The intervals of a scaled family: those of the first directions are scaled. -/
noncomputable def scaledIntervals (i : Fin (N + k)) : IntSimplex (K i) l :=
  Fin.addCases (motive := fun i => IntSimplex (K i) l)
    (fun i => (σ.I (Fin.castAdd k i)).scale u hu) (fun j => σ.I (Fin.natAdd N j)) i

@[simp]
theorem scaledIntervals_castAdd (i : Fin N) :
    scaledIntervals u hu σ (Fin.castAdd k i) = (σ.I (Fin.castAdd k i)).scale u hu :=
  Fin.addCases_left i

@[simp]
theorem scaledIntervals_natAdd (j : Fin k) :
    scaledIntervals u hu σ (Fin.natAdd N j) = σ.I (Fin.natAdd N j) :=
  Fin.addCases_right j

/-- The scaled family of bordisms. -/
noncomputable def scaledBord : PBordSimplex 0 k (N + k) K l :=
  IsFamily.toTangBord (scaledIntervals u hu σ)
    (M := (fun y : Total N k l => (headScale u y, y.2)) '' (headTotal '' σ.M))
    ((funext (scaledIntervals_natAdd u hu σ)).symm ▸ σ.isFamily_headTotal.image (headScale u)
      (fun y _ => by
        obtain ⟨G, h1, h2, h3⟩ := exists_headScale_local u hu y
        exact ⟨G, h1, h2, Eventually.of_forall h3⟩) (injective_headScale u).injOn)
    (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
      obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx
      refine ⟨c i, ?_⟩
      rw [scaledIntervals_castAdd]
      exact IntSimplex.InGap.scale hu (hc.2 i))

/-- The vectors of the fibres of the scaled family. -/
theorem fibre_scaledBord (s : ExtSimplex l) :
    fibre (scaledBord u hu σ).M s = (expV (headWeight N k (u s))).symm ⁻¹' fibre σ.M s := by
  ext v
  have hv : ((fun i => (expV (headWeight N k (u s))).symm v (Sum.inl i)),
      (fun j => (expV (headWeight N k (u s))).symm v (Sum.inr j)), s) ∈ σ.M ↔
        v ∈ (expV (headWeight N k (u s))).symm ⁻¹' fibre σ.M s := Iff.rfl
  rw [← hv]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩
    have hs : x.2.2 = s := congrArg (fun z : Total 0 (N + k) l => z.2.2) h
    subst hs
    refine Set.mem_of_eq_of_mem (y := x) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun j => ?_) rfl)) hx
    have hj := congrArg (fun z : Total 0 (N + k) l => z.2.1 j) h
    induction j using Fin.addCases with
    | left i =>
      simp only [joinTotal, headScale, headTotal, Fin.addCases_left, Pi.smul_apply,
        smul_eq_mul] at hj
      refine (expV_symm_apply _ v (Sum.inr (Fin.castAdd k i))).trans ?_
      rw [← hj, headWeight_castAdd, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
    | right j =>
      simp only [joinTotal, headTotal, Fin.addCases_right] at hj
      refine (expV_symm_apply _ v (Sum.inr (Fin.natAdd N j))).trans ?_
      rw [← hj, headWeight_natAdd, neg_zero, Real.exp_zero, one_mul]
  · intro hv
    refine ⟨_, ⟨_, ⟨_, hv, rfl⟩, rfl⟩, ?_⟩
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun j => ?_) rfl)
    induction j using Fin.addCases with
    | left i =>
      simp only [joinTotal, headScale, headTotal, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
      rw [expV_symm_apply, headWeight_castAdd, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    | right j =>
      simp only [joinTotal, headTotal, Fin.addCases_right]
      rw [expV_symm_apply, headWeight_natAdd, neg_zero, Real.exp_zero, one_mul]

/-- **The scaled family of tangles**: the manifolds and the walls are scaled in the first
directions by the exponential of the function `u`, and the planes of the framings are transformed
by the inverse transpose. -/
noncomputable def TangSimplex.scaleHead : TangSimplex 0 N k K l where
  toPBordSimplex := scaledBord u hu σ
  framing s := (σ.framing s).mapEquiv (expV (headWeight N k (u s)))
    (expV (-headWeight N k (u s))) (inner_expV_neg _) (map_expV_basePlane 0 N k _)
      (fibre_scaledBord u hu σ s)
  continuous_framing := by
    have hs : Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (N + k)) × ExtSimplex l //
        q.1 ∈ fibre (scaledBord u hu σ).M q.2} × unitInterval => headWeight N k (u p.1.1.2) :=
      continuous_headWeight.comp (hu.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    refine RealGrassmannian.continuous_mapEquiv_family _ (continuous_expV hs.neg)
      (σ.continuous_framing.comp (f := fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (N + k)) ×
        ExtSimplex l // q.1 ∈ fibre (scaledBord u hu σ).M q.2} × unitInterval =>
          ((⟨((expV (headWeight N k (u p.1.1.2))).symm p.1.1.1, p.1.1.2),
            (fibre_scaledBord u hu σ p.1.1.2).subset p.1.2⟩ :
              {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (N + k)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
            p.2)) ?_)
    refine (Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))) _).prodMk continuous_snd
    refine (PiLp.homeomorph 2 fun _ : Fin 0 ⊕ Fin (N + k) => ℝ).isInducing.continuous_iff.2 ?_
    exact continuous_pi fun i =>
      (Real.continuous_exp.comp ((continuous_apply i).comp hs).neg).mul
        ((PiLp.continuous_apply 2 _ i).comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))

/-- The points of the scaled family are the scaled points. -/
theorem TangSimplex.scaleHead_M : (σ.scaleHead u hu).M =
    (fun x => joinTotal (headScale u (headTotal x), (headTotal x).2)) '' σ.M := by
  change joinTotal '' _ = _
  rw [Set.image_image, Set.image_image]

/-- Families of subsets with the same fibres are equal. -/
theorem eq_of_forall_fibre_eq {r d : ℕ} {M M' : Set (Total r d l)}
    (h : ∀ s, fibre M s = fibre M' s) : M = M' :=
  Set.ext fun x => Set.ext_iff.1 (h x.2.2) (WithLp.toLp 2 (Sum.elim x.1 x.2.1))

/-- Scaling commutes with the pullbacks along the maps of extended simplices. -/
theorem TangSimplex.scaleHead_spatial (f : Fin (l' + 1) → Fin (l + 1)) :
    (σ.spatial f).scaleHead (fun s => u (ExtSimplex.map f s)) (hu.comp_map f) =
      (σ.scaleHead u hu).spatial f := by
  refine TangSimplex.ext_framing (PBordSimplex.ext (funext fun i => ?_)
    (eq_of_forall_fibre_eq fun s => ?_)) fun s v hv hv' t => rfl
  · induction i using Fin.addCases with
    | left i =>
      refine (scaledIntervals_castAdd _ _ _ i).trans ?_
      exact congrArg (IntSimplex.spatial f) (scaledIntervals_castAdd u hu σ i).symm
    | right j =>
      refine (scaledIntervals_natAdd _ _ _ j).trans ?_
      exact congrArg (IntSimplex.spatial f) (scaledIntervals_natAdd u hu σ j).symm
  · exact (fibre_scaledBord _ _ (σ.spatial f) s).trans
      (fibre_scaledBord u hu σ (ExtSimplex.map f s)).symm

/-- Scaling by one changes nothing. -/
theorem TangSimplex.scaleHead_eq_self (h : ∀ s, u s = 0) : σ.scaleHead u hu = σ := by
  have hw : ∀ s i, headWeight N k (u s) i = 0 := fun s i => by
    rcases i with i | i
    · exact i.elim0
    · induction i using Fin.addCases <;> simp [h]
  have hv0 : ∀ s v, (expV (headWeight N k (u s))).symm v = v := fun s v => by
    ext i
    simp [hw]
  refine TangSimplex.ext_framing (PBordSimplex.ext (funext fun i => ?_)
    (eq_of_forall_fibre_eq fun s => ?_)) fun s v hv hv' t => ?_
  · induction i using Fin.addCases with
    | left i =>
      refine (scaledIntervals_castAdd _ _ _ i).trans ?_
      ext j s <;> simp [IntSimplex.scale, h]
    | right j => exact scaledIntervals_natAdd _ _ _ j
  · refine (fibre_scaledBord u hu σ s).trans (Set.ext fun v => ?_)
    rw [Set.mem_preimage, hv0]
  · change RealGrassmannian.mapEquiv _ ((σ.framing s).toFun ⟨_, _⟩ t) = _
    rw [RealGrassmannian.mapEquiv_of_forall_apply_eq _ fun z => by
      ext i
      simp [hw]]
    exact σ.framing_congr_point s (hv0 s v) _ hv' t

end HigherTangle
