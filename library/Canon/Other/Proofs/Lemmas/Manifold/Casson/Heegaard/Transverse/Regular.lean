import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Chart

/-!
# Transversality near a meeting for almost every parameter

A meeting of two maps of handlebodies' tuples is a solution of a square system in a chart of the
pairs: the values agree up to the image of the transposed differential of the relator, and the
pair lies on the slice. If the parameters of a family of maps move the meeting in all directions
of the kernel of the relator, the system is submersive there, so for almost every parameter near
the centre the meetings nearby are transverse and finitely many up to conjugation.

## Main definitions

* `Canon.CassonHeegaard.Transverse.meetingEquations`
* `Canon.CassonHeegaard.Transverse.chartSystem`

## Main results

* `Canon.CassonHeegaard.Transverse.exists_regular_neighbourhood`
-/

noncomputable section

open Matrix Set Filter Topology Function MeasureTheory Module
open scoped ContDiff Matrix.Norms.Operator

namespace Canon.CassonHeegaard.Transverse

open CharacterVariety (ofCoords orbitSlice tupleCoe ofCoords_add ofCoords_smul)

variable {g : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For entries of a pair of tuples and a parameter: the difference of the values at `y`, and the
slice equations at `z`. -/
def meetingEquations (F : P × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g)
    (H : (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g) (y : SUTwoTuple (Fin g × Fin 2))
    (z : SUTwoTuple (Fin g ⊕ Fin g)) (q : (Fin g ⊕ Fin g → Fin 2 → Fin 2 → ℂ) × P) :
    ((Fin g × Fin 2) × Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (leftCoords y (F (q.2, q.1 ∘ Sum.inl) - H (q.1 ∘ Sum.inr)), sliceCoords z q.1)

/-- The square system in the chart at `z`, with three variables along the transposed differential
of the relator at `y`. -/
def chartSystem (F : P × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g)
    (H : (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g) (y : SUTwoTuple (Fin g × Fin 2))
    (z : SUTwoTuple (Fin g ⊕ Fin g))
    (q : (((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × P) :
    ((Fin g × Fin 2) × Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  meetingEquations F H y z (entries (chart z q.1.1), q.2) +
    ((relatorDifferential y)ᵀ *ᵥ q.1.2, 0)

variable {F : P × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g}
  {H : (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g} {y : SUTwoTuple (Fin g × Fin 2)}
  {z : SUTwoTuple (Fin g ⊕ Fin g)}

theorem contDiffAt_chartSystem (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    {q : (((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × P}
    (hq : q.1.1 ∈ chartBall (Fin g ⊕ Fin g)) : ContDiffAt ℝ ∞ (chartSystem F H y z) q := by
  have he : ContDiffAt ℝ ∞
      (fun r : (((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × P => entries (chart z r.1.1)) q :=
    ContDiffAt.comp q (contDiffAt_entries_chart z hq) (contDiffAt_fst.fst)
  have hl : ∀ σ : Fin g → Fin g ⊕ Fin g, ContDiffAt ℝ ∞
      (fun r : (((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × P =>
        entries (chart z r.1.1) ∘ σ) q := fun σ =>
    contDiffAt_pi.2 fun i => contDiffAt_pi.1 he (σ i)
  refine ((((leftCoords y).contDiff.contDiffAt.comp q ((hF.contDiffAt.comp q
    (contDiffAt_snd.prodMk (hl Sum.inl))).sub (hH.contDiffAt.comp q (hl Sum.inr)))).prodMk
      ((sliceCoords z).contDiff.contDiffAt.comp q he)).add ?_)
  exact ((relatorDifferential y)ᵀ.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp q
    contDiffAt_fst.snd).prodMk contDiffAt_const

theorem tangentEntries_sub {κ : Type*} (e : κ → Fin 2 → Fin 2 → ℂ) (a b : κ × Fin 3 → ℝ) :
    tangentEntries e (a - b) = tangentEntries e a - tangentEntries e b := by
  have h : ∀ i, of (tangentEntries e (a - b) i) =
      of (tangentEntries e a i) - of (tangentEntries e b i) := fun i => by
    change of (e i) * ofCoords (fun l => a (i, l) - b (i, l)) =
      of (e i) * ofCoords (fun l => a (i, l)) - of (e i) * ofCoords fun l => b (i, l)
    rw [eq_sub_iff_add_eq, ← mul_add, ← ofCoords_add]
    congr 2
    funext l
    simp
  funext i r s
  exact congrFun (congrFun (h i) r) s

/-- The rows of an orbit in some members are those of their tuple. -/
theorem orbitMatrix_comp_mulVec {ι κ : Type*} (x : SUTwoTuple κ) (σ : ι → κ) (m : Fin 3 → ℝ)
    (i : ι) (l : Fin 3) :
    (orbitMatrix x *ᵥ m) (σ i, l) = (orbitMatrix (fun j => x (σ j)) *ᵥ m) (i, l) := by
  simp [Matrix.mulVec, dotProduct, orbitMatrix_eq]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The derivative of the equations along a curve of pairs of tuples. -/
theorem hasDerivAt_meetingEquations
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {p : P}
    (hf : IsSmoothFamily fun _ => f) (hh : IsSmoothFamily fun _ => h)
    (hFf : ∀ u, F (p, entries u) = entries (f u)) (hHh : ∀ v, H (entries v) = entries (h v))
    {c : ℝ → SUTwoTuple (Fin g ⊕ Fin g)} (hc : HasTangents c) :
    HasDerivAt (fun t => meetingEquations F H y z (entries (c t), p))
      (leftCoords y (tangentEntries (entries (f (c 0 ∘ Sum.inl)))
          (differentialMatrix f (c 0 ∘ Sum.inl) *ᵥ fun a => velocity c (Sum.inl a.1, a.2)) -
        tangentEntries (entries (h (c 0 ∘ Sum.inr)))
          (differentialMatrix h (c 0 ∘ Sum.inr) *ᵥ fun a => velocity c (Sum.inr a.1, a.2))),
        sliceCoords z (tangentEntries (entries (c 0)) (velocity c))) 0 := by
  have hcl : HasTangents fun t => c t ∘ Sum.inl := fun i => hc (Sum.inl i)
  have hcr : HasTangents fun t => c t ∘ Sum.inr := fun i => hc (Sum.inr i)
  have hT := hf.hasTangents_comp 0 hcl
  have hv := hf.velocity_comp 0 (c := fun t => c t ∘ Sum.inl) rfl hcl
  have hT' := hh.hasTangents_comp 0 hcr
  have hv' := hh.velocity_comp 0 (c := fun t => c t ∘ Sum.inr) rfl hcr
  have d1 := hasDerivAt_entries hT
  have d2 := hasDerivAt_entries hT'
  rw [hv] at d1
  rw [hv'] at d2
  refine ((((leftCoords y).hasFDerivAt.comp_hasDerivAt 0 (d1.sub d2)).prodMk
    ((sliceCoords z).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_entries hc))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
  exact Prod.ext (congrArg (leftCoords y)
    (congrArg₂ (· - ·) (hFf _) (hHh _))) rfl

/-- A regular solution in the chart gives a transverse meeting. -/
theorem isTransverseAt_of_regular (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f)
    (hh : IsSurfaceMap h) {p : P} (hFf : ∀ u, F (p, entries u) = entries (f u))
    (hHh : ∀ v, H (entries v) = entries (h v)) {a : (Fin g ⊕ Fin g) × Fin 3 → ℝ}
    (ha : a ∈ chartBall (Fin g ⊕ Fin g))
    (hinj : Injective (orbitSlice z (tupleCoe (chart z a)) 1))
    (hreg : ∀ w, fderiv ℝ (chartSystem F H y z) ((a, 0), p) (w, 0) = 0 → w = 0)
    (hu : IsIrreducibleTuple (chart z a ∘ Sum.inl))
    (hv : IsIrreducibleTuple (chart z a ∘ Sum.inr))
    (he : f (chart z a ∘ Sum.inl) = h (chart z a ∘ Sum.inr)) :
    IsTransverseAt f h (chart z a ∘ Sum.inl) (chart z a ∘ Sum.inr) := by
  intro α β hαβ
  set x := chart z a with hx
  let w₀ : (Fin g ⊕ Fin g) × Fin 3 → ℝ := fun c =>
    Sum.elim (fun i => α (i, c.2)) (fun i => -β (i, c.2)) c.1
  obtain ⟨m, hm⟩ := (LinearMap.injective_iff_surjective
    (f := (orbitSlice z (tupleCoe x) 1).toLinearMap)).1 hinj
    (sliceCoords z (tangentEntries (entries x) w₀))
  set w := w₀ - orbitMatrix x *ᵥ m with hw
  obtain ⟨hct, hcv⟩ := hasTangents_chart x w
  set c := fun t : ℝ => chart x (t • w) with hc
  have hc0 : c 0 = x := by simp only [hc, zero_smul, chart_zero]
  have hwl : (fun b : Fin g × Fin 3 => velocity c (Sum.inl b.1, b.2)) =
      α - orbitMatrix (x ∘ Sum.inl) *ᵥ m := by
    funext b
    simp only [hcv, hw, Pi.sub_apply, orbitMatrix_comp_mulVec]
    rfl
  have hwr : (fun b : Fin g × Fin 3 => velocity c (Sum.inr b.1, b.2)) =
      -β - orbitMatrix (x ∘ Sum.inr) *ᵥ m := by
    funext b
    simp only [hcv, hw, Pi.sub_apply, orbitMatrix_comp_mulVec]
    rfl
  have hkey : differentialMatrix f (x ∘ Sum.inl) *ᵥ (α - orbitMatrix (x ∘ Sum.inl) *ᵥ m) =
      differentialMatrix h (x ∘ Sum.inr) *ᵥ (-β - orbitMatrix (x ∘ Sum.inr) *ᵥ m) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, (hf.isSignDefinedAt hu).mul_orbit, (hh.isSignDefinedAt hv).mul_orbit,
      he, eq_neg_of_add_eq_zero_left hαβ]
  have d0 : HasDerivAt (fun t => meetingEquations F H y z (entries (c t), p)) 0 0 := by
    refine (hasDerivAt_meetingEquations hf.smooth hh.smooth hFf hHh hct).congr_deriv ?_
    rw [hwl, hwr, hc0, hkey, he, sub_self, map_zero, hcv, hw, tangentEntries_sub, map_sub,
      sliceCoords_tangentEntries_orbit]
    exact Prod.ext rfl (sub_eq_zero.2 hm.symm)
  set b := fun t => leftCoords z (entries (c t)) with hb
  have hb0 : b 0 = a := by simp only [hb, hc0, hx, leftCoords_chart z ha]
  have hbd : HasDerivAt b (leftCoords z (tangentEntries (entries x) w)) 0 := by
    have hd := (leftCoords z).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_entries hct)
    rw [hc0, hcv] at hd
    exact hd
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), chart z (b t) = c t := by
    have hpos : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) *
        (c t i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re := fun i => by
      have hi : ∀ r, ContinuousAt (fun t => (c t i : Matrix (Fin 2) (Fin 2) ℂ) r 0) 0 := fun r =>
        (hct.hasVelocity i r 0).continuousAt
      have hcont : ContinuousAt (fun t => ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) *
          (c t i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re) 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact Complex.continuous_re.continuousAt.comp
          ((continuousAt_const.mul (hi 0)).add (continuousAt_const.mul (hi 1)))
      refine hcont.eventually (lt_mem_nhds ?_)
      show (0 : ℝ) < ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) *
        (c 0 i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re
      rw [hc0]
      exact re_star_mul_chart_pos z ha i
    filter_upwards [eventually_all.2 hpos] with t ht using chart_leftCoords ht
  have hsys : HasFDerivAt (chartSystem F H y z)
      (fderiv ℝ (chartSystem F H y z) ((a, 0), p)) ((a, 0), p) :=
    ((contDiffAt_chartSystem hF hH (q := ((a, 0), p)) ha).differentiableAt
      (by simp)).hasFDerivAt
  have hzero := (hsys.comp_hasDerivAt_of_eq 0
    ((hbd.prodMk (hasDerivAt_const 0 (0 : Fin 3 → ℝ))).prodMk (hasDerivAt_const 0 p))
    (by rw [hb0])).unique
      (d0.congr_of_eventuallyEq (hev.mono fun t ht => by
        simp only [Function.comp_apply, chartSystem, ht, Matrix.mulVec_zero]
        exact add_zero _))
  have hd0 : leftCoords z (tangentEntries (entries x) w) = 0 :=
    congrArg Prod.fst (hreg _ hzero)
  have he' : HasDerivAt (fun t => entries (c t))
      (fderiv ℝ (fun b => entries (chart z b)) a (leftCoords z (tangentEntries (entries x) w))) 0 :=
    (((contDiffAt_entries_chart z ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hbd hb0.symm).congr_of_eventuallyEq (hev.mono fun t ht => by simp [ht])
  have hw0 : w = 0 := by
    have e := (hasDerivAt_entries hct).unique he'
    rw [hc0, hcv, hd0, map_zero] at e
    rw [← leftCoords_tangentEntries x w, e, map_zero]
  refine ⟨m, ?_, ?_⟩
  · rw [hcv, hw0] at hwl
    exact sub_eq_zero.1 hwl.symm
  · rw [hcv, hw0] at hwr
    exact neg_eq_iff_eq_neg.1 (sub_eq_zero.1 hwr.symm)

/-- At a meeting whose value the parameters move in all directions of the kernel of the relator
the system is submersive. -/
theorem surjective_fderiv_chartSystem (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f)
    (hh : IsSurfaceMap h) (hFf : ∀ u, F (0, entries u) = entries (f u))
    (hHh : ∀ v, H (entries v) = entries (h v)) {u v : SUTwoTuple (Fin g)}
    (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v) (he : f u = h v)
    (hvel : ∀ w, relatorDifferential (f u) *ᵥ w = 0 →
      ∃ p, fderiv ℝ F (0, entries u) (p, 0) = tangentEntries (entries (f u)) w) :
    Surjective (fderiv ℝ (chartSystem F H (f u) (Sum.elim u v)) ((0, 0), 0)) := by
  set z := Sum.elim u v with hz
  set R := relatorDifferential (f u)
  set L := fderiv ℝ (chartSystem F H (f u) z) ((0, 0), (0 : P))
  have hsys : HasFDerivAt (chartSystem F H (f u) z) L ((0, 0), (0 : P)) :=
    ((contDiffAt_chartSystem hF hH (q := ((0, 0), (0 : P)))
      zero_mem_chartBall).differentiableAt (by simp)).hasFDerivAt
  have hpar : ∀ (l : Fin 3 → ℝ) (p : P),
      L ((0, l), p) = (leftCoords (f u) (fderiv ℝ F (0, entries u) (p, 0)) + Rᵀ *ᵥ l, 0) := by
    intro l p
    have d1 := hsys.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_const (0 : ℝ) (0 : (Fin g ⊕ Fin g) × Fin 3 → ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const l)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const p))
      (by simp)
    have dF : HasDerivAt (fun t : ℝ => F (t • p, entries u))
        (fderiv ℝ F (0, entries u) (p, 0)) 0 := by
      have := ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const p).prodMk (hasDerivAt_const 0 (entries u)))
        (y := (0, entries u)) (by simp)
      simpa [Function.comp_def] using this
    have dR : HasDerivAt (fun t : ℝ => Rᵀ *ᵥ (t • l)) (Rᵀ *ᵥ l) 0 := by
      simpa [Matrix.mulVec_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (Rᵀ *ᵥ l)
    have d2 := (((leftCoords (f u)).hasFDerivAt.comp_hasDerivAt 0
      (dF.sub_const (H (entries v)))).prodMk
        (hasDerivAt_const 0 (sliceCoords z (entries z)))).add
          (dR.prodMk (hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)))
    simp only [one_smul] at d1
    refine d1.unique ((d2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv
      (by simp))
    simp only [Function.comp_apply, chartSystem, meetingEquations, chart_zero, id_eq]
    rfl
  have horb : ∀ m, L ((orbitMatrix z *ᵥ m, 0), 0) = (0, orbitSlice z (tupleCoe z) 1 m) := by
    intro m
    obtain ⟨hct, hcv⟩ := hasTangents_chart z (orbitMatrix z *ᵥ m)
    have d1 := hsys.comp_hasDerivAt_of_eq 0
      ((((hasDerivAt_id (0 : ℝ)).smul_const (orbitMatrix z *ᵥ m)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ))).prodMk (hasDerivAt_const (0 : ℝ) (0 : P)))
      (by simp)
    simp only [one_smul] at d1
    refine d1.unique (HasDerivAt.congr_deriv ((hasDerivAt_meetingEquations (y := f u) (z := z)
      hf.smooth hh.smooth hFf hHh hct).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)) ?_)
    · simp only [Function.comp_apply, chartSystem, Matrix.mulVec_zero, id_eq]
      exact add_zero _
    · have hl : (fun b : Fin g × Fin 3 => (orbitMatrix z *ᵥ m) (Sum.inl b.1, b.2)) =
          orbitMatrix u *ᵥ m := funext fun b => orbitMatrix_comp_mulVec z Sum.inl m b.1 b.2
      have hr : (fun b : Fin g × Fin 3 => (orbitMatrix z *ᵥ m) (Sum.inr b.1, b.2)) =
          orbitMatrix v *ᵥ m := funext fun b => orbitMatrix_comp_mulVec z Sum.inr m b.1 b.2
      simp only [zero_smul, chart_zero, hcv, hl, hr]
      rw [show z ∘ Sum.inl = u from rfl, show z ∘ Sum.inr = v from rfl, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, (hf.isSignDefinedAt hu).mul_orbit,
        (hh.isSignDefinedAt hv).mul_orbit, he, sub_self, map_zero,
        sliceCoords_tangentEntries_orbit]
  rintro ⟨c, r⟩
  have hG : IsUnit (R * Rᵀ).det := isUnit_det_relatorDifferential_gram (hf.mem u hu).2
  let l := (R * Rᵀ)⁻¹ *ᵥ (R *ᵥ c)
  have hker : R *ᵥ (c - Rᵀ *ᵥ l) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, sub_self]
  obtain ⟨p, hp⟩ := hvel _ hker
  obtain ⟨m, hm⟩ := (LinearMap.injective_iff_surjective
    (f := (orbitSlice z (tupleCoe z) 1).toLinearMap)).1
    (CharacterVariety.injective_orbitSlice_self
      (isIrreducibleTuple_of_comp (z := z) (e := Sum.inl) hu) (.inl rfl)) r
  refine ⟨((0, l), p) + ((orbitMatrix z *ᵥ m, 0), 0), ?_⟩
  rw [map_add, hpar, horb, hp, leftCoords_tangentEntries, sub_add_cancel,
    ← show orbitSlice z (tupleCoe z) 1 m = r from hm, Prod.mk_add_mk, add_zero, zero_add]

/-- Near a meeting whose value the parameters move in all directions of the kernel of the relator,
for almost every small parameter the meetings are transverse and, up to conjugation, finitely
many. -/
theorem exists_regular_neighbourhood {π : Type*} [Fintype π]
    {F : (π → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g} (hF : ContDiff ℝ ∞ F)
    {f : (π → ℝ) → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : ∀ p, IsSurfaceMap (f p)) (hFf : ∀ p u, F (p, entries u) = entries (f p u))
    {h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hh : IsSurfaceMap h)
    {u v : SUTwoTuple (Fin g)} (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v)
    (he : f 0 u = h v)
    (hvel : ∀ w, relatorDifferential (f 0 u) *ᵥ w = 0 →
      ∃ p, fderiv ℝ F (0, entries u) (p, 0) = tangentEntries (entries (f 0 u)) w) :
    ∃ W ∈ 𝓝 (u, v), ∃ δ > 0, ∃ B : Set (π → ℝ), volume B = 0 ∧ ∀ p, ‖p‖ < δ → p ∉ B →
      ∃ T : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)),
        (∀ x ∈ T, IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ f p x.1 = h x.2 ∧
          IsTransverseAt (f p) h x.1 x.2) ∧
        ∀ x ∈ W, IsIrreducibleTuple x.1 → IsIrreducibleTuple x.2 → f p x.1 = h x.2 →
          ∃ y ∈ T, ∃ k, conjugate k y.1 = x.1 ∧ conjugate k y.2 = x.2 := by
  classical
  obtain ⟨H', hH', hH'h⟩ := isSmoothFamily_iff.1 hh.smooth
  set H := H' 0
  have hH : ContDiff ℝ ∞ H := hH'.comp (contDiff_const.prodMk contDiff_id)
  have hHh : ∀ w, H (entries w) = entries (h w) := fun w => hH'h 0 w
  set z := Sum.elim u v with hz
  set S := chartSystem F H (f 0 u) z with hS
  let O₁ : Set ((((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × (π → ℝ)) :=
    {q | q.1.1 ∈ chartBall (Fin g ⊕ Fin g)}
  have hO₁ : IsOpen O₁ := isOpen_chartBall.preimage (continuous_fst.comp continuous_fst)
  have hS1 : ContDiffOn ℝ ∞ S O₁ := fun q hq =>
    (contDiffAt_chartSystem hF hH hq).contDiffWithinAt
  let O := O₁ ∩ (fun q => fderiv ℝ S q) ⁻¹' {L | Surjective L}
  have hO : IsOpen O := (hS1.continuousOn_fderiv_of_isOpen hO₁ (by simp)).isOpen_inter_preimage hO₁
    isOpen_setOf_surjective
  have hB := measure_setOf_singular_solution_eq_zero (volume : Measure (π → ℝ))
    (X := ((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ))
    (V := ((Fin g × Fin 2) × Fin 3 → ℝ) × (Fin 3 → ℝ))
    (by simp [Fintype.card_sum]; omega) hO ((hS1.mono inter_subset_left).of_le (by simp))
    fun q hq _ => hq.2
  have hmem : ((0, 0), 0) ∈ O := ⟨zero_mem_chartBall,
    surjective_fderiv_chartSystem hF hH (hf 0) hh (fun w => hFf 0 w) hHh hu hv he hvel⟩
  have hzirr := isIrreducibleTuple_of_comp (z := z) (e := Sum.inl) hu
  let I : Set (Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) :=
    {τ | Injective (orbitSlice z τ 1)}
  have hI : IsOpen I := ContinuousLinearMap.isOpen_injective.preimage
    ((CharacterVariety.continuous_orbitSlice z).comp (continuous_id.prodMk continuous_const))
  have hIz : ∀ᶠ a in 𝓝 (0 : (Fin g ⊕ Fin g) × Fin 3 → ℝ), tupleCoe (chart z a) ∈ I := by
    have hc : ContinuousAt (fun a i => of (entries (chart z a) i)) 0 :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun r => continuousAt_pi.2 fun s =>
        continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_pi.1
          (contDiffAt_entries_chart z zero_mem_chartBall).continuousAt i) r) s
    refine hc.preimage_mem_nhds (hI.mem_nhds ?_)
    rw [chart_zero]
    exact CharacterVariety.injective_orbitSlice_self hzirr (.inl rfl)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hmem)
  obtain ⟨σ, hσ, hσsub⟩ := Metric.mem_nhds_iff.1 hIz
  set r := min ρ σ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hin : ∀ a, ‖a‖ ≤ r → ∀ p : π → ℝ, ‖p‖ < ρ →
      ((a, 0), p) ∈ O ∧ tupleCoe (chart z a) ∈ I := fun a ha p hp => by
    have h1 : r < ρ := by have := min_le_left ρ σ; linarith
    have h2 : r < σ := by have := min_le_right ρ σ; linarith
    exact ⟨hρsub (mem_ball_zero_iff.2 (by
      simp only [Prod.norm_def, norm_zero, max_lt_iff]
      exact ⟨⟨ha.trans_lt h1, hρ⟩, hp⟩)), hσsub (mem_ball_zero_iff.2 (ha.trans_lt h2))⟩
  have hW : (fun x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) => Sum.elim x.1 x.2) ⁻¹'
      {x | ∃ k a, ‖a‖ < r ∧ conjugate k x = chart z a ∧ sliceCoords z (entries (chart z a)) = 0} ∈
        𝓝 (u, v) := by
    refine Continuous.continuousAt (continuous_pi fun i => ?_) |>.preimage_mem_nhds
      (exists_conjugate_mem_chart z hr0)
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  refine ⟨_, hW, ρ, hρ, _, hB, fun p hp hpB => ?_⟩
  let Sol : Set ((Fin g ⊕ Fin g) × Fin 3 → ℝ) :=
    {a | a ∈ Metric.closedBall 0 r ∧ S ((a, 0), p) = 0}
  have hreg : ∀ a ∈ Sol, ∀ w, fderiv ℝ S ((a, 0), p) (w, 0) = 0 → w = 0 := fun a ha w hw =>
    by_contra fun hne => hpB
      ⟨(a, 0), (hin a (mem_closedBall_zero_iff.1 ha.1) p hp).1, ha.2, w, hne, hw⟩
  have hfin : Sol.Finite := by
    let j : ((Fin g ⊕ Fin g) × Fin 3 → ℝ) →L[ℝ]
        (((Fin g ⊕ Fin g) × Fin 3 → ℝ) × (Fin 3 → ℝ)) × (π → ℝ) :=
      (((ContinuousLinearMap.id ℝ _).prod 0).prod 0)
    have hj : ∀ a, HasFDerivAt (fun b => ((b, (0 : Fin 3 → ℝ)), p)) j a := fun a =>
      ((hasFDerivAt_id a).prodMk (hasFDerivAt_const 0 a)).prodMk (hasFDerivAt_const p a)
    have hd : ∀ a, ‖a‖ ≤ r → HasFDerivAt (fun b => S ((b, 0), p))
        ((fderiv ℝ S ((a, 0), p)).comp j) a := fun a ha =>
      HasFDerivAt.comp (f := fun b => ((b, (0 : Fin 3 → ℝ)), p)) a
        ((contDiffAt_chartSystem hF hH (hin a ha p hp).1.1).differentiableAt
          (by simp)).hasFDerivAt (hj a)
    refine IsCompact.finite ((isCompact_closedBall 0 r).of_isClosed_subset ?_ fun a ha => ha.1)
      (isDiscrete_iff_nhdsNE.2 fun a ha => ?_)
    · exact ContinuousOn.preimage_isClosed_of_isClosed (t := {0}) (fun a ha =>
        (hd a (mem_closedBall_zero_iff.1 ha)).continuousAt.continuousWithinAt)
        Metric.isClosed_closedBall isClosed_singleton
    · obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
        ((fderiv ℝ S ((a, 0), p)).comp j).toLinearMap
        (LinearMap.ker_eq_bot'.2 fun w hw => congrArg Prod.fst (hreg a ha (w, 0) hw))
      refine inf_principal_eq_bot.2 (((hd a (mem_closedBall_zero_iff.1 ha.1)).eventually_ne
        (c := 0) ⟨C, hC⟩).mono fun b hb hbS => hb hbS.2)
  let G : Set ((Fin g ⊕ Fin g) × Fin 3 → ℝ) := {a | a ∈ Sol ∧
    IsIrreducibleTuple (chart z a ∘ Sum.inl) ∧ IsIrreducibleTuple (chart z a ∘ Sum.inr) ∧
      f p (chart z a ∘ Sum.inl) = h (chart z a ∘ Sum.inr)}
  have hG : G.Finite := hfin.subset fun a ha => ha.1
  refine ⟨hG.toFinset.image fun a => (chart z a ∘ Sum.inl, chart z a ∘ Sum.inr),
    fun x hx => ?_, fun x hx hx1 hx2 hxe => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hsol, hau, hav, hae⟩ := hG.mem_toFinset.1 ha
    obtain ⟨haO, haI⟩ := hin a (mem_closedBall_zero_iff.1 hsol.1) p hp
    exact ⟨hau, hav, hae, isTransverseAt_of_regular hF hH (hf p) hh (fun w => hFf p w) hHh
      haO.1 haI (hreg a hsol) hau hav hae⟩
  · obtain ⟨k, a, har, hka, hsl⟩ := hx
    have hl : chart z a ∘ Sum.inl = conjugate k x.1 := by rw [← hka]; rfl
    have hr' : chart z a ∘ Sum.inr = conjugate k x.2 := by rw [← hka]; rfl
    have hmeet : f p (chart z a ∘ Sum.inl) = h (chart z a ∘ Sum.inr) := by
      rw [hl, hr', (hf p).map_conjugate, hh.map_conjugate, hxe]
    have hSa : S ((a, 0), p) = 0 := by
      refine Prod.ext ?_ ?_
      · simp only [hS, chartSystem, meetingEquations, Matrix.mulVec_zero, Prod.fst_add, add_zero,
          Prod.fst_zero]
        rw [show entries (chart z a) ∘ Sum.inl = entries (chart z a ∘ Sum.inl) from rfl,
          show entries (chart z a) ∘ Sum.inr = entries (chart z a ∘ Sum.inr) from rfl,
          hFf, hHh, hmeet, sub_self, map_zero]
      · simp [hS, chartSystem, meetingEquations, hsl]
    refine ⟨_, Finset.mem_image_of_mem _ (hG.mem_toFinset.2
      ⟨⟨mem_closedBall_zero_iff.2 har.le, hSa⟩, hl ▸ hx1.conj k, hr' ▸ hx2.conj k, hmeet⟩),
      k⁻¹, ?_, ?_⟩
    · simp only [hl]
      funext i
      simp [conjugate, mul_assoc]
    · simp only [hr']
      funext i
      simp [conjugate, mul_assoc]

end Canon.CassonHeegaard.Transverse

end
