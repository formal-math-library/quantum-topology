import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder

/-!
# Traces of families of cylinders along moving parameters

Let `M ⊆ ℝ^r × ℝ × |Δ^l|_e` be a family of cylinders (the vertical line is tangent at each point)
and `P u e` a smooth path in `u` of sum preserving maps of parameters.  The points `(v, u, s)` with
`(v, u, P u s) ∈ M` form a family over `|Δ^m|_e`, the trace of the family along `P`, and the
orthogonal projection carries its vertical tangent spaces isomorphically onto those of `M`, by
which it inherits structures.  Where `P` is constant in `u` it is the pullback of the cylinders.

## Main definitions

* `StableMappingClass.Trace.IsPath P`: smooth paths of sum preserving maps.
* `StableMappingClass.Trace.traceTotal`: the map `(v, u, s) ↦ (v, u, P u s)`.
* `StableMappingClass.Trace.traceMap`: the inherited structure.

## Main results

* `StableMappingClass.Trace.isFamily_trace`, `StableMappingClass.Trace.isBundleMap_traceMap`.
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Module Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {r l m d n : ℕ}

/-- A smooth path of maps `ℝ^(m+1) → ℝ^(l+1)` preserving the sum of the coordinates. -/
def IsPath (P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (Fin (m + 1) → ℝ) => P p.1 p.2) ∧
    ∀ u e, ∑ j, P u e j = ∑ i, e i

variable {P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}

/-- The speed of a path. -/
def speed (P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (u : ℝ) (e : Fin (m + 1) → ℝ) :
    Fin (l + 1) → ℝ :=
  deriv (fun u => P u e) u

/-- The point of the extended simplex at a time and a parameter. -/
def pathPoint (hP : IsPath P) (u : ℝ) (s : ExtSimplex m) : ExtSimplex l :=
  ⟨P u s.1, (hP.2 u s.1).trans s.2⟩

/-- The map along which the trace is pulled back. -/
def traceTotal (hP : IsPath P) (x : Total r 1 m) : Total r 1 l :=
  (x.1, x.2.1, pathPoint hP (x.2.1 0) x.2.2)

/-- The same map of the ambient spaces. -/
def ambientTrace (P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (e : Ambient r 1 m) :
    Ambient r 1 l :=
  (e.1, e.2.1, P (e.2.1 0) e.2.2)

/-- The map of ambient spaces is smooth. -/
theorem contDiff_ambientTrace (hP : IsPath P) : ContDiff ℝ ∞ (ambientTrace (r := r) P) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (hP.1.comp
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))))

/-- The map is continuous. -/
theorem continuous_traceTotal (hP : IsPath P) : Continuous (traceTotal (r := r) hP) := by
  have h : Continuous fun x : Total r 1 m =>
      (fun p : ℝ × (Fin (m + 1) → ℝ) => P p.1 p.2) (x.2.1 0, x.2.2.1) :=
    hP.1.continuous.comp
      (((continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk (h.subtype_mk _))

/-- The map of ambient spaces restricts to the map. -/
theorem toAmbient_traceTotal (hP : IsPath P) (x : Total r 1 m) :
    (traceTotal hP x).toAmbient = ambientTrace P x.toAmbient := rfl

/-- Preimages under the map of ambient spaces. -/
theorem preimage_ambientTrace_image (hP : IsPath P) (M : Set (Total r 1 l)) :
    ambientTrace P ⁻¹' (Total.toAmbient '' M) = Total.toAmbient '' (traceTotal hP ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hs : x.2.2.1 = P (e.2.1 0) e.2.2 := congrArg (fun y : Ambient r 1 l => y.2.2) hxe
    have hsum : ∑ i, e.2.2 i = 1 := by rw [← hP.2 (e.2.1 0), ← hs]; exact x.2.2.2
    refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), ?_, rfl⟩
    have h : traceTotal hP (e.1, e.2.1, ⟨e.2.2, hsum⟩) = x :=
      Total.toAmbient_injective hxe.symm
    simpa [h] using hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨traceTotal hP x, hx, rfl⟩

/-- The derivative of the map of ambient spaces. -/
theorem exists_fderiv_ambientTrace (hP : IsPath P) (x : Ambient r 1 m) :
    ∃ D : (Fin (m + 1) → ℝ) →L[ℝ] Fin (l + 1) → ℝ, (∀ w, ∑ j, D w j = ∑ i, w i) ∧
      ∑ j, speed P (x.2.1 0) x.2.2 j = 0 ∧ ∀ e : Ambient r 1 m,
        fderiv ℝ (ambientTrace P) x e =
          (e.1, e.2.1, e.2.1 0 • speed P (x.2.1 0) x.2.2 + D e.2.2) := by
  set g : ℝ × (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ := fun p => P p.1 p.2 with hg
  have hgd : HasFDerivAt g (fderiv ℝ g (x.2.1 0, x.2.2)) (x.2.1 0, x.2.2) :=
    ((hP.1.differentiable (by simp)) _).hasFDerivAt
  let L : ℝ × (Fin (m + 1) → ℝ) →L[ℝ] Fin (l + 1) → ℝ := fderiv ℝ g (x.2.1 0, x.2.2)
  have hd : HasDerivAt (fun u => P u x.2.2) (L (1, 0)) (x.2.1 0) :=
    hgd.comp_hasDerivAt (f := fun u => (u, x.2.2)) (x.2.1 0)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have hL1 : L (1, 0) = speed P (x.2.1 0) x.2.2 := hd.deriv.symm
  have hsum : ∀ q : ℝ × (Fin (m + 1) → ℝ), ∑ j, L q j = ∑ i, q.2 i := by
    intro q
    let Sl : (Fin (l + 1) → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
    let Sm : ℝ × (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
      (∑ i, ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)
    have h1 : HasFDerivAt (fun y => Sl (g y)) (Sl.comp L) (x.2.1 0, x.2.2) :=
      Sl.hasFDerivAt.comp _ hgd
    have h2 : (fun y => Sl (g y)) = Sm := by
      funext y
      simpa [Sl, Sm] using hP.2 y.1 y.2
    rw [h2] at h1
    have h3 := congrArg (fun T : ℝ × (Fin (m + 1) → ℝ) →L[ℝ] ℝ => T q)
      (h1.unique Sm.hasFDerivAt)
    simpa [Sl, Sm] using h3
  refine ⟨L.comp (ContinuousLinearMap.inr ℝ ℝ _), fun w => by simpa using hsum (0, w), ?_,
    fun e => ?_⟩
  · rw [← hL1]
    simpa using hsum (1, 0)
  let prj : Ambient r 1 m →L[ℝ] ℝ × (Fin (m + 1) → ℝ) :=
    (((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)
  have h3 : HasFDerivAt (fun z : Ambient r 1 m => g (prj z)) (L.comp prj) x :=
    HasFDerivAt.comp (g := g) (g' := L) x hgd prj.hasFDerivAt
  let t : Ambient r 1 m →L[ℝ] Fin 1 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h : HasFDerivAt (ambientTrace P)
      ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) _).prod (t.prod (L.comp prj))) x :=
    hasFDerivAt_fst.prodMk (t.hasFDerivAt.prodMk h3)
  rw [h.fderiv]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change L (e.2.1 0, e.2.2) = e.2.1 0 • speed P (x.2.1 0) x.2.2 + L (0, e.2.2)
  rw [← hL1, ← map_smul, ← map_add]
  congr 1
  simp

/-- A family of cylinders: the height is regular everywhere. -/
def IsUpright (n : ℕ) (M : Set (Total r 1 l)) : Prop :=
  IsSubmersed n M ∧ ∀ x ∈ M, ((0, 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace M x

variable {M : Set (Total r 1 l)}

/-- On a family of cylinders the height is regular everywhere. -/
theorem IsUpright.isCutAt (hM : IsUpright n M) {y : Total r 1 l} (hy : y ∈ M) :
    IsCutAt n M y :=
  (isCutAt_iff hM.1 hy).2 ⟨(0, 1), hM.2 y hy, one_ne_zero⟩

/-- The tangent vectors over the time and the parameters. -/
theorem exists_tangent_over (hM : IsUpright n M) {y : Total r 1 l} (hy : y ∈ M) (t : ℝ)
    {w : Fin (l + 1) → ℝ} (hw : w ∈ simplexDirection l) :
    ∃ k ∈ tangentSpace (Total.toAmbient '' M) y.toAmbient, k.2.1 0 = t ∧ k.2.2 = w := by
  have hT := ((isSubmersiveOnAt_iff_map_tangentSpace
    (M := Total.toAmbient '' M) ⟨_, hy, rfl⟩).1 (hM.isCutAt hy)).2
  have hw' : ((fun _ => t, w) : ({j : Fin 1 // 0 ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) ∈
      Submodule.prod ⊤ (simplexDirection l) := ⟨trivial, hw⟩
  rw [← hT] at hw'
  obtain ⟨k, hk, hke⟩ := hw'
  exact ⟨k, hk, congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩, congrArg Prod.snd hke⟩

/-- The derivative of the map is transverse to a family of cylinders. -/
theorem exists_fderiv_ambientTrace_add (hP : IsPath P) (hM : IsUpright n M) {x : Total r 1 m}
    (hx : traceTotal hP x ∈ M) (y : Ambient r 1 l) :
    ∃ e' : Ambient r 1 m, ∃ k ∈ tangentSpace (Total.toAmbient '' M) (traceTotal hP x).toAmbient,
      y = fderiv ℝ (ambientTrace P) x.toAmbient e' + k := by
  obtain ⟨D, hDs, -, hD⟩ := exists_fderiv_ambientTrace hP x.toAmbient
  let a : Fin (m + 1) → ℝ := Pi.single 0 (∑ j, y.2.2 j)
  have hw : y.2.2 - D a ∈ simplexDirection l := by
    rw [mem_simplexDirection]
    simp [Finset.sum_sub_distrib, hDs, a]
  obtain ⟨k, hk, hk1, hk2⟩ := exists_tangent_over hM hx (y.2.1 0) hw
  refine ⟨(y.1 - k.1, 0, a), k, hk, ?_⟩
  rw [hD]
  refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) ?_)
  · rw [Subsingleton.elim i 0]
    simp [hk1]
  · simp [hk2]

/-- The trace of a family of cylinders is a family of manifolds. -/
theorem isSubmersed_trace (hP : IsPath P) (hM : IsUpright n M) :
    IsSubmersed n (traceTotal hP ⁻¹' M) := by
  intro x hx
  rw [← preimage_ambientTrace_image hP]
  obtain ⟨D, hDs, hsp, hD⟩ := exists_fderiv_ambientTrace hP x.toAmbient
  have hcut : IsCutAt n M (traceTotal hP x) := hM.isCutAt hx
  rw [IsCutAt, toAmbient_traceTotal] at hcut
  refine hcut.preimage_contDiff (contDiff_ambientTrace hP) ?_ ?_ ?_ fun e he => ?_
  · simp only [finrank_ambient]
    omega
  · intro K hK y
    let a : Fin (m + 1) → ℝ := Pi.single 0 (∑ j, y.2.2 j)
    have hw : y.2.2 - D a ∈ simplexDirection l := by
      rw [mem_simplexDirection]
      simp [Finset.sum_sub_distrib, hDs, a]
    obtain ⟨k, hk, hke⟩ := hK (fun _ => y.2.1 0, y.2.2 - D a) ⟨trivial, hw⟩
    have hk1 : k.2.1 0 = y.2.1 0 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = y.2.2 - D a := congrArg Prod.snd hke
    refine ⟨(y.1 - k.1, 0, a), k, hk, ?_⟩
    rw [hD]
    refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp [hk2]))
    rw [Subsingleton.elim i 0]
    simp [hk1]
  · intro K hK w hw
    have hDw : D w ∈ simplexDirection l := by
      rw [mem_simplexDirection, hDs]
      exact (mem_simplexDirection _).1 hw
    obtain ⟨k, hk, hke⟩ := hK (0, D w) ⟨trivial, hDw⟩
    have hk1 : k.2.1 0 = 0 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = D w := congrArg Prod.snd hke
    refine ⟨(k.1, 0, w), ?_, rfl⟩
    rw [hD]
    convert hk using 1
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (by simp [hk2]))
    rw [Subsingleton.elim i 0]
    simp [hk1]
  · rw [hD] at he
    have h := (mem_simplexDirection _).1 he.2
    refine (mem_simplexDirection _).2 ?_
    simp only [cutProj, simplexProj] at h ⊢
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hDs, hsp] using h

/-- The vertical vectors of the trace: `(v, t)` is vertical exactly when its image is tangent. -/
theorem mem_verticalSpace_trace (hP : IsPath P) (hM : IsUpright n M) {x : Total r 1 m}
    (hx : traceTotal hP x ∈ M) {v : (Fin r → ℝ) × (Fin 1 → ℝ)} :
    v ∈ verticalSpace (traceTotal hP ⁻¹' M) x ↔
      ((v.1, v.2, v.2 0 • speed P (x.2.1 0) x.2.2.1) : Ambient r 1 l) ∈
        tangentSpace (Total.toAmbient '' M) (traceTotal hP x).toAmbient := by
  obtain ⟨c, F, hF, hker⟩ := eq_tangentSpace_of_isSubmersiveOnAt (hM.1 _ hx)
  obtain ⟨D, -, -, hD⟩ := exists_fderiv_ambientTrace hP x.toAmbient
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
  have hcomp : fderiv ℝ (F ∘ ambientTrace P) x.toAmbient =
      (fderiv ℝ F (traceTotal hP x).toAmbient).comp (fderiv ℝ (ambientTrace P) x.toAmbient) :=
    fderiv_comp x.toAmbient (hFs.differentiable (by simp) _)
      ((contDiff_ambientTrace hP).differentiable (by simp) _)
  have hF' : IsLocalEquation (Total.toAmbient '' (traceTotal hP ⁻¹' M)) x.toAmbient
      (F ∘ ambientTrace P) := by
    refine ⟨hFs.comp (contDiff_ambientTrace hP), fun y => ?_, ambientTrace P ⁻¹' U,
      hU.preimage (contDiff_ambientTrace hP).continuous, hxU, ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj y
      obtain ⟨e', k, hk, rfl⟩ := exists_fderiv_ambientTrace_add hP hM hx e
      rw [hker] at hk
      refine ⟨e', ?_⟩
      have hk' : fderiv ℝ F (traceTotal hP x).toAmbient k = 0 := hk
      rw [hcomp, map_add, hk', add_zero]
      rfl
    · rw [← preimage_ambientTrace_image hP, ← preimage_inter, hMU, preimage_inter]
      rfl
  rw [mem_verticalSpace_iff, tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩, hker, LinearMap.mem_ker,
    LinearMap.mem_ker]
  change fderiv ℝ (F ∘ ambientTrace P) x.toAmbient (v.1, v.2, 0) = 0 ↔
    fderiv ℝ F (traceTotal hP x).toAmbient (v.1, v.2, _) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply, hD, map_zero, add_zero]
  rfl

/-- The orthogonal projection is injective on the vertical vectors of the trace. -/
theorem eq_zero_of_projection_eq_zero (hP : IsPath P) (hM : IsUpright n M) {x : Total r 1 m}
    (hx : traceTotal hP x ∈ M) {v : (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hv : v ∈ verticalSpace (traceTotal hP ⁻¹' M) x)
    (h0 : verticalProjection M (traceTotal hP x) v = 0) : v = 0 := by
  have hup := sum_mul_eq_zero_of_verticalProjection_eq_zero h0 (hM.2 _ hx)
  have ht : v.2 0 = 0 := by simpa using hup
  have hvert : v ∈ verticalSpace M (traceTotal hP x) := by
    rw [mem_verticalSpace_iff]
    have h := (mem_verticalSpace_trace hP hM hx).1 hv
    rwa [ht, zero_smul] at h
  rw [← verticalProjection_eq_self hvert, h0]

/-- The orthogonal projection between the vertical tangent spaces, a linear isomorphism. -/
def traceVertical (hP : IsPath P) (hM : IsUpright n M) {x : Total r 1 m}
    (hx : x ∈ traceTotal hP ⁻¹' M) :
    verticalSpace (traceTotal hP ⁻¹' M) x ≃ₗ[ℝ] verticalSpace M (traceTotal hP x) :=
  LinearMap.linearEquivOfInjective
    (((verticalProjection M (traceTotal hP x) : _ →ₗ[ℝ] _).comp (Submodule.subtype _)).codRestrict
      _ fun v => verticalProjection_mem _ _)
    (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun v hv => Subtype.ext (eq_zero_of_projection_eq_zero hP hM hx v.2
        (congrArg Subtype.val hv)))
    ((finrank_verticalSpace (isSubmersed_trace hP hM) hx).trans
      (finrank_verticalSpace hM.1 (x := traceTotal hP x) hx).symm)

variable {X : Type} {F : Type} {E : X → Type}

/-- The structure on the trace: the value at the orthogonal projection. -/
def traceMap (hP : IsPath P) (f : verticalBundle M → TotalSpace F E) :
    verticalBundle (traceTotal hP ⁻¹' M) → TotalSpace F E :=
  fun p => f ⟨(traceTotal hP p.1.1, verticalProjection M (traceTotal hP p.1.1) p.1.2), p.2.1,
    verticalProjection_mem _ _⟩

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- The structure on the trace is a bundle map. -/
theorem isBundleMap_traceMap (hP : IsPath P) (hM : IsUpright n M)
    {f : verticalBundle M → TotalSpace F E} (hf : IsBundleMap F M f) :
    IsBundleMap F (traceTotal hP ⁻¹' M) (traceMap hP f) := by
  obtain ⟨hfc, hL⟩ := hf
  refine ⟨hfc.comp (Continuous.subtype_mk (((continuous_traceTotal hP).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk ?_) _), fun x => ?_⟩
  · have h1 : Continuous fun p : verticalBundle (traceTotal hP ⁻¹' M) =>
        (⟨traceTotal hP p.1.1, p.2.1⟩ : M) :=
      ((continuous_traceTotal hP).comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    exact ((continuous_verticalProjection hM.1).comp h1).clm_apply
      (continuous_snd.comp continuous_subtype_val)
  · obtain ⟨b, L, hLb⟩ := hL ⟨traceTotal hP x.1, x.2⟩
    exact ⟨b, (traceVertical hP hM x.2).trans L,
      fun v => hLb (traceVertical hP hM x.2 v)⟩

/-- The trace is proper over the heights and parameters that the path carries into the base,
hence a family. -/
theorem isFamily_trace (hP : IsPath P) {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)}
    (hM : IsFamily d Ω M) (hup : IsUpright d M) :
    IsFamily d {p | (p.1, pathPoint hP (p.1 0) p.2) ∈ Ω} (traceTotal hP ⁻¹' M) where
  mem_domain x hx := hM.mem_domain _ hx
  isCompact_inter K hKΩ hK := by
    let q : (Fin 1 → ℝ) × ExtSimplex m → (Fin 1 → ℝ) × ExtSimplex l :=
      fun p => (p.1, pathPoint hP (p.1 0) p.2)
    have hq : Continuous q := by
      refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
      have h : Continuous fun p : (Fin 1 → ℝ) × ExtSimplex m =>
          (fun q : ℝ × (Fin (m + 1) → ℝ) => P q.1 q.2) (p.1 0, p.2.1) :=
        hP.1.continuous.comp (((continuous_apply (0 : Fin 1)).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      exact h
    have hC := hM.isCompact_inter (q '' K) (image_subset_iff.2 hKΩ) (hK.image hq)
    refine ((hC.image continuous_fst).prod hK).of_isClosed_subset ?_ ?_
    · have heq : traceTotal hP ⁻¹' M ∩ Prod.snd ⁻¹' K =
          traceTotal hP ⁻¹' (M ∩ Prod.snd ⁻¹' (q '' K)) ∩ Prod.snd ⁻¹' K := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, x.2, h.2, rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [heq]
      exact (hC.isClosed.preimage (continuous_traceTotal hP)).inter
        (hK.isClosed.preimage continuous_snd)
    · rintro x ⟨hx, hxK⟩
      exact ⟨⟨traceTotal hP x, ⟨hx, x.2, hxK, rfl⟩, rfl⟩, hxK⟩
  submersion := isSubmersed_trace hP hup

end StableMappingClass.Trace
