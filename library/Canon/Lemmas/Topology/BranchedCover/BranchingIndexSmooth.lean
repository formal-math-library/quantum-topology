import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Smooth branching indices from charts, and from holomorphic coordinates on surfaces

* `HasSmoothBranchingIndex.of_charts`: any two smooth charts in which a map is
  `(z, t) ↦ (z ^ m, t)` and the branch set is the axis give the smooth branching index `m` at the
  points on the axis.
* `exists_partialDiffeomorph_of_hasDerivAt`: a function which is smooth near a point and has a
  nonzero complex derivative there is a local coordinate.
* `HasSmoothBranchingIndex.of_prod_zero`: for a zero space `F`, an index of `f × id` is one of
  the map `f` of the plane.
* `hasSmoothBranchingIndex_of_sub_eq_pow`: if `f - f a = φ ^ m` for such a coordinate `φ` vanishing
  at `a`, then `m` is the smooth branching index of `f` at `a`, both as a map of surfaces and,
  times the identity of a space of directions along the branch set, in higher dimensions.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The rescaling `(z, t) ↦ (a z, b t + t₀)` as a diffeomorphism. -/
def axisScaleDiffeomorph (a : ℂ) (ha : a ≠ 0) (b : ℝ) (hb : b ≠ 0) (t₀ : F) :
    Diffeomorph 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (ℂ × F) (ℂ × F) ∞ where
  toEquiv := (axisScale a ha b hb t₀).toEquiv
  contMDiff_toFun :=
    ((contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_snd.const_smul b).add contDiff_const)).contMDiff
  contMDiff_invFun := by
    have h : ⇑(axisScale a ha b hb t₀).toEquiv.symm =
        fun q : ℂ × F => (a⁻¹ * q.1, b⁻¹ • (q.2 - t₀)) := by
      funext q
      rw [Equiv.symm_apply_eq]
      simp [axisScale_apply, smul_smul, hb, ha]
    rw [h]
    exact ((contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_snd.sub contDiff_const).const_smul b⁻¹)).contMDiff

/-- The cylinder, as a partial diffeomorphism to itself by the identity. -/
def branchingCylinderDiffeomorph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PartialDiffeomorph 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (ℂ × F) (ℂ × F) ∞ where
  toPartialEquiv := PartialEquiv.ofSet branchingCylinder
  open_source := isOpen_branchingCylinder
  open_target := isOpen_branchingCylinder
  contMDiffOn_toFun := contMDiffOn_id
  contMDiffOn_invFun := contMDiffOn_id

section

variable {E E' H H' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X] {p : M → X} {B : Set X} {x : M} {m : ℕ}

/-- Smooth charts in which `p` is `(z, t) ↦ (z ^ m, t)`, and `B` is the axis, give the smooth
branching index `m` at each point on the axis. -/
theorem HasSmoothBranchingIndex.of_charts (hm : 0 < m)
    {e : PartialDiffeomorph I 𝓘(ℝ, ℂ × F) M (ℂ × F) ∞}
    {e' : PartialDiffeomorph J 𝓘(ℝ, ℂ × F) X (ℂ × F) ∞} (hx : x ∈ e.source) (hx0 : (e x).1 = 0)
    (hmaps : MapsTo p e.source e'.source)
    (hf : ∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2))
    (hB : ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0) :
    HasSmoothBranchingIndex F I J p B x m := by
  set t₀ := (e x).2 with ht₀
  have hex : e x = (0, t₀) := Prod.ext hx0 rfl
  have h1 : (0, t₀) ∈ e.target := hex ▸ e.map_source hx
  have h2 : (0, t₀) ∈ e'.target := by
    have h := e'.map_source (hmaps hx)
    change e' (p x) ∈ e'.target at h
    rwa [hf x hx, hx0, zero_pow hm.ne'] at h
  obtain ⟨r, hr, hrC, hA1, hA1'⟩ := exists_axisScale_mem hm (e.open_target.mem_nhds h1)
    (e'.open_target.mem_nhds h2)
  set A := axisScale (r : ℂ) hrC r hr.ne' t₀ with hA
  set A' := axisScale ((r : ℂ) ^ m) (pow_ne_zero _ hrC) r hr.ne' t₀ with hA'
  let E₀ := ((branchingCylinderDiffeomorph F).trans
    (axisScaleDiffeomorph (r : ℂ) hrC r hr.ne' t₀).toPartialDiffeomorph).trans e.symm
  let E₁ := ((branchingCylinderDiffeomorph F).trans
    (axisScaleDiffeomorph ((r : ℂ) ^ m) (pow_ne_zero _ hrC) r hr.ne' t₀).toPartialDiffeomorph).trans
      e'.symm
  have hs₀ : E₀.source = branchingCylinder := by
    refine Subset.antisymm (fun q hq => hq.1.1) fun q hq => ⟨⟨hq, trivial⟩, hA1 q hq⟩
  have hs₁ : E₁.source = branchingCylinder := by
    refine Subset.antisymm (fun q hq => hq.1.1) fun q hq => ⟨⟨hq, trivial⟩, hA1' q hq⟩
  have key : ∀ q : ℂ × F, A'.symm ((A q).1 ^ m, (A q).2) = (q.1 ^ m, q.2) := by
    intro q
    rw [A'.symm_apply_eq]
    simp [hA, hA', axisScale_apply, mul_pow]
  have hEv : ∀ y, E₀.symm y = A.symm (e y) := fun y => rfl
  have hEv' : ∀ y, E₁.symm y = A'.symm (e' y) := fun y => rfl
  have hS : ∀ y, y ∈ E₀.symm.source → y ∈ e.source ∧ A.symm (e y) ∈ branchingCylinder := by
    rintro y ⟨hy, -, hy'⟩
    exact ⟨hy, hy'⟩
  have hS' : ∀ y, y ∈ E₁.symm.source ↔ y ∈ e'.source ∧ A'.symm (e' y) ∈ branchingCylinder := by
    intro y
    exact ⟨fun ⟨hy, _, hy'⟩ => ⟨hy, hy'⟩, fun ⟨hy, hy'⟩ => ⟨hy, trivial, hy'⟩⟩
  have hEx : E₀.symm x = (0, 0) := by
    rw [hEv, A.symm_apply_eq, hex]
    simp [hA, axisScale_apply]
  refine ⟨hm, E₀.symm, E₁.symm, ⟨hx, trivial, ?_⟩, hs₀, hs₁, fun y hy => ?_, hEx,
    fun y hy => ?_, fun y hy => ?_⟩
  · show A.symm (e x) ∈ branchingCylinder
    rw [← hEv, hEx]
    exact zero_mem_branchingCylinder
  · obtain ⟨hy1, hy2⟩ := hS y hy
    refine (hS' _).2 ⟨hmaps hy1, ?_⟩
    rw [hf y hy1, ← A.apply_symm_apply (e y), key]
    obtain ⟨h1, h2⟩ := mem_branchingCylinder_iff.1 hy2
    exact mem_branchingCylinder_iff.2
      ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 hm.ne', h2⟩
  · rw [hEv', hEv, hf y (hS y hy).1, ← key (A.symm (e y)), A.apply_symm_apply]
  · have h : ∀ q : ℂ × F, (A' q).1 = 0 ↔ q.1 = 0 := fun q => by
      simp [hA', axisScale_apply, hr.ne']
    rw [hB y ((hS' y).1 hy).1, hEv', ← h (A'.symm (e' y)), A'.apply_symm_apply]

end

/-- A function which is smooth near `a` and has a nonzero complex derivative at `a` is a smooth
local coordinate there. -/
theorem exists_partialDiffeomorph_of_hasDerivAt {φ : ℂ → ℂ} {a d : ℂ}
    (hφ : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ φ z) (hd : HasDerivAt φ d a) (hd0 : d ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞, a ∈ Φ.source ∧ EqOn φ Φ Φ.source := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hφ.mono fun z hz => hz.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hd.complexToReal_fderiv.fderiv]
  have hb : Function.Bijective ⇑(d • (1 : ℂ →L[ℝ] ℂ)) := by
    refine ⟨fun u v huv => mul_left_cancel₀ hd0 (by simpa using huv), fun v => ⟨d⁻¹ * v, ?_⟩⟩
    simp [mul_inv_cancel_left₀ hd0]
  exact hb

/-- The translation `u ↦ u - c` of the plane, times the identity. -/
def subFstDiffeomorph (c : ℂ) :
    Diffeomorph 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (ℂ × F) (ℂ × F) ∞ where
  toFun q := (q.1 - c, q.2)
  invFun q := (q.1 + c, q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff

/-- A coordinate of the plane times the identity of `F`. -/
def prodIdDiffeomorph (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (ℂ × F) (ℂ × F) ∞ where
  toPartialEquiv := Φ.toPartialEquiv.prod (PartialEquiv.refl F)
  open_source := Φ.open_source.prod isOpen_univ
  open_target := Φ.open_target.prod isOpen_univ
  contMDiffOn_toFun :=
    ((Φ.contMDiffOn_toFun.contDiffOn.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
      contDiff_snd.contDiffOn).contMDiffOn
  contMDiffOn_invFun :=
    ((Φ.contMDiffOn_invFun.contDiffOn.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
      contDiff_snd.contDiffOn).contMDiffOn

/-- If `f - f a` is the `m`-th power of a coordinate vanishing at `a`, and near `f a` the branch
set is that point alone, then `f` times the identity of `F` has smooth branching index `m` over
the branch set times `F` at the points over `a`. -/
theorem hasSmoothBranchingIndex_prod_of_sub_eq_pow {f φ : ℂ → ℂ} {a d : ℂ} {S : Set ℂ} {m : ℕ}
    (hm : 0 < m) (hf : ContinuousAt f a) (hS : ∀ᶠ u in 𝓝 (f a), u ∈ S ↔ u = f a)
    (hφ : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ φ z) (hd : HasDerivAt φ d a) (hd0 : d ≠ 0) (h0 : φ a = 0)
    (heq : ∀ᶠ z in 𝓝 a, f z - f a = φ z ^ m) (t : F) :
    HasSmoothBranchingIndex F 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (fun q : ℂ × F => (f q.1, q.2))
      (Prod.fst ⁻¹' S) (a, t) m := by
  obtain ⟨Φ, ha, hΦ⟩ := exists_partialDiffeomorph_of_hasDerivAt hφ hd hd0
  obtain ⟨V, hVS, hV, haV⟩ := eventually_nhds_iff.1 hS
  obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 (heq.and (hf.eventually (hV.mem_nhds haV)))
  let restr : ∀ U : Set (ℂ × F), IsOpen U →
      PartialDiffeomorph 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (ℂ × F) (ℂ × F) ∞ := fun U hU =>
    { toPartialEquiv := PartialEquiv.ofSet U
      open_source := hU
      open_target := hU
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  let e := (restr _ (hWo.prod (isOpen_univ (X := F)))).trans (prodIdDiffeomorph Φ)
  let e' := (restr _ (hV.prod (isOpen_univ (X := F)))).trans
    (subFstDiffeomorph (F := F) (f a)).toPartialDiffeomorph
  refine HasSmoothBranchingIndex.of_charts hm (e := e) (e' := e') ⟨⟨haW, trivial⟩, ha, trivial⟩
    ?_ (fun q hq => ⟨⟨(hW _ hq.1.1).2, trivial⟩, trivial⟩) (fun q hq => ?_) fun q hq => ?_
  · show Φ a = 0
    rw [← hΦ ha, h0]
  · show (f q.1 - f a, q.2) = (Φ q.1 ^ m, q.2)
    rw [(hW _ hq.1.1).1, show φ q.1 = Φ q.1 from hΦ hq.2.1]
  · show q.1 ∈ S ↔ q.1 - f a = 0
    rw [hVS _ hq.1.1, sub_eq_zero]

/-- A map `f × id` of `ℂ × F` with `F` a zero space is `f` on the plane. -/
theorem HasSmoothBranchingIndex.of_prod_zero [Unique F] {f : ℂ → ℂ} {a : ℂ} {t : F} {S : Set ℂ}
    {m : ℕ} (h : HasSmoothBranchingIndex F 𝓘(ℝ, ℂ × F) 𝓘(ℝ, ℂ × F) (fun q : ℂ × F => (f q.1, q.2))
      (Prod.fst ⁻¹' S) (a, t) m) : HasSmoothBranchingIndex F 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f S a m := by
  obtain rfl : t = default := Unique.eq_default t
  obtain ⟨hm, e, e', hx, het, het', hmaps, hex, hef, hB⟩ := h
  let L := (ContinuousLinearEquiv.prodUnique ℝ ℂ F).symm.toDiffeomorph.toPartialDiffeomorph
  refine ⟨hm, L.trans e, L.trans e', ⟨trivial, ?_⟩, ?_, ?_, fun y hy => ⟨trivial, hmaps hy.2⟩, ?_,
    fun y hy => hef _ hy.2, fun y hy => hB _ hy.2⟩
  · exact hx
  · show e.target ∩ e.toPartialEquiv.symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ, het]
  · show e'.target ∩ e'.toPartialEquiv.symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ, het']
  · exact hex

/-- For maps of surfaces: if `f - f a` is the `m`-th power of a coordinate vanishing at `a`, and
near `f a` the branch set is that point alone, then the smooth branching index of `f` at `a` is
`m`; the space of directions along the branch set is any zero space. -/
theorem hasSmoothBranchingIndex_of_sub_eq_pow [Unique F] {f φ : ℂ → ℂ} {a d : ℂ} {S : Set ℂ}
    {m : ℕ} (hm : 0 < m) (hf : ContinuousAt f a) (hS : ∀ᶠ u in 𝓝 (f a), u ∈ S ↔ u = f a)
    (hφ : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ φ z) (hd : HasDerivAt φ d a) (hd0 : d ≠ 0) (h0 : φ a = 0)
    (heq : ∀ᶠ z in 𝓝 a, f z - f a = φ z ^ m) :
    HasSmoothBranchingIndex F 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f S a m :=
  (hasSmoothBranchingIndex_prod_of_sub_eq_pow (F := F) hm hf hS hφ hd hd0 h0 heq
    default).of_prod_zero
