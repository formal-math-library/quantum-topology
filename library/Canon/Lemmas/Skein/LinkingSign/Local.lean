/-
The linking condition on a path transport is local along the centre lines.
-/
import Canon.Lemmas.Covering.TransportPuncturedTube
import Canon.Lemmas.Covering.TransportTubeLocal
import Canon.Lemmas.Skein.LinkingSign.CoreTubes

/-!
# The linking condition is local along the centre lines

A path transport `τ` with values in the signs on the complement of the centre lines of a family
of bands `b` is a linking transport (`Skein.IsLinkingTransport`) if it extends over none of the
centre lines.  In an oriented three-manifold this can be tested near a single point of every
centre line: `τ` *extends locally* over an open set `U` if some path transport on `U` agrees
with `τ` on the paths inside `U` which avoid the centre lines.

* `Skein.IsLinkingTransport.not_exists_local`: a linking transport extends locally over no open
  set which meets a centre line.
* `Skein.isLinkingTransport_of_local`: a transport which, for every centre line, does not extend
  locally over some set missing the other centre lines is a linking transport.
* `Skein.IsLinkingTransport.of_eqOn`: two families of bands whose centre lines agree inside an
  open set `V` which meets every centre line of the second family, and two transports which
  agree on the paths inside `V`: if the first is a linking transport, so is the second.  This
  is how the transports glued in the box of a crossing, or in a ball off the link, are seen to
  be linking transports.
* `Skein.IsLinkingTransport.toFun_eq_neg_one_of_isOpenEmbedding`: in any chart in which a centre
  line is a piece of a straight line, a linking transport has the value `-1` on the circles
  around that line.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}
  {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The centre lines of the bands of a family other than the `i`-th form a closed subset of a
Hausdorff manifold. -/
theorem IsBandFamily.isClosed_coreSetOff [T2Space M] (hb : IsBandFamily I b) (i : Fin n) :
    IsClosed (coreSetOff b i) := by
  have h : coreSetOff b i = ⋃ j ∈ {j : Fin n | j ≠ i}, range fun s : ℝ => b j (s, 0) := by
    ext x
    simp only [coreSetOff, mem_ofPred_eq, mem_iUnion, mem_range, exists_prop]
    constructor
    · rintro ⟨j, s, hj, rfl⟩
      exact ⟨j, hj, s, rfl⟩
    · rintro ⟨j, hj, s, rfl⟩
      exact ⟨j, s, hj, rfl⟩
  rw [h]
  refine (Set.toFinite _).isClosed_biUnion fun j _ => IsCompact.isClosed ?_
  have hper : Function.Periodic (fun s : ℝ => b j (s, 0)) 1 := fun s => hb.2.1 j s 0
  rw [← hper.image_Icc one_pos 0]
  exact isCompact_Icc.image ((hb.1 j).continuous.comp (by fun_prop))

/-- **A linking transport extends locally over no open set which meets a centre line.**  Let
`τ` be a linking transport of a family of bands `b` in an oriented Hausdorff three-manifold and
`U` an open set containing a point `b i (s, 0)` of a centre line.  No path transport on `U`
agrees with `τ` on all the paths inside `U` which avoid the centre lines. -/
theorem IsLinkingTransport.not_exists_local [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) (i : Fin n) (s : ℝ)
    {U : Set M} (hU : IsOpen U) (hs : b i (s, 0) ∈ U) :
    ¬∃ ρ : PathTransport ↥U ℤˣ, ∀ {x y : M} (p : Path x y) (hpU : ∀ t, p t ∈ U)
      (hp : ∀ t, p t ∈ (coreSet b)ᶜ), ρ.toFun (p.subtypeMk hpU) = τ.toFun (p.subtypeMk hp) := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨ν, h, hd, -, hν⟩ := hb.exists_isTubeMap_cores o hE isOpen_univ (subset_univ _)
  exact hτ i (PathTransport.exists_comap_inclusion_eq_of_local (h i)
    hb.isClosed_coreSet.isOpen_compl (compl_subset_compl.2 (coreSetOff_subset_coreSet b i))
    (IsBandFamily.range_subset_compl_coreSetOff hd hν i)
    (IsBandFamily.compl_coreSetOff_diff_eq hd hν i) τ hU (s₀ := 2 * Real.pi * s)
    (by rw [hν i s]; exact hs) ρ hρ)

/-- **A transport which extends locally over no centre line is a linking transport.**  Let `τ`
be a path transport with values in the signs on the complement of the centre lines of a family
of bands `b`.  If for every `i` there is a set `U` missing the centre lines other than the
`i`-th such that no path transport on `U` agrees with `τ` on all the paths inside `U` which
avoid the centre lines, then `τ` is a linking transport of `b`. -/
theorem isLinkingTransport_of_local {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ}
    (h : ∀ i, ∃ U : Set M, U ⊆ (coreSetOff b i)ᶜ ∧
      ¬∃ ρ : PathTransport ↥U ℤˣ, ∀ {x y : M} (p : Path x y) (hpU : ∀ t, p t ∈ U)
        (hp : ∀ t, p t ∈ (coreSet b)ᶜ),
        ρ.toFun (p.subtypeMk hpU) = τ.toFun (p.subtypeMk hp)) :
    IsLinkingTransport b τ := by
  rintro i ⟨ρ', rfl⟩
  obtain ⟨U, hU, hno⟩ := h i
  exact hno ⟨ρ'.comap ⟨inclusion hU, continuous_inclusion hU⟩, fun p hpU hp =>
    ρ'.toFun_congr _ _ fun t => rfl⟩

/-- **A transport which agrees with a linking transport near a point of every centre line is a
linking transport.**  Let `b` and `b'` be two families of bands in an oriented Hausdorff
three-manifold whose centre lines agree inside an open set `V` which meets every centre line of
`b'`.  Let `τ` be a linking transport of `b` and `τ'` a path transport with values in the signs
on the complement of the centre lines of `b'` which agrees with `τ` on the paths inside `V` that
avoid the centre lines.  Then `τ'` is a linking transport of `b'`. -/
theorem IsLinkingTransport.of_eqOn [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ)
    {τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ} {V : Set M} (hV : IsOpen V)
    (hVc : ∀ x ∈ V, x ∈ coreSet b ↔ x ∈ coreSet b') (hmeet : ∀ j, ∃ s, b' j (s, 0) ∈ V)
    (hττ' : ∀ {x y : M} (p : Path x y) (hp : ∀ t, p t ∈ (coreSet b)ᶜ)
      (hp' : ∀ t, p t ∈ (coreSet b')ᶜ), (∀ t, p t ∈ V) →
      τ'.toFun (p.subtypeMk hp') = τ.toFun (p.subtypeMk hp)) :
    IsLinkingTransport b' τ' := by
  refine isLinkingTransport_of_local fun j => ?_
  obtain ⟨s, hs⟩ := hmeet j
  refine ⟨V ∩ (coreSetOff b' j)ᶜ, inter_subset_right, ?_⟩
  rintro ⟨ρ, hρ⟩
  obtain ⟨i, s₁, hi⟩ : b' j (s, 0) ∈ coreSet b := (hVc _ hs).2 ⟨j, s, rfl⟩
  have hmem : b i (s₁, 0) ∈ V ∩ (coreSetOff b' j)ᶜ := by
    rw [hi]
    refine ⟨hs, ?_⟩
    rintro ⟨k, s', hk, hks⟩
    exact hk (hb'.2.2.2.1 k j s' 0 s 0 (by simp) (by simp) hks).1
  refine hτ.not_exists_local o hE hb i s₁ (hV.inter (hb'.isClosed_coreSetOff j).isOpen_compl)
    hmem ⟨ρ, fun p hpU hp => ?_⟩
  have hp' : ∀ t, p t ∈ (coreSet b')ᶜ := fun t ht => hp t ((hVc _ (hpU t).1).2 ht)
  rw [hρ p hpU hp', hττ' p hp hp' fun t => (hpU t).1]

/-- **A linking transport has the value `-1` on a circle around a centre line in a chart in
which the centre line is straight.**  Let `τ` be a linking transport of a family of bands `b` in
an oriented Hausdorff three-manifold and `ψ : ℝ × ℂ → M` an open embedding such that, in the
tube of the points `(t, w)` with `t` in the open interval `J` and `‖w‖ < ρ`, where `1 < ρ`, the
centre lines of `b` are the axis `w = 0`.  Then `τ` has the value `-1` on every loop which runs
once around the circle `s ↦ ψ (t₀, e^{2πis})`, for `t₀ ∈ J`. -/
theorem IsLinkingTransport.toFun_eq_neg_one_of_isOpenEmbedding [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) {ψ : ℝ × ℂ → M}
    (hψ : IsOpenEmbedding ψ) {J : Set ℝ} (hJo : IsOpen J) (hJ : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) {ρ : ℝ} (hρ : 1 < ρ)
    (hcore : ∀ q : ℝ × ℂ, q.1 ∈ J → ‖q.2‖ < ρ → (ψ q ∈ coreSet b ↔ q.2 = 0))
    {x : ↥(coreSet b)ᶜ} (μ : Path x x)
    (hμ : ∀ s : unitInterval,
      (μ s : M) = ψ (t₀, Complex.exp (2 * Real.pi * s * Complex.I))) :
    τ.toFun μ = -1 := by
  classical
  rcases Int.units_eq_one_or (τ.toFun μ) with h1 | h1
  swap
  · exact h1
  exfalso
  have hρ0 : ‖(0 : ℂ)‖ < ρ := by
    rw [norm_zero]
    exact zero_lt_one.trans hρ
  -- the chart on the tube minus its axis, and the pull-back of the transport
  have hg : ∀ q : ↥(PathTransport.puncturedTube J ρ), ψ q.1 ∈ (coreSet b)ᶜ := fun q hq =>
    (PathTransport.mem_puncturedTube.1 q.2).2.1
      ((hcore q.1 (PathTransport.mem_puncturedTube.1 q.2).1
        (PathTransport.mem_puncturedTube.1 q.2).2.2).1 hq)
  let g : C(↥(PathTransport.puncturedTube J ρ), ↥(coreSet b)ᶜ) :=
    ⟨fun q => ⟨ψ q.1, hg q⟩,
      Continuous.subtype_mk (hψ.continuous.comp continuous_subtype_val) _⟩
  let θ : PathTransport ↥(PathTransport.puncturedTube J ρ) ℤˣ :=
    { toFun := fun γ => τ.toFun (γ.map g.continuous)
      map_trans := fun γ γ' => by rw [Path.map_trans, τ.map_trans]
      map_homotopic := fun h => τ.map_homotopic (h.map g) }
  -- the circle around the axis
  have hcirc : ∀ s : unitInterval, (t₀, Complex.exp (2 * Real.pi * s * Complex.I)) ∈
      PathTransport.puncturedTube J ρ := by
    intro s
    refine ⟨ht₀, Complex.exp_ne_zero _, ?_⟩
    have e : (2 * Real.pi * ((s : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, e, Real.exp_zero]
    exact hρ
  let μ₀ : Path (⟨_, hcirc 0⟩ : ↥(PathTransport.puncturedTube J ρ)) ⟨_, hcirc 0⟩ :=
    { toFun := fun s => ⟨(t₀, Complex.exp (2 * Real.pi * s * Complex.I)), hcirc s⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := rfl
      target' := by
        refine Subtype.ext (congrArg₂ Prod.mk rfl ?_)
        rw [Icc.coe_one, Icc.coe_zero, Complex.ofReal_one, mul_one,
          Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] }
  have hθ : θ.toFun μ₀ = 1 := by
    rw [← h1]
    exact τ.toFun_congr _ _ fun s => Subtype.ext (hμ s).symm
  obtain ⟨u, hu⟩ := PathTransport.exists_gauge_of_meridian hJ ht₀ hρ θ μ₀ (fun s => rfl) hθ
  -- the image of the tube is an open set around a point of a centre line
  obtain ⟨i, s₁, hi⟩ : ψ (t₀, 0) ∈ coreSet b := (hcore (t₀, 0) ht₀ hρ0).2 rfl
  have hW : IsOpen {q : ℝ × ℂ | q.1 ∈ J ∧ ‖q.2‖ < ρ} :=
    (hJo.preimage continuous_fst).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  refine hτ.not_exists_local o hE hb i s₁ (hψ.isOpenMap _ hW)
    (by rw [hi]; exact ⟨(t₀, 0), ⟨ht₀, hρ0⟩, rfl⟩) ?_
  -- the coboundary of the potential, carried to the image of the tube
  let e : ℝ × ℂ ≃ₜ range ψ := hψ.toIsEmbedding.toHomeomorph
  have hUr : ψ '' {q : ℝ × ℂ | q.1 ∈ J ∧ ‖q.2‖ < ρ} ⊆ range ψ := image_subset_range _ _
  let w : ℝ × ℂ → ℤˣ := fun q =>
    if h : q ∈ PathTransport.puncturedTube J ρ then u ⟨q, h⟩ else 1
  refine ⟨(⟨fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl⟩ :
    PathTransport ↥(ψ '' {q : ℝ × ℂ | q.1 ∈ J ∧ ‖q.2‖ < ρ}) ℤˣ).gauge
      fun y => w (Function.invFun ψ y.1), fun {a c} p hpU hp => ?_⟩
  -- a path in the image which avoids the centre lines is the image of a path off the axis
  have happ : ∀ t, ψ (e.symm ⟨p t, hUr (hpU t)⟩) = p t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨p t, hUr (hpU t)⟩)
  have hmem : ∀ t, e.symm ⟨p t, hUr (hpU t)⟩ ∈ PathTransport.puncturedTube J ρ := by
    intro t
    obtain ⟨q, hq, hqt⟩ := hpU t
    have e1 : e.symm ⟨p t, hUr (hpU t)⟩ = q := hψ.injective ((happ t).trans hqt.symm)
    rw [e1]
    refine ⟨hq.1, fun h0 => hp t ?_, hq.2⟩
    rw [← hqt]
    exact (hcore q hq.1 hq.2).2 h0
  have hinv : ∀ t, Function.invFun ψ (p t) = e.symm ⟨p t, hUr (hpU t)⟩ := fun t =>
    (congrArg (Function.invFun ψ) (happ t)).symm.trans
      (Function.leftInverse_invFun hψ.injective _)
  let p' : Path (⟨_, hmem 0⟩ : ↥(PathTransport.puncturedTube J ρ)) ⟨_, hmem 1⟩ :=
    { toFun := fun t => ⟨e.symm ⟨p t, hUr (hpU t)⟩, hmem t⟩
      continuous_toFun := Continuous.subtype_mk
        (e.symm.continuous.comp (Continuous.subtype_mk p.continuous _)) _
      source' := rfl
      target' := rfl }
  have e2 : τ.toFun (p.subtypeMk hp) = θ.toFun p' :=
    τ.toFun_congr _ _ fun t => Subtype.ext (happ t).symm
  have ha : w (Function.invFun ψ a) = u ⟨_, hmem 0⟩ := by
    have h0 : Function.invFun ψ a = e.symm ⟨p 0, hUr (hpU 0)⟩ := by rw [← hinv 0, p.source]
    rw [h0]
    exact dif_pos (hmem 0)
  have hc : w (Function.invFun ψ c) = u ⟨_, hmem 1⟩ := by
    have h0 : Function.invFun ψ c = e.symm ⟨p 1, hUr (hpU 1)⟩ := by rw [← hinv 1, p.target]
    rw [h0]
    exact dif_pos (hmem 1)
  rw [e2, hu p', PathTransport.gauge_toFun]
  show (w (Function.invFun ψ a))⁻¹ * 1 * w (Function.invFun ψ c) = _
  rw [ha, hc, mul_one]

end Skein
