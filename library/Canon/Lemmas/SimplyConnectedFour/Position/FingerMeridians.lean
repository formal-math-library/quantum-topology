/-
A finger move between two charts makes their meridians commute.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.SimplyConnectedFour.Position.CrossedPlanes
import Canon.Lemmas.SimplyConnectedFour.Position.FingerChart
import Canon.Lemmas.SimplyConnectedFour.Position.FingerClass

/-!
# A finger move on meridian classes

Let `A` and `B` be closed surfaces with a connected complement of interior points, `fA` and `fB`
charts of each off the other, and `a`, `b` classes of their meridians.  A finger from `fA` to `fB`
along the path which joins the two meridians moves `B` by a family of diffeomorphisms, fixed
outside a compact set which meets `A` and `B` in the two charts only, to cross `A` in two more
points along fibres of `fA`.  The group of the old complement maps onto that of the new one; `a`
and `b` get commuting images and meridians of charts off that compact set go to meridians.

## Main definitions

* `SimplyConnectedFour.squeeze`: the plane pair squeezed into a product of discs.

## Main results

* `SimplyConnectedFour.exists_squeeze_avoid`: a squeezed chart avoiding finitely many points.
* `SimplyConnectedFour.Finger.exists_fingerMove_commute_within`: the move inside an open set.
* `SimplyConnectedFour.Finger.exists_fingerMove_commute`: the move.
-/

open Set Function Filter Topology unitInterval
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The plane pair squeezed into the discs of radius `r` about `0` and `w`. -/
def squeeze (r : ℝ) (w : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (OpenPartialHomeomorph.univBall 0 r z.1, OpenPartialHomeomorph.univBall w r z.2)

theorem squeeze_injective (r : ℝ) (w : ℂ) : Injective (squeeze r w) := fun a b h => by
  have h' := Prod.ext_iff.1 h
  exact Prod.ext ((OpenPartialHomeomorph.univBall 0 r).injOn (by simp) (by simp) h'.1)
    ((OpenPartialHomeomorph.univBall w r).injOn (by simp) (by simp) h'.2)

theorem squeeze_fst_eq_zero_iff (r : ℝ) (w : ℂ) (z : ℂ × ℂ) :
    (squeeze r w z).1 = 0 ↔ z.1 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp)
      (h.trans (OpenPartialHomeomorph.univBall_apply_zero 0 r).symm)
  · simp [squeeze, h]

theorem squeeze_mem {r : ℝ} (hr : 0 < r) (w : ℂ) (z : ℂ × ℂ) :
    squeeze r w z ∈ Metric.ball 0 r ×ˢ Metric.ball w r := by
  constructor
  all_goals
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)

/-- The meridian of a squeezed plane pair is a smaller circle about the new centre. -/
theorem squeeze_circle {r : ℝ} (hr : 0 < r) (w : ℂ) (t : ℝ) :
    squeeze r w (Complex.exp (2 * π * t * Complex.I), 0) =
      (((r / √2 : ℝ) : ℂ) * Complex.exp (2 * π * t * Complex.I), w) := by
  refine Prod.ext ?_ (OpenPartialHomeomorph.univBall_apply_zero w r)
  have h1 : ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := by
    rw [show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp [squeeze, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall, h1, div_eq_mul_inv]
  norm_num
  ring

theorem isLocalDiffeomorph_squeeze {r : ℝ} (hr : 0 < r) (w : ℂ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (squeeze r w) := by
  have h1 : ∀ c x : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univBall (E := ℂ) c r) x := fun c x =>
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
      { toPartialEquiv := (OpenPartialHomeomorph.univBall c r).toPartialEquiv
        open_source := (OpenPartialHomeomorph.univBall c r).open_source
        open_target := (OpenPartialHomeomorph.univBall c r).open_target
        contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
        contMDiffOn_invFun := (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono
          (OpenPartialHomeomorph.univBall_target c hr).subset).contMDiffOn }
    ⟨Φ, (OpenPartialHomeomorph.univBall_source c r).symm ▸ mem_univ _, eqOn_refl _ _⟩
  intro z
  have h2 := IsLocalDiffeomorphAt.prodMap (h1 0 z.1) (h1 w z.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact h2

variable {M : Type*} [TopologicalSpace M] {A B : Set M} {f : ℂ × ℂ → M}

/-- A squeezed plane chart is one. -/
theorem IsPlaneChart.squeeze (h : IsPlaneChart A B f) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    IsPlaneChart A B (f ∘ squeeze r w) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((isLocalDiffeomorph_squeeze hr w).isLocalHomeomorph.isOpenEmbedding_of_injective
      (squeeze_injective r w))
  mem_iff z := (h.mem_iff _).trans (squeeze_fst_eq_zero_iff r w z)
  notMem _ := h.notMem _

/-- **Meridians of concentric circles.**  If the unit circle of `e'` is a circle of `e` about some
point of its axis, the meridian classes of `e` are meridian classes of `e'`. -/
theorem meridianClasses_subset_of_circle {S : Set M} (x₀ : S) {e e' : ℂ × ℂ → M}
    (he : Continuous e) (hS : ∀ z : ℂ × ℂ, z.1 ≠ 0 → e z ∈ S) {r : ℝ} (hr : 0 < r) (w : ℂ)
    (h : ∀ t : ℝ, e' (Complex.exp (2 * π * t * Complex.I), 0) =
      e ((r : ℂ) * Complex.exp (2 * π * t * Complex.I), w)) :
    meridianClasses S x₀ e ⊆ meridianClasses S x₀ e' ∧
      meridianClasses S x₀ e' ⊆ meridianClasses S x₀ e := by
  let c : ℝ → ℂ := fun t => Complex.exp (2 * π * t * Complex.I)
  have hne : ∀ s t : I, ((1 - (s : ℝ) + s * r : ℝ) : ℂ) * c t ≠ 0 := fun s t =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by
      rcases s.2.2.lt_or_eq with h | h
      · nlinarith [s.2.1]
      · simp [show (s : ℝ) = 1 from h, hr.ne'])) (Complex.exp_ne_zero _)
  let F : C(I × I, S) := ⟨fun p => ⟨e (((1 - (p.1 : ℝ) + p.1 * r : ℝ) : ℂ) * c p.2, (p.1 : ℝ) * w),
    hS _ (hne p.1 p.2)⟩, (he.comp (by fun_prop)).subtype_mk _⟩
  have hc : c 1 = c 0 := by simp [c, Complex.exp_two_pi_mul_I]
  let δ : Path (F (0, 0)) (F (1, 0)) :=
    ⟨⟨fun s => F (s, 0), F.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
  have key : ∀ (b b' : S) (p : Path b b) (q : Path b' b'),
      (∀ t : I, (p t : M) = e (c t, 0)) → (∀ t : I, (q t : M) = e' (c t, 0)) →
      ∃ η : Path b b', FundamentalGroup.fundamentalGroupMulEquivOfPath η
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
    intro b b' p q hp hq
    have hb : b = F (0, 0) := Subtype.ext <| by
      rw [← p.source, hp]
      simp [F]
    have hb' : b' = F (1, 0) := Subtype.ext <| by
      rw [← q.source, hq, h]
      simp [F, c]
    refine ⟨δ.cast hb hb', transport_eq_of_square F _ p q (fun s => rfl) (fun s => ?_)
      (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_⟩
    · show F (s, 0) = F (s, 1)
      exact Subtype.ext (by simp [F, hc])
    · simp [F, hp]
    · rw [hq, h]
      simp [F, c]
  constructor
  · rintro _ ⟨b, p, γ, hp, rfl⟩
    let b' : S := F (1, 0)
    let q : Path b' b' :=
      { toFun := fun t => F (1, t)
        continuous_toFun := F.continuous.comp (by fun_prop)
        source' := rfl
        target' := Subtype.ext (by simp [b', F, hc]) }
    have hq : ∀ t : I, (q t : M) = e' (c t, 0) := fun t => by
      rw [h]
      simp [q, F, c]
    obtain ⟨η, hη⟩ := key b b' p q hp hq
    refine ⟨b', q, η.symm.trans γ, hq, ?_⟩
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hη,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  · rintro _ ⟨b', q, γ, hq, rfl⟩
    let b : S := F (0, 0)
    let p : Path b b :=
      { toFun := fun t => F (0, t)
        continuous_toFun := F.continuous.comp (by fun_prop)
        source' := rfl
        target' := Subtype.ext (by simp [b, F, hc]) }
    have hp : ∀ t : I, (p t : M) = e (c t, 0) := fun t => by simp [p, F]
    obtain ⟨η, hη⟩ := key b b' p q hp hq
    refine ⟨b, p, η.trans γ, hp, ?_⟩
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hη]

/-- The meridian classes of a chart are classes of its squeezed charts. -/
theorem meridianClasses_subset_squeeze {S : Set M} (x₀ : S) (hf : Continuous f)
    (hS : ∀ z : ℂ × ℂ, z.1 ≠ 0 → f z ∈ S) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    meridianClasses S x₀ f ⊆ meridianClasses S x₀ (f ∘ SimplyConnectedFour.squeeze r w) :=
  (meridianClasses_subset_of_circle (e' := f ∘ SimplyConnectedFour.squeeze r w) x₀ hf hS
    (show 0 < r / √2 by positivity) w fun t => congrArg f (squeeze_circle hr w t)).1

/-- **A squeezed chart avoiding finitely many points** of its surface. -/
theorem exists_squeeze_avoid (h : IsPlaneChart A B f) {P : Set M} (hP : P.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ, ∀ z, f (SimplyConnectedFour.squeeze r w z) ∉ P ∩ A := by
  set Q : Set ℂ := (fun w => f (0, w)) ⁻¹' P
  have hQ : Q.Finite :=
    hP.preimage fun a _ b _ hab => congrArg Prod.snd (h.isOpenEmbedding.injective hab)
  obtain ⟨w, hw⟩ := hQ.infinite_compl.nonempty
  obtain ⟨r, hr, hrQ⟩ := Metric.nhds_basis_ball.mem_iff.1 (hQ.isClosed.isOpen_compl.mem_nhds hw)
  refine ⟨r, hr, w, fun z hz => ?_⟩
  have h0 := (h.mem_iff _).1 hz.2
  refine hrQ (squeeze_mem hr w z).2 ?_
  show f (0, _) ∈ P
  rw [← h0]
  exact hz.1

namespace Finger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I' ∞ M] [T2Space M] [LocallyPathConnectedSpace M] {fA fB : ℂ × ℂ → M}

/-- **The finger move on meridians, inside an open set.**  The finger stays in `O` when paths of
the complement with ends in `O` can be pushed into it. -/
theorem exists_fingerMove_commute_within (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsPathConnected (A ∪ B)ᶜ) {O : Set M} (hO : IsOpen O)
    (hint : ∀ x ∈ (A ∪ B)ᶜ ∩ O, I'.IsInteriorPoint x)
    (hlift : ∀ {p q : ↥(A ∪ B)ᶜ}, (p : M) ∈ O → (q : M) ∈ O → ∀ γ : Path p q,
      ∃ γ' : Path p q, (∀ t, (γ' t : M) ∈ O) ∧ γ.Homotopic γ')
    (hfA : IsPlaneChart A B fA) (hfA' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ fA)
    (hfAO : range fA ⊆ O)
    (hfB : IsPlaneChart B A fB) (hfB' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ fB)
    (hfBO : range fB ⊆ O) (x₀ : ↥(A ∪ B)ᶜ) {a b : FundamentalGroup ↥(A ∪ B)ᶜ x₀}
    (ha : a ∈ meridianClasses (A ∪ B)ᶜ x₀ fA) (hb : b ∈ meridianClasses (A ∪ B)ᶜ x₀ fB) :
    ∃ (Θ : ℝ → M ≃ₘ⟮I', I'⟯ M) (K : Set M) (x : ↥(A ∪ Θ 1 '' B)ᶜ)
      (φ : FundamentalGroup ↥(A ∪ B)ᶜ x₀ →* FundamentalGroup ↥(A ∪ Θ 1 '' B)ᶜ x),
      Manifold.IsSupportedIn O Θ ∧ IsCompact K ∧ (∀ y ∉ K, Θ 1 y = y) ∧
      K ⊆ O ∧ K ∩ A ⊆ range fA ∧ K ∩ B ⊆ range fB ∧ IsPathConnected (A ∪ Θ 1 '' B)ᶜ ∧
      (∃ P : Set M, P.Finite ∧ A ∩ Θ 1 '' B = A ∩ B ∪ P ∧
        ∀ y ∈ P, ∃ (w : ℂ) (U : Set M), IsOpen U ∧ y ∈ U ∧ y = fA (0, w) ∧
          Θ 1 '' B ∩ U = fA '' {z | z.2 = w} ∩ U) ∧
      Surjective φ ∧ Commute (φ a) (φ b) ∧
      ∀ e : ℂ × ℂ → M, Disjoint (range e) K →
        φ '' meridianClasses (A ∪ B)ᶜ x₀ e ⊆ meridianClasses (A ∪ Θ 1 '' B)ᶜ x e := by
  obtain ⟨pA, cA, ηA, hcA, rfl⟩ := ha
  obtain ⟨pB, cB, ηB, hcB, rfl⟩ := hb
  have hpA : (pA : M) = fA (1, 0) := by simpa [cA.source] using hcA 0
  have hpB : (pB : M) = fB (1, 0) := by simpa [cB.source] using hcB 0
  have hpAO : (pA : M) ∈ O := hpA ▸ hfAO (mem_range_self _)
  have hpBO : (pB : M) ∈ O := hpB ▸ hfBO (mem_range_self _)
  obtain ⟨γ, hγO, hγη⟩ := hlift hpAO hpBO (ηA.trans ηB.symm)
  let U := (A ∪ B)ᶜ ∩ O
  let γU : Path (⟨pA, pA.2, hpAO⟩ : U) ⟨pB, pB.2, hpBO⟩ :=
    ⟨⟨fun t => ⟨γ t, (γ t).2, hγO t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  obtain ⟨Φ, hΦU, hend, hγU⟩ := Manifold.exists_isSupportedIn_track_homotopic
    ((hA.union hB).isOpen_compl.inter hO) hint γU
  have hΦ : Manifold.IsSupportedIn (A ∪ B)ᶜ Φ :=
    let ⟨h1, h2, K, hK, hKU, h3⟩ := hΦU; ⟨h1, h2, K, hK, hKU.trans inter_subset_left, h3⟩
  have hΦO : Manifold.IsSupportedIn O Φ :=
    let ⟨h1, h2, K, hK, hKU, h3⟩ := hΦU; ⟨h1, h2, K, hK, hKU.trans inter_subset_right, h3⟩
  let ι : C(U, ↥(A ∪ B)ᶜ) := ContinuousMap.inclusion inter_subset_left
  have hγ : ((hΦ.track pA).cast rfl (Subtype.ext hend.symm)).Homotopic γ := hγU.map ι
  obtain ⟨Ξ, G, sa, sb, sc, u, r₁, hΞ, heL, hGinj, heA, heB, hsa, hsb, hsc, ha0, ha1, hb0, hc0,
      hGax, hu, hGprod, hr₁, hearly, hlate⟩ :=
    exists_tipChart hB hfA hfA' hfB hfB' hΦ (by rw [← hpA, hend, hpB])
  set e : ℂ × ℂ → M := fun p => (Ξ 1).symm (Φ 1 (fA (G p))) with he
  have hinj : Injective e := fun p q h => hGinj (hfA.isOpenEmbedding.injective
    ((Φ 1).injective ((Ξ 1).symm.injective h)))
  have hGc : Continuous G := by
    refine hfA.isOpenEmbedding.isEmbedding.continuous_iff.2 ?_
    have : fA ∘ G = fun p => (Φ 1).symm (Ξ 1 (e p)) := funext fun p => by simp [he]
    rw [this]
    exact (Φ 1).symm.continuous.comp ((Ξ 1).continuous.comp heL.contMDiff.continuous)
  -- points of the surfaces in the chart
  have hΞsymm : ∀ {y}, y ∉ range fB → (Ξ 1).symm y = y := fun {y} hy =>
    (Ξ 1).injective (((Ξ 1).apply_symm_apply y).trans (hΞ.eq_of_notMem 1 hy).symm)
  have hAe : ∀ p, e p ∈ A → e p = fA (G p) := fun p h => by
    have h1 : Ξ 1 (e p) = e p := hΞ.eq_of_notMem 1 fun ⟨z, hz⟩ => hfB.notMem z (hz ▸ h)
    rw [he, (Ξ 1).apply_symm_apply] at h1
    have h2 : Φ 1 (e p) = e p := hΦ.eq_of_notMem 1 fun h' => h' (Or.inl h)
    exact ((Φ 1).injective (h1.trans h2.symm)).symm
  have hBe : ∀ p, e p ∈ B → e p ∈ range fB := fun p h => by
    by_contra hn
    have h1 := hΞ.eq_of_notMem 1 hn
    rw [he, (Ξ 1).apply_symm_apply] at h1
    have h2 : Φ 1 (e p) = e p := hΦ.eq_of_notMem 1 fun h' => h' (Or.inr h)
    exact hfA.notMem (G p) ((Φ 1).injective (h1.trans h2.symm) ▸ h)
  have heO : range e ⊆ O := by
    rintro _ ⟨p, rfl⟩
    by_cases h : Φ 1 (fA (G p)) ∈ range fB
    · have : (Ξ 1).symm (Φ 1 (fA (G p))) ∈ range fB := by
        by_contra hn
        have h1 := hΞ.eq_of_notMem 1 hn
        rw [(Ξ 1).apply_symm_apply] at h1
        exact hn (h1 ▸ h)
      exact hfBO this
    · rw [he]
      simp only [hΞsymm h]
      exact hΦO.mem 1 (hfAO (mem_range_self _))
  -- near `A` the chart is that of `A`
  let β : ℂ → ℂ := fun w => u * ⟨sc w.re, sc w.im⟩
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hβ : Injective β := fun v w h => by
    have h' := mul_left_cancel₀ hu0 h
    exact Complex.ext (hsc.injective (congrArg Complex.re h')) (hsc.injective (congrArg Complex.im h'))
  have hnear : ∀ w : ℂ, ∀ᶠ q in 𝓝 ((0 : ℂ), w), ∃ v, e q = fA (v, β q.2) := fun w => by
    obtain ⟨K₁, hK₁, hK₁C, hfix₁⟩ := hΦ.2.2
    obtain ⟨K₂, hK₂, hK₂B, hfix₂⟩ := hΞ.2.2
    have hA0 : fA (G (0, w)) ∈ A := (hfA.mem_iff _).2 <| by
      rw [hGprod _ (by norm_num)]
      simp [ha0, hb0, Complex.ext_iff]
    have hN : fA (G (0, w)) ∈ (K₁ ∪ K₂)ᶜ := by
      rintro (h | h)
      · exact hK₁C h (Or.inl hA0)
      · obtain ⟨z, hz⟩ := hK₂B h
        exact hfB.notMem z (hz ▸ hA0)
    filter_upwards [(((hK₁.union hK₂).isClosed.isOpen_compl).preimage
        (hfA.isOpenEmbedding.continuous.comp hGc)).mem_nhds hN,
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).mem_nhds
        (show ((0 : ℂ), w).1.re < 1 / 2 by norm_num)] with q hq hq'
    refine ⟨(G q).1, ?_⟩
    have h1 : Φ 1 (fA (G q)) = fA (G q) := hfix₁ 1 _ fun h => hq (Or.inl h)
    have h2 : Ξ 1 (fA (G q)) = fA (G q) := hfix₂ 1 _ fun h => hq (Or.inr h)
    calc e q = (Ξ 1).symm (Ξ 1 (fA (G q))) := by rw [h2, he]; simp only [h1]
      _ = fA (G q) := (Ξ 1).symm_apply_apply _
      _ = fA ((G q).1, β q.2) := by rw [hGprod q hq']
  obtain ⟨Θ, τ, hΘ, hΘbox, hτA, hτbox, hchart, hnew, hfib⟩ :=
    exists_fingerMove (B := B) heL hinj heA heB hfA.isOpenEmbedding.injective hβ hnear
  obtain ⟨hUc, hC', -, φ₀, hφ₀, hnat, hcomm⟩ := hchart.exists_surjective_hom hA hB hC
  -- the diffeomorphism onto the moved complement
  have hτiff : ∀ y, τ y ∈ (A ∪ Θ 1 '' B)ᶜ ↔ y ∈ (A ∪ τ.symm '' (Θ 1 '' B))ᶜ := fun y => by
    have hAiff : τ y ∈ A ↔ y ∈ A := ⟨fun h => by
      have h' : τ (τ y) = τ y := hτA _ h
      rwa [τ.injective h'] at h, fun h => (hτA y h).symm ▸ h⟩
    have hBiff : τ y ∈ Θ 1 '' B ↔ y ∈ τ.symm '' (Θ 1 '' B) :=
      ⟨fun h => ⟨_, h, τ.symm_apply_apply y⟩, fun ⟨z, hz, hzy⟩ => by
        rw [← hzy, τ.apply_symm_apply]; exact hz⟩
    simp only [mem_compl_iff, mem_union, hAiff, hBiff]
  have himage : τ '' (A ∪ τ.symm '' (Θ 1 '' B))ᶜ = (A ∪ Θ 1 '' B)ᶜ := Subset.antisymm
    (image_subset_iff.2 fun y hy => (hτiff y).2 hy)
    fun y hy => ⟨τ.symm y, (hτiff _).1 (by rwa [τ.apply_symm_apply]), τ.apply_symm_apply y⟩
  let τC : C(↥(A ∪ τ.symm '' (Θ 1 '' B))ᶜ, ↥(A ∪ Θ 1 '' B)ᶜ) :=
    ⟨fun y => ⟨τ y, (hτiff y).2 y.2⟩, (τ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hτs : ∀ g, ∃ g', FundamentalGroup.map τC
      ⟨_, hchart.outside_subset (hchart.outsideMap ⟨_, corner_mem⟩).2⟩ g' = g := by
    let τh : ↥(A ∪ τ.symm '' (Θ 1 '' B))ᶜ ≃ₜ ↥(A ∪ Θ 1 '' B)ᶜ :=
      { toFun := τC
        invFun := fun y => ⟨τ.symm y, (hτiff _).1 (by rw [τ.apply_symm_apply]; exact y.2)⟩
        left_inv := fun y => Subtype.ext (τ.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (τ.apply_symm_apply _)
        continuous_toFun := τC.continuous
        continuous_invFun := (τ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact (FundamentalGroup.map_homeomorph_bijective τh _).2
  let x₁ := hchart.outsideMap ⟨_, corner_mem⟩
  let x : ↥(A ∪ Θ 1 '' B)ᶜ := τC ⟨x₁, hchart.outside_subset x₁.2⟩
  let f : C(offPlanes fun _ _ => 1, ↥(A ∪ B)ᶜ) :=
    ⟨fun z => ⟨e z, hchart.preimage_snd.superset z.2⟩,
      (heL.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨δ, hδA, hδB⟩ := exists_classes hfA hfB hΦ hΞ heL hinj (fun p => rfl) hGc heB hsa hsb ha0
    ha1 hb0 hc0 hGax hGprod hr₁ hearly hlate f (fun q => rfl) hpA hpB γ hend hγ cA hcA cB hcB
  let T := FundamentalGroup.fundamentalGroupMulEquivOfPath (ηA.symm.trans δ)
  let ψ : FundamentalGroup ↥(A ∪ B)ᶜ ⟨x₁.1, x₁.2.1⟩ →* FundamentalGroup ↥(A ∪ Θ 1 '' B)ᶜ x :=
    (FundamentalGroup.map τC ⟨x₁, hchart.outside_subset x₁.2⟩).comp φ₀
  refine ⟨Θ, e '' box, x, ψ.comp T.toMonoidHom, ?_,
    isCompact_box.image heL.contMDiff.continuous, hΘbox, (image_subset_range e _).trans heO, ?_, ?_,
    himage ▸ hC'.image τ.continuous, ⟨_, toFinite _, hnew, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, K, hK, hKe, h3⟩ := hΘ
    exact ⟨h1, h2, K, hK, hKe.trans heO, h3⟩
  · rintro _ ⟨⟨p, -, rfl⟩, h⟩
    exact ⟨G p, (hAe p h).symm⟩
  · rintro _ ⟨⟨p, -, rfl⟩, h⟩
    exact hBe p h
  · intro y hy
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ y = e (pt 0 0 0 (2 * s)) := by
      rcases hy with rfl | rfl
      · exact ⟨1, Or.inl rfl, by norm_num⟩
      · exact ⟨-1, Or.inr rfl, by norm_num⟩
    obtain ⟨U, hU, hyU, hUe⟩ := hfib s hs
    refine ⟨β ⟨0, 2 * s⟩, U, hU, hyU, ?_, hUe⟩
    have hyA : e (pt 0 0 0 (2 * s)) ∈ A := (heA _).2 (by simp [pt, Complex.ext_iff])
    rw [hAe _ hyA, hGprod _ (by norm_num [pt])]
    simp [pt, β, ha0, hb0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · intro g
    obtain ⟨g₁, rfl⟩ := hτs g
    obtain ⟨g₂, rfl⟩ := hφ₀ g₁
    obtain ⟨g₃, rfl⟩ := T.surjective g₂
    exact ⟨g₃, rfl⟩
  · have hTa : T (FundamentalGroup.fundamentalGroupMulEquivOfPath ηA
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA))) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA)) := by
      simp only [T, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    have hTb : T (FundamentalGroup.fundamentalGroupMulEquivOfPath ηB
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB))) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.trans δ)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB)) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ.symm δ,
        ← FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hγη.symm₂]
      simp only [T, Path.trans_symm, Path.symm_symm,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hδB
    show Commute (ψ (T _)) (ψ (T _))
    rw [hTa, hTb, hδA, ← hn]
    erw [map_zpow]
    refine Commute.zpow_right ?_ n
    have h1 : ∀ m : FundamentalGroup offBox ⟨_, corner_mem⟩,
        FundamentalGroup.map f _ (FundamentalGroup.map
          (ContinuousMap.inclusion isProfile_one.offBox_subset) ⟨_, corner_mem⟩ m) =
        FundamentalGroup.map ((ContinuousMap.inclusion sdiff_subset).comp hchart.outsideMap)
          ⟨_, corner_mem⟩ m := fun m => by
      induction m using Quotient.inductionOn with
      | _ l => rfl
    erw [h1, h1]
    exact hcomm.map (FundamentalGroup.map τC _)
  · intro e' he' g hg
    obtain ⟨g, ⟨b, p, η, hp, rfl⟩, rfl⟩ := hg
    have hout : ∀ t, (p t : M) ∈ outside A B e := fun t =>
      ⟨(p t).2, fun h => disjoint_left.1 he' ⟨_, (hp t).symm⟩ h⟩
    let U := outside A B e
    have := isPathConnected_iff_pathConnectedSpace.1 hUc
    let b' : U := ⟨b, by simpa [p.source] using hout 0⟩
    let p' : Path b' b' :=
      { toFun := fun t => ⟨p t, hout t⟩
        continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
        source' := Subtype.ext (by simp [b'])
        target' := Subtype.ext (by simp [b']) }
    let η' : Path b' x₁ := PathConnectedSpace.somePath b' x₁
    let ι₁ : C(U, ↥(A ∪ B)ᶜ) := ContinuousMap.inclusion sdiff_subset
    let η₁ : Path b ⟨x₁.1, x₁.2.1⟩ := (η'.map ι₁.continuous).cast (Subtype.ext rfl) rfl
    show ψ (T _) ∈ _
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    set ν := η.trans (ηA.symm.trans δ)
    rw [show FundamentalGroup.fundamentalGroupMulEquivOfPath ν
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (η₁.symm.trans ν)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath η₁
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) by
      refine ((FundamentalGroup.fundamentalGroupMulEquivOfPath_trans η₁.symm ν _).trans ?_).symm
      exact congrArg _ (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply η₁ _)]
    erw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul,
      map_inv]
    refine conj_mem_meridianClasses ?_ _
    set h' := FundamentalGroup.fundamentalGroupMulEquivOfPath η'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'))
    have hh : FundamentalGroup.fundamentalGroupMulEquivOfPath η₁
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.map ι₁ x₁ h' := by
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      rfl
    let ι₂ : C(U, ↥(A ∪ Θ 1 '' B)ᶜ) :=
      τC.comp (ContinuousMap.inclusion hchart.outside_subset)
    have hv : ψ (FundamentalGroup.map ι₁ x₁ h') = FundamentalGroup.map ι₂ x₁ h' := by
      show FundamentalGroup.map τC _ (φ₀ _) = _
      erw [hnat, FundamentalGroup.map_comp_apply]
      rfl
    erw [hh, hv, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    refine ⟨ι₂ b', p'.map ι₂.continuous, η'.map ι₂.continuous, fun t => ?_, rfl⟩
    show τ (p t : M) = _
    rw [hτbox _ (hout t).2, hp]

/-- **The finger move on meridians.** -/
theorem exists_fingerMove_commute (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsPathConnected (A ∪ B)ᶜ) {O : Set M} (hCO : (A ∪ B)ᶜ ⊆ O)
    (hint : ∀ x ∈ (A ∪ B)ᶜ, I'.IsInteriorPoint x)
    (hfA : IsPlaneChart A B fA) (hfA' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ fA)
    (hfAO : range fA ⊆ O)
    (hfB : IsPlaneChart B A fB) (hfB' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ fB)
    (hfBO : range fB ⊆ O) (x₀ : ↥(A ∪ B)ᶜ) {a b : FundamentalGroup ↥(A ∪ B)ᶜ x₀}
    (ha : a ∈ meridianClasses (A ∪ B)ᶜ x₀ fA) (hb : b ∈ meridianClasses (A ∪ B)ᶜ x₀ fB) :
    ∃ (Θ : ℝ → M ≃ₘ⟮I', I'⟯ M) (K : Set M) (x : ↥(A ∪ Θ 1 '' B)ᶜ)
      (φ : FundamentalGroup ↥(A ∪ B)ᶜ x₀ →* FundamentalGroup ↥(A ∪ Θ 1 '' B)ᶜ x),
      Manifold.IsSupportedIn O Θ ∧ IsCompact K ∧ (∀ y ∉ K, Θ 1 y = y) ∧
      K ∩ A ⊆ range fA ∧ K ∩ B ⊆ range fB ∧ IsPathConnected (A ∪ Θ 1 '' B)ᶜ ∧
      (∃ P : Set M, P.Finite ∧ A ∩ Θ 1 '' B = A ∩ B ∪ P ∧
        ∀ y ∈ P, ∃ (w : ℂ) (U : Set M), IsOpen U ∧ y ∈ U ∧ y = fA (0, w) ∧
          Θ 1 '' B ∩ U = fA '' {z | z.2 = w} ∩ U) ∧
      Surjective φ ∧ Commute (φ a) (φ b) ∧
      ∀ e : ℂ × ℂ → M, Disjoint (range e) K →
        φ '' meridianClasses (A ∪ B)ᶜ x₀ e ⊆ meridianClasses (A ∪ Θ 1 '' B)ᶜ x e := by
  let W := (A ∪ B)ᶜ ∪ (range fA ∪ range fB)
  have hWO : W ⊆ O := union_subset hCO (union_subset hfAO hfBO)
  obtain ⟨Θ, K, x, φ, hΘ, hK, hfix, -, h⟩ := exists_fingerMove_commute_within (O := W) hA hB hC
    ((hA.union hB).isOpen_compl.union
      (hfA.isOpenEmbedding.isOpen_range.union hfB.isOpenEmbedding.isOpen_range))
    (fun y hy => hint y hy.1) (fun {_ _} _ _ γ => ⟨γ, fun t => Or.inl (γ t).2, .refl γ⟩)
    hfA hfA' (subset_union_left.trans subset_union_right) hfB hfB'
    (subset_union_right.trans subset_union_right) x₀ ha hb
  obtain ⟨h1, h2, L, hL, hLW, h3⟩ := hΘ
  exact ⟨Θ, K, x, φ, ⟨h1, h2, L, hL, hLW.trans hWO, h3⟩, hK, hfix, h⟩

end Finger

end SimplyConnectedFour
