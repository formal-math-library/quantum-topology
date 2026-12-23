/-
Vector fields transverse and tangent to the levels of a function near a regular level.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields across and along a regular level

Let `f` be a smooth real function on a σ-compact Hausdorff manifold `F`.

* The regular points of `f` form an open set (`Manifold.isOpen_setOf_mfderiv_ne_zero`); hence, if
  `c` is a regular value and the levels near `c` are compact, all levels close enough to `c` are
  regular (`Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero`).
* On a closed set of regular points there is a smooth vector field `Y` with `df Y = 1`
  (`Manifold.exists_field_mfderiv_eq_one`).
* If `F` is an oriented surface there is, moreover, a smooth vector field `T` with `df T = 0`
  such that `(Y, T)` is a positive frame (`Manifold.exists_field_mfderiv_eq_zero`): `T` is tangent
  to the levels and turns to the left of `Y`.

Positivity of a pair of tangent vectors at `x` is expressed by a sign
(`Manifold.IsPositiveFrame`): every tangent space is the model vector space `E`, the determinant
of the pair is taken with respect to a fixed basis `b` of `E`, and it is compared with the sign of
the orientation at `x` with respect to the orientation of `b` (`Manifold.Orientation.sign`).
-/

open scoped Manifold ContDiff Topology Bundle
open Set Function Module Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-! ### Regular points -/

/-- The regular points of a smooth real function form an open set. -/
theorem isOpen_setOf_mfderiv_ne_zero {f : F → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsOpen {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  obtain ⟨U, hU, Z, -, hZ⟩ := exists_local_field_mfderiv_eq_one hf hx₀
  filter_upwards [hU] with y hy h0
  have h1 : (0 : ℝ) = 1 := by
    have h2 := hZ y hy
    rw [h0] at h2
    exact h2
  exact zero_ne_one h1

/-- If the value `c` of a smooth real function `f` is regular and the set `|f - c| ≤ δ₀` is
compact, then all the points with `|f - c| ≤ δ` are regular, for some `δ` with `0 < δ < δ₀`. -/
theorem exists_pos_forall_abs_sub_le_mfderiv_ne_zero {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact (f ⁻¹' Icc (c - δ₀) (c + δ₀)))
    (hc : ∀ x, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ ∀ x, |f x - c| ≤ δ → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  set Z : Set F := f ⁻¹' Icc (c - δ₀) (c + δ₀) ∩ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}ᶜ with hZ
  have hZc : IsCompact Z :=
    hK.inter_right (isOpen_setOf_mfderiv_ne_zero hf).isClosed_compl
  have hmem : ∀ x δ, δ < δ₀ → |f x - c| ≤ δ → x ∈ f ⁻¹' Icc (c - δ₀) (c + δ₀) := by
    intro x δ hδ hx
    have h1 := abs_le.1 hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rcases Z.eq_empty_or_nonempty with hemp | hne
  · refine ⟨δ₀ / 2, by positivity, by linarith, fun x hx h0 => ?_⟩
    have : x ∈ Z := ⟨hmem x _ (by linarith) hx, fun h => h h0⟩
    rw [hemp] at this
    exact this
  · have hcont : ContinuousOn (fun x => |f x - c|) Z :=
      ((hf.continuous.sub continuous_const).abs).continuousOn
    obtain ⟨z, hz, hmin⟩ := hZc.exists_isMinOn hne hcont
    have hzpos : 0 < |f z - c| := by
      refine abs_pos.2 fun h => ?_
      exact hz.2 (hc z (sub_eq_zero.1 h))
    refine ⟨min δ₀ |f z - c| / 2, by positivity, ?_, fun x hx h0 => ?_⟩
    · linarith [min_le_left δ₀ |f z - c|]
    · have hxZ : x ∈ Z :=
        ⟨hmem x _ (by linarith [min_le_left δ₀ |f z - c|]) hx, fun h => h h0⟩
      have h1 : |f z - c| ≤ |f x - c| := hmin hxZ
      linarith [min_le_right δ₀ |f z - c|]

/-! ### The field across the levels -/

section Across

variable [T2Space F] [SigmaCompactSpace F]

/-- On a closed set of regular points of a smooth real function `f` there is a smooth vector
field `Y` with `df Y = 1`. -/
theorem exists_field_mfderiv_eq_one {f : F → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K : Set F}
    (hK : IsClosed K) (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Y : (x : F) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I F)) ∧
      ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x (Y x) = (1 : ℝ) := by
  let t : (x : F) → Set (TangentSpace I x) := fun x =>
    {v | x ∈ K → mfderiv I 𝓘(ℝ, ℝ) f x v = (1 : ℝ)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc hx
    rw [map_add, map_smul, map_smul, hv₁ hx, hv₂ hx]
    show c₁ * 1 + c₂ * 1 = 1
    rw [mul_one, mul_one, hc]
  have hloc : ∀ x₀ : F, ∃ U ∈ 𝓝 x₀, ∃ s : (x : F) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I F)) U ∧
      ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field_mfderiv_eq_one hf (hreg x₀ hx₀)
      exact ⟨U, hU, Z, hZ, fun y hy _ => hZ1 y hy⟩
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0, ?_, fun y hy hyK => (hy hyK).elim⟩
      exact (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht hloc
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

end Across

/-! ### Positive frames of an oriented surface -/

section Frame

variable (b : Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The determinant of two vectors in a basis of a plane, in coordinates. -/
theorem det_pair_eq (u v : E) :
    b.det ![u, v] = b.repr u 0 * b.repr v 1 - b.repr v 0 * b.repr u 1 := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]

omit [FiniteDimensional ℝ E] in
/-- The determinant of a pair of vectors is linear in the second vector. -/
theorem det_pair_add_smul (u v₁ v₂ : E) (c₁ c₂ : ℝ) :
    b.det ![u, c₁ • v₁ + c₂ • v₂] = c₁ * b.det ![u, v₁] + c₂ * b.det ![u, v₂] := by
  simp only [det_pair_eq, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The determinant of a pair of equal vectors vanishes. -/
theorem det_pair_self (u : E) : b.det ![u, u] = 0 := by
  rw [det_pair_eq]
  ring

omit [FiniteDimensional ℝ E] in
/-- A linear map multiplies the determinant of a pair of vectors by its determinant. -/
theorem det_pair_map (A : E →ₗ[ℝ] E) (u v : E) :
    b.det ![A u, A v] = LinearMap.det A * b.det ![u, v] := by
  have h : ![A u, A v] = A ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h, Basis.det_comp]

omit [FiniteDimensional ℝ E] in
/-- Every nonzero vector of a plane is the first vector of a pair of nonzero determinant. -/
theorem exists_det_pair_ne_zero {u : E} (hu : u ≠ 0) : ∃ v : E, b.det ![u, v] ≠ 0 := by
  refine ⟨-(b.repr u 1) • b 0 + b.repr u 0 • b 1, ?_⟩
  have h : b.det ![u, -(b.repr u 1) • b 0 + b.repr u 0 • b 1] =
      b.repr u 0 * b.repr u 0 + b.repr u 1 * b.repr u 1 := by
    rw [det_pair_eq]
    simp
  rw [h]
  intro h0
  have h1 : b.repr u 0 = 0 := by
    nlinarith [mul_self_nonneg (b.repr u 0), mul_self_nonneg (b.repr u 1)]
  have h2 : b.repr u 1 = 0 := by
    nlinarith [mul_self_nonneg (b.repr u 0), mul_self_nonneg (b.repr u 1)]
  apply hu
  apply b.repr.injective
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h2

omit [FiniteDimensional ℝ E] in
/-- The determinant of a pair of vectors is homogeneous in the second vector. -/
theorem det_pair_smul (u v : E) (a : ℝ) : b.det ![u, a • v] = a * b.det ![u, v] := by
  have h := det_pair_add_smul b u v v a 0
  rw [zero_smul, add_zero, zero_mul, add_zero] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- Adding to the second vector of a pair a multiple of the first does not change the
determinant. -/
theorem det_pair_add_smul_self (u v : E) (a : ℝ) : b.det ![u, v + a • u] = b.det ![u, v] := by
  have h := det_pair_add_smul b u v u 1 a
  rw [one_smul, det_pair_self, mul_zero, add_zero, one_mul] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The second vectors `v` for which the determinant of the pair `(u, v)` has a given sign form a
convex set. -/
theorem pos_mul_det_pair_add_smul {σ : ℝ} {u v₁ v₂ : E} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) (h₁ : 0 < σ * b.det ![u, v₁])
    (h₂ : 0 < σ * b.det ![u, v₂]) : 0 < σ * b.det ![u, c₁ • v₁ + c₂ • v₂] := by
  have e : σ * b.det ![u, c₁ • v₁ + c₂ • v₂] =
      c₁ * (σ * b.det ![u, v₁]) + c₂ * (σ * b.det ![u, v₂]) := by
    rw [det_pair_add_smul]
    ring
  rw [e]
  rcases hc₁.eq_or_lt with h | h
  · have h1 : c₂ = 1 := by linarith
    rw [← h, h1]
    linarith
  · have h3 := mul_pos h h₁
    have h4 := mul_nonneg hc₂ h₂.le
    linarith

omit [FiniteDimensional ℝ E] in
/-- Every nonzero vector of a plane has nonzero determinant with some vector of any given
basis. -/
theorem exists_det_pair_basis_ne_zero {u : E} (hu : u ≠ 0) (b' : Basis (Fin 2) ℝ E) :
    ∃ i, b.det ![u, b' i] ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := exists_det_pair_ne_zero b hu
  apply hv
  let L : E →ₗ[ℝ] ℝ := b.repr u 0 • b.coord 1 - b.repr u 1 • b.coord 0
  have hL : ∀ w, L w = b.det ![u, w] := by
    intro w
    rw [det_pair_eq]
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul]
    ring
  have h0 : L = 0 := b'.ext fun i => by
    rw [hL, h i]
    rfl
  rw [← hL, h0]
  rfl

variable (hE : finrank ℝ E = 2)

/-- The pair `(u, v)` of tangent vectors at the point `x` of the oriented surface `F` is a
positive frame: its determinant with respect to the basis `b` of the model plane has the sign of
the orientation at `x` with respect to the orientation of `b`. -/
def IsPositiveFrame (o : Orientation I F) (x : F) (u v : TangentSpace I x) : Prop :=
  0 < o.sign (b.reindex (finCongr hE.symm)).orientation x * b.det ![(u : E), v]

variable {b hE} {o : Orientation I F}

omit [FiniteDimensional ℝ E] in
/-- The determinant of a positive frame does not vanish. -/
theorem IsPositiveFrame.det_ne_zero {x : F} {u v : TangentSpace I x}
    (h : IsPositiveFrame b hE o x u v) : b.det ![(u : E), v] ≠ 0 := fun h0 => by
  have h1 : 0 < o.sign (b.reindex (finCongr hE.symm)).orientation x * b.det ![(u : E), v] := h
  rw [h0, mul_zero] at h1
  exact lt_irrefl _ h1

omit [FiniteDimensional ℝ E] in
/-- The second vectors of the positive frames with a given first vector form a convex set. -/
theorem convex_setOf_isPositiveFrame (x : F) (u : TangentSpace I x) :
    Convex ℝ {v : TangentSpace I x | IsPositiveFrame b hE o x u v} := by
  intro v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hc
  exact pos_mul_det_pair_add_smul b (u := (u : E)) (v₁ := v₁) (v₂ := v₂) hc₁ hc₂ hc hv₁ hv₂

omit [FiniteDimensional ℝ E] in
/-- Adding to the second vector of a positive frame a multiple of the first gives a positive
frame. -/
theorem IsPositiveFrame.add_smul {x : F} {u v : TangentSpace I x}
    (h : IsPositiveFrame b hE o x u v) (a : ℝ) :
    IsPositiveFrame b hE o x u (v + a • u) := by
  have h1 : 0 < o.sign (b.reindex (finCongr hE.symm)).orientation x * b.det ![(u : E), v] := h
  rw [← det_pair_add_smul_self b (u : E) v a] at h1
  exact h1

omit [FiniteDimensional ℝ E] in
/-- Every pair of nonzero determinant becomes a positive frame after multiplying its second
vector by a sign. -/
theorem exists_isPositiveFrame_smul {x : F} {u v : TangentSpace I x}
    (h : b.det ![(u : E), v] ≠ 0) :
    ∃ ε : ℝ, IsPositiveFrame b hE o x u (ε • v) := by
  set σ := o.sign (b.reindex (finCongr hE.symm)).orientation x with hσ
  have hσ0 : σ ≠ 0 := by
    rw [hσ, Orientation.sign]
    split_ifs <;> norm_num
  refine ⟨σ * b.det ![(u : E), v], ?_⟩
  have h1 : b.det ![(u : E), (σ * b.det ![(u : E), v]) • (v : E)] =
      (σ * b.det ![(u : E), v]) * b.det ![(u : E), v] :=
    det_pair_smul b (u : E) (v : E) (σ * b.det ![(u : E), v])
  show 0 < σ * b.det ![(u : E), (σ * b.det ![(u : E), v]) • (v : E)]
  rw [h1]
  have h3 : σ * (σ * b.det ![(u : E), v] * b.det ![(u : E), v]) =
      (σ * b.det ![(u : E), v]) ^ 2 := by ring
  rw [h3]
  exact sq_pos_iff.2 (mul_ne_zero hσ0 h)

/-- **Positive frames persist.**  If two vector fields are continuous at `x₀` and form a
positive frame there, they form a positive frame near `x₀`. -/
theorem IsPositiveFrame.eventually {Y T : (x : F) → TangentSpace I x} {x₀ : F}
    (hY : ContinuousAt (fun x => (⟨x, Y x⟩ : TangentBundle I F)) x₀)
    (hT : ContinuousAt (fun x => (⟨x, T x⟩ : TangentBundle I F)) x₀)
    (h : IsPositiveFrame b hE o x₀ (Y x₀) (T x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsPositiveFrame b hE o x (Y x) (T x) := by
  set ω₀ := (b.reindex (finCongr hE.symm)).orientation with hω₀
  have hYc : ContinuousAt (fun x : F => (tangentCoordChange I x x₀ x (Y x) : E)) x₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := E)
      (fun x : F => (⟨x, Y x⟩ : TangentBundle I F)) (x₀ := x₀)).1 hY).2
  have hTc : ContinuousAt (fun x : F => (tangentCoordChange I x x₀ x (T x) : E)) x₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := E)
      (fun x : F => (⟨x, T x⟩ : TangentBundle I F)) (x₀ := x₀)).1 hT).2
  let D : F → ℝ := fun x => b.det ![(tangentCoordChange I x x₀ x (Y x) : E),
    (tangentCoordChange I x x₀ x (T x) : E)]
  have hD : ContinuousAt D x₀ := by
    refine (continuous_basis_det b).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · exact hYc
    · exact hTc
  have hD₀ : D x₀ = b.det ![(Y x₀ : E), T x₀] := by
    have e1 : (tangentCoordChange I x₀ x₀ x₀ (Y x₀) : E) = Y x₀ :=
      tangentCoordChange_self (mem_extChartAt_source x₀)
    have e2 : (tangentCoordChange I x₀ x₀ x₀ (T x₀) : E) = T x₀ :=
      tangentCoordChange_self (mem_extChartAt_source x₀)
    exact congrArg₂ (fun u v : E => b.det ![u, v]) e1 e2
  have hpos : (0 : ℝ) < o.sign ω₀ x₀ * D x₀ := by
    rw [hD₀]
    exact h
  have hev : ∀ᶠ x in 𝓝 x₀, 0 < o.sign ω₀ x₀ * D x :=
    (continuousAt_const.mul hD).eventually (lt_mem_nhds hpos)
  filter_upwards [hev, o.eventually_sign_mul_det_pos ω₀ x₀] with x h1 h2
  have hmap : D x = (tangentCoordChange I x x₀ x).det * b.det ![(Y x : E), T x] :=
    det_pair_map b ((tangentCoordChange I x x₀ x : E →L[ℝ] E) : E →ₗ[ℝ] E) (Y x) (T x)
  rw [hmap] at h1
  show 0 < o.sign ω₀ x * b.det ![(Y x : E), T x]
  by_contra hcon
  push Not at hcon
  have h3 := mul_pos h2 h1
  have h4 : o.sign ω₀ x * o.sign ω₀ x₀ * (tangentCoordChange I x x₀ x).det *
      (o.sign ω₀ x₀ * ((tangentCoordChange I x x₀ x).det * b.det ![(Y x : E), T x])) =
      (o.sign ω₀ x₀ * (tangentCoordChange I x x₀ x).det) ^ 2 *
        (o.sign ω₀ x * b.det ![(Y x : E), T x]) := by ring
  rw [h4] at h3
  have h5 := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (o.sign ω₀ x₀ * (tangentCoordChange I x x₀ x).det)) hcon
  exact lt_irrefl _ (lt_of_lt_of_le h3 h5)

/-! ### The field along the levels -/

variable [T2Space F] [SigmaCompactSpace F]

/-- **The field along the levels.**  Let `Y` be a smooth vector field on the oriented surface
`F` with `df Y = 1` on the closed set `K`.  Then there is a smooth vector field `T` which on `K`
is tangent to the levels of `f`, `df T = 0`, and turns to the left of `Y`: the frame `(Y, T)` is
positive. -/
theorem exists_field_mfderiv_eq_zero {f : F → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K : Set F}
    (hK : IsClosed K) {Y : (x : F) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I F)))
    (hY1 : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x (Y x) = (1 : ℝ)) :
    ∃ T : (x : F) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, T x⟩ : TangentBundle I F)) ∧
      ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x (T x) = (0 : ℝ) ∧ IsPositiveFrame b hE o x (Y x) (T x) := by
  let t : (x : F) → Set (TangentSpace I x) := fun x =>
    {v | x ∈ K → mfderiv I 𝓘(ℝ, ℝ) f x v = (0 : ℝ) ∧ IsPositiveFrame b hE o x (Y x) v}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hc hx
    refine ⟨?_, convex_setOf_isPositiveFrame (hE := hE) x (Y x) (hv₁ hx).2 (hv₂ hx).2 hc₁ hc₂ hc⟩
    rw [map_add, map_smul, map_smul, (hv₁ hx).1, (hv₂ hx).1]
    show c₁ * 0 + c₂ * 0 = 0
    ring
  have hloc : ∀ x₀ : F, ∃ U ∈ 𝓝 x₀, ∃ s : (x : F) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I F)) U ∧
      ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · set e := trivializationAt E (TangentSpace I) x₀ with he
      have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      have hYne : (Y x₀ : E) ≠ 0 := by
        intro h0
        have h1 : mfderiv I 𝓘(ℝ, ℝ) f x₀ (Y x₀) = (1 : ℝ) := hY1 x₀ hx₀
        have h2 : mfderiv I 𝓘(ℝ, ℝ) f x₀ (Y x₀) = (0 : ℝ) := by
          have h3 : Y x₀ = 0 := h0
          rw [h3, map_zero]
          rfl
        have h4 : (0 : ℝ) = 1 := h2.symm.trans h1
        exact zero_ne_one h4
      obtain ⟨i, hi⟩ := exists_det_pair_basis_ne_zero b hYne (e.basisAt b hx₀e)
      have hV : ContMDiffOn I I.tangent ∞
          (fun x => (⟨x, e.localFrame b i x⟩ : TangentBundle I F)) e.baseSet :=
        e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i
      have hi' : b.det ![(Y x₀ : E), e.localFrame b i x₀] ≠ 0 := by
        rw [e.localFrame_apply_of_mem_baseSet b hx₀e]
        exact hi
      obtain ⟨ε, hε⟩ := exists_isPositiveFrame_smul (hE := hE) (o := o) hi'
      set g : F → ℝ := fun y => mfderiv I 𝓘(ℝ, ℝ) f y (e.localFrame b i y) with hg'
      have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g e.baseSet := contMDiffOn_mfderiv_apply_field hf hV
      let T₀ : (x : F) → TangentSpace I x := fun x =>
        ε • e.localFrame b i x + (-(ε * g x)) • Y x
      have hT₀ : ContMDiffOn I I.tangent ∞
          (fun x => (⟨x, T₀ x⟩ : TangentBundle I F)) e.baseSet := by
        have h1 : ContMDiffOn I I.tangent ∞
            (fun x => (⟨x, ε • e.localFrame b i x⟩ : TangentBundle I F)) e.baseSet :=
          (contMDiffOn_const (c := ε)).smul_section hV
        have h2 : ContMDiffOn I I.tangent ∞
            (fun x => (⟨x, (-(ε * g x)) • Y x⟩ : TangentBundle I F)) e.baseSet :=
          ((contMDiffOn_const (c := ε)).mul hg).neg.smul_section hY.contMDiffOn
        exact h1.add_section h2
      have hpos₀ : IsPositiveFrame b hE o x₀ (Y x₀) (T₀ x₀) := hε.add_smul (-(ε * g x₀))
      have hev := IsPositiveFrame.eventually (hY.continuous.continuousAt)
        ((hT₀.continuousOn x₀ hx₀e).continuousAt (e.open_baseSet.mem_nhds hx₀e)) hpos₀
      refine ⟨e.baseSet ∩ {x | IsPositiveFrame b hE o x (Y x) (T₀ x)},
        Filter.inter_mem (e.open_baseSet.mem_nhds hx₀e) hev, T₀, hT₀.mono inter_subset_left,
        fun y hy hyK => ⟨?_, hy.2⟩⟩
      show mfderiv I 𝓘(ℝ, ℝ) f y (ε • e.localFrame b i y + (-(ε * g y)) • Y y) = (0 : ℝ)
      rw [map_add, map_smul, map_smul, hY1 y hyK]
      show ε * g y + -(ε * g y) * 1 = 0
      ring
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0, ?_, fun y hy hyK => (hy hyK).elim⟩
      exact (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht hloc
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

end Frame

end Manifold
