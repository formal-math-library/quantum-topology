/-
The velocities of a tangle which lies, near one of its points, on a graph.
-/
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# Velocities of a tangle on a graph, from the set of its points

A tangle is known to a reader of its diagram as a set of points.  Where this set lies on the
zeros of a function, the velocity of the tangle is tangent to them.

* `TangleB.snd_fst_eq_mul_of_eventually`, `TangleB.snd_height_eq_mul_of_eventually`: the
  velocity at a point near which the tangle lies on a graph over the height, or over the
  abscissa.
* `TangleB.iteratedDeriv_two_height_of_eventually`: the second derivative of the height at a
  critical point of a graph over the abscissa.
* `FramedTangleB.proj_snd_ne_zero_of_mem_framing`: the diagram is immersed at a point framed
  along the direction of the projection.
* `TangleB.IsStrandWord.length_eq_of_carrier`: the number of strands of a level in a window is
  read from the set of points.
* `exists_leftInverse_of_deriv_pos`: a smooth function of the line with positive derivative has
  a left inverse which is smooth at its values.
-/

open Set Filter
open scoped Topology ContDiff

/-- A smooth function of the line with positive derivative has a left inverse which is smooth
at every value of the function. -/
theorem exists_leftInverse_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, 0 < deriv f x) :
    ∃ G : ℝ → ℝ, (∀ x, G (f x) = x) ∧ ∀ x, ContDiffAt ℝ ∞ G (f x) := by
  have hinj : Function.Injective f := (strictMono_of_deriv_pos hd).injective
  have hG : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hinj
  refine ⟨Function.invFun f, hG, fun x => ?_⟩
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hd x).ne')
  have he : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) := by
    ext
    simp [e]
  have hf' : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) x := by
    rw [he]
    exact (hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt
  have hcd : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  have hφ := hcd.to_localInverse hf' (by simp)
  have hright := (hcd.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  refine hφ.congr_of_eventuallyEq ?_
  filter_upwards [hright] with y hy
  have h1 := hG (hcd.localInverse hf' (by simp) y)
  have hy' : f (hcd.localInverse hf' (by simp) y) = y := hy
  rw [hy'] at h1
  exact h1

/-- The second derivative of a composition of functions of one variable which are twice
continuously differentiable at the point. -/
theorem iteratedDeriv_two_comp_of_contDiffAt {g h : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (h t)) (hh : ContDiffAt ℝ 2 h t) :
    iteratedDeriv 2 (fun τ => g (h τ)) t =
      iteratedDeriv 2 g (h t) * deriv h t ^ 2 + deriv g (h t) * iteratedDeriv 2 h t := by
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hevh : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ h τ :=
    (hh.eventually (by simp)).mono fun τ hτ => hτ.differentiableAt (by simp)
  have hevg : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ g (h τ) :=
    hh.continuousAt.eventually
      ((hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have h1 : deriv (fun τ => g (h τ)) =ᶠ[𝓝 t] fun τ => deriv g (h τ) * deriv h τ := by
    filter_upwards [hevh, hevg] with τ hτ hτ'
    exact (hτ'.hasDerivAt.comp τ hτ.hasDerivAt).deriv
  have h3 : HasDerivAt (fun τ => deriv g (h τ)) (deriv (deriv g) (h t) * deriv h t) t :=
    ((hg.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt.comp t
      (hh.differentiableAt (by simp)).hasDerivAt
  have h4 : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
    ((hh.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have h5 : HasDerivAt (fun τ => deriv g (h τ) * deriv h τ)
      (deriv (deriv g) (h t) * deriv h t * deriv h t + deriv g (h t) * deriv (deriv h) t) t :=
    h3.mul h4
  rw [h2, h2, h2, h1.deriv_eq, h5.deriv]
  ring

namespace TangleB

variable {a c : ℕ}

/-- A point of a tangle strictly between the faces of the box has a parameter round which all
parameters give points of the tangle. -/
theorem exists_comp_eventually_mem {T : TangleB a c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (h0 : 0 < j.1.2.2) (h1 : j.1.2.2 < T.height) :
    ∃ κ t, t ∈ familyDomain (a := a) (c := c) κ ∧ j = (T.comp κ t, deriv (T.comp κ) t) ∧
      ∀ᶠ τ in 𝓝 t, T.comp κ τ ∈ T.carrier := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · have ht0 : t ≠ 0 := by
      rintro rfl
      rcases (T.arc_zero_mem i).2.2.2 with hz | hz
      · exact h0.ne' hz
      · exact h1.ne hz
    have ht1 : t ≠ 1 := by
      rintro rfl
      rcases (T.arc_one_mem i).2.2.2 with hz | hz
      · exact h0.ne' hz
      · exact h1.ne hz
    refine ⟨Sum.inl i, t, ht, rfl, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ : t ∈ Ioo (0 : ℝ) 1)]
      with τ hτ
    exact Or.inl (mem_iUnion.2 ⟨i, τ, Ioo_subset_Icc_self hτ, rfl⟩)
  · exact ⟨Sum.inr k, t, mem_univ t, rfl,
      Eventually.of_forall fun τ => Or.inr (mem_iUnion.2 ⟨k, mem_range_self τ⟩)⟩

/-- A property of the points of a tangle near a point strictly between the faces holds along
the component through the point, near its parameter. -/
theorem exists_comp_eventually {T : TangleB a c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (h0 : 0 < j.1.2.2) (h1 : j.1.2.2 < T.height) {Q : ℝ × ℝ × ℝ → Prop}
    (h : ∀ᶠ P in 𝓝 j.1, P ∈ T.carrier → Q P) :
    ∃ κ t, t ∈ familyDomain (a := a) (c := c) κ ∧ j = (T.comp κ t, deriv (T.comp κ) t) ∧
      ∀ᶠ τ in 𝓝 t, Q (T.comp κ τ) := by
  obtain ⟨κ, t, ht, rfl, hmem⟩ := T.exists_comp_eventually_mem hj h0 h1
  refine ⟨κ, t, ht, rfl, ?_⟩
  have hc : ContinuousAt (T.comp κ) t := (T.comp_contDiff κ).continuous.continuousAt
  filter_upwards [hmem, hc.eventually h] with τ h2 h3
  exact h3 h2

/-- A graph over the height: if near a point the tangle lies on `x = X z`, its velocity there
has `dx = X' dz`. -/
theorem snd_fst_eq_mul_of_eventually {T : TangleB a c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (h0 : 0 < j.1.2.2) (h1 : j.1.2.2 < T.height) {X : ℝ → ℝ} {d : ℝ}
    (hX : HasDerivAt X d j.1.2.2) (h : ∀ᶠ P in 𝓝 j.1, P ∈ T.carrier → P.1 = X P.2.2) :
    j.2.1 = d * j.2.2.2 := by
  obtain ⟨κ, t, -, rfl, hev⟩ := T.exists_comp_eventually hj h0 h1 h
  have hz : HasDerivAt (fun τ => (T.comp κ τ).2.2) (deriv (T.comp κ) t).2.2 t := by
    have := ((T.contDiff_comp_height κ).differentiable (by simp) t).hasDerivAt
    rwa [T.deriv_comp_height] at this
  have h2 : HasDerivAt (fun τ => X (T.comp κ τ).2.2) (d * (deriv (T.comp κ) t).2.2) t :=
    hX.comp t hz
  exact (T.hasDerivAt_comp_fst κ t).unique (h2.congr_of_eventuallyEq hev)

/-- A graph over the abscissa: if near a point the tangle lies on `z = M x`, its velocity there
has `dz = M' dx`. -/
theorem snd_height_eq_mul_of_eventually {T : TangleB a c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (h0 : 0 < j.1.2.2) (h1 : j.1.2.2 < T.height) {M : ℝ → ℝ} {d : ℝ}
    (hM : HasDerivAt M d j.1.1) (h : ∀ᶠ P in 𝓝 j.1, P ∈ T.carrier → P.2.2 = M P.1) :
    j.2.2.2 = d * j.2.1 := by
  obtain ⟨κ, t, -, rfl, hev⟩ := T.exists_comp_eventually hj h0 h1 h
  have hz : HasDerivAt (fun τ => (T.comp κ τ).2.2) (deriv (T.comp κ) t).2.2 t := by
    have := ((T.contDiff_comp_height κ).differentiable (by simp) t).hasDerivAt
    rwa [T.deriv_comp_height] at this
  have h2 : HasDerivAt (fun τ => M (T.comp κ τ).1) (d * (deriv (T.comp κ) t).1) t :=
    hM.comp t (T.hasDerivAt_comp_fst κ t)
  exact hz.unique (h2.congr_of_eventuallyEq hev)

/-- A graph over the abscissa at a critical point of `M`: if near a point of a component
strictly between the faces the tangle lies on `z = M x`, and `M' = 0` there, then the second
derivative of the height along the component is `M'' (dx)²`. -/
theorem iteratedDeriv_two_height_of_eventually {T : TangleB a c} {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (h0 : 0 < (T.comp κ t).2.2)
    (h1 : (T.comp κ t).2.2 < T.height) {M : ℝ → ℝ} (hM : ContDiffAt ℝ 2 M (T.comp κ t).1)
    (hd : deriv M (T.comp κ t).1 = 0)
    (h : ∀ᶠ P in 𝓝 (T.comp κ t), P ∈ T.carrier → P.2.2 = M P.1) :
    iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
      iteratedDeriv 2 M (T.comp κ t).1 * (deriv (T.comp κ) t).1 ^ 2 := by
  have hj : (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets := by
    rcases κ with i | k
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨k, t, rfl⟩
  obtain ⟨κ', t', ht', e, hev⟩ := T.exists_comp_eventually hj h0 h1 h
  have e1 : T.comp κ t = T.comp κ' t' := congrArg Prod.fst e
  have e2 : deriv (T.comp κ) t = deriv (T.comp κ') t' := congrArg Prod.snd e
  rw [T.iteratedDeriv_two_comp_eq_of_comp_eq ht ht' e1, e1, e2]
  rw [e1] at hM hd
  have hx : ContDiffAt ℝ 2 (fun τ => (T.comp κ' τ).1) t' :=
    ((T.comp_contDiff κ').fst.contDiffAt).of_le ENat.LEInfty.out
  have hev' : (fun τ => (T.comp κ' τ).2.2) =ᶠ[𝓝 t'] fun τ => M (T.comp κ' τ).1 := hev
  rw [hev'.iteratedDeriv_eq 2, iteratedDeriv_two_comp_of_contDiffAt hM hx, hd, zero_mul,
    add_zero, (T.hasDerivAt_comp_fst κ' t').deriv]

/-- The strand words, in one window at one level, of two tangles with the same points there
have the same length. -/
theorem IsStrandWord.length_eq_of_carrier {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    {x₀ x₁ z : ℝ} {l l' : List Bool} (h : T.IsStrandWord x₀ x₁ z l)
    (h' : T'.IsStrandWord x₀ x₁ z l')
    (hc : ∀ P : ℝ × ℝ × ℝ, x₀ < P.1 → P.1 < x₁ → P.2.2 = z →
      (P ∈ T.carrier ↔ P ∈ T'.carrier)) : l.length = l'.length := by
  obtain ⟨js, hm, hp, -, rfl⟩ := h
  obtain ⟨js', hm', hp', -, rfl⟩ := h'
  have key : ∀ {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
      {js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))},
      (∀ j, j ∈ js₁ ↔ j ∈ T₁.levelJets x₀ x₁ z) →
      (∀ P : ℝ × ℝ × ℝ, x₀ < P.1 → P.1 < x₁ → P.2.2 = z → P ∈ T₁.carrier → P ∈ T₂.carrier) →
      ∀ {js₂ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}, (∀ j, j ∈ js₂ ↔ j ∈ T₂.levelJets x₀ x₁ z) →
      ∀ P ∈ js₁.map Prod.fst, P ∈ js₂.map Prod.fst := by
    intro a₁ c₁ a₂ c₂ T₁ T₂ js₁ hm₁ hsub js₂ hm₂ P hP
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hP
    obtain ⟨hj1, hj2, hj3, hj4⟩ := (hm₁ j).1 hj
    have hP2 : j.1 ∈ T₂.carrier := hsub j.1 hj3 hj4 hj2 (by
      rw [T₁.carrier_eq_image_jets]
      exact ⟨j, hj1, rfl⟩)
    rw [T₂.carrier_eq_image_jets] at hP2
    obtain ⟨j₂, hj₂, e⟩ := hP2
    exact List.mem_map.2 ⟨j₂, (hm₂ j₂).2 ⟨hj₂, by rw [e]; exact hj2, by rw [e]; exact hj3,
      by rw [e]; exact hj4⟩, e⟩
  have hsorted : ∀ {js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))},
      js₁.Pairwise (fun j j' => j.1.1 < j'.1.1) →
      (js₁.map Prod.fst).Pairwise fun P P' : ℝ × ℝ × ℝ => P.1 < P'.1 := fun hp₁ =>
    List.pairwise_map.2 hp₁
  have : Std.Antisymm fun P P' : ℝ × ℝ × ℝ => P.1 < P'.1 :=
    ⟨fun _ _ h1 h2 => absurd h1 (lt_asymm h2)⟩
  have : Std.Irrefl fun P P' : ℝ × ℝ × ℝ => P.1 < P'.1 := ⟨fun _ => lt_irrefl _⟩
  have heq : js.map Prod.fst = js'.map Prod.fst :=
    (hsorted hp).eq_of_mem_iff (hsorted hp') fun P =>
      ⟨key hm (fun P h1 h2 h3 => (hc P h1 h2 h3).1) hm' P,
        key hm' (fun P h1 h2 h3 => (hc P h1 h2 h3).2) hm P⟩
  have hlen := congrArg List.length heq
  simpa [jetSigns] using hlen

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- At a point framed by a multiple of `(0, -1, 0)`, the direction of the projection, the
diagram is immersed: the projected velocity does not vanish. -/
theorem proj_snd_ne_zero_of_mem_framing (T : FramedTangleB a c)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) {l : ℝ}
    (hl : (j.1, l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∈ T.framing) : TangleB.proj j.2 ≠ 0 := by
  obtain ⟨j', hj', e, hj0, hnt⟩ := T.exists_mem_jets_of_mem_framing hl
  obtain rfl : j' = j := T.toTangleB.jets_ext hj' hj e
  intro hproj
  have hx : j'.2.1 = 0 := congrArg Prod.fst hproj
  have hz : j'.2.2.2 = 0 := congrArg Prod.snd hproj
  have hy : j'.2.2.1 ≠ 0 := fun hy => hj0 (Prod.ext hx (Prod.ext hy hz))
  refine hnt (-l / j'.2.2.1) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show l * 0 = -l / j'.2.2.1 * j'.2.1
    rw [hx, mul_zero, mul_zero]
  · show l * -1 = -l / j'.2.2.1 * j'.2.2.1
    rw [div_mul_cancel₀ _ hy, mul_neg_one]
  · show l * 0 = -l / j'.2.2.1 * j'.2.2.2
    rw [hz, mul_zero, mul_zero]

end FramedTangleB
