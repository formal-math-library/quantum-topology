/-
The wide strip of a surface that does not move is static.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Static wide strips

The surface of a constant disc does not move. The walls of its wide strip do not depend on the time.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.stripTerm_eq`: strips with static coefficients.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.coefficients_eq`: the coefficients behind an
  edge of a surface that does not move.
* `SeibergWitten.HeegaardPlug.DiscSetting.walls_eq`: the walls of its wide strip.
-/

open Complex FloerAnalysis HeegaardFloer Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open SeibergWitten.VortexSurface Topology
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} {g : ℕ}

/-- Functions on the strip that do not depend on the time give terms that do not. -/
private theorem sliceTerm_eq {α β : ℝ}
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {s t : ℝ}
    (h : ∀ x ∈ Icc α β, S (x, s) = S (x, t)) : sliceTerm α β S s = sliceTerm α β S t := by
  rw [sliceTerm_apply, sliceTerm_apply]
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (timeSlice S s) f, coeFn_fibreMul (timeSlice S t) f,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
  rw [h1, h2, timeSlice_apply, timeSlice_apply, h x hx]

/-- **The term of a wide strip** is static, if its coefficients are. -/
theorem WideCurve.stripTerm_eq {Z : StripSize g} {X : WideCurve Y g}
    (hm : ∀ i, ∀ s ∈ Icc Z.α Z.β, ∀ t, X.m i (s, t) = X.m i (s, 0) ∧ X.c i (s, t) = X.c i (s, 0))
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.S (s, t) = X.S (s, 0)) (t : ℝ) :
    X.stripTerm Z t = X.stripTerm Z 0 := by
  have h1 (t : ℝ) : sliceTerm Z.α Z.β (wallField X.m X.c) t =
      sliceTerm Z.α Z.β (wallField X.m X.c) 0 := sliceTerm_eq fun s hs => by
    simp only [wallField_apply, fun i => (hm i s hs t).1, fun i => (hm i s hs t).2]
  have h2 (t : ℝ) : pageStripTerm Z.α Z.β X.S t = pageStripTerm Z.α Z.β X.S 0 := by
    rw [pageStripTerm_apply, pageStripTerm_apply, sliceTerm_eq fun s hs => hS s hs t]
  change sliceTerm Z.α Z.β (wallField X.m X.c) (t / Z.c) + pageStripTerm Z.α Z.β X.S (t / Z.c) =
    sliceTerm Z.α Z.β (wallField X.m X.c) (0 / Z.c) + pageStripTerm Z.α Z.β X.S (0 / Z.c)
  rw [h1, h2, zero_div]

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ : ℝ} {q : ℂ → SymmetricProductSpace S g}

/-- If the field does not move, then its components do not. -/
theorem AlignedField.IsGuided.guide_eq {A : Set M} {μ B η : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) {s t : ℝ}
    (hG : G s = G t) (j : Fin g ⊕ Fin g) {p : ℂ × ℝ} (hp : p ∈ N.strip η j) :
    V j (s, p) = V j (t, p) := by
  have hσ : -zeroSign j ≠ 0 := by cases j <;> simp [zeroSign]
  have h1 := h.vector_field j s p hp
  rw [hG, h.vector_field j t p hp] at h1
  exact (((N.isLineStrip j).isLocalDiffeomorphAt hσ
    (h.mem_lineDomain j p hp.1 hp.2.le)).mfderivToContinuousLinearEquiv (by simp)).injective
      (smul_right_injective _ hσ h1.symm)

/-- The lines of constant edges do not move. -/
theorem AlignedField.curve_guide_const_eq {A : Set M} {μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    (j : Fin g ⊕ Fin g) (z : ℂ) (s x : ℝ) :
    (N.guide j fun _ => z).curve (s, x) = (N.guide j fun _ => z).curve (0, x) := by
  simp [AlignedField.guide, edgeGuide, edgeCurve]

section Sheet

variable [MeasurableSpace M] [BorelSpace M] {a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Behind the edge of a surface that does not move** the coefficients of the wall do not depend
on the time. -/
theorem DiscSetting.IsEdgeSheet.coefficients_eq {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}
    {A : EdgeAxis w d} {j : Fin g ⊕ Fin g} {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M}
    {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ}
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c') (hε : ε < 1 / 2)
    (hG : ∀ s, D.moving s = D.moving 0) (hξ : ∀ s x, D.curve j (s, x) = D.curve j (0, x)) {z : ℂ}
    (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) : m z = m z.re ∧ c' z = c' z.re := by
  have hc : 0 < 1 - 2 * ε := by linarith
  have hre : (edgeCoord (zeroSign j) z.re).re = (edgeCoord (zeroSign j) z).re := by simp [edgeCoord]
  rcases le_or_gt (edgeCoord (zeroSign j) z).re (-D.field.delay j / (1 - 2 * ε)) with h1 | h1
  · obtain ⟨-, h2, h3, -⟩ := h.axis z ⟨hz.1, h1⟩
    obtain ⟨-, h4, h5, -⟩ := h.axis z.re ⟨hre ▸ hz.1, hre ▸ h1⟩
    rw [h2, h3, h4, h5, hre]
    exact ⟨rfl, rfl⟩
  obtain ⟨-, h2, h3, -⟩ := h.line z ⟨h1, hz.2⟩
  obtain ⟨-, h4, h5, -⟩ := h.line z.re ⟨hre ▸ h1, hre ▸ hz.2⟩
  set V : ℝ × ℂ × ℝ → ℂ × ℝ := fun x => if x.2.2 ≤ 0 then (0, 1) else
    (√(turnSq (D.field.turn j x.2) (D.guide j x)))⁻¹ • D.guide j x
  set y := edgeCoord (zeroSign j) z
  have hy : edgeCoord (zeroSign j) z.re = y - y.im * I := by
    apply Complex.ext <;> simp [y, edgeCoord]
  have hξ' (x : ℂ) : D.curve j (edgeTime (1 - 2 * ε) (x - y.im * I)) =
      D.curve j (edgeTime (1 - 2 * ε) x) := by
    rw [edgeTime, edgeTime, hξ, hξ (_ * x.im)]
    simp
  have hg := D.isDiscSection.isGuided
  have hV (x : ℂ) (hx : -D.field.delay j / (1 - 2 * ε) < x.re) :
      guideField (D.curve j) V (edgeTime (1 - 2 * ε) (x - y.im * I)) =
        guideField (D.curve j) V (edgeTime (1 - 2 * ε) x) := by
    rw [guideField, guideField, hξ']
    have h6 : (edgeTime (1 - 2 * ε) (x - y.im * I)).2 = (edgeTime (1 - 2 * ε) x).2 := by
      simp [edgeTime]
    rw [h6]
    rcases le_or_gt (edgeTime (1 - 2 * ε) x).2 0 with h7 | h7
    · simp only [V, if_pos h7]
    have h8 : (edgeTime (1 - 2 * ε) x).2 < D.field.delay j := by
      rw [div_lt_iff₀ hc] at hx
      simp only [edgeTime]
      linarith
    have h9 := (((hg.isGuide j).norm_curve_le (edgeTime (1 - 2 * ε) x).1 _ ⟨h7.le, h8⟩).1)
    have h10 : (D.curve j (edgeTime (1 - 2 * ε) x), (edgeTime (1 - 2 * ε) x).2) ∈
        D.field.strip D.width j := by
      have h11 : 0 < D.field.height j (edgeTime (1 - 2 * ε) x).2 :=
        neckHeight_pos D.handle.stretch_pos D.pos.ne' _
      have h12 : 0 ≤ K * D.μ := nonneg_of_mul_nonneg_left
        ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h9) h11
      exact ⟨⟨h7, h8⟩, ((le_add_of_nonneg_right (abs_nonneg _)).trans h9).trans_lt
        (mul_lt_mul_of_pos_right (by linarith [hg.mul_lt]) h11)⟩
    simp only [V, if_neg h7.not_ge]
    rw [hg.guide_eq ((hG _).trans (hG _).symm) j h10]
  have hV' : (fun x => (guideField (D.curve j) V (edgeTime (1 - 2 * ε) x)).2) =ᶠ[𝓝 y] fun x =>
      (guideField (D.curve j) V (edgeTime (1 - 2 * ε) (x - y.im * I))).2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h1] with x hx
    rw [hV x hx]
  have ht : (edgeTime (1 - 2 * ε) (y - y.im * I)).2 = (edgeTime (1 - 2 * ε) y).2 := by
    simp [edgeTime]
  rw [h2, h3, h4, h5, hy, edgeMass, edgeMass, edgeShear, edgeShear, hξ', ht, hV y h1, hV'.fderiv_eq,
    fderiv_comp_sub (f := fun x => (guideField (D.curve j) V (edgeTime (1 - 2 * ε) x)).2)]
  exact ⟨rfl, rfl⟩

/-- **The walls of a surface that does not move** do not depend on the time. -/
theorem DiscSetting.walls_eq {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (hε : ε < 1 / 2)
    (hℓ : 0 < ℓ) (hG : ∀ s, D.moving s = D.moving 0)
    (hξ : ∀ j s x, D.curve j (s, x) = D.curve j (0, x)) {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ}
    {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M}
    {E k' : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : Fin g ⊕ Fin g → ℂ → ℂ}
    {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ} {B : Fin g ⊕ Fin g → Set ℝ}
    {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hE : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E j) (k' j) (n j) (n' j) (S₀ j) (B j)
      (m j) (c' j)) {W W' V V' : Fin g → ℝ × ℝ →ᵇ ℝ}
    (hl : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 →
      W i (z.re, z.im) = m (.inr i) z ∧ V i (z.re, z.im) = c' (.inr i) z)
    (hr : ∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) →
      W i (z.re, z.im) = -m (.inl i) z ∧ V i (z.re, z.im) = c' (.inl i) z) {K' κ' r α β h : ℝ}
    {B' : Fin g → Set ℝ} (hw : ∀ i, IsSlowWall K' κ' r α β (B' i) (W i) (W' i) (V i) (V' i))
    {p : Fin g → Bool → ℝ} (hb : HasBarriers r α β h W V p (edgePlaces x₀) (edgePlaces x₁))
    (hh : ∀ i, IsHighWall r α β (B' i) (W i) (edgePlaces x₀ i) (edgePlaces x₁ i)) (i : Fin g)
    {s : ℝ} (hs : s ∈ Icc α β) (t : ℝ) : W i (s, t) = W i (s, 0) ∧ V i (s, t) = V i (s, 0) := by
  have hμ := D.pos
  obtain ⟨-, k1, k2, k3⟩ := hb.left i
  obtain ⟨k4, k5, k6, -⟩ := hb.right i
  have k7 : x₁ (.inr i) ≤ x₀ (.inr i) := k1
  have k8 : 1 - x₀ (.inl i) ≤ 1 - x₁ (.inl i) := k6
  -- behind the barriers
  have key (h1 : s ≤ x₀ (.inr i) ∨ 1 - x₀ (.inl i) ≤ s) :
      W i (s, t) = W i (s, 0) ∧ V i (s, t) = V i (s, 0) := by
    refine ⟨(hh i).static hs (fun h2 => h1.elim h2.1.not_ge h2.2.not_ge) t, ?_⟩
    obtain h1 | h1 := h1
    · obtain ⟨w, -, -, -, h2⟩ := hb.exists_left i
      rw [(h2 s ⟨hs.1, h1⟩ t).2, (h2 s ⟨hs.1, h1⟩ 0).2]
    · obtain ⟨w, -, -, -, h2⟩ := hb.exists_right i
      rw [(h2 s ⟨h1, hs.2⟩ t).2, (h2 s ⟨h1, hs.2⟩ 0).2]
  rcases lt_or_ge s 0 with h0 | h0
  · rcases le_or_gt s (x₁ (.inr i) - 4 * D.μ) with h1 | h1
    · exact key (.inl (by linarith))
    have h2 : (⟨s, t⟩ : ℂ) ∈ edgePart (.inr i : Fin g ⊕ Fin g) (x₁ (.inr i) - 8 * D.μ) (ℓ / 4) := by
      constructor <;> simp [edgeCoord, zeroSign] <;> linarith
    obtain ⟨h3, h4⟩ := (hE (.inr i)).coefficients_eq hε hG (hξ _) h2
    obtain ⟨h5, h6⟩ := hl i ⟨s, t⟩ ⟨h1, h0⟩
    obtain ⟨h7, h8⟩ := hl i (s : ℂ) ⟨h1, h0⟩
    exact ⟨h5.trans (h3.trans h7.symm), h6.trans (h4.trans h8.symm)⟩
  rcases le_or_gt s 1 with h1 | h1
  · obtain ⟨h2, h3⟩ := ((hw i).isThinWall t).page ⟨h0, h1⟩
    obtain ⟨h4, h5⟩ := ((hw i).isThinWall 0).page ⟨h0, h1⟩
    exact ⟨h2.trans h4.symm, h3.trans h5.symm⟩
  · rcases le_or_gt (1 - x₁ (.inl i) + 4 * D.μ) s with h2 | h2
    · exact key (.inr (by linarith))
    have h3 : (⟨s, t⟩ : ℂ) ∈ edgePart (.inl i : Fin g ⊕ Fin g) (x₁ (.inl i) - 8 * D.μ) (ℓ / 4) := by
      constructor <;> simp [edgeCoord, zeroSign] <;> linarith
    obtain ⟨h4, h5⟩ := (hE (.inl i)).coefficients_eq hε hG (hξ _) h3
    obtain ⟨h6, h7⟩ := hr i ⟨s, t⟩ ⟨h1, h2⟩
    obtain ⟨h8, h9⟩ := hr i (s : ℂ) ⟨h1, h2⟩
    exact ⟨h6.trans ((congrArg Neg.neg h4).trans h8.symm), h7.trans (h5.trans h9.symm)⟩

end Sheet

end SeibergWitten.HeegaardPlug
