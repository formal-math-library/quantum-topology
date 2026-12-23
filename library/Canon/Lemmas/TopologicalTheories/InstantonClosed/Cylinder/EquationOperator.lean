/-
The equation on the cylinder as one bounded operator on bounded paths, and the invariance of its
index.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# The index of the equation on the cylinder

With a Green operator `G` of the equation without term of order zero the equation with the term
`B` is the one bounded operator `1 + B G` on bounded paths: its kernel is the space of solutions of
the homogeneous equation and its range is the space of the right hand sides of bounded solutions.
With end operators at the limits of `B` it is a Fredholm operator, so the index is constant along
segments of terms whose limits keep their end operators.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.solutions i A B`: the bounded homogeneous solutions.
* `FarTopology.InstantonClosed.Cylinder.rightHandSides i A B`: the right hand sides.
* `FarTopology.InstantonClosed.Cylinder.index i A B`: the difference of the dimensions.

## Main results

* `FarTopology.InstantonClosed.Cylinder.finiteDimensional_solutions`: finite kernel and cokernel.
* `FarTopology.InstantonClosed.Cylinder.index_eq_of_segment`: invariance of the index.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

variable (i A) in
/-- The bounded solutions of the homogeneous equation. -/
def solutions (B : ℝ → H →L[ℝ] H) : Submodule ℝ (ℝ →ᵇ H) where
  carrier := {v | IsWeak i A B 0 v}
  zero_mem' φ t := by simpa using hasDerivAt_const t (0 : ℝ)
  add_mem' {x y} hx hy := by
    have h := hx.add hy
    rwa [add_zero] at h
  smul_mem' c x hx := by
    have h := hx.smul c
    rwa [smul_zero] at h

variable (i A) in
/-- The right hand sides of bounded solutions. -/
def rightHandSides (B : ℝ → H →L[ℝ] H) : Submodule ℝ (ℝ →ᵇ H) where
  carrier := {f | ∃ v : ℝ →ᵇ H, IsWeak i A B f v}
  zero_mem' := ⟨0, fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
  add_mem' {x y} := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v + w, hv.add hw⟩
  smul_mem' c x := fun ⟨v, hv⟩ => ⟨c • v, hv.smul c⟩

variable (i A) in
/-- The index: the dimension of the solutions less the codimension of the right hand sides. -/
def index (B : ℝ → H →L[ℝ] H) : ℤ :=
  finrank ℝ (solutions i A B) - finrank ℝ ((ℝ →ᵇ H) ⧸ rightHandSides i A B)

/-- The operator `1 + B G` of the equation with the term `B`. -/
def equationMap (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (B : ℝ →ᵇ (H →L[ℝ] H)) :
    (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
  ContinuousLinearMap.id ℝ _ + mulOp B ∘L G

variable {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hG : IsEndOperator i A 0 G)
  (B : ℝ →ᵇ (H →L[ℝ] H))

include hG in
/-- A bounded solution is the Green operator of what remains of the right hand side. -/
theorem isWeak_iff_eq_apply {f v : ℝ →ᵇ H} : IsWeak i A B f v ↔ G (f - mulOp B v) = v := by
  refine ⟨fun h => hG.apply_eq ?_, fun h => ?_⟩
  · convert h.change (fun _ => (0 : H →L[ℝ] H)) using 1
    funext t
    simp [sub_eq_add_neg]
  · have h' := (hG.isWeak (f - mulOp B v)).change (⇑B)
    rw [h] at h'
    convert h' using 1
    funext t
    simp

include hG in
/-- The right hand sides are the range of the operator. -/
theorem range_equationMap : (equationMap G B).range = rightHandSides i A B := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨G g, (isWeak_iff_eq_apply hG B).2 ?_⟩
    simp [equationMap]
  · rintro ⟨v, hv⟩
    refine ⟨f - mulOp B v, ?_⟩
    have h := (isWeak_iff_eq_apply hG B).1 hv
    simp [equationMap, h]

include hG in
/-- The kernel of the operator is the space of solutions. -/
def kerEquiv : (equationMap G B).ker ≃ₗ[ℝ] solutions i A B where
  toFun g := ⟨G g, (isWeak_iff_eq_apply hG B (f := 0)).2 (by
    have h : (g : ℝ →ᵇ H) + mulOp B (G g) = 0 := g.2
    show G (0 - mulOp B (G g)) = G g
    rw [zero_sub, ← eq_neg_of_add_eq_zero_left h])⟩
  map_add' g g' := Subtype.ext (map_add G (g : ℝ →ᵇ H) g')
  map_smul' c g := Subtype.ext (map_smul G c (g : ℝ →ᵇ H))
  invFun v := ⟨-mulOp B v, by
    have h : G (0 - mulOp B v) = v := (isWeak_iff_eq_apply hG B).1 v.2
    rw [zero_sub] at h
    show -mulOp B (v : ℝ →ᵇ H) + mulOp B (G (-mulOp B v)) = 0
    rw [h, neg_add_cancel]⟩
  left_inv g := Subtype.ext (by
    have h : (g : ℝ →ᵇ H) + mulOp B (G g) = 0 := g.2
    exact (eq_neg_of_add_eq_zero_left h).symm)
  right_inv v := Subtype.ext (by
    have h : G (0 - mulOp B v) = v := (isWeak_iff_eq_apply hG B).1 v.2
    rwa [zero_sub] at h)

include hG in
/-- The index is that of the operator. -/
theorem index_eq_index_equationMap :
    index i A B = (equationMap G B).toLinearMap.index := by
  rw [index, LinearMap.index_eq_finrank_sub, (kerEquiv hG B).finrank_eq,
    (Submodule.quotEquivOfEq _ _ (range_equationMap hG B)).finrank_eq]

variable [CompleteSpace H] {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

omit [CompleteSpace H] in
/-- A limit as an eventual bound. -/
theorem exists_le_of_tendsto_atTop {g : ℝ → H →L[ℝ] H} {g₀ : H →L[ℝ] H}
    (h : Tendsto g atTop (𝓝 g₀)) : ∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖g t - g₀‖ ≤ η := fun η hη =>
  eventually_atTop.1 ((Metric.tendsto_nhds.1 h η hη).mono fun t ht => by
    rw [← dist_eq_norm]; exact ht.le)

omit [CompleteSpace H] in
/-- A limit at `-∞` as an eventual bound. -/
theorem exists_le_of_tendsto_atBot {g : ℝ → H →L[ℝ] H} {g₀ : H →L[ℝ] H}
    (h : Tendsto g atBot (𝓝 g₀)) : ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖g t - g₀‖ ≤ η := fun η hη => by
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 h η hη).mono fun t ht =>
    show ‖g t - g₀‖ ≤ η by rw [← dist_eq_norm]; exact ht.le)
  exact ⟨-a, fun t ht => ha t (ht.trans (neg_le.2 le_rfl))⟩

include hG in
/-- **The operator is Fredholm**, if the limits of the term have end operators. -/
theorem isFredholm_equationMap (hp : IsEndOperator i A Bp Gp) (hm : IsEndOperator i A Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm)) :
    ContinuousLinearMap.IsFredholm (equationMap G B) := by
  have hp' := exists_le_of_tendsto_atTop hBp
  have hm' := exists_le_of_tendsto_atBot hBm
  obtain ⟨V, hV, hfill⟩ := exists_finiteDimensional_cokernel hp hm hp' hm'
  obtain ⟨K, hK, hsol⟩ := exists_finiteDimensional_solutions hp hm hp' hm'
  set Φ := equationMap G B
  have : FiniteDimensional ℝ (solutions i A B) := Submodule.finiteDimensional_of_le hsol
  have hker : FiniteDimensional ℝ Φ.ker := (kerEquiv hG B).symm.finiteDimensional
  have hsup : Φ.range ⊔ V = ⊤ := eq_top_iff.2 fun f _ => by
    obtain ⟨v, g, hv, hfg⟩ := hfill f
    rw [← sub_add_cancel f g, add_comm]
    refine Submodule.add_mem_sup ?_ hfg
    rw [range_equationMap hG]
    exact ⟨v, hv⟩
  have hcoker : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ Φ.range) := by
    refine Module.Finite.of_surjective (Φ.range.mkQ ∘ₗ V.subtype) fun q => ?_
    obtain ⟨f, rfl⟩ := Φ.range.mkQ_surjective q
    obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := f))
    exact ⟨⟨w, hw⟩, by simp [(Submodule.Quotient.mk_eq_zero _).2 hr]⟩
  refine FloerAnalysis.isFredholm_of_semiFredholm hker ?_ hcoker
  obtain ⟨X₁, hX₁, hc⟩ := FloerAnalysis.exists_isClosed_isCompl Φ.ker
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  obtain ⟨W, hW⟩ := Φ.range.exists_isCompl
  have : FiniteDimensional ℝ W :=
    (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have hr : (Φ ∘L X₁.subtypeL).range = Φ.range := by
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have ha0 : Φ a = 0 := ha
    exact ⟨⟨c, hc'⟩, by simp [ha0]⟩
  have h := (Φ ∘L X₁.subtypeL).closed_complemented_range_of_isCompl_of_ker_eq_bot W (hr ▸ hW)
    W.closed_of_finiteDimensional (LinearMap.ker_eq_bot'.2 fun x hx =>
      Subtype.ext ((Submodule.disjoint_def.1 hc.disjoint) x hx x.2))
  rwa [hr] at h

include hG in
/-- With end operators at the limits the solutions have finite dimension and the right hand sides
finite codimension. -/
theorem finiteDimensional_solutions (hp : IsEndOperator i A Bp Gp)
    (hm : IsEndOperator i A Bm Gm) (hBp : Tendsto B atTop (𝓝 Bp))
    (hBm : Tendsto B atBot (𝓝 Bm)) :
    FiniteDimensional ℝ (solutions i A B) ∧
      FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ rightHandSides i A B) := by
  have h := isFredholm_equationMap hG B hp hm hBp hBm
  have := h.finite_ker
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ (equationMap G B).range) := h.finite_coker
  exact ⟨(kerEquiv hG B).finiteDimensional,
    (Submodule.quotEquivOfEq _ _ (range_equationMap hG B)).finiteDimensional⟩

include hG in
/-- **The index is constant on segments** whose limits keep their end operators. -/
theorem index_eq_of_segment (B' : ℝ →ᵇ (H →L[ℝ] H)) {Bp' Bm' : H →L[ℝ] H}
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    (hBp' : Tendsto B' atTop (𝓝 Bp')) (hBm' : Tendsto B' atBot (𝓝 Bm'))
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, (∃ G', IsEndOperator i A (Bp + s • (Bp' - Bp)) G') ∧
      ∃ G', IsEndOperator i A (Bm + s • (Bm' - Bm)) G') :
    index i A B = index i A B' := by
  set Φ : unitInterval → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fun s =>
    equationMap G B + (s : ℝ) • (equationMap G B' - equationMap G B) with hΦ
  have hlin : ∀ s : unitInterval, Φ s = equationMap G (B + (s : ℝ) • (B' - B)) := fun s => by
    ext f t
    simp [hΦ, equationMap]
    abel
  have hF : ∀ s, ContinuousLinearMap.IsFredholm (Φ s) := fun s => by
    obtain ⟨⟨Gp', hp⟩, Gm', hm⟩ := hends s s.2
    rw [hlin]
    exact isFredholm_equationMap hG _ hp hm (hBp.add ((hBp'.sub hBp).const_smul (s : ℝ)))
      (hBm.add ((hBm'.sub hBm).const_smul (s : ℝ)))
  obtain ⟨-, h⟩ := FloerAnalysis.isFredholm_index_eq_of_preconnected (u := Φ) (by fun_prop)
    (fun s => ⟨(hF s).finite_ker, (hF s).isClosed_range⟩) (hF 0) 1
  rw [index_eq_index_equationMap hG, index_eq_index_equationMap hG]
  simpa [hΦ] using h.symm

end FarTopology.InstantonClosed.Cylinder
