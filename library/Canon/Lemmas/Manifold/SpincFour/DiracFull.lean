/-
The Dirac operator of a spin-c structure in dimension four on all spinors.
-/
import Canon.Lemmas.Manifold.DiracBundle.Square
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.SpincFour.DiracPlusHalf
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedIndex

/-!
# The Dirac operator on `S⁺ ⊕ S⁻`

The operator `c ∘ ∇` takes a pair of a positive and a negative spinor field to such a pair.  It
exchanges the two kinds, its part on the positive spinors is the Dirac operator `D⁺` of the
connection, it is symmetric for the `L²` product and its square is a generalised Laplacian.

## Main definitions

* `Manifold.SpincStructureFour.DeterminantConnection.IsFullDiracOperator A D`: `D` is `c ∘ ∇`.

## Main results

* `existsUnique_isFullDiracOperator`, `IsFullDiracOperator.isDiracOperator_iff`.
* `IsFullDiracOperator.integral_eq`: the operator is symmetric.
* `IsFullDiracOperator.sq`: the square is a generalised Laplacian.
-/

open Bundle Matrix MeasureTheory Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- The linear map `D` of pairs of a positive and a negative spinor field is the operator `c ∘ ∇`
of the connection `A` on `S⁺ ⊕ S⁻`: in every frame and for every orthonormal basis `b` it takes
`(ψ, φ)` to `(-∑ γ(b k)ᴴ ∇_{b k} φ, ∑ γ(b k) ∇_{b k} ψ)`, with the spin connections on `S⁺` and on
`S⁻`. -/
def IsFullDiracOperator
    (D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections) : Prop :=
  ∀ (s : S.plusSections × S.minusSections) (i : S.Index) (x : M), x ∈ S.baseSet i →
    ∀ ωp ωm, A.IsSpinConnectionAt i x ωp ωm →
      ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
        (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) →
          S.plusCoord i (D s).1.1 x =
              -∑ k, (S.clifford i x (b k))ᴴ *ᵥ
                ((show Fin 2 → ℂ from
                    mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord i s.2.1) x (b k)) +
                  ωm (b k) *ᵥ S.minusCoord i s.2.1 x) ∧
            S.minusCoord i (D s).2.1 x =
              ∑ k, S.clifford i x (b k) *ᵥ
                ((show Fin 2 → ℂ from
                    mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i s.1.1) x (b k)) +
                  ωp (b k) *ᵥ S.plusCoord i s.1.1 x)

/-- Pairs of a positive and a negative spinor field are the sections of the spinor bundle. -/
def pairEquiv : (S.plusSections × S.minusSections) ≃ₗ[ℂ] A.spinorBundle.sections where
  toLinearMap := A.plusToSpinor.coprod A.minusToSpinor
  invFun φ := (A.spinorToPlus φ, A.spinorToMinus φ)
  left_inv s := Prod.ext (Subtype.ext <| funext fun x => funext fun a => add_zero _)
    (Subtype.ext <| funext fun x => funext fun a => zero_add _)
  right_inv φ := Subtype.ext <| funext fun x => funext fun s => by
    cases s
    exacts [add_zero _, zero_add _]

/-- The section of a pair. -/
theorem pairEquiv_apply (s : S.plusSections × S.minusSections) (x : M) :
    (A.pairEquiv s).1 x = Sum.elim (s.1.1 x) (s.2.1 x) := funext fun r => by
  cases r
  exacts [add_zero _, zero_add _]

/-- The coordinates of the section of a pair. -/
theorem coordIn_pairEquiv (i : S.Index) (s : S.plusSections × S.minusSections) (x : M) :
    A.spinorBundle.coordIn i (A.pairEquiv s).1 x =
      Sum.elim (S.plusCoord i s.1.1 x) (S.minusCoord i s.2.1 x) := by
  show fromBlocks _ _ _ _ *ᵥ (A.pairEquiv s).1 x = _
  rw [A.pairEquiv_apply, fromBlocks_mulVec]
  simp [plusCoord, minusCoord, Function.comp_def]

/-- The operator `c ∘ ∇` on pairs. -/
def fullDirac : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections :=
  A.pairEquiv.symm.toLinearMap ∘ₗ A.spinorBundle.diracOperator ∘ₗ A.pairEquiv.toLinearMap

/-- The covariant derivative of the section of a pair. -/
theorem nabla_pairEquiv (s : S.plusSections × S.minusSections) {i : S.Index} {x : M}
    (hx : x ∈ S.baseSet i) (v : TangentSpace (𝓡 4) x) :
    A.spinorBundle.nabla i (A.pairEquiv s).1 x v =
      Sum.elim
        ((show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i s.1.1) x v) +
          A.spinPlus i x v *ᵥ S.plusCoord i s.1.1 x)
        ((show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord i s.2.1) x v) +
          A.spinMinus i x v *ᵥ S.minusCoord i s.2.1 x) := by
  have hn := (S.isOpen_baseSet i).mem_nhds hx
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i s.1.1) x _ :=
    (((s.1.2 i).contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
  have hm : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord i s.2.1) x _ :=
    (((s.2.2 i).contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := ((leftInto.hasFDerivAt.hasMFDerivAt.comp x hp).add
    (rightInto.hasFDerivAt.hasMFDerivAt.comp x hm)).mfderiv
  have e : A.spinorBundle.coordIn i (A.pairEquiv s).1 =
      leftInto ∘ S.plusCoord i s.1.1 + rightInto ∘ S.minusCoord i s.2.1 := funext fun y => by
    rw [A.coordIn_pairEquiv, Pi.add_apply, Function.comp_apply, Function.comp_apply,
      leftInto_apply, rightInto_apply]
    funext r
    cases r <;> simp
  have h : (show Fin 2 ⊕ Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 ⊕ Fin 2 → ℂ)
      (A.spinorBundle.coordIn i (A.pairEquiv s).1) x v) =
      leftInto (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i s.1.1) x v) +
      rightInto (show Fin 2 → ℂ from
        mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord i s.2.1) x v) := by
    rw [e]
    exact congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] Fin 2 ⊕ Fin 2 → ℂ => L v) hd
  refine (congrArg₂ (· + ·) h (congrArg (A.spinorForm i x v *ᵥ ·)
    (A.coordIn_pairEquiv i s x))).trans ?_
  rw [leftInto_apply, rightInto_apply]
  generalize (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i s.1.1) x v) = dp
  generalize (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord i s.2.1) x v) = dm
  funext r
  cases r <;> simp [spinorForm, fromBlocks_mulVec, Function.comp_def]

/-- The value of the operator in a frame and an orthonormal family. -/
theorem coord_fullDirac (s : S.plusSections × S.minusSections) {i : S.Index} {x : M}
    (hx : x ∈ S.baseSet i) {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ k l, g.inner x (f k) (f l) = if k = l then 1 else 0) :
    Sum.elim (S.plusCoord i (A.fullDirac s).1.1 x) (S.minusCoord i (A.fullDirac s).2.1 x) =
      ∑ k, cliffordBlock (S.clifford i x (f k)) *ᵥ
        A.spinorBundle.nabla i (A.pairEquiv s).1 x (f k) := by
  rw [← A.coordIn_pairEquiv, fullDirac, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact (A.spinorBundle.coordIn_dirac hx (A.pairEquiv s).2).trans
    (A.spinorBundle.diracAt_eq_sum i _ hf)

/-- It is the operator `c ∘ ∇`. -/
theorem isFullDiracOperator_fullDirac : A.IsFullDiracOperator A.fullDirac := by
  intro s i x hx ωp ωm h b hb
  obtain ⟨rfl, rfl⟩ := h.eq_spin hx
  have e := A.coord_fullDirac s hx hb
  simp only [A.nabla_pairEquiv s hx, cliffordBlock, fromBlocks_mulVec, zero_mulVec, zero_add,
    add_zero] at e
  constructor
  · funext a
    have ha := congrFun e (Sum.inl a)
    simpa [Finset.sum_apply, neg_mulVec, Function.comp_def] using ha
  · funext a
    have ha := congrFun e (Sum.inr a)
    simpa [Finset.sum_apply, Function.comp_def] using ha

variable {A}

/-- An operator which is `c ∘ ∇` is this one. -/
theorem IsFullDiracOperator.eq_fullDirac
    {D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections}
    (h : A.IsFullDiracOperator D) : D = A.fullDirac := by
  refine LinearMap.ext fun s => A.pairEquiv.injective <| Subtype.ext <| funext fun x => ?_
  obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  have hx := S.mem_baseSet_at x
  obtain ⟨hp, hm⟩ := h s _ x hx _ _ (A.isSpinConnectionAt_spin hx) b hb
  obtain ⟨hp', hm'⟩ := A.isFullDiracOperator_fullDirac s _ x hx _ _ (A.isSpinConnectionAt_spin hx) b hb
  rw [← A.spinorBundle.coordIn_indexAt (A.pairEquiv (D s)).1,
    ← A.spinorBundle.coordIn_indexAt (A.pairEquiv (A.fullDirac s)).1, A.coordIn_pairEquiv,
    A.coordIn_pairEquiv]
  exact congrArg₂ Sum.elim (hp.trans hp'.symm) (hm.trans hm'.symm)

/-- **The connection has exactly one operator `c ∘ ∇`.** -/
theorem existsUnique_isFullDiracOperator (A : DeterminantConnection S) :
    ∃! D, A.IsFullDiracOperator D :=
  ⟨A.fullDirac, A.isFullDiracOperator_fullDirac, fun _ h => h.eq_fullDirac⟩

/-- **The Dirac operator on positive spinors is the restriction of `c ∘ ∇`.** -/
theorem IsFullDiracOperator.isDiracOperator_iff
    {D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections}
    (h : A.IsFullDiracOperator D) {Dp : S.plusSections →ₗ[ℂ] S.minusSections} :
    A.IsDiracOperator Dp ↔ ∀ ψ, D (ψ, 0) = (0, Dp ψ) := by
  have key : ∀ ψ, D (ψ, 0) = (0, A.diracPlus ψ) := fun ψ => by
    rw [h.eq_fullDirac]
    refine A.pairEquiv.symm_apply_eq.2 (Subtype.ext ?_)
    have e := congrArg (fun t => t.1.1) (A.diracPlusHalf_plusEquiv ψ)
    refine Eq.trans (congrArg (fun φ => (A.spinorBundle.diracOperator φ).1) ?_) (e.trans ?_)
    · exact Subtype.ext <| funext fun x => A.pairEquiv_apply (ψ, 0) x
    · exact funext fun x => (A.pairEquiv_apply (0, A.diracPlus ψ) x).symm
  refine ⟨fun hD ψ => by rw [hD.eq_diracPlus, key], fun hD => ?_⟩
  have : Dp = A.diracPlus := LinearMap.ext fun ψ =>
    congrArg Prod.snd ((hD ψ).symm.trans (key ψ))
  exact this ▸ A.isDiracOperator_diracPlus

/-- **The operator is symmetric for the `L²` product.** -/
theorem IsFullDiracOperator.integral_eq [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections}
    (h : A.IsFullDiracOperator D) (s t : S.plusSections × S.minusSections) :
    ∫ x, (star ((D s).1.1 x) ⬝ᵥ t.1.1 x + star ((D s).2.1 x) ⬝ᵥ t.2.1 x).re
        ∂Riemannian.volumeMeasure g =
      ∫ x, (star (s.1.1 x) ⬝ᵥ (D t).1.1 x + star (s.2.1 x) ⬝ᵥ (D t).2.1 x).re
        ∂Riemannian.volumeMeasure g := by
  obtain rfl := h.eq_fullDirac
  set B := A.spinorBundle
  have hp : ∀ (s t : S.plusSections × S.minusSections) (x : M),
      pairing (A.pairEquiv s).1 (A.pairEquiv t).1 x =
        (star (s.1.1 x) ⬝ᵥ t.1.1 x + star (s.2.1 x) ⬝ᵥ t.2.1 x).re := fun s t x => by
    rw [pairing, A.pairEquiv_apply, A.pairEquiv_apply]
    simp [PiLp.inner_apply, Complex.inner, dotProduct]
    ring
  have hD : ∀ s, A.pairEquiv (A.fullDirac s) = B.diracOperator (A.pairEquiv s) := fun s =>
    A.pairEquiv.apply_symm_apply _
  simp only [← hp, hD]
  let _ := (bundleCharts B).normedAddCommGroup (volume : Measure E4)
  let _ := (bundleCharts B).innerProductSpace (volume : Measure E4)
  have hS := isSectionSpace_bundleEmb B
  obtain ⟨a, ha⟩ := hS.exists_eq _ (A.pairEquiv s).2
  obtain ⟨b, hb⟩ := hS.exists_eq _ (A.pairEquiv t).2
  have hsym := (isDirac_diracEnd B (volume : Measure E4)).isSymmetric a b
  rw [hS.inner_eq, hS.inner_eq, hS.map_eq, hS.map_eq, ha, hb] at hsym
  exact hsym

/-- **The square of the operator is a generalised Laplacian**: its double commutator with a smooth
real function `u` is multiplication by `-2 |du|²`. -/
theorem IsFullDiracOperator.sq
    {D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections}
    (h : A.IsFullDiracOperator D) {u : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    {s s' s'' : S.plusSections × S.minusSections}
    (hs' : ∀ x, s'.1.1 x = u x • s.1.1 x ∧ s'.2.1 x = u x • s.2.1 x)
    (hs'' : ∀ x, s''.1.1 x = u x • s'.1.1 x ∧ s''.2.1 x = u x • s'.2.1 x) {x : M}
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ k l, g.inner x (f k) (f l) = if k = l then 1 else 0) :
    (D (D s'')).1.1 x - (2 * u x) • (D (D s')).1.1 x + u x ^ 2 • (D (D s)).1.1 x =
        (-2 * ∑ k, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x (f k)) ^ 2) • s.1.1 x ∧
      (D (D s'')).2.1 x - (2 * u x) • (D (D s')).2.1 x + u x ^ 2 • (D (D s)).2.1 x =
        (-2 * ∑ k, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x (f k)) ^ 2) • s.2.1 x := by
  obtain rfl := h.eq_fullDirac
  set B := A.spinorBundle
  have hD : ∀ s, A.pairEquiv (A.fullDirac (A.fullDirac s)) =
      (B.diracOperator ^ 2 : End ℂ B.sections) (A.pairEquiv s) := fun s => by
    simp only [fullDirac, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hm : ∀ {s s' : S.plusSections × S.minusSections},
      (∀ x, s'.1.1 x = u x • s.1.1 x ∧ s'.2.1 x = u x • s.2.1 x) →
        A.pairEquiv s' = B.mulFun hu (A.pairEquiv s) := fun {s s'} h =>
    Subtype.ext <| funext fun y => by
      show (A.pairEquiv s').1 y = u y • (A.pairEquiv s).1 y
      rw [A.pairEquiv_apply, A.pairEquiv_apply, (h y).1, (h y).2]
      funext r
      cases r <;> rfl
  have key := B.diracOperator_sq_mulFun hu (A.pairEquiv s) hf
  rw [← hm hs', ← hm hs'', ← hD, ← hD, ← hD] at key
  have key' : (A.pairEquiv (A.fullDirac (A.fullDirac s''))).1 x -
      (2 : ℝ) • u x • (A.pairEquiv (A.fullDirac (A.fullDirac s'))).1 x +
        u x • u x • (A.pairEquiv (A.fullDirac (A.fullDirac s))).1 x =
      (-2 * ∑ k, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x (f k)) ^ 2) • (A.pairEquiv s).1 x := key
  simp only [A.pairEquiv_apply] at key'
  constructor
  · funext a
    have := congrFun key' (Sum.inl a)
    simpa [pow_two, mul_assoc] using this
  · funext a
    have := congrFun key' (Sum.inr a)
    simpa [pow_two, mul_assoc] using this

end Manifold.SpincStructureFour.DeterminantConnection
