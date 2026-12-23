import Canon.Lemmas.Links3.Proofs.Riemannian.SymbolLaplacian
import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra

/-!
# The space-time connection of a Ricci flow in coordinates

The proof of the Harnack inequality for the Ricci flow uses a connection on space-time, in the frame
of the coordinates `x` of space and the vector `t ∂_t`. This is the frame of the coordinates
`(x, log t)`, in which the connection is one with symbols on an open subset of `ℝⁿ⁺¹`. The Laplacian
in space of a four-tensor on space-time is the official rough Laplacian for this connection and the
inverse metric of space, which is degenerate in the direction of time.

## Main results

* `Published3.Links.SpaceTimeConnection.lapQuad_eq`: the Laplacian in space of a four-tensor.
* `Published3.Links.SpaceTimeConnection.isRealised`, `exists_isRealised`: the space-time connection
  of a Ricci flow in the coordinates `(x, log t)`.
-/

open Riemannian.Coord TensorCalc Function Set
open scoped Topology

namespace Published3.Links.SpaceTimeConnection

section Laplacian

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A] {N : ℕ}
  {C : LeviCivita ι A} {D : Derivation ℝ A A} {τ : A} {e : Option ι ≃ Fin N} {U : Set (Space N)}
  {φ : U → A →ₐ[ℝ] ℝ} {Γ' : Space N → Space N → Space N → Space N}
  {H' : Space N → Matrix (Fin N) (Fin N) ℝ}

/-- The order of the four slots of a curvature tensor. -/
def quadSlots : Fin 2 ⊕ Bool ≃ Fin 4 where
  toFun := Sum.elim ![0, 1] fun b => cond b 3 2
  invFun := ![.inl 0, .inl 1, .inr false, .inr true]
  left_inv := by decide
  right_inv := by decide

/-- **The Laplacian in space** of a four-tensor on space-time is the official rough Laplacian of the
tensor with the same components, when the connection on space-time is realised by the symbols `Γ'`
and the degenerate inverse metric by `H'`. -/
theorem lapQuad_eq
    (h : SymbolLaplacian.IsRealised (C.spaceTimeD D τ) (C.spaceTimeΓ τ) C.spaceG e U φ Γ' H')
    {T : Option ι → Option ι → Option ι → Option ι → A} {S : Riemannian.CovariantTensor N 4}
    (hS : ∀ (z : U) b c p q, φ z (T b c p q) = S ![e b, e c, e p, e q] z) (z : U)
    (b c p q : Option ι) :
    φ z (C.lapQuad D τ T b c p q) =
      Riemannian.roughLaplacian Γ' H' S ![e b, e c, e p, e q] z := by
  have hs (I : Fin 2 ⊕ Bool → Option ι) : SymbolLaplacian.slots e quadSlots I =
      ![e (I (.inl 0)), e (I (.inl 1)), e (I (.inr false)), e (I (.inr true))] :=
    funext fun s => by fin_cases s <;> rfl
  have := SymbolLaplacian.sum_cov_cov_eq h quadSlots (T := quadTensor T) (S := S)
    (fun z I => (hS z _ _ _ _).trans (by rw [hs])) z (quad b c p q)
  rw [hs] at this
  refine Eq.trans ?_ this
  simp only [LeviCivita.lapQuad, cov_cov_quadTensor, Fintype.sum_option, LeviCivita.spaceG,
    zero_mul, Finset.sum_const_zero, zero_add]

end Laplacian

section Flow

variable {n : ℕ}

/-- The position `x` of the coordinates `(x, log t)` of space-time. -/
noncomputable def position (n : ℕ) : Space (n + 1) →L[ℝ] Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.castSucc

/-- The time and the position with the coordinates `(x, log t)`. -/
noncomputable def eventAt (y : Space (n + 1)) : ℝ × Space n :=
  (Real.exp (y (Fin.last n)), position n y)

theorem hasFDerivAt_eventAt (y : Space (n + 1)) :
    HasFDerivAt eventAt ((Real.exp (y (Fin.last n)) •
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).prod (position n)) y :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).hasFDerivAt.exp).prodMk (position n).hasFDerivAt

/-- The indices of space-time: the coordinate of time is the last one. -/
abbrev index (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) := finSuccEquivLast.symm

variable (α : FlowData n)

/-- The coordinates `(x, log t)` of the interior points of the domain of a flow. -/
def coordinateDomain : Set (Space (n + 1)) := eventAt ⁻¹' interior α.dom

/-- The value of a function on the domain of a flow at the point with given coordinates. -/
noncomputable def value (y : coordinateDomain α) : smoothAlgebra α.dom →ₐ[ℝ] ℝ :=
  evalAt ⟨eventAt y, interior_subset y.2⟩

variable {α}

/-- The partial derivatives in the coordinates `(x, log t)`. -/
theorem fderiv_eq {f : smoothAlgebra α.dom} {F : Space (n + 1) → ℝ}
    (hF : ∀ y : coordinateDomain α, value α y f = F y) (y : coordinateDomain α)
    (v : Space (n + 1)) : fderiv ℝ F y v = fderivWithin ℝ (extendZero f.1) α.dom (eventAt y)
      (Real.exp (y.1 (Fin.last n)) * v (Fin.last n), position n v) := by
  have hV : IsOpen (coordinateDomain α) := isOpen_interior.preimage
    (continuous_iff_continuousAt.2 fun z => (hasFDerivAt_eventAt z).continuousAt)
  have hd : α.dom ∈ 𝓝 (eventAt y) := mem_interior_iff_mem_nhds.1 y.2
  have hf : HasFDerivAt (extendZero f.1) (fderivWithin ℝ (extendZero f.1) α.dom (eventAt y))
      (eventAt y) :=
    ((contDiffOn_extendZero f).differentiableOn (by simp) _
      (mem_of_mem_nhds hd)).hasFDerivWithinAt.hasFDerivAt hd
  have h : HasFDerivAt F _ (y : Space (n + 1)) :=
    (hf.comp _ (hasFDerivAt_eventAt (y : Space (n + 1)))).congr_of_eventuallyEq <| by
      filter_upwards [hV.mem_nhds y.2] with z hz
      rw [← hF ⟨z, hz⟩]
      exact (extendZero_of_mem f.1 (interior_subset hz)).symm
  rw [h.fderiv]
  rfl

/-- **The space-time connection of a Ricci flow.** In the coordinates `(x, log t)` the derivations
of space-time are the partial derivatives: the data of the flow are realised by every connection and
every matrix with the same components. -/
theorem isRealised {Γ' : Space (n + 1) → Space (n + 1) → Space (n + 1) → Space (n + 1)}
    {H' : Space (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΓ : ∀ (y : coordinateDomain α) i j l, value α y (α.leviCivita.spaceTimeΓ α.time i j l) =
      Γ' y (vec (index n i)) (vec (index n j)) (index n l))
    (hH : ∀ (y : coordinateDomain α) i j, value α y (α.leviCivita.spaceG i j) =
      H' y (index n i) (index n j)) :
    SymbolLaplacian.IsRealised (α.leviCivita.spaceTimeD α.timeDeriv α.time)
      (α.leviCivita.spaceTimeΓ α.time) α.leviCivita.spaceG (index n) (coordinateDomain α) (value α)
      Γ' H' where
  deriv f F hF i y := by
    rw [fderiv_eq hF]
    rcases i with _ | i
    · have h : (Real.exp (y.1 (Fin.last n)) * vec (index n none) (Fin.last n),
          position n (vec (index n none))) =
          Real.exp (y.1 (Fin.last n)) • ((1 : ℝ), (0 : Space n)) :=
        Prod.ext (by simp) (by ext j; simp [position])
      rw [h, map_smul]
      rfl
    · have h : (Real.exp (y.1 (Fin.last n)) * vec (index n (some i)) (Fin.last n),
          position n (vec (index n (some i)))) = ((0 : ℝ), vec i) :=
        Prod.ext (by simp) (by ext j; simp [position])
      rw [h]
      rfl
  symbols := hΓ
  inverse := hH

/-- Every Ricci flow realises its data on space-time. -/
theorem exists_isRealised (α : FlowData n) : ∃ Γ' H',
    SymbolLaplacian.IsRealised (α.leviCivita.spaceTimeD α.timeDeriv α.time)
      (α.leviCivita.spaceTimeΓ α.time) α.leviCivita.spaceG (index n) (coordinateDomain α) (value α)
      Γ' H' := by
  let c (i j l : Fin (n + 1)) : Space (n + 1) → ℝ := Function.extend Subtype.val (fun y =>
    value α y (α.leviCivita.spaceTimeΓ α.time ((index n).symm i) ((index n).symm j)
      ((index n).symm l))) 0
  let b (i j : Fin (n + 1)) : Space (n + 1) → ℝ := Function.extend Subtype.val (fun y =>
    value α y (α.leviCivita.spaceG ((index n).symm i) ((index n).symm j))) 0
  refine ⟨fun y u v => WithLp.toLp 2 fun l => ∑ i, ∑ j, u i * v j * c i j l y,
    fun y => .of fun i j => b i j y, isRealised (fun y i j l => ?_) fun y i j => ?_⟩
  · simp [c]
  · simp [b]

end Flow

end Published3.Links.SpaceTimeConnection
