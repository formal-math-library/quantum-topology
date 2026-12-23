import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Links3.Proofs.Riemannian.SpaceTimeFlow
import Canon.Published3.Riemannian.SpaceTime

/-!
# The symbols of the space-time connection

The proof of the Harnack inequality computes with the symbols of a connection on space-time, in the
frame of the coordinates of space and the vector `t ∂_t`, and with the gauge of the derivative in
time. Both are given by Levi-Civita data of the metrics of a Ricci flow `g`. The symbols are those
of the official space-time connection for `μ = 1 / 2` and the metrics `e^{-s} g(e^s)`, with the time
`s = log t`. The gauge consists of the symbols for `μ = 0` and the metrics `g` in the direction of
the time.

## Main results

* `Published3.Links.SpaceTimeSymbols.spaceTimeΓ_eq`, `evalAt_spaceTimeΓ`: the symbols.
* `Published3.Links.SpaceTimeSymbols.timeGauge_eq`, `evalAt_timeGauge`: the gauge.
-/

open Riemannian Riemannian.Coord TensorCalc
open Published3.Riemannian (spacePart spaceTimeConnection)

namespace Published3.Links.SpaceTimeSymbols

open LeviCivitaData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}

/-- The coordinates of space-time: the time is the coordinate `0`. -/
abbrev index (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm

/-- The data of a multiple of a metric. -/
noncomputable def scale (C : LeviCivita (Fin n) A) {c : ℝ} (hc : c ≠ 0) : LeviCivita (Fin n) A :=
  { C with
    g := fun a b => c • C.g a b
    G := fun a b => c⁻¹ • C.G a b
    g_symm := fun a b => by rw [C.g_symm]
    g_mul_G := fun a b => by simpa [smul_smul, hc] using C.g_mul_G a b
    compat := fun i a b => by simp [C.compat, Finset.smul_sum, smul_add] }

/-- The data of a multiple of a metric are realised by it. -/
theorem isRealised_scale (h : IsRealised C m U φ) {c : ℝ} (hc : 0 < c) :
    IsRealised (scale C hc.ne') (fun y => c • m y) U φ where
  isMetricOn := ⟨h.isMetricOn.isOpen, h.isMetricOn.contDiffOn.const_smul c,
    fun y u v => congrArg (c * ·) (h.isMetricOn.symm y u v),
    fun y hy u hu => mul_pos hc (h.isMetricOn.pos y hy u hu)⟩
  metric y a b := (map_smul (φ y) c _).trans (congrArg (c * ·) (h.metric y a b))
  deriv := h.deriv

/-- The Ricci tensor with one index raised of a multiple of a metric. -/
theorem ricUp_scale {c : ℝ} (hc : c ≠ 0) (i l : Fin n) :
    (scale C hc).ricUp i l = c⁻¹ • C.ricUp i l := by
  have h (j k : Fin n) : (scale C hc).ric j k = C.ric j k := rfl
  simp only [LeviCivita.ricUp, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_mul_assoc _ _ _

/-- The gradient of the scalar curvature of a multiple of a metric. -/
theorem gradScalar_scale {c : ℝ} (hc : c ≠ 0) (l : Fin n) :
    (scale C hc).gradScalar l = c⁻¹ • c⁻¹ • C.gradScalar l := by
  have h (j k : Fin n) : (scale C hc).ric j k = C.ric j k := rfl
  have h1 : (scale C hc).scalar = c⁻¹ • C.scalar := by
    simp only [LeviCivita.scalar, h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_mul_assoc _ _ _
  simp only [LeviCivita.gradScalar, h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => (smul_mul_assoc _ _ _).trans (congrArg (c⁻¹ • ·) ?_)
  exact (congrArg (C.G a l * ·) ((C.d a).map_smul _ _)).trans (mul_smul_comm _ _ _)

/-- The Christoffel symbols vanish if the first vector is zero. -/
theorem christoffel_zero_left (y v : Space n) : christoffel m y 0 v = 0 := by
  rw [← christoffelCLM_apply, map_zero, zero_apply]

/-- The Christoffel symbols vanish if the second vector is zero. -/
theorem christoffel_zero_right (y v : Space n) : christoffel m y v 0 = 0 := by
  rw [← christoffelCLM_apply, map_zero]

/-- The Ricci endomorphism of the zero vector. -/
theorem ricciEndomorphism_zero (y : Space n) :
    Published3.Riemannian.ricciEndomorphism m y 0 = 0 := by
  simp [Published3.Riemannian.ricciEndomorphism, ricci, curvature, christoffel_zero_left,
    christoffel_zero_right]

/-- The direction of the time has no part in space. -/
theorem spacePart_vec_zero : spacePart (vec (0 : Fin (n + 1))) = 0 := by
  ext j
  simp [spacePart, Fin.tail]

/-- The directions of space. -/
theorem spacePart_vec_succ (i : Fin n) : spacePart (vec i.succ) = vec i := by
  ext j
  simp [spacePart, Fin.tail, Pi.single_apply]

variable {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {z : Space (n + 1)}

/-- The symbols of the space-time connection in terms of the data of the metric at its time. -/
theorem spaceTimeConnection_index (h : IsRealised C (g (z 0)) U φ) (hz : spacePart z ∈ U) (μ : ℝ)
    (a b c : Option (Fin n)) :
    spaceTimeConnection μ g z (vec (index n a)) (vec (index n b)) (index n c) =
      φ ⟨spacePart z, hz⟩ (match a, b, c with
        | some i, some j, some l => C.Γ i j l
        | none, some i, some l | some i, none, some l =>
          -C.ricUp i l - if i = l then algebraMap ℝ A μ else 0
        | none, none, some l => -(algebraMap ℝ A (1 / 2) * C.gradScalar l)
        | none, none, none => -algebraMap ℝ A μ
        | some _, _, none | none, some _, none => 0) := by
  have h1 := ricUp_eq h ⟨spacePart z, hz⟩
  have h2 := gradScalar_eq h ⟨spacePart z, hz⟩
  have h3 := eval_Γ h ⟨spacePart z, hz⟩
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [spaceTimeConnection, spacePart_vec_zero, spacePart_vec_succ, christoffel_zero_left,
      christoffel_zero_right, ricciEndomorphism_zero, h1, h2, h3, gamma, apply_ite (φ _),
      Pi.single_apply, eq_comm, sub_eq_add_neg, add_comm]

/-- **The symbols of space-time.** The symbols that the proofs attach to a metric `m` and a time `t`
are those of the official connection for `μ = 1 / 2` and a family with the metric `m / t`. -/
theorem spaceTimeΓ_eq (h : IsRealised C m U φ) (hz : spacePart z ∈ U) {τ : A} {t : ℝ} (ht : 0 < t)
    (hτ : φ ⟨spacePart z, hz⟩ τ = t) (hg : g (z 0) = fun y => t⁻¹ • m y) (a b c : Option (Fin n)) :
    φ ⟨spacePart z, hz⟩ (C.spaceTimeΓ τ a b c) =
      spaceTimeConnection (1 / 2) g z (vec (index n a)) (vec (index n b)) (index n c) := by
  have h' : IsRealised (scale C (inv_pos.2 ht).ne') (g (z 0)) U φ :=
    hg ▸ isRealised_scale h (inv_pos.2 ht)
  have hΓ : (scale C (inv_pos.2 ht).ne').Γ = C.Γ := rfl
  rw [spaceTimeConnection_index h' hz]
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [LeviCivita.spaceTimeΓ, ricUp_scale, gradScalar_scale, hΓ, hτ]
  exact .inl (by ring)

/-- **The gauge of the derivative in time** consists of the symbols of the official connection for
`μ = 0` in the direction of the time, with the vector `t ∂_t` in place of `∂_t`. -/
theorem timeGauge_eq (h : IsRealised C (g (z 0)) U φ) (hz : spacePart z ∈ U) (τ : A)
    (a c : Option (Fin n)) :
    φ ⟨spacePart z, hz⟩ (C.timeGauge τ a c) = a.elim (φ ⟨spacePart z, hz⟩ τ) (fun _ => 1) *
      spaceTimeConnection 0 g z (vec (index n a)) (vec 0) (index n c) := by
  have h1 := spaceTimeConnection_index h hz 0 a none c
  rw [finSuccEquiv_symm_none] at h1
  rw [h1]
  rcases a with _ | a <;> rcases c with _ | c <;> simp [LeviCivita.timeGauge]
  ring

/-- The symbols of a Ricci flow, in the coordinates `(log t, x)`. -/
theorem evalAt_spaceTimeΓ (α : FlowData n) (z : SymbolLaplacian.flowDomain α)
    (a b c : Option (Fin n)) :
    evalAt (SymbolLaplacian.flowPoint α z) (α.leviCivita.spaceTimeΓ α.time a b c) =
      spaceTimeConnection (1 / 2) (fun s y => Real.exp (-s) • α.G (Real.exp s) y) z
        (vec (index n a)) (vec (index n b)) (index n c) :=
  spaceTimeΓ_eq (isRealised_flow α (interior_subset z.2.1)) z.2.2 (Real.exp_pos _) rfl
    (funext fun y => by rw [Real.exp_neg]; rfl) a b c

/-- The gauge of a Ricci flow, in the coordinates `(t, x)`. -/
theorem evalAt_timeGauge (α : FlowData n) (ht : z 0 ∈ α.I) (hz : spacePart z ∈ α.U)
    (a c : Option (Fin n)) :
    evalAt (⟨(z 0, spacePart z), ht, hz⟩ : α.dom) (α.leviCivita.timeGauge α.time a c) =
      a.elim (z 0) (fun _ => 1) *
        spaceTimeConnection 0 α.G z (vec (index n a)) (vec 0) (index n c) :=
  timeGauge_eq (isRealised_flow α ht) hz _ a c

end Published3.Links.SpaceTimeSymbols
