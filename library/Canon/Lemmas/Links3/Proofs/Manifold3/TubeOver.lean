/-
Tubes over a part of the base of a Seifert fibration and official fibred solid tori.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Projection

/-!
# Tubes over the base and fibred solid tori

`Manifold3.IsTubeOver Ψ k n φ j` says that the open solid torus `φ`, fibred in type `(k, n)`, is the
whole preimage of a part of the base of the projection `Ψ`.  The official notion is the closed one,
`Manifold3.SeifertFibration.FibredTube`.  When the fibres of a Seifert fibration of a 3-manifold
without boundary are the point inverses of `Ψ`, the open tubes are exactly those whose round closed
parts are official fibred solid tori of the same type.

## Main results

* `Published3.Links.SeifertFibred.exists_isTubeOver_iff_forall_fibredTube`: the agreement.
* `Published3.Links.SeifertFibred.exists_isTubeOver_openTube`: the open part of every official
  fibred solid torus is a tube over a part of the base.
-/

open Set Function Topology Metric

noncomputable section

namespace Published3.Links.SeifertFibred

open Manifold3

variable {M B : Type*} [TopologicalSpace M] {S : SeifertFibration M} {Ψ : M → B} {k : ℤ} {n : ℕ}
  {φ : ℂ × Circle → M}

/-- When the fibres are the point inverses of a projection, the tubes over a part of the base are
the open tubes of the fibration. -/
theorem exists_isTubeOver_iff_isTube (hS : S.fibres = Setoid.ker Ψ) :
    (∃ j, IsTubeOver Ψ k n φ j) ↔ S.IsTube k n φ := by
  refine ⟨fun ⟨j, h⟩ => h.isTube hS, fun h => ?_⟩
  have hrel : ∀ a x, Ψ (φ a) = Ψ x ↔ ∃ θ, x = φ (tubeAct k n θ a) := fun a x => by
    rw [← h.rel_iff, hS]
    rfl
  let s : ℂ → ℂ × Circle := surjInv (tubeProj_surjective (p := k) h.ne_zero)
  have hs : ∀ ζ, tubeProj k n (s ζ) = ζ := surjInv_eq _
  have hj : ∀ a, Ψ (φ a) = Ψ (φ (s (tubeProj k n a))) := fun a => by
    obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff h.isCoprime h.ne_zero).1 (hs (tubeProj k n a)).symm
    exact (hrel _ _).2 ⟨θ, congrArg φ hθ⟩
  refine ⟨fun ζ => Ψ (φ (s ζ)), h.isOpenEmbedding, h.isCoprime, h.ne_zero, fun ζ ξ hζ => ?_, hj,
    fun x ζ hx => ?_⟩
  · obtain ⟨θ, hθ⟩ := (hrel _ _).1 hζ
    rw [← hs ζ, ← hs ξ, h.isOpenEmbedding.injective hθ, tubeProj_tubeAct]
  · obtain ⟨θ, rfl⟩ := (hrel _ _).1 hx.symm
    exact mem_range_self _

section Boundaryless

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In a 3-manifold without boundary an open solid torus is a tube of the fibration exactly when
each of its round closed parts is an official fibred solid torus of the same type. -/
theorem isTube_iff_forall_fibredTube : S.IsTube k n φ ↔
    ∀ r : ℝ, 0 < r → ∃ V : S.FibredTube, V.p = k ∧ V.α = n ∧
      ∀ x, V.toFun x = φ ((r : ℂ) * x.1, x.2) := by
  have : T2Space M := S.isOrientableManifold.1
  refine ⟨fun h r hr => ⟨h.toFibredTube hr, rfl, rfl, fun _ => rfl⟩, fun h => ?_⟩
  -- the points of the disc of radius `r`, as points of the unit disc
  let u : ∀ r : ℝ, 0 < r → {a : ℂ × Circle | ‖a.1‖ < r} → closedBall (0 : ℂ) 1 × Circle :=
    fun r hr a => (⟨(r : ℂ)⁻¹ * a.1.1, by
      rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
      exact a.2.le⟩, a.1.2)
  have hu : ∀ (r : ℝ) (hr : 0 < r) (a : {a : ℂ × Circle | ‖a.1‖ < r}),
      φ ((r : ℂ) * (u r hr a).1, (u r hr a).2) = φ a := fun r hr a =>
    congrArg φ (Prod.ext (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne') a.1.1) rfl)
  have hmem : ∀ a : ℂ × Circle, a ∈ {b : ℂ × Circle | ‖b.1‖ < ‖a.1‖ + 1} := fun a =>
    lt_add_one ‖a.1‖
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun a => by
    have hr : 0 < ‖a.1‖ + 1 := by positivity
    obtain ⟨V, -, -, hV⟩ := h _ hr
    have hO : IsOpen {b : ℂ × Circle | ‖b.1‖ < ‖a.1‖ + 1} :=
      isOpen_lt continuous_fst.norm continuous_const
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds (hmem a))
    refine (V.isClosedEmbedding.continuous.comp (g := V.toFun) (f := u _ hr) ?_).congr
      fun b => (hV _).trans (hu _ hr b)
    fun_prop
  have hinj : Injective φ := fun a b hab => by
    have hr : 0 < max ‖a.1‖ ‖b.1‖ + 1 := by positivity
    obtain ⟨V, -, -, hV⟩ := h _ hr
    have ha : ‖a.1‖ < max ‖a.1‖ ‖b.1‖ + 1 := by linarith [le_max_left ‖a.1‖ ‖b.1‖]
    have hb : ‖b.1‖ < max ‖a.1‖ ‖b.1‖ + 1 := by linarith [le_max_right ‖a.1‖ ‖b.1‖]
    have e : u _ hr ⟨a, ha⟩ = u _ hr ⟨b, hb⟩ := V.isClosedEmbedding.injective (by
      rw [hV, hV, hu _ hr, hu _ hr]
      exact hab)
    have e₁ := congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) e
    have e₂ := congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => x.2) e
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')) e₁) e₂
  obtain ⟨V₁, hk, hn, -⟩ := h 1 one_pos
  refine ⟨isOpenEmbedding_of_injective hcont hinj, hk ▸ hn ▸ V₁.isCoprime, hn ▸ V₁.α_pos.ne',
    fun a x => ?_⟩
  have hr : 0 < ‖a.1‖ + 1 := by positivity
  obtain ⟨V, rfl, rfl, hV⟩ := h _ hr
  have ha : V.toFun (u _ hr ⟨a, hmem a⟩) = φ a := (hV _).trans (hu _ hr ⟨a, hmem a⟩)
  have hact : ∀ θ, V.toFun (solidTorusAct V.p V.α θ (u _ hr ⟨a, hmem a⟩)) =
      φ (tubeAct V.p V.α θ a) := fun θ => by
    rw [hV]
    refine congrArg φ (Prod.ext ?_ ?_)
    · rw [solidTorusAct_fst]
      simp only [u, tubeAct]
      rw [mul_left_comm, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    · simp [u, solidTorusAct_snd, tubeAct]
  rw [← ha]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
    obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
    exact ⟨θ, hact θ⟩
  · rintro ⟨θ, rfl⟩
    rw [← hact]
    exact (V.rel_toFun_iff _ _).2 ⟨θ, rfl⟩

/-- **Tubes over the base and official fibred solid tori.**  Let the fibres of a Seifert fibration
of a 3-manifold without boundary be the point inverses of `Ψ`.  An open solid torus `φ` is a tube of
type `(k, n)` over a part of the base exactly when each of its round closed parts is an official
fibred solid torus of type `(k, n)`. -/
theorem exists_isTubeOver_iff_forall_fibredTube (hS : S.fibres = Setoid.ker Ψ) :
    (∃ j, IsTubeOver Ψ k n φ j) ↔ ∀ r : ℝ, 0 < r → ∃ V : S.FibredTube, V.p = k ∧ V.α = n ∧
      ∀ x, V.toFun x = φ ((r : ℂ) * x.1, x.2) := by
  rw [exists_isTubeOver_iff_isTube hS, isTube_iff_forall_fibredTube]

/-- The open part of an official fibred solid torus is a tube over a part of the base. -/
theorem exists_isTubeOver_openTube (hS : S.fibres = Setoid.ker Ψ) (V : S.FibredTube) :
    ∃ j, IsTubeOver Ψ V.p V.α V.openTube j :=
  (exists_isTubeOver_iff_isTube hS).2 V.isTube_openTube

end Boundaryless

end Published3.Links.SeifertFibred
