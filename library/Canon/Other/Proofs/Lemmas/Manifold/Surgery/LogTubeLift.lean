import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTube
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts to logarithmic coordinates

The coordinates identify the punctured collar with the torus times a half line, so families of
loops in it lift, periodic up to one translation of the lattice.

## Main definitions

* `Canon.ShiftedTube.collar`.

## Main results

* `Canon.ShiftedTube.exists_lift`;
* `Canon.ShiftedTube.exists_eq_add_lattice`, `Canon.ShiftedTube.exists_translation`;
* `Canon.ShiftedTube.mem_collar_or_eq`, `Canon.ShiftedTube.isOpen_fullCollar`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

namespace ShiftedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (S : ShiftedTube M)

/-- The punctured collar. -/
def collar : Set M := S.logTube '' logDomain

theorem continuous_logTube : Continuous S.logTube :=
  continuous_iff_continuousAt.2 fun p =>
    (S.isLocalDiffeomorphAt_logTube p).contMDiffAt.continuousAt

/-- The collar with the graph of the curve. -/
def fullCollar : Set M := S.tube '' (S.shift '' {p | ‖p.2‖ < 1 / 4})

theorem isOpen_fullCollar : IsOpen S.fullCollar :=
  (IsLocalDiffeomorph.isLocalHomeomorph S.tube_localDiffeomorph).isOpenMap _
    (S.shift.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))

theorem tube_curve_mem_fullCollar (t : ℝ) : S.tube (t, S.curve t) ∈ S.fullCollar :=
  ⟨_, ⟨(t, 0), by simp, by simp [S.shift_apply, S.family_zero]⟩, rfl⟩

/-- A point of the collar with the graph is in the collar or on the graph. -/
theorem mem_collar_or_eq {q : M} (hq : q ∈ S.fullCollar) :
    q ∈ S.collar ∨ ∃ t, q = S.tube (t, S.curve t) := by
  obtain ⟨_, ⟨⟨t, v⟩, hv, rfl⟩, rfl⟩ := hq
  rcases eq_or_ne v 0 with rfl | hv0
  · exact .inr ⟨t, by simp [S.shift_apply, S.family_zero]⟩
  · refine .inl ⟨(t, Complex.arg v, Real.log ‖v‖), ?_, ?_⟩
    · change Real.exp _ < _
      rw [Real.exp_log (norm_pos_iff.2 hv0)]
      exact hv
    · simp [logTube, logPolar, Real.exp_log (norm_pos_iff.2 hv0)]

/-- Simply connected families in the collar lift to the coordinates. -/
theorem exists_lift {α : Type*} [TopologicalSpace α] [SimplyConnectedSpace α]
    [LocallyPathConnectedSpace α] {γ : α → M} (hγ : Continuous γ) (hmem : ∀ a, γ a ∈ S.collar) :
    ∃ Γ : α → ℝ × ℝ × ℝ, Continuous Γ ∧ ∀ a, Γ a ∈ logDomain ∧ S.logTube (Γ a) = γ a := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  choose sel hsel hsel' using fun a => hmem a
  let π₁ : ℝ → AddCircle (1 : ℝ) := fun x => (x : AddCircle (1 : ℝ))
  let π₂ : ℝ → AddCircle (2 * Real.pi) := fun x => (x : AddCircle (2 * Real.pi))
  let π : ℝ × ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (2 * Real.pi) × ℝ :=
    fun p => (π₁ p.1, π₂ p.2.1, p.2.2)
  have hπ : ∀ p q, p ∈ logDomain → q ∈ logDomain → S.logTube p = S.logTube q → π p = π q := by
    intro p q hp hq h
    obtain ⟨n, m, rfl⟩ := S.logTube_eq_imp hp hq h
    refine Prod.ext ?_ (Prod.ext ?_ (by simp [π]))
    · change π₁ p.1 = π₁ (p.1 + n)
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ⟨-n, ?_⟩)
      simp
    · change π₂ p.2.1 = π₂ (p.2.1 + 2 * Real.pi * m)
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ⟨-m, ?_⟩)
      simp [mul_comm]
  let g : α → AddCircle (1 : ℝ) × AddCircle (2 * Real.pi) × ℝ := fun a => π (sel a)
  have hg : Continuous g := continuous_def.2 fun U hU => by
    have hπc : Continuous π :=
      (continuous_quotient_mk'.comp continuous_fst).prodMk
        ((continuous_quotient_mk'.comp continuous_snd.fst).prodMk continuous_snd.snd)
    have ho : IsOpen (S.logTube '' (logDomain ∩ π ⁻¹' U)) :=
      (IsLocalDiffeomorph.isLocalHomeomorph S.isLocalDiffeomorphAt_logTube).isOpenMap _
        (isOpen_logDomain.inter (hU.preimage hπc))
    have e : g ⁻¹' U = γ ⁻¹' (S.logTube '' (logDomain ∩ π ⁻¹' U)) := by
      ext a
      refine ⟨fun ha => ⟨sel a, ⟨hsel a, ha⟩, hsel' a⟩, ?_⟩
      rintro ⟨p, ⟨hp, hpU⟩, hpa⟩
      change π (sel a) ∈ U
      rwa [hπ (sel a) p (hsel a) hp ((hsel' a).trans hpa.symm)]
    rw [e]
    exact ho.preimage hγ
  obtain ⟨x₁, hx₁, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨fun a => (g a).1, continuous_fst.comp hg⟩ a₀ (sel a₀).1 rfl
  obtain ⟨x₂, hx₂, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨fun a => (g a).2.1, continuous_fst.comp (continuous_snd.comp hg)⟩ a₀ (sel a₀).2.1 rfl
  refine ⟨fun a => (x₁ a, x₂ a, (g a).2.2), x₁.continuous.prodMk (x₂.continuous.prodMk
    (continuous_snd.comp (continuous_snd.comp hg))), fun a => ⟨hsel a, ?_⟩⟩
  have h1 : π₁ (x₁ a) = π₁ (sel a).1 := congrFun hx₁.2 a
  have h2 : π₂ (x₂ a) = π₂ (sel a).2.1 := congrFun hx₂.2 a
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h1
  obtain ⟨m, hm⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h2
  rw [← hsel' a, ← S.logTube_add_lattice (sel a) n m]
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ (by simp [g, π])))
  · change x₁ a = (sel a).1 + n
    simp at hn
    linarith
  · change x₂ a = (sel a).2.1 + 2 * Real.pi * m
    simp at hm
    linarith

/-- Two lifts over a connected space differ by one translation of the lattice. -/
theorem exists_eq_add_lattice {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    {Γ Γ' : α → ℝ × ℝ × ℝ} (hΓ : Continuous Γ) (hΓ' : Continuous Γ') (hD : ∀ a, Γ a ∈ logDomain)
    (hD' : ∀ a, Γ' a ∈ logDomain) (h : ∀ a, S.logTube (Γ a) = S.logTube (Γ' a)) :
    ∃ n m : ℤ, ∀ a, Γ' a = Γ a + ((n : ℝ), 2 * Real.pi * m, 0) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact ⟨0, 0, fun a => isEmptyElim a⟩
  obtain ⟨n, m, h0⟩ := S.logTube_eq_imp (hD a₀) (hD' a₀) (h a₀)
  refine ⟨n, m, fun a => ?_⟩
  have key : ∀ a, ∃ n' m' : ℤ, Γ' a = Γ a + ((n' : ℝ), 2 * Real.pi * m', 0) := fun a =>
    S.logTube_eq_imp (hD a) (hD' a) (h a)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (g₁ := fun a => (Γ' a).1) (g₂ := fun a => (Γ a).1 + n)
      hΓ'.fst (hΓ.fst.add continuous_const) (funext fun a => ?_) a₀ (by simp [h0])
    · simpa using congrFun h a
    · obtain ⟨n', m', e⟩ := key a
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ⟨n' - n, ?_⟩)
      simp [e]
  · have h := (AddCircle.isCoveringMap_coe (2 * Real.pi)).eq_of_comp_eq
      (g₁ := fun a => (Γ' a).2.1) (g₂ := fun a => (Γ a).2.1 + 2 * Real.pi * m)
      hΓ'.snd.fst (hΓ.snd.fst.add continuous_const) (funext fun a => ?_) a₀ (by simp [h0])
    · simpa using congrFun h a
    · obtain ⟨n', m', e⟩ := key a
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ⟨m' - m, ?_⟩)
      simp [e]
      ring
  · obtain ⟨n', m', e⟩ := key a
    simp [e]

/-- A lift of a family of loops is periodic up to one translation of the lattice. -/
theorem exists_translation {Γ : ℝ × ℝ → ℝ × ℝ × ℝ} (hΓ : Continuous Γ)
    (hD : ∀ a, Γ a ∈ logDomain) (hp : ∀ r t, S.logTube (Γ (r, t + 1)) = S.logTube (Γ (r, t))) :
    ∃ n m : ℤ, ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n : ℝ), 2 * Real.pi * m, 0) := by
  obtain ⟨n, m, h⟩ := S.exists_eq_add_lattice hΓ
    (Γ' := fun a => Γ (a.1, a.2 + 1)) (hΓ.comp (by fun_prop)) hD (fun a => hD _)
    fun a => (hp a.1 a.2).symm
  exact ⟨n, m, fun r t => h (r, t)⟩

end ShiftedTube

end Canon

end
