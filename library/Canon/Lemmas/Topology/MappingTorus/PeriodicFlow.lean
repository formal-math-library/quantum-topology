/-
The closed orbits of the translation flow of the mapping torus of a periodic homeomorphism.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Flow

/-!
# Mapping tori of periodic homeomorphisms

Let `q : X × ℝ → M` present `M` as the mapping torus of a homeomorphism `φ` with `φ ^ k = 1`,
`k ≠ 0`. The translation flow of `M` is then periodic of period `k`, and its closed orbits are
loops that are central in the fundamental group and not null-homotopic: the orbit through a
point is carried by the flow along any other loop, and it winds `k` times around the base
circle.

* `MappingTorusB.IsPresentation.flow_natCast_of_pow_eq_one`: the time `k` map is the identity.
* `MappingTorusB.IsPresentation.orbitLoop`: the closed orbit through a point, as a loop.
* `MappingTorusB.IsPresentation.orbitLoop_trans_homotopic`: it commutes with every loop.
* `MappingTorusB.IsPresentation.not_homotopic_orbitLoop_refl`: it is not null-homotopic.
* `MappingTorusB.IsPresentation.exists_ne_one_forall_mul_comm`: the fundamental group of the
  mapping torus of a periodic homeomorphism has a nontrivial centre.
-/

open unitInterval Real

namespace MappingTorusB

namespace IsPresentation

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- If `φ ^ k = 1`, the time `k` map of the translation flow of the mapping torus of `φ` is the
identity. -/
theorem flow_natCast_of_pow_eq_one (h : IsPresentation φ q) {k : ℕ} (hφ : φ ^ k = 1) (m : M) :
    h.flow k m = m := by
  obtain ⟨a, rfl⟩ := h.surjective m
  rw [h.flow_apply]
  have h1 := h.apply_shift (k : ℤ) a
  rw [shift_apply, zpow_natCast, hφ] at h1
  simpa using h1

/-- The closed orbit of the translation flow through the point `m` of the mapping torus of a
homeomorphism `φ` with `φ ^ k = 1`, as a loop at `m`: the path `s ↦ flow (k s) m`. -/
noncomputable def orbitLoop (h : IsPresentation φ q) {k : ℕ} (hφ : φ ^ k = 1) (m : M) :
    Path m m where
  toFun s := h.flow (k * s) m
  continuous_toFun :=
    h.continuous_flow.comp (by fun_prop : Continuous fun s : I => ((k : ℝ) * s, m))
  source' := by simp [h.flow_zero]
  target' := by simp [h.flow_natCast_of_pow_eq_one hφ]

/-- The closed orbit of the translation flow through a point commutes, up to homotopy, with
every loop at that point: the flow carries the orbit along the loop. -/
theorem orbitLoop_trans_homotopic (h : IsPresentation φ q) {k : ℕ} (hφ : φ ^ k = 1) {m : M}
    (b : Path m m) :
    ((h.orbitLoop hφ m).trans b).Homotopic (b.trans (h.orbitLoop hφ m)) := by
  have := Path.simplyConnectedSpace_unitSquare
  let F : C(I × I, M) := ⟨fun st => h.flow (k * st.1) (b st.2),
    h.continuous_flow.comp (by fun_prop : Continuous fun st : I × I => ((k : ℝ) * st.1, b st.2))⟩
  let p1 : Path ((0 : I), (0 : I)) (1, 1) :=
    (Path.unitPath.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.unitPath)
  let p2 : Path ((0 : I), (0 : I)) (1, 1) :=
    ((Path.refl 0).prod Path.unitPath).trans (Path.unitPath.prod (Path.refl 1))
  have hh : p1.Homotopic p2 := SimplyConnectedSpace.paths_homotopic p1 p2
  have e0 : m = F (0, 0) := by simp [F, h.flow_zero]
  have e1 : m = F (1, 1) := by simp [F, h.flow_natCast_of_pow_eq_one hφ]
  have h' := (hh.map F).pathCast e0 e1
  have ha : (h.orbitLoop hφ m).trans b = (p1.map F.continuous).cast e0 e1 := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p1, Path.trans_apply]
    split_ifs with ht
    · simp [F, Path.unitPath, orbitLoop]
    · simp [F, Path.unitPath, h.flow_natCast_of_pow_eq_one hφ]
  have hb : b.trans (h.orbitLoop hφ m) = (p2.map F.continuous).cast e0 e1 := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p2, Path.trans_apply]
    split_ifs with ht
    · simp [F, Path.unitPath, h.flow_zero]
    · simp [F, Path.unitPath, orbitLoop]
  rw [ha, hb]
  exact h'

/-- For `k ≠ 0` the closed orbit of the translation flow is not null-homotopic: its image in the
base circle winds `k` times around it. -/
theorem not_homotopic_orbitLoop_refl (h : IsPresentation φ q) {k : ℕ} (hk : k ≠ 0)
    (hφ : φ ^ k = 1) (m : M) : ¬ (h.orbitLoop hφ m).Homotopic (Path.refl m) := by
  intro hh
  have hp : ∀ a : X × ℝ, h.desc (fun a : X × ℝ => Circle.exp (2 * π * a.2)) (q a) =
      Circle.exp (2 * π * a.2) := fun a => by
    refine h.desc_apply (fun n a => ?_) a
    rw [shift_apply_snd, mul_add, Circle.exp_add, mul_comm (2 * π) (n : ℝ),
      Circle.exp_int_mul_two_pi, mul_one]
  have hpc : Continuous (h.desc fun a : X × ℝ => Circle.exp (2 * π * a.2)) :=
    h.continuous_circle hp
  obtain ⟨a, rfl⟩ := h.surjective m
  have h1 := hh.map (⟨_, hpc⟩ : C(M, Circle))
  have h2 := (Circle.fundamentalGroupEquiv_apply_eq_iff ((h.orbitLoop hφ (q a)).map hpc)
    ⟨fun t : I => 2 * π * (a.2 + k * t), by fun_prop⟩ (fun t => ?_) k).2 ?_
  · have h3 := (Circle.fundamentalGroupEquiv_apply_eq_iff ((Path.refl (q a)).map hpc)
      ⟨fun _ : I => 2 * π * a.2, by fun_prop⟩ (fun t => ?_) 0).2 (by simp)
    · have h4 : Path.Homotopic.Quotient.mk ((h.orbitLoop hφ (q a)).map hpc) =
          Path.Homotopic.Quotient.mk ((Path.refl (q a)).map hpc) :=
        Path.Homotopic.Quotient.eq.2 h1
      rw [h4, h3] at h2
      have h5 : (0 : ℤ) = k := Multiplicative.ofAdd.injective h2
      exact hk (by exact_mod_cast h5.symm)
    · simp [hp]
  · simp only [Path.map_coe, Function.comp_apply, orbitLoop, Path.coe_mk_mk]
    rw [h.flow_apply, hp]
    simp
  · simp
    ring

/-- The fundamental group of the mapping torus of a periodic homeomorphism has a nontrivial
centre, at every base point: the class of the closed orbit of the translation flow is central and
is not the identity. -/
theorem exists_ne_one_forall_mul_comm (h : IsPresentation φ q) {k : ℕ} (hk : k ≠ 0)
    (hφ : φ ^ k = 1) (m : M) :
    ∃ z : FundamentalGroup M m, z ≠ 1 ∧ ∀ g, g * z = z * g := by
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (h.orbitLoop hφ m)),
    fun h1 => ?_, fun g => ?_⟩
  · exact h.not_homotopic_orbitLoop_refl hk hφ m (Path.Homotopic.Quotient.eq.1 h1)
  · induction g using Path.Homotopic.Quotient.ind with | _ b
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact h.orbitLoop_trans_homotopic hφ b

end IsPresentation

end MappingTorusB
