/-
Fillings of boundaries of small simplices and vanishing of three-cycles.
-/
import Canon.Lemmas.EilenbergMacLane.Faces
import Canon.Lemmas.SingularHomology.Bounded.Cochain

/-!
# Fillings of the boundaries of simplices

A space has fillings if every map of the boundary of the standard simplex of dimension one, two or
three extends to the simplex, and its three-cycles are invisible if every real cocycle of degree
three vanishes on them. Both properties pass to retracts. In a space with fillings, maps on the
faces of such a simplex that agree where faces meet are the faces of one simplex.

## Main definitions

* `SingularSubdivision.HasFillings`: the fillings.
* `SingularSubdivision.CocyclesVanish`: three-cocycles vanish on three-cycles.

## Main results

* `SingularSubdivision.HasFillings.of_retract`, `SingularSubdivision.CocyclesVanish.of_retract`.
* `SingularSubdivision.HasFillings.exists_cones`: coherent cones over simplices of dimension up
  to two.
-/

noncomputable section

open Finsupp Set

namespace SingularSubdivision

variable {E W : Type*} [TopologicalSpace E] [TopologicalSpace W]

/-- Every map of the boundary of the standard simplex of dimension one, two or three extends to
the simplex. -/
def HasFillings (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ k < 3, ∀ f : C({x : Splx (k + 1) | ∃ a, x.1 a = 0}, E),
    ∃ F : C(Splx (k + 1), E), ∀ x : {x : Splx (k + 1) | ∃ a, x.1 a = 0}, F x = f x

/-- Every real cocycle of degree three vanishes on the integral cycles of degree three. -/
def CocyclesVanish (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ f : C(Splx 3, E) → ℝ, (∀ σ, cobdry E 3 f σ = 0) →
    ∀ z : SChain E 3, sbdry E 2 z = 0 → linearCombination ℤ f z = 0

/-- Fillings pass to retracts. -/
theorem HasFillings.of_retract (h : HasFillings E) (i : C(W, E)) (r : C(E, W))
    (hri : ∀ x, r (i x) = x) : HasFillings W := fun k hk f => by
  obtain ⟨F, hF⟩ := h k hk (i.comp f)
  exact ⟨r.comp F, fun x => (congrArg r (hF x)).trans (hri _)⟩

/-- Invisibility of three-cycles passes to retracts. -/
theorem CocyclesVanish.of_retract (h : CocyclesVanish E) (i : C(W, E)) (r : C(E, W))
    (hri : ∀ x, r (i x) = x) : CocyclesVanish W := fun f hf z hz => by
  have hcob : ∀ σ, cobdry E 3 (fun τ => f (r.comp τ)) σ = 0 := fun σ => by
    refine Eq.trans ?_ (hf (r.comp σ))
    exact Finset.sum_congr rfl fun j _ => by rw [ContinuousMap.comp_assoc]
  have h0 := h _ hcob (push i 3 z) (by rw [← push_sbdry, hz, map_zero])
  rw [push, lmapDomain_apply, linearCombination_mapDomain] at h0
  refine Eq.trans ?_ h0
  congr 2
  funext τ
  exact congrArg f (ContinuousMap.ext fun t => (hri _).symm)

/-- A point as a simplex of dimension zero is the constant at its vertex. -/
theorem eq_const_vertex (σ : C(Splx 0, E)) :
    σ = ContinuousMap.const _ (σ (stdSimplex.vertex 0)) :=
  ContinuousMap.ext fun _ => congrArg σ (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- Two points span an edge in a space with fillings. -/
theorem HasFillings.exists_edge (h : HasFillings E) (φ : Fin 2 → C(Splx 0, E)) :
    ∃ F : C(Splx 1, E), ∀ i, F.comp (face 0 i) = φ i := by
  obtain ⟨f, hf⟩ := stdSimplex.exists_glue_faces φ fun i j y y' he => by
    obtain rfl := stdSimplex.eq_of_map_succAbove_eq_zero he
    exact congrArg (φ i) (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
  obtain ⟨F, hF⟩ := h 0 (by norm_num) f
  exact ⟨F, fun i => ContinuousMap.ext fun y => (hF _).trans (hf i y)⟩

/-- Faces that agree on the common faces are the faces of a simplex in a space with fillings. -/
theorem HasFillings.exists_simplex (h : HasFillings E) {k : ℕ} (hk : k + 1 < 3)
    (φ : Fin (k + 3) → C(Splx (k + 1), E))
    (hφ : ∀ (i j : Fin (k + 3)) (a b : Fin (k + 2)),
      i.succAbove ∘ a.succAbove = j.succAbove ∘ b.succAbove →
        (φ i).comp (face k a) = (φ j).comp (face k b)) :
    ∃ F : C(Splx (k + 2), E), ∀ i, F.comp (face (k + 1) i) = φ i := by
  obtain ⟨f, hf⟩ := stdSimplex.exists_glue_faces φ fun i j y y' he => by
    rcases eq_or_ne i j with rfl | hij
    · rw [stdSimplex.map_injective_of_injective Fin.succAbove_right_injective he]
    · obtain ⟨a, b, z, hfun, rfl, rfl⟩ := stdSimplex.exists_common_face hij he
      exact DFunLike.congr_fun (hφ i j a b hfun) z
  obtain ⟨F, hF⟩ := h (k + 1) hk f
  exact ⟨F, fun i => ContinuousMap.ext fun y => (hF _).trans (hf i y)⟩

/-- The faces prescribed for a cone, the base and the cones over its faces, agree where they
meet. -/
theorem cone_faces_agree {k : ℕ} (σ : C(Splx (k + 1), E))
    (c : C(Splx k, E) → C(Splx (k + 1), E)) (h0 : ∀ ρ, (c ρ).comp (face k 0) = ρ)
    (hs : ∀ (i j : Fin (k + 2)) (a b : Fin (k + 1)),
      i.succAbove ∘ a.succAbove = j.succAbove ∘ b.succAbove →
        (c (σ.comp (face k i))).comp (face k a.succ) = (c (σ.comp (face k j))).comp (face k b.succ))
    (i j : Fin (k + 3)) (a b : Fin (k + 2))
    (h : i.succAbove ∘ a.succAbove = j.succAbove ∘ b.succAbove) :
    ((Fin.cons σ fun l => c (σ.comp (face k l)) : Fin (k + 3) → C(Splx (k + 1), E)) i).comp
        (face k a) =
      ((Fin.cons σ fun l => c (σ.comp (face k l)) : Fin (k + 3) → C(Splx (k + 1), E)) j).comp
        (face k b) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      obtain rfl : a = b := Fin.succAbove_left_injective
        ((Fin.succAbove_right_injective (p := (0 : Fin (k + 3)))).comp_left h)
      rfl
    | succ j =>
      cases b using Fin.cases with
      | zero =>
        obtain rfl : a = j := Fin.succAbove_left_injective (funext fun l => by
          simpa using congrFun h l)
        simp [h0]
      | succ b => exact absurd (congrFun h 0) (by simp [Fin.succ_ne_zero])
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      cases a using Fin.cases with
      | zero =>
        obtain rfl : i = b := Fin.succAbove_left_injective (funext fun l => by
          simpa using congrFun h l)
        simp [h0]
      | succ a => exact absurd (congrFun h 0) (by simp [Fin.succ_ne_zero, eq_comm (a := (0 : Fin (k + 3)))])
    | succ j =>
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero =>
          obtain rfl : i = j := Fin.succAbove_left_injective (funext fun l => by
            simpa using congrFun h l)
          rfl
        | succ b => exact absurd (congrFun h 0) (by simp [Fin.succ_ne_zero])
      | succ a =>
        cases b using Fin.cases with
        | zero => exact absurd (congrFun h 0) (by simp [Fin.succ_ne_zero, eq_comm (a := (0 : Fin (k + 3)))])
        | succ b =>
          simpa using hs i j a b (funext fun l => by simpa using congrFun h l.succ)

/-- **Cones.** In a space with fillings there are cones over the simplices of dimension up to two,
with the simplex as zeroth face and the cones over its faces as the others. -/
theorem HasFillings.exists_cones (h : HasFillings E) :
    ∃ cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E),
      (∀ u σ, (cone 0 u σ).comp (face 0 0) = σ ∧
        (cone 0 u σ).comp (face 0 1) = ContinuousMap.const _ u) ∧
      ∀ k < 2, ∀ u σ, (cone (k + 1) u σ).comp (face (k + 1) 0) = σ ∧
        ∀ i : Fin (k + 2), (cone (k + 1) u σ).comp (face (k + 1) i.succ) =
          cone k u (σ.comp (face k i)) := by
  choose c₀ hc₀ using fun (u : E) (σ : C(Splx 0, E)) =>
    h.exists_edge ![σ, ContinuousMap.const _ u]
  choose c₁ hc₁ using fun (u : E) (σ : C(Splx 1, E)) =>
    h.exists_simplex (k := 0) (by norm_num) (Fin.cons σ fun l => c₀ u (σ.comp (face 0 l)))
      (cone_faces_agree σ (c₀ u) (fun ρ => hc₀ u ρ 0) fun i j a b _ => by
        obtain rfl : a = 0 := Fin.fin_one_eq_zero a
        obtain rfl : b = 0 := Fin.fin_one_eq_zero b
        exact (hc₀ u (σ.comp (face 0 i)) 1).trans (hc₀ u (σ.comp (face 0 j)) 1).symm)
  choose c₂ hc₂ using fun (u : E) (σ : C(Splx 2, E)) =>
    h.exists_simplex (k := 1) (by norm_num) (Fin.cons σ fun l => c₁ u (σ.comp (face 1 l)))
      (cone_faces_agree σ (c₁ u) (fun ρ => (hc₁ u ρ 0).trans (Fin.cons_zero _ _))
        fun i j a b hab => by
          rw [hc₁, hc₁, Fin.cons_succ, Fin.cons_succ, ContinuousMap.comp_assoc,
            ContinuousMap.comp_assoc]
          refine congrArg (fun g => c₀ u (σ.comp g)) (ContinuousMap.ext fun t => ?_)
          simp only [face, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
            stdSimplex.map_comp_apply, hab])
  let cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E) := fun k =>
    match k with
    | 0 => c₀
    | 1 => c₁
    | 2 => c₂
    | _ + 3 => fun u _ => ContinuousMap.const _ u
  refine ⟨cone, fun u σ => ⟨hc₀ u σ 0, hc₀ u σ 1⟩, fun k hk u σ => ?_⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact ⟨(hc₁ u σ 0).trans (Fin.cons_zero _ _), fun i => (hc₁ u σ _).trans (Fin.cons_succ _ _ i)⟩
  · exact ⟨(hc₂ u σ 0).trans (Fin.cons_zero _ _), fun i => (hc₂ u σ _).trans (Fin.cons_succ _ _ i)⟩

end SingularSubdivision
