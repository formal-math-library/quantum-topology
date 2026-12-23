/-
A parameter fixed by an equation does not change an orientation.
-/
import Canon.Lemmas.InstantonFloer.Framing

/-!
# The end of a family at a rigid solution

If the linear map `D` is bijective, a border with any vectors and as many equations, each reading
one of the new unknowns alone, is a framing of the orientation of the empty border.  So at an end
of the interval of the parameter where the solution is rigid, the family leaving it is oriented
by the increasing parameter, up to the sign of the solution.

* `FarTopology.InstantonClosed.isFraming_fixedUnknowns`: the border is a framing.
* `FarTopology.InstantonClosed.relSign_fixedUnknowns`: its orientation is that of the empty one.
-/

open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {E : Submodule ℝ U} {V : Submodule ℝ T} {Q₀ : Set (U → ℝ)}

/-- A border of level `(0, 0)` is a framing exactly of a bijective map. -/
theorem existsUnique_of_level_zero {b : Border U T} (hm : b.m = 0) (hn : b.n = 0)
    (hb : b.IsFraming D E V Q₀) {f : T} (hf : f ∈ V) : ∃! u, u ∈ E ∧ D u = f := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  change m = 0 at hm
  change n = 0 at hn
  subst hm hn
  obtain ⟨⟨u, p⟩, ⟨hu, he⟩, huniq⟩ := hb.2.2.2.2 f hf finZeroElim
  refine ⟨u, ⟨hu, by simpa [Border.extend] using congrArg Prod.fst he⟩, fun v ⟨hv, hDv⟩ => ?_⟩
  exact congrArg Prod.fst (huniq (v, p)
    ⟨hv, Prod.ext (by simpa [Border.extend] using hDv) (Subsingleton.elim _ _)⟩)

variable {k : ℕ} {ψ : Fin k → T}

/-- **The border of unknowns fixed by their equations is a framing.** -/
theorem isFraming_fixedUnknowns (hD : ∀ f ∈ V, ∃! u, u ∈ E ∧ D u = f)
    (hQ : (fun _ : U => (0 : ℝ)) ∈ Q₀) (hψ : ∀ j, ψ j ∈ V) :
    Border.IsFraming (⟨k, k, ψ, fun _ _ => 0, 1⟩ : Border U T) D E V Q₀ := by
  refine ⟨hψ, fun _ => hQ, fun _ _ _ _ => (add_zero _).symm,
    fun _ _ _ => (smul_zero _).symm, fun f hf y => ?_⟩
  obtain ⟨u, ⟨hu, hDu⟩, huniq⟩ :=
    hD (f - ∑ j, y j • ψ j) (sub_mem hf (V.sum_mem fun j _ => V.smul_mem _ (hψ j)))
  have hext : ∀ x : U × (Fin k → ℝ),
      Border.extend D ψ (fun (_ : U) (_ : Fin k) => (0 : ℝ)) 1 x =
        (D x.1 + ∑ j, x.2 j • ψ j, x.2) := fun x => by
    simp only [Border.extend, Matrix.one_mulVec]
    exact Prod.ext rfl (funext fun _ => zero_add _)
  refine ⟨(u, y), ⟨hu, ?_⟩, fun x ⟨hx, he⟩ => ?_⟩
  · exact (hext (u, y)).trans (by rw [hDu, sub_add_cancel])
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hext x).symm.trans he)
    have h2' : x.2 = y := h2
    subst h2'
    exact Prod.ext (huniq x.1 ⟨hx, eq_sub_of_add_eq h1⟩) rfl

/-- **It gives the orientation of the empty border.** -/
theorem relSign_fixedUnknowns (hD : ∀ f ∈ V, ∃! u, u ∈ E ∧ D u = f) (hD0 : D 0 = 0)
    (hQ : (fun _ : U => (0 : ℝ)) ∈ Q₀) (hψ : ∀ j, ψ j ∈ V) {b : Border U T}
    (hm : b.m = 0) (hn : b.n = 0) (hb : b.IsFraming D E V Q₀) :
    relSign D (E : Set U) V Q₀ ⟨k, k, ψ, fun _ _ => 0, 1⟩ b = 1 := by
  obtain ⟨m, n, φ, Q, N⟩ := b
  change m = 0 at hm
  change n = 0 at hn
  subst hm hn
  set f : Border U T := ⟨k, k, ψ, fun _ _ => 0, 1⟩
  set g : Border U T := ⟨0, 0, φ, Q, N⟩
  rw [relSign, if_pos ⟨isFraming_fixedUnknowns hD hQ hψ, hb, by
    show k + 0 = 0 + k
    rw [zero_add, add_zero]⟩]
  have e1 : f.padψ (f.m + g.m) = ψ := funext fun j => by
    simp only [Border.padψ]
    rw [dif_pos (show (j : ℕ) < f.m from j.isLt)]
    rfl
  have e2 : g.padψ (f.m + g.m) = fun _ : Fin k => (0 : T) := funext fun j => by
    simp only [Border.padψ]
    rw [dif_neg (show ¬(j : ℕ) < g.m from Nat.not_lt_zero _)]
  have e3 : f.padQ (f.n + g.m) = fun (_ : U) (_ : Fin k) => (0 : ℝ) :=
    funext fun u => funext fun j => by
      simp only [Border.padQ]
      rw [dif_pos (show (j : ℕ) < f.n from j.isLt)]
      rfl
  have e4 : g.padQ (f.n + g.m) = fun (_ : U) (_ : Fin k) => (0 : ℝ) :=
    funext fun u => funext fun j => by
      simp only [Border.padQ]
      rw [dif_neg (show ¬(j : ℕ) < g.n from Nat.not_lt_zero _)]
  have e5 : f.padM (f.m + g.m) (f.n + g.m) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp only [Border.padM, Matrix.of_apply]
    rw [dif_pos (show (i : ℕ) < f.n from i.isLt), dif_pos (show (j : ℕ) < f.m from j.isLt)]
    rfl
  have e6 : g.padM (f.m + g.m) (f.n + g.m) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp only [Border.padM, Matrix.of_apply]
    rw [dif_neg (show ¬(i : ℕ) < g.n from Nat.not_lt_zero _)]
    simp [g, Border.m, Border.n, Matrix.one_apply, Fin.ext_iff]
  rw [e1, e2, e3, e4, e5, e6]
  have hG : ∀ f' ∈ V, ∀ y : Fin k → ℝ, ∃! x : U × (Fin k → ℝ), x.1 ∈ (E : Set U) ∧
      Border.extend D (fun _ : Fin k => (0 : T)) (fun (_ : U) (_ : Fin k) => (0 : ℝ)) 1 x =
        (f', y) := (isFraming_fixedUnknowns hD hQ fun _ => V.zero_mem).2.2.2.2
  have hmat : Border.compMatrix D (E : Set U) ψ (fun _ : Fin k => (0 : T))
      (fun (_ : U) (_ : Fin k) => (0 : ℝ)) (fun (_ : U) (_ : Fin k) => (0 : ℝ)) 1 1 =
      Matrix.fromBlocks 1 1 0 1 := by
    ext l q
    rcases q with j | i
    · obtain ⟨u, ⟨hu, hDu⟩, -⟩ := hD (ψ j) (hψ j)
      have hs := Border.solve_eq (x := (u, (0 : Fin k → ℝ))) (hG (ψ j) (hψ j) 0)
        ⟨hu, by simp [Border.extend, hDu]; rfl⟩
      rcases l with j' | i' <;> simp [Border.compMatrix, hs, Matrix.one_apply]
    · have hs := Border.solve_eq (x := ((0 : U), Pi.single i (1 : ℝ)))
        (hG 0 V.zero_mem (Pi.single i 1)) ⟨E.zero_mem, by
          refine Prod.ext (by simp [Border.extend, hD0]) ?_
          simp only [Border.extend, Matrix.one_mulVec]
          exact funext fun _ => zero_add _⟩
      rcases l with j' | i' <;>
        simp [Border.compMatrix, hs, Matrix.one_apply, Pi.single_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]
  simp

end FarTopology.InstantonClosed

end
