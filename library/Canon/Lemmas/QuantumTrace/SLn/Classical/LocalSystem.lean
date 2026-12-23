/-
The snake monodromy of an ideal triangulation is the monodromy of a local system.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeSystem

/-!
# The local system of the Fock–Goncharov coordinates

The local system of the snake matrices as a path transport: its monodromy along every closed curve
is the product of the matrices of crossings and turns along any tight curve homotopic to it, up to
conjugation and, for even `n`, up to sign.

## Main statement

* `Surface.IdealTriangulation.exists_pathTransport_monodromy`: the local system.
-/

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
  {A : Type*} [CommRing A] {n : ℕ}

/-- **The monodromy is that of a local system.**  For every choice `x` of roots of the coordinates
the surface carries an `SLₙ` local system, given by its path transport `τ`, with this monodromy: for
every closed curve `α` the product of snake matrices along any tight curve homotopic to `α` is
conjugate to the holonomy of `τ` around `α`, for even `n` up to a sign. -/
theorem exists_pathTransport_monodromy [Fintype F] (x : lam.smallVertices n → Aˣ) :
    ∃ τ : PathTransport S (Matrix.SpecialLinearGroup (Fin n) A),
      ∀ (α β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)), α.Homotopic β →
        lam.IsTightLoop β l →
        ∃ (g : Matrix.SpecialLinearGroup (Fin n) A) (ε : ℤˣ), (Odd n → ε = 1) ∧
          lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) =
            ((ε : ℤ) : A) •
              ((g * τ.alongCurve (α.continuous.comp (AddCircle.continuous_mk' 1)) 0 1 * g⁻¹ :
                Matrix.SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
  obtain ⟨ρ, N, h⟩ := Skein.SnakePaths.exists_isSnakeSystem x
  refine ⟨.ofFunctor ρ, fun α β l hαβ hl => ?_⟩
  let p : Path (α 0) (α 0) :=
    { toFun := fun t => α ((t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := α.continuous.comp
        ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
      source' := by simp
      target' := congrArg α (AddCircle.coe_period 1) }
  obtain ⟨g, ε, ho, hm⟩ := h.exists_monodromy_eq hαβ hl p fun _ => rfl
  refine ⟨g, ε, ho, ?_⟩
  have hτ : (PathTransport.ofFunctor ρ).alongCurve
      (α.continuous.comp (AddCircle.continuous_mk' 1)) 0 1 =
        (FockGoncharov.classTransport ρ (.mk p))⁻¹ :=
    (PathTransport.ofFunctor ρ).toFun_congr _ p
      fun t => congrArg (fun r : ℝ => α r) (by simp [AffineMap.lineMap_apply])
  rwa [hτ]

end Surface.IdealTriangulation
