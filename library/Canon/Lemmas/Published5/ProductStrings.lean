import Canon.Lemmas.Published5.LeftAction
import Canon.Published5.OpenStringProduct

/-!
# Products of open strings and the actions of the string algebras
-/

open Filter
open scoped Matrix

noncomputable section

namespace Published5

theorem conjTranspose_amplify_submatrix_mul {V W I : Type} {P Q R : V → Type} {E : V → W → Type}
    [DecidableEq V] [Fintype V] [∀ v w, DecidableEq (E v w)] [∀ v w, Fintype (E v w)]
    [∀ v, Fintype (P v)] [Fintype I] (x : ∀ v, Matrix (P v) (Q v) ℂ) (y : ∀ v, Matrix (P v) (R v) ℂ)
    (w : W) (e : I ≃ Prolong P E w) :
    ((amplify E x w).submatrix e id)ᴴ * (amplify E y w).submatrix e id =
      amplify E (fun v => (x v)ᴴ * y v) w := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    amplify_conjTranspose, amplify_mul]

theorem amplify_amplify_mul_submatrix {V W X : Type} {P Q : V → Type} {R : W → Type}
    {E : V → W → Type} {F : W → X → Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    [∀ v w, DecidableEq (E v w)] [∀ v w, Fintype (E v w)] [∀ w x, DecidableEq (F w x)]
    [∀ w x, Fintype (F w x)] [∀ v, Fintype (Q v)] (a : ∀ v, Matrix (P v) (Q v) ℂ)
    (x : ∀ w, Matrix (Prolong Q E w) (R w) ℂ) (u : X) :
    (amplify F (fun w => amplify E a w * x w) u).submatrix prolongAssoc.symm id =
      amplify (fun v => Prolong (E v) F) a u * (amplify F x u).submatrix prolongAssoc.symm id := by
  rw [amplify_mul, amplify_amplify, ← Matrix.submatrix_mul_equiv _ _ _ prolongAssoc.symm,
    Matrix.submatrix_submatrix]
  rfl

theorem sum_amplify_submatrix_mul_conjTranspose {V W I ι : Type} [Fintype ι] {P Q : V → Type}
    {E : V → W → Type} [DecidableEq V] [Fintype V] [∀ v w, DecidableEq (E v w)]
    [∀ v w, Fintype (E v w)] [∀ v, DecidableEq (P v)] [∀ v, Fintype (Q v)] [DecidableEq I]
    {x : ι → ∀ v, Matrix (P v) (Q v) ℂ} (h : ∀ v, ∑ j, x j v * (x j v)ᴴ = 1) (w : W)
    (e : I ≃ Prolong P E w) :
    ∑ j, (amplify E (x j) w).submatrix e id * ((amplify E (x j) w).submatrix e id)ᴴ = 1 := by
  have h1 : (∑ j, fun v => x j v * (x j v)ᴴ) = fun v => (1 : Matrix (P v) (P v) ℂ) :=
    funext fun v => (Finset.sum_apply v _ _).trans (h v)
  have h2 : ∀ j, (amplify E (x j) w).submatrix e id * ((amplify E (x j) w).submatrix e id)ᴴ =
      (amplify E (fun v => x j v * (x j v)ᴴ) w).submatrix e e := fun j => by
    rw [amplify_mul, ← amplify_conjTranspose]
    rfl
  have h3 := congrArg (fun A => A.submatrix e e) ((amplify_sum Finset.univ
    (fun j v => x j v * (x j v)ᴴ) w).symm.trans ((congrArg (amplify E · w) h1).trans
    (amplify_one w)))
  refine (Finset.sum_congr rfl fun j _ => h2 j).trans (Eq.trans ?_ (h3.trans
    (Matrix.submatrix_one_equiv e)))
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

namespace Connection

open PointedGraph PathSystem

variable {K L M : PointedGraph} {α : Connection K L} (β : Connection L M)

theorem comp_dagger_mulOpen (x y : L.paths.intertwiners α.paths) :
    comp (dagger (mulOpen β x)) (mulOpen β y) = β.leftMul (comp (dagger x) y) :=
  Subtype.ext <| funext fun n => funext fun u =>
    conjTranspose_amplify_submatrix_mul (x.1 n) (y.1 n) u prolongAssoc.symm

theorem mulOpen_leftMul (a : K.Strings) (x : L.paths.intertwiners α.paths) :
    mulOpen β (comp (α.leftMul a) x) = comp ((α.prod β).leftMul a) (mulOpen β x) :=
  Subtype.ext <| funext fun n => funext fun u => amplify_amplify_mul_submatrix (a.1 n) (x.1 n) u

theorem sum_mulOpen_mul_conjTranspose {ι : Type} [Fintype ι] {x : ι → L.paths.intertwiners α.paths}
    (h : ∀ᶠ n in atTop, ∀ w, ∑ j, (x j).1 n w * ((x j).1 n w)ᴴ = 1) :
    ∀ᶠ n in atTop, ∀ u, ∑ j, (mulOpen β (x j)).1 n u * ((mulOpen β (x j)).1 n u)ᴴ = 1 :=
  h.mono fun _ hn u => sum_amplify_submatrix_mul_conjTranspose hn u prolongAssoc.symm

/-- Unitary matrices between the paths of two systems give a unitary map. -/
def unitary {R R' : PathSystem K} (T : R.intertwiners R') (h : comp (dagger T) T = PathSystem.id R)
    (h' : comp T (dagger T) = PathSystem.id R') : R.Space ≃ₗᵢ[ℂ] R'.Space :=
  .ofSurjective ⟨(toCLM T).toLinearMap, fun v => (toCLM T).norm_map_iff_adjoint_comp_self.2
    (by rw [adjoint_toCLM_comp_toCLM, h, toCLM_id]) v⟩ fun v => ⟨toCLM (dagger T) v, by
      show toCLM T (toCLM (dagger T) v) = v
      rw [← ContinuousLinearMap.comp_apply, ← toCLM_comp, h', toCLM_id]
      rfl⟩

theorem comp_unitOpen (a : K.Strings) :
    comp (unitOpen K) a = comp ((one K).leftMul a) (unitOpen K) :=
  Subtype.ext <| funext fun n => funext fun w =>
    (one_submatrix_mul_eq (prolongRefl (K.Path n) w) (a.1 n w)).trans
      (congrArg (fun A : Matrix ((one K).paths.path n w) ((one K).paths.path n w) ℂ =>
        A * (unitOpen K).1 n w) (amplify_refl (a.1 n) w).symm)

theorem comp_dagger_unitOpen : comp (dagger (unitOpen K)) (unitOpen K) = PathSystem.id K.paths :=
  Subtype.ext <| funext fun n => funext fun w =>
    conjTranspose_one_submatrix_mul (prolongRefl (K.Path n) w) (Equiv.refl _)

theorem vector_unitOpen_ne_zero : vector (unitOpen K) ≠ 0 := fun h => by
  obtain ⟨n, h1⟩ := (inner_vector (unitOpen K) (unitOpen K)).exists
  have h2 : (fun w => ((unitOpen K).1 n w)ᴴ * (unitOpen K).1 n w) = fun w => 1 :=
    congrArg (fun T => T.1 n) (comp_dagger_unitOpen (K := K))
  rw [h, h2, PointedGraph.stringTrace_one, inner_zero_left] at h1
  exact zero_ne_one h1

theorem vector_mulOpen_unitOpen_ne_zero :
    vector (comp (mulOpen (one K) (unitOpen K)) (unitOpen K)) ≠ 0 := fun h => by
  have h1 : comp (dagger (mulOpen (one K) (unitOpen K))) (mulOpen (one K) (unitOpen K)) =
      PathSystem.id (one K).paths := by
    rw [comp_dagger_mulOpen, comp_dagger_unitOpen]
    exact Subtype.ext (funext fun n => funext fun w => amplify_one w)
  have h2 := congrArg (toCLM · (vector (unitOpen K))) h1
  rw [toCLM_comp, ContinuousLinearMap.comp_apply, toCLM_vector, h, map_zero, toCLM_id] at h2
  exact vector_unitOpen_ne_zero h2.symm

theorem comp_unitOpen_dagger :
    comp (unitOpen K) (dagger (unitOpen K)) = PathSystem.id (one K).paths :=
  Subtype.ext <| funext fun n => funext fun w =>
    one_submatrix_mul_conjTranspose (prolongRefl (K.Path n) w) (Equiv.refl _)

end Connection

end Published5
