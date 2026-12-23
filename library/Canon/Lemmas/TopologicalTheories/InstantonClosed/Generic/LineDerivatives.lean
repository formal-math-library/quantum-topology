/-
Derivatives of all orders of a map which is smooth on finite-dimensional affine families.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.SmoothExtension
import Canon.Lemmas.Geometry.Manifold.JetBundle.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Derivatives along finite families

A map on a real vector space without a topology which is smooth on every finite-dimensional
affine family has derivatives of all orders at every point: symmetric multilinear maps, each the
derivative along lines of the one before, whose values on the diagonal are the derivatives along
lines.

## Main results

* `FarTopology.InstantonClosed.exists_derivatives_of_smooth_families`: the derivatives.
* `FarTopology.InstantonClosed.exists_contDiff_extension_of_lines`: on a dense subspace of a normed
  space bounds on the derivatives along lines give a smooth extension.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {U Y : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivatives of a map on a vector space, read on the family spanned by the directions. -/
def familyDeriv (f : U → Y) (j : ℕ) (a : U) (m : Fin j → U) : Y :=
  iteratedFDeriv ℝ j (fun s : Fin j → ℝ => f (a + Fintype.linearCombination ℝ m s)) 0
    fun k => Pi.single k 1

variable {f : U → Y}
  (hf : ∀ (n : ℕ) (a : U) (b : Fin n → U),
    ContDiff ℝ ∞ fun s : Fin n → ℝ => f (a + ∑ k, s k • b k))

include hf in
/-- A family is smooth. -/
theorem contDiff_family (n : ℕ) (a : U) (b : Fin n → U) :
    ContDiff ℝ ∞ fun s : Fin n → ℝ => f (a + Fintype.linearCombination ℝ b s) := by
  simpa only [Fintype.linearCombination_apply] using hf n a b

include hf in
/-- The derivatives do not depend on the family on which they are read. -/
theorem iteratedFDeriv_family {j d : ℕ} (a : U) (b : Fin d → U) (p : Fin d → ℝ)
    (w : Fin j → Fin d → ℝ) :
    iteratedFDeriv ℝ j (fun s => f (a + Fintype.linearCombination ℝ b s)) p w =
      familyDeriv f j (a + Fintype.linearCombination ℝ b p)
        fun k => Fintype.linearCombination ℝ b (w k) := by
  set g : (Fin d → ℝ) → Y := fun s => f (a + Fintype.linearCombination ℝ b s)
  let T : (Fin j → ℝ) →L[ℝ] (Fin d → ℝ) := (Fintype.linearCombination ℝ w).toContinuousLinearMap
  have hT : ∀ k, T (Pi.single k 1) = w k := fun k => by simp [T]
  have hcomp : (fun s : Fin j → ℝ => f (a + Fintype.linearCombination ℝ b p +
      Fintype.linearCombination ℝ (fun k => Fintype.linearCombination ℝ b (w k)) s)) =
      (fun z => g (p + z)) ∘ T := by
    funext s
    simp only [g, Function.comp_apply, map_add, T, LinearMap.coe_toContinuousLinearMap',
      add_assoc]
    rw [Fintype.linearCombination_apply ℝ (fun k => Fintype.linearCombination ℝ b (w k)),
      Fintype.linearCombination_apply ℝ w, map_sum]
    simp only [map_smul]
  unfold familyDeriv
  have hg : ContDiff ℝ ∞ fun z => g (p + z) :=
    (contDiff_family hf d a b).comp (contDiff_const.add contDiff_id)
  rw [hcomp, T.iteratedFDeriv_comp_right hg 0 (i := j) (by exact_mod_cast le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hT, map_zero]
  rw [iteratedFDeriv_comp_add_left]
  simp

include hf in
/-- **Derivatives of all orders**: symmetric multilinear maps, each the derivative along lines of
the one before, with the derivatives along lines on the diagonal. -/
theorem exists_derivatives_of_smooth_families :
    ∃ d : ∀ n, U → MultilinearMap ℝ (fun _ : Fin n => U) Y,
      (∀ a m, d 0 a m = f a) ∧
      (∀ n (a b : U) (m : Fin n → U),
        HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0) ∧
      (∀ n (a : U) (σ : Equiv.Perm (Fin n)) m, d n a (fun i => m (σ i)) = d n a m) ∧
      ∀ n (a b : U), d n a (fun _ => b) = iteratedDeriv n (fun s : ℝ => f (a + s • b)) 0 := by
  have hspec : ∀ {j d : ℕ} (a : U) (b : Fin d → U) (w : Fin j → Fin d → ℝ) (m : Fin j → U),
      (∀ k, Fintype.linearCombination ℝ b (w k) = m k) →
      familyDeriv f j a m =
        iteratedFDeriv ℝ j (fun s => f (a + Fintype.linearCombination ℝ b s)) 0 w := by
    intro j d a b w m h
    rw [iteratedFDeriv_family hf a b 0 w]
    simp [h]
  have hsingle : ∀ {d : ℕ} (b : Fin d → U) (i : Fin d),
      Fintype.linearCombination ℝ b (Pi.single i 1) = b i := fun b i => by simp
  let D : ∀ n, U → MultilinearMap ℝ (fun _ : Fin n => U) Y := fun n a =>
    { toFun := familyDeriv f n a
      map_update_add' := fun m i x y => by
        set b : Fin (n + 1 + 1) → U := Fin.cons x (Fin.cons y m)
        set w : Fin n → Fin (n + 1 + 1) → ℝ := fun k => Pi.single k.succ.succ 1
        have hw : ∀ (v : U) (z : Fin (n + 1 + 1) → ℝ),
            Fintype.linearCombination ℝ b z = v → ∀ k,
              Fintype.linearCombination ℝ b (Function.update w i z k) =
                Function.update m i v k := fun v z hz k => by
          rcases eq_or_ne k i with rfl | hk
          · simp [hz]
          · rw [Function.update_of_ne hk, Function.update_of_ne hk, hsingle]
            simp [b]
        rw [hspec a b (Function.update w i (Pi.single 0 1 + Pi.single 1 1)) _
            (hw (x + y) _ (by rw [map_add, hsingle, hsingle]; rfl)),
          hspec a b (Function.update w i (Pi.single 0 1)) _ (hw x _ (by rw [hsingle]; rfl)),
          hspec a b (Function.update w i (Pi.single 1 1)) _ (hw y _ (by rw [hsingle]; rfl))]
        exact ContinuousMultilinearMap.map_update_add _ _ _ _ _
      map_update_smul' := fun m i c x => by
        set b : Fin (n + 1) → U := Fin.cons x m
        set w : Fin n → Fin (n + 1) → ℝ := fun k => Pi.single k.succ 1
        have hw : ∀ (v : U) (z : Fin (n + 1) → ℝ), Fintype.linearCombination ℝ b z = v → ∀ k,
            Fintype.linearCombination ℝ b (Function.update w i z k) =
              Function.update m i v k := fun v z hz k => by
          rcases eq_or_ne k i with rfl | hk
          · simp [hz]
          · rw [Function.update_of_ne hk, Function.update_of_ne hk, hsingle]
            simp [b]
        rw [hspec a b (Function.update w i (c • Pi.single 0 1)) _
            (hw (c • x) _ (by rw [map_smul, hsingle]; rfl)),
          hspec a b (Function.update w i (Pi.single 0 1)) _ (hw x _ (by rw [hsingle]; rfl))]
        exact ContinuousMultilinearMap.map_update_smul _ _ _ _ _ }
  refine ⟨D, fun a m => ?_, fun n a b m => ?_, fun n a σ m => ?_, fun n a b => ?_⟩
  · show familyDeriv f 0 a m = f a
    simp [familyDeriv, Fintype.linearCombination_apply]
  · show HasDerivAt (fun s : ℝ => familyDeriv f n (a + s • b) m)
      (familyDeriv f (n + 1) a (Fin.cons b m)) 0
    set B : Fin (n + 1) → U := Fin.cons b m
    set g : (Fin (n + 1) → ℝ) → Y := fun s => f (a + Fintype.linearCombination ℝ B s)
    set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1
    have hg : ContDiff ℝ ∞ g := contDiff_family hf _ a B
    have he : ∀ s : ℝ, familyDeriv f n (a + s • b) m =
        iteratedFDeriv ℝ n g (s • e₀) fun k => Pi.single k.succ 1 := fun s => by
      rw [iteratedFDeriv_family hf a B (s • e₀)]
      congr 1
      · simp [e₀, B]
      · funext k
        simp [B]
    have hline : HasDerivAt (fun s : ℝ => s • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hd : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n g (s • e₀) fun k => Pi.single k.succ 1)
        (fderiv ℝ (iteratedFDeriv ℝ n g) 0 e₀ fun k => Pi.single k.succ 1) 0 := by
      have h1 : HasFDerivAt (iteratedFDeriv ℝ n g) (fderiv ℝ (iteratedFDeriv ℝ n g) 0)
          ((0 : ℝ) • e₀) := by
        rw [zero_smul]
        exact ((hg.differentiable_iteratedFDeriv
          (by exact_mod_cast WithTop.coe_lt_top n)).differentiableAt).hasFDerivAt
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin (n + 1) → ℝ) Y
        fun k => Pi.single k.succ 1).hasFDerivAt.comp_hasDerivAt 0 (h1.comp_hasDerivAt 0 hline)
    have hval : familyDeriv f (n + 1) a B =
        fderiv ℝ (iteratedFDeriv ℝ n g) 0 e₀ fun k => Pi.single k.succ 1 := by
      rw [familyDeriv, iteratedFDeriv_succ_apply_left]
      rfl
    rw [hval]
    simpa only [← he] using hd
  · show familyDeriv f n a _ = familyDeriv f n a m
    rw [hspec a m (fun i => Pi.single (σ i) 1) _ fun k => hsingle m (σ k)]
    exact (Manifold.JetSpace.iteratedFDeriv_comp_perm
      ((contDiff_family hf n a m).contDiffAt.of_le (by exact_mod_cast le_top)) σ
      fun i => Pi.single i 1).trans (by rfl)
  · show familyDeriv f n a _ = _
    rw [hspec a (fun _ : Fin 1 => b) (fun _ _ => 1) _ fun k => by
      simp [Fintype.linearCombination_apply]]
    let T : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hcomp : (fun s : ℝ => f (a + s • b)) =
        (fun s => f (a + Fintype.linearCombination ℝ (fun _ : Fin 1 => b) s)) ∘ T := by
      funext s
      simp [T, Fintype.linearCombination_apply]
    rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, T.iteratedFDeriv_comp_right
      (contDiff_family hf 1 a _) 0 (i := n) (by exact_mod_cast le_top)]
    simp [T]
    rfl

/-- **Smooth extension from bounds along lines.**  A map on a dense subspace which is smooth on
finite-dimensional families, with all derivatives along lines in unit directions bounded on
bounded sets, extends to a smooth map with bounded derivatives on bounded sets. -/
theorem exists_contDiff_extension_of_lines {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {V : Submodule ℝ X}
    (hV : Dense (V : Set X)) (f : V → Z)
    (hf : ∀ (n : ℕ) (a : V) (b : Fin n → V),
      ContDiff ℝ ∞ fun s : Fin n → ℝ => f (a + ∑ k, s k • b k))
    (hb : ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ a b : V, ‖a‖ ≤ R → ‖b‖ ≤ 1 →
      ‖iteratedDeriv n (fun s : ℝ => f (a + s • b)) 0‖ ≤ C) :
    ∃ g : X → Z, ContDiff ℝ ∞ g ∧ (∀ a : V, g a = f a) ∧
      (∀ n (a b : V), iteratedFDeriv ℝ n g a (fun _ => (b : X)) =
        iteratedDeriv n (fun s : ℝ => f (a + s • b)) 0) ∧
      ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
  obtain ⟨d, h0, hd, hsymm, hdiag⟩ := exists_derivatives_of_smooth_families hf
  obtain ⟨g, hg, hgf, hgd, hgb⟩ := exists_contDiff_extension hV f d h0 hd fun n R => by
    obtain ⟨C, hC⟩ := hb n R
    obtain ⟨c, -, hc⟩ := exists_norm_le_of_diagonal n
    exact ⟨c * C, fun a ha => hc (d n a) C (hsymm n a) fun b hb' => by
      rw [hdiag]
      exact hC a b ha hb'⟩
  exact ⟨g, hg, hgf, fun n a b => (hgd n a fun _ => b).trans (hdiag n a b), hgb⟩

end FarTopology.InstantonClosed
