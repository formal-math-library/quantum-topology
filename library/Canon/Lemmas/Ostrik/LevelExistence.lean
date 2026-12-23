/-
Every simply laced diagram of Coxeter number `K + 2` is a fusion graph at level `K`.
-/
import Canon.Lemmas.Graph.DynkinEigenvector
import Canon.Lemmas.Ostrik.Existence.Action
import Canon.Lemmas.Ostrik.SchurFamily
import Canon.Lemmas.Semisimple.FullImage
import Canon.QuantumSl2.SpinHalf
import Canon.TensorCat.FusionGraph

/-!
# Existence of module categories with given diagram

* `TensorCat.Ostrik.exists_moduleCategory_of_isADEDiagram`: every simply laced diagram of Coxeter
  number `K + 2`, `K ≥ 1`, is the fusion graph of the object of spin one half on an indecomposable
  semisimple module category over the Verlinde category at level `K`.
-/

open CategoryTheory CategoryTheory.Semisimple CategoryTheory.Limits MonoidalCategory
  MonoidalLeftAction QuantumSl2

namespace TensorCat.Ostrik

/-- **Existence**: every simply laced diagram of Coxeter number `K + 2` is the fusion graph of
the object of spin one half on an indecomposable semisimple module category at level `K`. -/
theorem exists_moduleCategory_of_isADEDiagram {K : ℕ} (hK : 1 ≤ K) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
    {V : Type} (G : PointedGraph V) (hG : G.IsADEDiagram (K + 2)) :
    ∃ (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalLeftAction (VerlindeCat s) M),
      IsModuleCategory ℂ (VerlindeCat s) M ∧ IsFiniteAbelian ℂ M ∧ IsSemisimple M ∧
        IsIndecomposableModuleCategory (VerlindeCat s) M ∧
        IsFusionGraph ℂ M (VerlindeCat.spinHalf s) G.adj := by
  have := hG.finite
  let _ := Fintype.ofFinite V
  have : Nonempty V := ⟨G.base⟩
  obtain ⟨v, hv, hev⟩ := hG.exists_pos_eigenvector
  have hev' : ∀ i, ∑ j, (G.adj i j : ℝ) * v j = 2 * Real.cos (Real.pi / (K + 2)) * v i :=
    fun i => by simpa using hev i
  have hlt : 2 * Real.cos (Real.pi / (K + 2)) < 2 := by
    have hpos : 0 < Real.pi / (K + 2) := by positivity
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (div_le_self Real.pi_pos.le
      (by linarith [Nat.cast_nonneg (α := ℝ) K])) hpos
    rw [Real.cos_zero] at this
    linarith
  have h1 := PositiveEigenvector.adj_le_one (G := G.adj) G.adj_comm hG.isConnected hv hev' hlt
  obtain ⟨M, _, _, _, _, hmod, hfin, hss, L, oL, sL, nL, dL, htab⟩ :=
    exists_moduleCategory_of_eigenvector hK s hs V G.adj G.adj_comm hG.adj_self h1 v hv hev'
  obtain ⟨-, hsimple, hinj, hex⟩ := isSemisimple_of_forall_decomposition oL sL nL dL
  have : HasZeroObject M := by
    let _ := IsLocallyFinite.toAbelian ℂ M
    infer_instance
  have := hmod.toActionLinear
  refine ⟨M, _, _, _, _, hmod, hfin, hss, ?_, hss,
    ⟨fun {_ _ _ _} => ActionLinear.actionHomRight_add (k := ℂ) _ _ _⟩,
    ⟨fun _ r => ActionLinear.actionHomRight_smul r _ _⟩, L, hsimple, hinj, hex,
    ⟨oL, fun i => (finrank_eq_one_iff_of_nonzero' _ (nL i)).2 fun f =>
      (sL i f).imp fun _ h => h.symm⟩, htab⟩
  refine isIndecomposableModuleCategory_of_connected sL nL dL (VerlindeCat.fundamental s)
    fun i j => Relation.ReflTransGen.mono (fun a b hab => ?_) _ _
      ((SimpleGraph.reachable_iff_reflTransGen i j).1 (hG.isConnected.preconnected i j))
  rw [htab]
  rw [SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with h | h
  · exact h
  · rwa [G.adj_comm]

end TensorCat.Ostrik
