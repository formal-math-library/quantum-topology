import Canon.Lemmas.AffineGroup.TorsorLifting.Derivation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.MainEquivalence.Separated.ConnectionElement

/-!
# The values of a connection at a point of a torsor

The element of a connection at a point of a torsor is `1 + ε A` for the matrix `A` of the
connection, which gives the values of the derivation of the torsor at the point.

## Main results

* `MainEquivalence.IsConnectionAt.map_fst_eq_one`: the element is congruent to one.
* `MainEquivalence.isConnectionAt_iff`: its values.
* `MainEquivalence.IsConnectionAt.apply_row`: the values on a row.
* `MainEquivalence.IsConnectionAt.exists_add`: a connection plus a vertical derivation.
-/

noncomputable section

open HopfAlgebra PositiveGradedBialgebra RightComodule TrivSqZeroExt WithConv
open scoped TensorProduct

universe u

namespace MainEquivalence

variable {k H B T : Type u} {S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing T]
  [Algebra k T] [CommRing B] [Algebra k B] {ρ : RightComodule k H T} {hρ : ρ.IsAlgebraCoaction}
  {δ : Derivation k T T} {D : Derivation k B B} {x : T →ₐ[k] B} {c : Points k H (DualNumber B)}

/-- The element of a connection is congruent to one. -/
theorem IsConnectionAt.map_fst_eq_one [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T]
    (h : hρ.IsTorsor S) (hc : IsConnectionAt hρ δ D x c) :
    pointsMap k H (fstHom k B B) c = 1 := by
  refine Units.ext ((h.existsUnique_act_eq x x fun _ ↦ rfl).unique ?_ (hρ.act_one _))
  have h1 := congrArg (fstHom k B B).comp hc
  rw [hρ.comp_act] at h1
  refine (congrArg (hρ.act · _) ?_).trans (h1.trans ?_) <;> ext t <;> simp

/-- The infinitesimal part of an element of the group of dual numbers. -/
def sndMap (c : Points k H (DualNumber B)) : H →ₗ[k] B :=
  (sndHom B B).restrictScalars k ∘ₗ (pointHom c).toLinearMap

/-- **The values of a connection at a point.** -/
theorem isConnectionAt_iff (hc : pointsMap k H (fstHom k B B) c = 1) :
    IsConnectionAt hρ δ D x c ↔ ∀ t, x (δ t) = D (x t) +
      LinearMap.mul' k B (TensorProduct.map x.toLinearMap (sndMap c) (ρ.coact t)) := by
  have hfst (h : H) : (pointHom c h).fst = algebraMap k B (Coalgebra.counit (R := k) h) :=
    (congrArg (pointHom · h) hc).trans (pointHom_one h)
  have key (z : T ⊗[k] H) : Algebra.TensorProduct.lift ((flow D).comp x) (pointHom c)
      (fun _ _ ↦ Commute.all _ _) z = flow D (Algebra.TensorProduct.lift x
        (1 : WithConv (H →ₐ[k] B)).ofConv (fun _ _ ↦ Commute.all _ _) z) +
          inr (LinearMap.mul' k B (TensorProduct.map x.toLinearMap (sndMap c) z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, map_add, hz, hw, inr_add]; abel
    | tmul t h =>
      have h1 (r : k) : algebraMap k (DualNumber B) r = inl (algebraMap k B r) := rfl
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hfst, h1, -DualNumber.inr_eq_smul_eps]
      · simp [hfst, h1, sndMap, add_comm, -DualNumber.inr_eq_smul_eps]
  have h1 (t) : hρ.act ((flow D).comp x) (c : WithConv (H →ₐ[k] DualNumber B)) t =
      flow D (x t) + inr (LinearMap.mul' k B
        (TensorProduct.map x.toLinearMap (sndMap c) (ρ.coact t))) := by
    refine (key (ρ.coact t)).trans (congrArg (flow D · + _) ?_)
    exact DFunLike.congr_fun (hρ.act_one x) t
  refine ⟨fun h t ↦ ?_, fun h ↦ AlgHom.ext fun t ↦ (h1 t).trans ?_⟩
  · have h2 := congrArg snd ((h1 t).symm.trans (DFunLike.congr_fun h t))
    rw [snd_displace] at h2
    simpa [-DualNumber.inr_eq_smul_eps] using h2.symm
  · ext <;> simp [h, -DualNumber.inr_eq_smul_eps]

/-- The values of a connection on a row. -/
theorem IsConnectionAt.apply_row [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T]
    (h : hρ.IsTorsor S) (hc : IsConnectionAt hρ δ D x c) {m : ℕ} {e : Fin m → Fin m → H}
    {v : Fin m → T} (hv : ∀ j, ρ.coact (v j) = ∑ i, v i ⊗ₜ e i j) (j : Fin m) :
    x (δ (v j)) = D (x (v j)) + ∑ i, x (v i) * (pointHom c (e i j)).snd := by
  rw [(isConnectionAt_iff (hc.map_fst_eq_one h)).1 hc, hv, map_sum, map_sum]
  simp [sndMap]

/-- **A connection plus a vertical derivation** at a point. -/
theorem IsConnectionAt.exists_add [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T]
    (h : hρ.IsTorsor S) (hc : IsConnectionAt hρ δ D x c) {η : H →ₗ[k] T}
    (hη : IsAlgebraCoaction.IsPointedDerivation η) {δ' : Derivation k T T}
    (hδ' : ∀ t, δ' t = δ t + IsAlgebraCoaction.formPairing η (ρ.coact t)) :
    ∃ c' : Points k H (DualNumber B), IsConnectionAt hρ δ' D x c' ∧
      ∀ a, (pointHom c' a).snd = (pointHom c a).snd + x (η a) := by
  have h1 := hc.map_fst_eq_one h
  have hfst (a : H) : (pointHom c a).fst = algebraMap k B (Coalgebra.counit (R := k) a) :=
    (congrArg (pointHom · a) h1).trans (pointHom_one a)
  let φ : H →ₐ[k] DualNumber B := .ofLinearMap
    ((pointHom c).toLinearMap + (inrHom B B).restrictScalars k ∘ₗ x.toLinearMap ∘ₗ η)
    (by simp [hη.map_one]) fun a b ↦ by
      ext
      · simp [-DualNumber.inr_eq_smul_eps]
      · simp [hfst, hη a b, Algebra.smul_def, -DualNumber.inr_eq_smul_eps]
        ring
  have hφ (a : H) : pointHom (Points.ofAlgHom k H φ) a = pointHom c a + inr (x (η a)) := rfl
  have hφ1 : pointsMap k H (fstHom k B B) (Points.ofAlgHom k H φ) = 1 := by
    rw [← h1]
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))
    change (pointHom (Points.ofAlgHom k H φ) a).fst = (pointHom c a).fst
    simp [hφ, -DualNumber.inr_eq_smul_eps]
  refine ⟨Points.ofAlgHom k H φ, (isConnectionAt_iff hφ1).2 fun t ↦ ?_, fun a ↦ ?_⟩
  · rw [hδ', map_add, (isConnectionAt_iff h1).1 hc, add_assoc]
    refine congrArg (D (x t) + ·) ?_
    induction ρ.coact t using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, map_add, map_add, ← hz, ← hw]; abel
    | tmul t a => simp [sndMap, hφ, mul_add, -DualNumber.inr_eq_smul_eps]
  · simp [hφ, -DualNumber.inr_eq_smul_eps]

end MainEquivalence

end
