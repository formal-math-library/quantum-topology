import Canon.Lemmas.Soergel.Rasmussen.Tower

/-!
# Concentration of direct sums and of the towers over the model of a braid word

Concentration of the homology of Hochschild homology (`Soergel.BimoduleComplex.IsConcentrated`)
depends only on the bimodule underlying a complex. So it passes to a retract by maps of
bimodules and to a sum `Soergel.BimoduleComplex.GrSum` of two concentrated bimodules. A
decomposition of a graded bimodule gives one of each of its towers of Bott–Samelson functors,
and the model of the Rouquier complex of a braid word is, as a graded bimodule, built from the
towers of the sublists of the word by such sums: the towers over the model are concentrated as
soon as the towers of the sublists are.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A linear map that commutes with the left and the right multiplication by the variable `x_i`
commutes with the operator `π_i`. -/
theorem map_arcOp {M M' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier) (N : ℕ)
    (i : Fin n) (hl : ∀ x, f (M.xl i x) = M'.xl i (f x))
    (hr : ∀ x, f (M.xr i x) = M'.xr i (f x)) (x : M.carrier) :
    f (M.arcOp N i x) = M'.arcOp N i (f x) := by
  have hl' : ∀ (j : ℕ) (x : M.carrier), f ((M.xl i ^ j) x) = (M'.xl i ^ j) (f x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hl, ih]
  have hr' : ∀ (j : ℕ) (x : M.carrier), f ((M.xr i ^ j) x) = (M'.xr i ^ j) (f x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hr, ih]
  simp only [arcOp, LinearMap.sum_apply, map_sum, Module.End.mul_apply, hl', hr']

/-- A linear map that commutes with the left and the right multiplication by the variable `x_i`
commutes with the operator `θ_i`. -/
theorem map_theta {M M' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier) (i : Fin n)
    (hl : ∀ x, f (M.xl i x) = M'.xl i (f x)) (hr : ∀ x, f (M.xr i x) = M'.xr i (f x))
    (x : M.carrier) : f (M.theta i x) = M'.theta i (f x) := by
  rw [theta_apply, theta_apply, map_sub, hl, hr]

/-- A retract of a concentrated complex by maps of bimodules is concentrated. -/
theorem IsConcentrated.of_retract {M M' : BimoduleComplex k n} {N : ℕ} (h : M'.IsConcentrated N)
    (ι : M.carrier →ₗ[k] M'.carrier) (ρ : M'.carrier →ₗ[k] M.carrier) (hρι : ∀ x, ρ (ι x) = x)
    (hιl : ∀ i x, ι (M.xl i x) = M'.xl i (ι x)) (hιr : ∀ i x, ι (M.xr i x) = M'.xr i (ι x))
    (hρl : ∀ i x, ρ (M'.xl i x) = M.xl i (ρ x)) (hρr : ∀ i x, ρ (M'.xr i x) = M.xr i (ρ x)) :
    M.IsConcentrated N :=
  KoszulConcentrated.of_retract h ι ρ hρι (fun i => map_theta ι i (hιl i) (hιr i))
    (fun i => map_arcOp ι N i (hιl i) (hιr i)) (fun i => map_theta ρ i (hρl i) (hρr i))
    (fun i => map_arcOp ρ N i (hρl i) (hρr i))

/-- A sum of two concentrated complexes is concentrated. -/
theorem IsConcentrated.of_grSum {X A B : BimoduleComplex k n} {a b a' b' : ℤ} {N : ℕ}
    (S : GrSum X A B a b a' b') (hA : A.IsConcentrated N) (hB : B.IsConcentrated N) :
    X.IsConcentrated N := by
  have hθ : ∀ i x, S.e (X.theta i x) = (A.theta i).prodMap (B.theta i) (S.e x) := fun i x =>
    Prod.ext (map_theta S.fstₗ i (S.fstₗ_xl i) (S.fstₗ_xr i) x)
      (map_theta S.sndₗ i (S.sndₗ_xl i) (S.sndₗ_xr i) x)
  have hπ : ∀ i x, S.e (X.arcOp N i x) = (A.arcOp N i).prodMap (B.arcOp N i) (S.e x) := fun i x =>
    Prod.ext (map_arcOp S.fstₗ N i (S.fstₗ_xl i) (S.fstₗ_xr i) x)
      (map_arcOp S.sndₗ N i (S.sndₗ_xl i) (S.sndₗ_xr i) x)
  refine KoszulConcentrated.of_retract (KoszulConcentrated.prod hA hB) S.e.toLinearMap
    S.e.symm.toLinearMap S.e.symm_apply_apply hθ hπ (fun i w => ?_) (fun i w => ?_)
  · refine S.e.injective ?_
    change S.e (S.e.symm _) = S.e (X.theta i (S.e.symm w))
    rw [hθ, S.e.apply_symm_apply, S.e.apply_symm_apply]
  · refine S.e.injective ?_
    change S.e (S.e.symm _) = S.e (X.arcOp N i (S.e.symm w))
    rw [hπ, S.e.apply_symm_apply, S.e.apply_symm_apply]

/-- A decomposition of a graded bimodule gives one of each of its towers of Bott–Samelson
functors. -/
def GrSum.bsOn {X A B : BimoduleComplex k n} {a b a' b' : ℤ} (S : GrSum X A B a b a' b') :
    ∀ u : List (Fin (n - 1)),
      GrSum (BimoduleComplex.bsOn u X) (BimoduleComplex.bsOn u A) (BimoduleComplex.bsOn u B)
        a b a' b'
  | [] => S
  | i :: u => (GrSum.bsOn S u).bfun (lo n i) (hi n i)

/-- The towers over the model of the Rouquier complex of a braid word are concentrated when the
towers of the sublists of the word are. -/
theorem isConcentrated_bsOn_modelOn (N : ℕ) (Z : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (u : List (Fin (n - 1)))
    (h : ∀ v : List (Fin (n - 1)), v.Sublist (w.map Prod.fst) →
      (bsOn (u ++ v) Z).IsConcentrated N) :
    (bsOn u (modelOn w Z)).IsConcentrated N := by
  induction w generalizing u with
  | nil =>
    have h0 := h [] (List.Sublist.refl _)
    rwa [List.append_nil] at h0
  | cons l w ih =>
    obtain ⟨i, ε⟩ := l
    have hB : (bsOn u (Bfun (lo n i) (hi n i) (modelOn w Z))).IsConcentrated N := by
      have h1 := ih (u ++ [i]) fun v hv => by
        rw [List.append_assoc]
        exact h ([i] ++ v) (hv.cons_cons i)
      rwa [bsOn_append] at h1
    have hZ : (bsOn u (modelOn w Z)).IsConcentrated N := ih u fun v hv => h v (hv.cons i)
    cases ε with
    | true =>
      exact IsConcentrated.of_grSum ((GrSum.ofFp (lo n i) (hi n i) (modelOn w Z)).bsOn u) hB hZ
    | false =>
      exact IsConcentrated.of_grSum ((GrSum.ofFm (lo n i) (hi n i) (modelOn w Z)).bsOn u) hZ hB

end BimoduleComplex

end Soergel
