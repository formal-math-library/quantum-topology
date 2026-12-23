import Canon.Lemmas.StableMappingClass.Recon.Transfer.BarChains

/-!
# Simplicial transfers and integration along the fibres of an extension

Let a map `π : X ⟶ B` of simplicial sets lie over a surjection `p : H →* G` of groups, through
`c' : X ⟶ BH` and `c : B ⟶ BG`, and let the kernel have the homology above degree one of a closed
surface, detected by a class of degree two.  A transfer of `π` pushed to the chains of the fibre
and a transfer of the extension at the edges of the simplices of `B` satisfy one recursion and
start at one value, so they are homotopic: integration along the transfer of `π` is the pull-back
of integration along the fibre of `p`.

## Main results

* `StableMappingClass.FibreTransfer.IsTransfer.integral_sub_bar_mem_coboundaries`: on cochains.
* `StableMappingClass.FibreTransfer.IsTransfer.classOf_integral_eq`: on classes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open groupCohomology (iCocycles π)

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {p : H →* G} {X B : SSet.{u}}

/-- A family of chains of the fibre with the recursion of a transfer that starts at boundaries is
killed by cocycles up to coboundaries. -/
theorem chainEval_mem_coboundaries (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    (c : B ⟶ barSSet G) {D : ∀ i, B _⦋i⦌ → FibreChain k G H (i + 2)}
    (h₀ : ∀ σ, ∃ z, fibreBoundary p 2 z = D 0 σ)
    (hD : ∀ i σ, fibreBoundary p (i + 2) (D (i + 1) σ) = labelFaces c (D i) σ) {n : ℕ}
    (a : groupCohomology.cocycles (Rep.trivial k H k) (n + 2)) :
    (fun σ => chainEval (iCocycles (Rep.trivial k H k) (n + 2) a) (D n σ)) ∈
      coboundaries k B n := by
  let f : (Fin (n + 2) → H) → k := iCocycles (Rep.trivial k H k) (n + 2) a
  have hkill : ∀ z, chainEval f (fibreBoundary p (n + 2) z) = 0 := fun z => by
    rw [chainEval_fibreBoundary, groupCohomology.TrivialCup.d_iCocycles]
    exact chainEval_zero _
  let P : ∀ i, (B _⦋i⦌ → FibreChain k G H (i + 3)) → Prop := fun i F =>
    labelFaces c (fun τ => fibreBoundary p (i + 2) (F τ)) = labelFaces c (D i)
  choose H₀ hH₀ using h₀
  have step : ∀ i (F : {F // P i F}), ∃ F' : {F // P (i + 1) F}, ∀ σ,
      fibreBoundary p (i + 3) (F'.1 σ) = D (i + 1) σ - labelFaces c F.1 σ := by
    intro i F
    choose F' hF' using fun σ => exists_fibreBoundary_of_cycle hp hvan
      (c := D (i + 1) σ - labelFaces c F.1 σ)
      (by rw [map_sub, hD, fibreBoundary_labelFaces, F.2, sub_self])
    refine ⟨⟨F', ?_⟩, hF'⟩
    change labelFaces c (fun τ => fibreBoundary p (i + 3) (F' τ)) = _
    rw [show (fun τ => fibreBoundary p (i + 3) (F' τ)) = D (i + 1) - labelFaces c F.1 from
      funext hF', labelFaces_sub]
    funext σ
    rw [Pi.sub_apply, labelFaces_labelFaces, sub_zero]
  choose next hnext using step
  let F : ∀ i, {F // P i F} := fun i => Nat.rec ⟨H₀, congrArg _ (funext hH₀)⟩ next i
  cases n with
  | zero =>
    refine (Submodule.mem_bot k).2 (funext fun σ => ?_)
    rw [← hH₀]
    exact hkill _
  | succ m =>
    refine mem_coboundaries_succ.2 ⟨fun τ => chainEval f ((F m).1 τ), funext fun σ => ?_⟩
    have h := congrArg (chainEval f) (hnext m (F m) σ)
    rw [hkill, map_sub, chainEval_labelFaces] at h
    exact (sub_eq_zero.1 h.symm).symm

section Field

variable {k G H : Type u} [Field k] [Group G] [Group H] {p : H →* G} {X B : SSet.{u}}
  {q : X ⟶ B} {c : B ⟶ barSSet G} {c' : X ⟶ barSSet H}
  {S : ∀ n, B _⦋n⦌ → Chains k (X ⊗ Δ[n] : SSet.{u}) (n + 2)}

/-- **Integration along a simplicial transfer is the pull-back of that of the extension**, on
cochains: for a class `e` of degree two of the group with a nonzero value on some cycle of the
fibre and transfers of one starting value. -/
theorem IsTransfer.integral_sub_bar_mem_coboundaries (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
    (e : groupCohomology.cocycles (Rep.trivial k H k) 2)
    (he : ∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles (Rep.trivial k H k) 2 e) z ≠ 0)
    {r : k}
    (hS : IsTransfer q (SSet.pullCochain c' (barCochain k 2 (iCocycles (Rep.trivial k H k) 2 e)))
      r (𝟙 B) S)
    (hc : c' ≫ barMap p = q ≫ c) {T : ∀ n, (Fin n → G) → FibreChain k G H (n + 2)}
    (hT : StableMappingClass.IsTransfer p T)
    (hr : chainEval (iCocycles (Rep.trivial k H k) 2 e) (T 0 ![]) = r) {n : ℕ}
    (a : groupCohomology.cocycles (Rep.trivial k H k) (n + 2)) :
    integral (S n)
        (SSet.pullCochain c' (barCochain k (n + 2) (iCocycles (Rep.trivial k H k) (n + 2) a))) -
      SSet.pullCochain c (barCochain k n
        fun g => chainEval (iCocycles (Rep.trivial k H k) (n + 2) a) (T n g)) ∈
      coboundaries k B n := by
  obtain ⟨z₀, hz₀, hne⟩ := he
  let D : ∀ i, B _⦋i⦌ → FibreChain k G H (i + 2) := fun i σ =>
    toFibre c c' σ (i + 2) (S i σ) - T i (edges (c.app _ σ))
  have hmem : ∀ i σ, S i σ ∈ supp (FibreTransfer.over q σ) (i + 2) := fun i σ => hS.mem i σ
  have h₀ : ∀ σ, ∃ z, fibreBoundary p 2 z = D 0 σ := fun σ =>
    exists_fibreBoundary_eq hp e₂ e hz₀ hne
      (by rw [map_sub, hT.1, fibreBoundary_toFibre c c' hc σ (hmem 0 σ), hS.cycle, map_zero,
        sub_zero])
      (by
        rw [map_sub, chainEval_toFibre, Subsingleton.elim (edges (c.app _ σ)) ![], hr]
        exact sub_eq_zero.2 (hS.value σ))
  have hD : ∀ i σ, fibreBoundary p (i + 2) (D (i + 1) σ) = labelFaces c (D i) σ := by
    intro i σ
    rw [map_sub, fibreBoundary_toFibre c c' hc σ (hmem (i + 1) σ), hS.boundary, toFibre_faces,
      hT.2, ← labelFaces_comp_edges c (T i) σ]
    exact (congrFun (labelFaces_sub c _ _) σ).symm
  convert chainEval_mem_coboundaries hp hvan c h₀ hD a using 1
  funext σ
  rw [map_sub, chainEval_toFibre]
  rfl

/-- **Integration along a simplicial transfer is the pull-back of that of the extension**, on
classes. -/
theorem IsTransfer.classOf_integral_eq (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
    (e : groupCohomology.cocycles (Rep.trivial k H k) 2)
    (he : ∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles (Rep.trivial k H k) 2 e) z ≠ 0)
    {r : k}
    (hS : IsTransfer q (SSet.pullCochain c' (barCochain k 2 (iCocycles (Rep.trivial k H k) 2 e)))
      r (𝟙 B) S)
    (hc : c' ≫ barMap p = q ≫ c) {T : ∀ n, (Fin n → G) → FibreChain k G H (n + 2)}
    (hv : IsFibreValue p (π _ 2 e) (T 0 ![]) r) {n : ℕ}
    (a : groupCohomology.cocycles (Rep.trivial k H k) (n + 2))
    {b : groupCohomology (Rep.trivial k G k) n} (hb : IsTransferIntegral p T (π _ (n + 2) a) b)
    (hint : integral (S n)
        (SSet.pullCochain c' (barCochain k (n + 2) (iCocycles (Rep.trivial k H k) (n + 2) a))) ∈
      Classifying.cocycles k B n) :
    classOf ⟨_, hint⟩ = cohomologyMap k c n (barClass G k n b) := by
  obtain ⟨hT, f, w, hf, rfl, hw⟩ := hb
  have hr : chainEval (iCocycles (Rep.trivial k H k) 2 e) (T 0 ![]) = r :=
    IsFibreValue.unique ⟨hv.1, e, rfl, rfl⟩ hv
  rw [barClass_π, barCocycleClass, LinearMap.comp_apply]
  change _ = classOf (cocycleMap c n (barCocycle n w))
  refine classOf_eq_iff.2 ?_
  obtain ⟨w', hw'⟩ : ∃ w', ∀ g, iCocycles (Rep.trivial k G k) n w' g =
      chainEval (iCocycles (Rep.trivial k H k) (n + 2) a) (T n g) := by
    refine ⟨groupCohomology.cocyclesMk (A := Rep.trivial k G k)
      (fun g => chainEval (iCocycles (Rep.trivial k H k) (n + 2) a) (T n g)) ?_,
      fun g => by rw [groupCohomology.iCocycles_mk]⟩
    funext g
    rw [hT.d_eval, groupCohomology.TrivialCup.d_iCocycles]
    exact chainEval_zero _
  have hb : π _ n w = π _ n w' := IsTransferIntegral.unique
    ⟨hT, f, w, hf, rfl, hw⟩ ⟨hT, a, w', rfl, rfl, hw'⟩
  have h₁ := hS.integral_sub_bar_mem_coboundaries hp hvan e₂ e he hc hT hr a
  rw [show (fun g => chainEval (iCocycles (Rep.trivial k H k) (n + 2) a) (T n g)) =
    iCocycles (Rep.trivial k G k) n w' from (funext hw').symm] at h₁
  have h₂ : cochainMap k c n (barCocycle n (w' - w)).1 ∈ coboundaries k B n :=
    cochainMap_mem_coboundaries c (classOf_eq_zero_iff.1
      ((barCocycleClass_eq_zero_iff (w' - w)).2 (by rw [map_sub, hb, sub_self])))
  convert Submodule.add_mem _ h₁ h₂ using 1
  change _ - cochainMap k c n (barCocycle n w).1 = _
  rw [map_sub, Submodule.coe_sub, map_sub]
  change _ = _ + (cochainMap k c n (barCocycle n w').1 - _)
  rw [show SSet.pullCochain c (barCochain k n (iCocycles (Rep.trivial k G k) n w')) =
    cochainMap k c n (barCocycle n w').1 from rfl, sub_add_sub_cancel]

end Field

end StableMappingClass.FibreTransfer
