/-
The class of the moving point of the bundle of closed surfaces against the Euler class.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Additivity
import Canon.Lemmas.StableMappingClass.Kappa.SplitKappa
import Canon.Lemmas.StableMappingClass.Recon.Euler.DiscClass
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushClass

/-!
# The class of a moving point

A class of degree two of the bundle of closed surfaces that vanishes on the section and on the
group of two discs, and over one point push along a loop that is not zero in homology is pulled
back from the fibre, is a multiple of the Euler class: their difference is, on the surface with
boundary, the coboundary of a function that is zero at the loop, so it descends.

## Main results

* `StableMappingClass.Recon.exists_eq_smul_bundleEuler`: the comparison with the Euler class.
-/

open CategoryTheory Finsupp Rep groupCohomology
open Surface (surfaceGroup surfaceRelator)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {g : ℕ}

/-- A class that vanishes along a section has a cocycle that vanishes on it. -/
theorem exists_cocycle_vanishing_on_section {E G : Type} [Group E] [Group G] {p : E →* G}
    {s : G →* E} (hps : p.comp s = MonoidHom.id G) (z : cocycles (Rep.trivial ℚ E ℚ) 2)
    (hz : groupCohomology.map (A := Rep.trivial ℚ E ℚ) (B := Rep.trivial ℚ G ℚ) s (𝟙 _) 2
      (π _ 2 z) = 0) :
    ∃ z' : cocycles (Rep.trivial ℚ E ℚ) 2, π _ 2 z' = π _ 2 z ∧
      ∀ t : Fin 2 → G, iCocycles (Rep.trivial ℚ E ℚ) 2 z' (s ∘ t) = 0 := by
  obtain ⟨zs, hzs, hzsx⟩ := map_π s z
  obtain ⟨q, hq⟩ := exists_eq_add_d (f := zs) (f' := 0)
    ((hzs.symm.trans hz).trans (map_zero _).symm)
  rw [map_zero, zero_add] at hq
  refine ⟨z - toCocycles (Rep.trivial ℚ E ℚ) 1 2 (fun t => q (p ∘ t)), ?_, fun t => ?_⟩
  · rw [map_sub, sub_eq_self, TrivialCup.π_eq_zero_iff,
      show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
    exact ⟨_, rfl⟩
  · rw [map_sub, Pi.sub_apply, iCocycles_toCocycles, inhomogeneousCochains.d_def,
      d_comp_hom p q, ← hzsx t, hq, sub_eq_zero]
    exact congrArg _ (funext fun i => (DFunLike.congr_fun hps (t i)).symm)

/-- A two-class of the bundle that is a coboundary on the surface with boundary, with value zero
at the loop, and vanishes on the section is zero. -/
theorem π_eq_zero_of_loop {G : Type} [Group G] {ρ : G →* wordStabilizer g}
    (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2)
    (hsec : ∀ x : Fin 2 → G, iCocycles (Rep.trivial ℚ _ ℚ) 2 z (SemidirectProduct.inr ∘ x) = 0)
    (v : (Fin 1 → FreeOver ρ) → ℚ)
    (hv : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 v =
      fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed ρ ∘ t))
    (hloop : v ![loopHom ρ (Multiplicative.ofAdd 1, 1)] = 0) :
    π (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z = 0 := by
  let r := toClosed ρ
  let mk : FreeGroup (Fin g ⊕ Fin g) →* surfaceGroup g := PresentedGroup.mk {surfaceRelator g}
  let f : SurfaceBundle (closedAction ρ) → SurfaceBundle (closedAction ρ) → ℚ := fun p q =>
    iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z ![p, q]
  let w : FreeOver ρ → ℚ := fun u => v ![u]
  have hwd : ∀ u u', w (u * u') = w u + w u' - f (r u) (r u') := fun u u' => by
    have e := congrFun hv ![u, u']
    rw [show v = fun t => v ![t 0] from funext fun t => congrArg v (funext fun i => by
      fin_cases i; rfl), d_one_apply fun s => v ![s]] at e
    have e' : f (r u) (r u') = iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed ρ ∘ ![u, u']) :=
      congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z) (funext fun i => by fin_cases i <;> rfl)
    rw [← e'] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    simp only [w]
    linarith
  have hf1 : f 1 1 = 0 := by
    refine Eq.trans (congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z) (funext fun i => ?_))
      (hsec ![1, 1])
    fin_cases i <;> simp
  have hcoc : ∀ p q q', f q q' - f (p * q) q' + f p (q * q') - f p q = 0 := fun p q q' => by
    have e := congrFun (TrivialCup.d_iCocycles z) ![p, q, q']
    rw [d_two_apply] at e
    simp [f] at e ⊢
    exact e
  have hl : ∀ q, f 1 q = 0 := fun q => by have := hcoc 1 1 q; simp [hf1] at this; linarith
  have hr : ∀ p, f p 1 = 0 := fun p => by have := hcoc p 1 1; simp [hf1] at this; linarith
  have hw1 : w 1 = 0 := by
    have := hwd 1 1
    simp [hl] at this
    linarith
  have hrl : ∀ u, mk u = 1 → r (SemidirectProduct.inl u) = 1 := fun u hu =>
    SemidirectProduct.ext (by simpa [r, toClosed, mk] using hu) (by simp [r, toClosed])
  let S : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    { carrier := {u | mk u = 1 ∧ w (SemidirectProduct.inl u) = 0}
      one_mem' := ⟨map_one _, by rw [map_one, hw1]⟩
      mul_mem' := fun {u u'} hu hu' => ⟨by rw [map_mul, hu.1, hu'.1, one_mul], by
        rw [map_mul, hwd, hrl _ hu.1, hu.2, hu'.2, hl, add_zero, sub_zero]⟩
      inv_mem' := fun {u} hu => ⟨by rw [map_inv, hu.1, inv_one], by
        have e := hwd (SemidirectProduct.inl u) (SemidirectProduct.inl u⁻¹)
        rw [← map_mul, mul_inv_cancel, map_one, hw1, hrl _ hu.1, hu.2, hl] at e
        linarith⟩ }
  have hS : S.Normal := ⟨fun u hu y => ⟨by rw [map_mul, map_mul, hu.1, mul_one, ← map_mul,
      mul_inv_cancel, map_one], by
    rw [map_mul, hwd, map_mul SemidirectProduct.inl y u, hwd, map_mul r, hrl _ hu.1, hu.2, hr,
      mul_one, sub_zero, add_zero]
    have e := hwd (SemidirectProduct.inl y) (SemidirectProduct.inl y⁻¹)
    rw [← map_mul, mul_inv_cancel, map_one, hw1] at e
    linarith⟩⟩
  have hR : surfaceRelator g ∈ S := ⟨PresentedGroup.one_of_mem (Set.mem_singleton _), by
    refine Eq.trans (congrArg v (funext fun i => ?_)) hloop
    fin_cases i
    exact SemidirectProduct.ext (zpow_one _).symm rfl⟩
  have hker : ∀ k, r k = 1 → w k = 0 := fun k hk => by
    have hkr : k.right = 1 := by simpa [r, toClosed] using congrArg SemidirectProduct.right hk
    rw [show k = SemidirectProduct.inl k.left from SemidirectProduct.ext rfl hkr]
    exact (Subgroup.normalClosure_le_normal (N := S) (Set.singleton_subset_iff.2 hR)
      ((QuotientGroup.eq_one_iff k.left).1 (congrArg SemidirectProduct.left hk))).2
  have hsurj : Function.Surjective r := fun p => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective p.left
    exact ⟨⟨u, p.right⟩, SemidirectProduct.ext hu rfl⟩
  choose rep hrep using hsurj
  refine Eq.trans (π_eq_of_sub_eq_d (n := 1) (w := z) (w' := 0) (fun t => w (rep (t 0)))
    (funext fun t => ?_)) (map_zero _)
  rw [map_zero, sub_zero, d_one_apply fun p => w (rep p)]
  have e1 := hwd (rep (t 0)) (rep (t 1))
  have e2 := hwd (rep (t 0 * t 1)) ((rep (t 0 * t 1))⁻¹ * (rep (t 0) * rep (t 1)))
  have hk : r ((rep (t 0 * t 1))⁻¹ * (rep (t 0) * rep (t 1))) = 1 := by
    rw [map_mul, map_inv, map_mul, hrep, hrep, hrep, inv_mul_cancel]
  rw [mul_inv_cancel_left, hker _ hk, hk, hr] at e2
  rw [hrep, hrep] at e1
  have ht : t = ![t 0, t 1] := funext fun i => by fin_cases i <;> rfl
  simp only [f, ← ht] at e1
  linarith

/-- The intersection form of the surface with boundary is a cocycle. -/
theorem d_formCochain_eq_zero {G : Type} [Group G] (ρ : G →* wordStabilizer g)
    (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2)
    (h : (Fin 1 → FreeOver ρ) → ℚ)
    (hU : (fun x => iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z
        (toClosed ρ ∘ x)) =
      formCochain ρ + inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h) :
    inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2 (formCochain ρ) = 0 := by
  rw [show formCochain ρ = (fun x => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed ρ ∘ x)) -
      inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h by rw [hU, add_sub_cancel_right],
    map_sub, d_comp_hom, TrivialCup.d_iCocycles]
  funext x
  change (0 : ℚ) - _ = 0
  exact sub_eq_zero.2 (d_d_apply (Rep.trivial ℚ (FreeOver ρ) ℚ) h x).symm

/-- **The value of an Euler cocycle on the fibre**, along the transfer of the filling. -/
theorem pullCochain_transfer_euler {G : Type} [Group G] {ρ : G →* wordStabilizer g}
    {B : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G)
        (MonoidHom.snd (Multiplicative ℤ) G) (loopHom ρ)}
    (hB : ∀ x, (B.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1))
    (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2)
    (h : (Fin 1 → FreeOver ρ) → ℚ)
    (hsec : ∀ t : Fin 2 → G, iCocycles (Rep.trivial ℚ _ ℚ) 2 z (SemidirectProduct.inr ∘ t) = 0)
    (hU : (fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed ρ ∘ t)) =
      formCochain ρ + inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h)
    (hloop : h ![loopHom ρ (Multiplicative.ofAdd 1, 1)] = -2) (t : Fin 0 → G) :
    pullCochain (B.transfer (toClosed ρ) SemidirectProduct.inr 0)
      (iCocycles (Rep.trivial ℚ _ ℚ) 2 z) t = 2 * (g : ℚ) - 2 := by
  rw [B.pullCochain_transfer _ hsec, hU, pullCochain_fun_add, pow_zero, one_smul, Pi.add_apply,
    pullCochain_fill_form ρ hB (d_formCochain_eq_zero ρ z h hU), B.pullCochain_fill_zero]
  change _ + evalChain _ ((B.loop 0).hom (gen ℚ t)) = _
  rw [hB, evalChain_single, one_mul,
    show (loopHom ρ ∘ ![((Multiplicative.ofAdd (1 : ℤ)), (1 : G))]) =
      ![loopHom ρ (Multiplicative.ofAdd 1, 1)] from funext fun i => by fin_cases i; rfl, hloop]
  ring

variable (hT : Closing.TwistKernel g)
  {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
  (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)

/-- Over a point push the Euler class is pulled back from the fibre. -/
theorem map_pushBundle_bundleEuler (ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2)
    {θ : wordStabilizer g} {a : surfaceGroup g} (hθ : pointedAct g θ = MulAut.conj a) :
    groupCohomology.map
        (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushBundle θ) (𝟙 _) 2 (bundleEuler hT ψ (closedAction (MonoidHom.id _))) =
      groupCohomology.map (A := Rep.trivial ℚ (surfaceGroup g) ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushRetraction hθ) (𝟙 _) 2
        (groupCohomology.map
          (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
          (B := Rep.trivial ℚ (surfaceGroup g) ℚ) SemidirectProduct.inl (𝟙 _) 2
          (bundleEuler hT ψ (closedAction (MonoidHom.id _)))) := by
  rw [bundleEuler, map_map_apply, map_map_apply, map_map_apply]
  refine congrArg (fun f => groupCohomology.map (A := Rep.trivial ℚ (pointedGroup g) ℚ)
    (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
      f (𝟙 _) 2 ψ) ?_
  refine MonoidHom.ext fun y => Subtype.ext (MulEquiv.ext fun u => ?_)
  simp only [MonoidHom.comp_apply, pointMap_inl]
  change MulAut.conj y.left (pointedAct g (zpowersHom (wordStabilizer g) θ y.right) u) =
    MulAut.conj (y.left * zpowersHom (surfaceGroup g) a y.right) u
  rw [pointedAct_zpow hθ, map_mul]
  rfl

include hψ in
/-- **Rigidity**: a class of the bundle that vanishes on the section and on the group of two discs
and over some point push is pulled back from the fibre is a multiple of the Euler class. -/
theorem exists_eq_smul_bundleEuler (hg : 1 ≤ g) (hT' : Closing.TwistKernel (g + 1))
    (x : groupCohomology
      (Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ) 2)
    (hsec : groupCohomology.map
      (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer g) ℚ) SemidirectProduct.inr (𝟙 _) 2 x = 0)
    (hdisc : groupCohomology.map
      (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
      (B := Rep.trivial ℚ (formGroup g) ℚ) (discBundle g) (𝟙 _) 2 x = 0)
    {θ : wordStabilizer g} {a : surfaceGroup g} (hθ : pointedAct g θ = MulAut.conj a)
    (ξ : surfaceGroup g →* Multiplicative ℤ) (hξ : (ξ a).toAdd ≠ 0)
    (hpush : groupCohomology.map
        (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushBundle θ) (𝟙 _) 2 x =
      groupCohomology.map (A := Rep.trivial ℚ (surfaceGroup g) ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushRetraction hθ) (𝟙 _) 2
        (groupCohomology.map
          (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
          (B := Rep.trivial ℚ (surfaceGroup g) ℚ) SemidirectProduct.inl (𝟙 _) 2 x)) :
    ∃ c : ℚ, x = c • bundleEuler hT ψ (closedAction (MonoidHom.id _)) := by
  obtain ⟨z₁, rfl⟩ : ∃ z₁, π _ 2 z₁ = x := by
    induction x using groupCohomology_induction_on with
    | h z₁ => exact ⟨z₁, rfl⟩
  obtain ⟨z₀, hz₀π, hz₀s⟩ := exists_cocycle_vanishing_on_section
    (SemidirectProduct.rightHom_comp_inr (N := surfaceGroup g) (G := wordStabilizer g)) z₁ hsec
  obtain ⟨c, v₀, hv₀⟩ := exists_eq_smul_formCochain hT' z₀ (by rw [hz₀π]; exact hdisc)
  obtain ⟨ze, he, hze, hzes, hzeU, heloop⟩ := exists_eulerCocycle (MonoidHom.id _) hT hψ
  let z := z₀ - c • ze
  have hzπ : π _ 2 z = π _ 2 z₁ - c • bundleEuler hT ψ (closedAction (MonoidHom.id _)) := by
    rw [map_sub, map_smul, hz₀π, hze]
  have hzs' : ∀ t : Fin 2 → wordStabilizer g,
      iCocycles (Rep.trivial ℚ _ ℚ) 2 z (SemidirectProduct.inr ∘ t) = 0 := fun t => by
    simp only [z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hz₀s, hzes, smul_zero,
      sub_zero]
  have hv : inhomogeneousCochains.d (Rep.trivial ℚ _ ℚ) 1 (v₀ - c • he) =
      fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed (MonoidHom.id _) ∘ t) := by
    rw [map_sub, map_smul]
    funext t
    have e1 := congrFun hv₀ t
    have e2 := congrFun hzeU t
    simp only [Pi.add_apply, Pi.smul_apply] at e1 e2
    simp only [z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, e1, e2, smul_eq_mul]
    ring
  have h0 := loop_eq_zero_of_push hg hθ ξ hξ z hzs' (v₀ - c • he) hv (by
    rw [hzπ]
    simp only [map_sub, map_smul]
    rw [hpush, map_pushBundle_bundleEuler hT ψ hθ])
  exact ⟨c, sub_eq_zero.1 (hzπ.symm.trans (π_eq_zero_of_loop z hzs' _ hv h0))⟩

end StableMappingClass.Recon
