/-
The value on the fibre of a class whose restriction to a point-push bundle comes from the surface.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup
import Canon.Lemmas.StableMappingClass.Kappa.IntegralDual
import Canon.Lemmas.StableMappingClass.Kappa.ProductRule
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.SplitChains

/-!
# Classes over a point push

Over a transformation that acts on the closed surface group as conjugation by `a` the bundle of
closed surfaces retracts to the fibre by `(v, n) ↦ v a ^ n`.  Let a two-class be pulled back along
this retraction and die on the surface with boundary, with the value `m` on the fibre.  Its
product with a class of degree one of the fibre is pulled back from the fibre, so zero, and by the
product rule it integrates to `m` times the value of that class at `a`.  So `m = 0`.

## Main definitions

* `StableMappingClass.Recon.pushBundle`, `StableMappingClass.Recon.pushRetraction`.

## Main results

* `StableMappingClass.Recon.exists_eq_d_three`: the third cohomology of a surface group vanishes.
* `StableMappingClass.Recon.loop_eq_zero_of_push`: the value is zero.
-/

open CategoryTheory Finsupp Rep groupCohomology Surface Surface.Johnson
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {g : ℕ}

/-- **The rational cohomology of degree three of a surface group vanishes.** -/
theorem exists_eq_d_three (hg : 1 ≤ g) (a : (Fin 3 → surfaceGroup g) → ℚ)
    (ha : inhomogeneousCochains.d (Rep.trivial ℚ (surfaceGroup g) ℚ) 3 a = 0) :
    ∃ b, inhomogeneousCochains.d (Rep.trivial ℚ (surfaceGroup g) ℚ) 2 b = a :=
  exists_eq_d_of_forall_cycle a fun v hv => by
    obtain ⟨w, rfl⟩ := Closing.exists_bdry_eq_of_isZero
      (isZero_groupHomology_surfaceGroup ℤ hg (MulEquiv.refl _) _ le_rfl) v hv
    rw [← intEval_d, ha]
    simp [intEval]

/-- The powers of a transformation that acts as a conjugation. -/
theorem pointedAct_zpow {θ : wordStabilizer g} {a : surfaceGroup g}
    (hθ : pointedAct g θ = MulAut.conj a) (n : Multiplicative ℤ) :
    pointedAct g (zpowersHom (wordStabilizer g) θ n) =
      MulAut.conj (zpowersHom (surfaceGroup g) a n) := by
  simp only [zpowersHom_apply, map_zpow, hθ]

/-- The bundle over the powers of a transformation, in the bundle over the stabiliser. -/
def pushBundle (θ : wordStabilizer g) :
    SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ)) →*
      SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g))) :=
  SemidirectProduct.map (MonoidHom.id _) (zpowersHom _ θ) fun _ => MonoidHom.ext fun _ => rfl

/-- The retraction of the bundle over a point push to the fibre. -/
def pushRetraction {θ : wordStabilizer g} {a : surfaceGroup g}
    (hθ : pointedAct g θ = MulAut.conj a) :
    SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ)) →* surfaceGroup g :=
  SemidirectProduct.lift (MonoidHom.id _) (zpowersHom _ a) fun n => MonoidHom.ext fun z => by
    change pointedAct g (zpowersHom (wordStabilizer g) θ n) z =
      MulAut.conj (zpowersHom (surfaceGroup g) a n) z
    rw [pointedAct_zpow hθ n]

/-- The exponent along a homomorphism to the integers is a cocycle of degree one. -/
theorem d_exponent {G : Type} [Group G] (φ : G →* Multiplicative ℤ) :
    inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1 (fun y => (((φ (y 0)).toAdd : ℤ) : ℚ)) = 0 :=
  funext fun y => by
    rw [d_one_apply fun u => (((φ u).toAdd : ℤ) : ℚ)]
    simp only [map_mul, toAdd_mul, Int.cast_add]
    show _ = (0 : ℚ)
    ring

/-- On a retract of a surface group, the product of a two-class pulled back along the retraction
with a class of degree one pulled back likewise is a coboundary. -/
theorem exists_primitive_mulAt (hg : 1 ≤ g) {G : Type} [Group G] (p : G →* surfaceGroup g)
    (ξ : surfaceGroup g →* Multiplicative ℤ)
    (zf : cocycles (Rep.trivial ℚ (surfaceGroup g) ℚ) 2)
    (z₀ : cocycles (Rep.trivial ℚ G ℚ) 2) (q : (Fin 1 → G) → ℚ)
    (hq : iCocycles (Rep.trivial ℚ G ℚ) 2 z₀ =
      (fun t => iCocycles (Rep.trivial ℚ (surfaceGroup g) ℚ) 2 zf (p ∘ t)) +
        inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1 q) :
    ∃ H : (Fin 2 → G) → ℚ, ∀ t,
      inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 2 H t =
        TrivialCup.mulAt (n := 3) (p := 2) (q := 1) rfl (iCocycles (Rep.trivial ℚ G ℚ) 2 z₀)
          (fun y => (((ξ (p (y 0))).toAdd : ℤ) : ℚ)) t := by
  let fξ : (Fin 1 → surfaceGroup g) → ℚ := fun y => (((ξ (y 0)).toAdd : ℤ) : ℚ)
  obtain ⟨r, hr⟩ := exists_eq_d_three hg
    (TrivialCup.mulAt (n := 3) rfl (iCocycles (Rep.trivial ℚ (surfaceGroup g) ℚ) 2 zf) fξ) (by
      refine (TrivialCup.d_mulAt (G := surfaceGroup g) rfl _ fξ).trans ?_
      rw [TrivialCup.d_iCocycles, d_exponent ξ]
      funext t
      show (0 : ℚ) * _ + ((-1 : ℤ) ^ 2) • (_ * (0 : ℚ)) = 0
      simp)
  refine ⟨TrivialCup.mulAt (p := 1) (q := 1) rfl q (fun y => (((ξ (p (y 0))).toAdd : ℤ) : ℚ)) +
    fun t => r (p ∘ t), fun t => ?_⟩
  have hf : inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) 1
      (fun y => (((ξ (p (y 0))).toAdd : ℤ) : ℚ)) = 0 := d_exponent (ξ.comp p)
  rw [map_add, d_comp_hom p r, hr, Pi.add_apply, TrivialCup.d_mulAt, hf, hq]
  have h0 : ∀ (x : ℚ) (s : Fin 2 → G), x * (0 : (Fin 2 → G) → ℚ) s = 0 := fun x s => mul_zero x
  simp [TrivialCup.mulAt, fξ, h0, Function.comp_def]
  ring

/-- **A class on the bundle whose restriction over a point push is pulled back from the fibre has
value zero on the fibre**, if it dies on the surface with boundary. -/
theorem loop_eq_zero_of_push (hg : 1 ≤ g) {θ : wordStabilizer g} {a : surfaceGroup g}
    (hθ : pointedAct g θ = MulAut.conj a) (ξ : surfaceGroup g →* Multiplicative ℤ)
    (hξ : (ξ a).toAdd ≠ 0)
    (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
      2)
    (hsec : ∀ x : Fin 2 → wordStabilizer g,
      iCocycles (Rep.trivial ℚ _ ℚ) 2 z (SemidirectProduct.inr ∘ x) = 0)
    (h : (Fin 1 → FreeOver (MonoidHom.id (wordStabilizer g))) → ℚ)
    (hh : inhomogeneousCochains.d (Rep.trivial ℚ _ ℚ) 1 h =
      fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed (MonoidHom.id _) ∘ t))
    (hpush : groupCohomology.map (A := Rep.trivial ℚ _ ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushBundle θ) (𝟙 _) 2 (π _ 2 z) =
      groupCohomology.map (A := Rep.trivial ℚ (surfaceGroup g) ℚ)
        (B := Rep.trivial ℚ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℚ)
        (pushRetraction hθ) (𝟙 _) 2
        (groupCohomology.map (A := Rep.trivial ℚ _ ℚ) (B := Rep.trivial ℚ (surfaceGroup g) ℚ)
          SemidirectProduct.inl (𝟙 _) 2 (π _ 2 z))) :
    h ![loopHom (MonoidHom.id (wordStabilizer g)) (Multiplicative.ofAdd 1, 1)] = 0 := by
  let ρ := zpowersHom (wordStabilizer g) θ
  obtain ⟨z₀, hz₀, hz₀x⟩ := map_π (pushBundle θ) z
  obtain ⟨zf, hzf, -⟩ := map_π
    (SemidirectProduct.inl : surfaceGroup g →*
      SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) z
  obtain ⟨z₁, hz₁, hz₁x⟩ := map_π (pushRetraction hθ) zf
  have hcl : π _ 2 z₀ = π _ 2 z₁ :=
    (hz₀.symm.trans hpush).trans ((congrArg _ hzf).trans hz₁)
  obtain ⟨q, hq⟩ := exists_eq_add_d hcl
  -- the class of degree one of the fibre
  let f : SurfaceBundle (closedAction ρ) → ℚ := fun u => ((ξ (pushRetraction hθ u)).toAdd : ℤ)
  let w : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 1 :=
    cocyclesMk (A := Rep.trivial ℚ _ ℚ) _ (d_exponent (ξ.comp (pushRetraction hθ)))
  have hw : iCocycles (Rep.trivial ℚ _ ℚ) 1 w = fun y => f (y 0) := iCocycles_mk _ _
  have hm : 2 + 1 = 1 + 2 := rfl
  -- the product is a coboundary
  obtain ⟨H, hHt⟩ := exists_primitive_mulAt hg (pushRetraction hθ) ξ zf z₀ q
    (hq.trans (congrArg (fun F => F + _) (funext hz₁x)))
  have hH : inhomogeneousCochains.d (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 H =
      TrivialCup.mulAt hm (iCocycles (Rep.trivial ℚ _ ℚ) 2 z₀)
        (iCocycles (Rep.trivial ℚ _ ℚ) 1 w) := by
    rw [hw]
    exact funext hHt
  obtain ⟨B, hB⟩ := exists_splitChains ρ
  have hrr := rightHom_comp_toClosed ρ
  have hs : (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* Multiplicative ℤ).comp
      SemidirectProduct.inr = MonoidHom.id _ := SemidirectProduct.rightHom_comp_inr
  have hrj := toClosed_comp_loopHom ρ
  let JU : FreeOver ρ →* FreeOver (MonoidHom.id (wordStabilizer g)) :=
    SemidirectProduct.map (MonoidHom.id _) ρ fun _ => MonoidHom.ext fun _ => rfl
  have hJ : (pushBundle θ).comp (toClosed ρ) = (toClosed (MonoidHom.id _)).comp JU :=
    MonoidHom.ext fun _ => SemidirectProduct.ext rfl rfl
  let h₀ : (Fin 1 → FreeOver ρ) → ℚ := fun t => h (JU ∘ t)
  have hh₀ : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h₀ =
      fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z₀ (toClosed ρ ∘ t) := by
    rw [d_comp_hom JU h, hh]
    refine funext fun t => ((hz₀x (toClosed ρ ∘ t)).trans ?_).symm
    exact congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z)
      (funext fun i => DFunLike.congr_fun hJ (t i))
  set c := h ![loopHom (MonoidHom.id (wordStabilizer g)) (Multiplicative.ofAdd 1, 1)]
  have hval : ∀ x, pullCochain (B.transfer (toClosed ρ) SemidirectProduct.inr 0)
      (iCocycles (Rep.trivial ℚ _ ℚ) 2 z₀) x = c := fun x => by
    rw [B.pullCochain_transfer_two hB _ (fun y => ?_) h₀ hh₀ x]
    · refine congrArg h (funext fun i => ?_)
      fin_cases i
      exact SemidirectProduct.ext rfl (map_one ρ)
    · rw [hz₀x]
      refine Eq.trans ?_ (hsec (ρ ∘ y))
      exact congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z)
        (funext fun i => SemidirectProduct.ext (map_one (MonoidHom.id _)) rfl)
  obtain ⟨u, hu⟩ := exists_cocycle_pullCochain
    (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* Multiplicative ℤ)
    (B.transfer_comm hrr hs hrj 1)
    (cocyclesMk (A := Rep.trivial ℚ _ ℚ) _ (show inhomogeneousCochains.d (Rep.trivial ℚ _ ℚ) 3
      (TrivialCup.mulAt hm (iCocycles (Rep.trivial ℚ _ ℚ) 2 z₀)
        (iCocycles (Rep.trivial ℚ _ ℚ) 1 w)) = 0 by
      rw [← hH]
      exact funext fun t => d_d_apply (Rep.trivial ℚ _ ℚ) H t))
  rw [iCocycles_mk] at hu
  have hprod := B.π_mul_eq_smul hrr hs hrj z₀ c hval h₀ hh₀ hm rfl w
    (pullCocycle SemidirectProduct.inr w)
    (fun t => congrFun (iCocycles_pullCocycle (H := Multiplicative ℤ) SemidirectProduct.inr w) t)
    u hu
  have hu0 : π (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1 u = 0 := by
    rw [← map_zero (π (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1).hom]
    refine π_eq_of_sub_eq_d
      (pullCochain (B.transfer (toClosed ρ) SemidirectProduct.inr 0) H) ?_
    rw [hu, map_zero, sub_zero, ← hH]
    exact (d_pullCochain _ (B.transfer_comm hrr hs hrj 0) H).symm
  rw [hu0, eq_comm, smul_eq_zero] at hprod
  refine hprod.resolve_right fun hv => hξ ?_
  obtain ⟨b, hb⟩ := exists_eq_add_d (f := pullCocycle SemidirectProduct.inr w) (f' := 0)
    (hv.trans (map_zero _).symm)
  have e := congrFun hb ![Multiplicative.ofAdd 1]
  have e' : f (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      inhomogeneousCochains.d (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 0 b
        ![Multiplicative.ofAdd 1] := by
    refine ((congrFun hw (SemidirectProduct.inr ∘ ![Multiplicative.ofAdd 1])).symm.trans
      ((congrFun (iCocycles_pullCocycle (H := Multiplicative ℤ) SemidirectProduct.inr w)
        _).symm.trans e)).trans ?_
    rw [Pi.add_apply]
    simp
    rfl
  rw [inhomogeneousCochains.d_hom_apply] at e'
  have hb0 : ∀ v : Fin 0 → Multiplicative ℤ, b v = b default :=
    fun v => congrArg b (Subsingleton.elim v default)
  simpa [f, pushRetraction, hb0] using e'

end StableMappingClass.Recon
