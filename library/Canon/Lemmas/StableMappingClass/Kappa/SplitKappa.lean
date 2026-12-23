/-
The kappa classes of a split bundle as powers of the intersection form.
-/
import Canon.Lemmas.StableMappingClass.Kappa.CochainPower
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.Integral
import Canon.Lemmas.StableMappingClass.Kappa.SplitChains
import Canon.Lemmas.StableMappingClass.Kappa.TransferChains

/-!
# Kappa classes of split bundles

The Euler class of a split bundle is the class of a cocycle that vanishes on the section and is,
on the surface with boundary, the intersection form plus the differential of a function with the
value `-2` at the boundary loop.  So it has the value `2 - 2 g` on the fibre, and the kappa class
`κ_(i+1)` is minus the pull-back of the power `i + 2` of the form along the filling.

## Main results

* `StableMappingClass.Kappa.exists_eulerCocycle`: the cocycle.
* `StableMappingClass.Kappa.exists_splitKappa`: the classes.
-/

open CategoryTheory Finsupp Rep groupCohomology
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer form expo)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ} {G : Type} [Group G] (ρ : G →* wordStabilizer g) (hT : Closing.TwistKernel g)
  {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
  (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)

/-- The Euler class of the bundle of `ρ`: the pull-back of the class of the pointed group. -/
abbrev bundleEuler (hT : Closing.TwistKernel g)
    (ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2) (ρ : G →* pointedGroup g) :
    groupCohomology (Rep.trivial ℚ (SurfaceBundle ρ) ℚ) 2 :=
  groupCohomology.map (A := Rep.trivial ℚ (pointedGroup g) ℚ)
    (B := Rep.trivial ℚ (SurfaceBundle ρ) ℚ) (pointMap hT ρ) (𝟙 _) 2 ψ

/-- The lift of the conjugations acts as the map to the pointed group. -/
theorem rangeRestrict_lift (lift : FreeBundle g → wordStabilizer g)
    (hl : ∀ y v, (QuotientGroup.mk ((lift y : MulAut _) v) :
        FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) =
      QuotientGroup.mk (y.left * (y.right : MulAut _) v * y.left⁻¹))
    (y : FreeOver ρ) :
    (pointedAct g).rangeRestrict (lift (toFreeBundle ρ y)) =
      pointMap hT (closedAction ρ) (toClosed ρ y) := by
  have hy : toClosed ρ y = SemidirectProduct.inl (PresentedGroup.mk {surfaceRelator g} y.left) *
      SemidirectProduct.inr y.right := SemidirectProduct.ext
        (by simp [toClosed]) (by simp [toClosed])
  rw [hy, map_mul, pointMap_inl, pointMap_inr]
  refine Subtype.ext (MulEquiv.ext fun z => ?_)
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective z
  refine (pointedAct_mk _ v).trans ((hl _ v).trans ?_)
  change _ = MulAut.conj (PresentedGroup.mk {surfaceRelator g} y.left)
    (pointedAct g (ρ y.right) (PresentedGroup.mk {surfaceRelator g} v))
  rw [pointedAct_mk, MulAut.conj_apply]
  rfl

include hψ in
/-- **The Euler cocycle of a split bundle.** -/
theorem exists_eulerCocycle :
    ∃ (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2)
      (h : (Fin 1 → FreeOver ρ) → ℚ),
      π _ 2 z = bundleEuler hT ψ (closedAction ρ) ∧
      (∀ x : Fin 2 → G, iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z
        (SemidirectProduct.inr ∘ x) = 0) ∧
      (fun x => iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z
        (toClosed ρ ∘ x)) =
          formCochain ρ + inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h ∧
      h ![loopHom ρ (Multiplicative.ofAdd 1, 1)] = -2 := by
  obtain ⟨-, hc, ht, hk, s, c, z, hs, hfs, hz, rfl⟩ := hψ
  have hex : ∀ θ, ∃ n : ℤ, θ = wordTwist g ^ n * s ((pointedAct g).rangeRestrict θ) := fun θ => by
    have hm : θ * (s ((pointedAct g).rangeRestrict θ))⁻¹ ∈ (pointedAct g).rangeRestrict.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
    rw [hk, Subgroup.mem_zpowers_iff] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩
  choose m hm using hex
  have uniq : ∀ {θ : wordStabilizer g} {n : ℤ} {A : pointedGroup g},
      θ = wordTwist g ^ n * s A → (pointedAct g).rangeRestrict θ = A ∧ m θ = n := by
    intro θ n A hθ
    have hT1 : ((pointedAct g).rangeRestrict : wordStabilizer g →* pointedGroup g)
        (wordTwist g) = 1 := Subtype.ext pointedAct_wordTwist
    have hA : (pointedAct g).rangeRestrict θ = A := by
      rw [hθ, map_mul, map_zpow, hT1, one_zpow, one_mul, hs]
    refine ⟨hA, ?_⟩
    have h := (hm θ).symm.trans hθ
    rw [hA] at h
    exact (zpow_eq_zpow_iff_of_not_isOfFinOrder ht).1 (mul_right_cancel h)
  have hmul : ∀ a b, m (a * b) =
      m a + m b + c ((pointedAct g).rangeRestrict a) ((pointedAct g).rangeRestrict b) :=
    fun a b => by
      refine (uniq (A := (pointedAct g).rangeRestrict a * (pointedAct g).rangeRestrict b) ?_).2
      conv_lhs => rw [hm a, hm b]
      rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (s _) (wordTwist g ^ _),
        zpow_mul_comm_of_mem_center hc, mul_assoc (wordTwist g ^ _) (s _), hfs]
      simp only [mul_assoc]
  have htw : ∀ (n : ℤ) θ, m (wordTwist g ^ n * θ) = n + m θ := fun n θ =>
    (uniq (A := (pointedAct g).rangeRestrict θ) (by
      conv_lhs => rw [hm θ]
      rw [← mul_assoc, ← zpow_add])).2
  obtain ⟨lift, hl, hdef, hinr, hR⟩ := exists_bundleLift (mem_zpowers_of_twistKernel hT)
  let L : FreeOver ρ → wordStabilizer g := fun y => lift (toFreeBundle ρ y)
  let h : (Fin 1 → FreeOver ρ) → ℚ := fun y =>
    (fun y : FreeOver ρ => ((m (ρ y.right) : ℤ) : ℚ) - (m (L y) : ℤ)) (y 0)
  let h0 : (Fin 1 → SurfaceBundle (closedAction ρ)) → ℚ := fun y => (m (ρ (y 0).right) : ℤ)
  let z' : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 :=
    pullCocycle (pointMap hT (closedAction ρ)) z +
      toCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 1 2 h0
  have hval : ∀ x, iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z' x =
      (c (pointMap hT (closedAction ρ) (x 0)) (pointMap hT (closedAction ρ) (x 1)) : ℚ) +
        ((m (ρ (x 1).right) : ℚ) - m (ρ (x 0 * x 1).right) + m (ρ (x 0).right)) := fun x => by
    simp only [z', map_add]
    rw [iCocycles_pullCocycle, iCocycles_toCocycles, inhomogeneousCochains.d_def]
    exact congrArg₂ (· + ·) (hz _)
      (d_one_apply (fun y : SurfaceBundle (closedAction ρ) => ((m (ρ y.right) : ℤ) : ℚ)) x)
  refine ⟨z', h, ?_, fun x => ?_, funext fun x => ?_, ?_⟩
  · obtain ⟨z₁, hz₁, hz₁x⟩ := map_π (pointMap hT (closedAction ρ)) z
    rw [bundleEuler]
    refine Eq.trans ?_ hz₁.symm
    have e : z₁ = pullCocycle (pointMap hT (closedAction ρ)) z := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
      rw [iCocycles_pullCocycle]
      exact funext hz₁x
    simp only [z', map_add, e, add_eq_left]
    rw [TrivialCup.π_eq_zero_iff, show (ComplexShape.up ℕ).prev 2 = 1 from
      CochainComplex.prev_nat_succ 1]
    exact ⟨h0, rfl⟩
  · rw [hval]
    have e := hmul (ρ (x 0)) (ρ (x 1))
    simp only [Function.comp_apply, pointMap_inr, SemidirectProduct.mul_right,
      SemidirectProduct.right_inr, map_mul, e, closedAction, MonoidHom.comp_apply]
    push_cast
    ring
  · rw [hval]
    have hd : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h x =
        h ![x 1] - h ![x 0 * x 1] + h ![x 0] :=
      d_one_apply (fun y : FreeOver ρ => ((m (ρ y.right) : ℤ) : ℚ) - (m (L y) : ℤ)) x
    have e1 := hdef (toFreeBundle ρ (x 0)) (toFreeBundle ρ (x 1))
    rw [← map_mul] at e1
    have e2 := congrArg m e1
    rw [hmul, htw, rangeRestrict_lift ρ hT lift hl, rangeRestrict_lift ρ hT lift hl] at e2
    have e3 := congrArg (fun n : ℤ => (n : ℚ)) e2
    push_cast at e3
    rw [Pi.add_apply, hd]
    simp only [h, L, formCochain, Function.comp_apply, SemidirectProduct.mul_right,
      Matrix.cons_val_zero, toFreeBundle_left, toFreeBundle_right,
      show (toClosed ρ (x 0) * toClosed ρ (x 1)).right = (x 0).right * (x 1).right from rfl,
      show (toClosed ρ (x 0)).right = (x 0).right from rfl,
      show (toClosed ρ (x 1)).right = (x 1).right from rfl] at e3 ⊢
    linarith
  · have e : toFreeBundle ρ (SemidirectProduct.inl (surfaceRelator g)) =
        SemidirectProduct.inl (surfaceRelator g) := SemidirectProduct.ext rfl (map_one ρ)
    simp only [h, L, Matrix.cons_val_zero, loopHom_generator, e, hR, SemidirectProduct.right_inl,
      map_one]
    rw [← mul_one (wordTwist g ^ (2 : ℤ)), htw]
    push_cast
    ring

include hψ in
/-- **The kappa classes of a split bundle.** -/
theorem exists_splitKappa
    {B : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G)
        (MonoidHom.snd (Multiplicative ℤ) G) (loopHom ρ)}
    (hB : ∀ x, (B.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1)) :
    (∀ n, ∃ κ, IsKappaIntegral SemidirectProduct.rightHom
        (bundleEuler hT ψ (closedAction ρ)) g n κ) ∧
      ∀ i, ∃ w : cocycles (Rep.trivial ℚ G ℚ) (2 * (i + 1)),
        IsKappaIntegral SemidirectProduct.rightHom (bundleEuler hT ψ (closedAction ρ))
          g (i + 1) (π _ _ w) ∧
        ∀ x, iCocycles (Rep.trivial ℚ G ℚ) (2 * (i + 1)) w x =
          -pullCochain (B.fill (2 * (i + 1))) (powCochain (formCochain ρ) (i + 1)) x := by
  obtain ⟨z, h, hπ, hsec, hU, hloop⟩ := exists_eulerCocycle ρ hT hψ
  set e := iCocycles (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 z with he
  let φ : ∀ n, Rep.free ℚ G (Fin n → G) ⟶
      Rep.free ℚ G (Fin (n + 2) → SurfaceBundle (closedAction ρ)) :=
    fun n => (-1 : ℚ) • B.transfer (toClosed ρ) SemidirectProduct.inr n
  have hr := rightHom_comp_toClosed ρ
  have hs : (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* G).comp
      SemidirectProduct.inr = MonoidHom.id G := SemidirectProduct.rightHom_comp_inr
  have hrj := toClosed_comp_loopHom ρ
  have hφ₀ : φ 0 ≫ inducedBarD ℚ (SemidirectProduct.rightHom :
      SurfaceBundle (closedAction ρ) →* G) 1 = 0 := by
    simp only [φ, Linear.smul_comp, B.transfer_zero hr hs hrj, smul_zero]
  have hφ : ∀ n, φ (n + 1) ≫ inducedBarD ℚ (SemidirectProduct.rightHom :
      SurfaceBundle (closedAction ρ) →* G) (n + 2) = barComplex.d ℚ G n ≫ φ n := fun n => by
    simp only [φ, Linear.smul_comp, Linear.comp_smul, B.transfer_comm hr hs hrj]
  have hT' := isTransfer_homChains φ hφ₀ hφ
  have hval : ∀ {n} (f : (Fin (n + 2) → SurfaceBundle (closedAction ρ)) → ℚ),
      (∀ x : Fin (n + 2) → G, f (SemidirectProduct.inr ∘ x) = 0) → ∀ x,
      chainEval f (homChains φ n x) =
        -((-1 : ℚ) ^ n * pullCochain (B.fill n) (fun y => f (toClosed ρ ∘ y)) x) := fun f hf x => by
    rw [chainEval_homChains, pullCochain_smul, B.pullCochain_transfer f hf]
    simp
  have hde : inhomogeneousCochains.d (Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ) 2 e = 0 :=
    TrivialCup.d_iCocycles z
  have hdω : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2 (formCochain ρ) = 0 := by
    have h2 : formCochain ρ = (fun x => e (toClosed ρ ∘ x)) -
        inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 1 h := by
          rw [hU, add_sub_cancel_right]
    rw [h2, map_sub, d_comp_hom, hde]
    funext x
    change (0 : ℚ) - _ = 0
    exact sub_eq_zero.2 (d_d_apply (Rep.trivial ℚ (FreeOver ρ) ℚ) h x).symm
  have hv : IsFibreValue SemidirectProduct.rightHom (bundleEuler hT ψ (closedAction ρ))
      (homChains φ 0 ![]) (2 - 2 * (g : ℚ)) := by
    refine ⟨hT'.1 _, z, hπ, ?_⟩
    rw [hval e hsec, hU, pullCochain_fun_add, pow_zero, one_mul, Pi.add_apply,
      pullCochain_fill_form ρ hB hdω, B.pullCochain_fill_zero]
    change -(_ + evalChain _ ((B.loop 0).hom (gen ℚ ![]))) = _
    rw [hB, evalChain_single, one_mul,
      show (loopHom ρ ∘ ![((Multiplicative.ofAdd (1 : ℤ)), (1 : G))]) =
        ![loopHom ρ (Multiplicative.ofAdd 1, 1)] from funext fun i => by fin_cases i; rfl, hloop]
    ring
  refine ⟨fun n => ?_, fun i => ?_⟩
  · obtain ⟨b, hb⟩ := hT'.exists_isTransferIntegral (n := 2 * n)
      (cupPow (bundleEuler hT ψ (closedAction ρ)) n)
    exact ⟨b, _, hv, hb⟩
  · obtain ⟨f, hfπ, hf⟩ := exists_powCocycle z (i + 1)
    obtain ⟨w, hw⟩ := exists_cocycle_pullCochain
      (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* G) (hφ (2 * (i + 1))) f
    obtain ⟨H, hH, hHC, -⟩ := exists_powCochain_eq_add_d (k := ℚ) (φ := loopHom ρ)
      (e := fun x => e (toClosed ρ ∘ x)) (by rw [d_comp_hom, hde]; rfl) hdω hU
      (fun y => by
        change e (toClosed ρ ∘ loopHom ρ ∘ y) = 0
        rw [show toClosed ρ ∘ loopHom ρ ∘ y =
          SemidirectProduct.inr ∘ (fun k => (y k).2) from funext fun k =>
            DFunLike.congr_fun hrj (y k)]
        exact hsec _)
      (formCochain_loopHom ρ) (i + 1)
    have hfill : pullCochain (B.fill (2 * (i + 1)))
        (inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) (2 * (i + 1) + 1) H) +
        inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) (2 * i + 1)
          (pullCochain (B.fill (2 * i + 1)) H) = 0 := by
      refine (B.pullCochain_fill_succ (2 * i + 1) H).trans ?_
      refine (congrArg (pullCochain (B.loop (2 * i + 1 + 1)))
        (funext fun x => hHC (Nat.succ_pos i) x)).trans ?_
      exact pullCochain_zero _
    let w' : cocycles (Rep.trivial ℚ G ℚ) (2 * (i + 1)) :=
      w - toCocycles (Rep.trivial ℚ G ℚ) (2 * i + 1) (2 * (i + 1))
        (pullCochain (B.fill (2 * i + 1)) H)
    have hw'π : π _ (2 * (i + 1)) w' = π _ _ w := by
      have h0 : π (Rep.trivial ℚ G ℚ) (2 * (i + 1)) (toCocycles (Rep.trivial ℚ G ℚ) (2 * i + 1)
          (2 * (i + 1)) (pullCochain (B.fill (2 * i + 1)) H)) = 0 := by
        rw [TrivialCup.π_eq_zero_iff, show (ComplexShape.up ℕ).prev (2 * (i + 1)) = 2 * i + 1 from
          CochainComplex.prev_nat_succ (2 * i + 1)]
        exact ⟨_, rfl⟩
      rw [map_sub, h0, sub_zero]
    refine ⟨w', ⟨_, hv, hT', f, w, by rw [hfπ, hπ], hw'π.symm, fun x => ?_⟩, fun x => ?_⟩
    · rw [hw, chainEval_homChains]
    have hw' : iCocycles (Rep.trivial ℚ G ℚ) (2 * (i + 1)) w x =
        -pullCochain (B.fill (2 * (i + 1)))
          (powCochain (fun y => e (toClosed ρ ∘ y)) (i + 1)) x := by
      rw [hw, ← chainEval_homChains, hf, hval _ (powCochain_comp_eq_zero hsec (i + 1)) x,
        Even.neg_one_pow ⟨i + 1, by omega⟩, one_mul,
        funext (powCochain_comp (toClosed ρ) e (i + 1))]
    have hf2 := congrFun hfill x
    simp only [w', map_sub, Pi.sub_apply]
    rw [hw', hH, pullCochain_fun_add, iCocycles_toCocycles,
      show (inhomogeneousCochains (Rep.trivial ℚ G ℚ)).d (2 * i + 1) (2 * (i + 1)) =
        inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) (2 * i + 1) from
          inhomogeneousCochains.d_def _ _]
    simp only [Pi.add_apply, Pi.zero_apply] at hf2 ⊢
    linarith

end StableMappingClass.Kappa
