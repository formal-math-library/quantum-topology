/-
The kappa classes are additive under boundary sums.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BlockSum
import Canon.Lemmas.StableMappingClass.Kappa.ClosedClass

/-!
# Additivity of the kappa classes

Over the product of two stabilisers the fillings of the two pieces and a chain in the free group
on the two loops fill the loop of the boundary sum.  The intersection form restricts to the forms
of the pieces and vanishes on that chain, so the pull-back of a kappa class along the boundary sum
is the sum of those of the pieces.

## Main results

* `StableMappingClass.Kappa.map_blockSum_closedKappa`: the additivity.
-/

open CategoryTheory Finsupp Rep groupCohomology
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer form expo Homology)

noncomputable section

namespace StableMappingClass.Kappa

variable {a b : ℕ}

/-- An injection of handles keeps the form. -/
theorem form_mapDomain {c d : ℕ} {σ : Fin c → Fin d} (hσ : Function.Injective σ)
    (u v : Homology c) :
    form (Finsupp.mapDomain (Sum.map σ σ) u) (Finsupp.mapDomain (Sum.map σ σ) v) = form u v := by
  have h : (form (g := d)).compl₁₂ (Finsupp.lmapDomain ℤ ℤ (Sum.map σ σ))
      (Finsupp.lmapDomain ℤ ℤ (Sum.map σ σ)) = form (g := c) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring ?_)
    rcases p with p | p <;> rcases q with q | q <;>
      simp [Surface.Johnson.form_single, Surface.Johnson.J_entries, hσ.eq_iff]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- Composed pull-backs. -/
theorem map_map_apply {G H L : Type} [Group G] [Group H] [Group L] (f : G →* H) (f' : H →* L)
    {n : ℕ} (x : groupCohomology (Rep.trivial ℚ L ℚ) n) :
    groupCohomology.map (A := Rep.trivial ℚ H ℚ) (B := Rep.trivial ℚ G ℚ) f (𝟙 _) n
        (groupCohomology.map (A := Rep.trivial ℚ L ℚ) (B := Rep.trivial ℚ H ℚ) f' (𝟙 _) n x) =
      groupCohomology.map (A := Rep.trivial ℚ L ℚ) (B := Rep.trivial ℚ G ℚ) (f'.comp f) (𝟙 _)
        n x := by
  induction x using groupCohomology_induction_on with
  | h z =>
  obtain ⟨z₁, h₁, h₁x⟩ := map_π f' z
  obtain ⟨z₂, h₂, h₂x⟩ := map_π f z₁
  obtain ⟨z₃, h₃, h₃x⟩ := map_π (f'.comp f) z
  refine (congrArg _ h₁).trans (h₂.trans (Eq.trans ?_ h₃.symm))
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
  funext x
  rw [h₂x, h₁x, h₃x]
  rfl

variable (a b)

/-- The action on the first piece. -/
abbrev leftAction : wordStabilizer a × wordStabilizer b →* wordStabilizer a :=
  MonoidHom.fst _ _

/-- The action on the second piece. -/
abbrev rightAction : wordStabilizer a × wordStabilizer b →* wordStabilizer b :=
  MonoidHom.snd _ _

/-- The first piece inside the boundary sum. -/
def leftPiece : FreeOver (leftAction a b) →* FreeOver (blockSum a b) :=
  SemidirectProduct.map (leftBlock a b) (MonoidHom.id _) fun θ =>
    MonoidHom.ext fun v => (blockSum_leftBlock θ v).symm

/-- The second piece inside the boundary sum. -/
def rightPiece : FreeOver (rightAction a b) →* FreeOver (blockSum a b) :=
  SemidirectProduct.map (rightBlock a b) (MonoidHom.id _) fun θ =>
    MonoidHom.ext fun v => (blockSum_rightBlock θ v).symm

/-- The free group on the two loops, times the base. -/
abbrev TwoLoops : Type := FreeGroup Bool × (wordStabilizer a × wordStabilizer b)

/-- The map of the two loops to the boundary sum. -/
def loopsPiece : TwoLoops a b →* FreeOver (blockSum a b) :=
  MonoidHom.mk'
    (fun x => ⟨FreeGroup.lift (fun i : Bool => if i then leftBlock a b (surfaceRelator a)
      else rightBlock a b (surfaceRelator b)) x.1, x.2⟩) fun x y => by
    have hfix : ∀ v, (blockSum a b x.2 : MulAut (FreeGroup (Fin (a + b) ⊕ Fin (a + b))))
        (FreeGroup.lift (fun i : Bool => if i then leftBlock a b (surfaceRelator a)
          else rightBlock a b (surfaceRelator b)) v) =
        FreeGroup.lift (fun i : Bool => if i then leftBlock a b (surfaceRelator a)
          else rightBlock a b (surfaceRelator b)) v := fun v => by
      refine DFunLike.congr_fun (FreeGroup.ext_hom
        ((blockSum a b x.2 : MulAut (FreeGroup (Fin (a + b) ⊕ Fin (a + b)))).toMonoidHom.comp
          (FreeGroup.lift fun i : Bool => if i then leftBlock a b (surfaceRelator a)
            else rightBlock a b (surfaceRelator b)))
        (FreeGroup.lift fun i : Bool => if i then leftBlock a b (surfaceRelator a)
          else rightBlock a b (surfaceRelator b)) fun i => ?_) v
      have h1 : (x.2.1 : MulAut (FreeGroup (Fin a ⊕ Fin a))) (surfaceRelator a) =
          surfaceRelator a := x.2.1.2
      have h2 : (x.2.2 : MulAut (FreeGroup (Fin b ⊕ Fin b))) (surfaceRelator b) =
          surfaceRelator b := x.2.2.2
      cases i <;> simp [h1, h2]
    refine SemidirectProduct.ext ?_ rfl
    simp only [SemidirectProduct.mul_left, Prod.fst_mul, map_mul]
    exact congrArg (_ * ·) (hfix _).symm

variable {a b}

/-- The form restricts to the first piece. -/
theorem formCochain_leftPiece (x : Fin 2 → FreeOver (leftAction a b)) :
    formCochain (blockSum a b) (leftPiece a b ∘ x) = formCochain (leftAction a b) x := by
  simp [formCochain, leftPiece, expo_leftBlock, form_mapDomain (Fin.castAdd_injective a b)]

/-- The form restricts to the second piece. -/
theorem formCochain_rightPiece (x : Fin 2 → FreeOver (rightAction a b)) :
    formCochain (blockSum a b) (rightPiece a b ∘ x) = formCochain (rightAction a b) x := by
  simp [formCochain, rightPiece, expo_rightBlock, form_mapDomain (Fin.natAdd_injective b a)]

/-- The form vanishes on the two loops. -/
theorem formCochain_loopsPiece (x : Fin 2 → TwoLoops a b) :
    formCochain (blockSum a b) (loopsPiece a b ∘ x) = 0 := by
  have h : ∀ v : FreeGroup Bool, expo (FreeGroup.lift (fun i : Bool =>
      if i then leftBlock a b (surfaceRelator a) else rightBlock a b (surfaceRelator b)) v) = 0 :=
    fun v => by
      induction v using FreeGroup.induction_on with
      | C1 => simp
      | of i => cases i <;> simp [expo_leftBlock, expo_rightBlock, expo_surfaceRelator]
      | inv_of i ih => rw [map_inv, Surface.Johnson.expo_inv, ih, neg_zero]
      | mul v w hv hw => rw [map_mul, Surface.Johnson.expo_mul, hv, hw, add_zero]
  change ((form (expo (FreeGroup.lift _ (x 0).1)) _ : ℤ) : ℚ) = 0
  rw [h, map_zero, LinearMap.zero_apply, Int.cast_zero]

/-- Powers of the loop in the two pieces. -/
def loopWord (v : FreeGroup Bool) :
    Multiplicative ℤ × (wordStabilizer a × wordStabilizer b) →* TwoLoops a b :=
  MonoidHom.prodMap (zpowersHom _ v) (MonoidHom.id _)

/-- The loop of the boundary sum through the two loops. -/
theorem loopsPiece_comp_loopWord :
    (loopsPiece a b).comp (loopWord (FreeGroup.of true * FreeGroup.of false)) =
        loopHom (blockSum a b) ∧
      (loopsPiece a b).comp (loopWord (FreeGroup.of true)) =
        (leftPiece a b).comp (loopHom (leftAction a b)) ∧
      (loopsPiece a b).comp (loopWord (FreeGroup.of false)) =
        (rightPiece a b).comp (loopHom (rightAction a b)) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine MonoidHom.ext fun x => SemidirectProduct.ext ?_ rfl
  · change FreeGroup.lift _ ((FreeGroup.of true * FreeGroup.of false) ^ x.1.toAdd) =
      surfaceRelator (a + b) ^ x.1.toAdd
    rw [map_zpow, surfaceRelator_blocks]
    simp
  · change FreeGroup.lift _ (FreeGroup.of true ^ x.1.toAdd) =
      leftBlock a b (surfaceRelator a ^ x.1.toAdd)
    simp
  · change FreeGroup.lift _ (FreeGroup.of false ^ x.1.toAdd) =
      rightBlock a b (surfaceRelator b ^ x.1.toAdd)
    simp

/-- **The filling of the boundary sum** from fillings of the pieces. -/
theorem exists_sumChains : ∃
    (Ba : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver (leftAction a b) →* _)
      (MonoidHom.snd (Multiplicative ℤ) _) (loopHom (leftAction a b)))
    (Bb : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver (rightAction a b) →* _)
      (MonoidHom.snd (Multiplicative ℤ) _) (loopHom (rightAction a b)))
    (B : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver (blockSum a b) →* _)
      (MonoidHom.snd (Multiplicative ℤ) _) (loopHom (blockSum a b))),
    (∀ x, (Ba.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1)) ∧
    (∀ x, (Bb.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1)) ∧
    (∀ x, (B.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1)) ∧
    ∀ (n i : ℕ) (h : 2 * i + 2 = n + 2) x,
      pullCochain (B.fill n)
          (fun y => powCochain (formCochain (blockSum a b)) i fun k => y (Fin.cast h k)) x =
        pullCochain (Ba.fill n)
            (fun y => powCochain (formCochain (leftAction a b)) i fun k => y (Fin.cast h k)) x +
          pullCochain (Bb.fill n)
            (fun y => powCochain (formCochain (rightAction a b)) i
              fun k => y (Fin.cast h k)) x := by
  let G := wordStabilizer a × wordStabilizer b
  let pC : Multiplicative ℤ × G →* G := MonoidHom.snd _ _
  have hpC : Function.Surjective pC := fun x => ⟨(1, x), rfl⟩
  obtain ⟨L, hL₀, hL⟩ := exists_loopMap (k := ℚ) hpC (fun i hi => isZero_groupHomology_ker_snd hi)
    (c := (Multiplicative.ofAdd 1, 1)) rfl
    (fun e => Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm))
  obtain ⟨ba, hba, -⟩ := exists_boundary_loop (leftAction a b)
  obtain ⟨bb, hbb, -⟩ := exists_boundary_loop (rightAction a b)
  have hone : ∀ {U : Type} [Group U] (j : Multiplicative ℤ × G →* U) (x : Fin 0 → G),
      (inducedBarMap ℚ j 1).hom ((L 0).hom (gen ℚ x)) =
        single ![j (Multiplicative.ofAdd 1, 1)] (.single 1 1) := fun j x => by
    rw [hL₀, inducedBarMap_single]
    congr 1
    funext i
    fin_cases i
    rfl
  obtain ⟨Sa, hSa₀, hSa⟩ := exists_filling (W := FreeOver (leftAction a b))
    SemidirectProduct.rightHom_surjective (fun i hi => isZero_groupHomology_ker_rightHom _ hi)
    (rightHom_comp_loopHom _) L hL fun x => ⟨ba, hba.trans (by rw [hone, loopHom_generator])⟩
  obtain ⟨Sb, hSb₀, hSb⟩ := exists_filling (W := FreeOver (rightAction a b))
    SemidirectProduct.rightHom_surjective (fun i hi => isZero_groupHomology_ker_rightHom _ hi)
    (rightHom_comp_loopHom _) L hL fun x => ⟨bb, hbb.trans (by rw [hone, loopHom_generator])⟩
  obtain ⟨η, hη₀, hη⟩ := exists_filling (W := G) Function.surjective_id
    (fun i hi => isZero_groupHomology_ker_id G hi) (MonoidHom.id_comp pC) L hL fun x => by
      refine ⟨single ![1, 1] (.single 1 1), ?_⟩
      rw [hone, inducedBarD_pair]
      simp [pC]
  -- the chain in the two loops
  let pW : TwoLoops a b →* G := MonoidHom.snd _ _
  let iw : FreeGroup Bool → Multiplicative ℤ × G →* TwoLoops a b := loopWord
  let Φ : ∀ n, Rep.free ℚ G (Fin n → G) ⟶ Rep.free ℚ G (Fin (n + 1) → TwoLoops a b) := fun n =>
    L n ≫ inducedBarMap ℚ (iw (FreeGroup.of true * FreeGroup.of false)) (n + 1) -
      L n ≫ inducedBarMap ℚ (iw (FreeGroup.of true)) (n + 1) -
      L n ≫ inducedBarMap ℚ (iw (FreeGroup.of false)) (n + 1)
  have hiw : ∀ v, pW.comp (iw v) = pC := fun v => rfl
  have hΦ : ∀ n, Φ (n + 1) ≫ inducedBarD ℚ pW (n + 1) = barComplex.d ℚ G n ≫ Φ n := fun n => by
    simp only [Φ, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      inducedBarMap_comm ℚ (hiw _)]
    simp only [← Category.assoc, hL]
  obtain ⟨P, hP₀, hP⟩ := exists_filling_of_chainMap (pW := pW) (fun x => ⟨(1, x), rfl⟩)
    (fun i hi => isZero_groupHomology_freeGroup ℚ
      ((MonoidHom.ofInjective (f := MonoidHom.inl (FreeGroup Bool) G) fun _ _ h =>
        congrArg Prod.fst h).trans (MulEquiv.subgroupCongr (by
          ext x
          exact ⟨fun ⟨n, hn⟩ => hn ▸ rfl, fun h =>
            ⟨x.1, Prod.ext rfl (MonoidHom.mem_ker.1 h).symm⟩⟩))) hi) Φ hΦ fun x => by
      refine ⟨-single ![(FreeGroup.of true, 1), (FreeGroup.of false, 1)] (.single 1 1), ?_⟩
      rw [map_neg, inducedBarD_pair]
      simp only [Φ, Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply, hone]
      simp [iw, pW, loopWord]
      abel
  obtain ⟨e₁, e₂, e₃⟩ := loopsPiece_comp_loopWord (a := a) (b := b)
  have hl : ∀ n, L n ≫ inducedBarMap ℚ (loopHom (blockSum a b)) (n + 1) =
      L n ≫ inducedBarMap ℚ (loopHom (leftAction a b)) (n + 1) ≫
          inducedBarMap ℚ (leftPiece a b) (n + 1) +
        L n ≫ inducedBarMap ℚ (loopHom (rightAction a b)) (n + 1) ≫
          inducedBarMap ℚ (rightPiece a b) (n + 1) +
        Φ n ≫ inducedBarMap ℚ (loopsPiece a b) (n + 1) := fun n => by
    simp only [Φ, Preadditive.sub_comp, Category.assoc, inducedBarMap_comp, iw, e₁, e₂, e₃]
    abel
  have hA : (SemidirectProduct.rightHom : FreeOver (blockSum a b) →* G).comp (leftPiece a b) =
      SemidirectProduct.rightHom := rfl
  have hB : (SemidirectProduct.rightHom : FreeOver (blockSum a b) →* G).comp (rightPiece a b) =
      SemidirectProduct.rightHom := rfl
  have hC : (SemidirectProduct.rightHom : FreeOver (blockSum a b) →* G).comp (loopsPiece a b) =
      pW := rfl
  let S : ∀ n, Rep.free ℚ G (Fin n → G) ⟶ Rep.free ℚ G (Fin (n + 2) → FreeOver (blockSum a b)) :=
    fun n => Sa n ≫ inducedBarMap ℚ (leftPiece a b) (n + 2) +
      Sb n ≫ inducedBarMap ℚ (rightPiece a b) (n + 2) +
      P n ≫ inducedBarMap ℚ (loopsPiece a b) (n + 2)
  have hS₀ : S 0 ≫ inducedBarD ℚ SemidirectProduct.rightHom 1 =
      L 0 ≫ inducedBarMap ℚ (loopHom (blockSum a b)) 1 := by
    simp only [S, Preadditive.add_comp, Category.assoc, inducedBarMap_comm ℚ hA,
      inducedBarMap_comm ℚ hB, inducedBarMap_comm ℚ hC]
    simp only [← Category.assoc, hSa₀, hSb₀, hP₀]
    rw [hl 0, Category.assoc, Category.assoc]
  have hS : ∀ n, S (n + 1) ≫ inducedBarD ℚ SemidirectProduct.rightHom (n + 2) +
      barComplex.d ℚ G n ≫ S n =
        L (n + 1) ≫ inducedBarMap ℚ (loopHom (blockSum a b)) (n + 2) := fun n => by
    simp only [S, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      inducedBarMap_comm ℚ hA, inducedBarMap_comm ℚ hB, inducedBarMap_comm ℚ hC]
    rw [hl (n + 1), ← Category.assoc (L (n + 1)), ← Category.assoc (L (n + 1)) _
      (inducedBarMap ℚ (rightPiece a b) (n + 1 + 1)), ← hSa n, ← hSb n, ← hP n]
    simp only [Preadditive.add_comp, Category.assoc]
    abel
  refine ⟨⟨L, Sa, η, hSa₀, hSa, hη₀, hη⟩, ⟨L, Sb, η, hSb₀, hSb, hη₀, hη⟩,
    ⟨L, S, η, hS₀, hS, hη₀, hη⟩, hL₀, hL₀, hL₀, fun n i h x => ?_⟩
  have hP' : pullCochain (P n) (fun y => powCochain (formCochain (blockSum a b)) i
      fun k => (loopsPiece a b ∘ y) (Fin.cast h k)) = 0 := by
    rw [← pullCochain_zero (P n)]
    congr 1
    funext y
    exact powCochain_comp_eq_zero formCochain_loopsPiece i fun k => y (Fin.cast h k)
  simp only [S, pullCochain_add, Pi.add_apply, pullCochain_comp_inducedBarMap]
  rw [hP', Pi.zero_apply, add_zero]
  refine congrArg₂ (· + ·) (congrFun (congrArg _ (funext fun y => ?_)) x)
    (congrFun (congrArg _ (funext fun y => ?_)) x)
  · exact (powCochain_comp (leftPiece a b) _ i fun k => y (Fin.cast h k)).trans
      (by rw [funext formCochain_leftPiece])
  · exact (powCochain_comp (rightPiece a b) _ i fun k => y (Fin.cast h k)).trans
      (by rw [funext formCochain_rightPiece])

/-- **The kappa classes are additive** under boundary sums. -/
theorem map_blockSum_closedKappa (ha : 2 ≤ a) (hb : 2 ≤ b) (hTa : Closing.TwistKernel a)
    (hTb : Closing.TwistKernel b) (hTab : Closing.TwistKernel (a + b))
    {ψa : groupCohomology (Rep.trivial ℚ (pointedGroup a) ℚ) 2}
    {ψb : groupCohomology (Rep.trivial ℚ (pointedGroup b) ℚ) 2}
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup (a + b)) ℚ) 2}
    (hψa : IsExtensionClass (pointedAct a).rangeRestrict (wordTwist a) ψa)
    (hψb : IsExtensionClass (pointedAct b).rangeRestrict (wordTwist b) ψb)
    (hψ : IsExtensionClass (pointedAct (a + b)).rangeRestrict (wordTwist (a + b)) ψ) (i : ℕ)
    {Ka : groupCohomology (Rep.trivial ℚ (Closing.closedGroup a) ℚ) (2 * (i + 1))}
    {Kb : groupCohomology (Rep.trivial ℚ (Closing.closedGroup b) ℚ) (2 * (i + 1))}
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup (a + b)) ℚ) (2 * (i + 1))}
    (hKa : IsKappaIntegral (pointedProj a) ψa a (i + 1) Ka)
    (hKb : IsKappaIntegral (pointedProj b) ψb b (i + 1) Kb)
    (hK : IsKappaIntegral (pointedProj (a + b)) ψ (a + b) (i + 1) K) :
    groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (blockSum a b) (𝟙 _) _
        (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          ((pointedProj (a + b)).comp (pointedAct (a + b)).rangeRestrict) (𝟙 _) _ K) =
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer a) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (leftAction a b) (𝟙 _) _
          (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup a) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
            ((pointedProj a).comp (pointedAct a).rangeRestrict) (𝟙 _) _ Ka) +
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer b) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (rightAction a b) (𝟙 _) _
          (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup b) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer b) ℚ)
            ((pointedProj b).comp (pointedAct b).rangeRestrict) (𝟙 _) _ Kb) := by
  obtain ⟨Ba, Bb, B, hBa, hBb, hB, hsum⟩ := exists_sumChains (a := a) (b := b)
  obtain ⟨wa, hwa, hwax⟩ := (exists_splitKappa (leftAction a b) hTa hψa hBa).2 i
  obtain ⟨wb, hwb, hwbx⟩ := (exists_splitKappa (rightAction a b) hTb hψb hBb).2 i
  obtain ⟨w, hw, hwx⟩ := (exists_splitKappa (blockSum a b) hTab hψ hB).2 i
  have hsumw : w = wa + wb := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ (2 * (i + 1)))).1 inferInstance
    rw [map_add]
    funext x
    rw [Pi.add_apply, hwx, hwax, hwbx, ← neg_add, neg_inj]
    exact hsum (2 * (i + 1)) (i + 1) rfl x
  rw [map_map_apply, map_map_apply, map_map_apply]
  refine ((eq_map_closedKappa (by omega) hTab hK (closedAction (blockSum a b)) hw).symm.trans
    ?_).trans (congrArg₂ (· + ·) (eq_map_closedKappa ha hTa hKa (closedAction (leftAction a b)) hwa)
      (eq_map_closedKappa hb hTb hKb (closedAction (rightAction a b)) hwb))
  rw [hsumw, map_add]

end StableMappingClass.Kappa
