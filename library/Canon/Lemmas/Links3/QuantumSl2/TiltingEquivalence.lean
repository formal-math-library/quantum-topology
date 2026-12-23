/-
Every tilting module of the restricted quantum group of `sl₂` is given by matrices.
-/
import Canon.Lemmas.Links3.QuantumSl2.TiltingFunctor
import Canon.Lemmas.Tilting.RankOneExistence

/-!
# Tilting modules as retracts of sums of tensor powers

Every tilting module of the restricted quantum group of `sl₂` is a retract of a finite direct sum of
tensor powers of the fundamental module.  So the functor from tilting modules given by matrices to
representations is an equivalence onto the tilting modules.

## Main results

* `Published3.QuantumSl2.isPowerSummand_of_isTilting`: tilting modules are such retracts.
-/

noncomputable section

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The weights of the tensor power `V^(⊗ n)` are `n, n - 2, n - 4, …`. -/
theorem wt_tensorPow (n : ℕ) :
    (∃ i, (BraidRep.tensorPow (LusztigModule.std q) n).obj.wt i = n) ∧
      ∀ i, ∃ m : ℕ, (BraidRep.tensorPow (LusztigModule.std q) n).obj.wt i + 2 * m = n := by
  induction n with
  | zero => exact ⟨⟨(), rfl⟩, fun _ => ⟨0, rfl⟩⟩
  | succ n ih =>
    obtain ⟨⟨i, hi⟩, h⟩ := ih
    refine ⟨⟨((0 : Fin 2), i), ?_⟩, fun ⟨a, j⟩ => ?_⟩
    · change 1 + _ = _
      rw [hi]
      push_cast
      ring
    · obtain ⟨m, hm⟩ := h j
      have ha : ∀ a : Fin 2, (LusztigModule.std q).obj.wt a = 1 ∨
          (LusztigModule.std q).obj.wt a = -1 := fun a => by
        fin_cases a
        exacts [Or.inl rfl, Or.inr rfl]
      change ∃ m : ℕ, (LusztigModule.std q).obj.wt a + _ + 2 * _ = _
      push_cast
      rcases ha a with h1 | h1
      · exact ⟨m, by rw [h1, add_assoc, hm, add_comm]⟩
      · refine ⟨m + 1, ?_⟩
        rw [h1, ← hm]
        push_cast
        ring

variable [Algebra ℚ k]

/-- The tensor power `V^(⊗ n)` as a representation. -/
def power (q : kˣ) (n : ℕ) : Hopf.FDRep k (Restricted q) :=
  ((toRep q).obj ⟨_, isTilting_tensorPow q n⟩).obj

/-- The representation `M` is a retract of a finite direct sum of tensor powers of the fundamental
module. -/
def IsPowerSummand (M : Hopf.FDRep k (Restricted q)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℕ) (i : ∀ j, M ⟶ power q (a j))
    (p : ∀ j, power q (a j) ⟶ M), ∑ j, i j ≫ p j = 𝟙 M

/-- Retracts of retracts of sums of tensor powers. -/
theorem IsPowerSummand.of_retract {M N : Hopf.FDRep k (Restricted q)} (hN : IsPowerSummand N)
    (i : M ⟶ N) (p : N ⟶ M) (h : i ≫ p = 𝟙 M) : IsPowerSummand M := by
  obtain ⟨J, _, a, i', p', h'⟩ := hN
  refine ⟨J, inferInstance, a, fun j => i ≫ i' j, fun j => p' j ≫ p, ?_⟩
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, h', Category.id_comp, h]

/-- Tensor powers are retracts of themselves. -/
theorem isPowerSummand_power (n : ℕ) : IsPowerSummand (power q n) :=
  ⟨Unit, inferInstance, fun _ => n, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩

/-- Direct sums. -/
theorem IsPowerSummand.prod {M N : Hopf.FDRep k (Restricted q)} (hM : IsPowerSummand M)
    (hN : IsPowerSummand N) : IsPowerSummand (Hopf.FDRep.prod M N) := by
  obtain ⟨J, _, a, i, p, h⟩ := hM
  obtain ⟨J', _, a', i', p', h'⟩ := hN
  let fst : Hopf.FDRep.prod M N ⟶ M := ⟨_, Hopf.isRepHom_fst M.ρ N.ρ⟩
  let snd : Hopf.FDRep.prod M N ⟶ N := ⟨_, Hopf.isRepHom_snd M.ρ N.ρ⟩
  let inl : M ⟶ Hopf.FDRep.prod M N := ⟨_, Hopf.isRepHom_inl M.ρ N.ρ⟩
  let inr : N ⟶ Hopf.FDRep.prod M N := ⟨_, Hopf.isRepHom_inr M.ρ N.ρ⟩
  refine ⟨J ⊕ J', inferInstance, Sum.elim a a', fun j => match j with
    | .inl j => fst ≫ i j
    | .inr j => snd ≫ i' j, fun j => match j with
    | .inl j => p j ≫ inl
    | .inr j => p' j ≫ inr, ?_⟩
  have h1 (j : J) : (fst ≫ i j) ≫ p j ≫ inl = fst ≫ (i j ≫ p j) ≫ inl := by
    simp only [Category.assoc]
  have h2 (j : J') : (snd ≫ i' j) ≫ p' j ≫ inr = snd ≫ (i' j ≫ p' j) ≫ inr := by
    simp only [Category.assoc]
  refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => h1 j)
    (Finset.sum_congr rfl fun j _ => h2 j)).trans ?_)
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp, h, h', Category.id_comp, Category.id_comp]
  exact Hopf.FDRep.hom_ext (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))

/-- **Tilting modules are retracts of sums of tensor powers** of the fundamental module. -/
theorem isPowerSummand_of_isTilting {M : Hopf.FDRep k (Restricted q)}
    (hM : Tilting.isTilting (CartanDatum.typeA 1) q M) : IsPowerSummand M := by
  refine Tilting.isTilting_induction _ q IsPowerSummand (fun M hs => ?_) (fun x M hM => ?_)
    (fun _ _ => .prod) (fun M N ⟨e⟩ h => h.of_retract e.inv e.hom e.inv_hom_id) M hM
  · exact ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, fun j => j.elim,
      Hopf.FDRep.hom_ext (LinearMap.ext fun v => hs.elim _ _)⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x = fun _ => (n : ℤ) :=
      ⟨(x 0).toNat, funext fun i => by
        rw [Subsingleton.elim i 0, Int.toNat_of_nonneg
          (Tilting.isDominant_of_isIndecomposableTilting _ q hM 0)]⟩
    subst hn
    let X : TiltingCat q := ⟨_, isTilting_tensorPow q n⟩
    have hw := isLusztigAction_action X
    obtain ⟨⟨i, hi⟩, hle⟩ := wt_tensorPow (q := q) n
    have h1 : RestrictedUq.weightSpace (power q n).ρ (fun _ => (n : ℤ)) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, hi ▸ hw.single_mem i, fun h => one_ne_zero
        ((Pi.single_eq_same (M := fun _ => k) i 1).symm.trans (congrFun h i))⟩
    have h2 (y : Fin 1 → ℤ) (hy : RestrictedUq.weightSpace (power q n).ρ y ≠ ⊥) :
        (fun _ => (n : ℤ)) - y ∈
          AddSubmonoid.closure (Set.range (CartanDatum.typeA 1).simpleRoot) := by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
      have hy0 : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      obtain ⟨m, hm⟩ := hle i
      have e : (fun _ => (n : ℤ)) - y = m • (CartanDatum.typeA 1).simpleRoot 0 := by
        rw [hy0, ← hm, (hw.mem_weightSpace_iff.1 (hy0 ▸ hv)) i hi, Tilting.simpleRoot_of_unique]
        funext l
        simp [mul_comm]
      exact e ▸ AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self _)) _
    obtain ⟨M', hM', hQ⟩ := Tilting.exists_isIndecomposableTilting_of_greatest _ q IsPowerSummand
      (fun M N h => ⟨h.of_retract ⟨_, Hopf.isRepHom_inl M.ρ N.ρ⟩ ⟨_, Hopf.isRepHom_fst M.ρ N.ρ⟩ rfl,
        h.of_retract ⟨_, Hopf.isRepHom_inr M.ρ N.ρ⟩ ⟨_, Hopf.isRepHom_snd M.ρ N.ρ⟩ rfl⟩)
      (fun M N ⟨e⟩ h => h.of_retract e.hom e.inv e.hom_inv_id) (power q n)
      (exists_isLusztigAction X.property).choose_spec.2 (isPowerSummand_power n) _ h1 h2
    obtain ⟨e⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting _ q hM hM'
    exact hQ.of_retract e.hom e.inv e.hom_inv_id

/-- Every tilting module is given by matrices. -/
instance : (toRep q).EssSurj where
  mem_essImage Y := by
    have hT : Tilting.isTilting (CartanDatum.typeA 1) q Y.obj :=
      Y.property _ inferInstance le_rfl
    obtain ⟨J, _, a, i, p, h⟩ := isPowerSummand_of_isTilting hT
    obtain ⟨X, e, hX⟩ := exists_isLusztigAction_of_isTypeOne hT.1
    have hB j := isLusztigAction_action (⟨_, isTilting_tensorPow q (a j)⟩ : TiltingCat q)
    have he : Hopf.IsRepHom Y.obj.ρ _ e.toLinearMap := IsLusztigAction.isRepHom_conj e
    choose i' hi' using fun j => hX.exists_hom (hB j) ((i j).2.comp he.symm)
    choose p' hp' using fun j => (hB j).exists_hom hX (he.comp (p j).2)
    have h1 : ∑ j, (p j).1 ∘ₗ (i j).1 = LinearMap.id :=
      (map_sum (Hopf.FDRep.intertwiners Y.obj Y.obj).subtype _ _).symm.trans
        (congrArg Subtype.val h)
    have h2 (v : X.obj.ι → k) : ∑ j, (p j).1 ((i j).1 (e.symm v)) = e.symm v := by
      simpa using LinearMap.congr_fun h1 (e.symm v)
    have hT' : IsTilting q X := ⟨J, inferInstance, a, i', p', LusztigModule.hom_ext
      (WeightModuleB.hom_ext (Matrix.toLin'.injective (LinearMap.ext fun v => by
        have h3 : (∑ j, i' j ≫ p' j).1.1 = ∑ j, (p' j).1.1 * (i' j).1.1 :=
          map_sum (AddMonoidHom.mk' (fun f : X ⟶ X => f.1.1) fun _ _ => rfl) _ _
        rw [h3, map_sum]
        simp only [Matrix.toLin'_mul, hi', hp', LinearMap.sum_apply]
        exact ((map_sum e _ _).symm.trans ((congrArg e (h2 v)).trans (e.apply_symm_apply v))).trans
          (LinearMap.congr_fun Matrix.toLin'_one v).symm)))⟩
    exact ⟨⟨X, hT'⟩, ⟨ObjectProperty.isoMk _ (Hopf.FDRep.isoOfLinearEquiv
      (M := column X (action ⟨X, hT'⟩)) (N := Y.obj) e.symm
        (hX.unique (isLusztigAction_action ⟨X, hT'⟩) ▸ he.symm))⟩⟩

end Published3.QuantumSl2
