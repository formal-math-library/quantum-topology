import Canon.Lemmas.SSet.CocycleLoop

/-!
# Cochains of all degrees and the fibre squares of cocycles

`SSet.cofreeCochains A deg` is the simplicial set whose `k`-simplices are the families, indexed by
`i`, of `A`-valued cochains of degree `deg i` on `Δ[k]`.  It represents such families, so maps into
it extend along monomorphisms, and the cones of the tautological cochains contract it.  For
countably many copies of every degree the coboundary of one copy in degree `n`, with the other
cochains moved up, is a Kan fibration onto the product with the `(n + 1)`-cocycles, whose fibre
product with itself is the product with the `n`-cocycles.

## Main definitions and results

* `SSet.cofreeCochains`: the simplicial set, with `SSet.cofreeCochains.lift` and
  `SSet.cofreeCochains.hom_ext`.
* `SSet.cofreeCochains.exists_homotopy_toUnit`: it is contractible.
* `SSet.cofreeCochains.fibration_nextStage`, `SSet.cofreeCochains.isPullback_nextStage`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable (A : Type u) {ι : Type} (deg : ι → ℕ)

/-- The families of cochains of the degrees `deg`. -/
def cofreeCochains : SSet.{u} where
  obj k := (i : ι) → (SSet.stdSimplex.{u}.obj k.unop) _⦋deg i⦌ → A
  map θ := TypeCat.ofHom fun c i => pullCochain (SSet.stdSimplex.map θ.unop) (c i)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun c => funext fun i => ?_
    change pullCochain (SSet.stdSimplex.map (𝟙 k.unop)) (c i) = c i
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{u} k.unop]
    rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun c => funext fun i => ?_
    change pullCochain (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) (c i) =
      pullCochain (SSet.stdSimplex.map θ'.unop) (pullCochain (SSet.stdSimplex.map θ.unop) (c i))
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{u}]
    rfl

namespace cofreeCochains

variable {A deg}

/-- The tautological cochain of index `i`. -/
def gen (i : ι) : (cofreeCochains A deg) _⦋deg i⦌ → A :=
  fun c => c i (stdSimplex.objEquiv.symm (𝟙 ⦋deg i⦌))

/-- The map classifying a family of cochains. -/
def lift {X : SSet.{u}} (c : (i : ι) → X _⦋deg i⦌ → A) : X ⟶ cofreeCochains A deg where
  app k := TypeCat.ofHom fun x i => pullCochain (yonedaEquiv.symm x) (c i)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    change pullCochain (yonedaEquiv.symm (X.map θ x)) (c i) =
      pullCochain (SSet.stdSimplex.map θ.unop) (pullCochain (yonedaEquiv.symm x) (c i))
    rw [← pullCochain_comp, yonedaEquiv_symm_naturality_left]
    rfl

/-- The classifying map pulls the tautological cochains back to the family. -/
theorem pullCochain_lift {X : SSet.{u}} (c : (i : ι) → X _⦋deg i⦌ → A) (i : ι) :
    pullCochain (lift c) (gen i) = c i := by
  funext x
  change c i ((yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋deg i⦌))) = c i x
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  simp

/-- Maps with the same families of cochains are equal. -/
theorem hom_ext {X : SSet.{u}} {f g : X ⟶ cofreeCochains A deg}
    (h : ∀ i, pullCochain f (gen i) = pullCochain g (gen i)) : f = g := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    funext fun θ => ?_)
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  have hφ : ∀ f : X ⟶ cofreeCochains A deg, (f.app k x) i (stdSimplex.objEquiv.symm φ) =
      pullCochain f (gen i) (X.map φ.op x) := fun f => by
    refine Eq.trans ?_ (congrArg (gen i) (NatTrans.naturality_apply f φ.op x).symm)
    change _ = (f.app k x) i
      ((SSet.stdSimplex.map φ).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋deg i⦌)))
    rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]
  rw [hφ, hφ, h]

variable [AddCommGroup A]

/-- Maps into the families of cochains extend along monomorphisms. -/
theorem exists_extension {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] (f : X ⟶ cofreeCochains A deg) :
    ∃ g : Y ⟶ cofreeCochains A deg, j ≫ g = f :=
  ⟨lift fun i => Function.extend (j.app (op ⦋deg i⦌)) (pullCochain f (gen i)) 0,
    hom_ext fun i => by
      rw [pullCochain_comp, pullCochain_lift]
      funext x
      exact ((mono_iff_injective (j.app (op ⦋deg i⦌))).1 inferInstance).extend_apply _ _ x⟩

/-- The families of cochains form a Kan complex. -/
theorem kanComplex : KanComplex (cofreeCochains A deg) := by
  refine (isFibrant_iff _).2 ((fibration_iff _).2 ?_)
  intro X Y j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {f _} _ => ?_⟩
  obtain ⟨g, hg⟩ := exists_extension (Λ[n + 1, i].ι) f
  exact ⟨⟨⟨g, hg, terminal.hom_ext _ _⟩⟩⟩

/-- The families of cochains are contractible, by the cones of the tautological cochains. -/
theorem exists_homotopy_toUnit :
    ∃ H : cofreeCochains A deg ⊗ Δ[1] ⟶ cofreeCochains A deg,
      ι₀ ≫ H = toUnit _ ≫ lift (fun _ => 0) ∧ ι₁ ≫ H = 𝟙 _ := by
  refine ⟨lift fun i => coneCochain (gen i), hom_ext fun i => ?_, hom_ext fun i => ?_⟩
  · rw [pullCochain_comp, pullCochain_lift, pullCochain_ι₀_coneCochain, pullCochain_comp,
      pullCochain_lift, pullCochain_zero]
  · rw [pullCochain_comp, pullCochain_lift, pullCochain_ι₁_coneCochain, pullCochain_id]

end cofreeCochains

variable {A} [AddCommGroup A]

/-- A cocycle of positive degree of a standard simplex is the coboundary of its cone from the
vertex `0`. -/
theorem exists_coboundary_eq_of_stdSimplex {m n : ℕ} (z : (Δ[m] : SSet.{u}) _⦋n + 1⦌ → A)
    (hz : coboundary z = 0) : ∃ e : (Δ[m] : SSet.{u}) _⦋n⦌ → A, coboundary e = z := by
  let cone {p : ℕ} (σ : (Δ[m] : SSet.{u}) _⦋p⦌) : (Δ[m] : SSet.{u}) _⦋p + 1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun := Fin.cons 0 (stdSimplex.asOrderHom σ)
        monotone' := fun a b hab => by
          obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
          · exact Fin.zero_le _
          obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
          · exact absurd hab (by simp)
          simpa using (stdSimplex.asOrderHom σ).monotone (Fin.succ_le_succ_iff.1 hab) })
  have h₀ : ∀ σ : (Δ[m] : SSet.{u}) _⦋n + 1⦌, (Δ[m] : SSet.{u}).δ 0 (cone σ) = σ := fun σ =>
    stdSimplex.ext _ _ fun _ => rfl
  have hs : ∀ (σ : (Δ[m] : SSet.{u}) _⦋n + 1⦌) (j : Fin (n + 2)),
      (Δ[m] : SSet.{u}).δ j.succ (cone σ) = cone ((Δ[m] : SSet.{u}).δ j σ) := fun σ j =>
    stdSimplex.ext _ _ fun l => by
      change Fin.cons (α := fun _ => Fin (m + 1)) 0 (stdSimplex.asOrderHom σ) (j.succ.succAbove l) =
        Fin.cons (α := fun _ => Fin (m + 1)) 0
          (fun i => stdSimplex.asOrderHom σ (j.succAbove i)) l
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ l
      · simp
      · simp [Fin.succ_succAbove_succ]
  refine ⟨fun σ => z (cone σ), funext fun σ => ?_⟩
  have h := congrFun hz (cone σ)
  rw [coboundary, Fin.sum_univ_succ, h₀, Fin.val_zero, pow_zero, one_smul] at h
  simp only [hs, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    Pi.zero_apply] at h
  exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)).symm

namespace cofreeCochains

variable (A)

/-- Countably many copies of the cochains of every degree. -/
abbrev allDegrees : SSet.{u} := cofreeCochains A (Prod.fst : ℕ × ℕ → ℕ)

/-- The coboundary of the copy `(n, 0)`, and the other cochains moved up. -/
def nextStage (n : ℕ) : allDegrees A ⟶ cocycleSpace A (n + 1) ⊗ allDegrees A :=
  CartesianMonoidalCategory.lift
    (cocycleSpace.lift (coboundary (gen ((n, 0) : ℕ × ℕ))) (coboundary_coboundary _))
    (lift fun i => gen (i.1, if i.1 = n then i.2 + 1 else i.2))

/-- A cocycle of degree `n` added to the copy `(n, 0)`. -/
def addCocycle (n : ℕ) : cocycleSpace A n ⊗ allDegrees A ⟶ allDegrees A :=
  lift (Function.update (fun i => pullCochain (snd _ _) (gen i)) (n, 0)
    (pullCochain (fst _ _) cocycleSpace.gen + pullCochain (snd _ _) (gen (n, 0))))

variable {A} {n : ℕ}

/-- The cocycle of a composite with `nextStage`. -/
theorem pullCochain_nextStage_fst {X : SSet.{u}} (f : X ⟶ allDegrees A) :
    pullCochain (f ≫ nextStage A n ≫ fst _ _) cocycleSpace.gen =
      coboundary (pullCochain f (gen ((n, 0) : ℕ × ℕ))) := by
  rw [nextStage, lift_fst, pullCochain_comp, cocycleSpace.pullCochain_lift, coboundary_pullCochain]

/-- The cochains of a composite with `nextStage`. -/
theorem pullCochain_nextStage_snd {X : SSet.{u}} (f : X ⟶ allDegrees A) (i : ℕ × ℕ) :
    pullCochain (f ≫ nextStage A n ≫ snd _ _) (gen i) =
      pullCochain f (gen (i.1, if i.1 = n then i.2 + 1 else i.2)) := by
  rw [nextStage, lift_snd, pullCochain_comp, pullCochain_lift]

/-- Every copy but `(n, 0)` is moved up from one copy. -/
theorem shift_unshift {i : ℕ × ℕ} (hi : i ≠ (n, 0)) :
    (if i.1 = n then (if i.1 = n then i.2 - 1 else i.2) + 1 else
      (if i.1 = n then i.2 - 1 else i.2)) = i.2 := by
  obtain ⟨a, b⟩ := i
  by_cases h : a = n
  · subst h
    cases b with
    | zero => exact absurd rfl hi
    | succ b => simp
  · simp [h]

/-- No copy is moved up to `(n, 0)`. -/
theorem shift_ne (i : ℕ × ℕ) : (i.1, if i.1 = n then i.2 + 1 else i.2) ≠ (n, 0) := by
  obtain ⟨a, b⟩ := i
  by_cases h : a = n <;> simp [h]

/-- **The next stage is a Kan fibration.** -/
theorem fibration_nextStage : Fibration (nextStage A n) := by
  refine (fibration_iff _).2 fun X Y j hj => ?_
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  refine ⟨fun {u v} sq => ?_⟩
  let z := pullCochain (v ≫ fst _ _) (cocycleSpace.gen (A := A) (n := n + 1))
  obtain ⟨e', he'⟩ := exists_coboundary_eq_of_stdSimplex z
    (cocycleSpace.coboundary_pullCochain_gen _)
  have hz : coboundary (pullCochain u (gen ((n, 0) : ℕ × ℕ))) =
      pullCochain (Λ[m + 1, k].ι) z := by
    rw [← pullCochain_nextStage_fst u, reassoc_of% sq.w, pullCochain_comp]
  have hc : coboundary (pullCochain u (gen ((n, 0) : ℕ × ℕ)) - pullCochain (Λ[m + 1, k].ι) e') =
      0 := by
    rw [← coboundaryHom_apply, map_sub, coboundaryHom_apply, coboundaryHom_apply,
      hz, coboundary_pullCochain, he', sub_self]
  have := cocycleSpace.kanComplex A n
  obtain ⟨c, hc'⟩ := KanComplex.hornFilling (cocycleSpace.lift _ hc)
  let e := e' + pullCochain c cocycleSpace.gen
  let f : (i : ℕ × ℕ) → (Δ[m + 1] : SSet.{u}) _⦋i.1⦌ → A :=
    fun i => pullCochain (v ≫ snd _ _) (gen (i.1, if i.1 = n then i.2 - 1 else i.2))
  refine ⟨⟨⟨lift (Function.update f (n, 0) e), hom_ext fun i => ?_, ?_⟩⟩⟩
  · rw [pullCochain_comp, pullCochain_lift]
    obtain rfl | hi := eq_or_ne i (n, 0)
    · rw [Function.update_self]
      have h := congrArg (fun φ : (Λ[m + 1, k] : SSet.{u}) ⟶ _ =>
        pullCochain φ cocycleSpace.gen) hc'
      rw [cocycleSpace.pullCochain_lift, pullCochain_comp] at h
      funext x
      have hx := congrFun h x
      simp only [Pi.sub_apply, pullCochain_apply] at hx
      simp only [e, Pi.add_apply, pullCochain_apply, ← hx]
      abel
    · rw [Function.update_of_ne hi, ← pullCochain_comp, ← reassoc_of% sq.w,
        pullCochain_nextStage_snd]
      exact congrArg (fun b => pullCochain u (gen (i.1, b))) (shift_unshift hi)
  · refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext ?_) (hom_ext fun i => ?_)
    · rw [Category.assoc, pullCochain_nextStage_fst, pullCochain_lift, Function.update_self,
        ← coboundaryHom_apply, map_add, coboundaryHom_apply, coboundaryHom_apply, he',
        cocycleSpace.coboundary_pullCochain_gen, add_zero]
    · rw [Category.assoc, pullCochain_nextStage_snd, pullCochain_lift,
        Function.update_of_ne (shift_ne i)]
      obtain ⟨a, b⟩ := i
      simp only [f]
      rw [show (if a = n then (if a = n then b + 1 else b) - 1 else
        if a = n then b + 1 else b) = b by split_ifs <;> omega]

/-- The two maps out of the product with the cocycles agree after the next stage. -/
theorem addCocycle_comp_nextStage :
    addCocycle A n ≫ nextStage A n = snd _ _ ≫ nextStage A n := by
  refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext ?_) (hom_ext fun i => ?_)
  · rw [Category.assoc, Category.assoc, pullCochain_nextStage_fst, pullCochain_nextStage_fst,
      addCocycle, pullCochain_lift, Function.update_self, ← coboundaryHom_apply, map_add,
      coboundaryHom_apply, coboundaryHom_apply, cocycleSpace.coboundary_pullCochain_gen, zero_add]
  · rw [Category.assoc, Category.assoc, pullCochain_nextStage_snd, pullCochain_nextStage_snd,
      addCocycle, pullCochain_lift, Function.update_of_ne (shift_ne i)]

/-- **The product with the cocycles is the fibre product of the next stage with itself.** -/
theorem isPullback_nextStage :
    IsPullback (addCocycle A n) (snd _ _) (nextStage A n) (nextStage A n) := by
  have e₀ : ∀ (s : PullbackCone (nextStage A n) (nextStage A n)),
      coboundary (pullCochain s.fst (gen ((n, 0) : ℕ × ℕ)) -
        pullCochain s.snd (gen ((n, 0) : ℕ × ℕ))) = 0 := fun s => by
    rw [← coboundaryHom_apply, map_sub, coboundaryHom_apply, coboundaryHom_apply,
      ← pullCochain_nextStage_fst, ← pullCochain_nextStage_fst, s.condition_assoc, sub_self]
  refine ⟨⟨addCocycle_comp_nextStage⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => CartesianMonoidalCategory.lift (cocycleSpace.lift _ (e₀ s)) s.snd)
    (fun s => hom_ext fun i => ?_) (fun s => lift_snd _ _) fun s l hl hl' => ?_⟩⟩
  · rw [pullCochain_comp, addCocycle, pullCochain_lift]
    obtain rfl | hi := eq_or_ne i (n, 0)
    · rw [Function.update_self]
      funext x
      have h := congrFun (cocycleSpace.pullCochain_lift _ (e₀ s)) x
      simp only [pullCochain_apply, Pi.add_apply, Pi.sub_apply] at h ⊢
      change cocycleSpace.gen ((cocycleSpace.lift _ (e₀ s)).app _ x) +
        gen (n, 0) (s.snd.app _ x) = _
      rw [h, sub_add_cancel]
    · rw [Function.update_of_ne hi, ← pullCochain_comp, lift_snd]
      have h := congrArg (fun b => pullCochain s.fst (gen (i.1, b))) (shift_unshift hi)
      have h' := congrArg (fun b => pullCochain s.snd (gen (i.1, b))) (shift_unshift hi)
      refine h'.symm.trans (Eq.trans ?_ h)
      exact ((pullCochain_nextStage_snd s.snd (i.1, if i.1 = n then i.2 - 1 else i.2)).symm.trans
        (by rw [← s.condition_assoc])).trans
          (pullCochain_nextStage_snd s.fst (i.1, if i.1 = n then i.2 - 1 else i.2))
  · refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext ?_)
      (hl'.trans (lift_snd _ _).symm)
    rw [lift_fst, cocycleSpace.pullCochain_lift, ← hl, ← hl', pullCochain_comp, pullCochain_comp,
      addCocycle, pullCochain_lift, Function.update_self]
    funext x
    simp only [pullCochain_apply, Pi.add_apply, Pi.sub_apply]
    exact (add_sub_cancel_right _ _).symm

end cofreeCochains

end SSet

end
