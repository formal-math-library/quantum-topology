/-
The entries of a loop family, from those of one matrix and of the pull-backs.
-/
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Monodromy
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Loops
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension
import Canon.Lemmas.StatementNotions.SmallHopf.Evaluation
import Canon.Lemmas.StatementNotions.SmallHopf.Fusion

/-!
# The entries of a loop family

The entries of a loop family on products and sums of objects are products and sums of its entries.
If the entries of the monodromy on an object `V` generate the small quantum group, it acts
faithfully on one object made of products and sums of `V`.  Then every object is a quotient of a
product of that object with a pull-back.  So every algebra that contains the entries of a loop
family on `V` and on the pull-backs contains all of them.

## Main result

* `QuantumGroup.ReflectionCoend.entrySpan_le_of_adjoin`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization StatementNotions
open StatementNotions.SmallHopf ShortProofs.CharacterVariety.Model

namespace QuantumGroup.ReflectionCoend

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {R : RFamily G ℂ q} {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- The entries of a loop family on a sum of two objects. -/
theorem entrySpan_prodFree (hX : IsLoopFamily R X) (V W : FreeLusztigRep G ℂ q) :
    entrySpan (X (SmallImage.prodFree V W)) = entrySpan (X V) ⊔ entrySpan (X W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  let i₁ : V ⟶ SmallImage.prodFree V W := ObjectProperty.homMk
    ⟨LinearMap.inl ℂ V.obj.V W.obj.V, Hopf.isRepHom_inl _ _, fun x v hv => ⟨hv, zero_mem _⟩⟩
  let i₂ : W ⟶ SmallImage.prodFree V W := ObjectProperty.homMk
    ⟨LinearMap.inr ℂ V.obj.V W.obj.V, Hopf.isRepHom_inr _ _, fun x v hv => ⟨zero_mem _, hv⟩⟩
  have : Module.Finite ℂ (SmallImage.prodFree V W).obj.V := (SmallImage.prodFree V W).property.1
  refine le_antisymm (entrySpan_le_of_coef fun v φ => ?_)
    (sup_le (entrySpan_le_of_coef fun v φ => ?_) (entrySpan_le_of_coef fun w φ => ?_))
  · change V.obj.V × W.obj.V at v
    have h : coef (X (SmallImage.prodFree V W)) v φ =
        coef (X V) v.1 (φ ∘ₗ i₁.hom.1) + coef (X W) v.2 (φ ∘ₗ i₂.hom.1) := by
      rw [← (hX.natural i₁).coef_eq v.1 φ, ← (hX.natural i₂).coef_eq v.2 φ]
      refine Eq.trans ?_ (LinearMap.congr_fun (map_add (coefLin (X (SmallImage.prodFree V W)))
        (i₁.hom.1 v.1) (i₂.hom.1 v.2)) φ)
      exact congrArg (fun u => coef (X (SmallImage.prodFree V W)) u φ)
        (Prod.ext (add_zero _).symm (zero_add _).symm)
    exact h ▸ add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)
  · exact ⟨_, (hX.natural i₁).coef_eq v (φ ∘ₗ LinearMap.fst ℂ V.obj.V W.obj.V)⟩
  · exact ⟨_, (hX.natural i₂).coef_eq w (φ ∘ₗ LinearMap.snd ℂ V.obj.V W.obj.V)⟩

/-- The entries of a loop family on a product are the products of the entries. -/
theorem entrySpan_tensorObj (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (V W : FreeLusztigRep G ℂ q) :
    entrySpan (tensorValue X V W) = entrySpan (X V) * entrySpan (X W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have h := hX.fusion V W
  have h₁ : Slot.sc B (R V W)⁻¹.1 * Slot.sc B (R V W).1 = 1 :=
    (map_mul (Slot.sc B) _ _).symm.trans
      ((congrArg (Slot.sc B) (R V W).inv_mul).trans (Slot.sc B).map_one)
  refine le_antisymm ?_ ?_
  · have h₂ : tensorValue X V W = Slot.sc B (R V W)⁻¹.1 * (leftFactor W.obj.V (X V) *
        Slot.sc B (R V W).1 * rightFactor V.obj.V (X W)) := by
      rw [← h, ← mul_assoc, h₁, one_mul]
    rw [h₂]
    refine (entrySpan_const_mul_le _ _).trans ((entrySpan_mul_le _ _).trans ?_)
    exact mul_le_mul' ((entrySpan_mul_const_le _ _).trans (entrySpan_leftFactor_le _))
      (entrySpan_rightFactor_le _)
  · have h₂ := entrySpan_mul_entrySpan_le_twisted (hR.twist_untwist V W).2 (X V) (X W)
    rw [LinearEquiv.apply_symm_apply] at h₂
    exact h₂.trans ((congrArg entrySpan h).ge.trans (entrySpan_const_mul_le _ _))

/-- Loop families whose entries on `V` generate a finite-dimensional algebra: every element is an
entry on one object made of products and sums of `V`. -/
theorem exists_entrySpan_eq_top [Module.Finite ℂ B] (hR : IsRMatrixFamily R)
    (hX : IsLoopFamily R X) {C : FreeLusztigRep G ℂ q → Prop} (h1 : C (𝟙_ _))
    (ht : ∀ V W, C V → C W → C (V ⊗ W)) (hp : ∀ V W, C V → C W → C (SmallImage.prodFree V W))
    {V : FreeLusztigRep G ℂ q} (hV : C V)
    (hgen : Algebra.adjoin ℂ (Set.range (entriesOf (X V))) = ⊤) :
    ∃ P, C P ∧ entrySpan (X P) = ⊤ := by
  obtain ⟨_, ⟨P, hP, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian ℂ B) {S | ∃ P, C P ∧ entrySpan (X P) = S} ⟨_, V, hV, rfl⟩
  have hle (W) (hW : C W) : entrySpan (X W) ≤ entrySpan (X P) := by
    have h := entrySpan_prodFree hX P W
    by_contra hW'
    exact hmax _ ⟨_, hp P W hP hW, rfl⟩ (h ▸ left_lt_sup.2 hW')
  let S : Subalgebra ℂ B := (entrySpan (X P)).toSubalgebra
    (hle _ h1 ⟨_, (congrArg (fun T => coef T (1 : ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) hX.unit).trans
      ((coef_one _ _).trans (map_one _))⟩)
    fun x y hx hy => hle _ (ht P P hP hP)
      ((entrySpan_tensorObj hR hX P P).ge (Submodule.mul_mem_mul hx hy))
  refine ⟨P, hP, eq_top_iff.2 fun x _ => ?_⟩
  have h : Algebra.adjoin ℂ (Set.range (entriesOf (X V))) ≤ S :=
    Algebra.adjoin_le fun _ hx => hle V hV hx
  exact h (hgen ▸ Algebra.mem_top)

/-- A finite-dimensional algebra acts faithfully if its elements are the entries of the matrix of an
element of `H ⊗ H`. -/
theorem injective_of_entrySpan_eq_top {H V : Type*} [Ring H] [Algebra ℂ H] [Module.Finite ℂ H]
    [AddCommGroup V] [Module ℂ V] {ρ : H →ₐ[ℂ] Module.End ℂ V} {T : H ⊗[ℂ] H}
    (h : entrySpan (Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) T) = ⊤) :
    Function.Injective ρ := by
  let F : Module.Dual ℂ (LinearMap.range ρ.toLinearMap) →ₗ[ℂ] H :=
    (TensorProduct.lid ℂ H).toLinearMap ∘ₗ LinearMap.applyₗ T ∘ₗ
      LinearMap.rTensorHom H ∘ₗ LinearMap.lcomp ℂ ℂ ρ.toLinearMap.rangeRestrict
  have hF : Function.Surjective F := fun x => by
    obtain ⟨ξ, rfl⟩ := h.ge (Submodule.mem_top (x := x))
    exact ⟨ξ ∘ₗ (LinearMap.range ρ.toLinearMap).subtype, (entriesOf_map_rep ρ T ξ).symm⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective hF
  have h2 := ρ.toLinearMap.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq] at h1
  have h3 : Module.finrank ℂ (LinearMap.ker ρ.toLinearMap) = 0 := by omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h3)

/-- The coefficients of a matrix on the first factor times one on the second. -/
theorem coef_leftFactor_mul_rightFactor_mem (S : Subalgebra ℂ B) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {X : Module.End ℂ V ⊗[ℂ] B} {Y : Module.End ℂ W ⊗[ℂ] B} (hX : ∀ v φ, coef X v φ ∈ S)
    (hY : ∀ w ψ, coef Y w ψ ∈ S) (v : V) (w : W) (χ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    coef (leftFactor W X * rightFactor V Y) (v ⊗ₜ[ℂ] w) χ ∈ S := by
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ V W).surjective χ
  induction t with
  | zero =>
    rw [map_zero, coef, LinearMap.zero_comp, map_zero]
    exact S.zero_mem
  | add s t hs ht =>
    rw [map_add, coef, LinearMap.add_comp, map_add]
    exact S.add_mem hs ht
  | tmul φ ψ =>
    refine (coef_leftFactor_mul_rightFactor X Y v w φ ψ).symm ▸ S.mul_mem (hX v φ) (hY w ψ)

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The coefficients of a loop family** lie in a subalgebra that contains those on the pull-backs
and on one object on which the small quantum group acts faithfully. -/
theorem coef_mem_of_injective {S : Subalgebra ℂ B} (hX : IsLoopFamily R X)
    (hR : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (W : FreeLusztigRep G ℂ q),
      R (IsFrobeniusMap.pullFree hq.1 F) W = 1)
    (hF : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] v φ,
      coef (X (IsFrobeniusMap.pullFree hq.1 F)) v φ ∈ S)
    {P : FreeLusztigRep G ℂ q} (hP : Function.Injective (SmallHopf.rep P))
    (hPS : ∀ v φ, coef (X P) v φ ∈ S) (W : FreeLusztigRep G ℂ q) (w : W.obj.V)
    (φ : Module.Dual ℂ W.obj.V) : coef (X W) w φ ∈ S := by
  have : Module.Finite ℂ P.obj.V := P.property.1
  obtain ⟨χ, hχ0, hχ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := ℂ) (H := SmallHopf G q)
  obtain ⟨n, f, p, hf, rfl⟩ := SmallImage.exists_sum_apply_eq_of_bijective (SmallHopf.rep P) hP χ
    (Hopf.mulRight_apply_bijective hχ0 hχ) (SmallHopf.rep W) w
  have h (i : Fin n) : coef (X W) (f i (p i)) φ ∈ S := by
    obtain ⟨F, _, m, u, hu⟩ := SmallHopf.exists_hom_apply hq.1 (f i) (hf i)
    have h1 : Slot.sc B (R (IsFrobeniusMap.pullFree hq.1 F) P).1 = 1 := by
      rw [hR]
      exact (Slot.sc B).map_one
    have h2 := hX.fusion (IsFrobeniusMap.pullFree hq.1 F) P
    rw [h1, one_mul, mul_one] at h2
    have h3 := coef_leftFactor_mul_rightFactor_mem S (hF F) hPS u (p i) (φ ∘ₗ m.hom.1)
    rw [← h2] at h3
    have h4 := (hX.natural m).coef_eq (u ⊗ₜ[ℂ] p i : F.V ⊗[ℂ] P.obj.V) φ
    exact ((congrArg (fun v => coef (X W) v φ) (hu (p i))).symm.trans h4) ▸ h3
  have h' : coefLin (X W) (∑ i, f i (p i)) φ = ∑ i, coefLin (X W) (f i (p i)) φ := by
    rw [map_sum, LinearMap.sum_apply]
  exact (show coef (X W) (∑ i, f i (p i)) φ = _ from h') ▸ S.sum_mem fun i _ => h i

/-- **The entries of a loop family** lie in every subalgebra that contains those on the pull-backs
and on an object `V` on which the entries of the monodromy generate the small quantum group. -/
theorem entrySpan_le_of_adjoin {D : RibbonDatum G ℂ q} {T : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hT : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) T) = rMatrix D V W)
    {V : FreeLusztigRep G ℂ q}
    (hV : Algebra.adjoin ℂ (Set.range (entriesOf (monodromyMatrix T V))) = ⊤)
    (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (hR1 : ∀ V W : FreeLusztigRep G ℂ q, V.obj.smallInvariants = ⊤ → R V W = 1)
    {S : Subalgebra ℂ B} (hF : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] v φ,
      coef (X (IsFrobeniusMap.pullFree hq.1 F)) v φ ∈ S)
    (hVS : entrySpan (X V) ≤ Subalgebra.toSubmodule S) (W : FreeLusztigRep G ℂ q) :
    entrySpan (X W) ≤ Subalgebra.toSubmodule S := by
  have h1 : entrySpan (X (𝟙_ _)) ≤ Subalgebra.toSubmodule S := by
    rw [hX.unit]
    exact (entrySpan_const_le _).trans (Submodule.one_le.2 S.one_mem)
  obtain ⟨P, hPS, hP⟩ := exists_entrySpan_eq_top (isRMatrixFamily_rFamily D)
    (isLoopFamily_monodromyMatrix hT)
    (C := fun V => entrySpan (X V) ≤ Subalgebra.toSubmodule S) h1
    (fun V W h h' => (entrySpan_tensorObj hR hX V W).trans_le
      (Submodule.mul_le.2 fun _ hx _ hy => S.mul_mem (h hx) (h' hy)))
    (fun V W h h' => (entrySpan_prodFree hX V W).trans_le (sup_le h h')) hVS hV
  have : Module.Finite ℂ W.obj.V := W.property.1
  exact entrySpan_le_of_coef fun w φ => coef_mem_of_injective hX
    (fun F _ W => hR1 _ W (IsFrobeniusMap.smallInvariants_pullFree hq.1 F)) hF
    (injective_of_entrySpan_eq_top hP) (fun v φ => hPS ⟨_, rfl⟩) W w φ

end QuantumGroup.ReflectionCoend

end
