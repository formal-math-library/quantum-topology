/-
Changes of the first sides of the faces compose.
-/
import Canon.Lemmas.StringNet.StateRebase
import Canon.Lemmas.StringNet.TurnDress
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# Changes of the first sides of the faces compose

In a pivotal category turning a vertex is the rotation `TensorCat.rotateLast`, for which a full
turn is the identity and turning a product of two legs is turning one leg after the other. Hence
turning the colour of a vertex from one side of its face to another and on to a third is turning
it to the third directly, and the isomorphisms `StringNet.rebase` and `StringNet.stateRebase`
for the changes of first sides compose and do nothing when the sides are kept.

## Main results

* `StringNet.turnWalk_trans`, `StringNet.turnWalk_self`.
* `StringNet.rebase_rebase`, `StringNet.rebase_self`.
* `StringNet.stateRebase_stateRebase`, `StringNet.stateRebase_self`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Turning the first factor of a morphism out of the unit object to the end is the rotation
that carries the last factor to the front. -/
theorem turnEquiv_eq_rotateLast (A W : C) (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W ψ = rotateLast A W ψ := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Aᘁ : C)) ψ
  rw [turnEquiv_coevaluation_comp, rotateLast_coevaluation_comp,
    MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
    ← whisker_exchange, pivotalCoevaluation, Category.assoc]

/-- A full turn is the identity. -/
theorem turnEquiv_turnEquiv (A W : C) (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv W A (turnEquiv A W ψ) = ψ := by
  rw [turnEquiv_eq_rotateLast, turnEquiv_eq_rotateLast, rotateLast_rotateLast]

/-- Turning a product of two factors is turning the first factor and then the second. -/
theorem turnEquiv_tensor (U V W : C) (ψ : 𝟙_ C ⟶ (U ⊗ V) ⊗ W) :
    turnEquiv (U ⊗ V) W ψ =
      turnEquiv V (W ⊗ U) (turnEquiv U (V ⊗ W) (ψ ≫ (α_ U V W).hom) ≫ (α_ V W U).hom) ≫
        (α_ W U V).hom := by
  have hψ : turnEquiv W (U ⊗ V) (turnEquiv (U ⊗ V) W ψ) = ψ := turnEquiv_turnEquiv _ _ ψ
  generalize turnEquiv (U ⊗ V) W ψ = χ at hψ ⊢
  subst hψ
  simp only [turnEquiv_eq_rotateLast]
  rw [rotateLast_tensor W U V χ, rotateLast_rotateLast, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, rotateLast_rotateLast, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {ι : Type t}

/-- Turning by equal lists of legs is the same. -/
theorem turnList_congr (A : ι → C) {K K' L₁ L₂ L₁' L₂' : List ι} (h₁ : L₁ = L₁') (h₂ : L₂ = L₂')
    (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (e₁' : K = L₁' ++ L₂') (e₂' : K' = L₂' ++ L₁') :
    turnList A L₁ L₂ e₁ e₂ = turnList A L₁' L₂' e₁' e₂' := by
  subst h₁ h₂
  rfl

/-- Turning the first legs to the end and then the other legs is a full turn, the identity. -/
theorem turnList_turnList (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList A L₂ L₁ e₂ e₁ (turnList A L₁ L₂ e₁ e₂ ψ) = ψ := by
  subst e₁ e₂
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id,
    Category.id_comp, Category.assoc, Iso.inv_hom_id, turnEquiv_turnEquiv, Iso.hom_inv_id]

/-- Turning the legs `P` to the end and then the legs `Q` is turning the legs `P ++ Q`. -/
theorem turnList_trans (A : ι → C) {K K' K'' : List ι} (P Q R : List ι)
    (e₁ : K = P ++ (Q ++ R)) (e₂ : K' = (Q ++ R) ++ P) (f₁ : K' = Q ++ (R ++ P))
    (f₂ : K'' = (R ++ P) ++ Q) (g₁ : K = (P ++ Q) ++ R) (g₂ : K'' = R ++ (P ++ Q))
    (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList A Q (R ++ P) f₁ f₂ (turnList A P (Q ++ R) e₁ e₂ ψ) =
      turnList A (P ++ Q) R g₁ g₂ ψ := by
  subst e₁ e₂ f₂
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id,
    Category.id_comp]
  have n₁ : ∀ φ : 𝟙_ C ⟶ listObj A P ⊗ listObj A (Q ++ R),
      turnEquiv (listObj A P) (listObj A (Q ++ R)) φ =
        turnEquiv (listObj A P) (listObj A Q ⊗ listObj A R)
            (φ ≫ listObj A P ◁ (appIso A Q R).hom) ≫
          (appIso A Q R).inv ▷ listObj A P := by
    intro φ
    rw [← id_tensorHom, turnEquiv_comp_tensorHom, tensorHom_id, Category.assoc,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have n₂ : ∀ φ : 𝟙_ C ⟶ listObj A Q ⊗ listObj A (R ++ P),
      turnEquiv (listObj A Q) (listObj A (R ++ P)) φ =
        turnEquiv (listObj A Q) (listObj A R ⊗ listObj A P)
            (φ ≫ listObj A Q ◁ (appIso A R P).hom) ≫
          (appIso A R P).inv ▷ listObj A Q := by
    intro φ
    rw [← id_tensorHom, turnEquiv_comp_tensorHom, tensorHom_id, Category.assoc,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have n₃ : ∀ φ : 𝟙_ C ⟶ listObj A (P ++ Q) ⊗ listObj A R,
      turnEquiv (listObj A (P ++ Q)) (listObj A R) φ =
        turnEquiv (listObj A P ⊗ listObj A Q) (listObj A R)
            (φ ≫ (appIso A P Q).hom ▷ listObj A R) ≫
          listObj A R ◁ (appIso A P Q).inv := by
    intro φ
    rw [← tensorHom_id, turnEquiv_comp_tensorHom, id_tensorHom, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hQ := appIso_assoc A Q R P
  have hP := appIso_assoc A P Q R
  have hR := appIso_assoc A R P Q
  rw [n₁, n₂, n₃, turnEquiv_tensor]
  simp only [Category.assoc]
  have c₁ : (castIso A g₁).hom ≫ (appIso A (P ++ Q) R).hom ≫
      (appIso A P Q).hom ▷ listObj A R ≫ (α_ _ _ _).hom =
        (appIso A P (Q ++ R)).hom ≫ listObj A P ◁ (appIso A Q R).hom := by
    rw [hP, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp]
  have c₂ : (appIso A Q R).inv ▷ listObj A P ≫ (appIso A (Q ++ R) P).inv ≫ (castIso A f₁).hom ≫
      (appIso A Q (R ++ P)).hom ≫ listObj A Q ◁ (appIso A R P).hom =
        (α_ (listObj A Q) (listObj A R) (listObj A P)).hom := by
    rw [show (castIso A f₁).hom = (castIso A (List.append_assoc Q R P)).hom from rfl, ← hQ]
    simp
  have c₃ : (α_ (listObj A R) (listObj A P) (listObj A Q)).hom ≫
      listObj A R ◁ (appIso A P Q).inv ≫ (appIso A R (P ++ Q)).inv ≫ (castIso A g₂).inv =
        (appIso A R P).inv ▷ listObj A Q ≫ (appIso A (R ++ P) Q).inv := by
    rw [← cancel_epi ((appIso A (R ++ P) Q).hom ≫ (appIso A R P).hom ▷ listObj A Q),
      Category.assoc, Category.assoc, reassoc_of% hR, castIso_inv]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  rw [c₁, c₂, c₃]

/-- Turning no legs is the identity. -/
theorem turnList_nil (A : ι → C) {K : List ι} (L : List ι) (e₁ : K = [] ++ L)
    (e₂ : K = L ++ []) (ψ : 𝟙_ C ⟶ listObj A K) : turnList A [] L e₁ e₂ ψ = ψ := by
  refine (turnList A [] L e₁ e₂).injective ?_
  have g₁ : K = ([] ++ []) ++ L := e₁
  have g₂ : K = L ++ ([] ++ []) := e₂
  have key := turnList_trans A [] [] L (K := K) (K' := K) (K'' := K) e₁ (by simpa using e₁)
    (by simpa using e₁) (by simpa using e₁) g₁ g₂ ψ
  rw [turnList_congr A rfl (List.append_nil L) _ _ e₁ e₂] at key
  exact key

end Turn

section Walk

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The number of steps to a side of a face is the only number below the number of sides after
which the walk reaches that side. -/
theorem walkIndex_eq {d d' : D} (h : M.face d = M.face d') {j : ℕ}
    (hj : j < Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d)
    (hd : (⇑(M.rot⁻¹ * M.flip))^[j] d = d') : walkIndex M d d' = j :=
  Function.iterate_injOn_Iio_minimalPeriod (walkIndex_lt h) hj ((iterate_walkIndex h).trans hd.symm)

/-- The walks from two sides of one face have the same length. -/
theorem minimalPeriod_eq_of_face_eq {d d' : D} (h : M.face d = M.face d') :
    Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d' =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
  rw [← iterate_walkIndex h]
  exact Function.minimalPeriod_apply_iterate
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d) _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (A : D → C)

/-- Turning a vertex to the same side is the identity. -/
theorem turnWalk_self {d : D} (h : M.face d = M.face d) (ψ : 𝟙_ C ⟶ listObj A (walk M d)) :
    turnWalk M A h ψ = ψ := by
  have h0 : walkIndex M d d = 0 := walkIndex_eq h
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d)) rfl
  rw [turnWalk, turnList_congr A (by rw [h0]; rfl) (by rw [h0, Nat.sub_zero]) _ _
    (List.nil_append (walk M d)).symm (List.append_nil (walk M d)).symm]
  exact turnList_nil A _ _ _ ψ

/-- Turning a vertex to another side of its face, with the legs cut after `j` steps, for any
`j` below the number of sides after which the walk reaches that side. -/
theorem turnWalk_eq {d d' : D} (h : M.face d = M.face d') {L₁ L₂ : List D} {j n : ℕ}
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = n) (hj : j < n)
    (hd : (⇑(M.rot⁻¹ * M.flip))^[j] d = d')
    (h₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d j = L₁)
    (h₂ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d' (n - j) = L₂)
    (e₁ : walk M d = L₁ ++ L₂) (e₂ : walk M d' = L₂ ++ L₁) :
    turnWalk M A h = turnList A L₁ L₂ e₁ e₂ := by
  subst hn
  have hw := walkIndex_eq h hj hd
  subst hw h₁ h₂
  rfl

/-- Turning a vertex from `d` to `d'` and on to `d''` is turning it from `d` to `d''`. -/
theorem turnWalk_trans {d d' d'' : D} (h : M.face d = M.face d') (h' : M.face d' = M.face d'')
    (ψ : 𝟙_ C ⟶ listObj A (walk M d)) :
    turnWalk M A h' (turnWalk M A h ψ) = turnWalk M A (h.trans h') ψ := by
  have hm := walkIndex_lt h
  have hm' := walkIndex_lt h'
  have hn' := minimalPeriod_eq_of_face_eq h
  rw [hn'] at hm'
  have hi := iterate_walkIndex h
  have hi' := iterate_walkIndex h'
  obtain ⟨m, hmdef⟩ : ∃ m, walkIndex M d d' = m := ⟨_, rfl⟩
  obtain ⟨m', hm'def⟩ : ∃ m, walkIndex M d' d'' = m := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n, Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = n := ⟨_, rfl⟩
  have hn := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d)
  have p₁ := walk_eq_append h
  have p₂ := walk_eq_append' h
  have q₁ := walk_eq_append h'
  have q₂ := walk_eq_append' h'
  rw [hn'] at q₁ q₂
  rw [hmdef, hndef] at hm p₁ p₂
  rw [hm'def, hndef] at hm' q₁ q₂
  rw [hmdef] at hi
  rw [hm'def] at hi'
  rw [hndef] at hn hn'
  have hs := Function.iterate_add_apply (⇑(M.rot⁻¹ * M.flip))
  have hl := List.iterate_add (⇑(M.rot⁻¹ * M.flip))
  by_cases hw : m + m' < n
  · have hd'' : (⇑(M.rot⁻¹ * M.flip))^[m + m'] d = d'' := by
      rw [Nat.add_comm, hs, hi, hi']
    have hR : (⇑(M.rot⁻¹ * M.flip))^[n - (m + m')] d'' = d := by
      rw [← hd'', ← hs, show (n - (m + m')) + (m + m') = n by omega, hn]
    generalize hP : List.iterate (⇑(M.rot⁻¹ * M.flip)) d m = P at *
    generalize hQ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d' m' = Q at *
    generalize hR' : List.iterate (⇑(M.rot⁻¹ * M.flip)) d'' (n - (m + m')) = R at *
    have s₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d' (n - m) = Q ++ R := by
      rw [show n - m = m' + (n - (m + m')) by omega, hl, hi', hQ, hR']
    have s₂ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d'' (n - m') = R ++ P := by
      rw [show n - m' = (n - (m + m')) + m by omega, hl, hR, hR', hP]
    have s₃ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d (m + m') = P ++ Q := by
      rw [hl, hi, hP, hQ]
    rw [s₁] at p₁ p₂
    rw [s₂] at q₁ q₂
    rw [turnWalk_eq A h hndef hm hi hP s₁ p₁ p₂,
      turnWalk_eq A h' hn' hm' hi' hQ s₂ q₁ q₂,
      turnWalk_eq A (h.trans h') hndef hw hd'' s₃ hR' (by rw [p₁, List.append_assoc])
        (by rw [q₂, List.append_assoc])]
    exact turnList_trans A P Q R _ _ _ _ _ _ ψ
  · obtain ⟨j, hjm⟩ : ∃ j, m + m' = n + j := ⟨m + m' - n, by omega⟩
    have hd'' : (⇑(M.rot⁻¹ * M.flip))^[j] d = d'' := by
      rw [← hi', ← hi, ← hs, Nat.add_comm m' m, hjm, Nat.add_comm, hs, hn]
    have hR : (⇑(M.rot⁻¹ * M.flip))^[n - m] d' = d := by
      rw [← hi, ← hs, show (n - m) + m = n by omega, hn]
    have hQ : (⇑(M.rot⁻¹ * M.flip))^[n - m'] d'' = d' := by
      rw [← hd'', ← hs, show (n - m') + j = m by omega, hi]
    generalize hP : List.iterate (⇑(M.rot⁻¹ * M.flip)) d j = P at *
    generalize hQ' : List.iterate (⇑(M.rot⁻¹ * M.flip)) d'' (n - m') = Q at *
    generalize hR' : List.iterate (⇑(M.rot⁻¹ * M.flip)) d' (n - m) = R at *
    have s₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d m = P ++ Q := by
      rw [show m = j + (n - m') by omega, hl, hd'', hP, hQ']
    have s₂ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d' m' = R ++ P := by
      rw [show m' = (n - m) + j by omega, hl, hR, hR', hP]
    have s₃ : List.iterate (⇑(M.rot⁻¹ * M.flip)) d'' (n - j) = Q ++ R := by
      rw [show n - j = (n - m') + (n - m) by omega, hl, hQ, hQ', hR']
    rw [s₁] at p₁ p₂
    rw [s₂] at q₁ q₂
    rw [turnWalk_eq A h hndef hm hi s₁ hR' p₁ p₂,
      turnWalk_eq A h' hn' hm' hi' s₂ hQ' q₁ q₂,
      turnWalk_eq A (h.trans h') hndef (by omega) hd'' hP s₃ (by rw [p₁, List.append_assoc])
        (by rw [q₂, List.append_assoc]),
      ← turnList_trans A R P Q (by rw [p₂])
        (K' := walk M d) (by rw [p₁, List.append_assoc]) (by rw [p₁, List.append_assoc])
        (by rw [q₂, List.append_assoc]) q₁ q₂,
      turnList_turnList]

/-- Turning a vertex back is turning it to the side it came from. -/
theorem turnWalk_symm {d d' : D} (h : M.face d = M.face d')
    (ψ : 𝟙_ C ⟶ listObj A (walk M d')) :
    (turnWalk M A h).symm ψ = turnWalk M A h.symm ψ := by
  rw [Equiv.symm_apply_eq, turnWalk_trans, turnWalk_self]

end Walk

section Rebase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' base'' : F → D}

/-- **Two changes of the first sides of the faces compose to the change from the first choice
to the last**, on string-net spaces. -/
theorem rebase_rebase (h : ∀ f, M.face (base f) = M.face (base' f))
    (h' : ∀ f, M.face (base' f) = M.face (base'' f)) (x : space k C M o base) :
    rebase k o h' (rebase k o h x) = rebase k o (fun f => (h f).trans (h' f)) x := by
  refine LinearMap.congr_fun (f := (rebase k o h').toLinearMap ∘ₗ (rebase k o h).toLinearMap)
    (g := (rebase k o fun f => (h f).trans (h' f)).toLinearMap) (hom_ext fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rebase_mk, turnWalk_trans]

/-- Keeping the first sides of the faces does nothing to string nets. -/
theorem rebase_self (h : ∀ f, M.face (base f) = M.face (base f)) (x : space k C M o base) :
    rebase k o h x = x := by
  refine LinearMap.congr_fun (f := (rebase k o h).toLinearMap) (g := LinearMap.id)
    (hom_ext fun X ψ => ?_) x
  simp only [LinearEquiv.coe_coe, rebase_mk, turnWalk_self, LinearMap.id_apply]

/-- The inverse of a change of first sides is the change back. -/
theorem rebase_symm_apply (h : ∀ f, M.face (base f) = M.face (base' f))
    (x : space k C M o base') :
    (rebase k o h).symm x = rebase k o (fun f => (h f).symm) x := by
  rw [LinearEquiv.symm_apply_eq, rebase_rebase, rebase_self]

/-- **Two changes of the first sides of the faces compose to the change from the first choice
to the last**, on state spaces. -/
theorem stateRebase_stateRebase (h : ∀ f, M.face (base f) = M.face (base' f))
    (h' : ∀ f, M.face (base' f) = M.face (base'' f)) (x : labelSumSpace k C M o base) :
    stateRebase k o h' (stateRebase k o h x) =
      stateRebase k o (fun f => (h f).trans (h' f)) x := by
  refine LinearMap.congr_fun
    (f := (stateRebase k o h').toLinearMap ∘ₗ (stateRebase k o h).toLinearMap)
    (g := (stateRebase k o fun f => (h f).trans (h' f)).toLinearMap)
    (stateSpace_hom_ext fun l ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, stateRebase_labelIncl_labelTprod,
    turnWalk_trans]

/-- Keeping the first sides of the faces does nothing to states. -/
theorem stateRebase_self (h : ∀ f, M.face (base f) = M.face (base f))
    (x : labelSumSpace k C M o base) : stateRebase k o h x = x := by
  refine LinearMap.congr_fun (f := (stateRebase k o h).toLinearMap) (g := LinearMap.id)
    (stateSpace_hom_ext fun l ψ => ?_) x
  simp only [LinearEquiv.coe_coe, stateRebase_labelIncl_labelTprod, turnWalk_self,
    LinearMap.id_apply]

/-- The inverse of a change of first sides of the states is the change back. -/
theorem stateRebase_symm_apply (h : ∀ f, M.face (base f) = M.face (base' f))
    (x : labelSumSpace k C M o base') :
    (stateRebase k o h).symm x = stateRebase k o (fun f => (h f).symm) x := by
  rw [LinearEquiv.symm_apply_eq, stateRebase_stateRebase, stateRebase_self]

end Rebase

end StringNet
