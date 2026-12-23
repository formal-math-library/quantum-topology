/-
The orthonormality relation for symbols of coloured tetrahedra.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.BiedenharnElliott

/-!
# The orthonormality relation of symbols

Two tetrahedra with opposite orientations glued along the two faces at the edge from `1` to `3`
contract, summed over that edge with the weight `d`, to the pairings of the two other pairs of
faces when the two copies of the edge from `0` to `2` have one colour, and to zero otherwise.

## Main results

* `RelativeModular.tetraSymbol_orthonormality`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

/-- The mirror composite cut at `n` is a tetrahedral composite, for any two-sided duals. -/
theorem IsPairwiseAmbidextrous.tetraCompMirror_eq (h : IsPairwiseAmbidextrous k A d)
    {i j e l m n : C} (i' : C) [ExactPairing i i'] [ExactPairing i' i]
    (hi : Pivotal.MatesAgree i i' i (iᘁ : C) (𝟙 i)) (g₁ : m ⟶ i ⊗ n) (g₂ : n ⟶ j ⊗ l)
    (g₃ : i ⊗ j ⟶ e) (g₄ : e ⊗ l ⟶ m) (hm : A m) (hn : A n) :
    d m * endScalar k (tetraCompMirror g₁ g₂ g₃ g₄) =
      d n * endScalar k (tetraComp g₂ (tensorLeftHomEquiv j i' i e g₃) g₄
        ((tensorLeftHomEquiv m i i' n).symm g₁)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = i ◁ g₂ ≫ (α_ i j l).inv ≫ g₃ ▷ l ≫ g₄ := ⟨_, rfl⟩
  rw [show tetraCompMirror g₁ g₂ g₃ g₄ = g₁ ≫ G by simp [hG, tetraCompMirror],
    ← h.key_left hn hm G g₁, ← Pivotal.leftPartialTrace_eq_of_matesAgree i i' _ hi,
    Pivotal.leftPartialTrace_comp_eq, hG, Pivotal.raiseLeft_slide i']
  simp [tetraComp]

end ModifiedTrace

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing'

omit [AddCommGroup G] in
/-- A merged vector is the split vector of the next first vertex with its left leg lowered. -/
theorem mergeAt_turn (x z x' y' z' : GenericEnd k 𝒞 X) (hx : x.flip = x') (hz : z.flip = z')
    (hz' : z'.flip = z) (w : TriangleVectors k 𝒞 X) :
    letI : ExactPairing x'.obj x.obj := endPairing (e := x'.1) (e' := x.1)
      (by subst hx; exact congrArg Subtype.val (GenericEnd.flip_flip x).symm)
    mergeAt x z x' y' z' hx hz (turnTriangles k 𝒞 X w z' y' x') =
      (tensorLeftHomEquiv z.obj x'.obj x.obj y'.obj).symm
        (splitAt x' z' y' z hz' (w x' z' y')) := by
  subst hx hz
  refine (mergeEquiv_eq_lowerLeft (k := k) (endPairing_compatible (e := x.flip.1) (e' := x.1) _ rfl)
      _).trans ?_
  exact congrArg (fun φ => (tensorLeftHomEquiv z.obj x.flip.obj x.obj y'.obj).symm
    (Pivotal.splitLast z.obj φ)) (turnVector_three (w x.flip z.flip y'))

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- Two tetrahedra glued along the two faces at a summed edge. -/
theorem tetraSymbol_orthonormality [DecidableEq (GenericEnd k 𝒞 X)]
    (c : Fin 4 → Fin 4 → GenericEnd k 𝒞 X) (hc : ∀ a b, a ≠ b → c b a = (c a b).flip)
    {g g₀ : G} {S S₀ : Finset (GenericEnd k 𝒞 X)} (hS : IsCompleteSystem k 𝒞 X g S) (hg : g ∉ X)
    (hS₀ : IsCompleteSystem k 𝒞 X g₀ S₀) (hdeg : (c 1 2).deg + (c 2 3).deg = g)
    {e : GenericEnd k 𝒞 X} (he : e ∈ S₀) {e' : GenericEnd k 𝒞 X} (he' : e' ∈ S₀)
    (A A' B B' : TriangleVectors k 𝒞 X) :
    ∑ j ∈ S, d j.1.1 * ∑ r : Fin (triangleRank hC (c 1 2) (c 2 3) j.flip),
        ∑ y : Fin (triangleRank hC (c 0 1) j (c 3 0)),
          tetraSymbol hC (setEdge GenericEnd.flip (setEdge GenericEnd.flip c 0 2 e) 1 3 j)
              ![triangleVec hC _ _ _ r, A, triangleVec hC _ _ _ y, B] *
            (tetraSymbol hC fun a b => setEdge GenericEnd.flip
                (setEdge GenericEnd.flip c 0 2 e') 1 3 j (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
              ![triangleCovec hC _ _ _ r, A', B', triangleCovec hC _ _ _ y] =
      if e = e' then (d e.1.1)⁻¹ * trianglePairing hC (c 0 3) (c 3 2) e.flip A A' *
        trianglePairing hC e (c 2 1) (c 1 0) B B' else 0 := by
  classical
  let τ := turnTriangles k 𝒞 X
  have f : ∀ a b : Fin 4, a ≠ b → (c a b).flip = c b a := fun a b h => (hc a b h).symm
  have hodd : ∀ (x j : GenericEnd k 𝒞 X) (a b : Fin 4), a ≠ b →
      setEdge GenericEnd.flip (setEdge GenericEnd.flip c 0 2 x) 1 3 j b a =
        (setEdge GenericEnd.flip (setEdge GenericEnd.flip c 0 2 x) 1 3 j a b).flip :=
    fun x j _ _ h => setEdge_odd GenericEnd.flip_flip
      (fun _ _ h => setEdge_odd GenericEnd.flip_flip hc (by decide) x h) (by decide) j h
  have hι : Function.Injective (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide
  let E' := fun j : S => basesAt hC (c 2 3) j.1.flip (c 1 2) (c 3 2) j.1 (c 2 1)
    (f 2 3 (by decide)) j.1.flip_flip (f 1 2 (by decide))
  have hres : ∑ j : S, d j.1.obj • ∑ r, (E' j).out r ≫ (E' j).into r =
      𝟙 ((c 2 3).obj ⊗ (c 1 2).obj) :=
    sum_basesAt_eq_id hC hS hg (c 2 3) (c 1 2) (c 3 2) (c 2 1) (f 2 3 (by decide))
      (f 1 2 (by decide)) ((add_comm _ _).trans hdeg)
  let f₁ := splitAt e'.flip (c 0 1) (c 1 2) (c 1 0) (f 0 1 (by decide)) (τ.symm B' _ _ _)
  let f₂ := splitAt (c 3 0) e' (c 2 3) e'.flip rfl (τ.symm A' _ _ _)
  let g₂ := mergeAt (c 3 0) (c 2 3) (c 0 3) e.flip (c 3 2) (f 3 0 (by decide)) (f 2 3 (by decide))
    (τ A _ _ _)
  let g₁ := mergeAt e.flip (c 1 2) e (c 1 0) (c 2 1) e.flip_flip (f 1 2 (by decide)) (τ B _ _ _)
  have key := hC.isTrivalentAmbidextrous.orthonormality ((c 1 0).isGenericSimple_obj hC) f₁ f₂ g₂ g₁
    (fun j : S => j.1.isGenericSimple_obj hC) E' hres
    (fun j : S => basesAt hC (c 3 0) (c 0 1) j.1 (c 0 3) (c 1 0) j.1.flip (f 3 0 (by decide))
      (f 0 1 (by decide)) rfl)
  rw [← Finset.sum_coe_sort S]
  have hterm : ∀ j : S, ∀ r y,
      tetraSymbol hC (setEdge GenericEnd.flip (setEdge GenericEnd.flip c 0 2 e) 1 3 j.1)
          ![τ.symm (triangleVec hC (c 2 3) j.1.flip (c 1 2) r), A,
            τ (triangleVec hC (c 3 0) (c 0 1) j.1 y), B] *
        (tetraSymbol hC fun a b => setEdge GenericEnd.flip
            (setEdge GenericEnd.flip c 0 2 e') 1 3 j.1 (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
          ![τ (triangleCovec hC (c 2 3) j.1.flip (c 1 2) r), A', B',
            τ.symm (triangleCovec hC (c 3 0) (c 0 1) j.1 y)] =
      hC.isTrivalentAmbidextrous.value ((c 1 0).isGenericSimple_obj hC)
          (tetraComp f₁ f₂ ((E' j).out r)
            ((basesAt hC (c 3 0) (c 0 1) j.1 (c 0 3) (c 1 0) j.1.flip (f 3 0 (by decide))
              (f 0 1 (by decide)) rfl).out y)) *
        hC.isTrivalentAmbidextrous.value ((c 1 0).isGenericSimple_obj hC) (tetraCompMirror
          ((basesAt hC (c 3 0) (c 0 1) j.1 (c 0 3) (c 1 0) j.1.flip (f 3 0 (by decide))
            (f 0 1 (by decide)) rfl).into y) ((E' j).into r) g₂ g₁) := by
    intro j r y
    rw [mul_comm]
    have h2 : ∀ w : TriangleVectors k 𝒞 X, τ (τ w) = τ.symm w := fun w => by
      rw [LinearEquiv.eq_symm_apply]; exact turnTriangles_three w
    have h2' : ∀ w : TriangleVectors k 𝒞 X, τ.symm (τ.symm w) = τ w := fun w => by
      rw [LinearEquiv.symm_apply_eq, h2]
    congr 1
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
      have hn : ∀ a i, σ (faceFrame a i) = faceFrame (σ a) (i + ![1, 2, 1, 0] a) := by
        decide +kernel
      have hs : ∀ a, σ a = ![1, 3, 2, 0] a := by decide +kernel
      rw [← tetraSymbol_relabel hC (fun a b => setEdge GenericEnd.flip
            (setEdge GenericEnd.flip c 0 2 e') 1 3 j.1 (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
          (fun a b h => hodd e' j.1 _ _ (hι.ne h)) σ _ hn,
        tetraSymbol_eq_ordered hC (fun a b h => hodd e' j.1 _ _ (hι.ne (σ.injective.ne h)))]
      simp only [hs, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
        Function.iterate_zero, Function.iterate_succ, id_eq, Function.comp_apply]
      simp only [τ] at h2 ⊢
      simp only [h2, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rfl
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hn : ∀ a i, σ (faceFrame a i) = faceFrame (σ a) (i + ![2, 1, 0, 2] a) := by
        decide +kernel
      have hs : ∀ a, σ a = ![1, 2, 0, 3] a := by decide +kernel
      rw [← tetraSymbol_relabel hC _ (hodd e j.1) σ _ hn,
        tetraSymbol_eq_ordered hC (fun a b h => hodd e j.1 _ _ (σ.injective.ne h))]
      simp only [hs, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
        Function.iterate_zero, Function.iterate_succ, id_eq, Function.comp_apply]
      simp only [τ] at h2 h2' ⊢
      simp only [h2, h2', LinearEquiv.apply_symm_apply]
      let : ExactPairing (c 3 0).obj (c 0 3).obj :=
        endPairing (e := (c 3 0).1) (e' := (c 0 3).1) (congrArg Subtype.val (hc 3 0 (by decide)))
      let : ExactPairing (c 0 3).obj (c 3 0).obj :=
        endPairing (e := (c 0 3).1) (e' := (c 3 0).1) (congrArg Subtype.val (hc 0 3 (by decide)))
      have hm : Pivotal.MatesAgree (c 3 0).obj (c 0 3).obj (c 3 0).obj
          ((c 3 0).objᘁ : C) (𝟙 (c 3 0).obj) :=
        endPairing_compatible _ (congrArg Subtype.val (hc 0 3 (by decide)))
      rw [hC.isTrivalentAmbidextrous.value_eq_mul_endScalar ((c 1 0).isGenericSimple_obj hC),
        hC.isPairwiseAmbidextrous.tetraCompMirror_eq (c 0 3).obj hm _ _ g₂ g₁
          ((c 1 0).isGenericSimple_obj hC) (j.1.isGenericSimple_obj hC),
        ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (j.1.isGenericSimple_obj hC)]
      have e₂ : g₂ = (tensorLeftHomEquiv (c 2 3).obj (c 0 3).obj (c 3 0).obj e.flip.obj).symm
          (splitAt (c 0 3) (c 3 2) e.flip (c 2 3) (f 3 2 (by decide)) (A _ _ _)) :=
        mergeAt_turn _ _ _ _ _ (f 3 0 (by decide)) (f 2 3 (by decide)) (f 3 2 (by decide)) A
      have e₄ := mergeAt_turn (c 0 3) (c 1 0) (c 3 0) j.1 (c 0 1) (f 0 3 (by decide))
        (f 1 0 (by decide)) (f 0 1 (by decide)) (triangleVec hC (c 3 0) (c 0 1) j.1 y)
      rw [e₂, Equiv.apply_symm_apply]
      refine congrArg _ ?_
      exact congr (congr (congr (congrArg tetraComp rfl) rfl) rfl) e₄
  trans ∑ j : S, d j.1.obj * ∑ r, ∑ y,
      hC.isTrivalentAmbidextrous.value ((c 1 0).isGenericSimple_obj hC)
          (tetraComp f₁ f₂ ((E' j).out r)
            ((basesAt hC (c 3 0) (c 0 1) j.1 (c 0 3) (c 1 0) j.1.flip (f 3 0 (by decide))
              (f 0 1 (by decide)) rfl).out y)) *
        hC.isTrivalentAmbidextrous.value ((c 1 0).isGenericSimple_obj hC) (tetraCompMirror
          ((basesAt hC (c 3 0) (c 0 1) j.1 (c 0 3) (c 1 0) j.1.flip (f 3 0 (by decide))
            (f 0 1 (by decide)) rfl).into y) ((E' j).into r) g₂ g₁)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [(j.1).dim_obj hC]
    congr 1
    have u02 : ∀ a b, Function.update (Function.update ![0, A, 0, B] 0 a) 2 b =
        ![a, A, b, B] := fun a b => by funext i; fin_cases i <;> simp
    have u03 : ∀ a b, Function.update (Function.update ![0, A', B', 0] 0 a) 3 b =
        ![a, A', B', b] := fun a b => by funext i; fin_cases i <;> simp
    let P := twoSlots (tetraSymbol hC (setEdge GenericEnd.flip
      (setEdge GenericEnd.flip c 0 2 e) 1 3 j.1)) ![0, A, 0, B] 0 2 (by decide)
    let Q := twoSlots (tetraSymbol hC fun a b => setEdge GenericEnd.flip
      (setEdge GenericEnd.flip c 0 2 e') 1 3 j.1 (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
      ![0, A', B', 0] 0 3 (by decide)
    have hP : ∀ a b, P a b = tetraSymbol hC (setEdge GenericEnd.flip
        (setEdge GenericEnd.flip c 0 2 e) 1 3 j.1) ![a, A, b, B] := fun a b =>
      congrArg (tetraSymbol hC _) (u02 a b)
    have hQ : ∀ a b, Q a b = (tetraSymbol hC fun a b => setEdge GenericEnd.flip
        (setEdge GenericEnd.flip c 0 2 e') 1 3 j.1 (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
        ![a, A', B', b] := fun a b => congrArg (tetraSymbol hC _) (u03 a b)
    simp only [← hP, ← hQ]
    calc
      _ = ∑ r, ∑ y, P (triangleVec hC (c 1 2) (c 2 3) j.1.flip r)
            (τ (triangleVec hC (c 3 0) (c 0 1) j.1 y)) *
          Q (triangleCovec hC (c 1 2) (c 2 3) j.1.flip r)
            (τ.symm (triangleCovec hC (c 3 0) (c 0 1) j.1 y)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        let F := P (triangleVec hC (c 1 2) (c 2 3) j.1.flip r)
        let F' := Q (triangleCovec hC (c 1 2) (c 2 3) j.1.flip r)
        refine (sum_copairing_turn hC (c 0 1) j.1 (c 3 0) F F').trans ?_
        refine (sum_copairing_turn hC j.1 (c 3 0) (c 0 1) (F ∘ₗ τ.symm.toLinearMap)
          (F' ∘ₗ τ.toLinearMap)).trans (Finset.sum_congr rfl fun y _ => ?_)
        have h : ∀ w, τ (τ w) = τ.symm w := fun w => by
          rw [LinearEquiv.eq_symm_apply]; exact turnTriangles_three w
        have h' : ∀ w, τ.symm (τ.symm w) = τ w := fun w => by
          rw [LinearEquiv.symm_apply_eq, h]
        exact congrArg₂ (fun a b => F a * F' b) (h' _) (h _)
      _ = _ := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (sum_copairing_turn hC (c 1 2) (c 2 3) j.1.flip
          (P.flip (τ (triangleVec hC (c 3 0) (c 0 1) j.1 y)))
          (Q.flip (τ.symm (triangleCovec hC (c 3 0) (c 0 1) j.1 y)))).trans
            (Finset.sum_congr rfl fun r _ => ?_)
        simp only [LinearMap.flip_apply, hP, hQ]
        exact hterm j r y
  refine key.trans ?_
  have hA := e'.flip.isGenericSimple_obj hC
  by_cases h : e = e'
  · subst h
    obtain ⟨a, ha⟩ := hC.isTrivalentAmbidextrous.exists_smul_id hA (f₂ ≫ g₂)
    have e₁ : hC.isTrivalentAmbidextrous.value ((c 1 0).isGenericSimple_obj hC) (f₁ ≫ g₁) =
        trianglePairing hC e (c 2 1) (c 1 0) B B' := by
      calc _ = trianglePairing hC e.flip (c 0 1) (c 1 2) (τ.symm B') (τ B) := by
            rw [trianglePairing_eq hC e (c 1 0) (c 2 1) e.flip_flip (f 0 1 (by decide))
              (f 1 2 (by decide)), hC.isTrivalentAmbidextrous.value_eq_mul_endScalar]
            rfl
        _ = trianglePairing hC (c 0 1) (c 1 2) e.flip B' B := by
            rw [← trianglePairing_turn hC e.flip (c 0 1) (c 1 2), LinearEquiv.apply_symm_apply,
              LinearEquiv.symm_apply_apply]
        _ = _ := by
            rw [← trianglePairing_swap, e.flip_flip, f 1 2 (by decide), f 0 1 (by decide)]
    have e₂ : hC.isTrivalentAmbidextrous.value hA (f₂ ≫ g₂) =
        trianglePairing hC (c 0 3) (c 3 2) e.flip A A' := by
      calc _ = trianglePairing hC (c 3 0) e (c 2 3) (τ.symm A') (τ A) := by
            rw [trianglePairing_eq hC (c 0 3) e.flip (c 3 2) (f 3 0 (by decide)) rfl
              (f 2 3 (by decide)), hC.isTrivalentAmbidextrous.value_eq_mul_endScalar]
            rfl
        _ = trianglePairing hC e (c 2 3) (c 3 0) A' A := by
            rw [← trianglePairing_turn hC (c 3 0) e (c 2 3), LinearEquiv.apply_symm_apply,
              LinearEquiv.symm_apply_apply]
        _ = _ := by
            rw [← trianglePairing_swap, f 2 3 (by decide), f 3 0 (by decide)]
    rw [ha, hC.isTrivalentAmbidextrous.value_smul_id, e.flip.dim_obj hC] at e₂
    rw [if_pos rfl, ← e₁, ← e₂, ha, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, map_smul, smul_eq_mul]
    have hd : d e.1.1 ≠ 0 := hC.dim_ne_zero _ e.2
    change _ = (d e.1.1)⁻¹ * (d e.1.1 * a) * _
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · have h0 : f₂ ≫ g₂ = 0 := hS₀.flip hC |>.eq_zero_of_ne hC
      (Finset.mem_map_of_mem _ he') (Finset.mem_map_of_mem _ he)
      (fun h' => h (GenericEnd.flip_flip.injective h').symm) _
    rw [if_neg h, h0]
    simp

end RelativeModular
