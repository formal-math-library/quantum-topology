/-
The Biedenharn–Elliott identity for symbols of coloured tetrahedra.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Contraction

/-!
# The Biedenharn–Elliott identity of symbols

Two positively ordered tetrahedra on five vertices with the common face `0, 2, 4` have the same
contraction as three tetrahedra around the edge from `1` to `3`, summed over a complete system
with the weight `d`.

## Main results

* `RelativeModular.tetraSymbol_biedenharnElliott`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G] in
/-- Recolouring an edge keeps colours odd. -/
theorem setEdge_odd {K V : Type*} [DecidableEq V] {flip : K → K} (hf : Function.Involutive flip)
    {c : V → V → K} (hc : ∀ a b, a ≠ b → c b a = flip (c a b)) {p q : V} (hpq : p ≠ q) (x : K)
    {a b : V} (h : a ≠ b) : setEdge flip c p q x b a = flip (setEdge flip c p q x a b) := by
  unfold setEdge
  by_cases h1 : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h, h.symm]
  · by_cases h2 : a = q ∧ b = p
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h, h.symm, hf _]
    · rw [if_neg fun h' => h2 ⟨h'.2, h'.1⟩, if_neg fun h' => h1 ⟨h'.2, h'.1⟩, if_neg h1,
        if_neg h2]
      exact hc a b h

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- Two tetrahedra with a common face against three around an edge. -/
theorem tetraSymbol_biedenharnElliott (c : Fin 5 → Fin 5 → GenericEnd k 𝒞 X)
    (hc : ∀ a b, a ≠ b → c b a = (c a b).flip) {g : G} {S : Finset (GenericEnd k 𝒞 X)}
    (hS : IsCompleteSystem k 𝒞 X g S) (hg : g ∉ X) (hdeg : (c 1 2).deg + (c 2 3).deg = g)
    (A B C' D E F : TriangleVectors k 𝒞 X) :
    ∑ r : Fin (triangleRank hC (c 0 2) (c 2 4) (c 4 0)),
      (tetraSymbol hC fun a b => c (![0, 2, 3, 4] a) (![0, 2, 3, 4] b))
          ![A, B, triangleVec hC _ _ _ r, C'] *
        (tetraSymbol hC fun a b => c (![0, 1, 2, 4] a) (![0, 1, 2, 4] b))
          ![D, triangleCovec hC _ _ _ r, E, F] =
    ∑ j ∈ S, d j.1.1 * ∑ r : Fin (triangleRank hC (c 1 2) (c 2 3) j.flip),
      ∑ y : Fin (triangleRank hC (c 0 1) j (c 3 0)),
        ∑ z : Fin (triangleRank hC j (c 3 4) (c 4 1)),
      (tetraSymbol hC fun a b =>
          setEdge GenericEnd.flip c 1 3 j (![0, 1, 2, 3] a) (![0, 1, 2, 3] b))
          ![triangleVec hC _ _ _ r, C', triangleVec hC _ _ _ y, F] *
        (tetraSymbol hC fun a b =>
          setEdge GenericEnd.flip c 1 3 j (![0, 1, 3, 4] a) (![0, 1, 3, 4] b))
          ![triangleVec hC _ _ _ z, B, E, triangleCovec hC _ _ _ y] *
        (tetraSymbol hC fun a b =>
          setEdge GenericEnd.flip c 1 3 j (![1, 2, 3, 4] a) (![1, 2, 3, 4] b))
          ![A, triangleCovec hC _ _ _ z, D, triangleCovec hC _ _ _ r] := by
  classical
  let τ := turnTriangles k 𝒞 X
  have hne : ∀ ι : Fin 4 → Fin 5, Function.Injective ι → ∀ a b, a ≠ b →
      c (ι b) (ι a) = (c (ι a) (ι b)).flip := fun ι hι a b h => hc _ _ (hι.ne h)
  have hnej : ∀ (j : GenericEnd k 𝒞 X) (ι : Fin 4 → Fin 5), Function.Injective ι → ∀ a b, a ≠ b →
      setEdge GenericEnd.flip c 1 3 j (ι b) (ι a) =
        (setEdge GenericEnd.flip c 1 3 j (ι a) (ι b)).flip :=
    fun j ι hι a b h => setEdge_odd GenericEnd.flip_flip hc (by decide) j (hι.ne h)
  have f : ∀ a b : Fin 5, a ≠ b → (c a b).flip = c b a := fun a b h => (hc a b h).symm
  let E' := fun j : S => basesAt hC (c 2 3) j.1.flip (c 1 2) (c 3 2) j.1 (c 2 1)
    (f 2 3 (by decide)) j.1.flip_flip (f 1 2 (by decide))
  have hres : ∑ j : S, d j.1.obj • ∑ r, (E' j).out r ≫ (E' j).into r =
      𝟙 ((c 2 3).obj ⊗ (c 1 2).obj) :=
    sum_basesAt_eq_id hC hS hg (c 2 3) (c 1 2) (c 3 2) (c 2 1) (f 2 3 (by decide))
      (f 1 2 (by decide)) ((add_comm _ _).trans hdeg)
  have key := hC.isTrivalentAmbidextrous.biedenharnElliott ((c 0 4).isGenericSimple_obj hC)
    ((c 1 4).isGenericSimple_obj hC) ((c 0 3).isGenericSimple_obj hC)
    (splitAt (c 1 4) (c 4 0) (c 0 1) (c 0 4) (f 4 0 (by decide)) (τ E _ _ _))
    (splitAt (c 2 4) (c 4 1) (c 1 2) (c 1 4) (f 4 1 (by decide)) (τ D _ _ _))
    (splitAt (c 3 4) (c 4 2) (c 2 3) (c 2 4) (f 4 2 (by decide)) (τ A _ _ _))
    (mergeAt (c 1 2) (c 0 1) (c 2 1) (c 0 2) (c 1 0) (f 1 2 (by decide)) (f 0 1 (by decide))
      (τ.symm F _ _ _))
    (mergeAt (c 2 3) (c 0 2) (c 3 2) (c 0 3) (c 2 0) (f 2 3 (by decide)) (f 0 2 (by decide))
      (τ.symm C' _ _ _))
    (mergeAt (c 3 4) (c 0 3) (c 4 3) (c 0 4) (c 3 0) (f 3 4 (by decide)) (f 0 3 (by decide))
      (τ.symm B _ _ _))
    (basesAt hC (c 2 4) (c 4 0) (c 0 2) (c 4 2) (c 0 4) (c 2 0) (f 2 4 (by decide))
      (f 4 0 (by decide)) (f 0 2 (by decide)))
    (fun j : S => j.1.isGenericSimple_obj hC) E' hres
    (fun j : S => basesAt hC (c 3 4) (c 4 1) j.1 (c 4 3) (c 1 4) j.1.flip (f 3 4 (by decide))
      (f 4 1 (by decide)) rfl)
    (fun j : S => basesAt hC j.1 (c 3 0) (c 0 1) j.1.flip (c 0 3) (c 1 0) rfl
      (f 3 0 (by decide)) (f 0 1 (by decide)))
  calc
    _ = ∑ r : Fin (triangleRank hC (c 2 4) (c 4 0) (c 0 2)),
        (tetraSymbol hC fun a b => c (![0, 2, 3, 4] a) (![0, 2, 3, 4] b))
            ![A, B, τ.symm (triangleVec hC (c 2 4) (c 4 0) (c 0 2) r), C'] *
          (tetraSymbol hC fun a b => c (![0, 1, 2, 4] a) (![0, 1, 2, 4] b))
            ![D, τ (triangleCovec hC (c 2 4) (c 4 0) (c 0 2) r), E, F] := by
      have h := sum_copairing_turn hC (c 0 2) (c 2 4) (c 4 0)
        ((tetraSymbol hC fun a b => c (![0, 2, 3, 4] a) (![0, 2, 3, 4] b)).toLinearMap
          ![A, B, 0, C'] 2)
        ((tetraSymbol hC fun a b => c (![0, 1, 2, 4] a) (![0, 1, 2, 4] b)).toLinearMap
          ![D, 0, E, F] 1)
      simp only [MultilinearMap.toLinearMap_apply] at h
      have u2 : ∀ w, Function.update ![A, B, 0, C'] 2 w = ![A, B, w, C'] := fun w => by
        funext i; fin_cases i <;> simp
      have u1 : ∀ w, Function.update ![D, 0, E, F] 1 w = ![D, w, E, F] := fun w => by
        funext i; fin_cases i <;> simp
      simp only [u1, u2] at h
      exact h
    _ = _ := by
      refine ((Finset.sum_congr rfl fun r _ => ?_).trans key).trans ?_
      · rw [tetraSymbol_eq_ordered hC (hne _ (by decide)),
          tetraSymbol_eq_ordered hC (hne _ (by decide)), mul_comm]
        simp only [Matrix.cons_val, τ, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        rfl
      · rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(j.1).dim_obj hC]
        congr 1
        have h := sum_copairing_turn_three hC (c 1 2) (c 2 3) j.1.flip (c 0 1) j.1 (c 3 0)
          j.1 (c 3 4) (c 4 1)
          (twoSlots (tetraSymbol hC fun a b =>
              setEdge GenericEnd.flip c 1 3 j.1 (![0, 1, 2, 3] a) (![0, 1, 2, 3] b))
            ![0, C', 0, F] 0 2 (by decide))
          (twoSlots (tetraSymbol hC fun a b =>
              setEdge GenericEnd.flip c 1 3 j.1 (![0, 1, 3, 4] a) (![0, 1, 3, 4] b))
            ![0, B, E, 0] 0 3 (by decide))
          (twoSlots (tetraSymbol hC fun a b =>
              setEdge GenericEnd.flip c 1 3 j.1 (![1, 2, 3, 4] a) (![1, 2, 3, 4] b))
            ![A, 0, D, 0] 1 3 (by decide))
        simp only [twoSlots, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.toLinearMap_apply] at h
        have u02 : ∀ a b, Function.update (Function.update ![0, C', 0, F] 0 a) 2 b =
            ![a, C', b, F] := fun a b => by funext i; fin_cases i <;> simp
        have u03 : ∀ a b, Function.update (Function.update ![0, B, E, 0] 0 a) 3 b =
            ![a, B, E, b] := fun a b => by funext i; fin_cases i <;> simp
        have u13 : ∀ a b, Function.update (Function.update ![A, 0, D, 0] 1 a) 3 b =
            ![A, a, D, b] := fun a b => by funext i; fin_cases i <;> simp
        simp only [u02, u03, u13] at h
        refine Eq.trans ?_ h.symm
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun y _ => ?_
        rw [tetraSymbol_eq_ordered hC (hnej _ _ (by decide)),
          tetraSymbol_eq_ordered hC (hnej _ _ (by decide)),
          tetraSymbol_eq_ordered hC (hnej _ _ (by decide))]
        simp only [Matrix.cons_val, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        refine Eq.trans ?_ ((by intros; ring : ∀ a b c : k, c * b * a = a * b * c) _ _ _)
        rfl

end RelativeModular
