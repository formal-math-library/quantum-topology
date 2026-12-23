/-
The value of a resolved drawing when the sign of the parameter is changed.
-/
import Canon.Lemmas.SLnSkein.SignSymmetry
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry

/-!
# The value of a resolved drawing under the change of the sign of the parameter

Let the ring endomorphism `σ` send the parameter `v` to `-v`.  The value of a diagram of strands
of three colours whose coupons are vertices is multiplied by the sign of the number of its
coupons, entry by entry; in particular the value of a resolved drawing by the sign of the number
of its vertices.

## Main results

* `Skein.SLnCounit.map_entry_presentedVal`: diagrams whose coupons are vertices.
* `Skein.SLnCounit.map_entry_presentedVal_resolved`: resolved drawings.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {v : Rˣ} {σ : R →+* R}

/-- The sign of a degree passes to the entries. -/
theorem map_entry {n k : ℕ} {X Y : VectorCat R n v} {f : X ⟶ Y} (hf : signClass σ k f)
    (a b : List (Fin n)) : σ (entry f a b) = (-1) ^ k * entry f a b := by
  simp only [entry, map_sum, Finset.mul_sum, apply_ite σ, map_zero, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hf p q]

/-- A comparison of a product of equal strands with their word has degree zero. -/
theorem signClass_listPowIso (hσ : σ v = -v) (x : Bool) : ∀ k : ℕ,
    signClass σ 0 (listPowIso (R := R) (v := v) 3 x k).hom
  | 0 => (isRibbonGrading_signClass (by decide) hσ).id_mem _
  | 1 => ((isRibbonGrading_signClass (by decide) hσ).rightUnitor _).2
  | k + 2 => (isRibbonGrading_signClass (by decide) hσ).whiskerLeft_mem _
      (signClass_listPowIso hσ x (k + 1))

/-- **The colour of a coupon of three strands changes the sign.** -/
theorem signClass_vertexColour (hσ : σ v = -v) (x : Bool) : signClass σ 1 (vertexColour (n := 3) v x) := by
  refine RMat.SignEntries.smul ?_ (signClass_vertexInHom hσ x)
  have h : ∀ i : Fin 3, Units.map σ.toMonoidHom (wallConst v i) = wallConst v i := fun i =>
    Units.ext (map_wallConst (by decide) hσ i).1
  exact congrArg Units.val (show Units.map σ.toMonoidHom (∏ i : Fin 3, wallConst v i)⁻¹ = _ by
    rw [map_inv, map_prod, Finset.prod_congr rfl fun i _ => h i])

/-- **The value of a diagram whose coupons are vertices** changes by the sign of the number of
the coupons. -/
theorem map_entry_presentedVal (hσ : σ v = -v) {A B : Boundary (VectorCat R 3 v)}
    (T : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hT : ∀ c, T.graph.baseColour T.colouring.ribbon c false ≠
        T.graph.baseColour T.colouring.ribbon c true ∧
      signClass σ 1 (T.colouring.coupon c)) (a b : List (Fin 3)) :
    σ (entry (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b) =
      (-1) ^ T.graph.coupons * entry (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b := by
  classical
  let k : Arrow (VectorCat R 3 v) → ℕ := fun f => if f.left = f.right then 0 else 1
  have hk : ∀ c, k (Arrow.mk (T.colouring.coupon c)) = 1 := fun c => if_neg (hT c).1
  have h := T.presentedVal_mem (isRibbonGrading_signClass (n := 3) (by decide) hσ)
    (VectorCat.isRibbon_twist v) k (fun _ => if_pos rfl) hA hB
    fun c => (hk c).symm ▸ (hT c).2
  rw [Finset.sum_congr rfl fun c _ => hk c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  exact map_entry h a b

/-- **The value of a resolved drawing** changes by the sign of the number of the vertices. -/
theorem map_entry_presentedVal_resolved (hσ : σ v = -v) {N : Net 3} {D : Drawing N}
    {C : Choice N} {η : ℝ} {A B : Boundary (VectorCat R 3 v)} (T : Diagram A B)
    (hT : T.shape = resolvedShape v D C η) (hA : A.IsCentred) (hB : B.IsCentred)
    (a b : List (Fin 3)) :
    σ (entry (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b) =
      (-1) ^ N.vertices * entry (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b := by
  have hs : (⟨T.graph, T.colouring⟩ : (G : RibbonGraphB) × G.Colouring (VectorCat R 3 v)) =
      ⟨resolvedGraph C, resolvedColouring v C⟩ :=
    congrArg (fun S : RibbonGraphB.Shape (VectorCat R 3 v) =>
      (⟨S.graph, S.colouring⟩ : (G : RibbonGraphB) × G.Colouring (VectorCat R 3 v))) hT
  have hvert : T.graph.coupons = N.vertices :=
    congrArg (fun S : (G : RibbonGraphB) × G.Colouring (VectorCat R 3 v) => S.1.coupons) hs
  rw [← hvert]
  refine map_entry_presentedVal hσ T hA hB ?_ a b
  have key : ∀ S : (G : RibbonGraphB) × G.Colouring (VectorCat R 3 v),
      S = ⟨resolvedGraph C, resolvedColouring v C⟩ →
      ∀ c, S.1.baseColour S.2.ribbon c false ≠ S.1.baseColour S.2.ribbon c true ∧
        signClass σ 1 (S.2.coupon c) := by
    rintro _ rfl c
    refine ⟨?_, ?_⟩
    · rw [show (resolvedColouring v C).ribbon = fun _ => colour (R := R) v from rfl,
        baseColour_resolvedGraph v C c]
      exact fun e => nomatch congrArg (fun X : VectorCat R 3 v => X.word) e
    · change signClass σ 1 (eqToHom _ ≫ (listPowIso 3 v (!N.kind c) 3).hom ≫
        vertexColour v (!N.kind c))
      exact (isRibbonGrading_signClass (by decide) hσ).comp_zero_left
        ((isRibbonGrading_signClass (by decide) hσ).eqToHom_mem _)
        ((isRibbonGrading_signClass (by decide) hσ).comp_zero_left
          (signClass_listPowIso hσ _ 3) (signClass_vertexColour hσ _))
  exact key _ hs

end Skein.SLnCounit

end
