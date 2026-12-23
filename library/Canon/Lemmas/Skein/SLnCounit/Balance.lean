/-
The value of a resolved drawing changes the signed counts of all letters alike.
-/
import Canon.Lemmas.SLnSkein.Balance
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry

/-!
# The balance of the value of a resolved drawing

At every nonzero entry of the value of a diagram of coloured strands whose coupons are vertices
the signed counts of all letters rise by the same number.

## Main results

* `Skein.SLnCounit.shiftClass_presentedVal`: diagrams whose coupons are vertices.
* `Skein.SLnCounit.exists_shift_presentedVal_resolved`: resolved drawings.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- A comparison of a product of equal strands with their word keeps the counts. -/
theorem shiftClass_listPowIso (x : Bool) : ∀ k : ℕ,
    shiftClass 0 (listPowIso (R := R) (v := v) n x k).hom
  | 0 => isRibbonGrading_shiftClass.id_mem _
  | 1 => (isRibbonGrading_shiftClass.rightUnitor _).2
  | k + 2 => isRibbonGrading_shiftClass.whiskerLeft_mem _ (shiftClass_listPowIso x (k + 1))

/-- The number of strands of a product of equal strands counted with their directions. -/
theorem signTotal_tensorList_replicate (x : Bool) : ∀ k : ℕ,
    signTotal (tensorList (List.replicate k (⟨.gen x⟩ : VectorCat R n v))).word =
      (k : ℤ) * (if x then 1 else -1)
  | 0 => by
    show (0 : ℤ) = _
    simp
  | 1 => by
    show signTotal (.gen x) = _
    simp [signTotal]
  | k + 2 => by
    show signTotal (.gen x) +
      signTotal (tensorList (List.replicate (k + 1) (⟨.gen x⟩ : VectorCat R n v))).word = _
    rw [signTotal_tensorList_replicate x (k + 1)]
    simp only [signTotal]
    push_cast
    ring

/-- **A diagram of vertices shifts all signed counts alike**: each coupon is to raise them by the
`n`-th part of the difference of the numbers of signed strands at its two bases. -/
theorem shiftClass_presentedVal [NeZero n] {A B : Boundary (VectorCat R n v)}
    (T : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hT : ∀ c, shiftClass
      ((signTotal (T.graph.baseColour T.colouring.ribbon c true).word -
        signTotal (T.graph.baseColour T.colouring.ribbon c false).word) / n)
      (T.colouring.coupon c)) :
    ∃ k : ℤ, shiftClass k (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) :=
  ⟨_, T.presentedVal_mem isRibbonGrading_shiftClass (VectorCat.isRibbon_twist v)
    (fun f => (signTotal f.right.word - signTotal f.left.word) / (n : ℤ))
    (fun Z => by simp) hA hB hT⟩

/-- **The value of a resolved drawing shifts all signed counts alike.** -/
theorem exists_shift_presentedVal_resolved [NeZero n] {N : Net n} {D : Drawing N}
    {C : Choice N} {η : ℝ} {A B : Boundary (VectorCat R n v)} (T : Diagram A B)
    (hT : T.shape = resolvedShape v D C η) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ k : ℤ, ∀ p q, (T.presentedVal (VectorCat.isRibbon_twist v) hA hB).1.1 p q ≠ 0 →
      ∀ l, signCount v B.evalObj.word q l = signCount v A.evalObj.word p l + k := by
  refine shiftClass_presentedVal T hA hB ?_
  have hs : (⟨T.graph, T.colouring⟩ : (G : RibbonGraphB) × G.Colouring (VectorCat R n v)) =
      ⟨resolvedGraph C, resolvedColouring v C⟩ :=
    congrArg (fun S : RibbonGraphB.Shape (VectorCat R n v) =>
      (⟨S.graph, S.colouring⟩ : (G : RibbonGraphB) × G.Colouring (VectorCat R n v))) hT
  have key : ∀ S : (G : RibbonGraphB) × G.Colouring (VectorCat R n v),
      S = ⟨resolvedGraph C, resolvedColouring v C⟩ →
      ∀ c, shiftClass
        ((signTotal (S.1.baseColour S.2.ribbon c true).word -
          signTotal (S.1.baseColour S.2.ribbon c false).word) / n) (S.2.coupon c) := by
    rintro _ rfl c
    change shiftClass ((signTotal .unit -
        signTotal ((resolvedGraph C).baseColour (fun _ => colour (R := R) (n := n) v) c false).word) / n)
      (eqToHom _ ≫ (listPowIso n v (!N.kind c) n).hom ≫ vertexColour v (!N.kind c))
    have hk : (signTotal .unit -
          signTotal ((resolvedGraph C).baseColour (fun _ => colour (R := R) (n := n) v) c false).word) / n =
        if (!N.kind c) then -1 else 1 := by
      rw [baseColour_resolvedGraph v C c, signTotal_tensorList_replicate, signTotal, zero_sub,
        ← mul_neg, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (NeZero.ne n))]
      cases N.kind c <;> simp
    rw [hk]
    exact isRibbonGrading_shiftClass.comp_zero_left (isRibbonGrading_shiftClass.eqToHom_mem _)
      (isRibbonGrading_shiftClass.comp_zero_left (shiftClass_listPowIso _ n)
        fun p q h => shiftClass_vertexInHom _ p q (right_ne_zero_of_mul h))
  exact key _ hs

end Skein.SLnCounit

end
