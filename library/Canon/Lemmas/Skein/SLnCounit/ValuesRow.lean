/-
Rows of coloured strands and the coupon of a vertex.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponValue
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Canon.Lemmas.Skein.SLnCounit.ValuesArc
import Canon.Lemmas.Skein.SLnCounit.ValuesJuxtapose

/-!
# Rows of coloured strands and the coupon of a vertex

A row of equal signed colours is a word of equal strands, so a sink or source is the colour of a
coupon on such a row; its entries are the weights of the vertex.  Sums over the indices of a word
are sums over words of states, and a morphism beside an identity acts on its part of the states.

## Main definitions

* `Skein.SLnCounit.letterW`, `Skein.SLnCounit.rowW`: the rows.
* `Skein.SLnCounit.rowHom`: the vertex on a row.

## Main results

* `Skein.SLnCounit.entry_vertexColour`, `Skein.SLnCounit.entry_rowHom`: the entries.
* `Skein.SLnCounit.eqToHom_listPowIso_comp_vertexColour`: the colour of a resolved coupon is a
  vertex on a row.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- The entries of a sum over the states of a word. -/
theorem sum_stateList {w : Word Bool} {N : ℕ} (h : strandCount w = N) (F : List (Fin n) → R) :
    ∑ p, F (stateList v w p) = ∑ g : Fin N → Fin n, F (List.ofFn g) := by
  refine Fintype.sum_bijective
    (fun p i => (stateList v w p)[i.1]'(by rw [length_stateList, h]; exact i.2)) ⟨?_, ?_⟩ _ _ ?_
  · intro p q e
    refine stateList_injective w (List.ext_getElem ?_ fun i hi _ => ?_)
    · rw [length_stateList, length_stateList]
    · exact congrFun e ⟨i, by rwa [length_stateList, h] at hi⟩
  · intro g
    obtain ⟨p, hp⟩ := exists_stateList_eq v w (List.ofFn g) (by rw [List.length_ofFn, h])
    exact ⟨p, funext fun i => by simp [hp]⟩
  · intro p
    refine congrArg F (List.ext_getElem ?_ fun i _ _ => ?_)
    · exact (length_stateList w p).trans (h.trans List.length_ofFn.symm)
    · simp

/-- The entries of a sum over the states of two strands. -/
theorem sum_stateList_two {w : Word Bool} (h : strandCount w = 2) (F : List (Fin n) → R) :
    ∑ p, F (stateList v w p) = ∑ c, ∑ d, F [c, d] := by
  rw [sum_stateList h, ← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Fin n)).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [List.ofFn_succ]

/-- A morphism beside an identity on its left acts on the right part of the states. -/
theorem entry_whiskerLeft_comp {W Y Y' Z : VectorCat R n v} (f : Y ⟶ Y') (g : W ⊗ Y' ⟶ Z)
    {a : List (Fin n)} (ha : a.length = strandCount W.word) (a' c : List (Fin n)) :
    entry (W ◁ f ≫ g) (a ++ a') c =
      ∑ q, entry f a' (stateList v Y'.word q) * entry g (a ++ stateList v Y'.word q) c := by
  obtain ⟨p, rfl⟩ := exists_stateList_eq v W.word a ha
  rw [entry_comp, ← id_tensorHom]
  refine (RMat.sum_tensorObj (X := (vectorBraiding (R := R) n v).val W.word)
    (Y := (vectorBraiding (R := R) n v).val Y'.word) _).trans ?_
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun q _ => ?_
    show entry (𝟙 W ⊗ₘ f) (_ ++ a') (stateList v W.word p ++ _) * _ = _
    rw [entry_tensorHom _ _ ha ha, entry_id, if_pos ⟨ha, rfl⟩, one_mul]
    rfl
  · intro p' _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    show entry (𝟙 W ⊗ₘ f) (_ ++ a') (stateList v W.word p' ++ _) * _ = _
    rw [entry_tensorHom _ _ ha (length_stateList _ _), entry_id,
      if_neg fun e => hp (stateList_injective _ e.2).symm, zero_mul, zero_mul]
  · simp

/-- A morphism beside an identity on its right acts on the left part of the states. -/
theorem entry_whiskerRight_comp {W Y Y' Z : VectorCat R n v} (f : Y ⟶ Y') (g : Y' ⊗ W ⟶ Z)
    {a : List (Fin n)} (ha : a.length = strandCount Y.word) (a' c : List (Fin n))
    (ha' : a'.length = strandCount W.word) :
    entry (f ▷ W ≫ g) (a ++ a') c =
      ∑ q, entry f a (stateList v Y'.word q) * entry g (stateList v Y'.word q ++ a') c := by
  obtain ⟨p, rfl⟩ := exists_stateList_eq v W.word a' ha'
  rw [entry_comp, ← tensorHom_id]
  refine (RMat.sum_tensorObj (X := (vectorBraiding (R := R) n v).val Y'.word)
    (Y := (vectorBraiding (R := R) n v).val W.word) _).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single p]
  · show entry (f ⊗ₘ 𝟙 W) (a ++ _) (stateList v Y'.word q ++ _) * _ = _
    rw [entry_tensorHom _ _ ha (length_stateList _ _), entry_id, if_pos ⟨ha', rfl⟩, mul_one]
    rfl
  · intro p' _ hp
    show entry (f ⊗ₘ 𝟙 W) (a ++ _) (stateList v Y'.word q ++ stateList v W.word p') * _ = _
    rw [entry_tensorHom _ _ ha (length_stateList _ _), entry_id,
      if_neg fun e => hp (stateList_injective _ e.2).symm, mul_zero, zero_mul]
  · simp

variable (v)

/-- The signed colour of an end of kind `k`. -/
def letterW (k : Bool) : FreeMonoidalCategory (VectorCat R n v × Bool) :=
  FreeMonoidalCategory.of (colour v, k)

/-- A row of `m` ends of kind `k`. -/
def rowW (k : Bool) : ℕ → FreeMonoidalCategory (VectorCat R n v × Bool)
  | 0 => FreeMonoidalCategory.unit
  | m + 1 => (letterW v k).tensor (rowW k m)

/-- An end of kind `k` is a strand of the other letter. -/
theorem obj_letterW (k : Bool) :
    obj (letterW v k) = (⟨.gen (!k)⟩ : VectorCat R n v) := by
  cases k <;> rfl

/-- A row is a word of equal strands. -/
def rowGenIso (k : Bool) : ∀ m, obj (rowW v k m) ≅ (⟨genPow (!k) m⟩ : VectorCat R n v)
  | 0 => Iso.refl _
  | m + 1 => eqToIso (obj_letterW v k) ⊗ᵢ rowGenIso k m

/-- A row with one more end on its right is a word of equal strands. -/
def snocGenIso (k : Bool) (m : ℕ) :
    obj ((rowW v k m).tensor (letterW v k)) ≅ (⟨genPow (!k) (m + 1)⟩ : VectorCat R n v) :=
  (rowGenIso v k m ⊗ᵢ eqToIso (obj_letterW v k)) ≪≫ VectorCat.genPowSnoc v (!k) m

/-- The comparison of a row with a word keeps the states. -/
theorem Preserves.rowGenIso (k : Bool) : ∀ m,
    Preserves (Skein.SLnCounit.rowGenIso (R := R) (n := n) v k m).hom
  | 0 => Preserves.id _
  | m + 1 => (Preserves.eqToHom (obj_letterW v k)).tensorHom (Preserves.rowGenIso k m)

/-- The reassociation of equal strands keeps the states. -/
theorem Preserves.genPowSnoc (x : Bool) : ∀ m,
    Preserves (VectorCat.genPowSnoc (R := R) (n := n) v x m).hom
  | 0 => (Preserves.leftUnitor _).comp (Preserves.inv (Preserves.rightUnitor _))
  | m + 1 => (Preserves.associator _ _ _).comp ((Preserves.genPowSnoc x m).whiskerLeft _)

/-- The comparison of an extended row with a word keeps the states. -/
theorem Preserves.snocGenIso (k : Bool) (m : ℕ) :
    Preserves (Skein.SLnCounit.snocGenIso (R := R) (n := n) v k m).hom :=
  ((Preserves.rowGenIso v k m).tensorHom (Preserves.eqToHom (obj_letterW v k))).comp
    (Preserves.genPowSnoc v (!k) m)

/-- The entries of a vertex. -/
theorem entry_vertexColour (x : Bool) (w : Fin n → Fin n) :
    entry (vertexColour (R := R) v x) (List.ofFn w) [] = vertexOut v w := by
  have h := entry_stateList (VectorCat.vertexInHom (R := R) (n := n) v x)
    ((powStates v x n).symm w) PUnit.unit
  rw [stateList_genPow, Equiv.apply_symm_apply] at h
  rw [vertexColour, entry_smul]
  refine (congrArg _ h).trans ?_
  show _ * vertexIn v (powStates v x n ((powStates v x n).symm w)) = _
  rw [Equiv.apply_symm_apply, vertexIn, ← mul_assoc, ← Units.coe_prod, Units.inv_mul, one_mul]

/-- The vertex of a kind on an object compared with a word of equal strands. -/
def rowHom {k : Bool} {X : VectorCat R n v} (e : X ≅ ⟨genPow (!k) n⟩) : X ⟶ 𝟙_ _ :=
  e.hom ≫ vertexColour v (!k)

/-- The entries of a vertex on a row. -/
theorem entry_rowHom {k : Bool} {X : VectorCat R n v} {e : X ≅ ⟨genPow (!k) n⟩}
    (he : Preserves e.hom) (w : Fin n → Fin n) :
    entry (rowHom v e) (List.ofFn w) [] = vertexOut v w :=
  (he.entry_comp_left _ _ _).trans (entry_vertexColour v _ w)

/-- The comparison of a list of equal strands with a word keeps the states. -/
theorem Preserves.listPowIso (x : Bool) : ∀ k,
    Preserves (Skein.SLnCounit.listPowIso (R := R) n v x k).hom
  | 0 => Preserves.id _
  | 1 => Preserves.inv (Preserves.rightUnitor _)
  | k + 2 => (Preserves.listPowIso x (k + 1)).whiskerLeft _

/-- **The colour of a resolved coupon is the vertex on a row**, whatever the bracketing. -/
theorem eqToHom_listPowIso_comp_vertexColour {k : Bool}
    {X : FreeMonoidalCategory (VectorCat R n v × Bool)} {e : obj X ≅ ⟨genPow (!k) n⟩}
    (he : Preserves e.hom)
    (h : tensorList (endObjs X) =
      tensorList (List.replicate n (⟨.gen (!k)⟩ : VectorCat R n v))) :
    eqToHom h ≫ (Skein.SLnCounit.listPowIso n v (!k) n).hom ≫ vertexColour v (!k) =
      (rowIso X).hom ≫ rowHom v e ≫ (rowIso FreeMonoidalCategory.unit).inv := by
  refine hom_ext_entry fun a b => ?_
  refine ((Preserves.eqToHom h).entry_comp_left _ a b).trans
    (((Preserves.listPowIso v _ _).entry_comp_left _ a b).trans ?_)
  refine Eq.trans ?_ ((Preserves.rowIso X).entry_comp_left _ a b).symm
  exact ((Preserves.inv (Preserves.rowIso FreeMonoidalCategory.unit)).entry_comp_right _ a b |>.trans
    (he.entry_comp_left (vertexColour v (!k)) a b)).symm

/-- The colour of an end has one strand. -/
theorem strandCount_letterW (k : Bool) : strandCount (obj (letterW (R := R) (n := n) v k)).word = 1 :=
  by rw [obj_letterW]; rfl

/-- A row has its number of strands. -/
theorem strandCount_rowW (k : Bool) : ∀ m,
    strandCount (obj (rowW (R := R) (n := n) v k m)).word = m
  | 0 => rfl
  | m + 1 => by
    show strandCount (obj (letterW v k)).word + strandCount (obj (rowW v k m)).word = m + 1
    rw [strandCount_letterW, strandCount_rowW k m, Nat.add_comm]

end Skein.SLnCounit

end
