/-
The pointed category: scalars of turns and of re-read strands.
-/
import Canon.Lemmas.StringNet.PointedSkelBlock
import Canon.Lemmas.StringNet.SpaceRebase
import Canon.Lemmas.StringNet.SpaceReorient
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Turning vertices and re-reading strands in the pointed category of a group

Turning legs around a vertex multiplies its scalar by that of an inverse pivotal isomorphism, and
re-reading a strand with the other sign costs at most one pivotal isomorphism. When all these
have scalar `1`, nothing changes.

## Main results

* `StringNet.turnList_val_eq`: the scalar of a turn for any pivotal isomorphisms.
* `StringNet.turnList_val`, `StringNet.reverseLeg_hom_val`: the scalars for trivial ones.
* `StringNet.signed_cond_as`: a strand read with another sign keeps the label of its leg.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Signs

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)

include hp in
/-- The inverse of a pivotal isomorphism of scalar `1` has scalar `1`. -/
theorem pivotalIso_inv_val_eq_one (Z : PointedSkel k A) :
    (PivotalCategoryB.pivotalIso Z).inv.1 = 1 := by
  have h := PointedSkel.pivotalIso_hom_val_mul_inv_val Z
  rwa [hp, one_mul] at h

include hp in
/-- A strand read with another sign has scalar `1`. -/
theorem reverseLeg_hom_val : ∀ (b b' t : Bool) (h : (b == b') = t) (Z : PointedSkel k A),
    (reverseLeg b b' t h Z).hom.1 = 1
  | true, true, true, _, _ => rfl
  | false, false, true, _, _ => rfl
  | true, false, false, _, Z => hp Z
  | false, true, false, _, _ => rfl
  | true, true, false, h, _ => absurd h (by decide)
  | false, false, false, h, _ => absurd h (by decide)
  | true, false, true, h, _ => absurd h (by decide)
  | false, true, true, h, _ => absurd h (by decide)

omit [PivotalCategoryB (PointedSkel k A)] in
/-- A strand read with another sign keeps the label of its leg. -/
theorem signed_cond_as : ∀ (b b' t : Bool), (b == b') = t → ∀ Z : PointedSkel k A,
    (signed b' (cond t Z (Zᘁ : PointedSkel k A))).as = (signed b Z).as
  | true, true, true, _, _ => rfl
  | false, false, true, _, _ => rfl
  | true, false, false, _, _ => inv_inv _
  | false, true, false, _, _ => rfl
  | true, true, false, h, _ => absurd h (by decide)
  | false, false, false, h, _ => absurd h (by decide)
  | true, false, true, h, _ => absurd h (by decide)
  | false, true, true, h, _ => absurd h (by decide)

omit hp in
/-- Turning the first legs of a vertex to the end multiplies its scalar by that of the inverse
pivotal isomorphism of the product of these legs. -/
theorem turnList_val_eq {ι : Type t} (B : ι → PointedSkel k A) {K K' : List ι} (L₁ L₂ : List ι)
    (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ (PointedSkel k A) ⟶ listObj B K) :
    (turnList B L₁ L₂ e₁ e₂ ψ).1 = (PivotalCategoryB.pivotalIso (listObj B L₁)).inv.1 * ψ.1 := by
  subst e₁ e₂
  have happ : (appIso B L₂ L₁).inv.1 = 1 := by
    have h := congrArg Subtype.val (appIso B L₂ L₁).hom_inv_id
    rw [PointedSkel.comp_val, appIso_hom_val, one_mul] at h
    exact h
  simp [turnList, turnEquiv_apply, pivotalCoevaluation, Pivotal.bendLeft, appIso_hom_val, happ,
    mul_comm]

include hp in
/-- Turning the first legs of a vertex to the end keeps its scalar. -/
theorem turnList_val {ι : Type t} (B : ι → PointedSkel k A) {K K' : List ι} (L₁ L₂ : List ι)
    (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ (PointedSkel k A) ⟶ listObj B K) :
    (turnList B L₁ L₂ e₁ e₂ ψ).1 = ψ.1 := by
  rw [turnList_val_eq, pivotalIso_inv_val_eq_one hp, one_mul]

end Signs

section Graphs

variable {k : Type w} [Field k] {A : Type u} [Group A] [Subsingleton A]
  [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Fintype D] [Fintype F] {M : CombinatorialMapB D V E F}

/-- For a group with one element the scalars of the vertices of the empty graph stay `1` when it
is read with another orientation and the vertices are turned. -/
theorem prod_turnWalk_reverseLeg_unitVertex
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (o o' : Orientation M) {base base' : F → D} (h : ∀ f, M.face (base f) = M.face (base' f))
    (X : E → PointedSkel k A) :
    ∏ f, (turnWalk M (leg M o' (reverseColour M o o' X)) (h f) (unitVertex M o base X f ≫
      listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)))).1 = 1 := by
  refine Finset.prod_eq_one fun f _ => ?_
  refine (turnList_val hp _ _ _ _ _ _).trans ?_
  rw [PointedSkel.comp_val, listMap_val, List.prod_eq_one ?_, mul_one,
    unitVertex_val (Subsingleton.elim _ _)]
  intro a ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  exact reverseLeg_hom_val hp _ _ _ _ _

end Graphs

end StringNet
