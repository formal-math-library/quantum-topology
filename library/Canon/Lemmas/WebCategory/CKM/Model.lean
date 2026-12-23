/-
The exterior algebra model of SL_n webs.
-/
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Duality
import Canon.Skein.Spider.CKMWeb

/-!
# The exterior algebra model of `SL_n` webs

A strand `k⁺` carries the wedges `x_T` on `k`-subsets `T` of `Fin n` and a strand `k⁻` the dual
basis, so that a state of a word is a list of subsets.  Cups and caps are the canonical pairings,
twisted by the pivot on one side; the vertices are the merge, split and tag of the quantum
exterior algebra with their legs bent upwards.

* `Skein.CKM.model`: the strand model.
* `Skein.CKM.modelOp`: the operator of a combination of webs.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- The subsets allowed on a strand: those with as many elements as the label. -/
def stateOk (c : (signature n).Colour) (T : Finset (Fin n)) : Prop := T.card = c.1.1

/-- The weight of a cup on a subset: trivial when the left end points up. -/
def cupWeight (c : (signature n).Colour) (T : Finset (Fin n)) : K :=
  if c.2 = 1 then 1 else ((v ^ (-pivotExp T) : Kˣ) : K)

/-- The weight of a cap on a subset: the pivot when the left end points up. -/
def capWeight (c : (signature n).Colour) (T : Finset (Fin n)) : K :=
  if c.2 = 1 then ((v ^ pivotExp T : Kˣ) : K) else 1

/-- The exponent of the pivot collected when the given legs are turned over. -/
def turnExp (cs : List (Label n × ℤˣ)) (s : List (Finset (Fin n))) : ℤ :=
  ((cs.zip s).map fun p => ((p.1.2 : ℤˣ) : ℤ) * pivotExp p.2).sum

/-- The vector of a vertex of the given kind in its first position: the matrix coefficients of
merge, split and tag with the bent legs weighted by the pivot. -/
noncomputable def baseVal : VertexKind n → (List (Finset (Fin n)) →₀ K)
  | .merge k l _ => ∑ T ∈ univ.powersetCard k.1, ∑ U ∈ Tᶜ.powersetCard l.1,
      (((v ^ (-pivotExp (T ∪ U)) : Kˣ) : K) * mulBas v T U (T ∪ U)) •
        Finsupp.single [U, T, T ∪ U] 1
  | .split k l _ => ∑ T ∈ univ.powersetCard k.1, ∑ U ∈ Tᶜ.powersetCard l.1,
      (((v ^ (-pivotExp (T ∪ U)) : Kˣ) : K) * coord T U (split v k.1 (bas (T ∪ U)))) •
        Finsupp.single [T ∪ U, T, U] 1
  | .tagIn k => ∑ T ∈ univ.powersetCard k.1,
      (((v ^ (-pivotExp T) : Kˣ) : K) * tag v (bas T) (bas Tᶜ)) • Finsupp.single [T, Tᶜ] 1
  | .tagOut k => ∑ T ∈ univ.powersetCard k.1,
      (((v ^ pivotExp T : Kˣ) : K) * coord Tᶜ T (split v (n - k.1) (bas univ))) •
        Finsupp.single [T, Tᶜ] 1

/-- Turning the first `i` legs of a vector on the states of `cs` over to the end. -/
noncomputable def turnVal (cs : List (Label n × ℤˣ)) (i : ℕ) :
    (List (Finset (Fin n)) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.linearCombination K fun s =>
    ((v ^ (-turnExp (cs.take i) s) : Kˣ) : K) • Finsupp.single (s.rotate i) 1

/-- The operator of a piece on a list of subsets on its lower side. -/
noncomputable def pieceOp :
    (signature n).Piece → List (Finset (Fin n)) → (List (Finset (Fin n)) →₀ K)
  | .cup c, _ => ∑ T ∈ univ.powersetCard c.1.1, cupWeight v c T • Finsupp.single [T, T] 1
  | .cap c, [T, U] => if T = U then capWeight v c T • Finsupp.single [] 1 else 0
  | .cap _, _ => 0
  | .vertex x, _ => turnVal v x.1.baseLegs x.2 (baseVal v x.1)

/-- Rotating keeps a list of labels allowed on the rotated word. -/
theorem forall₂_rotate {α β : Type*} {r : α → β → Prop} {l : List α} {s : List β} {i : ℕ}
    (hi : i ≤ l.length) (h : List.Forall₂ r l s) : List.Forall₂ r (l.rotate i) (s.rotate i) := by
  rw [List.rotate_eq_drop_append_take hi,
    List.rotate_eq_drop_append_take (h.length_eq ▸ hi)]
  exact List.rel_append (List.forall₂_drop i h) (List.forall₂_take i h)

/-- The vector of a vertex lies on the states of its legs. -/
theorem baseVal_mem (x : VertexKind n) :
    baseVal v x ∈ Finsupp.supported K K {s | List.Forall₂ stateOk x.baseLegs s} := by
  have hc : ∀ {T U : Finset (Fin n)}, U ⊆ Tᶜ → (T ∪ U).card = T.card + U.card := fun {T U} h =>
    card_union_of_disjoint (disjoint_compl_right.mono_right h)
  cases x <;> simp only [baseVal]
  case merge k l h =>
    refine sum_mem fun T hT => sum_mem fun U hU => Submodule.smul_mem _ _ ?_
    rw [mem_powersetCard] at hT hU
    refine Finsupp.single_mem_supported _ _ ?_
    exact .cons hU.2 (.cons hT.2 (.cons (by change (T ∪ U).card = k.1 + l.1; rw [hc hU.1, hT.2, hU.2]) .nil))
  case split k l h =>
    refine sum_mem fun T hT => sum_mem fun U hU => Submodule.smul_mem _ _ ?_
    rw [mem_powersetCard] at hT hU
    refine Finsupp.single_mem_supported _ _ ?_
    exact .cons (by change (T ∪ U).card = k.1 + l.1; rw [hc hU.1, hT.2, hU.2]) (.cons hT.2 (.cons hU.2 .nil))
  all_goals
    refine sum_mem fun T hT => Submodule.smul_mem _ _ ?_
    rw [mem_powersetCard] at hT
    refine Finsupp.single_mem_supported _ _ ?_
    refine .cons hT.2 (.cons ?_ .nil)
    change Tᶜ.card = n - _
    rw [card_compl, hT.2, Fintype.card_fin]

/-- The operators of pieces send states to combinations of states. -/
theorem pieceOp_mem (g : (signature n).Piece) (t : List (Finset (Fin n)))
    (ht : List.Forall₂ stateOk g.dom t) :
    pieceOp v g t ∈ Finsupp.supported K K {t' | List.Forall₂ stateOk g.cod t'} := by
  cases g with
  | cup c =>
    simp only [pieceOp]
    refine sum_mem fun T hT => Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ ?_)
    rw [mem_powersetCard] at hT
    exact .cons hT.2 (.cons hT.2 .nil)
  | cap c =>
    simp only [PlanarWebSignature.Piece.dom, List.forall₂_cons_left_iff,
      List.forall₂_nil_left_iff] at ht
    obtain ⟨T, -, -, ⟨U, -, -, rfl, rfl⟩, rfl⟩ := ht
    simp only [pieceOp]
    split_ifs
    · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ List.Forall₂.nil)
    · exact zero_mem _
  | vertex x =>
    simp only [pieceOp]
    refine map_mem_of_forall_single (turnVal v x.1.baseLegs x.2) (fun s hs => ?_)
      (baseVal_mem v x.1)
    change turnVal v _ _ (Finsupp.single s 1) ∈ _
    simp only [turnVal, Finsupp.linearCombination_single, one_smul]
    refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ ?_)
    exact forall₂_rotate (x.2.2.le.trans x.1.length_baseLegs.ge) hs

variable (n) in
/-- The exterior algebra model of `SL_n` webs. -/
noncomputable def model :
    StrandModel K (PlanarWebSignature.Piece.dom (S := signature n))
      (PlanarWebSignature.Piece.cod (S := signature n)) (Finset (Fin n)) where
  ok := stateOk
  loc := pieceOp v
  loc_mem := pieceOp_mem v

/-- The operator of a combination of webs on lists of subsets. -/
noncomputable def modelOp : (signature n).Diagram K →ₗ[K]
    (List (Finset (Fin n)) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  stateOp (pieceOp v)

/-- The operator of a product of webs: the lower factor acts first. -/
theorem modelOp_mul (a b : (signature n).Diagram K) (w : List (Finset (Fin n)) →₀ K) :
    modelOp v (a * b) w = modelOp v b (modelOp v a w) := by
  rw [modelOp, stateOp_mul, LinearMap.comp_apply]

/-- The operator of one layer between lists of subsets of the lengths of its two words. -/
theorem modelOp_layer {l r : List (signature n).Colour} (p : (signature n).Piece)
    {pre t post : List (Finset (Fin n))} (hl : pre.length = l.length)
    (hr : post.length = r.length) :
    modelOp v (PlanarWebSignature.layer K l p r) (Finsupp.single (pre ++ t ++ post) 1) =
      embed K pre post (pieceOp v p t) := by
  rw [modelOp, PlanarWebSignature.layer, stateOp_ι]
  exact labelOp_single_context _ _ hl hr

/-- The operator of webs with strands beside them acts on the labels between them. -/
theorem modelOp_whisk {l r : List (signature n).Colour} (m : (signature n).Diagram K)
    {pre post : List (Finset (Fin n))} (hl : pre.length = l.length)
    (hr : post.length = r.length) (w : List (Finset (Fin n)) →₀ K) :
    modelOp v (whisk K l r m) (embed K pre post w) = embed K pre post (modelOp v m w) :=
  LinearMap.congr_fun (stateOp_whisk_comp_embed (pieceOp v) l r hl hr m) w

end Skein.CKM
