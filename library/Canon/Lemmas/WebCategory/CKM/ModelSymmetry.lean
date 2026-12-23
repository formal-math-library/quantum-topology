/-
The exterior algebra model of SL_n webs under mirror images and arrow reversal.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Mirror
import Canon.Lemmas.WebCategory.CKM.Model
import Canon.Lemmas.WebCategory.CKM.Symmetry

/-!
# Mirror images and arrow reversal in the exterior algebra model

Relabelling the letters by `i ↦ n - 1 - i`, with a weight on every strand, turns the operator of
a web into that of its mirror image and into that of the web with all arrows reversed.

* `Skein.CKM.mirrorMap`, `Skein.CKM.reverseMap`: the changes of the states of a word.
* `Skein.CKM.modelOp_mirror`, `Skein.CKM.modelOp_reverseArrows`: the operators of the images.
* `Skein.CKM.modelOp_eq_zero_of_mem_relations`: if the relations act by zero, so do their images.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs
open Skein.PlanarWebSignature

namespace Skein.CKM

variable {n : ℕ}

/-- A subset with every letter `i` replaced by `n - 1 - i`. -/
def revSet (T : Finset (Fin n)) : Finset (Fin n) := T.map Fin.revPerm.toEmbedding

/-- Reversing the letters keeps the size. -/
@[simp] theorem card_revSet (T : Finset (Fin n)) : (revSet T).card = T.card := card_map _

/-- Reversing the letters is an involution. -/
@[simp] theorem revSet_revSet (T : Finset (Fin n)) : revSet (revSet T) = T := by
  ext i
  simp [revSet]

/-- Reversing the letters commutes with unions. -/
theorem revSet_union (T U : Finset (Fin n)) : revSet (T ∪ U) = revSet T ∪ revSet U := map_union ..

/-- Reversing the letters commutes with complements. -/
theorem revSet_compl (T : Finset (Fin n)) : revSet Tᶜ = (revSet T)ᶜ := (compl_map_equiv T).symm

/-- Reversing the letters reverses crossings. -/
@[simp] theorem cross_revSet (T U : Finset (Fin n)) : cross (revSet T) (revSet U) = cross U T :=
  cross_map (σ := Fin.revPerm) Fin.rev_strictAnti T U

/-- Reversing the letters negates the exponent of the pivot. -/
@[simp] theorem pivotExp_revSet (T : Finset (Fin n)) : pivotExp (revSet T) = -pivotExp T :=
  pivotExp_map (σ := Fin.revPerm) Fin.rev_strictAnti T

/-- The exponent of the pivot of a complement. -/
theorem pivotExp_compl (T : Finset (Fin n)) : pivotExp Tᶜ = -pivotExp T := by
  simp [pivotExp]

/-- A sum over ordered pairs of disjoint subsets of given sizes, reindexed by reversing the
letters and exchanging the two subsets. -/
theorem sum_pairs_revSet {M : Type*} [AddCommMonoid M] (k l : ℕ)
    (F : Finset (Fin n) → Finset (Fin n) → M) :
    ∑ T ∈ univ.powersetCard k, ∑ U ∈ Tᶜ.powersetCard l, F (revSet U) (revSet T) =
      ∑ T ∈ univ.powersetCard l, ∑ U ∈ Tᶜ.powersetCard k, F T U := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨revSet p.2, revSet p.1⟩) (fun p => ⟨revSet p.2, revSet p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨T, U⟩ hp
  all_goals simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at hp ⊢
  · refine ⟨(card_revSet U).trans hp.2.2, ?_, (card_revSet T).trans hp.1⟩
    rw [← revSet_compl]
    exact map_subset_map.2 (subset_compl_iff_disjoint_right.2
      (subset_compl_iff_disjoint_right.1 hp.2.1).symm)
  · refine ⟨(card_revSet U).trans hp.2.2, ?_, (card_revSet T).trans hp.1⟩
    rw [← revSet_compl]
    exact map_subset_map.2 (subset_compl_iff_disjoint_right.2
      (subset_compl_iff_disjoint_right.1 hp.2.1).symm)
  · simp
  · simp

/-- A sum over subsets of a given size, reindexed by reversing the letters. -/
theorem sum_revSet {M : Type*} [AddCommMonoid M] (k : ℕ) (F : Finset (Fin n) → M) :
    ∑ T ∈ univ.powersetCard k, F (revSet T) = ∑ T ∈ univ.powersetCard k, F T := by
  refine sum_nbij' revSet revSet ?_ ?_ ?_ ?_ ?_
  all_goals intro T hT
  · simpa using hT
  · simpa using hT
  all_goals simp

/-- A sum over subsets of a given size, reindexed by complements. -/
theorem sum_revSet_compl {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n)
    (F : Finset (Fin n) → M) :
    ∑ T ∈ univ.powersetCard k, F (revSet Tᶜ) = ∑ T ∈ univ.powersetCard (n - k), F T := by
  refine sum_nbij' (fun T => revSet Tᶜ) (fun T => (revSet T)ᶜ) ?_ ?_ ?_ ?_ ?_
  all_goals intro T hT
  · simp only [mem_powersetCard, subset_univ, true_and] at hT ⊢
    rw [card_revSet, card_compl, hT, Fintype.card_fin]
  · simp only [mem_powersetCard, subset_univ, true_and] at hT ⊢
    rw [card_compl, card_revSet, hT, Fintype.card_fin]
    omega
  all_goals simp [← revSet_compl]

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The power of `v` times a signed power which is the coefficient of a merge. -/
theorem mulBas_union {T U : Finset (Fin n)} (h : Disjoint T U) :
    mulBas v T U (T ∪ U) = signPow v (cross T U) := by
  rw [mulBas_apply, if_pos ⟨h, rfl⟩]

/-- The coefficient of a split is that of the merge up to a power of `v`. -/
theorem coord_split_union {T U : Finset (Fin n)} (h : Disjoint T U) :
    coord T U (split v T.card (bas (T ∪ U))) =
      ((v ^ (-((T.card * U.card : ℕ) : ℤ)) : Kˣ) : K) * signPow v (cross T U) := by
  rw [coord_split, if_pos rfl, mulBas_apply, if_pos ⟨h.symm, union_comm U T⟩, signPow_inv,
    ← cross_add_cross h]
  have h1 := neg_one_pow_mul_signPow v (m := cross T U + cross U T)
    (a := ((cross T U + cross U T : ℕ) : ℤ)) ⟨0, by simp⟩
  have h2 := val_zpow_mul_neg v ((cross T U + cross U T : ℕ) : ℤ)
  have h3 : signPow v (cross T U) =
      signPow v (-(cross U T : ℤ)) * signPow v ((cross T U + cross U T : ℕ) : ℤ) := by
    rw [← signPow_add]
    congr 1
    push_cast
    ring
  have h4 : ((-1 : K) ^ (cross T U + cross U T)) * (-1) ^ (cross T U + cross U T) = 1 := by
    rw [← mul_pow]; simp
  rw [h3]
  set a := (-1 : K) ^ (cross T U + cross U T)
  set S := signPow v ((cross T U + cross U T : ℕ) : ℤ)
  set W := ((v ^ (-((cross T U + cross U T : ℕ) : ℤ)) : Kˣ) : K)
  linear_combination (-(a * signPow v (-(cross U T : ℤ)))) * h2 -
    (a * W * signPow v (-(cross U T : ℤ))) * h1 + (W * signPow v (-(cross U T : ℤ)) * S) * h4

/-- The coefficient of a split of the top wedge. -/
theorem coord_split_compl (A : Finset (Fin n)) :
    coord A Aᶜ (split v A.card (bas univ)) =
      ((v ^ (-((A.card * (Aᶜ).card : ℕ) : ℤ)) : Kˣ) : K) * signPow v (cross A Aᶜ) := by
  rw [← coord_split_union v disjoint_compl_right, union_compl]

/-- Powers of `v` on the two sides of a factor gather in front of it. -/
theorem zpow_mul_mul_zpow (a b : ℤ) (S : K) :
    ((v ^ a : Kˣ) : K) * S * ((v ^ b : Kˣ) : K) = ((v ^ (a + b) : Kˣ) : K) * S := by
  rw [val_zpow_add]; ring

/-- The sum of the exponents of the strands of a state. -/
def strandExp (ω : (signature n).Colour → Finset (Fin n) → ℤ) (x : List (signature n).Colour)
    (s : List (Finset (Fin n))) : ℤ :=
  ((x.zip s).map fun p => ω p.1 p.2).sum

/-- The exponents of the strands of concatenated states add up. -/
theorem strandExp_append (ω : (signature n).Colour → Finset (Fin n) → ℤ)
    {x y : List (signature n).Colour} {s t : List (Finset (Fin n))} (h : x.length = s.length) :
    strandExp ω (x ++ y) (s ++ t) = strandExp ω x s + strandExp ω y t := by
  simp [strandExp, List.zip_append h]

/-- The exponent of a strand for mirror images: the pivot on strands pointing up. -/
def mirrorExp (c : (signature n).Colour) (T : Finset (Fin n)) : ℤ :=
  if c.2 = 1 then pivotExp T else 0

/-- The labels of a mirror image. -/
def mirrorLabels (s : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  (s.map revSet).reverse

/-- The change of the states of the word `x` under a mirror. -/
noncomputable def mirrorMap (x : List (signature n).Colour) :
    (List (Finset (Fin n)) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.linearCombination K fun s =>
    ((v ^ strandExp mirrorExp x s : Kˣ) : K) • Finsupp.single (mirrorLabels s) 1

/-- The change of one state under a mirror. -/
@[simp] theorem mirrorMap_single (x : List (signature n).Colour) (s : List (Finset (Fin n)))
    (c : K) : mirrorMap v x (Finsupp.single s c) =
      (c * ((v ^ strandExp mirrorExp x s : Kˣ) : K)) • Finsupp.single (mirrorLabels s) 1 := by
  rw [mirrorMap, Finsupp.linearCombination_single, smul_smul]

/-- The operator of the mirror image of a piece. -/
theorem pieceOp_mirror (p : (signature n).Piece) {t : List (Finset (Fin n))}
    (ht : t ∈ (model n v).states p.dom) :
    ((v ^ strandExp mirrorExp p.dom t : Kˣ) : K) • pieceOp v (mirrorPiece p) (mirrorLabels t) =
      mirrorMap v p.cod (pieceOp v p t) := by
  change List.Forall₂ stateOk p.dom t at ht
  cases p with
  | cup c =>
    obtain ⟨k, e⟩ := c
    simp only [Piece.dom, List.forall₂_nil_left_iff] at ht
    subst ht
    simp only [pieceOp, mirrorPiece, map_sum, map_smul, mirrorMap_single, smul_sum, smul_smul,
      one_mul]
    rw [← sum_revSet]
    refine sum_congr rfl fun T _ => ?_
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [strandExp, mirrorExp, mirrorLabels, cupWeight, signature, Piece.dom, Piece.cod]
  | cap c =>
    obtain ⟨k, e⟩ := c
    obtain ⟨T, U, rfl⟩ : ∃ T U, t = [T, U] := by
      match t, ht with
      | [T, U], .cons _ (.cons _ .nil) => exact ⟨T, U, rfl⟩
    simp only [pieceOp, mirrorPiece, mirrorLabels, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    by_cases hTU : T = U
    · subst hTU
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [mirrorMap, strandExp, mirrorExp, mirrorLabels, capWeight, signature, Piece.dom,
          Piece.cod]
    · rw [if_neg hTU, if_neg (fun h => hTU (by simpa using (congrArg revSet h).symm : T = U))]
      simp
  | vertex x =>
    simp only [Piece.dom, List.forall₂_nil_left_iff] at ht
    subst ht
    obtain ⟨x, i⟩ := x
    cases x with
    | merge k l h =>
      simp only [pieceOp, mirrorPiece, mirrorVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul]
      rw [← sum_pairs_revSet k.1 l.1]
      refine sum_congr rfl fun T hT => sum_congr rfl fun U hU => ?_
      have hd : Disjoint T U := disjoint_compl_right.mono_right (mem_powersetCard.1 hU).1
      rw [← revSet_union, union_comm U T, mulBas_union v hd]
      rw [revSet_union, union_comm (revSet T), mulBas_union v
        (by simpa [revSet] using hd.symm), ← revSet_union, union_comm U T]
      have hp := pivotExp_union hd
      fin_cases i
      all_goals
        simp [mirrorMap, turnVal, turnExp, strandExp, mirrorExp, mirrorLabels, signature,
          Piece.dom, Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.sub]
      all_goals
        simp only [← zpow_neg, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        omega
    | split k l h =>
      simp only [pieceOp, mirrorPiece, mirrorVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul]
      rw [← sum_pairs_revSet k.1 l.1]
      refine sum_congr rfl fun T hT => sum_congr rfl fun U hU => ?_
      have hd : Disjoint T U := disjoint_compl_right.mono_right (mem_powersetCard.1 hU).1
      have hT' := (mem_powersetCard.1 hT).2
      have hU' := (mem_powersetCard.1 hU).2
      rw [← revSet_union, union_comm U T, ← hT', coord_split_union v hd, ← hU',
        ← card_revSet U, revSet_union, union_comm (revSet T),
        coord_split_union v (by simpa [revSet] using hd.symm), ← revSet_union, union_comm U T]
      have hp := pivotExp_union hd
      fin_cases i
      all_goals
        simp [mirrorMap, turnVal, turnExp, strandExp, mirrorExp, mirrorLabels, signature,
          Piece.dom, Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.sub]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        rw [mul_comm (U.card : ℤ)]
        omega
    | tagIn k =>
      simp only [pieceOp, mirrorPiece, mirrorVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul]
      rw [show k.compl.1 = n - k.1 from rfl, ← sum_revSet_compl k.2.2.le]
      refine sum_congr rfl fun T hT => ?_
      rw [← revSet_compl, compl_compl, tag_bas_bas, tag_bas_bas, if_pos rfl,
        if_pos (by rw [← revSet_compl, compl_compl]), ← revSet_compl, compl_compl, cross_revSet]
      have hp := pivotExp_compl T
      fin_cases i
      all_goals
        simp [mirrorMap, turnVal, turnExp, strandExp, mirrorExp, mirrorLabels, signature,
          Piece.dom, Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, hp]
    | tagOut k =>
      simp only [pieceOp, mirrorPiece, mirrorVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul]
      rw [show k.compl.1 = n - k.1 from rfl, ← sum_revSet_compl k.2.2.le]
      refine sum_congr rfl fun T hT => ?_
      have hT' := (mem_powersetCard.1 hT).2
      have hc : (Tᶜ).card = n - k.1 := by rw [card_compl, hT', Fintype.card_fin]
      rw [← revSet_compl, compl_compl, show n - (n - k.1) = (revSet T).card by
          rw [card_revSet, hT']; have := k.2; omega, ← hc, revSet_compl,
        coord_split_compl, ← revSet_compl]
      have hr := coord_split_compl v Tᶜ
      rw [compl_compl] at hr
      rw [hr, cross_revSet, card_revSet, card_revSet]
      have hp := pivotExp_compl T
      fin_cases i
      all_goals
        simp [mirrorMap, turnVal, turnExp, strandExp, mirrorExp, mirrorLabels, signature,
          Piece.dom, Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, hp]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
      all_goals rw [mul_comm ((Tᶜ).card : ℤ)]

/-- A mirror sends states to states of the mirrored word. -/
theorem mirrorLabels_mem {x : List (signature n).Colour} {s : List (Finset (Fin n))}
    (h : s ∈ (model n v).states x) : mirrorLabels s ∈ (model n v).states x.reverse := by
  change List.Forall₂ stateOk x.reverse _
  change List.Forall₂ stateOk x s at h
  rw [mirrorLabels, List.forall₂_reverse_iff, List.forall₂_map_right_iff]
  exact h.imp fun c T hT => (card_revSet T).trans hT

/-- Mirror labels are an involution. -/
@[simp] theorem mirrorLabels_mirrorLabels (s : List (Finset (Fin n))) :
    mirrorLabels (mirrorLabels s) = s := by
  simp [mirrorLabels, Function.comp_def]

/-- The operator of one layer of a mirror image. -/
theorem modelOp_mirror_layer (l : List (signature n).Colour) (p : (signature n).Piece)
    (r : List (signature n).Colour) {s : List (Finset (Fin n))}
    (hs : s ∈ (model n v).states (l ++ p.dom ++ r)) :
    modelOp v (mirror K (layer K l p r)) (mirrorMap v (l ++ p.dom ++ r) (Finsupp.single s 1)) =
      mirrorMap v (l ++ p.cod ++ r) (modelOp v (layer K l p r) (Finsupp.single s 1)) := by
  obtain ⟨pre, t, post, rfl, h₁, h₂, h₃⟩ := (model n v).exists_context hs
  have hl := (model n v).length_eq h₁
  have hr := (model n v).length_eq h₃
  have ht := (model n v).length_eq h₂
  have e : mirrorLabels (pre ++ t ++ post) =
      mirrorLabels post ++ mirrorLabels t ++ mirrorLabels pre := by simp [mirrorLabels]
  have hm : mirror K (layer K l p r) = layer K r.reverse (mirrorPiece p) l.reverse :=
    FreeAlgebra.lift_ι_apply _ _
  rw [mirrorMap_single, map_smul, e, hm, modelOp_layer v _ (by simp [mirrorLabels, hr])
      (by simp [mirrorLabels, hl]), one_mul, modelOp_layer v p hl hr]
  have hE : strandExp mirrorExp (l ++ p.dom ++ r) (pre ++ t ++ post) =
      strandExp mirrorExp l pre + strandExp mirrorExp r post + strandExp mirrorExp p.dom t := by
    rw [List.append_assoc, List.append_assoc, strandExp_append _ hl.symm,
      strandExp_append _ ht.symm]
    ring
  rw [hE, val_zpow_add, mul_smul, ← map_smul, pieceOp_mirror v p h₂]
  refine map_eq_of_forall_single
    (((v ^ (strandExp mirrorExp l pre + strandExp mirrorExp r post) : Kˣ) : K) •
      (embed K (mirrorLabels post) (mirrorLabels pre)).comp (mirrorMap v p.cod))
    ((mirrorMap v (l ++ p.cod ++ r)).comp (embed K pre post)) (fun u hu => ?_)
    (pieceOp_mem v p t h₂)
  have hu' := (model n v).length_eq hu
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, embed_single,
    mirrorMap_single, mirrorMap_single, map_smul, embed_single, smul_smul, one_mul, one_mul,
    ← val_zpow_add, List.append_assoc l, List.append_assoc pre, strandExp_append _ hl.symm,
    strandExp_append _ hu'.symm]
  simp only [mirrorLabels, List.map_append, List.reverse_append, List.append_assoc]
  congr 2
  exact congrArg (v ^ ·) (by ring)

/-- The operator of the mirror image of a combination of webs. -/
theorem modelOp_mirror {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) {w : List (Finset (Fin n)) →₀ K}
    (hw : w ∈ Finsupp.supported K K ((model n v).states x)) :
    modelOp v (mirror K m) (mirrorMap v x w) = mirrorMap v y (modelOp v m w) := by
  induction hm using Submodule.span_induction generalizing w with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x w with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp [modelOp]
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      have hl : modelOp v (mirror K (layer K l.1 l.2.1 l.2.2))
            (mirrorMap v (l.1 ++ l.2.1.dom ++ l.2.2) w) =
          mirrorMap v (l.1 ++ l.2.1.cod ++ l.2.2)
            (modelOp v (layer K l.1 l.2.1 l.2.2) w) :=
        map_eq_of_forall_single
          ((modelOp v (mirror K (layer K l.1 l.2.1 l.2.2))).comp (mirrorMap v _))
          ((mirrorMap v _).comp (modelOp v (layer K l.1 l.2.1 l.2.2)))
          (fun s hs => modelOp_mirror_layer v _ _ _ hs) hw
      rw [List.map_cons, List.prod_cons, map_mul, modelOp_mul, modelOp_mul]
      refine Eq.trans (congrArg _ hl) (ih ?_ h4)
      exact (model n v).stateOp_mem (ι_mem_cells (a := ()) (act := fun _ _ => ())
        (reg := fun _ => ()) ⟨rfl, rfl, rfl, rfl⟩) hw
  | zero => simp
  | add m m' _ _ h h' => simp only [map_add, LinearMap.add_apply, h hw, h' hw]
  | smul c m _ h => simp only [map_smul, LinearMap.smul_apply, h hw]

/-- A combination of webs that acts by zero has a mirror image that acts by zero. -/
theorem modelOp_mirror_eq_zero {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y)
    (h : ∀ s ∈ (model n v).states x, modelOp v m (Finsupp.single s 1) = 0)
    {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states x.reverse) :
    modelOp v (mirror K m) (Finsupp.single s 1) = 0 := by
  have ht : mirrorLabels s ∈ (model n v).states x := by
    have := mirrorLabels_mem v hs
    rwa [List.reverse_reverse] at this
  have e := modelOp_mirror v hm (Finsupp.single_mem_supported K 1 ht)
  rw [h _ ht, map_zero, mirrorMap_single, map_smul, mirrorLabels_mirrorLabels, one_mul] at e
  exact (IsUnit.smul_eq_zero (Units.isUnit _)).1 e

/-- The exponent of a strand for arrow reversal: the pivot and the triangular numbers. -/
def reverseExp (c : (signature n).Colour) (T : Finset (Fin n)) : ℤ :=
  if c.2 = 1 then pivotExp T - (c.1.1.choose 2 : ℕ) else (c.1.1.choose 2 : ℕ)

/-- The degree of a word: upward labels count positively, downward ones negatively. -/
def wordDegree (x : List (signature n).Colour) : ℤ :=
  (x.map fun c => ((c.2 : ℤˣ) : ℤ) * c.1.1).sum

/-- The degree of a concatenation. -/
theorem wordDegree_append (x y : List (signature n).Colour) :
    wordDegree (x ++ y) = wordDegree x + wordDegree y := by
  simp [wordDegree]

/-- The degree of a word of two letters. -/
theorem wordDegree_pair (a b : (signature n).Colour) :
    wordDegree [a, b] = ((a.2 : ℤˣ) : ℤ) * a.1.1 + ((b.2 : ℤˣ) : ℤ) * b.1.1 := by
  simp [wordDegree]

/-- The degree of a word of three letters. -/
theorem wordDegree_triple (a b c : (signature n).Colour) :
    wordDegree [a, b, c] = ((a.2 : ℤˣ) : ℤ) * a.1.1 + ((b.2 : ℤˣ) : ℤ) * b.1.1 +
      ((c.2 : ℤˣ) : ℤ) * c.1.1 := by
  simp [wordDegree, add_assoc]

/-- How often a piece carries `n` units of degree from below to above. -/
def pieceCharge : (signature n).Piece → ℤ
  | .vertex ⟨.tagIn _, _⟩ => -1
  | .vertex ⟨.tagOut _, _⟩ => 1
  | _ => 0

/-- The degrees of the two words of a piece differ by its charge. -/
theorem wordDegree_piece (p : (signature n).Piece) :
    wordDegree p.cod = wordDegree p.dom + n * pieceCharge p := by
  cases p with
  | cup c =>
    refine (wordDegree_pair c ((signature n).dual c)).trans ?_
    simp [pieceCharge, Piece.dom, signature, wordDegree]
  | cap c =>
    change wordDegree [] = wordDegree [c, (signature n).dual c] + n * pieceCharge (.cap c)
    rw [wordDegree_pair]
    simp [pieceCharge, signature, wordDegree]
  | vertex x =>
    obtain ⟨x, i⟩ := x
    have hperm : wordDegree (Piece.vertex (S := signature n) ⟨x, i⟩).cod = wordDegree x.baseLegs :=
      ((List.rotate_perm x.baseLegs i).map _).sum_eq
    rw [hperm]
    cases x with
    | merge k l h =>
      refine (wordDegree_triple _ _ _).trans ?_
      simp [wordDegree, pieceCharge, Piece.dom, Label.add]
    | split k l h =>
      refine (wordDegree_triple _ _ _).trans ?_
      simp [wordDegree, pieceCharge, Piece.dom, Label.add]
    | tagIn k =>
      refine (wordDegree_pair _ _).trans ?_
      have := k.2
      simp [wordDegree, pieceCharge, Piece.dom, Label.compl]
      omega
    | tagOut k =>
      refine (wordDegree_pair _ _).trans ?_
      have := k.2
      simp [wordDegree, pieceCharge, Piece.dom, Label.compl]
      omega

/-- The change of the states of the word `x` under arrow reversal, shifted by `e`. -/
noncomputable def reverseMap (x : List (signature n).Colour) (e : ℤ) :
    (List (Finset (Fin n)) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.linearCombination K fun s =>
    ((v ^ (e + strandExp reverseExp x s) : Kˣ) : K) • Finsupp.single (s.map revSet) 1

/-- The change of one state under arrow reversal. -/
theorem reverseMap_single (x : List (signature n).Colour) (e : ℤ)
    (s : List (Finset (Fin n))) (c : K) : reverseMap v x e (Finsupp.single s c) =
      (c * ((v ^ (e + strandExp reverseExp x s) : Kˣ) : K)) •
        Finsupp.single (s.map revSet) 1 := by
  rw [reverseMap, Finsupp.linearCombination_single, smul_smul]

/-- Triangular numbers add up. -/
theorem choose_two_add (k l : ℕ) : (k + l).choose 2 = k.choose 2 + l.choose 2 + k * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ l, ih, Nat.choose_one_right,
      Nat.choose_one_right]
    ring

/-- The operator of a piece with all arrows reversed. -/
theorem pieceOp_reverse (p : (signature n).Piece) {t : List (Finset (Fin n))}
    (ht : t ∈ (model n v).states p.dom) :
    ((v ^ strandExp reverseExp p.dom t : Kˣ) : K) •
        pieceOp v (reversePiece p) (t.map revSet) =
      reverseMap v p.cod (n.choose 2 * pieceCharge p) (pieceOp v p t) := by
  change List.Forall₂ stateOk p.dom t at ht
  cases p with
  | cup c =>
    obtain ⟨k, e⟩ := c
    simp only [Piece.dom, List.forall₂_nil_left_iff] at ht
    subst ht
    simp only [pieceOp, reversePiece, map_sum, map_smul, reverseMap_single, smul_sum, smul_smul,
      one_mul]
    rw [← sum_revSet]
    refine sum_congr rfl fun T _ => ?_
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [strandExp, reverseExp, cupWeight, signature, Piece.dom, Piece.cod, pieceCharge]
  | cap c =>
    obtain ⟨k, e⟩ := c
    obtain ⟨T, U, rfl⟩ : ∃ T U, t = [T, U] := by
      match t, ht with
      | [T, U], .cons _ (.cons _ .nil) => exact ⟨T, U, rfl⟩
    simp only [pieceOp, reversePiece, List.map_cons, List.map_nil]
    by_cases hTU : T = U
    · subst hTU
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [reverseMap, strandExp, reverseExp, capWeight, signature, Piece.dom, Piece.cod,
          pieceCharge]
    · rw [if_neg hTU, if_neg (fun h => hTU (by simpa using congrArg revSet h : T = U))]
      simp
  | vertex x =>
    simp only [Piece.dom, List.forall₂_nil_left_iff] at ht
    subst ht
    obtain ⟨x, i⟩ := x
    cases x with
    | merge k l h =>
      simp only [pieceOp, reversePiece, reverseVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul, List.map_nil]
      rw [← sum_pairs_revSet k.1 l.1]
      refine sum_congr rfl fun T hT => sum_congr rfl fun U hU => ?_
      have hd : Disjoint T U := disjoint_compl_right.mono_right (mem_powersetCard.1 hU).1
      have hT' := (mem_powersetCard.1 hT).2
      have hU' := (mem_powersetCard.1 hU).2
      have hc := choose_two_add k.1 l.1
      rw [← hU', ← card_revSet U, coord_split_union v (by simpa [revSet] using hd.symm),
        ← revSet_union, union_comm U T, mulBas_union v hd]
      have hp := pivotExp_union hd
      fin_cases i
      all_goals
        simp [reverseMap, turnVal, turnExp, strandExp, reverseExp, signature, Piece.dom,
          Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.add, pieceCharge,
          Label.add]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        push_cast [hT', hU', hc, hp]
        ring
    | split k l h =>
      simp only [pieceOp, reversePiece, reverseVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul, List.map_nil]
      rw [← sum_pairs_revSet k.1 l.1]
      refine sum_congr rfl fun T hT => sum_congr rfl fun U hU => ?_
      have hd : Disjoint T U := disjoint_compl_right.mono_right (mem_powersetCard.1 hU).1
      have hT' := (mem_powersetCard.1 hT).2
      have hU' := (mem_powersetCard.1 hU).2
      have hc := choose_two_add k.1 l.1
      rw [mulBas_union v (by simpa [revSet] using hd.symm), ← revSet_union, union_comm U T,
        ← hT', coord_split_union v hd]
      have hp := pivotExp_union hd
      fin_cases i
      all_goals
        simp [reverseMap, turnVal, turnExp, strandExp, reverseExp, signature, Piece.dom,
          Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.add, pieceCharge,
          Label.add]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        push_cast [hT', hU', hc, hp]
        ring
    | tagIn k =>
      simp only [pieceOp, reversePiece, reverseVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul, List.map_nil]
      rw [← sum_revSet]
      refine sum_congr rfl fun T hT => ?_
      have hT' := (mem_powersetCard.1 hT).2
      have hc : (Tᶜ).card = n - k.1 := by rw [card_compl, hT', Fintype.card_fin]
      have hn : n.choose 2 = k.1.choose 2 + (n - k.1).choose 2 + k.1 * (n - k.1) := by
        rw [← choose_two_add]; congr 1; have := k.2; omega
      have hr := coord_split_compl v (revSet Tᶜ)
      rw [← revSet_compl, compl_compl] at hr
      rw [← revSet_compl, ← hc, ← card_revSet Tᶜ, hr, tag_bas_bas, if_pos rfl, cross_revSet]
      have hp := pivotExp_compl T
      fin_cases i
      all_goals
        simp [reverseMap, turnVal, turnExp, strandExp, reverseExp, signature, Piece.dom,
          Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, pieceCharge,
          Label.compl]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        push_cast [hT', hc, hn]
        ring
    | tagOut k =>
      simp only [pieceOp, reversePiece, reverseVertex, baseVal, map_sum, map_smul, smul_sum,
        smul_smul, List.map_nil]
      rw [← sum_revSet]
      refine sum_congr rfl fun T hT => ?_
      have hT' := (mem_powersetCard.1 hT).2
      have hc : (Tᶜ).card = n - k.1 := by rw [card_compl, hT', Fintype.card_fin]
      have hn : n.choose 2 = k.1.choose 2 + (n - k.1).choose 2 + k.1 * (n - k.1) := by
        rw [← choose_two_add]; congr 1; have := k.2; omega
      have hr := coord_split_compl v Tᶜ
      rw [compl_compl] at hr
      rw [← revSet_compl, ← hc, hr, tag_bas_bas, if_pos (revSet_compl T),
        ← revSet_compl, cross_revSet]
      have hp := pivotExp_compl T
      fin_cases i
      all_goals
        simp [reverseMap, turnVal, turnExp, strandExp, reverseExp, signature, Piece.dom,
          Piece.cod, VertexKind.baseLegs, VertexKind.arity, List.rotate, pieceCharge,
          Label.compl, hp]
      all_goals
        simp only [← zpow_neg, ← mul_assoc, ← val_zpow_add, zpow_mul_mul_zpow]
        refine congrArg _ ((congrArg (· * signPow v _) (val_zpow_congr v ?_)))
        push_cast [hT', hc, hn]
        ring

/-- Arrow reversal sends states to states of the reversed word. -/
theorem map_revSet_mem {x : List (signature n).Colour} {s : List (Finset (Fin n))}
    (h : s ∈ (model n v).states x) :
    s.map revSet ∈ (model n v).states (x.map (signature n).dual) := by
  change List.Forall₂ stateOk (x.map _) _
  change List.Forall₂ stateOk x s at h
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun c T hT => (card_revSet T).trans hT

/-- The operator of one layer with all arrows reversed. -/
theorem modelOp_reverseArrows_layer (l : List (signature n).Colour) (p : (signature n).Piece)
    (r : List (signature n).Colour) {s : List (Finset (Fin n))}
    (hs : s ∈ (model n v).states (l ++ p.dom ++ r)) :
    modelOp v (reverseArrows K (layer K l p r)) (reverseMap v (l ++ p.dom ++ r)
        (n.choose 2 * (wordDegree (l ++ p.dom ++ r) / n)) (Finsupp.single s 1)) =
      reverseMap v (l ++ p.cod ++ r) (n.choose 2 * (wordDegree (l ++ p.cod ++ r) / n))
        (modelOp v (layer K l p r) (Finsupp.single s 1)) := by
  obtain ⟨pre, t, post, rfl, h₁, h₂, h₃⟩ := (model n v).exists_context hs
  have hn : (n : ℤ) ≠ 0 ∨ pieceCharge p = 0 := by
    cases p with
    | cup c => exact Or.inr rfl
    | cap c => exact Or.inr rfl
    | vertex x =>
      obtain ⟨x, -⟩ := x
      cases x with
      | merge k l h => exact Or.inr rfl
      | split k l h => exact Or.inr rfl
      | tagIn k => exact Or.inl (by have := k.2; omega)
      | tagOut k => exact Or.inl (by have := k.2; omega)
  have hd : wordDegree (l ++ p.cod ++ r) / n =
      wordDegree (l ++ p.dom ++ r) / n + pieceCharge p := by
    simp only [wordDegree_append]
    rw [wordDegree_piece]
    rcases hn with hn | hn
    · rw [show wordDegree l + (wordDegree p.dom + (n : ℤ) * pieceCharge p) + wordDegree r =
          wordDegree l + wordDegree p.dom + wordDegree r + (n : ℤ) * pieceCharge p by ring,
        Int.add_mul_ediv_left _ _ hn]
    · rw [hn, mul_zero, add_zero, add_zero]
  have hl := (model n v).length_eq h₁
  have hr := (model n v).length_eq h₃
  have ht := (model n v).length_eq h₂
  have hm : reverseArrows K (layer K l p r) =
      layer K (l.map (signature n).dual) (reversePiece p) (r.map (signature n).dual) :=
    FreeAlgebra.lift_ι_apply _ _
  rw [reverseMap_single, map_smul, List.map_append, List.map_append, hm,
    modelOp_layer v _ (by simp [hl]) (by simp [hr]), one_mul, modelOp_layer v p hl hr, hd]
  set g := (n.choose 2 : ℤ) * (wordDegree (l ++ p.dom ++ r) / n) with hg
  have hE : g + strandExp reverseExp (l ++ p.dom ++ r) (pre ++ t ++ post) =
      g + strandExp reverseExp l pre + strandExp reverseExp r post +
        strandExp reverseExp p.dom t := by
    rw [List.append_assoc, List.append_assoc, strandExp_append _ hl.symm,
      strandExp_append _ ht.symm]
    ring
  rw [hE, val_zpow_add, mul_smul, ← map_smul, pieceOp_reverse v p h₂]
  refine map_eq_of_forall_single
    (((v ^ (g + strandExp reverseExp l pre + strandExp reverseExp r post) : Kˣ) : K) •
      (embed K (pre.map revSet) (post.map revSet)).comp
        (reverseMap v p.cod (n.choose 2 * pieceCharge p)))
    ((reverseMap v (l ++ p.cod ++ r) _).comp (embed K pre post)) (fun u hu => ?_)
    (pieceOp_mem v p t h₂)
  have hu' := (model n v).length_eq hu
  have hE' : strandExp reverseExp (l ++ p.cod ++ r) (pre ++ u ++ post) =
      strandExp reverseExp l pre + strandExp reverseExp p.cod u + strandExp reverseExp r post := by
    rw [List.append_assoc, List.append_assoc, strandExp_append _ hl.symm,
      strandExp_append _ hu'.symm]
    ring
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, embed_single,
    reverseMap_single, reverseMap_single, map_smul, embed_single, smul_smul, one_mul, one_mul,
    ← val_zpow_add, hE', List.map_append, List.map_append]
  congr 1
  exact val_zpow_congr v (by rw [hg]; ring)

/-- The operator of a combination of webs with all arrows reversed. -/
theorem modelOp_reverseArrows {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) {w : List (Finset (Fin n)) →₀ K}
    (hw : w ∈ Finsupp.supported K K ((model n v).states x)) :
    modelOp v (reverseArrows K m) (reverseMap v x (n.choose 2 * (wordDegree x / n)) w) =
      reverseMap v y (n.choose 2 * (wordDegree y / n)) (modelOp v m w) := by
  induction hm using Submodule.span_induction generalizing w with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x w with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp [modelOp]
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      have hl := map_eq_of_forall_single
          ((modelOp v (reverseArrows K (layer K l.1 l.2.1 l.2.2))).comp (reverseMap v
            (l.1 ++ l.2.1.dom ++ l.2.2) _))
          ((reverseMap v (l.1 ++ l.2.1.cod ++ l.2.2) _).comp
            (modelOp v (layer K l.1 l.2.1 l.2.2)))
          (fun s hs => modelOp_reverseArrows_layer v l.1 l.2.1 l.2.2 hs) hw
      rw [List.map_cons, List.prod_cons, map_mul, modelOp_mul, modelOp_mul]
      refine Eq.trans (congrArg _ hl) (ih ?_ h4)
      exact (model n v).stateOp_mem (ι_mem_cells (a := ()) (act := fun _ _ => ())
        (reg := fun _ => ()) ⟨rfl, rfl, rfl, rfl⟩) hw
  | zero => simp
  | add m m' _ _ h h' => simp only [map_add, LinearMap.add_apply, h hw, h' hw]
  | smul c m _ h => simp only [map_smul, LinearMap.smul_apply, h hw]

/-- A combination of webs that acts by zero acts by zero with all arrows reversed. -/
theorem modelOp_reverseArrows_eq_zero {x y : List (signature n).Colour}
    {m : (signature n).Diagram K} (hm : m ∈ webSpan K x y)
    (h : ∀ s ∈ (model n v).states x, modelOp v m (Finsupp.single s 1) = 0)
    {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states (x.map (signature n).dual)) :
    modelOp v (reverseArrows K m) (Finsupp.single s 1) = 0 := by
  have hx : (x.map (signature n).dual).map (signature n).dual = x := by
    rw [List.map_map]
    exact (List.map_congr_left fun c _ => (signature n).dual_dual c).trans (List.map_id x)
  have ht : s.map revSet ∈ (model n v).states x := by
    have := map_revSet_mem v hs
    rwa [hx] at this
  have e := modelOp_reverseArrows v hm (Finsupp.single_mem_supported K 1 ht)
  rw [h _ ht, map_zero, reverseMap_single, map_smul, one_mul, List.map_map,
    show revSet ∘ revSet = (id : Finset (Fin n) → _) from funext revSet_revSet, List.map_id] at e
  exact (IsUnit.smul_eq_zero (Units.isUnit _)).1 e

/-- If the relations act by zero on states, so do all their mirror images and arrow reversals. -/
theorem modelOp_eq_zero_of_mem_relations
    (hbase : ∀ x y m, baseRelation n v x y m → m ∈ webSpan K x y →
      ∀ s ∈ (model n v).states x, modelOp v m (Finsupp.single s 1) = 0)
    {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ relations n v x y) (hc : m ∈ webSpan K x y)
    {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states x) :
    modelOp v m (Finsupp.single s 1) = 0 := by
  rcases hm with hb | ⟨x₀, y₀, m₀, hb, rfl, rfl, rfl⟩ | ⟨x₀, y₀, m₀, hb, rfl, rfl, rfl⟩ |
    ⟨x₀, y₀, m₀, hb, rfl, rfl, rfl⟩
  · exact hbase x y m hb hc s hs
  · have h₀ : m₀ ∈ webSpan K x₀ y₀ := by simpa [mirror_mirror] using mirror_mem hc
    exact modelOp_mirror_eq_zero v h₀ (hbase _ _ _ hb h₀) hs
  · have h₀ : m₀ ∈ webSpan K x₀ y₀ := by
      have := reverseArrows_mem hc
      rwa [reverseArrows_reverseArrows, map_dual_map_dual, map_dual_map_dual] at this
    exact modelOp_reverseArrows_eq_zero v h₀ (hbase _ _ _ hb h₀) hs
  · have h₁ : reverseArrows K m₀ ∈
        webSpan K (x₀.map (signature n).dual) (y₀.map (signature n).dual) := by
      simpa [mirror_mirror] using mirror_mem hc
    have h₀ : m₀ ∈ webSpan K x₀ y₀ := by
      have := reverseArrows_mem h₁
      rwa [reverseArrows_reverseArrows, map_dual_map_dual, map_dual_map_dual] at this
    exact modelOp_mirror_eq_zero v h₁
      (fun t ht => modelOp_reverseArrows_eq_zero v h₀ (hbase _ _ _ hb h₀) ht) hs

end Skein.CKM
