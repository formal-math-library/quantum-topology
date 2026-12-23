/-
The functor of CKM type given by the exterior algebra model.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.WebCategory.CKM.ModelFunctor

/-!
# The functor `Γ_n` of the model

* `Skein.CKM.modelRel`: what vanishes in the spider acts by zero.
* `Skein.CKM.modelGamma`: the functor of CKM type.
-/

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct QuantumGroup
open QuantumGroup.exteriorPower QuantumGroup.ExteriorWebs Finset
open Skein.PlanarWebSignature

namespace Skein.CKM

noncomputable section

variable {K : Type} [Field K] {n : ℕ} (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The parameter is not a root of unity with an integer exponent. -/
theorem eq_zero_of_zpow_eq_one (i : ℤ) (h : q ^ i = 1) : i = 0 := by
  by_contra hi
  refine hq.out i.natAbs (Int.natAbs_ne_zero.2 hi) ?_
  rcases Int.natAbs_eq i with e | e <;> rw [e] at h
  · exact_mod_cast h
  · rw [zpow_neg, inv_eq_one] at h
    exact_mod_cast h

/-- Combinations of webs that vanish in the spider act by zero. -/
theorem modelRel {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations n q)) () x y)
    (w : List (Finset (Fin n)) →₀ K)
    (hw : w ∈ Finsupp.supported K K ((model n q).states x)) :
    stateOp (model n q).loc m w = 0 :=
  modelOp_eq_zero_of_mem_ideal q (fun _ => (isUnit_iff_ne_zero.2
    (qInt_ne_zero q (eq_zero_of_zpow_eq_one q) (by omega))).isSMulRegular K) hm hw

/-- The functor of the model. -/
abbrev modelFunctor : Spider n q ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))) :=
  StrandRealization.functor (isRealizable_piece q) (modelRel q)

/-- The functor of the model is monoidal. -/
instance : (modelFunctor (n := n) q).Monoidal :=
  StrandRealization.functorMonoidal (isRealizable_piece q) (modelRel q)

/-- The functor of the model respects sums. -/
instance : (modelFunctor (n := n) q).Additive :=
  StrandRealization.functor_additive (isRealizable_piece q) (modelRel q)

/-- The functor of the model is linear. -/
instance : (modelFunctor (n := n) q).Linear K :=
  StrandRealization.functor_linear (isRealizable_piece q) (modelRel q)

/-- The operator of the image of a combination of webs. -/
theorem wordCoord_map {X Y : Spider n q} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K X.word Y.word) (a : ((modelFunctor q).obj X).V) :
    (realization q).wordCoord Y.word
        (((modelFunctor q).map (PlanarWebCategory.homMk (s := X) (t := Y) m hm)).1 a) =
      modelOp q m ((realization q).wordCoord X.word a) :=
  StrandRealization.realizes_map (isRealizable_piece q) (modelRel q) hm a

/-- The value on one strand. -/
def strandIso (c : (signature n).Colour) :
    (modelFunctor q).obj (PlanarWebCategory.ofColour _ c) ≅ strandRep n q c :=
  ρ_ (strandRep n q c)

/-- A vector of one strand, from its coordinates. -/
theorem strandIso_hom_apply (c : (signature n).Colour)
    {z : ((modelFunctor q).obj (PlanarWebCategory.ofColour _ c)).V} {w : (strandRep n q c).V}
    (h : (realization q).wordCoord [c] z = Finsupp.mapDomain (fun T => [T]) (strandCoord q c w)) :
    (strandIso q c).hom.1 z = w := by
  obtain rfl : z = (strandIso q c).inv.1 w :=
    (realization q).wordCoord_injective [c] (h.trans (wordCoord_rightUnitor_inv q c w).symm)
  exact LinearMap.congr_fun (congrArg Subtype.val (strandIso q c).inv_hom_id) w

omit hq in
/-- Two single labels side by side. -/
theorem catLists_mapDomain (x y : Finset (Fin n) →₀ K) :
    StrandRealization.catLists K _ (Finsupp.mapDomain (fun T => [T]) x ⊗ₜ[K]
        Finsupp.mapDomain (fun T => [T]) y) =
      Finsupp.mapDomain (fun p => [p.1, p.2])
        (finsuppTensorFinsupp' K (Finset (Fin n)) (Finset (Fin n)) (x ⊗ₜ[K] y)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Finsupp.mapDomain_add, add_tmul, map_add, hf, hg]
  | single S a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.mapDomain_add, tmul_add, map_add, hf, hg]
    | single T b => simp

/-- Two strands side by side as the word of the two. -/
def pairHom (c d : (signature n).Colour) :
    strandRep n q c ⊗ strandRep n q d ⟶
      (modelFunctor q).obj (PlanarWebCategory.ofColour _ c ⊗ PlanarWebCategory.ofColour _ d) :=
  ((strandIso q c).inv ⊗ₘ (strandIso q d).inv) ≫ Functor.LaxMonoidal.μ (modelFunctor q) _ _

/-- The word of two strands as the tensor product of the two. -/
def pairInv (c d : (signature n).Colour) :
    (modelFunctor q).obj (PlanarWebCategory.ofColour _ c ⊗ PlanarWebCategory.ofColour _ d) ⟶
      strandRep n q c ⊗ strandRep n q d :=
  Functor.OplaxMonoidal.δ (modelFunctor q) _ _ ≫ ((strandIso q c).hom ⊗ₘ (strandIso q d).hom)

/-- The coordinates of two strands side by side. -/
theorem wordCoord_pairHom (c d : (signature n).Colour)
    (z : (strandRep n q c).V ⊗[K] (strandRep n q d).V) :
    (realization q).wordCoord [c, d] ((pairHom q c d).1 z) =
      pairCoord (strandCoord q c) (strandCoord q d) z := by
  suffices h : (realization q).wordCoord [c, d] ∘ₗ (pairHom q c d).1 =
      pairCoord (strandCoord q c) (strandCoord q d) from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun a b => ?_
  change (realization q).wordCoord ([c] ++ [d]) ((tensorWordAppend (realization q).obj [c] [d]).hom.1
    ((ρ_ (strandRep n q c)).inv.1 a ⊗ₜ[K] (ρ_ (strandRep n q d)).inv.1 b)) = _
  refine ((realization q).wordCoord_append [c] [d] _ _).trans ?_
  rw [wordCoord_rightUnitor_inv, wordCoord_rightUnitor_inv, catLists_mapDomain, pairCoord,
    LinearMap.comp_apply, LinearMap.comp_apply, map_tmul, LinearEquiv.coe_coe,
    Finsupp.lmapDomain_apply]

/-- A vector of two strands, from its coordinates. -/
theorem pairInv_apply (c d : (signature n).Colour)
    {z : ((modelFunctor q).obj
      (PlanarWebCategory.ofColour _ c ⊗ PlanarWebCategory.ofColour _ d)).V}
    {w : (strandRep n q c).V ⊗[K] (strandRep n q d).V}
    (h : (realization q).wordCoord [c, d] z = pairCoord (strandCoord q c) (strandCoord q d) w) :
    (pairInv q c d).1 z = w := by
  obtain rfl : z = (pairHom q c d).1 w :=
    (realization q).wordCoord_injective [c, d] (h.trans (wordCoord_pairHom q c d w).symm)
  have e : pairHom q c d ≫ pairInv q c d = 𝟙 _ := by
    rw [pairHom, pairInv, Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  exact LinearMap.congr_fun (congrArg Subtype.val e) w

omit hq in
/-- A functional in the dual basis. -/
theorem dual_eq_sum {k : ℕ} (φ : Module.Dual K (Subsets n k →₀ K)) :
    φ = ∑ S, φ (Finsupp.single S 1) • (Finsupp.lapply S : Module.Dual K _) := by
  refine Finsupp.lhom_ext fun T c => ?_
  rw [← Finsupp.smul_single_one T c, map_smul, map_smul]
  simp [LinearMap.sum_apply, Finsupp.single_apply]

omit hq in
/-- A merge in coordinates. -/
theorem modelOp_merge_pairCoord (k l : Label n) (h : k.1 + l.1 < n) :
    modelOp q (mergeWeb (n := n) K k.1 l.1) ∘ₗ pairCoord (toWedge k.1) (toWedge l.1) =
      Finsupp.lmapDomain K K (fun T => [T]) ∘ₗ toWedge (k.1 + l.1) ∘ₗ wedge q k.1 l.1 := by
  refine TensorProduct.ext (Finsupp.lhom_ext fun S c => Finsupp.lhom_ext fun T d => ?_)
  change modelOp q (mergeWeb K k.1 l.1) (pairCoord (toWedge k.1) (toWedge l.1)
      (Finsupp.single S c ⊗ₜ[K] Finsupp.single T d)) = Finsupp.lmapDomain K K (fun T => [T])
    (toWedge (k.1 + l.1) (wedge q k.1 l.1 (Finsupp.single S c ⊗ₜ[K] Finsupp.single T d)))
  rw [pairCoord_tmul _ _ (toWedge_single k.1 S c) (toWedge_single l.1 T d),
    ← Finsupp.smul_single_one, map_smul]
  have e := modelOp_mergeWeb q h.le S.2 T.2
  rw [strandState_of_mem k.2, strandState_of_mem l.2, List.singleton_append] at e
  rw [e, toWedge_wedge, map_tmul, toWedge_single, toWedge_single,
    ← Finsupp.smul_single_one S.1 c, ← Finsupp.smul_single_one T.1 d, ← smul_tmul',
    tmul_smul, smul_smul, map_smul, map_smul,
    show (Finsupp.single S.1 (1 : K)) = bas S.1 from rfl,
    show (Finsupp.single T.1 (1 : K)) = bas T.1 from rfl, mul_bas, toState]
  refine congrArg _ (congrArg (fun g => Finsupp.lmapDomain K K g (mulBas q S.1 T.1))
    (funext fun R => ?_))
  exact strandState_of_mem ⟨by have := k.2; omega, h⟩ R

omit hq in
/-- A split in coordinates. -/
theorem modelOp_split_lmapDomain (k l : Label n) (h : k.1 + l.1 < n) :
    modelOp q (splitWeb (n := n) K k.1 l.1) ∘ₗ Finsupp.lmapDomain K K (fun T => [T]) ∘ₗ
      toWedge (k.1 + l.1) = pairCoord (toWedge k.1) (toWedge l.1) ∘ₗ comultiply q k.1 l.1 := by
  refine Finsupp.lhom_ext fun S c => ?_
  rw [← Finsupp.smul_single_one S c, map_smul, map_smul]
  refine congrArg _ ?_
  simp only [LinearMap.comp_apply, toWedge_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have e := modelOp_splitWeb q h.le S.2
  rw [strandState_of_mem ⟨by have := k.2; omega, h⟩] at e
  exact e.trans (pairCoord_comultiply q k l S).symm

omit hq in
/-- A tag in coordinates. -/
theorem modelOp_tag_lmapDomain (k : Label n) :
    modelOp q (tagWeb K k) ∘ₗ Finsupp.lmapDomain K K (fun T => [T]) ∘ₗ toWedge k.1 =
      Finsupp.lmapDomain K K (fun T => [T]) ∘ₗ dualCoord k.compl.1 ∘ₗ
        complementPairing q k.1 k.compl.1 := by
  refine Finsupp.lhom_ext fun S c => ?_
  rw [← Finsupp.smul_single_one S c, map_smul, map_smul]
  refine congrArg _ ?_
  simp only [LinearMap.comp_apply, toWedge_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have hk : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  rw [modelOp_tagWeb q k S.2]
  let S' : Subsets n k.compl.1 := ⟨S.1ᶜ, by rw [card_compl, S.2, Fintype.card_fin]; rfl⟩
  have e : complementPairing q k.1 k.compl.1 (Finsupp.single S 1) =
      tag q (bas S.1) (bas S.1ᶜ) • (Finsupp.lapply S' : Module.Dual K _) := by
    refine Finsupp.lhom_ext fun U d => ?_
    rw [complementPairing_eq_tag _ _ q hk, toWedge_single, toWedge_single,
      show Finsupp.single S.1 (1 : K) = bas S.1 from rfl, ← Finsupp.smul_single_one U.1 d,
      map_smul, show Finsupp.single U.1 (1 : K) = bas U.1 from rfl, tag_bas_bas, tag_bas_bas,
      if_pos rfl, LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hU : U = S'
    · rw [if_pos (congrArg Subtype.val hU), if_pos hU]
      simp [mul_comm]
    · rw [if_neg (fun h => hU (Subtype.ext h)), if_neg hU, smul_zero, smul_zero]
  rw [e, map_smul, dualCoord_lapply, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

omit hq in
/-- The cup with an upward left end in coordinates. -/
theorem modelOp_cup_upward (k : Label n) :
    modelOp q (layer K [] (.cup (upward k)) []) (Finsupp.single [] 1) =
      pairCoord (toWedge k.1) (dualCoord k.1) (coevaluation K (Subsets n k.1 →₀ K) 1) := by
  refine (modelOp_cup q (upward k)).trans ?_
  rw [coevaluation_eq_sum, map_sum, ← sum_subsets k.1]
  refine sum_congr rfl fun S _ => ?_
  rw [pairCoord_tmul _ _ (toWedge_single k.1 S 1) (dualCoord_lapply S)]
  simp [cupWeight]

omit hq in
/-- The cap with a downward left end in coordinates. -/
theorem modelOp_cap_downward (k : Label n) :
    modelOp q (layer K [] (.cap (downward k)) []) ∘ₗ pairCoord (dualCoord k.1) (toWedge k.1) =
      Finsupp.lsingle [] ∘ₗ contractLeft K (Subsets n k.1 →₀ K) := by
  refine TensorProduct.ext' fun φ x => ?_
  rw [dual_eq_sum φ, sum_tmul, map_sum, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← smul_tmul', map_smul, map_smul]
  refine congrArg _ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [tmul_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [LinearMap.comp_apply, pairCoord_tmul _ _ (dualCoord_lapply S) (toWedge_single k.1 T c),
      one_mul, ← Finsupp.smul_single_one, map_smul, modelOp_cap]
    simp only [LinearMap.comp_apply, contractLeft_apply, Finsupp.lapply_apply,
      Finsupp.lsingle_apply, capWeight]
    by_cases h : S = T
    · simp [h]
    · simp [h, Subtype.val_injective.ne h]

omit hq in
/-- The cup with a downward left end in coordinates. -/
theorem modelOp_cup_downward (k : Label n) :
    modelOp q (layer K [] (.cup (downward k)) []) (Finsupp.single [] 1) =
      pairCoord (dualCoord k.1) (toWedge k.1) (pivotCopairing q k.1 1) := by
  refine (modelOp_cup q (downward k)).trans ?_
  rw [pivotCopairing, LinearMap.toSpanSingleton_apply, one_smul, map_sum, ← sum_subsets k.1]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul, pairCoord_tmul _ _ (dualCoord_lapply S) (toWedge_single k.1 S 1)]
  simp [cupWeight, pivotValue_eq, zpow_neg]

omit hq in
/-- The cap with an upward left end in coordinates. -/
theorem modelOp_cap_upward (k : Label n) :
    modelOp q (layer K [] (.cap (upward k)) []) ∘ₗ pairCoord (toWedge k.1) (dualCoord k.1) =
      Finsupp.lsingle [] ∘ₗ pivotPairing q k.1 := by
  refine TensorProduct.ext' fun x φ => ?_
  rw [dual_eq_sum φ, tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [tmul_smul, map_smul, map_smul]
  refine congrArg _ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_tmul, map_add, map_add, hf, hg]
  | single T c =>
    rw [LinearMap.comp_apply, pairCoord_tmul _ _ (toWedge_single k.1 T c) (dualCoord_lapply S),
      mul_one, ← Finsupp.smul_single_one, map_smul, modelOp_cap]
    simp only [LinearMap.comp_apply, pivotPairing, lift.tmul, Finsupp.linearCombination_single,
      LinearMap.smul_apply, Module.Dual.eval_apply, Finsupp.lapply_apply,
      Finsupp.lsingle_apply, capWeight, pivotValue_eq]
    by_cases h : T = S
    · simp [h, mul_comm]
    · simp [Ne.symm h, Subtype.val_injective.ne h]

omit hq in
/-- The split of `n` in coordinates. -/
theorem modelOp_splitTop (k : Label n) :
    modelOp q (splitWeb (n := n) K k.1 k.compl.1) (Finsupp.single [] 1) =
      pairCoord (toWedge k.1) (toWedge k.compl.1) (comultiply q k.1 k.compl.1
        (Finsupp.single ⟨univ, by
          rw [card_univ, Fintype.card_fin]; exact (Nat.add_sub_cancel' k.2.2.le).symm⟩ 1)) := by
  have hk : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  have e := modelOp_splitWeb q hk.le (S := univ) (by rw [card_univ, Fintype.card_fin, hk])
  rw [strandState_of_notMem (by omega)] at e
  exact e.trans (pairCoord_comultiply q k k.compl
    ⟨univ, by rw [card_univ, Fintype.card_fin, hk]⟩).symm

/-- The functor `Γ_n` of the model. -/
def modelGamma : GammaFunctor n q where
  functor := modelFunctor q
  upIso k := strandIso q (upward k)
  downIso k := strandIso q (downward k)
  map_merge k l h := TensorProduct.ext' fun a b => strandIso_hom_apply q (upward (k.add l h))
    ((wordCoord_map q _ _).trans ((congrArg (modelOp q (mergeWeb K k.1 l.1))
      (wordCoord_pairHom q (upward k) (upward l) (a ⊗ₜ[K] b))).trans
        (LinearMap.congr_fun (modelOp_merge_pairCoord q k l h) (a ⊗ₜ[K] b))))
  map_split k l h := LinearMap.ext fun x => pairInv_apply q (upward k) (upward l)
    ((wordCoord_map q _ _).trans ((congrArg (modelOp q (splitWeb K k.1 l.1))
      (wordCoord_rightUnitor_inv q (upward (k.add l h)) x)).trans
        (LinearMap.congr_fun (modelOp_split_lmapDomain q k l h) x)))
  map_splitTop k := pairInv_apply q (upward k) (upward k.compl)
    ((wordCoord_map q _ _).trans (modelOp_splitTop q k))
  map_tag k := LinearMap.ext fun x => strandIso_hom_apply q (downward k.compl)
    ((wordCoord_map q _ _).trans ((congrArg (modelOp q (tagWeb K k))
      (wordCoord_rightUnitor_inv q (upward k) x)).trans
        (LinearMap.congr_fun (modelOp_tag_lmapDomain q k) x)))
  map_cupUp k := Hopf.FDRep.hom_ext (LinearMap.ext_ring (pairInv_apply q (upward k) (downward k)
    ((wordCoord_map q _ _).trans (modelOp_cup_upward q k))))
  map_capDown k := Hopf.FDRep.hom_ext (TensorProduct.ext' fun φ x => Finsupp.single_injective []
    ((wordCoord_map q (X := Spider.down q k ⊗ Spider.up q k) (Y := 𝟙_ _) _ _).trans
      ((congrArg (modelOp q (layer K [] (.cap (downward k)) []))
      (wordCoord_pairHom q (downward k) (upward k) (φ ⊗ₜ[K] x))).trans
        (LinearMap.congr_fun (modelOp_cap_downward q k) (φ ⊗ₜ[K] x)))))
  map_cupDown k := LinearMap.ext_ring (pairInv_apply q (downward k) (upward k)
    ((wordCoord_map q _ _).trans (modelOp_cup_downward q k)))
  map_capUp k := TensorProduct.ext' fun x φ => Finsupp.single_injective []
    ((wordCoord_map q (X := Spider.up q k ⊗ Spider.down q k) (Y := 𝟙_ _) _ _).trans
      ((congrArg (modelOp q (layer K [] (.cap (upward k)) []))
      (wordCoord_pairHom q (upward k) (downward k) (x ⊗ₜ[K] φ))).trans
        (LinearMap.congr_fun (modelOp_cap_upward q k) (x ⊗ₜ[K] φ))))

end

end Skein.CKM
