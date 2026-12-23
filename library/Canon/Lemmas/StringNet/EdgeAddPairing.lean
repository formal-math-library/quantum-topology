/-
The matrix entries of adding an edge under a coloured graph.
-/
import Canon.Lemmas.StringNet.CapSum
import Canon.Lemmas.StringNet.EdgeAdd
import Canon.Lemmas.StringNet.JoinLetters
import Canon.Lemmas.StringNet.LettersEval
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# The matrix entries of adding an edge

An edge is added under a coloured graph by a sum over the caps of the new strand. Paired with
colours of the faces seen from outside, the sum is the pairing of the graph without the edge with
the colours in which the two at the edge are joined.

## Main results

* `StringNet.dualDistrib_addEdgeTensor`: the matrix entries.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Nest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two joined vectors under two nested caps: one of them is under the inner cap. -/
theorem joinLast_nestCap {A B P Q W W' : C} (e : Q ⊗ P ⟶ 𝟙_ C) (a : A ⊗ W ⟶ 𝟙_ C)
    (b : B ⊗ W' ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ Q) (φ₂ : 𝟙_ C ⟶ B ⊗ P) (ψ : 𝟙_ C ⟶ W ⊗ W') :
    (λ_ (𝟙_ C)).inv ≫ (joinLast e φ₁ φ₂ ⊗ₘ ψ) ≫ nestCap a b =
      (λ_ (𝟙_ C)).inv ≫ (φ₂ ⊗ₘ ψ) ≫
        nestCap ((λ_ (P ⊗ W)).inv ≫ φ₁ ▷ (P ⊗ W) ≫ nestCap e a) b := by
  simp only [joinLast, nestCap, tensorHom_def']
  monoidal

/-- The pairing of the two ends of a strand is the evaluation of its colour with the sign. -/
theorem signedPairing_eq [RightRigidCategory C] [PivotalCategoryB C] (b : Bool) (x : C) :
    signedPairing b x = (signedDuality b x).evaluation := by
  cases b <;> rfl

end Nest

section Letters

variable {C : Type u} {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- The letters of a face after an edge is erased are those of its sides in the first map. -/
theorem faceLetters_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) (base' : F' → D') (f : F') :
    faceLetters M' o' (fun e => X (h.edgeMap e)) base' f =
      ((walk M' (base' f)).map ι).map fun y => (o.1 y, X (M.edge y)) := by
  rw [faceLetters, List.map_map]
  exact List.map_congr_left fun x _ => Prod.ext (ho x) (congrArg X (h.edgeMap_edge x))

end Letters

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The pairing of two joined vectors is a sum over the caps of the strand between them. -/
theorem joinLast_pairing_eq_sum (b : Bool) {x A B W W' : C} (e : signed (!b) x ⊗ signed b x ⟶ 𝟙_ C)
    (a : A ⊗ W ⟶ 𝟙_ C) (a' : B ⊗ W' ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ signed (!b) x)
    (φ₂ : 𝟙_ C ⟶ B ⊗ signed b x) (ψ : 𝟙_ C ⟶ W ⊗ W')
    {s₁ s₂ : Fin (Module.finrank k (capSource b W ⟶ x)) → k}
    (h₁ : ∀ α, (λ_ (𝟙_ C)).inv ≫
        (φ₁ ⊗ₘ capVertex b (traceBasis k _ _ α) (traceDualBasis k _ _ α)) ≫ nestCap e a =
      s₁ α • 𝟙 (𝟙_ C))
    (h₂ : ∀ α, (λ_ (𝟙_ C)).inv ≫
        (φ₂ ⊗ₘ (ψ ≫ capMap b (traceBasis k _ _ α) (traceDualBasis k _ _ α) ▷ W')) ≫
          nestCap (signedDualityBack b x).evaluation a' =
      s₂ α • 𝟙 (𝟙_ C)) :
    (λ_ (𝟙_ C)).inv ≫ (joinLast e φ₁ φ₂ ⊗ₘ ψ) ≫ nestCap a a' = (∑ α, s₁ α * s₂ α) • 𝟙 (𝟙_ C) := by
  have hθ := sum_smul_whiskerLeft_capMap k b
    ((λ_ (signed b x ⊗ W)).inv ≫ φ₁ ▷ (signed b x ⊗ W) ≫ nestCap e a) s₁ fun α => by
      rw [← h₁ α, tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc]
  have hn : ∀ m : W ⟶ signed (!b) x,
      nestCap (signed b x ◁ m ≫ (signedDualityBack b x).evaluation) a' =
        (_ ◁ m ▷ W') ≫ nestCap (signedDualityBack b x).evaluation a' := fun m => by
    simp only [nestCap]
    monoidal
  rw [joinLast_nestCap, ← hθ, Finset.sum_smul]
  have hs : nestCap (∑ α, s₁ α • signed b x ◁ capMap b (W := W) (traceBasis k _ _ α)
        (traceDualBasis k _ _ α) ≫ (signedDualityBack b x).evaluation) a' =
      ∑ α, s₁ α • nestCap (signed b x ◁ capMap b (W := W) (traceBasis k _ _ α)
        (traceDualBasis k _ _ α) ≫ (signedDualityBack b x).evaluation) a' := by
    simp only [nestCap, monoidalComp, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
      Preadditive.comp_sum, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
  rw [hs, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hn, Linear.comp_smul, Linear.comp_smul, mul_smul, ← h₂ α, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

section Edge

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Finite F] [Finite F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- **The matrix entries of adding an edge.** The colours `φ` of the surface with the edge, seen
from outside, are paired with the tensor product with the edge added as the colours `φ'` of the
surface without the edge are with the given one, when the two colours at the edge are joined in
`φ'` along their last legs. -/
theorem dualDistrib_addEdgeTensor (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (X : E → C)
    {φ : ∀ f : F, 𝟙_ C ⟶
      boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
    {φ' : ∀ f : F', 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o')
      (mirrorBase M' base').1 (fun e => X (h.edgeMap e)) f} {A B : List (Bool × C)}
    (hA : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face d) =
      A ++ [(!o.1 d, X (M.edge d))])
    (hB : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
      (M.face (M.flip d)) = B ++ [(o.1 d, X (M.edge d))])
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!o.1 d, X (M.edge d))])}
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(o.1 d, X (M.edge d))])}
    (h₁ : HEq φ₁ (φ (M.face d))) (h₂ : HEq φ₂ (φ (M.face (M.flip d))))
    (hnew : HEq (φ' (h.faceMap (M.face d)))
      (joinLastWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂))
    (hold : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → HEq (φ' (h.faceMap f)) (φ f))
    (x : ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base'.1 (fun e => X (h.edgeMap e)) f)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M o k X base f (φ f))
        (addEdgeTensor k h ho hd hd' hbase base'.2 X x) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M' o' k (fun e => X (h.edgeMap e)) base' f
        (φ' f)) x := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  refine LinearMap.congr_fun (f := PiTensorProduct.dualDistrib
      (⨂ₜ[k] f, faceDuality M o k X base f (φ f)) ∘ₗ addEdgeTensor k h ho hd hd' hbase base'.2 X)
    (PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)) x
  let hc : EraseCompatible M M' ι d o o' base.1 base'.1 := ⟨h, ho, hd, hd', base'.2, hbase⟩
  let W := listObj (leg M o X) (walk M d).tail
  let β := traceBasis k (capSource (o.1 d) W) (X (M.edge d))
  let β' := traceDualBasis k (capSource (o.1 d) W) (X (M.edge d))
  let G : ∀ (α : Fin (Module.finrank k (capSource (o.1 d) W ⟶ X (M.edge d)))) (f : F),
      𝟙_ C ⟶ boundaryWord M o base.1 X f := fun α =>
    addVertex hc (fun b e => signed b (X e)) (capVertex (o.1 d) (β α) (β' α))
      (capMap (o.1 d) (β α) (β' α)) ψ
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
  have hsum : addEdgeTensor k h ho hd hd' hbase base'.2 X (PiTensorProduct.tprod k ψ) =
      ∑ α, PiTensorProduct.tprod k (G α) := by
    unfold addEdgeTensor
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun α _ => PiTensorProduct.lift.tprod _
  rw [hsum, map_sum, PiTensorProduct.dualDistrib_apply]
  simp only [PiTensorProduct.dualDistrib_apply]
  let L : D → Bool × C := fun y => (o.1 y, X (M.edge y))
  have hne : ∀ f ∈ (Finset.univ.erase (M.face d)).erase (M.face (M.flip d)),
      f ≠ M.face d ∧ f ≠ M.face (M.flip d) := fun f hf =>
    ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hf).2).1, (Finset.mem_erase.1 hf).1⟩
  have hrest : ∀ α, ∏ f, faceDuality M o k X base f (φ f) (G α f) =
      faceDuality M o k X base (M.face d) (φ _) (G α _) *
        faceDuality M o k X base (M.face (M.flip d)) (φ _) (G α _) *
          ∏ f ∈ Finset.univ.erase (h.faceMap (M.face d)),
            faceDuality M' o' k (fun e => X (h.edgeMap e)) base' f (φ' f) (ψ f) := fun α => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (M.face d)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.face_ne.symm, Finset.mem_univ _⟩),
      mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
    refine Finset.prod_bij (fun f _ => h.faceMap f) ?_ ?_ ?_ ?_
    · intro f hf
      have hf := hne f hf
      refine Finset.mem_erase.2 ⟨fun hf' => ?_, Finset.mem_univ _⟩
      obtain h' | ⟨h', -⟩ := (h.faceMap_eq_iff _ _).1 hf'
      · exact hf.1 h'
      · exact h'.elim hf.1 hf.2
    · intro f hf g hg hfg
      obtain h' | ⟨h', -⟩ := (h.faceMap_eq_iff _ _).1 hfg
      · exact h'
      · exact (h'.elim (hne f hf).1 (hne f hf).2).elim
    · intro f' hf'
      obtain ⟨f, rfl⟩ := h.faceMap_surjective f'
      refine ⟨f, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
      · rintro rfl
        exact (Finset.mem_erase.1 hf').1 ((h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩))
      · rintro rfl
        exact (Finset.mem_erase.1 hf').1 rfl
    · intro f hf
      have hf := hne f hf
      refine (faceDuality_congr k ?_ (hold f hf.1 hf.2) ?_).symm
      · have hn := hc.not_new_faceMap f hf.1 hf.2
        rw [faceLetters_eraseEdge h ho X, hc.map_walk_old _ hn, hc.face_base'_faceMap f hf.1 hf.2]
        rfl
      · refine (HEq.symm ?_)
        change HEq (addVertex _ _ _ _ _ _) _
        rw [addVertex, dif_neg hf.1, dif_neg hf.2]
        exact comp_eqToHom_heq _ _
  simp only [hrest]
  rw [← Finset.sum_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (h.faceMap (M.face d)))]
  refine congrArg₂ (· * ·) ?_ rfl
  let T := (walk M d).tail.map L
  let U := (walk M (M.flip d)).tail.map L
  have hT : faceLetters M o X base.1 (M.face d) = (o.1 d, X (M.edge d)) :: T := by
    rw [faceLetters, hc.walk_face]
    rfl
  have hU : faceLetters M o X base.1 (M.face (M.flip d)) = (!o.1 d, X (M.edge d)) :: U := by
    rw [faceLetters, hc.walk_face_flip, List.map_cons, o.2, M.edge_flip_eq]
  have hN : faceLetters M' o' (fun e => X (h.edgeMap e)) base'.1 (h.faceMap (M.face d)) =
      T ++ U := by
    rw [faceLetters_eraseEdge h ho X, hc.map_walk_new _ hc.new_faceMap, List.map_append]
  have hAT : (T.reverse.map fun p => (!p.1, p.2)) = A := by
    rw [faceLetters_mirror, hT, List.reverse_cons, List.map_append] at hA
    exact List.append_inj_left' hA rfl
  have hBU : (U.reverse.map fun p => (!p.1, p.2)) = B := by
    rw [faceLetters_mirror, hU, List.reverse_cons, List.map_append] at hB
    exact List.append_inj_left' hB rfl
  have hm : ∀ w : List D, listObj (leg M o X) w =
      listObj (fun p : Bool × C => signed p.1 p.2) (w.map L) := fun w =>
    (listObj_map (fun p : Bool × C => signed p.1 p.2) L w).symm
  have hcast : ∀ {Y Y' Z : C} (_ : Y = Y') (a : Y' ⟶ Z), ∃ a' : Y ⟶ Z, HEq a' a := by
    rintro Y _ Z rfl a
    exact ⟨a, .rfl⟩
  obtain ⟨a, ha⟩ := hcast (Y := listObj (fun p : Bool × C => signed p.1 p.2) A ⊗ W)
    (by rw [← hAT]; exact congrArg (_ ⊗ ·) (hm _)) (lettersEval T)
  obtain ⟨a', ha'⟩ := hcast (Y := listObj (fun p : Bool × C => signed p.1 p.2) B ⊗
    listObj (leg M o X) (walk M (M.flip d)).tail)
    (by rw [← hBU]; exact congrArg (_ ⊗ ·) (hm _)) (lettersEval U)
  have hψ' : boundaryWord M' o' base'.1 (fun e => X (h.edgeMap e)) (h.faceMap (M.face d)) =
      listObj (fun p : Bool × C => signed p.1 p.2) (T ++ U) := by
    rw [boundaryWord_eq_letters, hN]
  let ψ₀ := ψ (h.faceMap (M.face d)) ≫ eqToHom hψ'
  let ψ₁ : 𝟙_ C ⟶ W ⊗ listObj (leg M o X) (walk M (M.flip d)).tail :=
    ψ (h.faceMap (M.face d)) ≫
      eqToHom (hc.listObj_new (fun b e => signed b (X e)) _ hc.new_faceMap) ≫
        (appIso (leg M o X) (walk M d).tail (walk M (M.flip d)).tail).hom
  have h₀ : HEq ψ₁ (ψ₀ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) T U).hom) := by
    refine (heq_of_eq (Category.assoc _ _ _).symm).trans (heq_comp rfl ?_ ?_
      ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm)
      (heq_appIso_map L (fun p : Bool × C => signed p.1 p.2) _ _).symm)
    · rw [← List.map_append, ← hm]
    · rw [← hm, ← hm]
  have h₃ := nestCap_pairing_append k hN hAT hBU hnew.symm (hm _) (hm _) ha ha'
    (comp_eqToHom_heq _ _ : HEq ψ₀ _) h₀
  have hcap : ∀ α, HEq (capVertex (o.1 d) (β α) (β' α)) (G α (M.face d)) := fun α => by
    refine HEq.symm ?_
    change HEq (addVertex _ _ _ _ _ _) _
    rw [addVertex, dif_pos rfl]
    exact comp_eqToHom_heq _ _
  have hmap : ∀ α, HEq (ψ₁ ≫ capMap (o.1 d) (β α) (β' α) ▷ _) (G α (M.face (M.flip d))) := by
    intro α
    refine HEq.symm ?_
    change HEq (addVertex _ _ _ _ _ _) _
    rw [addVertex, dif_neg h.face_ne.symm, dif_pos rfl]
    have hk : ∀ {Y Y' Z P P' Q T : C} (g : Y ⟶ Y') (i : Y' ⟶ Z) (e : Z ⟶ W ⊗ Q) (m : W ⟶ P)
        (hP : P = P') (hT : P' ⊗ Q = T),
        HEq (g ≫ i ≫ e ≫ (m ≫ eqToHom hP) ▷ Q ≫ eqToHom hT) ((g ≫ i ≫ e) ≫ m ▷ Q) := by
      rintro Y Y' Z P _ Q _ g i e m rfl rfl
      simp
    exact hk _ _ _ _ _ _
  have hback : HEq (signedDualityBack (o.1 d) (X (M.edge d))).evaluation
      (signedDuality (!o.1 d) (X (M.edge d))).evaluation := by
    cases o.1 d <;> rfl
  have key := joinLast_pairing_eq_sum k (o.1 d) (signedPairing (o.1 d) (X (M.edge d))) a a' _ _ ψ₁
    (fun α => nestCap_pairing_cons k hT hAT rfl (heq_of_eq (signedPairing_eq _ _)) h₁ (hm _) ha
      (hcap α))
    (fun α => nestCap_pairing_cons k hU hBU (by simp) hback h₂ (hm _) ha' (hmap α))
  exact smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))) (key.symm.trans h₃)

end Edge

end StringNet
