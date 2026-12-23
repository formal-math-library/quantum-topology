/-
The erasure of an edge named by its other dart.
-/
import Canon.Lemmas.StringNet.EdgeMoveChoices

/-!
# Erasing an edge from its other side

An edge is erased in the same way whichever of its two darts names it. The new vertex is read
from the side after the dart, so the maps of string-net spaces for the two darts correspond
under the change of the first side of the new face.

## Main results

* `StringNet.turnEquiv_contractLeg`: a contraction of two vertices turned around is their
  contraction in the other order.
* `StringNet.rebase_eraseEdgeNet_flip`, `StringNet.stateRebase_eraseEdgeStateSum_flip`: the two
  maps, and the two state sums of the cylinders, correspond.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Two vertices contracted along their first legs, turned around, are the two vertices
contracted in the other order, by the pairing bent to the other side. -/
theorem turnEquiv_contractLeg {P Q A B : C} (ev : Q ⊗ P ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ P ⊗ A)
    (φ₂ : 𝟙_ C ⟶ Q ⊗ B) :
    turnEquiv A B (φ₂ ≫ contractLeg ev φ₁ ▷ B) =
      φ₁ ≫ contractLeg (((λ_ P).inv ≫ pivotalCoevaluation Q ▷ P ≫ (α_ (Qᘁ : C) Q P).hom ≫
        (Qᘁ : C) ◁ ev ≫ (ρ_ (Qᘁ : C)).hom) ▷ Q ≫ ε_ Q (Qᘁ : C)) φ₂ ▷ A := by
  rw [← tensorHom_id, turnEquiv_comp_tensorHom, id_tensorHom, turnEquiv_apply, Category.assoc,
    ← whisker_exchange, contractLeg_whiskerRight_comp, comp_whiskerRight]
  have h : pivotalCoevaluation Q ≫ (Qᘁ : C) ◁ contractLeg ev φ₁ =
      φ₁ ≫ ((λ_ P).inv ≫ pivotalCoevaluation Q ▷ P ≫ (α_ (Qᘁ : C) Q P).hom ≫
        (Qᘁ : C) ◁ ev ≫ (ρ_ (Qᘁ : C)).hom) ▷ A := by
    calc
      _ = 𝟙 _ ⊗≫ (pivotalCoevaluation Q ▷ 𝟙_ C ≫ ((Qᘁ : C) ⊗ Q) ◁ φ₁) ⊗≫
          (Qᘁ : C) ◁ ev ▷ A ⊗≫ 𝟙 _ := by
        dsimp only [contractLeg]
        monoidal
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ φ₁ ≫ pivotalCoevaluation Q ▷ (P ⊗ A)) ⊗≫
          (Qᘁ : C) ◁ ev ▷ A ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  rw [reassoc_of% h]
  rfl

/-- The pairing of a strand bent to the other side is the pairing read from the other side, for a
strand that leaves along its direction. -/
theorem bend_signedPairing_true (Z : C) :
    ((λ_ Z).inv ≫ pivotalCoevaluation (Zᘁ : C) ▷ Z ≫ (α_ ((Zᘁ : C)ᘁ : C) (Zᘁ : C) Z).hom ≫
      ((Zᘁ : C)ᘁ : C) ◁ ε_ Z (Zᘁ : C) ≫ (ρ_ ((Zᘁ : C)ᘁ : C)).hom) =
        (PivotalCategoryB.pivotalIso Z).hom := by
  have hinv : (PivotalCategoryB.pivotalIso (Zᘁ : C)).inv =
      ((PivotalCategoryB.pivotalIso Z).hom)ᘁ := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom, Iso.hom_inv_id,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp]
  rw [pivotalCoevaluation, hinv, coevaluation_comp_rightAdjointMate]
  calc
    _ = 𝟙 _ ⊗≫ η_ Z (Zᘁ : C) ▷ Z ⊗≫
        ((PivotalCategoryB.pivotalIso Z).hom ▷ ((Zᘁ : C) ⊗ Z) ≫
          ((Zᘁ : C)ᘁ : C) ◁ ε_ Z (Zᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ Z (Zᘁ : C) ▷ Z ⊗≫
        (Z ◁ ε_ Z (Zᘁ : C) ≫ (PivotalCategoryB.pivotalIso Z).hom ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ Z (Zᘁ : C) ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ Z (Zᘁ : C)) ⊗≫
        (PivotalCategoryB.pivotalIso Z).hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

/-- The pairing of a strand bent to the other side is the pairing read from the other side, for a
strand that leaves against its direction. -/
theorem bend_signedPairing_false (Z : C) :
    ((λ_ (Zᘁ : C)).inv ≫ pivotalCoevaluation Z ▷ (Zᘁ : C) ≫
      (α_ (Zᘁ : C) Z (Zᘁ : C)).hom ≫ (Zᘁ : C) ◁ pivotalEvaluation Z ≫ (ρ_ (Zᘁ : C)).hom) =
        𝟙 (Zᘁ : C) := by
  dsimp only [pivotalCoevaluation, pivotalEvaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) ▷ (Zᘁ : C) ⊗≫
        (Zᘁ : C) ◁ ((PivotalCategoryB.pivotalIso Z).inv ≫
          (PivotalCategoryB.pivotalIso Z).hom) ▷ (Zᘁ : C) ⊗≫
        (Zᘁ : C) ◁ ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) ▷ (Zᘁ : C) ≫ (α_ _ _ _).hom ≫
        (Zᘁ : C) ◁ ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The pairing across an edge bent to the other side is the pairing across the edge from its
other dart. -/
theorem bend_legPairing (X : E → C) (d : D) :
    ((λ_ (leg M o X d)).inv ≫ pivotalCoevaluation (leg M o X (M.flip d)) ▷ leg M o X d ≫
        (α_ _ _ _).hom ≫ _ ◁ legPairing o X d ≫ (ρ_ _).hom) ▷ leg M o X (M.flip d) ≫
        ε_ (leg M o X (M.flip d)) _ =
      eqToHom (by rw [M.flip_flip]) ≫ legPairing o X (M.flip d) := by
  have key : ∀ (b c : Bool) (e₁ e₂ : E) (hb : b = !c) (hc : c = !b) (he : e₁ = e₂)
      (h₁ : signed b (X e₁) ⊗ signed c (X e₂) = signed (!c) (X e₂) ⊗ signed c (X e₂))
      (h₂ : signed c (X e₂) ⊗ signed b (X e₁) = signed (!b) (X e₁) ⊗ signed b (X e₁)),
      ((λ_ (signed c (X e₂))).inv ≫ pivotalCoevaluation (signed b (X e₁)) ▷ signed c (X e₂) ≫
          (α_ _ _ _).hom ≫ _ ◁ (eqToHom h₁ ≫ signedPairing c (X e₂)) ≫ (ρ_ _).hom) ▷
          signed b (X e₁) ≫ ε_ (signed b (X e₁)) _ =
        eqToHom h₂ ≫ signedPairing b (X e₁) := by
    intro b c e₁ e₂ hb hc he h₁ h₂
    subst hb he
    cases c
    · simp only [eqToHom_refl, Category.id_comp]
      erw [bend_signedPairing_false]
      exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
    · simp only [eqToHom_refl, Category.id_comp]
      erw [bend_signedPairing_true]
      rfl
  have hb : o.1 (M.flip d) = !o.1 d := o.2 d
  have hc : o.1 d = !o.1 (M.flip d) := by rw [hb, Bool.not_not]
  refine (key _ _ _ _ hb hc (M.edge_flip_eq d) (by rw [hb, M.edge_flip_eq])
    (by rw [← hc, M.edge_flip_eq d])).trans ?_
  change _ = _ ≫ eqToHom _ ≫ _
  rw [eqToHom_trans_assoc]

end Turn

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' c' : F' → D'}

/-- **The map of string-net spaces of the erasure of an edge does not depend on the dart that
names the edge**: the maps for the two darts differ by the change of the first side of the new
face, from the side after one dart to the side after the other. -/
theorem rebase_eraseEdgeNet_flip (H : EraseCompatible M M' ι d o o' base base')
    (H₂ : EraseCompatible M M' ι (M.flip d) o o' base c')
    (hM' : ∀ f, M'.face (base' f) = M'.face (c' f)) :
    (rebase k (C := C) o' hM').toLinearMap ∘ₗ
        eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 =
      eraseEdgeNet k C H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2.1 H₂.2.2.2.2.2 H₂.2.2.2.2.1 := by
  refine hom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eraseEdgeNet_mk, rebase_mk]
  congr 1
  funext f
  by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
  · have hx' : ι (c' f) = (M.rot⁻¹ * M.flip) (M.flip d) := by
      refine (H₂.new_iff f).1 ?_
      rw [M.flip_flip]
      rcases (H.1.face_eq_iff (base' f) (c' f)).1 (hM' f) with h1 | ⟨-, h1⟩
      · rw [← h1]
        exact ((H.new_iff f).2 hx).symm
      · exact h1.symm.imp Eq.symm Eq.symm
    simp only [eraseEdgeVertex, dif_pos hx, dif_pos hx']
    obtain ⟨Ad, hAd⟩ : ∃ L, (walk M d).tail = L := ⟨_, rfl⟩
    obtain ⟨Af, hAf⟩ : ∃ L, (walk M (M.flip d)).tail = L := ⟨_, rfl⟩
    have h₁ : (walk M' (base' f)).map ι = Ad ++ Af := hAd ▸ hAf ▸ H.map_walk_new f hx
    have h₂ : (walk M' (c' f)).map ι = Af ++ Ad := by
      have h := H₂.map_walk_new f hx'
      rwa [M.flip_flip, hAd, hAf] at h
    have hAf1 : 0 < Af.length := by
      obtain ⟨x, hx₀⟩ := exists_next_eq H₂.1
      have hmem : (M.rot⁻¹ * M.flip) (M.flip d) ∈ walk M (M.flip d) :=
        (mem_walk_iff M _ _).2 (((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm)
      have hpos := minimalPeriod_pos_of_mem_periodicPts
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (M.flip d))
      have hne : (M.rot⁻¹ * M.flip) (M.flip d) ≠ M.flip d := hx₀ ▸ H.1.ne_right x
      rw [← hAf]
      refine List.length_pos_of_mem (a := (M.rot⁻¹ * M.flip) (M.flip d)) ?_
      rw [walk, CombinatorialMapB.iterate_eq_cons_tail _ _ hpos] at hmem
      exact (List.mem_cons.1 hmem).resolve_left hne
    have hf := hM' f
    obtain ⟨n, hn⟩ : ∃ n, minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f) = n := ⟨_, rfl⟩
    have hlen : n = Ad.length + Af.length := by
      have h := congrArg List.length h₁
      rwa [List.length_map, List.length_iterate, List.length_append, hn] at h
    have hlen' : minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (c' f) = n :=
      (minimalPeriod_eq_of_face_eq hf).trans hn
    have hj : (⇑(M'.rot⁻¹ * M'.flip))^[Ad.length] (base' f) = c' f := by
      have e₁ : (((walk M' (base' f)).map ι))[Ad.length]? = (Ad ++ Af)[Ad.length]? := by rw [h₁]
      have e₂ : (((walk M' (c' f)).map ι))[0]? = (Af ++ Ad)[0]? := by rw [h₂]
      rw [List.getElem?_map, List.getElem?_iterate _ _ _ _ (by omega),
        List.getElem?_append_right le_rfl, Nat.sub_self] at e₁
      rw [List.getElem?_map, List.getElem?_iterate _ _ _ _ (by omega),
        List.getElem?_append_left hAf1] at e₂
      exact H.1.injective (Option.some.inj (e₁.trans e₂.symm))
    have hw := walkIndex_eq hf (by omega) hj
    obtain ⟨P, hP⟩ : ∃ P, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f) Ad.length = P := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (c' f) (n - Ad.length) = Q :=
      ⟨_, rfl⟩
    have p₁ := walk_eq_append hf
    have p₂ := walk_eq_append' hf
    rw [hw, hn, hP, hQ] at p₁ p₂
    have hPQ : P.map ι = Ad ∧ Q.map ι = Af := by
      refine List.append_inj ((List.map_append).symm.trans ((congrArg (List.map ι) p₁).symm.trans
        h₁)) ?_
      rw [List.length_map, ← hP, List.length_iterate]
    have hT := turnList_congr (leg M' o' fun e => X (H.1.edgeMap e))
      (K := walk M' (base' f)) (K' := walk M' (c' f)) (L₁' := P) (L₂' := Q)
      (by rw [hw, hP]) (by rw [hw, hn, hQ]) (walk_eq_append hf) (walk_eq_append' hf) p₁ p₂
    rw [turnWalk, hT]
    refine (cancel_mono (eqToHom (listObj_eq_of_map (leg_eraseEdge H.1 H.2.1 X) h₂))).1 ?_
    refine (turnList_map (leg_eraseEdge H.1 H.2.1 X) P Q h₁ h₂ (by rw [hPQ.1, hPQ.2])
      (by rw [hPQ.1, hPQ.2]) p₁ p₂ _).symm.trans ?_
    rw [turnList_congr (leg M o X) hPQ.1 hPQ.2 _ _ rfl rfl, turnList_apply]
    subst hAd hAf
    have key : ∀ (g : D) (hg : g = d) (hgb : base (M.face g) = g)
        (q : leg M o X g ⊗ leg M o X (M.flip d) ⟶ 𝟙_ C),
        eqToHom (by rw [hg]) ≫ q = ((λ_ (leg M o X d)).inv ≫
            pivotalCoevaluation (leg M o X (M.flip d)) ▷ leg M o X d ≫ (α_ _ _ _).hom ≫
            _ ◁ legPairing o X d ≫ (ρ_ _).hom) ▷ leg M o X (M.flip d) ≫
            ε_ (leg M o X (M.flip d)) _ →
        ∀ e₂ : listObj (leg M o X) ((walk M (M.flip d)).tail ++ (walk M g).tail) =
          listObj (leg M o X) ((walk M (M.flip d)).tail ++ (walk M d).tail),
        turnEquiv _ _ ((ψ (M.face (M.flip d)) ≫ eqToHom (boundaryWord_eq_tensor X H.2.2.2.1)) ≫
            contractLeg (legPairing o X d)
                (ψ (M.face d) ≫ eqToHom (boundaryWord_eq_tensor X H.2.2.1)) ▷
              listObj (leg M o X) (walk M (M.flip d)).tail) ≫
            (appIso (leg M o X) (walk M (M.flip d)).tail (walk M d).tail).inv =
          (ψ (M.face g) ≫ eqToHom (boundaryWord_eq_tensor X hgb)) ≫
            contractLeg q (ψ (M.face (M.flip d)) ≫
                eqToHom (boundaryWord_eq_tensor X H.2.2.2.1)) ▷
              listObj (leg M o X) (walk M g).tail ≫
            (appIso (leg M o X) (walk M (M.flip d)).tail (walk M g).tail).inv ≫ eqToHom e₂ := by
      intro g hg hgb q hq e₂
      subst hg
      rw [eqToHom_refl, Category.id_comp] at hq
      rw [turnEquiv_contractLeg, ← hq, eqToHom_refl, Category.comp_id, Category.assoc]
    have h0 := key (M.flip (M.flip d)) (M.flip_flip d) H₂.2.2.2.1 (legPairing o X (M.flip d))
      (bend_legPairing o X d).symm (by rw [M.flip_flip])
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id, castIso_refl, Iso.refl_hom, Iso.refl_inv, Iso.inv_hom_id] at h0 ⊢
    refine h0.trans ?_
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
  · have hx' : ι (c' f) ≠ (M.rot⁻¹ * M.flip) (M.flip d) := fun h1 => hx ((H.new_iff f).1 (by
      rcases (H.1.face_eq_iff (base' f) (c' f)).1 (hM' f) with h2 | ⟨h2, -⟩
      · rw [h2]
        have h3 := (H₂.new_iff f).2 h1
        rw [M.flip_flip] at h3
        exact h3.symm
      · exact h2.imp Eq.symm Eq.symm))
    have hne := (H.new_iff f).not.2 hx
    have hb : base' f = c' f := by
      refine H.1.injective ?_
      rw [← H.base_old f hx, ← H₂.base_old f hx']
      rcases (H.1.face_eq_iff (base' f) (c' f)).1 (hM' f) with h2 | ⟨h2, -⟩
      · rw [h2]
      · exact absurd (h2.imp Eq.symm Eq.symm) hne
    simp only [eraseEdgeVertex, dif_neg hx, dif_neg hx']
    have hself : ∀ (a b : D') (ha : a = b) (hab : M'.face a = M'.face b)
        (χ : 𝟙_ C ⟶ listObj (leg M' o' fun e => X (H.1.edgeMap e)) (walk M' a)),
        turnWalk M' (leg M' o' fun e => X (H.1.edgeMap e)) hab χ = χ ≫ eqToHom (by rw [ha]) := by
      intro a b ha hab χ
      subst ha
      rw [turnWalk_self, eqToHom_refl, Category.comp_id]
    rw [hself _ _ hb (hM' f), Category.assoc, eqToHom_trans]
    have key : ∀ (g₁ g₂ : F) (hg : g₁ = g₂), ψ g₂ = ψ g₁ ≫ eqToHom (by rw [hg]) := by
      intro g₁ g₂ hg
      subst hg
      simp
    rw [key _ _ (congrArg (fun x => M.face (ι x)) hb), Category.assoc, eqToHom_trans]
    rfl

end Net

section StateSum

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' c' : F' → D'}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

/-- **The state sum of the cylinder to the decomposition without an edge does not depend on the
dart that names the edge.** -/
theorem stateRebase_eraseEdgeStateSum_flip (H : EraseCompatible M M' ι d o o' base base')
    (H₂ : EraseCompatible M M' ι (M.flip d) o o' base c')
    (hM' : ∀ f, M'.face (base' f) = M'.face (c' f)) :
    (stateRebase k o' hM').toLinearMap ∘ₗ
        eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
      eraseEdgeStateSum k H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2.1 H₂.2.2.2.2.2 H₂.2.2.2.2.1 r := by
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M' o' c' H₂.2.2.2.2.1 r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).1 ?_
  unfold eraseEdgeStateSum cylinderStateSum
  set z := weightedCylinderSum k M o base r.1 x with hz
  have h1 := LinearMap.congr_fun (weightedDualGraphMap_comp_stateRebase k o' hM' r.1)
    (weightedEraseEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1 z)
  have h2 := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge k H.1 H.2.1 H.2.2.1
    H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1) z
  have h3 := LinearMap.congr_fun (rebase_eraseEdgeNet_flip k (C := C) H H₂ hM')
    (weightedDualGraphMap k M o base r.1 z)
  have h4 := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge k H₂.1 H₂.2.1
    H₂.2.2.1 H₂.2.2.2.1 H₂.2.2.2.2.2 H₂.2.2.2.2.1 r.1) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

end StateSum

end StringNet
