/-
The values of the two erasures of a 2-cell with two sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.DigonNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTriangle

/-!
# String nets at a 2-cell with two sides

A string net is one with a coevaluation at the 2-cell with two sides.  Contracted along either
edge it gives back the vertex on the other side, so the two erasures agree along the isomorphism
of the decompositions.

## Main results

* `rebase_erase_eq_relabelNet_of_digon`: **the two erasures agree.**
-/

universe w v u' t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel)

variable {C : Type u'} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

section Words

omit [Preadditive C] in
/-- A coevaluation that both pairings of a strand straighten. -/
theorem exists_parallelCap (b : Bool) (Z : C) {A A' : C} (hA : A = signed b Z)
    (hA' : A' = signed (!b) Z) {p : A' ⊗ A ⟶ 𝟙_ C} {p' : A ⊗ A' ⟶ 𝟙_ C}
    (hp : p = eqToHom (by rw [hA, hA']) ≫ signedPairing b Z)
    (hp' : p' = eqToHom (by rw [hA, hA', Bool.not_not]) ≫ signedPairing (!b) Z) :
    ∃ φ : 𝟙_ C ⟶ A ⊗ A', contractLeg p φ = 𝟙 A' ∧ contractLeg p' (turnEquiv A A' φ) = 𝟙 A := by
  subst hA hA' hp hp'
  cases b
  · refine ⟨pivotalCoevaluation Z, ?_, ?_⟩
    · exact (congrArg (contractLeg · _) (Category.id_comp _)).trans
        (contractLeg_pivotalEvaluation_pivotalCoevaluation Z)
    · exact ((congrArg (contractLeg · _) (Category.id_comp _)).trans
        (congrArg (contractLeg _) (turnEquiv_pivotalCoevaluation Z))).trans
          (contractLeg_evaluation_coevaluation Z (Zᘁ : C))
  · refine ⟨η_ Z (Zᘁ : C), ?_, ?_⟩
    · exact (congrArg (contractLeg · _) (Category.id_comp _)).trans
        (contractLeg_evaluation_coevaluation Z (Zᘁ : C))
    · exact ((congrArg (contractLeg · _) (Category.id_comp _)).trans
        (congrArg (contractLeg _) (turnEquiv_coevaluation Z))).trans
          (contractLeg_pivotalEvaluation_pivotalCoevaluation Z)

variable {ι : Type t}

omit [Preadditive C] in
/-- Turning one leg of two. -/
theorem turnList_two (A : ι → C) (a b : ι) (φ : 𝟙_ C ⟶ A a ⊗ A b) :
    turnList A [a] [b] rfl rfl (φ ≫ A a ◁ (ρ_ (A b)).inv) =
      turnEquiv (A a) (A b) φ ≫ A b ◁ (ρ_ (A a)).inv := by
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id]
  have hψ : (φ ≫ A a ◁ (ρ_ (A b)).inv) ≫ (appIso A [a] [b]).hom =
      φ ≫ ((ρ_ (A a)).inv ⊗ₘ (ρ_ (A b)).inv) := by
    simp only [appIso_cons_hom, appIso_nil_hom]
    monoidal
  rw [hψ, turnEquiv_comp_tensorHom]
  simp only [appIso_cons_inv, appIso_nil_inv]
  monoidal

omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A vertex contracted with a straightened coevaluation is kept. -/
theorem contract_straight (A : ι → C) {u w : ι} (l : List ι) {p : A w ⊗ A u ⟶ 𝟙_ C}
    {φ : 𝟙_ C ⟶ A u ⊗ A w} (h : contractLeg p φ = 𝟙 (A w)) (χ : 𝟙_ C ⟶ listObj A (w :: l)) :
    χ ≫ contractLeg p (φ ≫ A u ◁ (ρ_ (A w)).inv : 𝟙_ C ⟶ listObj A [u, w]) ▷ listObj A l ≫
        (appIso A [w] l).inv = χ := by
  rw [contractLeg_comp_whiskerLeft, h, Category.id_comp, appIso_cons_inv, appIso_nil_inv]
  refine Eq.trans (congrArg (χ ≫ ·) ?_) (Category.comp_id χ)
  monoidal

end Words

section Turn

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y : F → Option (Center C)} {X : E → C}

/-- A turned ordinary vertex, on other darts. -/
theorem hollowVertex_discTurn_map {baseB : F → D}
    (hB : ∀ f, M.face (base f) = M.face (baseB f)) (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {g : F} (hg : Y g = none)
    {D₀ : Type t} {B : D₀ → C} {κ : D → D₀} (hA : ∀ x, leg M o X x = B (κ x))
    {P₁ P₂ : List D} (hP : walk M (base g) = P₁ ++ P₂) (hP' : walk M (baseB g) = P₂ ++ P₁)
    {L₁ L₂ : List D₀} (h₁ : P₁.map κ = L₁) (h₂ : P₂.map κ = L₂)
    (χ : 𝟙_ C ⟶ listObj B (L₁ ++ L₂))
    {p : boundaryWord M o base X g = listObj B (L₁ ++ L₂)}
    (hχ : hollowVertex Y ψ g ≫ eqToHom p = χ)
    {p' : boundaryWord M o baseB X g = listObj B (L₂ ++ L₁)} :
    hollowVertex Y (fun f => discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) g ≫ eqToHom p' =
      turnList B L₁ L₂ rfl rfl χ := by
  subst h₁ h₂
  have key := hollowVertex_discTurn (ψ := ψ) hB hBY hg hP hP'
    (hollowVertex Y ψ g ≫ eqToHom (congrArg (listObj (leg M o X)) hP)) rfl
  have hk := turnList_map hA P₁ P₂ (K₁ := P₁.map κ ++ P₂.map κ) (K₂ := P₂.map κ ++ P₁.map κ)
    List.map_append List.map_append rfl rfl rfl rfl
    (hollowVertex Y ψ g ≫ eqToHom (congrArg (listObj (leg M o X)) hP))
  simp only [Category.assoc, eqToHom_trans] at hk
  rw [← hχ, hk, ← key, Category.assoc, eqToHom_trans]

end Turn

section Digon

variable {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₀] [Finite D₂]
  {K : CombinatorialMapB D V E F} {K₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {K₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {i₀ : D₀ → D} {i₂ : D₂ → D} {L Q : D}
  {sK : Orientation K} {o₀ : Orientation K₀} {o₂ : Orientation K₂} {g gB : F → D}
  {g₀ : F₀ → D₀} {g₂ : F₂ → D₂} {U : F → Option (Center C)} {U₀ : F₀ → Option (Center C)}
  {U₂ : F₂ → Option (Center C)}

open Classical in
/-- The sides `L` and `flip L` read as those of `Q`. -/
def collapseDart (K : CombinatorialMapB D V E F) (L Q x : D) : D :=
  if x = L then Q else if x = K.flip L then K.flip Q else x

omit [Preadditive C] in
/-- Two darts of one sign and one colour have one pairing. -/
theorem legPairing_congr (X : E → C) {d d' : D} (hs : sK.1 d = sK.1 d')
    (hX : X (K.edge d) = X (K.edge d')) :
    ∃ e, legPairing sK X d = eqToHom e ≫ legPairing sK X d' := by
  have key : ∀ (b b' : Bool) (Z Z' : C) (_ : b = b') (_ : Z = Z'),
      ∃ e, signedPairing b Z = eqToHom e ≫ signedPairing b' Z' := by
    rintro b _ Z _ rfl rfl
    exact ⟨rfl, (Category.id_comp _).symm⟩
  obtain ⟨e, he⟩ := key _ _ _ _ hs hX
  have hd : leg K sK X (K.flip d) ⊗ leg K sK X d =
      leg K sK X (K.flip d') ⊗ leg K sK X d' := by
    simp only [leg, sK.2, K.edge_flip_eq, hs, hX]
  exact ⟨hd, by simp only [legPairing, he, eqToHom_trans_assoc]⟩

variable (hc₀ : EraseCompatible K K₀ i₀ (K.flip L) sK o₀ g g₀)
  (hn₀ : U₀ (hc₀.1.faceMap (K.face (K.flip L))) = none)
  (hU₀ : ∀ f, U₀ (hc₀.1.faceMap f) = U f)

omit [Preadditive C] [PivotalCategoryB C] in
/-- The words at the two sides of the parallel edges. -/
theorem leg_collapse (X : E → C) (hs : sK.1 L = sK.1 Q) (hX : X (K.edge L) = X (K.edge Q))
    (x : D) : leg K sK X x = leg K sK X (collapseDart K L Q x) := by
  unfold collapseDart
  split_ifs with e e'
  · simp only [e, leg, hs, hX]
  · simp only [e', leg, sK.2, K.edge_flip_eq, hs, hX]
  · rfl

include hc₀ in
open Classical in
/-- **A string net is one with the coevaluation at the 2-cell.** -/
theorem exists_parallelLift (hΔ : walk K (K.flip L) = [K.flip L, Q]) (hs : sK.1 L = sK.1 Q)
    (X' : E₀ → C) (ψ' : ∀ f, discSource (U₀ f) ⟶ boundaryWord K₀ o₀ g₀ X' f) :
    ∃ (X : E → C) (ψ : ∀ f, discSource (U f) ⟶ boundaryWord K sK g X f)
      (φ : 𝟙_ C ⟶ leg K sK X (K.flip Q) ⊗ leg K sK X Q),
      X (K.edge L) = X (K.edge Q) ∧
      contractLeg (eqToHom (by rw [K.flip_flip]) ≫ legPairing sK X (K.flip Q)) φ = 𝟙 _ ∧
      contractLeg (legPairing sK X Q) (turnEquiv _ _ φ) = 𝟙 _ ∧
      (∀ p : boundaryWord K sK g X (K.face (K.flip L)) = listObj (leg K sK X) [K.flip Q, Q],
        hollowVertex U ψ (K.face (K.flip L)) ≫ eqToHom p =
          φ ≫ leg K sK X (K.flip Q) ◁ (ρ_ _).inv) ∧
      (⟨fun e => X (hc₀.1.edgeMap e), extendedEraseVertex hc₀ hn₀ (fun b e => signed b (X e))
        (legPairing sK X (K.flip L)) fun f => eqToHom (congrArg discSource (hU₀ f)) ≫ ψ f⟩ :
          ExtendedGraph C K₀ o₀ g₀ U₀) = ⟨X', ψ'⟩ := by
  obtain ⟨hstep, -, -, -, -⟩ := steps_digon hΔ
  obtain ⟨zQ, hzQ⟩ : ∃ z, i₀ z = Q :=
    ⟨g₀ (hc₀.1.faceMap (K.face (K.flip L))), hc₀.new_faceMap.trans hstep⟩
  obtain ⟨X, rfl, hXL⟩ := hc₀.exists_extend X' (X' (K₀.edge zQ))
  have hX : X (K.edge L) = X (K.edge Q) := by
    rw [← K.edge_flip_eq L, hXL]
    simp only [hc₀.1.edgeMap_edge, hzQ]
  have hflip : sK.1 (K.flip L) = sK.1 (K.flip Q) := by rw [sK.2, sK.2, hs]
  have hA : leg K sK X (K.flip Q) = signed (sK.1 (K.flip L)) (X (K.edge (K.flip L))) := by
    simp only [leg, hflip, K.edge_flip_eq, hX]
  have hA' : leg K sK X Q = signed (!sK.1 (K.flip L)) (X (K.edge (K.flip L))) := by
    simp only [leg, sK.2, K.edge_flip_eq, hX, hs, Bool.not_not]
  have key : ∀ (b b' : Bool) (Z Z' : C) (_ : b = b') (_ : Z = Z'),
      ∃ e, signedPairing b Z = eqToHom e ≫ signedPairing b' Z' := by
    rintro b _ Z _ rfl rfl
    exact ⟨rfl, (Category.id_comp _).symm⟩
  obtain ⟨e₁, he₁⟩ := key (sK.1 (K.flip Q)) (sK.1 (K.flip L)) (X (K.edge (K.flip Q)))
    (X (K.edge (K.flip L))) hflip.symm (by rw [K.edge_flip_eq, K.edge_flip_eq, hX])
  obtain ⟨e₂, he₂⟩ := key (sK.1 Q) (!sK.1 (K.flip L)) (X (K.edge Q)) (X (K.edge (K.flip L)))
    (by rw [sK.2, Bool.not_not, hs]) (by rw [K.edge_flip_eq, hX])
  obtain ⟨φ, hφ, hφ'⟩ := exists_parallelCap (sK.1 (K.flip L)) (X (K.edge (K.flip L))) hA hA'
    (p := eqToHom (by rw [K.flip_flip]) ≫ legPairing sK X (K.flip Q))
    (p' := legPairing sK X Q)
    (by simp only [legPairing, he₁, eqToHom_trans_assoc])
    (by simp only [legPairing, he₂, eqToHom_trans_assoc])
  have ht : (walk K (K.flip L)).tail = [Q] := by rw [hΔ]; rfl
  have hT : leg K sK X Q ⊗ 𝟙_ C = listObj (leg K sK X) (walk K (K.flip L)).tail := by
    rw [ht]
  set c : 𝟙_ C ⟶ signed (sK.1 (K.flip L)) (X (K.edge (K.flip L))) ⊗
      listObj (leg K sK X) (walk K (K.flip L)).tail :=
    (φ ≫ eqToHom (congrArg₂ (· ⊗ ·) hA rfl)) ≫ _ ◁ ((ρ_ _).inv ≫ eqToHom hT) with hc
  set m : listObj (leg K sK X) (walk K (K.flip L)).tail ⟶
      signed (!sK.1 (K.flip L)) (X (K.edge (K.flip L))) :=
    eqToHom hT.symm ≫ (ρ_ _).hom ≫ eqToHom hA' with hm
  have hmc : m ≫ contractLeg (signedPairing (sK.1 (K.flip L)) (X (K.edge (K.flip L)))) c =
      𝟙 _ := by
    have k : ∀ {A A₁ A' B : C} (hA : A = A₁) (hB : A' = B) (p : A' ⊗ A ⟶ 𝟙_ C)
        (q : B ⊗ A₁ ⟶ 𝟙_ C) (r : A' ⊗ A = B ⊗ A₁) (_ : p = eqToHom r ≫ q)
        (φ : 𝟙_ C ⟶ A ⊗ A') (_ : contractLeg p φ = 𝟙 A'),
        contractLeg q (φ ≫ eqToHom (congrArg₂ (· ⊗ ·) hA rfl)) = eqToHom hB.symm := by
      intro A A₁ A' B hA hB p q r hp φ h
      subst hA hB hp
      simpa using h
    rw [hm, hc, contractLeg_comp_whiskerLeft, k hA hA' _ _ _
      (show eqToHom _ ≫ legPairing sK X (K.flip Q) = eqToHom (congrArg₂ (· ⊗ ·) hA' hA) ≫ _ by
        simp only [legPairing, he₁, eqToHom_trans_assoc]) φ hφ]
    simp
  refine ⟨X, fun f => eqToHom (congrArg discSource (hU₀ f)).symm ≫
    extendedAddVertex hc₀ hn₀ (fun b e => signed b (X e)) c m ψ' f, φ, hX, hφ, hφ', fun p => ?_,
    ?_⟩
  · rw [hollowVertex_of_eq _ ((hU₀ _).symm.trans hn₀)]
    simp only [extendedAddVertex, true_or, dite_true, addVertex, hc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc]
    have k : ∀ {A A₁ A' T Z : C} (hA : A = A₁) (hT : A' ⊗ 𝟙_ C = T) (q : A₁ ⊗ T = Z)
        (p : Z = A ⊗ (A' ⊗ 𝟙_ C)) (φ : 𝟙_ C ⟶ A ⊗ A'),
        φ ≫ eqToHom (congrArg₂ (· ⊗ ·) hA rfl) ≫ A₁ ◁ ((ρ_ A').inv ≫ eqToHom hT) ≫ eqToHom q ≫
          eqToHom p = φ ≫ A ◁ (ρ_ A').inv := by
      intro A A₁ A' T Z hA hT q p φ
      subst hA hT q
      simp
    exact k hA hT _ p φ
  · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact extendedEraseEdgeGraph_addVertex hc₀ hn₀ X c m hmc ψ'

variable (hc₂ : EraseCompatible K K₂ i₂ Q sK o₂ gB g₂)
  (hn₂ : U₂ (hc₂.1.faceMap (K.face Q)) = none) (hU₂ : ∀ f, U₂ (hc₂.1.faceMap f) = U f)
  (hgB : ∀ f, K.face (g f) = K.face (gB f)) (hgY : ∀ f, U f ≠ none → g f = gB f)
  (R : CellRelabel K₀ K₂)
  (h' : ∀ f, K₂.face (g₂ f) = K₂.face (R.dart (g₀ (R.face.symm f))))
  (hY' : ∀ f, U₂ f ≠ none → g₂ f = R.dart (g₀ (R.face.symm f)))
  (hZ : ∀ f, U₀ f = U₂ (R.face f)) (ho : ∀ z, o₀.1 z = o₂.1 (R.dart z))

include hn₀ in
open Classical in
/-- The vertices of the two erasures agree. -/
theorem vertices_digon (hΔ : walk K (K.flip L) = [K.flip L, Q]) (hs : sK.1 L = sK.1 Q)
    (hface : K.face (K.flip Q) = K.face L)
    (hoff : ∀ f, f ≠ K.face Q → f ≠ K.face (K.flip Q) → g f = gB f)
    (hR : ∀ z, i₂ (R.dart z) =
      if i₀ z = Q then L else if i₀ z = K.flip Q then K.flip L else i₀ z)
    (hb : ∀ f, R.dart (g₀ f) = R.dart (g₀ (R.face.symm (R.face f)))) (X : E → C)
    (hX : X (K.edge L) = X (K.edge Q)) (ψ : ∀ f, discSource (U f) ⟶ boundaryWord K sK g X f)
    (φ : 𝟙_ C ⟶ leg K sK X (K.flip Q) ⊗ leg K sK X Q)
    (hφ : contractLeg (eqToHom (by rw [K.flip_flip]) ≫ legPairing sK X (K.flip Q)) φ = 𝟙 _)
    (hφ' : contractLeg (legPairing sK X Q) (turnEquiv _ _ φ) = 𝟙 _)
    (hψ : ∀ p : boundaryWord K sK g X (K.face (K.flip L)) = listObj (leg K sK X) [K.flip Q, Q],
      hollowVertex U ψ (K.face (K.flip L)) ≫ eqToHom p = φ ≫ leg K sK X (K.flip Q) ◁ (ρ_ _).inv)
    (f' : F₂) (e : boundaryWord K₂ o₂ (fun f => R.dart (g₀ (R.face.symm f)))
        (fun e => X (hc₂.1.edgeMap e)) f' =
      boundaryWord K₂ o₂ (fun f => R.dart (g₀ (R.face.symm f)))
        (fun e => X (hc₀.1.edgeMap (R.edge.symm e))) f') :
    discTurn K₂ (leg K₂ o₂ fun e => X (hc₂.1.edgeMap e)) (h' f') (U₂ f') (hY' f')
        (extendedEraseVertex hc₂ hn₂ (fun b e => signed b (X e)) (legPairing sK X Q)
          (fun f => eqToHom (congrArg discSource (hU₂ f)) ≫
            discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f)) f') ≫ eqToHom e =
      relabelVertices R hZ ho (base := g₀) (base' := fun f => R.dart (g₀ (R.face.symm f))) hb
        (fun e => X (hc₀.1.edgeMap e))
        (extendedEraseVertex hc₀ hn₀ (fun b e => signed b (X e)) (legPairing sK X (K.flip L))
          fun f => eqToHom (congrArg discSource (hU₀ f)) ≫ ψ f) f' := by
  obtain ⟨hfm, -, -, hold⟩ := cells_digon hc₀ hc₂ hΔ hs hface hU₀ hU₂ hoff R hR
  obtain ⟨hstep, hstep', hwQ, -, -⟩ := steps_digon hΔ
  have hQ : K.face Q = K.face (K.flip L) := (mem_walk_iff K _ _).1 (by rw [hΔ]; simp)
  by_cases hf' : f' = hc₂.1.faceMap (K.face Q)
  · subst hf'
    have hsymm : R.face.symm (hc₂.1.faceMap (K.face Q)) =
        hc₀.1.faceMap (K.face (K.flip L)) := R.face.injective (by
      rw [Equiv.apply_symm_apply, hfm]
      exact congrArg hc₂.1.faceMap hQ)
    have hA := leg_collapse (sK := sK) X hs hX
    have hQL : Q ≠ L := fun e => hc₀.1.face_ne (by rw [K.flip_flip, ← hQ, e])
    have hQL' : Q ≠ K.flip L := fun e => by
      have := nodup_walk K (K.flip L)
      simp [hΔ, e] at this
    have hcQ : collapseDart K L Q Q = Q := by simp [collapseDart, hQL, hQL']
    have hcQ' : collapseDart K L Q (K.flip Q) = K.flip Q := by
      rw [collapseDart, if_neg fun e => hQL' (by rw [← e, K.flip_flip]),
        if_neg fun e => hQL (K.flip.injective e)]
    have hcL : collapseDart K L Q L = Q := if_pos rfl
    have hcL' : collapseDart K L Q (K.flip L) = K.flip Q := by
      rw [collapseDart, if_neg (K.flip_ne L), if_pos rfl]
    -- the walk on the other side
    have hmem : K.flip Q ∈ walk K L := (mem_walk_iff K _ _).2 hface
    obtain ⟨T, hT⟩ : ∃ T, walk K L = L :: T :=
      ⟨_, CombinatorialMapB.iterate_eq_cons_tail _ _ (walk_period_pos K L)⟩
    rw [hT, List.mem_cons] at hmem
    obtain ⟨A, B, rfl⟩ := List.append_of_mem
      (hmem.resolve_left fun e => hQL' (by rw [← e, K.flip_flip]))
    have hwf : walk K (K.flip Q) = K.flip Q :: B ++ L :: A :=
      walk_of_eq_append (L₁ := L :: A) hT
    have hkeep : ∀ W : List D, W ⊆ A ++ B → W.map (collapseDart K L Q) = W := fun W hW =>
      (List.map_congr_left fun x hx => by
        have hx' : x ∈ A ++ K.flip Q :: B := by
          have := hW hx
          simp only [List.mem_append, List.mem_cons] at this ⊢
          tauto
        have hf : K.face x = K.face L := (mem_walk_iff K _ _).1 (by
          rw [hT]; exact List.mem_cons_of_mem _ hx')
        have hne : x ≠ L := fun e => by
          have := nodup_walk K L
          rw [hT, List.nodup_cons] at this
          exact this.1 (e ▸ hx')
        have hne' : x ≠ K.flip L := fun e => hc₀.1.face_ne (by
          rw [K.flip_flip, ← e, hf])
        rw [collapseDart, if_neg hne, if_neg hne', id]).trans (List.map_id W)
    have hkA := hkeep A (List.subset_append_left _ _)
    have hkB := hkeep B (List.subset_append_right _ _)
    have hgΔ : g (K.face (K.flip L)) = K.flip L := hc₀.2.2.1
    have hgR : g (K.face L) = L := by simpa only [K.flip_flip] using hc₀.2.2.2.1
    have hU : U (K.face (K.flip L)) = none := (hU₀ _).symm.trans hn₀
    have hUR : U (K.face L) = none := (hU₀ _).symm.trans <|
      ((congrArg (fun d => U₀ (hc₀.1.faceMap (K.face d))) (K.flip_flip L).symm).trans
        (congrArg U₀ hc₀.faceMap_face_flip)).trans hn₀
    -- the first erasure
    obtain ⟨q₀, hq₀⟩ := extendedEraseVertex_eq_contract_map hc₀ hn₀ hU₀ ψ
      (f' := hc₀.1.faceMap (K.face (K.flip L))) hc₀.new_faceMap hA (u := K.flip Q) (w := Q)
      (K₁ := [Q]) (K₂ := A ++ K.flip Q :: B) hcL' (by rw [K.flip_flip, hcL])
      (by rw [hΔ]; simp [hcQ]) (by rw [K.flip_flip, hT]; simp [hkA, hkB, hcQ'])
      (ev := eqToHom (by rw [K.flip_flip]) ≫ legPairing sK X (K.flip Q))
      (by
        obtain ⟨e, he⟩ := legPairing_congr (sK := sK) X (d := K.flip L) (d' := K.flip Q)
          (by rw [sK.2, sK.2, hs]) (by rw [K.edge_flip_eq, K.edge_flip_eq, hX])
        rw [he, eqToHom_trans_assoc])
      (p₁ := listObj_eq_of_map hA (by rw [hgΔ, hΔ]; simp [hcL', hcQ])) (hψ _)
      (p₂ := (congrArg (boundaryWord K sK g X) (congrArg K.face (K.flip_flip L))).trans
        (listObj_eq_of_map hA (by rw [hgR, hT]; simp [hcL, hcQ', hkA, hkB]))) rfl
    set χ := hollowVertex U ψ (K.face (K.flip (K.flip L))) ≫ eqToHom _
    have hq₀ := hq₀.trans (contract_straight (leg K sK X) (A ++ K.flip Q :: B) hφ χ)
    -- the second erasure
    have hBΔ := hollowVertex_discTurn_map hgB hgY ψ hU hA (P₁ := [K.flip L]) (P₂ := [Q])
      (by rw [hgΔ, hΔ]; rfl)
      (by rw [← hQ, hc₂.2.2.1, hwQ]; rfl) (L₁ := [K.flip Q]) (L₂ := [Q]) (by simp [hcL'])
      (by simp [hcQ]) _ (hψ (listObj_eq_of_map hA (by rw [hgΔ, hΔ]; simp [hcL', hcQ])))
      (p' := listObj_eq_of_map hA (by rw [← hQ, hc₂.2.2.1, hwQ]; simp [hcQ, hcL']))
    rw [turnList_two] at hBΔ
    have hBR := hollowVertex_discTurn_map hgB hgY ψ hUR hA (P₁ := L :: A) (P₂ := K.flip Q :: B)
      (by rw [hgR, hT]; rfl) (by rw [← hface, hc₂.2.2.2.1, hwf])
      (L₁ := Q :: A) (L₂ := K.flip Q :: B) (by simp [hcL, hkA]) (by simp [hcQ', hkB]) χ
      (p := listObj_eq_of_map hA (by rw [hgR, hT]; simp [hcL, hcQ', hkA, hkB]))
      (by
        have key : ∀ (a b : F) (_ : a = b) {T : C} (q : _ = T) (q' : _ = T),
            hollowVertex U ψ a ≫ eqToHom q = hollowVertex U ψ b ≫ eqToHom q' := by
          rintro a _ rfl T q q'
          rfl
        exact key _ _ (congrArg K.face (K.flip_flip L).symm) _ _)
      (p' := listObj_eq_of_map hA (by
        rw [← hface, hc₂.2.2.2.1, hwf]; simp [hcL, hcQ', hkA, hkB]))
    obtain ⟨q₂, hq₂⟩ := extendedEraseVertex_eq_contract_map hc₂ hn₂ hU₂
      (fun f => discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f))
      (f' := hc₂.1.faceMap (K.face Q)) hc₂.new_faceMap hA (u := Q) (w := K.flip Q)
      (K₁ := [K.flip Q]) (K₂ := B ++ Q :: A) hcQ hcQ'
      (by rw [hwQ]; simp [hcL']) (by rw [hwf]; simp [hkA, hkB, hcL])
      (ev := legPairing sK X Q) (by rw [eqToHom_refl, Category.id_comp])
      (p₁ := listObj_eq_of_map hA (by rw [hc₂.2.2.1, hwQ]; simp [hcQ, hcL']))
      (φ₁ := turnEquiv _ _ φ ≫ _ ◁ (ρ_ _).inv)
      (by
        refine Eq.trans ?_ hBΔ
        have key : ∀ (a b : F) (_ : a = b) {T : C} (q : _ = T) (q' : _ = T),
            hollowVertex U (fun f => discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f)) a ≫
                eqToHom q =
              hollowVertex U (fun f => discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f)) b ≫
                eqToHom q' := by
          rintro a _ rfl T q q'
          rfl
        exact key _ _ hQ _ _)
      (p₂ := listObj_eq_of_map hA (by rw [hc₂.2.2.2.1, hwf]; simp [hcL, hcQ', hkA, hkB]))
      (φ₂ := turnList (leg K sK X) (Q :: A) (K.flip Q :: B) rfl rfl χ)
      (by
        refine Eq.trans ?_ hBR
        have key : ∀ (a b : F) (_ : a = b) {T : C} (q : _ = T) (q' : _ = T),
            hollowVertex U (fun f => discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f)) a ≫
                eqToHom q =
              hollowVertex U (fun f => discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f)) b ≫
                eqToHom q' := by
          rintro a _ rfl T q q'
          rfl
        exact key _ _ hface _ _)
    have hq₂ := hq₂.trans (contract_straight (leg K sK X) (B ++ Q :: A) hφ' _)
    -- back to the side of `L`
    have hA₂ : ∀ z, leg K₂ o₂ (fun e => X (hc₂.1.edgeMap e)) z =
        leg K sK X (collapseDart K L Q (i₂ z)) := fun z =>
      (hc₂.obj_eq (fun b e => signed b (X e)) z).trans (hA _)
    have hw₂ : (walk K₂ (g₂ (hc₂.1.faceMap (K.face Q)))).map (collapseDart K L Q ∘ i₂) =
        (K.flip Q :: B) ++ (Q :: A) := by
      rw [← List.map_map, hc₂.map_walk_new _ hc₂.new_faceMap, hwQ, hwf]
      simp [hcL', hcL, hkA, hkB]
    obtain ⟨P₁, P₂, hP, hP₁, hP₂⟩ := List.map_eq_append_iff.1 hw₂
    obtain ⟨z, P₂, rfl, hz, hP₂'⟩ := List.map_eq_cons_iff.1 hP₂
    have hzL : z = R.dart (g₀ (R.face.symm (hc₂.1.faceMap (K.face Q)))) := hc₂.1.injective (by
      rw [hR, hsymm, hc₀.new_faceMap, hstep, if_pos rfl]
      have h₁ := hc₂.1.ne_left z
      simp only [Function.comp_apply, collapseDart] at hz
      split_ifs at hz with e e'
      exacts [e, absurd hz (K.flip_ne Q), absurd hz h₁])
    have hw₂' : (walk K₂ (R.dart (g₀ (R.face.symm (hc₂.1.faceMap (K.face Q)))))).map
        (collapseDart K L Q ∘ i₂) = (Q :: A) ++ (K.flip Q :: B) := by
      rw [← hzL, walk_of_eq_append hP]
      simp only [List.map_cons, List.map_append, hz, hP₂', hP₁]
    have hT₂ := hollowVertex_discTurn_map h' hY'
      (extendedEraseVertex hc₂ hn₂ (fun b e => signed b (X e)) (legPairing sK X Q)
        (fun f => eqToHom (congrArg discSource (hU₂ f)) ≫
          discTurn K (leg K sK X) (hgB f) (U f) (hgY f) (ψ f))) hn₂ hA₂
      hP (by rw [← hzL]; exact walk_of_eq_append hP) hP₁ hP₂ _ hq₂
      (p' := listObj_eq_of_map hA₂ hw₂')
    rw [turnList_turnList] at hT₂
    have hr : discSource (U₂ (hc₂.1.faceMap (K.face Q))) = 𝟙_ C := discSource_eq_unit hn₂
    rw [hollowVertex_of_eq _ hn₂] at hT₂
    rw [hollowVertex_of_eq _ hn₀] at hq₀
    rw [← cancel_epi (eqToHom hr.symm), ← cancel_mono (eqToHom (e.symm.trans
      (listObj_eq_of_map hA₂ hw₂')))]
    simp only [relabelVertices, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hT₂ hq₀ ⊢
    refine hT₂.trans (hq₀.symm.trans ?_)
    have key : ∀ (a b : F₀) (_ : a = b) {S T : C} (r : S = discSource (U₀ a))
        (r' : S = discSource (U₀ b)) (q : _ = T) (q' : _ = T)
        (V : ∀ f, discSource (U₀ f) ⟶ boundaryWord K₀ o₀ g₀ (fun e => X (hc₀.1.edgeMap e)) f),
        eqToHom r ≫ V a ≫ eqToHom q = eqToHom r' ≫ V b ≫ eqToHom q' := by
      rintro a _ rfl S T r r' q q' V
      rfl
    exact key _ _ hsymm.symm _ _ _ _ _
  · have hne : ¬ i₂ (g₂ f') = (K.rot⁻¹ * K.flip) Q := fun e => hf' (hc₂.eq_faceMap_of_new f' e)
    have hne₂ := not_or.1 ((hc₂.new_iff f').not.2 hne)
    have hf₀ : R.face.symm f' = hc₀.1.faceMap (K.face (i₂ (g₂ f'))) := R.face.injective (by
      rw [Equiv.apply_symm_apply, hfm, hc₂.faceMap_face_base'])
    have hne₀ : K.face (i₂ (g₂ f')) ≠ K.face (K.flip L) ∧
        K.face (i₂ (g₂ f')) ≠ K.face (K.flip (K.flip L)) := by
      rw [K.flip_flip, ← hQ, ← hface]
      exact hne₂
    have hx : ¬ i₀ (g₀ (R.face.symm f')) = (K.rot⁻¹ * K.flip) (K.flip L) := by
      rw [hf₀]; exact hc₀.not_new_faceMap _ hne₀.1 hne₀.2
    have hface₀ : K.face (i₀ (g₀ (R.face.symm f'))) = K.face (i₂ (g₂ f')) := by
      rw [hf₀, hc₀.face_base'_faceMap _ hne₀.1 hne₀.2]
    simp only [relabelVertices, extendedEraseVertex, dif_neg hne, dif_neg hx,
      discTurn_of_side_eq _ (hold f' hf'), discTurn_of_side_eq _ (hoff _ hne₂.1 hne₂.2),
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have key : ∀ (a b : F) (_ : a = b) {S T : C} (r : S = discSource (U a))
        (r' : S = discSource (U b)) (q : _ = T) (q' : _ = T),
        eqToHom r ≫ ψ a ≫ eqToHom q = eqToHom r' ≫ ψ b ≫ eqToHom q' := by
      rintro a _ rfl S T r r' q q'
      rfl
    exact key _ _ hface₀.symm _ _ _ _

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

include hn₀ in
open Classical in
/-- **The two erasures of a 2-cell with two sides agree.** -/
theorem rebase_erase_eq_relabelNet_of_digon (hΔ : walk K (K.flip L) = [K.flip L, Q])
    (hs : sK.1 L = sK.1 Q) (hface : K.face (K.flip Q) = K.face L)
    (hoff : ∀ f, f ≠ K.face Q → f ≠ K.face (K.flip Q) → g f = gB f)
    (hR : ∀ z, i₂ (R.dart z) =
      if i₀ z = Q then L else if i₀ z = K.flip Q then K.flip L else i₀ z)
    (hb : ∀ f, R.dart (g₀ f) = R.dart (g₀ (R.face.symm (R.face f))))
    (x : extendedSpace k C K sK g U) :
    extendedRebase k o₂ h' hY' (extendedEraseEdgeNet k hc₂ hn₂
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₂ f)))
          (extendedRebase k sK hgB hgY x))) =
      relabelNet R hZ ho (base := g₀) (base' := fun f => R.dart (g₀ (R.face.symm f))) hb k
        (extendedEraseEdgeNet k hc₀ hn₀
          (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₀ f))) x)) := by
  have hpre : ∀ (W : F → Option (Center C)) (h : ∀ f, W f = U f),
      Function.Bijective (extendedPrecomp (k := k) (M := K) (o := sK) (base := g) (Y := U)
        (Y' := W) fun f => eqToHom (congrArg discSource (h f))) := by
    intro W h
    obtain rfl : W = U := funext h
    simp only [eqToHom_refl, extendedPrecomp_id]
    exact Function.bijective_id
  let G := LinearEquiv.ofBijective (extendedEraseEdgeNet k hc₀ hn₀ ∘ₗ
    extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₀ f))))
      ((bijective_extendedEraseEdgeNet k hc₀ hn₀).comp (hpre _ hU₀))
  suffices key : (extendedRebase k o₂ h' hY').toLinearMap ∘ₗ extendedEraseEdgeNet k hc₂ hn₂ ∘ₗ
      extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₂ f))) ∘ₗ
        (extendedRebase k sK hgB hgY).toLinearMap ∘ₗ G.symm.toLinearMap =
      relabelNet R hZ ho (base := g₀) (base' := fun f => R.dart (g₀ (R.face.symm f))) hb k by
    have h := LinearMap.congr_fun key (G x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h
  refine extendedHom_ext fun X' ψ' => ?_
  obtain ⟨X, ψ, φ, hX, hφ, hφ', hψ, heq⟩ := exists_parallelLift hc₀ hn₀ hU₀ hΔ hs X' ψ'
  obtain ⟨rfl, hψ'⟩ := heq_of_extendedGraph_eq heq
  obtain rfl := funext fun f => eq_of_heq (hψ' f)
  have hG : G.symm (extendedMk k K₀ o₀ g₀ U₀ (fun e => X (hc₀.1.edgeMap e))
      (extendedEraseVertex hc₀ hn₀ (fun b e => signed b (X e)) (legPairing sK X (K.flip L))
        fun f => eqToHom (congrArg discSource (hU₀ f)) ≫ ψ f)) = extendedMk k K sK g U X ψ :=
    G.symm_apply_eq.2 (by
      simp only [G, LinearEquiv.ofBijective_apply, LinearMap.comp_apply, extendedPrecomp_mk,
        extendedEraseEdgeNet_mk])
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, extendedRebase_mk, extendedPrecomp_mk,
    extendedEraseEdgeNet_mk, relabelNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun e => ?_) _ _ fun f' e => ?_
  · obtain ⟨y, rfl⟩ := R.edge.surjective e
    obtain ⟨z, rfl⟩ := K₀.edge_surjective y
    rw [Equiv.symm_apply_apply, R.map_edge, hc₂.1.edgeMap_edge, hR, hc₀.1.edgeMap_edge]
    split_ifs with e e'
    · rw [e, hX]
    · rw [e', K.edge_flip_eq, K.edge_flip_eq, hX]
    · rfl
  · exact vertices_digon hc₀ hn₀ hU₀ hc₂ hn₂ hU₂ hgB hgY R h' hY' hZ ho hΔ hs hface hoff hR hb
      X hX ψ φ hφ hφ' hψ f' e

end Digon

end ShortProofs.TuraevViroExtended
