/-
The evaluation of a coloured graph with a tube between the trees of two spheres.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeMerge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeValue

/-!
# A coloured graph with a tube between two trees

Merging along the loop of the first tree and then along the loop of the leaf of the second one
leaves a tree sphere, and the evaluation of a graph is the value of the second tree with the mate
at the tube at its leaf.

## Main results

* `evalGraph_tube`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {ι' : D'' → D'} {d : D} {d' : D'}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''} {base : F → D}
  {base' baseB : F' → D'} {base'' base₂ : F'' → D''} {Y : F → Option (Center C)}
  {Y' : F' → Option (Center C)} {Y'' : F'' → Option (Center C)} {X : E → C}
  {em : E' → E} {em' : E'' → E'} {g : F'} {g' : F''} {TP TQ : TreeShape} {σ₂ : D → D} {iQ : D}
  {a a' K K' : D} {WP : List D} {H₁ H₂ : List D'}

open Classical in
/-- **The evaluation of a graph with a tube between two trees.** -/
theorem evalGraph_tube (hM : HasMergedCell M M' ι o o' base base' em g (WP ++ [K, a', K']))
    (hg : Y' g = none) (hY : ∀ f, f ≠ g → Y (M.face (ι (base' f))) = Y' f)
    (hB : ∀ f, M'.face (base' f) = M'.face (baseB f))
    (hBY : ∀ f, Y' f ≠ none → base' f = baseB f)
    (hM' : HasMergedCell M' M'' ι' o' o'' baseB base'' em' g' (H₁ ++ H₂)) (hg' : Y'' g' = none)
    (hY' : ∀ f, f ≠ g' → Y' (M'.face (ι' (base'' f))) = Y'' f)
    (hnew : M'.face d' = g) (hold : M'.face (M'.flip d') ≠ g)
    (hd' : baseB (M'.face d') = d') (hf' : baseB (M'.face (M'.flip d')) = M'.flip d')
    (hoff : baseB (M'.face (M'.flip d')) = base' (M'.face (M'.flip d')))
    (hwd' : walk M' d' = d' :: H₁) (hwf' : walk M' (M'.flip d') = M'.flip d' :: H₂)
    (hold' : ∀ f, f ≠ g' → M'.face (ι' (base'' f)) ≠ g)
    (hb : ∀ f, M''.face (base'' f) = M''.face (base₂ f))
    (hbY : ∀ f, Y'' f ≠ none → base'' f = base₂ f)
    (h : IsTreeSphere M'' base₂ Y'' g' (TQ.graft σ₂ a TP iQ))
    (σ : D → D) (hσ : ∀ x, σ (ι (ι' x)) = ι (ι' ((M''.rot⁻¹ * M''.flip) x)))
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f)
    (ha : ι d' = a') (ha' : ι (M'.flip d') = a)
    (hWP : WP = List.iterate σ (σ K') (TP.len 0))
    (hlast : TP.last σ (σ K') = K) (hKY : ∀ y ∈ WP ++ [K, a', K'], Y (M.face y) = none)
    {P₁ P₂ : List D} (hQ : walk M a = a :: (P₂ ++ P₁))
    (hQn : Y (M.face a) = none)
    (hw : List.iterate σ₂ iQ (TQ.len 0) = P₁ ++ a :: P₂) (ha₁ : a ∉ P₁) (ha₂ : a ∉ P₂)
    (hi : ι (ι' (base₂ g')) = if iQ = a then K' else iQ) (fl : D → D)
    (hm : TQ.OffEdges σ₂ a iQ) (hp : TQ.Paired σ₂ fl iQ)
    (h₀ : ∀ y, y ≠ a → σ y = if σ₂ y = a then K' else σ₂ y)
    (h₁ : σ K = if σ₂ a = a then K' else σ₂ a)
    {z' : D → Center C}
    (hz₀ : z' a = TP.block σ (fun i => treeColour (Y (M.face (M.flip i)))) (σ K'))
    (hz : ∀ y, y ≠ a → z' y = treeColour (Y (M.face (M.flip y))))
    (v' : ∀ y, leg M o X y ⟶ (z' y).1)
    (hv : ∀ y ∈ TQ.leaves σ₂ iQ, ∀ hy : y ≠ a,
      v' y = leafMate M o base Y X ψ y ≫ eqToHom (congrArg (·.1) (hz y hy).symm))
    {z₂ : Center C} {z₁ Xκ : C} (π : z₂.1 ⊗ z₁ ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ z₁ ⊗ leg M o X (M.flip d)) (vg : 𝟙_ C ⟶ z₂.1 ⊗ leg M o X a')
    (hK : leg M o X K = Xκ) (hK' : leg M o X K' = (Xκᘁ : C))
    (heK : pairTo o X K' K = eqToHom (by rw [hK, hK']) ≫ ε_ Xκ (Xκᘁ : C))
    (φ₁ : 𝟙_ C ⟶ leg M o X d ⊗ listObj (leg M o X) WP)
    (hva : v' a = tubeMate Xκ (pairTo o X a a') vg (contractLeg π (φ₁ ≫
        (contractLeg (pairTo o X d (M.flip d)) (turnEquiv z₁ _ u) ⊗ₘ
          ((castIso _ hWP).hom ≫ TP.value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 (σ K') (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)))) ≫
      eqToHom (congrArg (·.1) hz₀.symm))
    {φ : 𝟙_ C ⟶ listObj (leg M o X) (P₁ ++ a :: P₂)} {p₃ : boundaryWord M o base X (M.face a) = _}
    (hφ : hollowVertex Y ψ (M.face a) ≫ eqToHom p₃ =
      turnList (leg M o X) P₁ (a :: P₂) rfl rfl φ) :
    let χ : 𝟙_ C ⟶ listObj (leg M o X) (WP ++ [K, a', K']) :=
      (crossCup (z₂.2.β Xκ).inv (contractLeg π u) (η_ Xκ (Xκᘁ : C)) vg ≫
        leg M o X (M.flip d) ◁
          (eqToHom hK.symm ⊗ₘ leg M o X a' ◁ (eqToHom hK'.symm ≫ (ρ_ (leg M o X K')).inv))) ≫
        contractLeg (legPairing o X d) φ₁ ▷ listObj (leg M o X) [K, a', K'] ≫
          (appIso (leg M o X) WP [K, a', K']).inv
    ∃ (pT : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face d') =
          listObj (leg M' o' fun e => X (em e)) (d' :: H₁))
      (pQ : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face (M'.flip d')) =
          listObj (leg M' o' fun e => X (em e)) (M'.flip d' :: H₂))
      (hbl : TQ.block σ₂ z' iQ = treeBlock M'' base₂ Y'' g' (TQ.graft σ₂ a TP iQ)),
      evalGraph o'' h (fun e => X (em (em' e)))
          (fun f => discTurn M'' (leg M'' o'' fun e => X (em (em' e))) (hb f) (Y'' f) (hbY f)
            (hM'.vertices hg' hY' (fun e => X (em e))
              ((hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
                  (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
                contractLeg (legPairing o' (fun e => X (em e)) d')
                    (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f)
                      (Y' f) (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ▷
                  listObj (leg M' o' fun e => X (em e)) H₂ ≫
                (appIso (leg M' o' fun e => X (em e)) H₁ H₂).inv)
              (fun c => discTurn M' (leg M' o' fun e => X (em e)) (hB c) (Y' c) (hBY c)
                (hM.vertices hg hY X χ ψ c)) f)) =
        φ ≫ (castIso (leg M o X) hw.symm).hom ≫
          (TQ.value σ₂ z' v' (pairTo o X) 0 iQ (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
            eqToHom (congrArg (·.1) hbl) := by
  intro χ
  have hS : WP ++ [K, a', K'] = (WP ++ [K]) ++ a' :: [K'] := by
    rw [List.append_assoc]
    rfl
  have hl : List.iterate σ (ι (ι' (base₂ g'))) ((TQ.graft σ₂ a TP iQ).len 0) =
      P₁ ++ (([K'] ++ (WP ++ [K])) ++ P₂) := by
    have hW : List.iterate σ K' ((TreeShape.spike TP .nil).len 0) = [K'] ++ (WP ++ [K]) := by
      show K' :: List.iterate σ (σ K') (TP.len 1) = _
      rw [TP.len_eq_add 1, List.iterate_add, TP.iterate_len σ 0, hWP, ← hlast]
      rfl
    have hj : ∀ P : List D, a ∉ P →
        P.flatMap (TreeShape.graftDarts a TP σ fun y => if y = a then K' else y) = P := by
      intro P
      induction P with
      | nil => intro _; rfl
      | cons x P ih =>
        intro hn
        simp only [List.mem_cons, not_or] at hn
        rw [List.flatMap_cons, ih hn.2, TreeShape.graftDarts_of_ne (Ne.symm hn.1),
          if_neg (Ne.symm hn.1)]
        rfl
    rw [hi]
    refine (TreeShape.iterate_graft (j := fun y => if y = a then K' else y)
      (fun y hy => by show σ (if y = a then K' else y) = _; rw [if_neg hy]; exact h₀ y hy)
      (by show σ (TP.last σ (σ (if a = a then K' else a))) = _; rw [if_pos rfl, hlast]; exact h₁)
      TQ 0 0 iQ hm rfl).trans ?_
    rw [hw, List.flatMap_append, List.flatMap_cons, hj _ ha₁, hj _ ha₂,
      TreeShape.graftDarts_self, if_pos rfl, hW]
  -- the two merges
  have hev : legPairing o X d = bentPairing (pairTo o X d (M.flip d)) :=
    legPairing_eq_bentPairing X d
  have hev' : legPairing o' (fun e => X (em e)) d' =
      eqToHom (by rw [← ha, ← ha', hM.leg_eq X d', hM.leg_eq X (M'.flip d')]) ≫
        pairTo o X a a' := by
    subst ha ha'
    rw [← pairTo_flip o' (fun e => X (em e)) d',
      pairTo_map hM.injective hM.flip_apply hM.orientation_eq
        (fun y => congrArg X (hM.edge_eq y))]
  obtain ⟨pT, pQ, hb₀, heval⟩ := evalGraph_mergeTwice hM hg hY hB hBY hM' hg' hY' hb hbY h hold'
    σ hσ ψ hnew hold hd' hf' hoff hwd' hwf' ha ha' hS hQ hQn hKY hl hev' hφ (χ := χ)
  obtain ⟨hbl, hval⟩ := TreeShape.value_tube (A := leg M o X) (z₂ := z₂) (z₁ := z₁) (X := Xκ)
    (leafMate M o base Y X ψ) v' (pairTo o X) fl hlast h₀ h₁ hz₀ hz TQ hi hm hp hv π
    (pairTo o X d (M.flip d)) (pairTo o X a a') u vg hK hK' heK hWP φ₁ hva hw ha₁ ha₂ hl.symm
  refine ⟨pT, pQ, hbl.symm.trans hb₀, heval.trans ?_⟩
  have hρ : ∀ {Z : C} (g : Z ⟶ ((TQ.graft σ₂ a TP iQ).block σ
      (fun i => treeColour (Y (M.face (M.flip i)))) (ι (ι' (base₂ g')))).1),
      g ≫ eqToHom (congrArg (·.1) hb₀) =
        (g ≫ eqToHom (congrArg (·.1) hbl)) ≫ eqToHom (congrArg (·.1) (hbl.symm.trans hb₀)) :=
    fun g => by simp
  rw [hρ, Category.assoc _ (ρ_ _).hom]
  have h' := congrArg (fun m => φ ≫ m ≫ eqToHom (congrArg (·.1) (hbl.symm.trans hb₀))) hval
  simp only [Category.assoc] at h' ⊢
  simp only [χ, hev, Category.assoc]
  exact h'

end ShortProofs.TuraevViroExtended
