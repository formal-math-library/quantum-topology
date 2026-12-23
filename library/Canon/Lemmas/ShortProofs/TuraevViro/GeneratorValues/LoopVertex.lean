/-
The vertices of coloured graphs at a loop cut by a vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BundleVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedCell
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingBases
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorEvaluation
import Canon.Lemmas.StringNet.LabelNatural

/-!
# Vertices at a loop cut by a vertex

The vertices at the two sides of an edge, and what becomes of them when the edge is cut by a
vertex: bundled strands are contracted as two nested strands, and isomorphic colours give the
same contraction.

## Main results

* `contract_bundled`: two bundled vertices contracted are contracted along both strands.
* `turn_pair_map`: a vertex turned and paired, on the darts of another map.
* `extendedMk_mergedVertices_signedMap`: isomorphic colours give the same merged graph.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TreeShape

section Transport

variable {C : Type u} [Category.{v} C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F}

/-- Colours that agree give the same class. -/
theorem extendedMk_congr_colour {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] {o : Orientation M} {base : F → D}
    {Y : F → Option (Center C)} {X X' : E → C} (hX : X = X')
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ' : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X' f}
    (hψ : ∀ f, ψ f ≫ eqToHom (congrArg (fun X => boundaryWord M o base X f) hX) = ψ' f) :
    extendedMk k M o base Y X ψ = extendedMk k M o base Y X' ψ' := by
  subst hX
  refine congrArg _ (funext fun f => ?_)
  rw [← hψ f, eqToHom_refl, Category.comp_id]

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] (A : D → C)

/-- An ordinary or coloured vertex read from the same first side is kept. -/
theorem discTurn_of_eq {a a' : D} (e : a = a') (h : M.face a = M.face a')
    (y : Option (Center C)) (hy : y ≠ none → a = a') (ψ : discSource y ⟶ listObj A (walk M a)) :
    discTurn M A h y hy ψ = ψ ≫ eqToHom (congrArg (fun x => listObj A (walk M x)) e) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  cases y with
  | none => exact turnWalk_self A h ψ
  | some y => exact Category.comp_id _

/-- An ordinary vertex read from other first sides, for names of the two sides and their
words. -/
theorem discTurn_eq_turnList {a a₀ a' a₀' : D} (ha : a = a₀) (ha' : a' = a₀')
    (h : M.face a = M.face a') (y : Option (Center C)) (hy : y = none)
    (hy' : y ≠ none → a = a') (ψ : discSource y ⟶ listObj A (walk M a)) {L₁ L₂ : List D}
    (hw : walk M a₀ = L₁ ++ a₀' :: L₂) {W' : List D} (hW : W' = a₀' :: L₂ ++ L₁)
    (p : listObj A (walk M a') = listObj A W')
    (q : listObj A (walk M a) = listObj A (L₁ ++ a₀' :: L₂)) :
    eqToHom (discSource_eq_unit hy).symm ≫ discTurn M A h y hy' ψ ≫ eqToHom p =
      turnList A L₁ (a₀' :: L₂) rfl hW
        (eqToHom (discSource_eq_unit hy).symm ≫ ψ ≫ eqToHom q) := by
  subst hy ha ha' hW
  have key : ∀ {K K' L : List D} (hK : K = L₁ ++ L) (hK' : K' = L ++ L₁)
      (φ : 𝟙_ C ⟶ listObj A K) (p : listObj A K' = listObj A (L ++ L₁))
      (q : listObj A K = listObj A (L₁ ++ L)),
      turnList A L₁ L hK hK' φ ≫ eqToHom p = turnList A L₁ L rfl rfl (φ ≫ eqToHom q) := by
    intro K K' L hK hK' φ p q
    subst hK hK'
    simp
  refine (Category.id_comp _).trans (Eq.trans ?_
    (congrArg _ (Category.id_comp (ψ ≫ eqToHom q)).symm))
  show turnWalk M A h ψ ≫ eqToHom p = _
  rw [turnWalk_eq_turnList A h hw]
  exact key hw (walk_of_eq_append hw) ψ p q

end Transport

section Bundled

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {v₀ : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι v₀) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))

/-- **Two bundled vertices contracted along the bundled strand** are the two old vertices
contracted along both strands. -/
theorem contract_bundled (X : E → C) {z : D'} {f₁ f₂ : F'} {T₁ T₂ : List D'}
    (hm : isMerged M ι v₀ z = true) (hw₁ : walk M' (base' f₁) = z :: T₁)
    (hw₂ : walk M' (base' f₂) = M'.flip z :: T₂)
    (hT₁ : ∀ y ∈ T₁, isMerged M ι v₀ y = false) (hT₂ : ∀ y ∈ T₂, isMerged M ι v₀ y = false)
    {a b c e : D} (ha : ι z = a) (hb : (M.rot⁻¹ * M.flip) (ι z) = b) (hc : ι (M'.flip z) = c)
    (he : (M.rot⁻¹ * M.flip) (ι (M'.flip z)) = e)
    (φ₁ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (ι (base' f₁))))
    (φ₂ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (ι (base' f₂))))
    (p₁ : boundaryWord M' o' base' (eraseVertexColour M ι v₀ o' X) f₁ =
      listObj (leg M' o' (eraseVertexColour M ι v₀ o' X)) (z :: T₁))
    (p₂ : boundaryWord M' o' base' (eraseVertexColour M ι v₀ o' X) f₂ =
      listObj (leg M' o' (eraseVertexColour M ι v₀ o' X)) (M'.flip z :: T₂))
    (q₁ : boundaryWord M o base X (M.face (ι (base' f₁))) =
      listObj (leg M o X) (a :: b :: T₁.map ι))
    (q₂ : boundaryWord M o base X (M.face (ι (base' f₂))) =
      listObj (leg M o X) (c :: e :: T₂.map ι)) :
    ∃ w, ((φ₂ ≫ (wordIso h ho hbase X f₂).hom) ≫ eqToHom p₂) ≫
        contractLeg (legPairing o' (eraseVertexColour M ι v₀ o' X) z)
            ((φ₁ ≫ (wordIso h ho hbase X f₁).hom) ≫ eqToHom p₁) ▷
          listObj (leg M' o' (eraseVertexColour M ι v₀ o' X)) T₂ ≫
            (appIso (leg M' o' (eraseVertexColour M ι v₀ o' X)) T₁ T₂).inv =
      (nestContract (pairTo o X c b) (pairTo o X e a) (φ₁ ≫ eqToHom q₁) (φ₂ ≫ eqToHom q₂) ≫
        (appIso (leg M o X) (T₁.map ι) (T₂.map ι)).inv) ≫ eqToHom w := by
  subst ha hb hc he
  have hmf := (isMerged_flip h z).trans hm
  obtain ⟨e₁, e₁', hv₁⟩ := exists_wordIso_merged h ho hbase X hm hw₁ hT₁
  obtain ⟨e₂, e₂', hv₂⟩ := exists_wordIso_merged h ho hbase X hmf hw₂ hT₂
  have hlist : ∀ T : List D', (∀ y ∈ T, isMerged M ι v₀ y = false) →
      (T.map ι).map (leg M o X) = T.map (leg M' o' (eraseVertexColour M ι v₀ o' X)) := by
    intro T hT
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    show leg M o X (ι y) = _
    rw [leg, leg, ← ho, eraseVertexColour_edge_of_isMerged_eq_false h X (hT y hy)]
  have happ : (T₁.map ι ++ T₂.map ι).map (leg M o X) =
      (T₁ ++ T₂).map (leg M' o' (eraseVertexColour M ι v₀ o' X)) := by
    rw [List.map_append, List.map_append, hlist T₁ hT₁, hlist T₂ hT₂]
  refine ⟨listObj_eq_of_map_eq happ, ?_⟩
  have hcast : ∀ {W W' : List D'} (hW : W = W') (p : listObj _ W = listObj _ W'),
      eqToHom p = (castIso (leg M' o' (eraseVertexColour M ι v₀ o' X)) hW).hom :=
    fun _ _ => rfl
  rw [Category.assoc φ₁, Category.assoc φ₂, hcast hw₁ p₁, hcast hw₂ p₂, hv₁, hv₂]
  simp only [← Category.assoc φ₁, ← Category.assoc φ₂]
  have hev : (twoMap (dartLeg h ho X) (M'.flip z) hmf ⊗ₘ twoMap (dartLeg h ho X) z hm) ≫
      legPairing o' (eraseVertexColour M ι v₀ o' X) z =
      nestEval (pairTo o X (ι (M'.flip z)) ((M.rot⁻¹ * M.flip) (ι z)))
        (pairTo o X ((M.rot⁻¹ * M.flip) (ι (M'.flip z))) (ι z)) := by
    have hgen : ∀ {x : D'} (hx : isMerged M ι v₀ x = true),
        ∀ {y : D'} (hy : isMerged M ι v₀ y = true), x = M'.flip y →
        (twoMap (dartLeg h ho X) y hy ⊗ₘ twoMap (dartLeg h ho X) x hx) ≫
            pairTo o' (eraseVertexColour M ι v₀ o' X) y x =
          nestEval (pairTo o X (ι y) ((M.rot⁻¹ * M.flip) (ι x)))
            (pairTo o X ((M.rot⁻¹ * M.flip) (ι y)) (ι x)) := by
      rintro x hx y hy rfl
      exact twoMap_dartLeg_pairTo h ho X hy hx
    rw [← pairTo_flip]
    exact hgen hm hmf (M'.flip_flip z).symm
  have key := congrArg
    (· ≫ (appIso (leg M' o' (eraseVertexColour M ι v₀ o' X)) T₁ T₂).inv)
    ((nestContract_comp (legPairing o' (eraseVertexColour M ι v₀ o' X) z) _ _ _ _ hev
      (eqToHom e₁') (eqToHom e₂') (φ₁ ≫ eqToHom q₁) (φ₂ ≫ eqToHom q₂)))
  have key' := key.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (eqToHom_tensorHom_comp_appIso_inv (hlist T₁ hT₁) (hlist T₂ hT₂) e₁' e₂'
      (listObj_eq_of_map_eq happ))).trans (Category.assoc _ _ _).symm))
  simp only [Category.assoc] at key' ⊢
  exact key'

end Bundled

section Erased

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {o : Orientation M} {o' : Orientation M'}
  [RigidCategory C] [PivotalCategoryB C] {X : E → C} {X' : E' → C}

/-- Turning the last side of a vertex to the front and pairing it with the first, on the darts
of another map. -/
theorem turn_pair_map [Preadditive C] (hι : Function.Injective ι)
    (hflip : ∀ x, ι (M'.flip x) = M.flip (ι x)) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) {u : D'} {W : List D'} {a b : D}
    {W₁ : List D} (ha : ι u = a) (hb : ι (M'.flip u) = b) (hW : W.map ι = W₁)
    (φ : 𝟙_ C ⟶ listObj (leg M' o' X') (u :: W ++ [M'.flip u]))
    (q : listObj (leg M' o' X') (u :: W ++ [M'.flip u]) =
      listObj (leg M o X) (a :: W₁ ++ [b]))
    (w : listObj (leg M' o' X') W = listObj (leg M o X) W₁) :
    (turnList (leg M' o' X') (u :: W) [M'.flip u] rfl rfl φ ≫
        (α_ (leg M' o' X' (M'.flip u)) (leg M' o' X' u) (listObj (leg M' o' X') W)).inv ≫
          legPairing o' X' u ▷ listObj (leg M' o' X') W ≫ (λ_ _).hom) ≫ eqToHom w =
      turnList (leg M o X) (a :: W₁) [b] rfl rfl (φ ≫ eqToHom q) ≫
        (α_ (leg M o X b) (leg M o X a) (listObj (leg M o X) W₁)).inv ≫
          pairTo o X b a ▷ listObj (leg M o X) W₁ ≫ (λ_ _).hom := by
  subst ha hb hW
  have hA : ∀ x, leg M' o' X' x = leg M o X (ι x) := leg_map ho hX
  have hturn := turnList_map (B := leg M o X) (ι := ι) hA (u :: W) [M'.flip u]
    (K₁ := ι u :: W.map ι ++ [ι (M'.flip u)]) (K₂ := ι (M'.flip u) :: ι u :: W.map ι)
    (K₁' := u :: W ++ [M'.flip u]) (K₂' := M'.flip u :: u :: W)
    (by simp) (by simp) rfl rfl rfl rfl φ
  refine Eq.trans ?_ (congrArg (· ≫ _) hturn).symm
  have key : ∀ {P P' Q Q' R R' : C} (hP : P = P') (hQ : Q = Q') (hR : R = R')
      (e : P' ⊗ Q' ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ P ⊗ (Q ⊗ R)),
      (φ ≫ (α_ P Q R).inv ≫ (eqToHom (congrArg₂ (fun A B : C => A ⊗ B) hP hQ) ≫ e) ▷ R ≫
          (λ_ R).hom) ≫ eqToHom hR =
        (φ ≫ eqToHom (by rw [hP, hQ, hR])) ≫ (α_ P' Q' R').inv ≫ e ▷ R' ≫ (λ_ R').hom := by
    intro P P' Q Q' R R' hP hQ hR e φ
    subst hP hQ hR
    simp
  rw [← pairTo_flip, pairTo_map hι hflip ho hX]
  exact key (hA _) (hA _) w _ _

end Erased

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- An isomorphism of colours keeps the pairing of the two legs of an edge. -/
theorem signedMap_comp_legPairing (o : Orientation M) {X X' : E → C} (e : ∀ a, X a ≅ X' a)
    (d : D) :
    (signedMap (o.1 (M.flip d)) (e (M.edge (M.flip d))).hom (e (M.edge (M.flip d))).inv ⊗ₘ
        signedMap (o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv) ≫ legPairing o X' d =
      legPairing o X d := by
  have key : ∀ (b b' : Bool) (a a' : E) (hb : b' = !b) (ha : a' = a),
      (signedMap b' (e a').hom (e a').inv ⊗ₘ signedMap b (e a).hom (e a).inv) ≫
          eqToHom (by rw [hb, ha]) ≫ signedPairing b (X' a) =
        eqToHom (by rw [hb, ha]) ≫ signedPairing b (X a) := by
    intro b b' a a' hb ha
    subst hb ha
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    cases b
    · exact signedMap_evaluation false (e a')
    · exact signedMap_evaluation true (e a')
  exact key _ _ _ _ (o.2 d) (M.edge_flip_eq d)

variable [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {ι : D' → D} {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {em : E' → E} {g : F'} {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {d : D}
  {K₁ K₂ : List D} (hM : HasMergedCell M M' ι o o' base base' em g (K₁ ++ K₂))
  (hg : Y' g = none) (hY' : ∀ f, f ≠ g → Y (M.face (ι (base' f))) = Y' f)

/-- **Isomorphic colours give the same merged graph.** -/
theorem extendedMk_mergedVertices_signedMap
    (hw₁ : walk M (base (M.face d)) = d :: K₁)
    (hw₂ : walk M (base (M.face (M.flip d))) = M.flip d :: K₂)
    {X X' : E → C} (e : ∀ a, X a ≅ X' a)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f)
    (p₁ : boundaryWord M o base X (M.face d) = listObj (leg M o X) (d :: K₁))
    (p₂ : boundaryWord M o base X (M.face (M.flip d)) =
      listObj (leg M o X) (M.flip d :: K₂))
    (p₁' : boundaryWord M o base X' (M.face d) = listObj (leg M o X') (d :: K₁))
    (p₂' : boundaryWord M o base X' (M.face (M.flip d)) =
      listObj (leg M o X') (M.flip d :: K₂)) :
    extendedMk k M' o' base' Y' (fun a => X' (em a))
        (hM.vertices hg hY' X'
          ((hollowVertex Y (fun f => ψ f ≫ listMap
                (fun x => signedMap (o.1 x) (e (M.edge x)).hom (e (M.edge x)).inv)
                (walk M (base f))) (M.face (M.flip d)) ≫ eqToHom p₂') ≫
            contractLeg (legPairing o X' d) (hollowVertex Y (fun f => ψ f ≫ listMap
                  (fun x => signedMap (o.1 x) (e (M.edge x)).hom (e (M.edge x)).inv)
                  (walk M (base f))) (M.face d) ≫ eqToHom p₁') ▷ listObj (leg M o X') K₂ ≫
              (appIso (leg M o X') K₁ K₂).inv)
          fun f => ψ f ≫ listMap
            (fun x => signedMap (o.1 x) (e (M.edge x)).hom (e (M.edge x)).inv)
            (walk M (base f))) =
      extendedMk k M' o' base' Y' (fun a => X (em a))
        (hM.vertices hg hY' X
          ((hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
            contractLeg (legPairing o X d) (hollowVertex Y ψ (M.face d) ≫ eqToHom p₁) ▷
              listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ψ) := by
  let s : ∀ x, leg M o X x ⟶ leg M o X' x := fun x =>
    signedMap (o.1 x) (e (M.edge x)).hom (e (M.edge x)).inv
  let s' : ∀ x, leg M' o' (fun a => X (em a)) x ⟶ leg M' o' (fun a => X' (em a)) x := fun x =>
    signedMap (o'.1 x) (e (em (M'.edge x))).hom (e (em (M'.edge x))).inv
  have hs : ∀ x, s' x ≫ eqToHom (hM.leg_eq X' x) = eqToHom (hM.leg_eq X x) ≫ s (ι x) := by
    intro x
    have key : ∀ (b b' : Bool) (a a' : E) (hb : b = b') (ha : a = a'),
        signedMap b (e a).hom (e a).inv ≫ eqToHom (by rw [hb, ha] : signed b (X' a) = _) =
          eqToHom (by rw [hb, ha]) ≫ signedMap b' (e a').hom (e a').inv := by
      intro b b' a a' hb ha
      subst hb ha
      simp
    exact key _ _ _ _ (hM.orientation_eq x) (hM.edge_eq x)
  have hmap : ∀ {W' : List D'} {W : List D} (hW : W'.map ι = W)
      (p : listObj (leg M o X') W = listObj (leg M' o' fun a => X' (em a)) W')
      (q : listObj (leg M o X) W = listObj (leg M' o' fun a => X (em a)) W'),
      listMap s W ≫ eqToHom p = eqToHom q ≫ listMap s' W' := by
    intro W' W hW p q
    have key := listMap_comp_eqToHom (hM.leg_eq X) (hM.leg_eq X') s' s hs hW
    rw [← cancel_epi (eqToHom q.symm), ← Category.assoc, ← key, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcons : ∀ {W W' : List D} (hW : W = W')
      (p : listObj (leg M o X) W = listObj (leg M o X) W')
      (p' : listObj (leg M o X') W = listObj (leg M o X') W'),
      listMap s W ≫ eqToHom p' = eqToHom p ≫ listMap s W' := by
    intro W W' hW p p'
    subst hW
    simp
  have happ : (listMap s K₁ ⊗ₘ listMap s K₂) ≫ (appIso (leg M o X') K₁ K₂).inv =
      (appIso (leg M o X) K₁ K₂).inv ≫ listMap s (K₁ ++ K₂) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (listMap_append s K₁ K₂).symm
  have hχ : (hollowVertex Y (fun f => ψ f ≫ listMap s (walk M (base f))) (M.face (M.flip d)) ≫
        eqToHom p₂') ≫
        contractLeg (legPairing o X' d)
            (hollowVertex Y (fun f => ψ f ≫ listMap s (walk M (base f))) (M.face d) ≫
              eqToHom p₁') ▷ listObj (leg M o X') K₂ ≫
          (appIso (leg M o X') K₁ K₂).inv =
      ((hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
        contractLeg (legPairing o X d) (hollowVertex Y ψ (M.face d) ≫ eqToHom p₁) ▷
          listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ≫ listMap s (K₁ ++ K₂) := by
    have nat := comp_contractLeg_whiskerRight_natural (legPairing o X' d)
      (hollowVertex Y ψ (M.face d) ≫ eqToHom p₁)
      (hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂)
      (s d) (listMap s K₁) (s (M.flip d)) (listMap s K₂)
    rw [signedMap_comp_legPairing o e d] at nat
    rw [hollowVertex_comp, hollowVertex_comp, Category.assoc _ (listMap s _),
      Category.assoc _ (listMap s _), hcons hw₁ p₁ p₁', hcons hw₂ p₂ p₂', ← Category.assoc
      (hollowVertex Y ψ (M.face d)), ← Category.assoc (hollowVertex Y ψ (M.face (M.flip d)))]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat).trans ?_)
    simp only [Category.assoc, happ]
  have hv : ∀ f, hM.vertices hg hY' X'
        ((hollowVertex Y (fun f => ψ f ≫ listMap s (walk M (base f))) (M.face (M.flip d)) ≫
            eqToHom p₂') ≫
          contractLeg (legPairing o X' d)
              (hollowVertex Y (fun f => ψ f ≫ listMap s (walk M (base f))) (M.face d) ≫
                eqToHom p₁') ▷ listObj (leg M o X') K₂ ≫
            (appIso (leg M o X') K₁ K₂).inv)
        (fun f => ψ f ≫ listMap s (walk M (base f))) f =
      hM.vertices hg hY' X
          ((hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
            contractLeg (legPairing o X d) (hollowVertex Y ψ (M.face d) ≫ eqToHom p₁) ▷
              listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ψ f ≫
        listMap s' (walk M' (base' f)) := by
    intro f
    by_cases hf : f = g
    · subst hf
      simp only [HasMergedCell.vertices, ↓reduceDIte, hχ, Category.assoc,
        hmap hM.walk_new _ (hM.boundaryWord_new X).symm]
    · simp only [hM.vertices_of_ne hg hY' _ _ _ hf, Category.assoc,
        hmap (hM.walk_old f hf) _ (hM.boundaryWord_old X hf).symm]
  rw [funext hv]
  refine (extendedMk_comp_signedMap k o' base' Y' (fun a => (e (em a)).hom)
    (fun a => (e (em a)).inv) _).trans (congrArg _ (funext fun f => ?_))
  simp only [Iso.hom_inv_id, signedMap_id, listMap_id, Category.comp_id]

end Natural

end ShortProofs.TuraevViroExtended
