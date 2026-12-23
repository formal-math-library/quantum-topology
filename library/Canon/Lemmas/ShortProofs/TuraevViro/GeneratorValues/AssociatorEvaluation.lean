/-
The evaluation of a tree sphere on the darts of a decomposition that it comes from.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere

/-!
# Tree spheres on the darts of a finer decomposition

A tree sphere whose darts are some of the darts of a decomposition `M`, with the same edges, legs
and discs, is evaluated by the legs, leaves and pairings of `M`: only the successor along the
2-cell is new.

## Main results

* `pairTo_map`, `leafMate_map`: pairings and leaves.
* `evalGraph_map`: the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {base : F → D} {base' : F' → D'} {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  {X : E → C} {X' : E' → C}

omit [Preadditive C] [PivotalCategoryB C] in
/-- The legs at corresponding darts are the same. -/
theorem leg_map (ho : ∀ x, o'.1 x = o.1 (ι x)) (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    (x : D') : leg M' o' X' x = leg M o X (ι x) := by
  unfold leg
  rw [ho x, hX x]

/-- The pairings at corresponding darts are the same. -/
theorem pairTo_map (hι : Function.Injective ι) (hflip : ∀ x, ι (M'.flip x) = M.flip (ι x))
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) (i j : D') :
    pairTo o' X' i j = eqToHom (congrArg₂ (fun P Q : C => P ⊗ Q) (leg_map ho hX i)
      (leg_map ho hX j)) ≫ pairTo o X (ι i) (ι j) := by
  by_cases h : i = M'.flip j
  · subst h
    have key : ∀ (a : D) (ha : a = M.flip (ι j)) {P Q : C} (p : P ⊗ Q = leg M o X a ⊗ leg M o X (ι j))
        (q : P ⊗ Q = leg M o X (M.flip (ι j)) ⊗ leg M o X (ι j)),
        eqToHom p ≫ pairTo o X a (ι j) = eqToHom q ≫ legPairing o X (ι j) := by
      intro a ha P Q p q
      subst ha
      rw [pairTo_flip]
    rw [pairTo_flip, key _ (hflip j) _ (congrArg₂ (fun P Q : C => P ⊗ Q)
      ((leg_map ho hX (M'.flip j)).trans (congrArg (leg M o X) (hflip j))) (leg_map ho hX j))]
    have key' : ∀ (b b' : Bool) (Z Z' : C) (hb : b = b') (hZ : Z = Z') {P Q : C}
        (p : P = signed (!b) Z ⊗ signed b Z) (q : P = Q) (r : Q = signed (!b') Z' ⊗ signed b' Z'),
        eqToHom p ≫ signedPairing b Z = eqToHom q ≫ eqToHom r ≫ signedPairing b' Z' := by
      intro b b' Z Z' hb hZ P Q p q r
      subst hb hZ q
      simp
    exact key' _ _ _ _ (ho j) (hX j) _ _ _
  · have h' : ι i ≠ M.flip (ι j) := fun he => h (hι (he.trans (hflip j).symm))
    simp [pairTo, h, h']

/-- The bent vertices at corresponding leaves are the same. -/
theorem leafMate_map (hι : Function.Injective ι) (hflip : ∀ x, ι (M'.flip x) = M.flip (ι x))
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ' : ∀ f, discSource (Y' f) ⟶ boundaryWord M' o' base' X' f} (i : D')
    (hY : Y' (M'.face (M'.flip i)) = Y (M.face (M.flip (ι i))))
    (hd : walk M' (base' (M'.face (M'.flip i))) = [M'.flip i])
    (hw : (walk M' (base' (M'.face (M'.flip i)))).map ι =
      walk M (base (M.face (M.flip (ι i)))))
    (hψ : ψ' (M'.face (M'.flip i)) = eqToHom (congrArg discSource hY) ≫
      ψ (M.face (M.flip (ι i))) ≫ eqToHom (listObj_eq_of_map (leg_map ho hX) hw).symm) :
    leafMate M' o' base' Y' X' ψ' i = eqToHom (leg_map ho hX i) ≫
      leafMate M o base Y X ψ (ι i) ≫ eqToHom (congrArg (fun y => (treeColour y).1) hY).symm := by
  unfold leafMate
  rw [hψ, pairTo_map hι hflip ho hX]
  have hd' : walk M (base (M.face (M.flip (ι i)))) = [M.flip (ι i)] := by
    rw [← hw, hd, List.map_singleton, hflip]
  have key : ∀ (y y' : Option (Center C)) (hy : y' = y) (l : List D) (l' : List D') (b : D)
      (hb : b = M.flip (ι i)) (hb' : b = ι (M'.flip i)) (hl : l = [M.flip (ι i)])
      (hl' : l' = [M'.flip i]) (φ : discSource y ⟶ listObj (leg M o X) l)
      (hL : listObj (leg M o X) l = listObj (leg M' o' X') l')
      (p : leg M' o' X' i ⊗ leg M' o' X' (M'.flip i) = leg M o X (ι i) ⊗ leg M o X b)
      (q : leg M' o' X' i = leg M o X (ι i))
      (r : (treeColour y).1 = (treeColour y').1),
      mateThrough (yd := (discSource y')ᘁ) (eqToHom p ≫ pairTo o X (ι i) b)
          ((eqToHom (congrArg discSource hy) ≫ φ ≫ eqToHom hL) ≫
            sideTo (leg M' o' X') (M'.flip i) l') =
        eqToHom q ≫ mateThrough (yd := (discSource y)ᘁ) (pairTo o X (ι i) (M.flip (ι i)))
          (φ ≫ sideTo (leg M o X) (M.flip (ι i)) l) ≫ eqToHom r := by
    intro y y' hy l l' b hb hb' hl hl' φ hL p q r
    subst hy hl hl' hb
    have hside : eqToHom hL ≫ sideTo (leg M' o' X') (M'.flip i) [M'.flip i] =
        sideTo (leg M o X) (M.flip (ι i)) [M.flip (ι i)] ≫ eqToHom
          ((congrArg (leg M o X) hb').trans (leg_map ho hX (M'.flip i)).symm) := by
      have k : ∀ {P Q : C} (h : P = Q) (hL : P ⊗ 𝟙_ C = Q ⊗ 𝟙_ C),
          eqToHom hL ≫ (ρ_ Q).hom = (ρ_ P).hom ≫ eqToHom h := by
        rintro P _ rfl hL
        simp
      simp only [sideTo, dif_pos, eqToHom_refl, Category.id_comp]
      exact k _ hL
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [hside]
    refine Eq.trans ?_ (congrArg (eqToHom q ≫ ·) (Category.comp_id _).symm)
    rw [comp_mateThrough, ← Category.assoc φ]
    have k : ∀ {P P' Q Q' R : C} (hP : P = P') (hQ : Q = Q') (f : R ⟶ Q)
        (p : P ⊗ Q' = P' ⊗ Q) (g : P' ⊗ Q ⟶ 𝟙_ C),
        (𝟙 P ⊗ₘ (f ≫ eqToHom hQ)) ≫ eqToHom p ≫ g = (eqToHom hP ⊗ₘ f) ≫ g := by
      rintro P _ Q _ R rfl rfl f p g
      simp
    rw [Category.assoc φ, ← Category.id_comp (mateThrough (eqToHom p ≫ _) _), comp_mateThrough]
    exact congrArg (fun e => mateThrough (yd := (discSource y')ᘁ) e φ) (k q _ _ p _)
  exact key _ _ hY _ _ (ι (M'.flip i)) (hflip i) rfl hd' hd (ψ _) _ _ _ _

/-- **The evaluation of a tree sphere, on the darts of `M`.** -/
theorem evalGraph_map {f₀ : F'} {T : TreeShape} (h : IsTreeSphere M' base' Y' f₀ T)
    (σ : D → D) (hσ : ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x))
    (hι : Function.Injective ι) (hflip : ∀ x, ι (M'.flip x) = M.flip (ι x))
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    (hY : ∀ x, Y' (M'.face (M'.flip x)) = Y (M.face (M.flip (ι x))))
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ' : ∀ f, discSource (Y' f) ⟶ boundaryWord M' o' base' X' f}
    (hv : ∀ i ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀),
      leafMate M' o' base' Y' X' ψ' i = eqToHom (leg_map ho hX i) ≫
        leafMate M o base Y X ψ (ι i) ≫ eqToHom (congrArg (fun y => (treeColour y).1) (hY i)).symm) :
    ∃ (hl : boundaryWord M' o' base' X' f₀ =
        listObj (leg M o X) (List.iterate σ (ι (base' f₀)) (T.len 0)))
      (hb : T.block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (base' f₀)) =
        treeBlock M' base' Y' f₀ T),
      evalGraph o' h X' ψ' = eqToHom (congrArg discSource h.ordinary).symm ≫ ψ' f₀ ≫
        eqToHom hl ≫ (T.value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 (ι (base' f₀)) (G := 𝟙_ C) (𝟙 _) ≫
            (ρ_ _).hom) ≫ eqToHom (congrArg (·.1) hb) := by
  set s' := ⇑(M'.rot⁻¹ * M'.flip)
  set i₀ := base' f₀
  have hs : ∀ (m : ℕ) (x : D'), ι (s'^[m] x) = σ^[m] (ι x) := fun m x =>
    Function.Semiconj.iterate_right (fun y => (hσ y).symm) m x
  set z := fun i => treeColour (Y (M.face (M.flip i)))
  set B := leg M o X
  set vU := leafMate M o base Y X ψ
  set eU := pairTo o X
  have hz : (z ∘ ι) = fun i => treeColour (Y' (M'.face (M'.flip i))) :=
    funext fun i => congrArg treeColour (hY i).symm
  have hB : leg M' o' X' = B ∘ ι := funext fun i => leg_map ho hX i
  have key : ∀ (z' : D' → Center C) (B' : D' → C) (hz : z ∘ ι = z') (hB : B' = B ∘ ι)
      (v' : ∀ i, B' i ⟶ (z' i).1) (e' : ∀ i j, B' i ⊗ B' j ⟶ 𝟙_ C)
      (_ : ∀ i ∈ T.leaves s' i₀, v' i = eqToHom (congrFun hB i) ≫ vU (ι i) ≫
        eqToHom (congrArg (·.1) (congrFun hz i)))
      (_ : ∀ i j, e' i j = eqToHom (by rw [congrFun hB i, congrFun hB j]; rfl) ≫ eU (ι i) (ι j)),
      ∃ (hl : listObj B' (List.iterate s' i₀ (T.len 0)) =
          listObj B (List.iterate σ (ι i₀) (T.len 0)))
        (hb : T.block σ z (ι i₀) = T.block s' z' i₀),
        T.value s' z' v' e' 0 i₀ (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
          eqToHom hl ≫ (T.value σ z vU eU 0 (ι i₀) (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
            eqToHom (congrArg (·.1) hb) := by
    intro z' B' hz hB v' e' hv' he'
    subst hz hB
    have hw : listObj B (List.iterate σ (ι i₀) (T.len 0)) =
        listObj (B ∘ ι) (List.iterate s' i₀ (T.len 0)) :=
      (listObj_eq_of_map (P' := B ∘ ι) (P := B) (ι := ι) (fun _ => rfl)
        (TreeShape.map_iterate s' σ ι fun m _ => hs m i₀)).symm
    have hb := TreeShape.block_map s' σ ι z T 0 (i := i₀) (i' := ι i₀) fun m _ => hs m i₀
    refine ⟨hw.symm, hb.symm, ?_⟩
    have he : e' = fun i j => eU (ι i) (ι j) := funext fun i => funext fun j =>
      (he' i j).trans (Category.id_comp _)
    refine (congrArg (· ≫ _) (T.value_congr s' (z ∘ ι) e' 0 i₀ (v' := fun i => vU (ι i))
      (fun i hi => ((hv' i hi).trans (Category.id_comp _)).trans (Category.comp_id _)) _)).trans ?_
    rw [he, TreeShape.value_map s' σ ι z vU eU T 0 (fun m _ => hs m i₀) (G := 𝟙_ C) (𝟙 _) hw rfl
        (congrArg (fun b : Center C => b.1 ⊗ 𝟙_ C) hb)]
    have k : ∀ {X X' : C} {b b' : Center C} (p : X = X') (q : X' = X) (hbb : b' = b)
        (r : b.1 ⊗ 𝟙_ C = b'.1 ⊗ 𝟙_ C) (g g' : X' ⟶ b.1 ⊗ 𝟙_ C) (_ : g' = g),
        g ≫ (ρ_ b.1).hom =
          eqToHom q ≫ ((eqToHom p ≫ g' ≫ eqToHom r) ≫ (ρ_ b'.1).hom) ≫
            eqToHom (congrArg (·.1) hbb) := by
      intro X X' b b' p q hbb r g g' hg
      subst p hbb hg
      simp
    exact k hw hw.symm hb.symm _ _ _ (congrArg (T.value s' (z ∘ ι) _ _ 0 i₀) (Category.comp_id _))
  obtain ⟨hl, hb, heq⟩ := key _ _ hz hB (leafMate M' o' base' Y' X' ψ') (pairTo o' X')
    (fun i hi => hv i hi) (fun i j => pairTo_map hι hflip ho hX i j)
  refine ⟨(congrArg (listObj (leg M' o' X')) h.word_eq).trans hl, hb, ?_⟩
  unfold evalGraph wordValue
  rw [heq, eqToHom_trans_assoc]
  rfl

end ShortProofs.TuraevViroExtended
