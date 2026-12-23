/-
The coloured graph left after the two halves of a subdivided loop are removed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantRemoval
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandVertexErase

/-!
# A graph across a subdivided loop

A loop `z` is cut by a vertex into `a` and `b`.  The graph left after `a` is erased and the edge
of `b`, then pendant, is removed is the graph with the two bundled vertices contracted along `z`.

## Main results

* `loopMerge_value`: the two graphs agree.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type t}
  [Finite D] [Finite D₁] [Finite D₂] [Finite D']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {M' : CombinatorialMapB D' V' E' F'}
  {ι : D → D₁} {v₀ : D₁} {ι₂ : D₂ → D₁} {ι' : D' → D₂} {ιt : D' → D}
  {o : Orientation M} {o₁ : Orientation M₁} {o₂ : Orientation M₂} {o' : Orientation M'}
  {base : F → D} {base₁ base₁' : F₁ → D₁} {base₂ : F₂ → D₂} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y' : F' → Option (Center C)} {em : E' → E} {em' : E' → E₂} {g : F'}

/-- **The graph left after the first half of a subdivided loop is erased and the other half
removed** is the merged graph of the two bundled vertices. -/
theorem loopMerge_value (he : M₁.IsVertexErasure M ι v₀) (ho : ∀ x, o.1 x = o₁.1 (ι x))
    (hbase : ∀ f, base₁ (M₁.face (ι (base f))) = ι (base f))
    (hY : ∀ f, Y₁ (M₁.face (ι (base f))) = Y f) {z : D} {K₁ K₂ : List D} {a b : D₁}
    (hm : isMerged M₁ ι v₀ z = true) (ha : ι z = a) (hz : ι (M.flip z) = M₁.flip b)
    (hab : (M₁.rot⁻¹ * M₁.flip) a = b)
    (hba : (M₁.rot⁻¹ * M₁.flip) (M₁.flip b) = M₁.flip a)
    (hw₁ : walk M (base (M.face z)) = z :: K₁)
    (hw₂ : walk M (base (M.face (M.flip z))) = M.flip z :: K₂)
    (hb₁ : base (M.face z) = z) (hb₂ : base (M.face (M.flip z)) = M.flip z)
    (hK₁ : ∀ y ∈ K₁, isMerged M₁ ι v₀ y = false) (hK₂ : ∀ y ∈ K₂, isMerged M₁ ι v₀ y = false)
    (hv₁ : walk M₁ a = a :: b :: K₁.map ι)
    (hv₂ : walk M₁ (M₁.flip b) = M₁.flip b :: M₁.flip a :: K₂.map ι)
    (hc : EraseCompatible M₁ M₂ ι₂ a o₁ o₂ base₁' base₂)
    (hface : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hoff : ∀ f, f ≠ M₁.face (M₁.flip a) → base₁ f = base₁' f)
    (hdisc : ∀ f, Y₁ f ≠ none → base₁ f = base₁' f)
    (hY₁₂ : ∀ f, Y₁ f = Y₂ (hc.1.faceMap f)) (hd : Y₂ (hc.1.faceMap (M₁.face a)) = none)
    {u : D₂} {W : List D₂} (hu : ι₂ u = b) (hbu : base₂ (M₂.face u) = u)
    (hW : W.map ι₂ = K₁.map ι ++ K₂.map ι)
    (hM₂ : HasMergedCell M₂ M' ι' o₂ o' base₂ base' em' g W)
    (hM : HasMergedCell M M' ιt o o' base base' em g (K₁ ++ K₂))
    (hg : Y' g = none) (hY₂' : ∀ f, f ≠ g → Y₂ (M₂.face (ι' (base' f))) = Y' f)
    (hY' : ∀ f, f ≠ g → Y (M.face (ιt (base' f))) = Y' f)
    (hιt : ∀ y, ι (ιt y) = ι₂ (ι' y)) (hnm : ∀ y, isMerged M₁ ι v₀ (ιt y) = false)
    (hne : ∀ f, f ≠ g → M₂.face (ι' (base' f)) ≠ M₂.face u)
    (X : E₁ → C) (ψ : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ base₁ X f)
    (p : boundaryWord M₂ o₂ base₂ (fun e => X (hc.1.edgeMap e)) (M₂.face u) =
      listObj (leg M₂ o₂ fun e => X (hc.1.edgeMap e)) (u :: W ++ [M₂.flip u]))
    (p₁ : boundaryWord M o base (eraseVertexColour M₁ ι v₀ o X) (M.face z) =
      listObj (leg M o (eraseVertexColour M₁ ι v₀ o X)) (z :: K₁))
    (p₂ : boundaryWord M o base (eraseVertexColour M₁ ι v₀ o X) (M.face (M.flip z)) =
      listObj (leg M o (eraseVertexColour M₁ ι v₀ o X)) (M.flip z :: K₂)) :
    extendedMk k M' o' base' Y' (fun e => X (hc.1.edgeMap (em' e)))
        (hM₂.vertices hg hY₂' (fun e => X (hc.1.edgeMap e))
          (pendantVertex o₂ (fun e => X (hc.1.edgeMap e))
            (hollowVertex Y₂ (extendedEraseVertex hc hd (fun s e => signed s (X e))
              (legPairing o₁ X a) fun f => eqToHom (congrArg discSource (hY₁₂ f)).symm ≫
                discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) (M₂.face u) ≫
              eqToHom p))
          (extendedEraseVertex hc hd (fun s e => signed s (X e)) (legPairing o₁ X a) fun f =>
            eqToHom (congrArg discSource (hY₁₂ f)).symm ≫
              discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f))) =
      extendedMk k M' o' base' Y' (fun e => eraseVertexColour M₁ ι v₀ o X (em e))
        (hM.vertices hg hY' (eraseVertexColour M₁ ι v₀ o X)
          ((hollowVertex Y (fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom)
              (M.face (M.flip z)) ≫ eqToHom p₂) ≫
            contractLeg (legPairing o (eraseVertexColour M₁ ι v₀ o X) z)
                (hollowVertex Y (fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom)
                  (M.face z) ≫ eqToHom p₁) ▷
              listObj (leg M o (eraseVertexColour M₁ ι v₀ o X)) K₂ ≫
              (appIso (leg M o (eraseVertexColour M₁ ι v₀ o X)) K₁ K₂).inv)
          fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom) := by
  -- the legs and the colours below
  have hleg : ∀ x, leg M₂ o₂ (fun e => X (hc.1.edgeMap e)) x = leg M₁ o₁ X (ι₂ x) :=
    leg_map (X' := fun e => X (hc.1.edgeMap e)) hc.2.1
      fun x => congrArg X (hc.1.edgeMap_edge x)
  have hcol : (fun e => X (hc.1.edgeMap (em' e))) =
      fun e => eraseVertexColour M₁ ι v₀ o X (em e) := by
    funext e
    obtain ⟨y, rfl⟩ := M'.edge_surjective e
    rw [hM₂.edge_eq, hc.1.edgeMap_edge, hM.edge_eq,
      eraseVertexColour_edge_of_isMerged_eq_false he X (hnm y), hιt]
  have hflipu : ι₂ (M₂.flip u) = M₁.flip b := by rw [hc.1.flip_apply, hu]
  have hva : walk M₁ (M₁.flip a) = M₁.flip a :: (K₂.map ι ++ [M₁.flip b]) :=
    walk_of_eq_append (L₁ := [M₁.flip b]) hv₂
  have hfb : M₁.face (M₁.flip b) = M₁.face (M₁.flip a) :=
    ((mem_walk_iff M₁ _ _).1 (by rw [hva]; simp))
  have hFz : M₁.face (ι (base (M.face z))) = M₁.face a := by rw [hb₁, ha]
  have hFz' : M₁.face (ι (base (M.face (M.flip z)))) = M₁.face (M₁.flip a) := by
    rw [hb₂, hz, hfb]
  have hba₁ : base₁ (M₁.face a) = a := by
    have := hbase (M.face z)
    rwa [hb₁, ha] at this
  have hba₂ : base₁ (M₁.face (M₁.flip a)) = M₁.flip b := by
    have := hbase (M.face (M.flip z))
    rwa [hb₂, hz, hfb] at this
  have hn₁ : Y₁ (M₁.face a) = none := (hY₁₂ _).trans hd
  have hn₂ : Y₁ (M₁.face (M₁.flip a)) = none :=
    (hY₁₂ _).trans ((congrArg Y₂ hc.faceMap_face_flip).trans hd)
  have hnz : Y (M.face z) = none := by rw [← hY, hFz, hn₁]
  have hnz' : Y (M.face (M.flip z)) = none := by rw [← hY, hFz', hn₂]
  have hbase₂ : ι₂ (base₂ (M₂.face u)) = (M₁.rot⁻¹ * M₁.flip) a := by rw [hbu, hu, hab]
  have hnu : Y₂ (M₂.face u) = none := by
    rw [hc.eq_faceMap_of_new (M₂.face u) hbase₂, hd]
  -- the two old vertices on their words
  have q₁ : boundaryWord M₁ o₁ base₁ X (M₁.face a) =
      listObj (leg M₁ o₁ X) (a :: b :: K₁.map ι) :=
    congrArg (listObj (leg M₁ o₁ X)) ((congrArg (walk M₁) hba₁).trans hv₁)
  have q₂ : boundaryWord M₁ o₁ base₁ X (M₁.face (M₁.flip a)) =
      listObj (leg M₁ o₁ X) (M₁.flip b :: M₁.flip a :: K₂.map ι) :=
    congrArg (listObj (leg M₁ o₁ X)) ((congrArg (walk M₁) hba₂).trans hv₂)
  have hw : ∀ {T : List D₂} {T' : List D₁}, T.map ι₂ = T' →
      listObj (leg M₂ o₂ fun e => X (hc.1.edgeMap e)) T = listObj (leg M₁ o₁ X) T' :=
    fun h => listObj_eq_of_map hleg h
  refine extendedMk_congr_colour hcol fun f => ?_
  by_cases hf : f = g
  · subst hf
    obtain ⟨e, hbun⟩ := contract_bundled he ho hbase X hm hw₁ hw₂ hK₁ hK₂ ha
      ((congrArg _ ha).trans hab) hz ((congrArg _ hz).trans hba)
      (eqToHom (discSource_eq_unit hnz).symm ≫ restrictVertices hY ψ (M.face z))
      (eqToHom (discSource_eq_unit hnz').symm ≫ restrictVertices hY ψ (M.face (M.flip z)))
      p₁ p₂ ((congrArg (boundaryWord M₁ o₁ base₁ X) hFz).trans q₁)
      ((congrArg (boundaryWord M₁ o₁ base₁ X) hFz').trans q₂)
    have hpend := turn_pair_map (M := M₁) (o := o₁) (X := X) hc.1.injective hc.1.flip_apply
      hc.2.1 (fun x => congrArg X (hc.1.edgeMap_edge x)) hu hflipu hW
      (hollowVertex Y₂ (extendedEraseVertex hc hd (fun s e => signed s (X e))
        (legPairing o₁ X a) fun f => eqToHom (congrArg discSource (hY₁₂ f)).symm ≫
          discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) (M₂.face u) ≫ eqToHom p)
      (hw (by simp [hu, hflipu, hW])) (hw hW)
    have hψ₁ : hollowVertex Y₁
          (fun f => discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) (M₁.face a) ≫
          eqToHom (congrArg (listObj (leg M₁ o₁ X))
            ((congrArg (walk M₁) hc.2.2.1).trans hv₁)) =
        (eqToHom (discSource_eq_unit hn₁).symm ≫ ψ (M₁.face a) ≫ eqToHom q₁) := by
      rw [hollowVertex_of_eq _ hn₁, discTurn_of_eq _ (hba₁.trans hc.2.2.1.symm)]
      simp only [Category.assoc, eqToHom_trans]
    have hψ₂ : hollowVertex Y₁
          (fun f => discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f))
          (M₁.face (M₁.flip a)) ≫
          eqToHom (congrArg (listObj (leg M₁ o₁ X))
            ((congrArg (walk M₁) hc.2.2.2.1).trans hva)) =
        turnList (leg M₁ o₁ X) [M₁.flip b] (M₁.flip a :: K₂.map ι)
          (K' := M₁.flip a :: (K₂.map ι ++ [M₁.flip b])) rfl rfl
          (eqToHom (discSource_eq_unit hn₂).symm ≫ ψ (M₁.face (M₁.flip a)) ≫ eqToHom q₂) := by
      rw [hollowVertex_of_eq _ hn₂, Category.assoc]
      exact discTurn_eq_turnList _ hba₂ hc.2.2.2.1 _ _ hn₂ _ _ (L₁ := [M₁.flip b]) hv₂ rfl _ q₂
    have hcontract := extendedEraseVertex_eq_contract hc hd (fun f => (hY₁₂ f).symm)
      (fun f => discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) hbase₂
      (K₁ := b :: K₁.map ι) (K₂ := K₂.map ι ++ [M₁.flip b]) (u := a) (v := M₁.flip a) rfl rfl
      (congrArg List.tail hv₁) (congrArg List.tail hva)
      (ev := legPairing o₁ X a) (p := rfl) (Category.id_comp _).symm hψ₁ hψ₂
    have hnew : hollowVertex Y₂ (extendedEraseVertex hc hd (fun s e => signed s (X e))
          (legPairing o₁ X a) fun f => eqToHom (congrArg discSource (hY₁₂ f)).symm ≫
            discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) (M₂.face u) ≫
          eqToHom (p.trans (hw (T' := b :: K₁.map ι ++ (K₂.map ι ++ [M₁.flip b]))
            (by simp [hu, hflipu, hW]))) =
        turnList (leg M₁ o₁ X) [M₁.flip b] (M₁.flip a :: K₂.map ι)
            (K' := M₁.flip a :: (K₂.map ι ++ [M₁.flip b])) rfl rfl
            (eqToHom (discSource_eq_unit hn₂).symm ≫ ψ (M₁.face (M₁.flip a)) ≫ eqToHom q₂) ≫
          contractLeg (legPairing o₁ X a)
              (eqToHom (discSource_eq_unit hn₁).symm ≫ ψ (M₁.face a) ≫ eqToHom q₁) ▷
            listObj (leg M₁ o₁ X) (K₂.map ι ++ [M₁.flip b]) ≫
          (appIso (leg M₁ o₁ X) (b :: K₁.map ι) (K₂.map ι ++ [M₁.flip b])).inv := by
      rw [hollowVertex_of_eq _ hnu, hcontract]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
        eqToHom_trans, Category.comp_id]
    have h : (b :: K₁.map ι) ++ (K₂.map ι ++ [M₁.flip b]) =
        b :: (K₁.map ι ++ K₂.map ι) ++ [M₁.flip b] := by simp
    have halg := contract_turn_pair (leg M₁ o₁ X) (legPairing o₁ X a)
      (pairTo o₁ X (M₁.flip b) b)
      (eqToHom (discSource_eq_unit hn₁).symm ≫ ψ (M₁.face a) ≫ eqToHom q₁)
      (eqToHom (discSource_eq_unit hn₂).symm ≫ ψ (M₁.face (M₁.flip a)) ≫ eqToHom q₂) h
    have hread : ∀ {f₀ : F₁} {f₁ : F} (e : M₁.face (ι (base f₁)) = f₀) (hn : Y f₁ = none)
        (hn₀ : Y₁ f₀ = none) {A : C} (q : boundaryWord M₁ o₁ base₁ X f₀ = A),
        (eqToHom (discSource_eq_unit hn).symm ≫ restrictVertices hY ψ f₁) ≫
            eqToHom ((congrArg (boundaryWord M₁ o₁ base₁ X) e).trans q) =
          eqToHom (discSource_eq_unit hn₀).symm ≫ ψ f₀ ≫ eqToHom q := by
      intro f₀ f₁ e hn hn₀ A q
      subst e
      simp only [restrictVertices, Category.assoc, eqToHom_trans_assoc]
    rw [hread hFz hnz hn₁ q₁, hread hFz' hnz' hn₂ q₂, pairTo_flip o₁ X a] at hbun
    have hlhs : pendantVertex o₂ (fun e => X (hc.1.edgeMap e))
          (hollowVertex Y₂ (extendedEraseVertex hc hd (fun s e => signed s (X e))
            (legPairing o₁ X a) fun f => eqToHom (congrArg discSource (hY₁₂ f)).symm ≫
              discTurn M₁ (leg M₁ o₁ X) (hface f) (Y₁ f) (hdisc f) (ψ f)) (M₂.face u) ≫
            eqToHom p) ≫ eqToHom (hw hW) =
        nestContract (pairTo o₁ X (M₁.flip b) b) (legPairing o₁ X a)
            (eqToHom (discSource_eq_unit hn₁).symm ≫ ψ (M₁.face a) ≫ eqToHom q₁)
            (eqToHom (discSource_eq_unit hn₂).symm ≫ ψ (M₁.face (M₁.flip a)) ≫ eqToHom q₂) ≫
          (appIso (leg M₁ o₁ X) (K₁.map ι) (K₂.map ι)).inv := by
      refine hpend.trans (Eq.trans (congrArg (fun φ => turnList _ _ _ _ _ φ ≫ _) ?_) halg)
      rw [Category.assoc, eqToHom_trans]
      have hcast : ∀ {K K' : List D₁} (h : K = K') {φ : 𝟙_ C ⟶ listObj (leg M₁ o₁ X) K}
          {T : C} (v : 𝟙_ C ⟶ T) (e : T = listObj (leg M₁ o₁ X) K)
          (e' : T = listObj (leg M₁ o₁ X) K'), v ≫ eqToHom e = φ →
          v ≫ eqToHom e' = φ ≫ (castIso (leg M₁ o₁ X) h).hom := by
        intro K K' h φ T v e e' hv
        subst h hv e
        simp
      refine (hcast h _ (p.trans (hw (by simp [hu, hflipu, hW]))) _ hnew).trans ?_
      simp only [Category.assoc]
    rw [← hlhs] at hbun
    simp only [HasMergedCell.vertices, ↓reduceDIte, hollowVertex_of_eq _ hnz,
      hollowVertex_of_eq _ hnz', Category.assoc, eqToHom_trans] at hbun ⊢
    rw [reassoc_of% hbun]
    simp only [eqToHom_trans]
  · have hold : ι₂ (base₂ (M₂.face (ι' (base' f)))) ≠ (M₁.rot⁻¹ * M₁.flip) a := fun e => by
      have e' : base₂ (M₂.face (ι' (base' f))) = u :=
        hc.1.injective (e.trans (hab.trans hu.symm))
      exact hne f hf (by rw [← e', hc.2.2.2.2.1])
    have hoffa : M₁.face (ι₂ (base₂ (M₂.face (ι' (base' f))))) ≠ M₁.face (M₁.flip a) :=
      fun e => hold ((hc.new_iff _).1 (Or.inr e))
    obtain ⟨e₀, hword⟩ := exists_wordIso_eq_eqToHom (o := o₁) he ho hbase X
      (M.face (ιt (base' f)))
      fun x hx => by
        rw [← hM.walk_old f hf] at hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact hnm y
    have hsame : M₁.face (ι₂ (base₂ (M₂.face (ι' (base' f))))) =
        M₁.face (ι (base (M.face (ιt (base' f))))) := by
      rw [hM₂.base_old f hf, hM.base_old f hf, hιt]
    rw [hM₂.vertices_of_ne hg hY₂' _ _ _ hf, hM.vertices_of_ne hg hY' _ _ _ hf]
    simp only [extendedEraseVertex, dif_neg hold, restrictVertices, hword,
      discTurn_of_eq _ (hoff _ hoffa), Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have key : ∀ {f₀ f₁ : F₁} (e : f₀ = f₁) {A B : C} (p : A = discSource (Y₁ f₀))
        (q : boundaryWord M₁ o₁ base₁ X f₀ = B),
        eqToHom p ≫ ψ f₀ ≫ eqToHom q =
          eqToHom (p.trans (congrArg (fun f => discSource (Y₁ f)) e)) ≫ ψ f₁ ≫
            eqToHom ((congrArg (boundaryWord M₁ o₁ base₁ X) e).symm.trans q) := by
      intro f₀ f₁ e A B p q
      subst e
      rfl
    exact key hsame _ _

end ShortProofs.TuraevViroExtended
