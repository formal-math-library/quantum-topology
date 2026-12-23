/-
The erasure of a vertex commutes with isomorphisms of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.StringNet.ExtendedVertexNet
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.VertexLoops

/-!
# Erasing corresponding vertices

When isomorphisms of two decompositions and of the decompositions with corresponding vertices of
valency two erased commute with the darts below, bundling the strands commutes with renaming the
coloured graphs.

## Main results

* `relabelNet_extendedEraseVertexNet`: the square commutes.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Products over blocks along maps of the indices, when corresponding blocks agree. -/
theorem blockMap_eqToHom_map {L L₂ L' L₂' : Type t} (p : L → L₂) (p' : L' → L₂') {A : L → C}
    {B : L' → C} {A₂ : L₂ → C} {B₂ : L₂' → C} (hA : ∀ y, A y = A₂ (p y))
    (hB : ∀ x, B x = B₂ (p' x)) {s : L' → List L} {s₂ : L₂' → List L₂}
    (hs : ∀ x, (s x).map p = s₂ (p' x)) (g : ∀ x, listObj A (s x) ⟶ B x)
    (g₂ : ∀ x, listObj A₂ (s₂ x) ⟶ B₂ x)
    (hg : ∀ x, g x ≫ eqToHom (hB x) = eqToHom (listObj_eq_of_map hA (hs x)) ≫ g₂ (p' x)) :
    ∀ (l : List L') (a : listObj A (l.flatMap s) = listObj A₂ ((l.map p').flatMap s₂))
      (b : listObj B l = listObj B₂ (l.map p')),
      blockMap s g l ≫ eqToHom b = eqToHom a ≫ blockMap s₂ g₂ (l.map p')
  | [], a, b => by
    change 𝟙 _ ≫ eqToHom b = eqToHom a ≫ 𝟙 _
    simp
    rfl
  | x :: l, a, b => by
    have hfl : (l.flatMap s).map p = (l.map p').flatMap s₂ := by
      rw [List.map_flatMap, List.flatMap_map]
      exact congrArg (fun t => List.flatMap t l) (funext hs)
    have ha := listObj_eq_of_map hA hfl
    have hb : listObj B l = listObj B₂ (l.map p') := listObj_eq_of_map hB rfl
    have ih := blockMap_eqToHom_map p p' hA hB hs g g₂ hg l ha hb
    change ((appIso A (s x) (l.flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g l)) ≫ eqToHom b =
      eqToHom a ≫ (appIso A₂ (s₂ (p' x)) ((l.map p').flatMap s₂)).hom ≫
        (g₂ (p' x) ⊗ₘ blockMap s₂ g₂ (l.map p'))
    rw [eqToHom_tensorObj (hB x) hb, Category.assoc, tensorHom_comp_tensorHom, hg, ih,
      ← tensorHom_comp_tensorHom, ← eqToHom_tensorObj (listObj_eq_of_map hA (hs x)) ha]
    have key : ∀ (W₁ : List L₂) (h₁ : (s x).map p = W₁) (W₂ : List L₂)
        (h₂ : (l.flatMap s).map p = W₂)
        (a : listObj A (s x ++ l.flatMap s) = listObj A₂ (W₁ ++ W₂))
        (c : listObj A (s x) ⊗ listObj A (l.flatMap s) = listObj A₂ W₁ ⊗ listObj A₂ W₂),
        (appIso A (s x) (l.flatMap s)).hom ≫ eqToHom c =
          eqToHom a ≫ (appIso A₂ W₁ W₂).hom := by
      rintro _ rfl _ rfl a c
      rw [appIso_hom_map p hA _ _ a c.symm]
      simp
    rw [reassoc_of% key _ (hs x) _ hfl a _]

variable [RightRigidCategory C]
  {D V E F D' V' E' F' P Q G H P' Q' G' H' : Type t} [Finite D] [Finite D'] [Finite P] [Finite P']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {N : CombinatorialMapB P Q G H} {N' : CombinatorialMapB P' Q' G' H'}
  (R : CellRelabel M N) (R' : CellRelabel M' N') {ι : D' → D} {d : D} {κ : P' → P}
  (hd : ∀ x, R.dart (ι x) = κ (R'.dart x))
  {o : Orientation M} {o' : Orientation M'} {u : Orientation N} {u' : Orientation N'}
  (ho : ∀ x, o.1 x = u.1 (R.dart x)) (ho' : ∀ x, o'.1 x = u'.1 (R'.dart x))

include hd in
omit [RightRigidCategory C] in
/-- Corresponding sides are merged alike. -/
theorem isMerged_relabel (x : D') :
    isMerged M ι d x = isMerged N κ (R.dart d) (R'.dart x) := by
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, ← hd, ← R.map_rot,
    ← R.map_flip, ← R.map_flip, R.dart.apply_eq_iff_eq, R.dart.apply_eq_iff_eq]

include hd in
/-- The sides under corresponding sides correspond. -/
theorem map_sides_relabel (x : D') :
    (sides M (isMerged M ι d x) (ι x)).map R.dart =
      sides N (isMerged N κ (R.dart d) (R'.dart x)) (κ (R'.dart x)) := by
  rw [isMerged_relabel R R' hd, ← hd]
  cases isMerged N κ (R.dart d) (R'.dart x)
  · rfl
  · show [R.dart (ι x), R.dart ((M.rot⁻¹ * M.flip) (ι x))] = _
    rw [equiv_next R.map_rot R.map_flip]
    rfl

include hd ho' in
omit [RightRigidCategory C] in
/-- The colours of corresponding merged edges. -/
theorem eraseVertexColour_relabel (X : E → C) (e : E') :
    eraseVertexColour M ι d o' X e =
      eraseVertexColour N κ (R.dart d) u' (fun g => X (R.edge.symm g)) (R'.edge e) := by
  have hp : posDart N' u' (R'.edge e) = R'.dart (posDart M' o' e) := by
    rw [← edge_posDart M' o' e, R'.map_edge, edge_posDart]
    exact posDart_edge_of_pos N' u' (by rw [← ho', apply_posDart])
  have he : ∀ y, R.edge.symm (N.edge (R.dart y)) = M.edge y := fun y =>
    R.edge.symm_apply_eq.2 (R.map_edge y).symm
  simp only [eraseVertexColour, hp, ← hd, ← equiv_next R.map_rot R.map_flip, he]
  rw [isMerged_relabel R R' hd]

include hd ho ho' in
/-- The legs at corresponding sides are bundled alike. -/
theorem legIso_relabel (h : M.IsVertexErasure M' ι d) (h' : N.IsVertexErasure N' κ (R.dart d))
    (hι : ∀ x, o'.1 x = o.1 (ι x)) (hκ : ∀ x, u'.1 x = u.1 (κ x)) (X : E → C) (x : D')
    (a : listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) =
      listObj (leg N u fun g => X (R.edge.symm g))
        (sides N (isMerged N κ (R.dart d) (R'.dart x)) (κ (R'.dart x))))
    (b : leg M' o' (eraseVertexColour M ι d o' X) x =
      leg N' u' (eraseVertexColour N κ (R.dart d) u' fun g => X (R.edge.symm g)) (R'.dart x)) :
    (legIso h hι X x).hom ≫ eqToHom b =
      eqToHom a ≫ (legIso h' hκ (fun g => X (R.edge.symm g)) (R'.dart x)).hom := by
  have he : ∀ y, R.edge.symm (N.edge (R.dart y)) = M.edge y := fun y =>
    R.edge.symm_apply_eq.2 (R.map_edge y).symm
  have hleg : ∀ y, leg N u (fun g => X (R.edge.symm g)) (R.dart y) = leg M o X y := fun y => by
    simp only [leg, he, ho]
  have key : ∀ (m n : Bool) (hm : isMerged M ι d x = m) (hn : o'.1 x = n)
      (hm' : isMerged N κ (R.dart d) (R'.dart x) = m) (hn' : u'.1 (R'.dart x) = n)
      (a : listObj (leg M o X) (sides M m (ι x)) =
        listObj (leg N u fun g => X (R.edge.symm g)) (sides N m (κ (R'.dart x))))
      (b : signed n (eraseVertexColour M ι d o' X (M'.edge x)) =
        signed n (eraseVertexColour N κ (R.dart d) u' (fun g => X (R.edge.symm g))
          (N'.edge (R'.dart x)))),
      (legIsoAux h hι X x m n hm hn).hom ≫ eqToHom b =
        eqToHom a ≫ (legIsoAux h' hκ (fun g => X (R.edge.symm g)) (R'.dart x) m n hm' hn').hom := by
    intro m n hm hn hm' hn'
    have h₁ : leg M o X (ι x) = leg N u (fun g => X (R.edge.symm g)) (κ (R'.dart x)) := by
      rw [← hd, hleg]
    have h₂ : leg M o X ((M.rot⁻¹ * M.flip) (ι x)) =
        leg N u (fun g => X (R.edge.symm g)) ((N.rot⁻¹ * N.flip) (κ (R'.dart x))) := by
      rw [← hd, ← equiv_next R.map_rot R.map_flip, hleg]
    have e₁ : X (M.edge (ι x)) = X (R.edge.symm (N.edge (κ (R'.dart x)))) := by rw [← hd, he]
    have e₂ : X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) =
        X (R.edge.symm (N.edge ((N.rot⁻¹ * N.flip) (κ (R'.dart x))))) := by
      rw [← hd, ← equiv_next R.map_rot R.map_flip, he]
    cases m with
    | false =>
      intro a b
      have k : ∀ (A A' : C) (hA : A = A') (Z Z' : C) (c : A = Z) (c' : A' = Z') (b : Z = Z')
          (a : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C),
          ((ρ_ A).hom ≫ eqToHom c) ≫ eqToHom b = eqToHom a ≫ (ρ_ A').hom ≫ eqToHom c' := by
        rintro A _ rfl Z Z' c c' b a
        subst c b
        simp
      have c : leg M o X (ι x) = signed n (eraseVertexColour M ι d o' X (M'.edge x)) := by
        rw [eraseVertexColour_edge_of_isMerged_eq_false h X hm, ← hn, hι]
      exact k _ _ h₁ _ _ c (h₁.symm.trans (c.trans b)) b a
    | true =>
      cases n with
      | true =>
        intro a b
        have k : ∀ (A A' : C) (hA : A = A') (B B' : C) (hB : B = B') (Z Z' : C) (c : A ⊗ B = Z)
            (c' : A' ⊗ B' = Z') (b : Z = Z') (a : A ⊗ (B ⊗ 𝟙_ C) = A' ⊗ (B' ⊗ 𝟙_ C)),
            (A ◁ (ρ_ B).hom ≫ eqToHom c) ≫ eqToHom b =
              eqToHom a ≫ A' ◁ (ρ_ B').hom ≫ eqToHom c' := by
          rintro A _ rfl B _ rfl Z Z' c c' b a
          subst c b
          simp
        have c : leg M o X (ι x) ⊗ leg M o X ((M.rot⁻¹ * M.flip) (ι x)) =
            signed true (eraseVertexColour M ι d o' X (M'.edge x)) := by
          rw [eraseVertexColour_edge_of_pos X hm hn, leg, leg,
            apply_faceStep_of_isMerged h hι hm, ← hι, hn]
          rfl
        exact k _ _ h₁ _ _ h₂ _ _ c ((congrArg₂ (fun A B : C => A ⊗ B) h₁ h₂).symm.trans
          (c.trans b)) b a
      | false =>
        intro a b
        have k : ∀ (A A' : C) (hA : A = A') (B B' : C) (hB : B = B') (U U' : C) (hU : U = U')
            (S S' : C) (hS : S = S') (Z Z' : C)
            (c : A ⊗ B = (Sᘁ : C) ⊗ (Uᘁ : C)) (c' : A' ⊗ B' = (S'ᘁ : C) ⊗ (U'ᘁ : C))
            (f : ((U ⊗ S)ᘁ : C) = Z) (f' : ((U' ⊗ S')ᘁ : C) = Z') (b : Z = Z')
            (a : A ⊗ (B ⊗ 𝟙_ C) = A' ⊗ (B' ⊗ 𝟙_ C)),
            (A ◁ (ρ_ B).hom ≫ eqToHom c ≫ (rightDualTensorIso U S).inv ≫ eqToHom f) ≫
                eqToHom b =
              eqToHom a ≫ A' ◁ (ρ_ B').hom ≫ eqToHom c' ≫ (rightDualTensorIso U' S').inv ≫
                eqToHom f' := by
          rintro A _ rfl B _ rfl U _ rfl S _ rfl Z Z' c c' f f' b a
          subst f b
          simp
        exact k _ _ h₁ _ _ h₂ _ _ e₂ _ _ e₁ _ _
          (by rw [leg, leg, apply_faceStep_of_isMerged h hι hm, ← hι, hn]; rfl)
          (by rw [leg, leg, apply_faceStep_of_isMerged h' hκ hm', ← hκ, hn']; rfl)
          (by rw [eraseVertexColour_edge_of_neg h X hm hn]; rfl)
          (by rw [eraseVertexColour_edge_of_neg h' (fun g => X (R.edge.symm g)) hm' hn']; rfl) b a
  have cast : ∀ (m n : Bool) (hm : isMerged N κ (R.dart d) (R'.dart x) = m)
      (hn : u'.1 (R'.dart x) = n) (a₁ : _ = listObj (leg N u fun g => X (R.edge.symm g))
        (sides N m (κ (R'.dart x)))) (b₁ : signed n _ = _),
      eqToHom a₁ ≫ (legIsoAux h' hκ (fun g => X (R.edge.symm g)) (R'.dart x) m n hm hn).hom ≫
          eqToHom b₁ =
        (legIso h' hκ (fun g => X (R.edge.symm g)) (R'.dart x)).hom := by
    rintro _ _ rfl rfl a₁ b₁
    simp [legIso]
  refine Eq.trans ?_ (congrArg (eqToHom a ≫ ·) (cast _ _ (isMerged_relabel R R' hd x).symm
    (ho' x).symm (by rw [isMerged_relabel R R' hd x]) (by rw [ho'])))
  have hc : signed (o'.1 x) (eraseVertexColour M ι d o' X (M'.edge x)) =
      signed (o'.1 x) (eraseVertexColour N κ (R.dart d) u' (fun g => X (R.edge.symm g))
        (N'.edge (R'.dart x))) := by
    rw [eraseVertexColour_relabel R R' hd ho', R'.map_edge]
  have := key _ _ rfl rfl (isMerged_relabel R R' hd x).symm (ho' x).symm
    (a.trans (by rw [isMerged_relabel R R' hd x])) hc
  rw [← Category.assoc (eqToHom a), eqToHom_trans, ← reassoc_of% this]
  simp [legIso]

section Net

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] {base : F → D} {base' : F' → D'}
  {bn : H → P} {bn' : H' → P'} {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  {W : H → Option (Center C)} {W' : H' → Option (Center C)}

include hd ho ho' in
/-- **Renaming commutes with the erasure of corresponding vertices.** -/
theorem relabelNet_extendedEraseVertexNet (h : M.IsVertexErasure M' ι d)
    (h' : N.IsVertexErasure N' κ (R.dart d)) (hι : ∀ x, o'.1 x = o.1 (ι x))
    (hκ : ∀ x, u'.1 x = u.1 (κ x)) (hb : ∀ f, R.dart (base f) = bn (R.face f))
    (hb' : ∀ f, R'.dart (base' f) = bn' (R'.face f))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbn : ∀ f, bn (N.face (κ (bn' f))) = κ (bn' f)) (hbase' : ∀ f, M'.face (base' f) = f)
    (hbn' : ∀ f, N'.face (bn' f) = f) (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
    (hW : ∀ f, W (N.face (κ (bn' f))) = W' f) (hZ : ∀ f, Y f = W (R.face f))
    (hZ' : ∀ f, Y' f = W' (R'.face f)) (x : extendedSpace k C M o base Y) :
    relabelNet R' hZ' ho' hb' k (extendedEraseVertexNet k h hι hbase hbase' hY x) =
      extendedEraseVertexNet k h' hκ hbn hbn' hW (relabelNet R hZ ho hb k x) := by
  suffices key : relabelNet R' hZ' ho' hb' k ∘ₗ extendedEraseVertexNet k h hι hbase hbase' hY =
      extendedEraseVertexNet k h' hκ hbn hbn' hW ∘ₗ relabelNet R hZ ho hb k from
    LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedEraseVertexNet_mk, relabelNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun g => ?_) _ _ fun f q => ?_
  · rw [eraseVertexColour_relabel R R' hd ho', Equiv.apply_symm_apply]
  obtain ⟨f, rfl⟩ := R'.face.surjective f
  have hface : R.face (M.face (ι (base' f))) = N.face (κ (bn' (R'.face f))) := by
    rw [R.map_face, hd, hb']
  have hw : (walk M' (base' f)).map R'.dart = walk N' (bn' (R'.face f)) := by
    rw [map_walk_equiv R'.map_rot R'.map_flip, hb']
  simp only [relabelVertices, restrictVertices, Category.assoc]
  have hv : ∀ g (e : g = M.face (ι (base' f))) (a : discSource (Y g) = discSource (Y
      (M.face (ι (base' f))))) (b : boundaryWord M o base X (M.face (ι (base' f))) =
      boundaryWord M o base X g), ψ g = eqToHom a ≫ ψ (M.face (ι (base' f))) ≫ eqToHom b := by
    rintro _ rfl a b
    simp
  have hv' : ∀ g (e : g = f) {S T : C} (a : S = discSource (Y' g))
      (b : boundaryWord M' o' base' (eraseVertexColour M ι d o' X) g = T)
      (a' : S = discSource (Y' f))
      (b' : boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f = T),
      eqToHom a ≫ eqToHom (congrArg discSource (hY g)).symm ≫ ψ (M.face (ι (base' g))) ≫
          (wordIso h hι hbase X g).hom ≫ eqToHom b =
        eqToHom a' ≫ eqToHom (congrArg discSource (hY f)).symm ≫ ψ (M.face (ι (base' f))) ≫
          (wordIso h hι hbase X f).hom ≫ eqToHom b' := by
    rintro _ rfl S T a b a' b'
    rfl
  simp only [eqToHom_trans]
  rw [hv' _ (R'.face.symm_apply_apply f) _ _ (congrArg discSource (by rw [hZ'])) (by
      rw [← boundaryWord_relabel R' ho' hb' _ (R'.face f)] at q
      exact (congrArg (boundaryWord M' o' base' (eraseVertexColour M ι d o' X))
        (R'.face.symm_apply_apply f).symm).trans q),
    hv (R.face.symm (N.face (κ (bn' (R'.face f))))) (R.face.symm_apply_eq.2 hface.symm)
      (by rw [R.face.symm_apply_eq.2 hface.symm]) (by rw [R.face.symm_apply_eq.2 hface.symm])]
  simp only [Category.assoc, eqToHom_trans_assoc]
  refine congrArg (eqToHom _ ≫ ·) (congrArg (ψ _ ≫ ·) ?_)
  have hword : walk N (bn (N.face (κ (bn' (R'.face f))))) =
      ((walk M' (base' f)).map R'.dart).flatMap
        fun y => sides N (isMerged N κ (R.dart d) y) (κ y) := by
    rw [hbn, walk_eq_flatMap_sides h', hw]
  have hblock := blockMap_eqToHom_map (C := C) R.dart R'.dart (A := leg M o X)
    (B := leg M' o' (eraseVertexColour M ι d o' X)) (A₂ := leg N u fun g => X (R.edge.symm g))
    (B₂ := leg N' u' (eraseVertexColour N κ (R.dart d) u' fun g => X (R.edge.symm g)))
    (fun y => by simp only [leg]; rw [ho, ← R.map_edge, Equiv.symm_apply_apply])
    (fun y => by simp only [leg]; rw [ho', ← R'.map_edge, eraseVertexColour_relabel R R' hd ho'])
    (map_sides_relabel R R' hd) (fun y => (legIso h hι X y).hom)
    (fun y => (legIso h' hκ (fun g => X (R.edge.symm g)) y).hom)
    (fun y => legIso_relabel R R' hd ho ho' h h' hι hκ X y _ _) (walk M' (base' f))
  have fin : ∀ (Lw : List P') (hL : (walk M' (base' f)).map R'.dart = Lw)
      (c : listObj (leg N u fun g => X (R.edge.symm g)) (walk N (bn (N.face (κ (bn' (R'.face f))))))
        = listObj (leg N u fun g => X (R.edge.symm g))
          (Lw.flatMap fun y => sides N (isMerged N κ (R.dart d) y) (κ y)))
      (p : boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f = listObj (leg N' u'
        (eraseVertexColour N κ (R.dart d) u' fun g => X (R.edge.symm g))) Lw) (r),
      (wordIso h hι hbase X f).hom ≫ eqToHom p = eqToHom r ≫ eqToHom c ≫
        Autonomous.blockMap (fun y => sides N (isMerged N κ (R.dart d) y) (κ y))
          (fun y => (legIso h' hκ (fun g => X (R.edge.symm g)) y).hom) Lw := by
    rintro _ rfl c p r
    rw [wordIso, Iso.trans_hom, blockIso_hom, Category.assoc,
      hblock (((congrArg (listObj (leg M o X)) ((congrArg (walk M) (hbase f)).trans
        (walk_eq_flatMap_sides h (base' f)))).symm.trans (r.trans c))) p]
    simp only [castIso, eqToIso.hom, eqToHom_trans_assoc]
  refine (fin _ hw (congrArg (listObj _) ((congrArg (walk N) (hbn _)).trans
    (walk_eq_flatMap_sides h' _))) _ ?_).trans ?_
  · exact (congrArg (boundaryWord M o base X) (R.face.symm_apply_eq.2 hface.symm)).symm.trans
      (boundaryWord_relabel R ho hb X _)
  · simp only [wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom]

end Net

end ShortProofs.TuraevViroExtended
