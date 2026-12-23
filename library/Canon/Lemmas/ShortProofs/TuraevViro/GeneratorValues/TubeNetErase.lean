/-
An edge away from two discs erased under a tube, on coloured graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves

/-!
# An edge erased under a tube

The insertion of a tube between two discs commutes on coloured graphs with the erasure of an edge
between two other 2-cells.

## Main results

* `tubeNet_extendedEraseEdgeNet`: the square commutes.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours contract_map)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f g : F} {f' g' : F'}
  {o : Orientation M} {o' : Orientation M'} (h : f ≠ g) (h' : f' ≠ g')
  {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- A vertex away from the tube read at its 2-cell below. -/
theorem exists_tubeVertices_eq (Y : F → Option (Center C)) (hf : Y f = some z₁)
    (hg : Y g = some z₂) (X : E ⊕ PUnit.{t + 1} → C)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    {a : {a : F // a ≠ g}} {c : F} (hc : a.1 = c) (hne : c ≠ f) :
    ∃ p q, tubeVertices o h Y k hf hg π X φ a = eqToHom p ≫ φ c ≫ eqToHom q := by
  subst hc
  exact ⟨_, _, tubeVertices_of_ne k o h Y hf hg π X φ fun e => hne (congrArg Subtype.val e)⟩

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (Y' : F' → Option (Center C))

omit [IsSpherical C] in
/-- **An edge away from the two discs erased under the tube.** -/
theorem tubeNet_extendedEraseEdgeNet (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (hif : ι (base'.1 f') = base.1 f) (hig : ι (base'.1 g') = base.1 g)
    (hdf : M.face d ≠ f ∧ M.face (M.flip d) ≠ f) (hdg : M.face d ≠ g ∧ M.face (M.flip d) ≠ g)
    (hf : Y' (hc.1.faceMap f) = some z₁) (hg : Y' (hc.1.faceMap g) = some z₂)
    (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
    (hd : leftDualColours Y' (hc.1.faceMap (M.face d)) = none)
    (hdt : leftDualColours (tubeColours f' g' Y')
      ((EraseCompatible.tube hc h h' hif hig hdf hdg).1.faceMap
        ((tubeMap M base h).face (Sum.inl d))) = none)
    (hcol : ∀ a, discSource (leftDualColours (tubeColours f' g' Y')
        ((EraseCompatible.tube hc h h' hif hig hdf hdg).1.faceMap a)) =
      discSource (leftDualColours (tubeColours f g fun c => Y' (hc.1.faceMap c)) a))
    (x : extendedSpace k C M o base.1 (leftDualColours fun c => Y' (hc.1.faceMap c))) :
    extendedEraseEdgeNet k (Y' := leftDualColours (tubeColours f' g' Y'))
        (EraseCompatible.tube hc h h' hif hig hdf hdg) hdt
        (extendedPrecomp (fun a => eqToHom (hcol a))
          (tubeNet o h (fun c => Y' (hc.1.faceMap c)) k hf hg π r x)) =
      tubeNet o' h' Y' k hf' hg' π r
        (extendedEraseEdgeNet k (Y' := leftDualColours Y') hc hd x) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hT := EraseCompatible.tube hc h h' hif hig hdf hdg
  let L := extendedEraseEdgeNet k (Y' := leftDualColours (tubeColours f' g' Y')) hT hdt ∘ₗ
    extendedPrecomp (fun a => eqToHom (hcol a))
  suffices key : L ∘ₗ tubeNet o h (fun c => Y' (hc.1.faceMap c)) k hf hg π r =
      tubeNet o' h' Y' k hf' hg' π r ∘ₗ
        extendedEraseEdgeNet k (Y' := leftDualColours Y') hc hd from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  refine (congrArg L (tubeNet_mk o h (fun c => Y' (hc.1.faceMap c)) k hf hg π r X ψ)).trans
    ((map_sum L _ _).trans (Eq.trans ?_ ((congrArg (tubeNet o' h' Y' k hf' hg' π r)
      (extendedEraseEdgeNet_mk k hc hd X ψ)).trans
        (tubeNet_mk o' h' Y' k hf' hg' π r _ _)).symm))
  refine Finset.sum_congr rfl fun κ _ =>
    (map_smul L (r.1 κ ^ 2) _).trans (congrArg (r.1 κ ^ 2 • ·) ?_)
  refine ((congrArg (extendedEraseEdgeNet k hT hdt) (extendedPrecomp_mk _ _ _)).trans
    (extendedEraseEdgeNet_mk k hT hdt _ _)).trans ?_
  have hX : (fun e => Sum.elim X (fun _ => κ.out) (hT.1.edgeMap e)) =
      Sum.elim (fun e => X (hc.1.edgeMap e)) fun _ => κ.out := funext fun e => by
    obtain ⟨z, rfl⟩ := (tubeMap M' base' h').edge_surjective e
    rw [hT.1.edgeMap_edge]
    rcases z with z | z
    · show X (M.edge (ι z)) = X (hc.1.edgeMap (M'.edge z))
      rw [hc.1.edgeMap_edge]
    · rfl
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun a q => ?_
  by_cases ha : a = ⟨f', h'⟩
  · subst ha
    have hne : ι (base'.1 f') ≠ (M.rot⁻¹ * M.flip) d := fun e => hdf.1 (by
      rw [← base.2 f, ← hif, e]
      exact (face_iterate M d 1).symm)
    have hnet : Sum.map ι id ((tubeBase M' base' h').1 ⟨f', h'⟩) ≠
        ((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl d) := by
      rw [tubeMap_step, tubeStep_inl M base h]
      split_ifs
      exacts [Sum.inl_ne_inr, Sum.inl_ne_inr, fun e => hne (Sum.inl_injective e)]
    have hleg : ∀ z, leg M o X (ι z) = leg M' o' (fun e => X (hc.1.edgeMap e)) z := fun z => by
      simp only [leg, hc.2.1, hc.1.edgeMap_edge]
    have hwalk : ∀ c c', ι (base'.1 c') = base.1 c → M.face d ≠ c →
        (walk M (base.1 c)).map (leg M o X) =
          (walk M' (base'.1 c')).map (leg M' o' fun e => X (hc.1.edgeMap e)) :=
      fun c c' hcc h₁ => by
      have hx : ι (base'.1 c') ≠ (M.rot⁻¹ * M.flip) d := fun e => h₁ (by
        rw [← base.2 c, ← hcc, e]
        exact (face_iterate M d 1).symm)
      have hw := hc.map_walk_old c' hx
      rw [hcc, base.2] at hw
      rw [← hw, List.map_map]
      exact List.map_congr_left fun z _ => hleg z
    have hv : ∀ c c', ι (base'.1 c') = base.1 c → M.face d ≠ c → ∃ p q,
        extendedEraseVertex hc hd (fun b e => signed b (X e)) (legPairing o X d) ψ c' =
          eqToHom p ≫ ψ c ≫ eqToHom q := fun c c' hcc h₁ => by
      have hx : ι (base'.1 c') ≠ (M.rot⁻¹ * M.flip) d := fun e => h₁ (by
        rw [← base.2 c, ← hcc, e]
        exact (face_iterate M d 1).symm)
      simp only [extendedEraseVertex, dif_neg hx]
      exact exists_eqToHom_congr ψ ((congrArg M.face hcc).trans (base.2 c)) _ _
    obtain ⟨p₁, q₁, e₁⟩ := tubeVertices_congr k o o' h h' (fun c => Y' (hc.1.faceMap c)) Y'
      hf hg hf' hg' π (Sum.elim X fun _ => κ.out)
      (Sum.elim (fun e => X (hc.1.edgeMap e)) fun _ => κ.out)
      (hwalk f f' hif hdf.1) (hwalk g g' hig hdg.1) rfl ψ _
      (hv f f' hif hdf.1) (hv g g' hig hdg.1)
    simp only [extendedEraseVertex, dif_neg hnet]
    have hfc : (tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 ⟨f', h'⟩)) =
        ⟨f, h⟩ := by
      refine Eq.trans (congrArg (tubeMap M base h).face (congrArg Sum.inl hif)) ?_
      exact (tubeBase M base h).2 ⟨f, h⟩
    obtain ⟨p₀, q₀, e₀⟩ := exists_eqToHom_congr (fun b => eqToHom (hcol b) ≫
      tubeVertices o h (fun c => Y' (hc.1.faceMap c)) k hf hg π (Sum.elim X fun _ => κ.out) ψ b)
      hfc _ _
    refine (congrArg (· ≫ eqToHom q) e₀).trans (Eq.trans ?_ e₁.symm)
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · have hac : a.1 ≠ f' := fun e => ha (Subtype.ext e)
    have hag : M.face (ι (base'.1 a.1)) ≠ g := fun e => by
      refine a.2 (Eq.trans ?_ ((congrArg hc.1.faceMap e).trans ?_))
      · exact (hc.faceMap_face_base' a.1).symm
      · conv_lhs => rw [← base.2 g, ← hig]
        exact hc.faceMap_face_base' g'
    have haf : M.face (ι (base'.1 a.1)) ≠ f := fun e => by
      refine hac (Eq.trans ?_ ((congrArg hc.1.faceMap e).trans ?_))
      · exact (hc.faceMap_face_base' a.1).symm
      · conv_lhs => rw [← base.2 f, ← hif]
        exact hc.faceMap_face_base' f'
    have hstep : ((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl d) =
        Sum.inl ((M.rot⁻¹ * M.flip) d) := by
      rw [tubeMap_step]
      exact iterate_tubeStep_of_ne M base h hdf.1 hdg.1 1
    refine Eq.trans ?_ (tubeVertices_of_ne k o' h' Y' hf' hg' π _ _ ha).symm
    by_cases hx : ι (base'.1 a.1) = (M.rot⁻¹ * M.flip) d
    · have hxt : Sum.map ι id ((tubeBase M' base' h').1 a) =
          ((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl d) :=
        (congrArg Sum.inl hx).trans hstep.symm
      simp only [extendedEraseVertex, dif_pos hx, dif_pos hxt, eraseVertex]
      have hfl : leftDualColours Y' (hc.1.faceMap (M.face (M.flip d))) = none := by
        rw [hc.faceMap_face_flip]; exact hd
      have hflt : leftDualColours (tubeColours f' g' Y')
          (hT.1.faceMap ((tubeMap M base h).face ((tubeMap M base h).flip (Sum.inl d)))) =
            none := by
        rw [hT.faceMap_face_flip]; exact hdt
      have hz : ∀ z, M.face z ≠ f → M.face z ≠ g → ∀ (hn : leftDualColours Y'
          (hc.1.faceMap (M.face z)) = none)
          (hnt : leftDualColours (tubeColours f' g' Y')
            (hT.1.faceMap ((tubeMap M base h).face (Sum.inl z))) = none) {W : C}
          (w : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
            (Sum.elim X fun _ => κ.out) ((tubeMap M base h).face (Sum.inl z)) = W),
          ∃ e, hollowVertex (fun c => leftDualColours (tubeColours f' g' Y') (hT.1.faceMap c))
            (fun b => eqToHom (hcol b) ≫ tubeVertices o h (fun c => Y' (hc.1.faceMap c)) k hf hg π
              (Sum.elim X fun _ => κ.out) ψ b) ((tubeMap M base h).face (Sum.inl z)) ≫ eqToHom w =
            hollowVertex (fun c => leftDualColours Y' (hc.1.faceMap c)) ψ (M.face z) ≫
              eqToHom e := by
        intro z h₁ h₂ hn hnt W w
        have hval : ((tubeMap M base h).face (Sum.inl z)).1 = M.face z := by
          show (tubeFace M h (Sum.inl z)).1 = _
          rw [coe_tubeFace, Sum.elim_inl, if_neg h₂]
        obtain ⟨p, q', e⟩ := exists_tubeVertices_eq k h π (fun c => Y' (hc.1.faceMap c)) hf hg
          (Sum.elim X fun _ => κ.out) ψ hval h₁
        refine ⟨q'.trans w, ?_⟩
        rw [hollowVertex_of_eq (Y := fun c => leftDualColours (tubeColours f' g' Y')
            (hT.1.faceMap c)) _ hnt,
          hollowVertex_of_eq (Y := fun c => leftDualColours Y' (hc.1.faceMap c)) _ hn, e]
        simp only [Category.assoc, eqToHom_trans_assoc]
        exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
      obtain ⟨e₁, h₁⟩ := hz d hdf.1 hdg.1 hd hdt
        (congrArg (listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (Sum.elim X fun _ => κ.out))) hT.walk_face)
      obtain ⟨e₂, h₂⟩ := hz (M.flip d) hdf.2 hdg.2 hfl hflt
        (congrArg (listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (Sum.elim X fun _ => κ.out))) hT.walk_face_flip)
      refine (congrArg (fun u : _ ⟶ _ => (eqToHom _ ≫ u) ≫ eqToHom q) (congrArg₂
        (fun u v => v ≫ contractLeg (legPairing (tubeOrientation base o h)
          (Sum.elim X fun _ => κ.out) (Sum.inl d)) u ▷ _ ≫ _)
        h₁ h₂)).trans ?_
      have hA : ∀ z, leg M o X z =
          leg (tubeMap M base h) (tubeOrientation base o h) (Sum.elim X fun _ => κ.out)
            (Sum.inl z) := fun _ => rfl
      have ht : ∀ z, M.face z ≠ f → M.face z ≠ g → (walk M z).tail.map Sum.inl =
          (walk (tubeMap M base h) (Sum.inl z)).tail := fun z u v => by
        rw [walk_tubeMap_inl h u v, List.map_tail]
      have key := contract_map hA (x := d) (y := M.flip d)
        (y' := (tubeMap M base h).flip (Sum.inl d))
        (l₂' := (walk (tubeMap M base h) ((tubeMap M base h).flip (Sum.inl d))).tail) rfl rfl
        (ht d hdf.1 hdg.1)
        (ht (M.flip d) hdf.2 hdg.2) (ev := legPairing o X d)
        (ev' := legPairing (tubeOrientation base o h) (Sum.elim X fun _ => κ.out) (Sum.inl d))
        (Category.id_comp _).symm
        (hollowVertex (fun c => leftDualColours Y' (hc.1.faceMap c)) ψ (M.face d) ≫
          (castIso _ hc.walk_face).hom)
        (hollowVertex (fun c => leftDualColours Y' (hc.1.faceMap c)) ψ (M.face (M.flip d)) ≫
          (castIso _ hc.walk_face_flip).hom)
        (listObj_eq_of_map hA (by rw [List.map_cons, ht d hdf.1 hdg.1]))
        (listObj_eq_of_map hA (by rw [List.map_cons, ht _ hdf.2 hdg.2]; rfl))
        (listObj_eq_of_map hA (by rw [List.map_append, ht _ hdf.1 hdg.1, ht _ hdf.2 hdg.2]; rfl))
      simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans] at key ⊢
      rw [← reassoc_of% key]
      simp only [eqToHom_trans]
      have tidy : ∀ {S U A B B' W₀ W W₁ T : C} (φ : A ⟶ B) (b : B = B') (K : B' ⟶ W₀)
          (L : W₀ ⟶ W) (a : S = A) (c : W = T) (a₁ : S = U) (a₂ : U = A) (c₁ : W = W₁)
          (c₂ : W₁ = T), eqToHom a ≫ φ ≫ eqToHom b ≫ K ≫ L ≫ eqToHom c =
            eqToHom a₁ ≫ (eqToHom a₂ ≫ φ ≫ eqToHom b ≫ K ≫ L ≫ eqToHom c₁) ≫ eqToHom c₂ := by
        intro S U A B B' W₀ W W₁ T φ b K L a c a₁ a₂ c₁ c₂
        subst b a₁ a c₁ c
        simp
      exact tidy _ _ _ _ _ _ _ _ _ _
    · have hxt : Sum.map ι id ((tubeBase M' base' h').1 a) ≠
          ((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl d) :=
        fun e => hx (Sum.inl_injective ((e.trans hstep) : (Sum.inl _ : D ⊕ Bool) = _))
      simp only [extendedEraseVertex, dif_neg hx, dif_neg hxt]
      have hval : ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))).1 =
          M.face (ι (base'.1 a.1)) := by
        show (tubeFace M h (Sum.inl (ι (base'.1 a.1)))).1 = _
        rw [coe_tubeFace, Sum.elim_inl, if_neg hag]
      obtain ⟨p, q', e⟩ := exists_tubeVertices_eq k h π (fun c => Y' (hc.1.faceMap c)) hf hg
        (Sum.elim X fun _ => κ.out) ψ hval haf
      refine (congrArg (fun u => (eqToHom _ ≫ (eqToHom _ ≫ u) ≫ eqToHom _) ≫ eqToHom q) e).trans ?_
      refine (congrArg (fun u => (eqToHom _ ≫ u ≫ eqToHom _) ≫ eqToHom q)
        (eqToHom_trans_assoc _ _ _)).trans ?_
      exact eqToHom_layers (ψ _) _ _ _ _ _ _ _ _ _

end ShortProofs.TuraevViroExtended
