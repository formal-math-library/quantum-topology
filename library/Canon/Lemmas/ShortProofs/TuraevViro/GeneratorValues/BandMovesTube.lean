/-
Forward moves inside bands under a tube between two discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetVertex

/-!
# Band moves under a tube

Moves inside bands keep the discs and their first sides, so they are moves of the decomposition
with a tube between two of the discs, and they commute with the insertion of the tube on coloured
graphs, provided the sides of the two discs are in the spine.  The erasure of a vertex of valency
two needs no such proviso: the vertex may lie on the circle of one of the two discs.

## Main results

* `BandMoves.eraseVertex_tube`: the erasure of a vertex.
* `bandMoves_relabel_of_eq`: equal decompositions.
* `BandMoves.tube`: **the moves under the tube.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours base_eq_of_leftDualColours_ne_none
  leftDualColours_faceMap_face)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
  {n : ℕ} {L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C M' o' base'.1 (leftDualColours Y')}
  {f g : F} {f' g' : F'} {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsAlgClosed k] [Field k] in
/-- A vertex erased is not the vertex of a dart that is kept. -/
theorem vert_ne_of_mem_range {d x : D} (he : M.IsVertexErasure M' ι d) (hx : x ∈ Set.range ι) :
    M.vert d ≠ M.vert x := by
  intro e
  obtain ⟨m, hm⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
  rw [he.range_eq, ← hm, ← Equiv.Perm.iterate_eq_pow] at hx
  suffices h : ∀ m, (⇑M.rot)^[m] d = d ∨ (⇑M.rot)^[m] d = M.rot d from hx (h m)
  intro m
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with e | e <;> rw [e]
    exacts [Or.inr rfl, Or.inl he.rot_rot]

open Classical in
omit [IsSpherical C] in
/-- **A vertex of valency two erased under a tube.** -/
theorem BandMoves.eraseVertex_tube {d : D} (he : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ c, base.1 (M.face (ι (base'.1 c))) = ι (base'.1 c))
    (hY : ∀ c, Y (M.face (ι (base'.1 c))) = Y' c) {Γt : Set (E ⊕ PUnit.{t + 1})}
    {Γt' : Set (E' ⊕ PUnit.{t + 1})} (hd : Sum.inl (M.edge d) ∉ Γt)
    (hd' : Sum.inl (M.edge (M.rot d)) ∉ Γt)
    (hΓl : ∀ x, Sum.inl (M'.edge x) ∈ Γt' ↔ Sum.inl (M.edge (ι x)) ∈ Γt)
    (hΓr : Sum.inr PUnit.unit ∈ Γt' ↔ Sum.inr PUnit.unit ∈ Γt)
    (h : f ≠ g) (h' : f' ≠ g') (hif : ι (base'.1 f') = base.1 f)
    (hig : ι (base'.1 g') = base.1 g) (hf : Y f = some z₁) (hg : Y g = some z₂)
    (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂) :
    ∃ L' : extendedSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) →ₗ[k]
        extendedSpace k C (tubeMap M' base' h') (tubeOrientation base' o' h')
          (tubeBase M' base' h').1 (leftDualColours (tubeColours f' g' Y')),
      BandMoves k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeColours f g Y) Γt (tubeMap M' base' h') (tubeOrientation base' o' h')
          (tubeBase M' base' h') (tubeColours f' g' Y') Γt' (Sum.map ι id) 1 L' ∧
        ∀ x, L' (tubeNet o h Y k hf hg π r x) = tubeNet o' h' Y' k hf' hg' π r
          (extendedEraseVertexNet k he ho hbase base'.2
            (fun c => congrArg (fun y : Option (Center C) =>
              (show Option (DrinfeldCenter C) from y).map
                fun Z => (ᘁZ : DrinfeldCenter C)) (hY c)) x) := by
  have hvf := vert_ne_of_mem_range he ⟨_, hif⟩
  have hvg := vert_ne_of_mem_range he ⟨_, hig⟩
  have hT := isVertexErasure_tube he h h' hif hig hvf hvg
  have hot : ∀ z, (tubeOrientation base' o' h').1 z =
      (tubeOrientation base o h).1 (Sum.map ι id z) := by
    rintro (x | x)
    exacts [ho x, rfl]
  have hbt := tubeBase_face_tube (base := base) (base' := base') he.injective hbase h h' hig
  have hYt := tubeColours_face_tube he.injective hbase h h' hif hig hY
  have hrot : (tubeMap M base h).rot (Sum.inl d) = Sum.inl (M.rot d) :=
    tubeRot_of_ne (fun e => hvf (congrArg M.vert e)) fun e => hvg (congrArg M.vert e)
  refine ⟨_, BandMoves.eraseVertex (k := k) (base := tubeBase M base h)
    (base' := tubeBase M' base' h') (Γ := Γt) (Γ' := Γt') hT hot hbt hYt hd ?_ ?_, fun x => ?_⟩
  · rw [hrot]
    exact hd'
  · rintro (x | x)
    exacts [hΓl x, hΓr]
  · exact tubeNet_extendedEraseVertexNet k h h' Y Y' π r he hif hig hvf hvg hf hg hf' hg' ho hot
      hbase hbt _ _ x

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Equal decompositions with equal data are band moves apart, by renaming. -/
theorem bandMoves_relabel_of_eq {N N' : CombinatorialMapB D V E F} (e : N = N')
    {q : Orientation N} {q' : Orientation N'} (hq : q.1 = q'.1)
    {c : {b : F → D // ∀ f, N.face (b f) = f}} {c' : {b : F → D // ∀ f, N'.face (b f) = f}}
    (hc : c.1 = c'.1) (W : F → Option (Center C)) (Γ : Set E) (R : CellRelabel N N')
    (hd : ∀ z, R.dart z = z) (hZ : ∀ a, leftDualColours W a = leftDualColours W (R.face a))
    (ho : ∀ z, q.1 z = q'.1 (R.dart z)) (hb : ∀ a, R.dart (c.1 a) = c'.1 (R.face a)) :
    BandMoves k C N q c W Γ N' q' c' W Γ id 0 (relabelNet R hZ ho hb k) := by
  subst e
  obtain rfl : q = q' := Subtype.ext hq
  obtain rfl : c = c' := Subtype.ext hc
  have hR : relabelNet R hZ ho hb k = LinearMap.id := by
    refine extendedHom_ext fun X ψ => (relabelNet_mk R hZ ho hb k X ψ).trans ?_
    have hedge : ∀ x, R.edge.symm x = x := fun x => by
      obtain ⟨z, rfl⟩ := N.edge_surjective x
      rw [Equiv.symm_apply_eq, R.map_edge, hd]
    have hface : ∀ a, R.face.symm a = a := fun a => by
      obtain ⟨z, rfl⟩ := N.face_surjective a
      rw [Equiv.symm_apply_eq, R.map_face, hd]
    refine extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun x => by rw [hedge]) _ _ fun a e => ?_
    simp only [relabelVertices, vertex_congr ψ (hface a), Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hR]
  exact .refl _ _ _ _ _

open Classical in
omit [IsSpherical C] in
/-- **Moves inside bands are moves under a tube between two discs** whose sides are in the
spine. -/
theorem BandMoves.tube (P : BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L) :
    ∀ {f g : F} {f' g' : F'} (h : f ≠ g) (h' : f' ≠ g') (_ : ι (base'.1 f') = base.1 f)
      (_ : ι (base'.1 g') = base.1 g) (hf : Y f = some z₁) (hg : Y g = some z₂)
      (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
      (_ : ∀ x, M.face x = f ∨ M.face x = g → M.edge x ∈ Γ),
    ∃ L' : extendedSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) →ₗ[k]
        extendedSpace k C (tubeMap M' base' h') (tubeOrientation base' o' h')
          (tubeBase M' base' h').1 (leftDualColours (tubeColours f' g' Y')),
      BandMoves k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeColours f g Y) {e | Sum.elim (· ∈ Γ) (fun _ => True) e} (tubeMap M' base' h')
          (tubeOrientation base' o' h') (tubeBase M' base' h') (tubeColours f' g' Y')
          {e | Sum.elim (· ∈ Γ') (fun _ => True) e} (Sum.map ι id) n L' ∧
        ∀ x, L' (tubeNet o h Y k hf hg π r x) = tubeNet o' h' Y' k hf' hg' π r (L x) := by
  induction P with
  | refl M o base Y Γ =>
    intro f g f' g' h h' hif hig hf hg hf' hg' _
    obtain rfl : f' = f := (base.2 f').symm.trans ((congrArg M.face hif).trans (base.2 f))
    obtain rfl : g' = g := (base.2 g').symm.trans ((congrArg M.face hig).trans (base.2 g))
    refine ⟨LinearMap.id, ?_, fun _ => rfl⟩
    rw [Sum.map_id_id]
    exact .refl _ _ _ _ _
  | @rebase D V E F _ M o base base₂ Y Γ hb =>
    intro f g f' g' h h' hif hig hf hg hf' hg' _
    obtain rfl : f' = f := (base₂.2 f').symm.trans ((congrArg M.face hif).trans (base.2 f))
    obtain rfl : g' = g := (base₂.2 g').symm.trans ((congrArg M.face hig).trans (base.2 g))
    let c : {b : {a : F // a ≠ g'} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a} :=
      ⟨fun a => Sum.inl (base₂.1 a.1), fun a => Subtype.ext <| by
        show (tubeFace M h (Sum.inl (base₂.1 a.1)) : F) = a.1
        simp [coe_tubeFace, base₂.2, a.2]⟩
    have hbc : ∀ a, tubeColours f' g' Y a ≠ none → (tubeBase M base h).1 a = c.1 a := fun a ha => by
      refine congrArg Sum.inl (hb a.1 ?_)
      unfold tubeColours at ha
      split_ifs at ha with e
      · exact absurd rfl ha
      · exact ha
    obtain ⟨R, hRd, hRf⟩ := exists_cellRelabel_tube_rebase h base₂ hif hig (base := base)
    have e₁ : base₂.1 f' = base.1 f' := hif
    have e₂ : base₂.1 g' = base.1 g' := hig
    have hmap : tubeMap M base h = tubeMap M base₂ h := by
      simp only [tubeMap, tubeRot, tubeVert, e₁, e₂]
    have hZ : ∀ a, leftDualColours (tubeColours f' g' Y) a =
        leftDualColours (tubeColours f' g' Y) (R.face a) := fun a => by rw [hRf]
    have hot : ∀ z, (tubeOrientation base o h).1 z = (tubeOrientation base₂ o h).1 (R.dart z) :=
      fun z => by rw [hRd]; rfl
    have hbt : ∀ a, R.dart (c.1 a) = (tubeBase M base₂ h).1 (R.face a) := fun a => by
      rw [hRd, hRf]; rfl
    have hE := bandMoves_relabel_of_eq (k := k) (C := C) (c := c) (q' := tubeOrientation base₂ o h)
      (c' := tubeBase M base₂ h) hmap (q := tubeOrientation base o h) rfl rfl (tubeColours f' g' Y)
      {e | Sum.elim (· ∈ Γ) (fun _ => True) e} R hRd hZ hot hbt
    have hP := (BandMoves.rebase (k := k) (tubeOrientation base o h)
      {e | Sum.elim (· ∈ Γ) (fun _ => True) e} hbc).trans hE
    rw [Function.comp_id, add_zero] at hP
    refine ⟨_, Sum.map_id_id ▸ hP, fun x => ?_⟩
    exact tubeNet_extendedRebase k o h Y hf hg π r base₂ hif hig _ _ R hRd _ _ hZ hot hbt x
  | @reorient D V E F _ M o o₂ base Y Γ ho =>
    intro f g f' g' h h' hif hig hf hg hf' hg' hΓ
    obtain rfl : f' = f := (base.2 f').symm.trans ((congrArg M.face hif).trans (base.2 f))
    obtain rfl : g' = g := (base.2 g').symm.trans ((congrArg M.face hig).trans (base.2 g))
    have ho' : ∀ x, (tubeMap M base h).edge x ∈ {e | Sum.elim (· ∈ Γ) (fun _ => True) e} →
        (tubeOrientation base o h).1 x = (tubeOrientation base o₂ h).1 x := by
      rintro (x | x) hx
      exacts [ho x hx, rfl]
    refine ⟨_, Sum.map_id_id ▸ BandMoves.reorient (k := k) (tubeBase M base h)
      (tubeColours f' g' Y) ho', fun x => ?_⟩
    exact tubeNet_extendedReorient k o h Y hf hg π r o₂ x
  | @eraseEdge D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' hc hY hd hdΓ hΓ' =>
    intro f g f' g' h h' hif hig hf hg hf' hg' _
    obtain rfl : Y = fun f => Y' (hc.1.faceMap f) := funext hY
    have hoff : ∀ {c : F} {z : Center C}, Y' (hc.1.faceMap c) = some z →
        M.face d ≠ c ∧ M.face (M.flip d) ≠ c := fun {c z} hz =>
      ⟨fun e => absurd ((congrArg (fun c => Y' (hc.1.faceMap c)) e).symm.trans hd)
          (by rw [hz]; simp),
        fun e => absurd ((congrArg (fun c => Y' (hc.1.faceMap c)) e).symm.trans
          ((congrArg Y' hc.faceMap_face_flip).trans hd)) (by rw [hz]; simp)⟩
    have hdf := hoff hf
    have hdg := hoff hg
    have hT := EraseCompatible.tube hc h h' hif hig hdf hdg
    have hcol := EraseCompatible.tubeColours_faceMap hc h h' hif hig hdf hdg Y'
    have hdt : tubeColours f' g' Y' (hT.1.faceMap ((tubeMap M base h).face (Sum.inl d))) = none :=
      by
      rw [hcol, tubeColours]
      split_ifs with e
      · rfl
      · refine (congrArg (fun c => Y' (hc.1.faceMap c)) ?_).trans hd
        exact (coe_tubeFace M h _).trans (if_neg hdg.1)
    have hΓt : ∀ e, e ∈ {e | Sum.elim (· ∈ Γ') (fun _ => True) e} ↔
        hT.1.edgeMap e ∈ {e | Sum.elim (· ∈ Γ) (fun _ => True) e} := fun e => by
      obtain ⟨x | x, rfl⟩ := (tubeMap M' base' h').edge_surjective e <;> rw [hT.1.edgeMap_edge]
      · exact (hΓ' _).trans (by rw [hc.1.edgeMap_edge]; rfl)
      · exact Iff.rfl
    refine ⟨_, BandMoves.eraseEdge (k := k) (base := tubeBase M base h)
      (base' := tubeBase M' base' h') hT (fun a => (hcol a).symm) hdt hdΓ hΓt, fun x => ?_⟩
    refine Eq.trans ?_ (congrArg (fun x => tubeNet o' h' Y' k hf' hg' π r (extendedEraseEdgeNet k hc
      (leftDualColours_faceMap_face hc Y' hd) x)) (LinearMap.congr_fun (extendedPrecomp_id (k := k)
        (Y := leftDualColours fun f => Y' (hc.1.faceMap f))) x)).symm
    exact tubeNet_extendedEraseEdgeNet k h h' π r Y' hc hif hig hdf hdg hf hg hf' hg' _ _ _ x
  | @eraseVertex D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' he ho hbase hY hd hd'
      hΓ' =>
    intro f g f' g' h h' hif hig hf hg hf' hg' _
    exact BandMoves.eraseVertex_tube π r he ho hbase hY hd hd' hΓ' Iff.rfl h h' hif hig hf hg hf'
      hg'
  | @trans D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Y Y₁ Y' Γ Γ₁
      Γ' ι κ m n L L' P Q ih ih' =>
    intro f g f' g' h h' hif hig hf hg hf' hg' hΓ
    obtain ⟨f₁, ef, hYf⟩ := P.exists_disc (f := f) (by rw [hf]; exact Option.some_ne_none _)
    obtain ⟨g₁, eg, hYg⟩ := P.exists_disc (f := g) (by rw [hg]; exact Option.some_ne_none _)
    have h₁ : f₁ ≠ g₁ := fun e => base_ne M base h
      (ef.symm.trans ((congrArg (fun c => ι (base₁.1 c)) e).trans eg))
    have hfn : Y f ≠ none := by rw [hf]; exact Option.some_ne_none _
    have hgn : Y g ≠ none := by rw [hg]; exact Option.some_ne_none _
    obtain ⟨L₁, P₁, e₁⟩ := ih (f' := f₁) (g' := g₁) h h₁ ef eg hf hg (hYf.trans hf) (hYg.trans hg)
      hΓ
    obtain ⟨L₂, P₂, e₂⟩ := ih' h₁ h' (P.injective (hif.trans ef.symm))
      (P.injective (hig.trans eg.symm)) (hYf.trans hf) (hYg.trans hg) hf' hg' fun x hx =>
        (P.mem_spine x).2 (hΓ _ (hx.imp (P.face_of_disc hfn ef) (P.face_of_disc hgn eg)))
    refine ⟨L₂ ∘ₗ L₁, ?_, fun x => (congrArg L₂ (e₁ x)).trans (e₂ _)⟩
    have := P₁.trans P₂
    rw [Sum.map_comp_map, Function.id_comp] at this
    exact this

end ShortProofs.TuraevViroExtended

end
