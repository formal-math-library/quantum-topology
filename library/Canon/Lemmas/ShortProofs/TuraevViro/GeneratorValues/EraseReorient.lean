/-
The erasure of a vertex and the change of orientation of the edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandReorient
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# Erasing a vertex and changing the orientation

When two orientations give the same signs to the two edges at a vertex of valency two, bundling
the strands at that vertex commutes with reading the coloured graphs for the other orientation.

## Main results

* `reverseColour_eraseVertexColour`: the colours do not depend on the order.
* `extendedReorient_extendedEraseVertexNet`: the two operations commute.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hp : ∀ x, p'.1 x = p.1 (ι x))
  (hd : o.1 d = p.1 d) (hd' : o.1 (M.rot d) = p.1 (M.rot d))

include ho hp hd hd' in
omit [Category.{v} C] [MonoidalCategory C] in
/-- An end of the merged edge has one sign. -/
theorem orientation_eq_of_isMerged {x : D'} (hx : isMerged M ι d x = true) :
    o'.1 x = p'.1 x := by
  rw [ho, hp]
  rcases (isMerged_eq_true_iff x).1 hx with e | e
  · rw [e, o.2, p.2, hd]
  · rw [e, o.2, p.2, hd']

include ho hp in
omit [Category.{v} C] [MonoidalCategory C] in
/-- The orientations agree on a new edge as on the old edge of one of its ends. -/
theorem agree_eraseVertex (x : D') :
    agree M' o' p' (M'.edge x) = agree M o p (M.edge (ι x)) := by
  rw [← beq_eq_agree, ← beq_eq_agree, ho, hp]

include h ho hp hd hd' in
omit [Category.{v} C] [MonoidalCategory C] in
/-- On the two sides under an end of the merged edge the orientations agree. -/
theorem agree_sides_of_isMerged {x : D'} (hx : isMerged M ι d x = true) :
    agree M o p (M.edge (ι x)) = true ∧
      agree M o p (M.edge ((M.rot⁻¹ * M.flip) (ι x))) = true := by
  have e := orientation_eq_of_isMerged ho hp hd hd' hx
  constructor
  · rw [← beq_eq_agree, ← ho, ← hp, e, beq_self_eq_true]
  · rw [← beq_eq_agree, apply_faceStep_of_isMerged h ho hx, apply_faceStep_of_isMerged h hp hx, e,
      beq_self_eq_true]

variable [RigidCategory C]

include h ho hp hd hd' in
/-- **The colours after erasing the vertex and changing the orientation** do not depend on the
order. -/
theorem reverseColour_eraseVertexColour (X : E → C) (e : E') :
    reverseColour M' o' p' (eraseVertexColour M ι d o' X) e =
      eraseVertexColour M ι d p' (reverseColour M o p X) e := by
  obtain ⟨x, rfl⟩ := M'.edge_surjective e
  cases hx : isMerged M ι d x with
  | true =>
    obtain ⟨a, b⟩ := agree_sides_of_isMerged h ho hp hd hd' hx
    rw [reverseColour, agree_eraseVertex ho hp, a, cond_true]
    refine eraseVertexColour_edge_congr h h rfl (orientation_eq_of_isMerged ho hp hd hd' hx) ?_
      fun _ => ?_
    · rw [reverseColour, a, cond_true]
    · rw [reverseColour, b, cond_true]
  | false =>
    rw [reverseColour, agree_eraseVertex ho hp, eraseVertexColour_edge_of_isMerged_eq_false h X hx,
      eraseVertexColour_edge_of_isMerged_eq_false h _ hx]
    rfl

variable [PivotalCategoryB C]

include hd hd' in
/-- **The bundled legs read for another orientation.** -/
theorem legIso_reverseLegIso (X : E → C) (x : D')
    (e : leg M' p' (reverseColour M' o' p' (eraseVertexColour M ι d o' X)) x =
      leg M' p' (eraseVertexColour M ι d p' (reverseColour M o p X)) x) :
    listMap (fun y => (reverseLegIso M o p X y).hom) (sides M (isMerged M ι d x) (ι x)) ≫
        (legIso h hp (reverseColour M o p X) x).hom =
      (legIso h ho X x).hom ≫
        (reverseLegIso M' o' p' (eraseVertexColour M ι d o' X) x).hom ≫ eqToHom e := by
  rcases Bool.eq_false_or_eq_true (isMerged M ι d x) with hx | hx
  · obtain ⟨a, b⟩ := agree_sides_of_isMerged h ho hp hd hd' hx
    have hs := orientation_eq_of_isMerged ho hp hd hd' hx
    obtain ⟨q, hq⟩ := exists_listMap_eq_eqToHom (fun y => (reverseLegIso M o p X y).hom)
      (sides M (isMerged M ι d x) (ι x)) fun y hy =>
        exists_reverseLeg_eq_eqToHom (o.1 y) (p.1 y) _ (beq_eq_agree M o p y) (X (M.edge y)) (by
        rw [hx] at hy
        simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rw [← ho, ← hp, hs]
        · rw [apply_faceStep_of_isMerged h ho hx, apply_faceStep_of_isMerged h hp hx, hs])
    obtain ⟨q', hq'⟩ : ∃ q' : leg M' o' (eraseVertexColour M ι d o' X) x =
        leg M' p' (reverseColour M' o' p' (eraseVertexColour M ι d o' X)) x,
        (reverseLegIso M' o' p' (eraseVertexColour M ι d o' X) x).hom = eqToHom q' :=
      exists_reverseLeg_eq_eqToHom (o'.1 x) (p'.1 x) (agree M' o' p' (M'.edge x))
        (beq_eq_agree M' o' p' x) (eraseVertexColour M ι d o' X (M'.edge x)) hs
    rw [hq, hq', eqToHom_trans]
    exact (legIso_congr h h ho hp rfl hs (by rw [reverseColour, a, cond_true])
      (fun _ => by rw [reverseColour, b, cond_true]) _ _).symm
  · obtain ⟨s, c, hc⟩ := legIso_single (o := o) (X := X) h ho hx
    obtain ⟨s', c', hc'⟩ := legIso_single (o := p) (X := reverseColour M o p X) h hp hx
    have key : ∀ (l : List D) (hl : l = [ι x]) (f : listObj (leg M o X) l ⟶ _)
        (g : listObj (leg M p (reverseColour M o p X)) l ⟶ _)
        (_ : (ρ_ _).inv ≫ (castIso (leg M o X) hl.symm).hom ≫ f = eqToHom c)
        (_ : (ρ_ _).inv ≫ (castIso (leg M p (reverseColour M o p X)) hl.symm).hom ≫ g =
          eqToHom c'),
        listMap (fun y => (reverseLegIso M o p X y).hom) l ≫ g =
          f ≫ (reverseLegIso M' o' p' (eraseVertexColour M ι d o' X) x).hom ≫ eqToHom e := by
      rintro _ rfl f g hf hg
      rw [castIso_refl] at hf hg
      simp only [Iso.refl_hom, Category.id_comp, Iso.inv_comp_eq] at hf hg
      subst hf hg
      rw [listMap_cons, listMap_nil, tensorHom_id, rightUnitor_naturality_assoc, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      have k : ∀ (b b' s s' : Bool) (A A' : C) (t t' : Bool) (hb : s = b) (hb' : s' = b')
          (hA : A' = A) (ht : t' = t) (u : (b == b') = t) (u' : (s == s') = t')
          (e₁ : signed b A = signed s A')
          (e₂ : signed b' (cond t A (Aᘁ : C)) = signed s' (cond t' A' (A'ᘁ : C))),
          (reverseLeg b b' t u A).hom ≫ eqToHom e₂ =
            eqToHom e₁ ≫ (reverseLeg s s' t' u' A').hom := by
        rintro b b' s s' A A' t t' rfl rfl rfl rfl u u' e₁ e₂
        simp
      have hA := eraseVertexColour_edge_of_isMerged_eq_false (o' := o') h X hx
      have key₂ := k _ _ _ _ _ _ _ _ (ho x) (hp x) hA (agree_eraseVertex ho hp x)
        (beq_eq_agree M o p (ι x)) (beq_eq_agree M' o' p' x) c (c'.trans e.symm)
      rw [← reassoc_of% (show (reverseLegIso M o p X (ι x)).hom ≫ eqToHom (c'.trans e.symm) =
        eqToHom c ≫ (reverseLegIso M' o' p' (eraseVertexColour M ι d o' X) x).hom from key₂),
        eqToHom_trans]
    exact key _ s _ _ hc hc'

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]
  {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')

include hd hd' in
/-- **Bundling at a vertex commutes with reading for another orientation.** -/
theorem extendedReorient_extendedEraseVertexNet (z : extendedSpace k C M o base Y) :
    extendedReorient k M' o' p' base' Y' (extendedEraseVertexNet k h ho hbase hbase' hY z) =
      extendedEraseVertexNet k h hp hbase hbase' hY (extendedReorient k M o p base Y z) := by
  suffices key : (extendedReorient k M' o' p' base' Y').toLinearMap ∘ₗ
      extendedEraseVertexNet k h ho hbase hbase' hY =
      extendedEraseVertexNet k h hp hbase hbase' hY ∘ₗ
        (extendedReorient k M o p base Y).toLinearMap from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedEraseVertexNet_mk,
    extendedReorient_mk]
  have hX := funext (reverseColour_eraseVertexColour h ho hp hd hd' X)
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun f e => ?_
  have hb : ∀ x, leg M' p' (reverseColour M' o' p' (eraseVertexColour M ι d o' X)) x =
      leg M' p' (eraseVertexColour M ι d p' (reverseColour M o p X)) x := fun x => by rw [hX]
  have hnat := blockMap_naturality (fun y => sides M (isMerged M ι d y) (ι y))
    (fun x => (legIso h ho X x).hom) (fun x => (legIso h hp (reverseColour M o p X) x).hom)
    (fun y => (reverseLegIso M o p X y).hom)
    (fun x => (reverseLegIso M' o' p' (eraseVertexColour M ι d o' X) x).hom ≫ eqToHom (hb x))
    (fun x => legIso_reverseLegIso h ho hp hd hd' X x (hb x)) (walk M' (base' f))
  obtain ⟨q, hq⟩ := exists_listMap_eq_eqToHom (fun x => eqToHom (hb x)) (walk M' (base' f))
    fun x _ => ⟨_, rfl⟩
  rw [listMap_comp, hq] at hnat
  rw [restrictVertices_comp]
  simp only [wordIso, Iso.trans_hom, blockIso_hom, Category.assoc]
  rw [← castIso_hom_listMap_assoc]
  exact congrArg (restrictVertices hY ψ f ≫ ·) (congrArg (_ ≫ ·) hnat).symm

end ShortProofs.TuraevViroExtended
