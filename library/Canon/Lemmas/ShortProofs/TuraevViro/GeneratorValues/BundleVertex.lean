/-
The vertices of a coloured graph at a merged edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertex

/-!
# Vertices at a merged edge

When a vertex of valency two is erased, the vertex of a 2-cell read from a side at an end of the
merged edge is the old vertex with its first two legs bundled.  Erasing the merged edge
afterwards contracts the two old vertices along both strands.

## Main results

* `exists_wordIso_merged`: the bundle at the front.
* `exists_eraseVertex_merged`: the two vertices contracted along both strands.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} (h : M.IsVertexErasure M' ι d)
  (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))

/-- **The word read from an end of the merged edge** begins with the bundle of its two strands. -/
theorem exists_wordIso_merged (X : E → C) {f : F'} {z : D'} {L : List D'}
    (hm : isMerged M ι d z = true) (hwz : walk M' (base' f) = z :: L)
    (hL : ∀ y ∈ L, isMerged M ι d y = false) :
    ∃ e e', (wordIso h ho hbase X f).hom ≫ (castIso _ hwz).hom =
      eqToHom e ≫ (α_ (leg M o X (ι z)) (leg M o X ((M.rot⁻¹ * M.flip) (ι z)))
          (listObj (leg M o X) (L.map ι))).inv ≫
        (twoMap (dartLeg h ho X) z hm ⊗ₘ eqToHom e') := by
  obtain ⟨eL, hbL⟩ := exists_blockMap_legIso_eq_eqToHom (o := o) h ho X L hL
  have hflat : L.flatMap (fun y => sides M (isMerged M ι d y) (ι y)) = L.map ι := by
    rw [List.map_eq_flatMap]
    exact List.flatMap_congr fun y hy => by rw [hL y hy]; rfl
  have key : ∀ {S l' : List D} {a b : D} {l : List D} (hS : S = [a, b]) (hl : l' = l)
      {B R : C} (γ : listObj (leg M o X) S ⟶ B) (hR : listObj (leg M o X) l' = R),
      ∃ e e', (appIso (leg M o X) S l').hom ≫ (γ ⊗ₘ eqToHom hR) =
        eqToHom e ≫ (α_ (leg M o X a) (leg M o X b) (listObj (leg M o X) l)).inv ≫
          ((leg M o X a ◁ (ρ_ _).inv ≫ (castIso (leg M o X) hS.symm).hom ≫ γ) ⊗ₘ eqToHom e') := by
    intro S l' a b l hS hl B R γ hR
    subst hS hl hR
    refine ⟨rfl, rfl, ?_⟩
    simp only [appIso_cons_hom, appIso_nil_hom, castIso_refl, Iso.refl_hom, Category.id_comp,
      eqToHom_refl, tensorHom_def]
    monoidal
  have hS : sides M (isMerged M ι d z) (ι z) = [ι z, (M.rot⁻¹ * M.flip) (ι z)] := by rw [hm]; rfl
  obtain ⟨e, e', he⟩ := key hS hflat (legIso h ho X z).hom eL
  have cut : ∀ {W : List D} {T₁ T₂ : List D'} (hT : T₁ = T₂)
      (q : W = T₁.flatMap fun y => sides M (isMerged M ι d y) (ι y))
      (q' : W = T₂.flatMap fun y => sides M (isMerged M ι d y) (ι y)),
      ((castIso (leg M o X) q).hom ≫
          blockMap (fun y => sides M (isMerged M ι d y) (ι y))
            (fun y => (legIso h ho X y).hom) T₁) ≫
        (castIso (leg M' o' (eraseVertexColour M ι d o' X)) hT).hom =
      (castIso (leg M o X) q').hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y))
          (fun y => (legIso h ho X y).hom) T₂ := by
    intro W T₁ T₂ hT q q'
    subst hT
    simp
  have hW : walk M (base (M.face (ι (base' f)))) =
      (z :: L).flatMap fun y => sides M (isMerged M ι d y) (ι y) := by
    rw [hbase, walk_eq_flatMap_sides h, hwz]
  refine ⟨(congrArg (listObj (leg M o X)) hW).trans e, e', ?_⟩
  rw [wordIso, Iso.trans_hom, blockIso_hom, cut hwz _ hW, blockMap_cons, hbL, he]
  simp only [twoMap, dartLeg, castIso, eqToIso.hom, eqToHom_trans_assoc]

end Word

section Merge

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D} {κ : D'' → D'} {x : D'}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''} {base : F → D}
  {base' : F' → D'} {base'' : F'' → D''} (h : M.IsVertexErasure M' ι d)
  (ho : ∀ y, o'.1 y = o.1 (ι y)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hc : EraseCompatible M' M'' κ x o' o'' base' base'') (hm : isMerged M ι d x = true)

include h hm hc in
omit [Preadditive C] [PivotalCategoryB C] [RigidCategory C] [MonoidalCategory C] in
/-- The sides after a side of the merged edge are away from it. -/
theorem isMerged_tail_of_merged :
    (∀ y ∈ (walk M' x).tail, isMerged M ι d y = false) ∧
      ∀ y ∈ (walk M' (M'.flip x)).tail, isMerged M ι d y = false := by
  have hfx := (isMerged_flip h x).trans hm
  have htail : ∀ z, (z = x ∨ z = M'.flip x) →
      ∀ y ∈ (walk M' z).tail, isMerged M ι d y = false := by
    intro z hz y hy
    have hc' : walk M' z = z :: (walk M' z).tail := CombinatorialMapB.iterate_eq_cons_tail _ _
      (walk_period_pos M' z)
    have hne : y ≠ z := fun e => by
      have := nodup_walk (M := M') z
      rw [hc', List.nodup_cons] at this
      exact this.1 (e ▸ hy)
    have hface := (mem_walk_iff M' z y).1 (List.mem_of_mem_tail hy)
    refine Bool.eq_false_iff.2 fun hy' => ?_
    rcases (M'.edge_eq_iff _ _).1 ((isMerged_eq_true_iff_edge_eq h hm y).1 hy') with e | e
    · rcases hz with rfl | rfl
      · exact hne e.symm
      · exact hc.1.face_ne (e.symm ▸ hface)
    · have e' : y = M'.flip x := by rw [e, M'.flip_flip]
      rcases hz with rfl | rfl
      · exact hc.1.face_ne (e' ▸ hface).symm
      · exact hne e'
  exact ⟨htail x (Or.inl rfl), htail _ (Or.inr rfl)⟩

variable {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  {Y'' : F'' → Option (Center C)} (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)

include hm in
/-- **A vertex of valency two and then the merged edge erased**: the vertices of the two old
2-cells contracted along both strands. -/
theorem exists_eraseVertex_merged (hY' : ∀ f, Y' f = Y'' (hc.1.faceMap f))
    (hx : Y'' (hc.1.faceMap (M'.face x)) = none) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {g : F''}
    (hg : κ (base'' g) = (M'.rot⁻¹ * M'.flip) x) {a b c e : D} {l₁ l₂ : List D}
    (hwy : walk M (ι x) = a :: b :: l₁) (hwz : walk M (ι (M'.flip x)) = c :: e :: l₂)
    (p : boundaryWord M o base X (M.face (ι x)) = listObj (leg M o X) (a :: b :: l₁))
    (q : boundaryWord M o base X (M.face (ι (M'.flip x))) = listObj (leg M o X) (c :: e :: l₂)) :
    ∃ w, hollowVertex Y''
        (extendedEraseVertex hc hx (fun s e => signed s (eraseVertexColour M ι d o' X e))
          (legPairing o' (eraseVertexColour M ι d o' X) x) fun f =>
            eqToHom (congrArg discSource (hY' f)).symm ≫
              restrictVertices hY ψ f ≫ (wordIso h ho hbase X f).hom) g =
      (nestContract (pairTo o X c b) (pairTo o X e a)
          (hollowVertex Y ψ (M.face (ι x)) ≫ eqToHom p)
          (hollowVertex Y ψ (M.face (ι (M'.flip x))) ≫ eqToHom q) ≫
        (appIso (leg M o X) l₁ l₂).inv) ≫ eqToHom w := by
  obtain ⟨ht, ht'⟩ := isMerged_tail_of_merged h hc hm
  have hmf := (isMerged_flip h x).trans hm
  have hey := hwy.symm.trans (walk_merged h hm ht)
  have hez := hwz.symm.trans (walk_merged h hmf ht')
  simp only [List.cons.injEq] at hey hez
  obtain ⟨rfl, rfl, rfl⟩ := hey
  obtain ⟨rfl, rfl, rfl⟩ := hez
  obtain ⟨ey, ey', hvy⟩ := exists_wordIso_merged h ho hbase X hm
    (f := M'.face x) hc.walk_face ht
  obtain ⟨ez, ez', hvz⟩ := exists_wordIso_merged h ho hbase X hmf
    (f := M'.face (M'.flip x)) hc.walk_face_flip ht'
  have hgy : M.face (ι (base' (M'.face x))) = M.face (ι x) := by rw [hc.2.2.1]
  have hgz : M.face (ι (base' (M'.face (M'.flip x)))) = M.face (ι (M'.flip x)) := by
    rw [hc.2.2.2.1]
  have hg₀ : Y'' g = none := by rw [hc.eq_faceMap_of_new g hg, hx]
  have hread : ∀ (f : F') (f₀ : F) (hf : M.face (ι (base' f)) = f₀)
      (hn : Y'' (hc.1.faceMap f) = none)
      {W : C} (r : boundaryWord M o base X (M.face (ι (base' f))) = W)
      (r' : boundaryWord M o base X f₀ = W),
      hollowVertex (fun f => Y'' (hc.1.faceMap f)) (fun f =>
          eqToHom (congrArg discSource (hY' f)).symm ≫
            restrictVertices hY ψ f ≫ (wordIso h ho hbase X f).hom) f =
        (hollowVertex Y ψ f₀ ≫ eqToHom r') ≫ eqToHom r.symm ≫ (wordIso h ho hbase X f).hom := by
    rintro f _ rfl hn W r r'
    refine (hollowVertex_of_eq (Y := fun f => Y'' (hc.1.faceMap f)) _ hn).trans (Eq.trans ?_
      (congrArg (fun u => (u ≫ _) ≫ _)
      (hollowVertex_of_eq ψ ((hY f).trans ((hY' f).trans hn))).symm))
    simp only [restrictVertices, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  rw [hollowVertex_of_eq _ hg₀, extendedEraseVertex, dif_pos hg]
  have hlist : ∀ z, (∀ y ∈ (walk M' z).tail, isMerged M ι d y = false) →
      ((walk M' z).tail.map ι).map (leg M o X) = (walk M' z).tail.map
        (leg M' o' (eraseVertexColour M ι d o' X)) := by
    intro z hz'
    rw [List.map_map]
    refine List.map_congr_left fun y hy' => ?_
    show leg M o X (ι y) = _
    rw [leg, leg, ← ho, eraseVertexColour_edge_of_isMerged_eq_false h X (hz' y hy')]
  have happ : ((walk M' x).tail.map ι ++ (walk M' (M'.flip x)).tail.map ι).map (leg M o X) =
      ((walk M' x).tail ++ (walk M' (M'.flip x)).tail).map
        (leg M' o' (eraseVertexColour M ι d o' X)) := by
    rw [List.map_append, List.map_append, hlist x ht, hlist _ ht']
  refine ⟨(listObj_eq_of_map_eq happ).trans
    (hc.listObj_new (fun s e => signed s (eraseVertexColour M ι d o' X e)) g hg).symm, ?_⟩
  · simp only [eraseVertex, dif_pos hg, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hread _ _ hgy hx (ey.trans rfl) p,
      hread _ _ hgz (by rw [hc.faceMap_face_flip, hx]) (ez.trans rfl) q]
    refine ((congrArg₂ (fun u w => u ≫ (contractLeg (legPairing o'
      (eraseVertexColour M ι d o' X) x) w ▷ _ ≫ _)) ?_ ?_).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (nestContract_comp
          (legPairing o' (eraseVertexColour M ι d o' X) x)
          (pairTo o X (ι (M'.flip x)) ((M.rot⁻¹ * M.flip) (ι x)))
          (pairTo o X ((M.rot⁻¹ * M.flip) (ι (M'.flip x))) (ι x)) (twoMap (dartLeg h ho X) x hm)
          (twoMap (dartLeg h ho X) (M'.flip x) hmf) ?_ (eqToHom ey') (eqToHom ez')
          (hollowVertex Y ψ (M.face (ι x)) ≫ eqToHom p)
          (hollowVertex Y ψ (M.face (ι (M'.flip x))) ≫ eqToHom q))))).trans ?_
    · simp only [Category.assoc]
      rw [hvz]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · simp only [Category.assoc]
      rw [hvy]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · have hgen : ∀ {z : D'} (hz : isMerged M ι d z = true),
          ∀ {y : D'} (hy : isMerged M ι d y = true), z = M'.flip y →
          (twoMap (dartLeg h ho X) y hy ⊗ₘ twoMap (dartLeg h ho X) z hz) ≫
              pairTo o' (eraseVertexColour M ι d o' X) y z =
            nestEval (pairTo o X (ι y) ((M.rot⁻¹ * M.flip) (ι z)))
              (pairTo o X ((M.rot⁻¹ * M.flip) (ι y)) (ι z)) := by
        rintro z hz y hy rfl
        exact twoMap_dartLeg_pairTo h ho X hy hz
      rw [← pairTo_flip]
      exact hgen hm hmf (M'.flip_flip x).symm
    · simp only [Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← Category.assoc, eqToHom_tensorHom_comp_appIso_inv (hlist x ht) (hlist _ ht')
        ey' ez' (listObj_eq_of_map_eq happ), Category.assoc, eqToHom_trans]

end Merge

end ShortProofs.TuraevViroExtended
