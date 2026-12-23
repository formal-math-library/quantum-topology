import Canon.Lemmas.HigherFusion.Condensation.EnvelopeObjects
import Canon.Models.HigherFusion.Condensation.KaroubiNerve

/-!
# Monads and bimodules of a category as chains in its idempotent completion

Let `C` be a category whose idempotent completion has no isomorphisms but identities, and `k` a
multi-index of length one. A map of the walking string of bimodules at `k` into the nerve of `C`
extends to exactly one map of the walking chain into the nerve of the completion, and this map is
determined by its value at the cell, a chain of arrows of the completion. Each such chain occurs.

## Main results

* `HigherFusion.KaroubiNerve.existsUnique_extension`: the extension to the chain.
* `HigherFusion.KaroubiNerve.stringValue_bijective`: the value at the cell is a bijection.
-/

universe u

open CategoryTheory CategoryTheory.Idempotents Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.KaroubiNerve

variable {C : Type u} [Category.{u} C]

/-- A strict map into a nerve without isomorphisms but identities extends along generators. -/
theorem exists_extend_of_isFreeOn {P R : NUpleSimplicialSpace.{u} 1} {i : P ⟶ R} (hi : IsFreeOn i)
    {D : Type u} [Category.{u} D] (hD : IsCompleteNFoldSegal (discreteNerve D))
    (g : P ⟶ discreteNerve D) : ∃ G : R ⟶ discreteNerve D, i ≫ G = g := by
  obtain ⟨γ, hγ⟩ := (hi.2 _ hD).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans g))
  obtain ⟨γ, rfl⟩ := SSet.π₀.mk_surjective γ
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve D) γ
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  exact ⟨G, natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve D) hγ⟩

/-- Strict maps out of a free model into such a nerve are equal when they agree on generators. -/
theorem eq_of_isFreeOn {P R : NUpleSimplicialSpace.{u} 1} {i : P ⟶ R} (hi : IsFreeOn i)
    {D : Type u} [Category.{u} D] (hD : IsCompleteNFoldSegal (discreteNerve D))
    {G G' : R ⟶ discreteNerve D} (h : i ≫ G = i ≫ G') : G = G' := by
  refine natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve D)
    ((hi.2 _ hD).bijective_mapπ₀.1 ?_)
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans]
  exact congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) h

variable {k : Fin 1 → SimplexCategory}

/-- The map out of the copies of the presentation given by one map for each vertex. -/
def copiesDesc {T : NUpleSimplicialSpace.{u} 1}
    (φ : ((vertexPoints.{u} 0).obj k).Obj → (condensationPresentation.{u} 1 ⟶ T)) :
    condensationPresentation.{u} 1 ⊗ (vertexPoints.{u} 0).obj k ⟶ T where
  app m :=
    { app := fun L => ↾fun q => ((φ q.2).app m).app L q.1
      naturality := fun L L' f => by
        ext q
        exact NatTrans.naturality_apply ((φ q.2).app m) f q.1 }
  naturality m m' f := by
    ext L q
    exact congrArg (fun t => t.app L q.1) ((φ q.2).naturality f)

/-- The copy at a vertex is the map given for it. -/
theorem lift_constantAt_copiesDesc {T : NUpleSimplicialSpace.{u} 1}
    (φ : ((vertexPoints.{u} 0).obj k).Obj → (condensationPresentation.{u} 1 ⟶ T))
    (j : ((vertexPoints.{u} 0).obj k).Obj) :
    lift (𝟙 _) (constantAt j _) ≫ copiesDesc φ = φ j := by
  ext m L x
  rfl

/-- Maps out of the copies are equal when they agree on each copy. -/
theorem copies_hom_ext {T : NUpleSimplicialSpace.{u} 1}
    {f g : condensationPresentation.{u} 1 ⊗ (vertexPoints.{u} 0).obj k ⟶ T}
    (h : ∀ j, lift (𝟙 _) (constantAt (P := (vertexPoints.{u} 0).obj k) j _) ≫ f =
      lift (𝟙 _) (constantAt j _) ≫ g) : f = g := by
  ext m L q
  exact congrArg (fun t => (t.app m).app L q.1) (h q.2)

/-- The copy of the presentation of the walking condensation at a vertex. -/
noncomputable abbrev copyMap (k : Fin 1 → SimplexCategory)
    (j : ((vertexPoints.{u} 0).obj k).Obj) :
    condensationPresentation.{u} 1 ⟶ (bimoduleShape.{u} 0).obj k :=
  lift (𝟙 _) (constantAt (P := (vertexPoints.{u} 0).obj k) j _) ≫
    (pushout.inr (vertexFacesι.{u} 0)
      (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k

/-- The cell in the walking chain. -/
noncomputable abbrev cellGenerator : representableFunctor.{u} 1 ⟶ walkingChains.{u} 0 :=
  pushout.inl _ _ ≫ walkingChainsUnit 0

/-- The presentation of a chain is a pushout at each multi-index. -/
theorem isPushout_bimoduleShape (k : Fin 1 → SimplexCategory) :
    IsPushout ((vertexFacesι.{u} 0).app k)
      ((vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1))).app k)
      ((pushout.inl (vertexFacesι.{u} 0)
        (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k)
      ((pushout.inr (vertexFacesι.{u} 0)
        (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k) :=
  (IsPushout.of_hasPushout (vertexFacesι.{u} 0)
    (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k

/-- The image of `Y` under a map out of the presentation of the walking condensation. -/
noncomputable abbrev imageY {D : Type u} [Category.{u} D] (φ : condensationPresentation.{u} 1 ⟶
    discreteNerve D) : D :=
  nerveEquiv (objMap φ (condensationPresentationY 1))

/-- The images of `Y` of maps out of the copies fit a cell with these vertices. -/
theorem vertexFacesι_desc_eq_copiesDesc {D : Type u} [Category.{u} D] (s : ComposableArrows D (k
    0).len)
    (φ : ((vertexPoints.{u} 0).obj k).Obj → (condensationPresentation.{u} 1 ⟶ discreteNerve D))
    (hY : ∀ v, imageY (φ ⟨v⟩) = s.obj v) :
    (vertexFacesι.{u} 0).app k ≫ representable.desc (C := discreteNerve D) (a := k) s =
      (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1))).app k ≫
        copiesDesc φ := by
  ext1
  funext m
  refine discrete_hom_ext fun f => ?_
  let v : Fin ((k 0).len + 1) := ((ULift.down (α := m.unop ⟶ k) f.1) 0).toOrderHom 0
  have hf : ULift.down (α := m.unop ⟶ k) f.1 = toZero m.unop ≫ (fun i =>
      SimplexCategory.const ⦋0⦌ (k i) (Fin.cast (by rw [Subsingleton.elim (α := Fin 1) i 0]) v) :
        zeroIndex 1 ⟶ k) := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => f.2 x))
  have hY' : objMap (φ ⟨v⟩) (condensationPresentationY 1) = nerveEquiv.symm (s.obj v) :=
    nerveEquiv.eq_symm_apply.2 (hY v)
  refine Eq.trans (b := ((discreteNerve D).map (toZero m.unop).op).app (op ⦋0⦌)
    (nerveEquiv.symm (s.obj v))) ?_ ?_
  · change ((discreteNerve D).obj m).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (((discreteNerve D).map (ULift.down (α := m.unop ⟶ k) f.1).op).app (op ⦋0⦌) s) = _
    rw [hf, op_comp, CategoryTheory.Functor.map_comp]
    exact congrArg (((discreteNerve D).map (toZero m.unop).op).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  · rw [← hY']
    refine (congrArg (fun t => t.app (op ⦋0⦌) (condensationPresentationY 1))
      ((φ ⟨v⟩).naturality (toZero m.unop).op)).symm.trans ?_
    exact congrArg (((φ ⟨v⟩).app m).app (op ⦋0⦌)) (const_app_vertex _
      ((((vertexFacesCollapse.{u} 0).app k).app m).app (op ⦋0⦌) f)).symm

/-- In the homotopy category of a walking chain every object is a retract of some `X_j`. -/
theorem exists_retract_chains (z : ((walkingChains.{u} 0).obj k).Obj) :
    ∃ (x : ((walkingChains.{u} 0).obj k).Obj) (_ : SSet.π₀.mk x ∈ walkingChainsComponents k)
      (r : hoCat.mk x ⟶ hoCat.mk z) (s : hoCat.mk z ⟶ hoCat.mk x), s ≫ r = 𝟙 _ := by
  obtain ⟨j, h | h⟩ := Condensation.π₀_mk_walkingChains_obj k z
  · exact ⟨z, ⟨j, h.symm⟩, 𝟙 _, 𝟙 _, Category.id_comp _⟩
  · have hR := (isFreeOn_walkingChainsUnit k).1
    let i := copyMap k j ≫ (walkingChainsUnit.{u} 0).app k
    have hX : objMap i (condensationPresentationX 1) = objMap ((walkingChainsUnit.{u} 0).app k)
        (objMap ((bimoduleShapeX 0).app k) j) :=
      congrArg (objMap ((walkingChainsUnit.{u} 0).app k)) (Condensation.objMap_copies_X k j)
    have hY : objMap i (condensationPresentationY 1) = objMap ((walkingChainsUnit.{u} 0).app k)
        (objMap ((Condensation.bimoduleShapeY 0).app k) j) :=
      congrArg (objMap ((walkingChainsUnit.{u} 0).app k)) (Condensation.objMap_copies_Y k j)
    obtain ⟨f, g, hfg, -⟩ := exists_isIso_comp i hR
    have := hR.2.1 (zeroIndex 1)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ (h.trans (congrArg SSet.π₀.mk hY).symm)
    obtain ⟨u⟩ := hoCat.nonempty_iso_of_edge e
    exact ⟨objMap i (condensationPresentationX 1), ⟨j, (congrArg SSet.π₀.mk hX).symm⟩,
      g ≫ inv (f ≫ g) ≫ u.inv, u.hom ≫ f, by simp [← Category.assoc f g]⟩

variable (hK : ∀ (P Q : Karoubi C) (f : P ⟶ Q), IsIso f → ∃ h : P = Q, f = eqToHom h)

include hK

/-- The nerve of the completion is a complete Segal space. -/
theorem isCompleteNFoldSegal_karoubi : IsCompleteNFoldSegal (discreteNerve (Karoubi C)) :=
  (discreteSpace.isCompleteNFoldSegal_nerve_iff _).2 hK

/-- A string of bimodules in `C` extends to exactly one chain in the completion. -/
theorem existsUnique_extension (H : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve C) :
    ∃! G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C),
      (walkingBimoduleStringsι.{u} 0).app k ≫ G = H ≫ toKaroubiMap C := by
  have hR := (isFreeOn_walkingChainsUnit k).1
  obtain ⟨G, hG⟩ := exists_extension_fullSub hR exists_retract_chains hK (H ≫ toKaroubiMap C)
  exact ⟨G, hG, fun G' hG' =>
    natTrans_eq_of_fullSubι_comp_eq hR exists_retract_chains hK (hG'.trans hG.symm)⟩

omit hK

/-- A chain in the completion has its objects `X_j` in `C`. -/
def HasTrivialX (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C)) : Prop :=
  ∀ j, IsTrivial (nerveEquiv (objMap G (objMap ((walkingChainsUnit.{u} 0).app k)
    (objMap ((bimoduleShapeX 0).app k) j))))

/-- The extension of a string in `C` has its objects `X_j` in `C`. -/
theorem hasTrivialX_of_eq {G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C)}
    {H : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve C}
    (h : (walkingBimoduleStringsι.{u} 0).app k ≫ G = H ≫ toKaroubiMap C) : HasTrivialX G := by
  intro j
  have e := congrArg (fun t => nerveEquiv (objMap t (stringsObj k j))) h
  change IsTrivial (nerveEquiv (objMap ((walkingBimoduleStringsι.{u} 0).app k ≫ G) (stringsObj k
      j)))
  rw [e]
  rfl

/-- A chain with its objects `X_j` in `C` restricts to a string in `C`. -/
theorem exists_restriction {G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C)}
    (hG : HasTrivialX G) : ∃ H, H ≫ toKaroubiMap C = (walkingBimoduleStringsι.{u} 0).app k ≫ G := by
  refine exists_factor_toKaroubi _ fun m x l => ?_
  let v : zeroIndex 1 ⟶ m.unop := fun i =>
    SimplexCategory.const ⦋0⦌ (m.unop i) (Fin.cast (by rw [Subsingleton.elim i 0]) l)
  obtain ⟨j, hj⟩ := mem_componentsSubcomplex_zero.1 (x.2 v)
  have h := congrArg (discreteHomEquiv (G.app (op (zeroIndex 1)))) hj
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h
  have nat := congrArg (fun f => f.app (op ⦋0⦌) x.1) (G.naturality v.op)
  have e := congrArg (fun s : ComposableArrows (Karoubi C) 0 => s.obj 0) (h.trans nat)
  exact (congrArg IsTrivial e).mp (hG j)

include hK

/-- A chain with its objects `X_j` in `C` is determined by its value at the cell. -/
theorem eq_of_generatorValue_eq {G G' : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C)}
    (hG : HasTrivialX G) (hG' : HasTrivialX G')
    (h : generatorValue (cellGenerator.app k ≫ G) =
      generatorValue (cellGenerator.app k ≫ G')) : G = G' := by
  refine eq_of_isFreeOn (isFreeOn_walkingChainsUnit k) (isCompleteNFoldSegal_karoubi hK) ?_
  have hl : (pushout.inl (vertexFacesι.{u} 0)
        (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k ≫
          (walkingChainsUnit.{u} 0).app k ≫ G =
      (pushout.inl (vertexFacesι.{u} 0)
        (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 + 1)))).app k ≫
          (walkingChainsUnit.{u} 0).app k ≫ G' :=
    representable_hom_ext h
  refine (isPushout_bimoduleShape k).hom_ext hl (copies_hom_ext fun j => ?_)
  have value : ∀ G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C), HasTrivialX G →
      copyMap k j ≫ (walkingChainsUnit.{u} 0).app k ≫ G = toWalkingRetract ≫
        discreteSpace.map (nerveMap (retraction (nerveEquiv (objMap G
          (objMap ((walkingChainsUnit.{u} 0).app k)
            (objMap ((Condensation.bimoduleShapeY 0).app k) j)))))) := by
    intro G hG
    rw [← Condensation.objMap_copies_Y k j]
    refine shapeHom_eq hK (copyMap k j ≫ (walkingChainsUnit.{u} 0).app k ≫ G) ?_
    exact (congrArg (fun x : ((bimoduleShape.{u} 0).obj k).Obj => IsTrivial (nerveEquiv
      (objMap G (objMap ((walkingChainsUnit.{u} 0).app k) x))))
        (Condensation.objMap_copies_X k j)).mpr (hG j)
  refine (Category.assoc _ _ _).symm.trans (((value G hG).trans ?_).trans (Category.assoc _ _ _))
  · refine Eq.trans ?_ (value G' hG').symm
    congr 5
    let g : ((vertexFaces.{u} 0).obj k).Obj := ⟨⟨fun i => SimplexCategory.const ⦋0⦌ (k i)
      (Fin.cast (by rw [Subsingleton.elim (α := Fin 1) i 0]) j.down)⟩,
      fun _ => congrArg _ (Subsingleton.elim (α := Fin 1) _ _)⟩
    have hY : objMap ((Condensation.bimoduleShapeY 0).app k) j = objMap ((pushout.inl
        (vertexFacesι.{u} 0) (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 +
            1)))).app
          k) (objMap ((vertexFacesι.{u} 0).app k) g) :=
      congrArg (fun t => objMap t g) (isPushout_bimoduleShape k).w.symm
    rw [hY]
    exact congrArg (fun t => objMap t (objMap ((vertexFacesι.{u} 0).app k) g)) hl

/-- Every chain of arrows of the completion is the value at the cell of some chain with its
objects `X_j` in `C`. -/
theorem exists_chain (s : ComposableArrows (Karoubi C) (k 0).len) :
    ∃ G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C),
      HasTrivialX G ∧ generatorValue (cellGenerator.app k ≫ G) = s := by
  let φ : ((vertexPoints.{u} 0).obj k).Obj →
      (condensationPresentation.{u} 1 ⟶ discreteNerve (Karoubi C)) := fun j =>
    toWalkingRetract ≫ discreteSpace.map (nerveMap (retraction (s.obj j.down)))
  have w := vertexFacesι_desc_eq_copiesDesc s φ fun v => by
    refine (congrArg (fun x => nerveEquiv (objMap (discreteSpace.map (nerveMap
      (retraction (s.obj v)))) x)) objMap_toWalkingRetract_Y).trans ?_
    rfl
  obtain ⟨G, hG⟩ := exists_extend_of_isFreeOn (isFreeOn_walkingChainsUnit k)
    (isCompleteNFoldSegal_karoubi hK) ((isPushout_bimoduleShape k).desc _ _ w)
  refine ⟨G, fun j => ?_, ?_⟩
  · rw [← Condensation.objMap_copies_X k j]
    have h : copyMap k j ≫ (walkingChainsUnit.{u} 0).app k ≫ G = φ j :=
      (congrArg (copyMap k j ≫ ·) hG).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((isPushout_bimoduleShape k).inr_desc _ _ w)).trans
          (lift_constantAt_copiesDesc φ j)))
    change IsTrivial (nerveEquiv (objMap (copyMap k j ≫ (walkingChainsUnit.{u} 0).app k ≫ G)
      (condensationPresentationX 1)))
    rw [h]
    refine (congrArg (fun x => IsTrivial (nerveEquiv (objMap (discreteSpace.map (nerveMap
      (retraction (s.obj j.down)))) x))) objMap_toWalkingRetract_X).mpr ?_
    rfl
  · refine (congrArg generatorValue ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hG).trans ((isPushout_bimoduleShape k).inl_desc _ _ w)))).trans ?_
    exact generatorValue_desc _

/-- The value at the cell of the extension of a string of bimodules. -/
noncomputable def stringValue (H : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve C) :
    ComposableArrows (Karoubi C) (k 0).len :=
  generatorValue (cellGenerator.app k ≫ (existsUnique_extension hK H).exists.choose)

/-- The value is that of any extension. -/
theorem stringValue_eq {H : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve C}
    {G : (walkingChains.{u} 0).obj k ⟶ discreteNerve (Karoubi C)}
    (h : (walkingBimoduleStringsι.{u} 0).app k ≫ G = H ≫ toKaroubiMap C) :
    stringValue hK H = generatorValue (cellGenerator.app k ≫ G) :=
  congrArg (fun G => generatorValue (cellGenerator.app k ≫ G))
    ((existsUnique_extension hK H).unique (existsUnique_extension hK H).exists.choose_spec h)

/-- Strings of bimodules in `C` are the chains of arrows of the completion. -/
theorem stringValue_bijective :
    Function.Bijective (stringValue hK (k := k)) := by
  refine ⟨fun H H' h => ?_, fun s => ?_⟩
  · have hH := (existsUnique_extension hK H).exists.choose_spec
    have hH' := (existsUnique_extension hK H').exists.choose_spec
    have e := eq_of_generatorValue_eq hK (hasTrivialX_of_eq hH) (hasTrivialX_of_eq hH') h
    exact toKaroubiMap_cancel (hH.symm.trans (e ▸ hH'))
  · obtain ⟨G, hG, hs⟩ := exists_chain hK s
    obtain ⟨H, hH⟩ := exists_restriction hG
    exact ⟨H, (stringValue_eq hK hH.symm).trans hs⟩

end HigherFusion.KaroubiNerve
