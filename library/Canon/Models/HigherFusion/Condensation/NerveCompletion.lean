import Canon.Models.HigherFusion.Condensation.KaroubiEnvelope

/-!
# The completion of an idempotent complete category

Let `D` be an idempotent complete category without isomorphisms but identities. A monad in `D` is
then a map of the presentation of the walking condensation into its nerve, and bimodules between
two of them are the arrows between the images of `Y`. So the monads and bimodules are the nerve of
the category induced on these maps, which is equivalent to `D` and in general has more objects,
and the value at `Y` is a completion map.

## Main results

* `HigherFusion.KaroubiNerve.isCompletion_valueY`: the value at `Y` is a completion map.
* `HigherFusion.KaroubiNerve.identityMonads_comp_valueY`: it carries identity monads to the
  category itself.
* `HigherFusion.KaroubiNerve.isCondensationEnvelope_id`: the category is its own completion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.KaroubiNerve

variable {D : Type u} [Category.{u} D] {k : Fin 1 → SimplexCategory}

/-- The maps out of the presentation, with the arrows between the images of `Y`. -/
abbrev SplitMonad (D : Type u) [Category.{u} D] : Type u :=
  InducedCategory D (imageY (D := D))

/-- Functors into the split monads are equal when they agree on objects and after taking the
images of `Y`. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ SplitMonad D}
    (hobj : ∀ v, F.obj v = G.obj v) (h : F ⋙ inducedFunctor _ = G ⋙ inducedFunctor _) : F = G :=
  CategoryTheory.Functor.ext hobj fun v w f => (inducedFunctor _).map_injective (by
    simpa [Functor.map_comp, eqToHom_map] using Functor.congr_hom h f)

/-- The map out of the copy at a vertex that a map out of a chain gives. -/
noncomputable abbrev copyValue (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D)
    (v : Fin ((k 0).len + 1)) : condensationPresentation.{u} 1 ⟶ discreteNerve D :=
  copyMap k ⟨v⟩ ≫ (walkingChainsUnit.{u} 0).app k ≫ G

/-- The chain of arrows at the cell of a map out of a chain. -/
noncomputable abbrev cellValue (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D) :
    ComposableArrows D (k 0).len :=
  generatorValue (cellGenerator.app k ≫ G)

/-- The vertices of the cell go to the images of `Y`. -/
theorem cellValue_obj (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D)
    (v : Fin ((k 0).len + 1)) : imageY (copyValue G v) = (cellValue G).obj v := by
  let w : zeroIndex 1 ⟶ k := fun i =>
    SimplexCategory.const ⦋0⦌ (k i) (Fin.cast (by rw [Subsingleton.elim (α := Fin 1) i 0]) v)
  let g : ((vertexFaces.{u} 0).obj k).Obj :=
    ⟨⟨w⟩, fun _ => congrArg _ (Subsingleton.elim (α := Fin 1) _ _)⟩
  have hY : objMap (copyMap k ⟨v⟩) (condensationPresentationY 1) = objMap ((pushout.inl
      (vertexFacesι.{u} 0) (vertexFacesCollapse 0 ≫ pointsAt 0 (condensationPresentationY (0 +
          1)))).app
        k) (objMap ((vertexFacesι.{u} 0).app k) g) :=
    (Condensation.objMap_copies_Y k ⟨v⟩).trans
      (congrArg (fun t => objMap t g) (isPushout_bimoduleShape k).w.symm)
  have h := congrArg (fun x => nerveEquiv (objMap ((walkingChainsUnit.{u} 0).app k ≫ G) x)) hY
  refine Eq.trans h ?_
  have nat := congrArg (fun t => t.app (op ⦋0⦌) (representableGenerator k))
    ((cellGenerator.app k ≫ G).naturality w.op)
  exact congrArg (fun s : ComposableArrows D 0 => s.obj 0) nat

/-- The chain of split monads that a map out of a chain gives. -/
noncomputable def monadChain (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D) :
    ComposableArrows (SplitMonad D) (k 0).len where
  obj v := copyValue G v
  map {v w} f := InducedCategory.homMk
    (eqToHom (cellValue_obj G v) ≫ (cellValue G).map f ≫ eqToHom (cellValue_obj G w).symm)
  map_id v := InducedCategory.hom_ext (by simp)
  map_comp f g := InducedCategory.hom_ext (by simp)

/-- Its images of `Y` are the value at the cell. -/
theorem monadChain_comp_inducedFunctor (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D) :
    monadChain G ⋙ inducedFunctor _ = cellValue G :=
  CategoryTheory.Functor.ext (fun v => cellValue_obj G v) fun _ _ _ => rfl

variable (hD : ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)

include hD

/-- Maps out of a chain with the same chain of split monads are equal. -/
theorem eq_of_monadChain_eq {G G' : (walkingChains.{u} 0).obj k ⟶ discreteNerve D}
    (h : monadChain G = monadChain G') : G = G' := by
  refine eq_of_isFreeOn (isFreeOn_walkingChainsUnit k)
    ((discreteSpace.isCompleteNFoldSegal_nerve_iff D).2 hD) ?_
  refine (isPushout_bimoduleShape k).hom_ext (representable_hom_ext ?_)
    (copies_hom_ext fun j => ?_)
  · change cellValue G = cellValue G'
    rw [← monadChain_comp_inducedFunctor, ← monadChain_comp_inducedFunctor, h]
  · exact (Category.assoc _ _ _).symm.trans ((Functor.congr_obj h j.down).trans
      (Category.assoc _ _ _))

/-- Every chain of split monads is that of a map out of a chain. -/
theorem exists_monadChain_eq (c : ComposableArrows (SplitMonad D) (k 0).len) :
    ∃ G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D, monadChain G = c := by
  let s : ComposableArrows D (k 0).len := c ⋙ inducedFunctor _
  let φ : ((vertexPoints.{u} 0).obj k).Obj → (condensationPresentation.{u} 1 ⟶ discreteNerve D) :=
    fun j => c.obj j.down
  have w := vertexFacesι_desc_eq_copiesDesc s φ fun _ => rfl
  obtain ⟨G, hG⟩ := exists_extend_of_isFreeOn (isFreeOn_walkingChainsUnit k)
    ((discreteSpace.isCompleteNFoldSegal_nerve_iff D).2 hD)
    ((isPushout_bimoduleShape k).desc _ _ w)
  have hcell : cellValue G = s :=
    ((congrArg generatorValue ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hG).trans ((isPushout_bimoduleShape k).inl_desc _ _ w))))).trans
        (generatorValue_desc _)
  refine ⟨G, functor_ext (fun v => ?_) ((monadChain_comp_inducedFunctor G).trans hcell)⟩
  exact (congrArg (copyMap k ⟨v⟩ ≫ ·) hG).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((isPushout_bimoduleShape k).inr_desc _ _ w)).trans
      (lift_constantAt_copiesDesc φ ⟨v⟩)))

variable [IsIdempotentComplete D]

/-- A string extends to exactly one map out of the chain. -/
theorem existsUnique_chain (α : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve D) :
    ∃! G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D,
      (walkingBimoduleStringsι.{u} 0).app k ≫ G = α := by
  have hR := (isFreeOn_walkingChainsUnit k).1
  obtain ⟨G, hG⟩ := exists_extension_fullSub hR exists_retract_chains hD α
  exact ⟨G, hG, fun G' hG' =>
    natTrans_eq_of_fullSubι_comp_eq hR exists_retract_chains hD (hG'.trans hG.symm)⟩

/-- The chain of split monads of a string. -/
noncomputable def splitValue (α : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve D) :
    ComposableArrows (SplitMonad D) (k 0).len :=
  monadChain (existsUnique_chain hD α).exists.choose

/-- It is that of any extension. -/
theorem splitValue_eq {α : (walkingBimoduleStrings.{u} 0).obj k ⟶ discreteNerve D}
    {G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D}
    (h : (walkingBimoduleStringsι.{u} 0).app k ≫ G = α) : splitValue hD α = monadChain G :=
  congrArg monadChain
    ((existsUnique_chain hD α).unique (existsUnique_chain hD α).exists.choose_spec h)

/-- Strings are the chains of split monads. -/
theorem splitValue_bijective : Function.Bijective (splitValue hD (k := k)) := by
  refine ⟨fun α α' h => ?_, fun c => ?_⟩
  · obtain ⟨G, hG, -⟩ := existsUnique_chain hD α
    obtain ⟨G', hG', -⟩ := existsUnique_chain hD α'
    rw [splitValue_eq hD hG, splitValue_eq hD hG'] at h
    rw [← hG, ← hG', eq_of_monadChain_eq hD h]
  · obtain ⟨G, hG⟩ := exists_monadChain_eq hD c
    exact ⟨_, (splitValue_eq hD rfl).trans hG⟩

/-- The chain of split monads of a class of strings. -/
noncomputable def classSplit (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (c : SSet.π₀ (coherentNat ((walkingBimoduleStrings.{u} 0).obj K.unop) (discreteNerve D))) :
    (nerveSets (SplitMonad D)).obj K :=
  have h : ∃ α : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve D,
      SSet.π₀.mk (coherentNat.ofNatTrans α) = c := by
    obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := nerveSets D) φ
    exact ⟨α, rfl⟩
  splitValue hD h.choose

/-- The map to the nerve of the split monads at one level. -/
noncomputable def toSplitApp (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (monadsAndBimodules (discreteNerve D)).obj K ⟶ (discreteNerve (SplitMonad D)).obj K :=
  discreteHomEquiv.symm (classSplit hD K)

/-- Its value at a strict string. -/
theorem toSplitApp_ofNatTrans (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (α : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve D) :
    (toSplitApp hD K).app (op ⦋0⦌) (coherentNat.ofNatTrans α) = splitValue hD α := by
  refine ((discreteHomEquiv_mk _ _).symm.trans
    (congrFun (discreteHomEquiv.apply_symm_apply _) _)).trans ?_
  unfold classSplit
  generalize_proofs h
  exact congrArg (splitValue hD) (natTrans_eq_of_π₀_mk_eq (V := nerveSets D) h.choose_spec)

omit hD [IsIdempotentComplete D] in
/-- The chain of split monads is natural in the multi-index. -/
theorem monadChain_map {k' : Fin 1 → SimplexCategory} (f : k' ⟶ k)
    (G : (walkingChains.{u} 0).obj k ⟶ discreteNerve D) :
    monadChain ((walkingChains.{u} 0).map f ≫ G) =
      ((discreteNerve (SplitMonad D)).map f.op).app (op ⦋0⦌) (monadChain G) := by
  refine functor_ext (fun v => ?_) ?_
  · have h : copyMap k' ⟨v⟩ ≫ (walkingChainsUnit.{u} 0).app k' ≫ (walkingChains.{u} 0).map f =
        copyMap k ⟨(f 0).toOrderHom v⟩ ≫ (walkingChainsUnit.{u} 0).app k := by
      rw [← (walkingChainsUnit.{u} 0).naturality f, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((pushout.inr (vertexFacesι.{u} 0) (vertexFacesCollapse 0 ≫
          pointsAt 0 (condensationPresentationY (0 + 1)))).naturality f).symm).trans ?_)
      rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
      ((Category.assoc _ _ _).trans h)).trans (Category.assoc _ _ _))
  · have e : cellValue ((walkingChains.{u} 0).map f ≫ G) =
        ((discreteNerve D).map f.op).app (op ⦋0⦌) (cellValue G) := by
      refine Eq.trans (congrArg generatorValue ?_)
        (generatorValue_representableMap_comp f (cellGenerator.app k ≫ G))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
        (cellGenerator.naturality f).symm).trans (Category.assoc _ _ _))
    refine (monadChain_comp_inducedFunctor _).trans (e.trans ?_)
    rw [← monadChain_comp_inducedFunctor G]
    rfl

/-- The map from the monads and bimodules to the nerve of the split monads. -/
noncomputable def toSplit :
    monadsAndBimodules (discreteNerve D) ⟶ discreteNerve (SplitMonad D) where
  app := toSplitApp hD
  naturality K K' f := by
    refine discrete_hom_ext (S := (nerveSets (SplitMonad D)).obj K') fun φ => ?_
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := nerveSets D) φ
    let α' : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve D := α
    obtain ⟨G, hG, -⟩ := existsUnique_chain hD α'
    refine (congrArg ((toSplitApp hD K').app (op ⦋0⦌))
      (coherentNat.precomp_ofNatTrans ((walkingBimoduleStrings.{u} 0).map f.unop) α)).trans ?_
    refine (toSplitApp_ofNatTrans hD K' _).trans ?_
    refine Eq.trans (splitValue_eq hD (G := (walkingChains.{u} 0).map f.unop ≫ G) ?_) ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
        ((walkingBimoduleStringsι.{u} 0).naturality f.unop).symm).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG)
    · exact (monadChain_map f.unop G).trans (congrArg
        (fun x => ((discreteNerve (SplitMonad D)).map f).app (op ⦋0⦌) x)
          ((toSplitApp_ofNatTrans hD K α').trans (splitValue_eq hD hG))).symm

/-- The monads and bimodules are the nerve of the split monads. -/
theorem isIso_toSplit : IsIso (toSplit hD) := by
  have : ∀ K, IsIso ((toSplit hD).app K) := fun K => by
    refine isIso_of_bijective_ofNatTrans (V := nerveSets D)
      (S := (nerveSets (SplitMonad D)).obj K) _ ?_
    exact (congrArg Function.Bijective (funext fun α => toSplitApp_ofNatTrans hD K α)).mpr
      (splitValue_bijective hD)
  exact NatIso.isIso_of_isIso_app _

/-- The value at `Y`, from the monads and bimodules to the category. -/
noncomputable def valueY : monadsAndBimodules (discreteNerve D) ⟶ discreteNerve D :=
  toSplit hD ≫ discreteSpace.map (nerveMap (inducedFunctor _))

/-- The value at `Y` is a completion map. -/
theorem isCompletion_valueY : IsCompletion (valueY hD) := by
  have := isIso_toSplit hD
  have : (inducedFunctor (imageY (D := D))).EssSurj := ⟨fun a => ⟨constantAt
    (P := discreteNerve D) (nerveEquiv.symm a) (condensationPresentation.{u} 1), ⟨eqToIso (by
      change nerveEquiv _ = a
      exact congrArg (fun c : ComposableArrows D 0 => c.obj 0)
        (show objMap (constantAt (P := discreteNerve D) (nerveEquiv.symm a)
          (condensationPresentation.{u} 1)) (condensationPresentationY 1) = nerveEquiv.symm a from
            ComposableArrows.ext₀ rfl))⟩⟩⟩
  have : (inducedFunctor (imageY (D := D))).IsEquivalence := {}
  have h : IsCompletion (discreteSpace.map (nerveMap (inducedFunctor (imageY (D := D))))) :=
    (isCompletion_nerveMap_iff _).2 ⟨this, hD⟩
  refine IsCompletion.isIso_comp (toSplit hD) ?_ h
  exact (isNFoldSegal_discreteSpace_nerve (SplitMonad D)).of_iso (asIso (toSplit hD)).symm

/-- It carries identity monads to the category itself. -/
theorem identityMonads_comp_valueY [IsIso (toMapsFromCells (discreteNerve D))] :
    identityMonads (discreteNerve D) ≫ valueY hD =
      mapsFromPrecomp cellInCells.{u} (discreteNerve D) ≫ inv (toMapsFromCells (discreteNerve D)) ≫
        discreteSpace.map (nerveMap (𝟭 D)) :=
  identityMonads_comp_eq (𝟭 D) (valueY hD) fun K Ψ => by
    have h := (toSplitApp_ofNatTrans hD K _).trans
      (splitValue_eq hD (G := (walkingChainsCollapse.{u} 0).app K.unop ≫ Ψ)
        (Category.assoc _ _ _).symm)
    refine (congrArg (fun t => ((discreteSpace.map (nerveMap (inducedFunctor _))).app K).app
      (op ⦋0⦌) t) h).trans ?_
    refine Eq.trans (monadChain_comp_inducedFunctor _) ?_
    rfl

/-- An idempotent complete category without isomorphisms but identities is its own condensation
completion. -/
theorem isCondensationEnvelope_id :
    IsCondensationEnvelope (𝟙 ((HigherCat.levelwiseWeakEquivalences.{u} 1).Q.obj
      (⟨_, (discreteSpace.isCompleteNFoldSegal_nerve_iff D).2 hD⟩ : InftyNCat.{u} 1))) := by
  have := Condensation.isIso_toMapsFromCells_discreteSpace (nerve D)
  have h := isCondensationEnvelope_of_isCompletion hD
    ((discreteSpace.isCompleteNFoldSegal_nerve_iff D).2 hD) (𝟭 D) (valueY hD)
    (isCompletion_valueY hD) (identityMonads_comp_valueY hD)
  refine Eq.mp (congrArg IsCondensationEnvelope ?_) h
  rw [← (HigherCat.levelwiseWeakEquivalences.{u} 1).Q.map_id]
  rfl

end HigherFusion.KaroubiNerve
