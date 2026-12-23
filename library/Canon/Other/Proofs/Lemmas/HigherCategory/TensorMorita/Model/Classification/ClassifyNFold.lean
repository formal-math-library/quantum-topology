import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertiblePart
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.OtherDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrivialCores

/-!
# The classification of an `n`-fold Segal space

The classification of an injectively fibrant `n`-fold Segal space in a direction is an `n`-fold
Segal space. Where the index in an earlier direction vanishes the lines are homotopically constant,
so their vertices form Kan complexes: the ends of edges there give Kan fibrations of cores and
the classification is essentially constant.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- In a Kan complex restriction of maps along any map of simplices is a weak equivalence. -/
theorem isWeakEquivalence_pre_stdSimplexMap {K : SSet.{u}} (hK : SSet.KanComplex K)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    IsWeakEquivalence ((MonoidalClosed.pre (SSet.stdSimplex.map θ)).app K) := by
  refine (IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_constantFamilyMaps hK b.len)).1 ?_
  change IsWeakEquivalence (constantFamilyMaps (SSet.stdSimplex.obj b) K ≫ _)
  rw [constantFamilyMaps_pre]
  exact isWeakEquivalence_constantFamilyMaps hK a.len

/-- The classification relative to all simplices of a Kan complex is constant. -/
theorem isWeakEquivalence_pinnedDiagram_map {S : SSet.{u}} (hS : SSet.KanComplex S)
    {T : S.Subcomplex} (hT : T = ⊤) {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q) :
    IsWeakEquivalence ((pinnedDiagram T).map g) := by
  subst hT
  have hι : ∀ P : SSet.{u}, IsIso (pinnedMaps (⊤ : S.Subcomplex) P).ι := fun P ↦ by
    have : ∀ l, IsIso ((pinnedMaps (⊤ : S.Subcomplex) P).ι.app l) := fun l ↦
      (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦
        ⟨⟨x, (mem_pinnedMaps_iff _ P x).2 fun _ ↦ trivial⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  refine (IsWeakEquivalence.comp_iff_left (@IsWeakEquivalence.of_isIso _ _ _
    (hι (SSet.stdSimplex.obj q.unop)))).1 ?_
  change IsWeakEquivalence ((pinnedMaps (⊤ : S.Subcomplex) (SSet.stdSimplex.obj p.unop)).ι ≫
    (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S)
  exact (@IsWeakEquivalence.of_isIso _ _ _ (hι _)).comp
    (isWeakEquivalence_pre_stdSimplexMap hS g.unop)

namespace SimplicialSpace

/-- When the degenerate edges exhaust the components the vertices of a discretely fibrant Segal
space have only equivalences as edges. -/
theorem core_levelVertices_eq_top {Z : SimplicialSpace.{u}} (hF : Z.IsDiscretelyFibrant)
    (hS : Z.IsSegalSpace) (h : IsWeakEquivalence (Z.degeneracy ⦋1⦌)) :
    Z.levelVertices.core = ⊤ := by
  have := hS.isKan (op ⦋0⦌)
  refine le_antisymm le_top fun a x _ ↦ (mem_core_levelVertices_iff hF hS x).2 fun e ↦ ?_
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.mapπ₀ (Z.map e.op) (SSet.π₀.mk x))
  induction c with | mk y => ?_
  rw [← hc, SSet.mapπ₀_mk]
  refine ⟨(Z.σ 0).app _ y, ?_, Z.isInvertibleEdge_σ y⟩
  exact congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ SSet.π₀.mk ((Z.map f.op).app _ y))
    (Subsingleton.elim _ _)

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {i j : Fin n} {X : MultiSimplicialSpace.{u} n}

/-- Where the index in an earlier direction vanishes, maps of indices which are identities up to
that direction give weak equivalences of lines. -/
theorem isWeakEquivalence_map_directionFunctors_app (hN : X.IsNFoldSegalSpace) (hji : j < i)
    {a b : MultiSimplex n} (u : a ⟶ b) (ha : a j = ⦋0⦌) (hb : b j = ⦋0⦌)
    (hu : ∀ l ≤ j, ∃ h : a l = b l, u l = eqToHom h) (c : SimplexCategory) :
    IsWeakEquivalence (X.map (((directionFunctors i).map u).app c).op) := by
  refine isWeakEquivalence_map_of_zero hN (i := j)
    (x := (directionFunctor i a).obj c) (y := (directionFunctor i b).obj c) _
    ((directionFunctor_obj_of_ne hji.ne _).trans ha)
    ((directionFunctor_obj_of_ne hji.ne _).trans hb) fun l hl ↦ ?_
  have hli : l ≠ i := (hl.trans_lt hji).ne
  obtain ⟨h, e⟩ := hu l hl
  refine ⟨(directionFunctor_obj_of_ne hli _).trans
    (h.trans (directionFunctor_obj_of_ne hli _).symm), ?_⟩
  refine (dif_neg hli).trans ?_
  rw [e]
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- Where the index in an earlier direction vanishes, the degeneracies of a line are weak
equivalences. -/
theorem isWeakEquivalence_degeneracy_direction (hN : X.IsNFoldSegalSpace) (hji : j < i)
    {k : MultiSimplex n} (hk : k j = ⦋0⦌) (a : SimplexCategory) :
    IsWeakEquivalence ((X.direction i k).degeneracy a) := by
  refine isWeakEquivalence_map_of_zero hN (i := j)
    ((directionFunctor i k).map (SimplexCategory.const a ⦋0⦌ 0))
    ((directionFunctor_obj_of_ne hji.ne _).trans hk)
    ((directionFunctor_obj_of_ne hji.ne _).trans hk) fun l hl ↦ ?_
  have hli : l ≠ i := (hl.trans_lt hji).ne
  exact ⟨(directionFunctor_obj_of_ne hli _).trans (directionFunctor_obj_of_ne hli _).symm,
    (directionFunctor_map_of_ne hli _).trans (eqToHom_trans _ _)⟩

/-- Where the index in an earlier direction vanishes the vertices along a direction have only
equivalences as edges. -/
theorem core_directionVertices_eq_top (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hji : j < i) {k : MultiSimplex n} (hk : k j = ⦋0⦌) :
    ((directionVertices i X).obj (op k)).core = ⊤ :=
  SimplicialSpace.core_levelVertices_eq_top (isDiscretelyFibrant_direction hX i k)
    (hN.isSegal i k) (isWeakEquivalence_degeneracy_direction hN hji hk ⦋1⦌)

/-- In an injectively fibrant `n`-fold Segal space the ends of edges of an earlier direction give
Kan fibrations of the cores of vertices along a later one. -/
theorem fibration_coreMap_vertexFamily (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hji : j < i) (k : MultiSimplex n) (e : Fin 2) : Fibration (SSet.coreMap
      ((vertexFamily i j X k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)) := by
  have hi : IsSegalAlong i X := ⟨isDiscretelyFibrant_direction hX i, hN.isSegal i⟩
  let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ e
  have : Mono f := SimplexCategory.mono_iff_injective.2 fun r s _ ↦
    Subsingleton.elim (α := Fin 1) r s
  let a : MultiSimplex n := (directionFunctor j k).obj ⦋0⦌
  let b : MultiSimplex n := (directionFunctor j k).obj ⦋1⦌
  have hq := GammaSpace.isDiscreteFibration_glueMap (i := i) (j := j) (A := constantLevels X)
    (SegalGamma.mk 0) k (isInjectivelyFibrant_constantLevels hX) f
  have := quasicategory_directionVertices hi (op a)
  have := quasicategory_directionVertices hi (op b)
  have : SSet.InnerFibration ((directionVertices i X).map ((directionFunctor j k).map f).op) :=
    hq.innerFibration_levelVerticesMap (hi.isDiscretelyFibrant _) (hi.isDiscretelyFibrant _)
      (hi.isSegalSpace _) (hi.isSegalSpace _)
  refine SSet.fibration_coreMap (F := (directionVertices i X).map ((directionFunctor j k).map f).op)
    (hasEquivalenceHornFillers_directionVertices hi (op a))
    (hq.hasEquivalenceHornLifts_levelVerticesMap (hi.isDiscretelyFibrant _)
      (hi.isDiscretelyFibrant _) (hi.isSegalSpace _) (hi.isSegalSpace _)) ?_
  refine SimplicialSpace.hasLiftingProperty_invertibleArrowsOver_of_source hq
    (hi.isDiscretelyFibrant _) (hi.isDiscretelyFibrant _) (hi.isSegalSpace _)
    (hi.isSegalSpace _) ?_
  refine (IsWeakEquivalence.comp_iff_right (isWeakEquivalence_degeneracy_direction hN hji
    (directionFunctor_obj_self (k := k) ⦋0⦌) ⦋1⦌)).1 ?_
  change IsWeakEquivalence ((X.direction i a).map _ ≫ (X.direction i a).map _)
  rw [← Functor.map_comp, ← op_comp, Subsingleton.elim (SimplexCategory.δ (1 : Fin 2) ≫ _) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]
  exact IsWeakEquivalence.id _

/-- The classification of an injectively fibrant `n`-fold Segal space is essentially constant
above a vanishing index in an earlier direction. -/
theorem isWeakEquivalence_classify_toZeroAbove_of_lt (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) (hji : j < i) (k : MultiSimplex n) (hk : k j = ⦋0⦌) :
    IsWeakEquivalence ((classify i X).map (toZeroAbove j k).op) := by
  have hi : IsSegalAlong i X := ⟨isDiscretelyFibrant_direction hX i, hN.isSegal i⟩
  let D := directionVertices i X
  let F := classifyFamily i X
  let z := zeroAbove j k
  let s : z ⟶ k := fromZeroAbove j k
  have hzj : z j = ⦋0⦌ := (if_neg (lt_irrefl j)).trans hk
  have hle : ∀ l ≤ j, ¬ i < l := fun l hl ↦ not_lt.2 (hl.trans hji.le)
  have hz₀ : ∀ (q : MultiSimplex n) (hq : q j = ⦋0⦌), zeroAbove i q j = ⦋0⦌ := fun q hq ↦
    (if_neg (hle j le_rfl)).trans hq
  have hs : ∀ l ≤ j, ∃ h : z l = k l, s l = eqToHom h := fun l hl ↦
    ⟨if_neg (not_lt.2 hl), dif_neg (not_lt.2 hl)⟩
  have hs₀ : ∀ l ≤ j, ∃ h : zeroAbove i z l = zeroAbove i k l,
      zeroAboveMap i s l = eqToHom h := fun l hl ↦ by
    obtain ⟨h, e⟩ := hs l hl
    refine ⟨(if_neg (hle l hl)).trans (h.trans (if_neg (hle l hl)).symm), ?_⟩
    rw [zeroAboveMap, dif_neg (hle l hl), e]
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hA := isInjectivelyFibrant_constantLevels hX
  have := mono_fromZeroAbove j k
  have : ∀ l, Mono (zeroAboveMap i s l) := fun l ↦ by
    by_cases hl : i < l
    · rw [zeroAboveMap, dif_pos hl]
      exact (inferInstance : Mono (eqToIso ((if_pos hl : zeroAbove i z l = ⦋0⦌).trans
        (if_pos hl : zeroAbove i k l = ⦋0⦌).symm)).hom)
    · rw [zeroAboveMap, dif_neg hl]
      exact (inferInstance : Mono ((eqToIso (if_neg hl : zeroAbove i z l = z l)).hom ≫ s l ≫
        (eqToIso (if_neg hl : zeroAbove i k l = k l).symm).hom))
  have := quasicategory_directionVertices hi (op (zeroAbove i k))
  have := quasicategory_directionVertices hi (op (zeroAbove i z))
  have := quasicategory_directionVertices hi (op z)
  have hr : ∀ p, (MorphismProperty.monomorphisms SSet.{u}).rlp ((F.map s.op).app p) :=
    rlp_classifyFamily_map s
    (GammaSpace.rlp_directionVertices_map_of_mono (A := constantLevels X) (γ := SegalGamma.mk 0)
      hA hi s (isWeakEquivalence_map_directionFunctors_app hN hji s hzj hk hs))
    (SSet.rlp_coreMap (hasEquivalenceHornFillers_directionVertices hi (op (zeroAbove i z)))
      (D.map (zeroAboveMap i s).op)
      (GammaSpace.rlp_directionVertices_map_of_mono (A := constantLevels X)
        (γ := SegalGamma.mk 0) hA hi (zeroAboveMap i s)
        (isWeakEquivalence_map_directionFunctors_app hN hji _ (hz₀ z hzj) (hz₀ k hk) hs₀)))
  have hzi : ∀ l, i < l → z l = ⦋0⦌ := fun l hl ↦ if_pos (hji.trans hl)
  have hT : directionObjects i X (op z) = ⊤ := by
    rw [directionObjects_eq_core z hzi]
    exact core_directionVertices_eq_top hX hN hji hzj
  have hK : SSet.KanComplex (D.obj (op z)) :=
    have := SSet.kanComplex_core (hasEquivalenceHornFillers_directionVertices hi (op z))
    have : SSet.KanComplex ((⊤ : (D.obj (op z)).Subcomplex) : SSet.{u}) :=
      core_directionVertices_eq_top hX hN hji hzj ▸ this
    kanComplex_of_iso (SSet.Subcomplex.topIso _)
  change IsWeakEquivalence ((F.map (toZeroAbove j k).op).app (op (z i)) ≫
    (F.obj (op k)).map (toZeroAbove j k i).op)
  refine IsWeakEquivalence.comp ?_ ?_
  · refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp (hr _))).1 ?_
    rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, F.map_id]
    exact .of_isIso _
  · refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp (hr _))).1 ?_
    rw [(F.map s.op).naturality]
    exact (IsWeakEquivalence.of_rlp (hr _)).comp (isWeakEquivalence_pinnedDiagram_map hK hT _)

/-- The classification of an injectively fibrant `n`-fold Segal space in a direction is an
`n`-fold Segal space. -/
theorem isNFoldSegalSpace_classify (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (i : Fin n) : (classify i X).IsNFoldSegalSpace := by
  have hi : IsSegalAlong i X := ⟨isDiscretelyFibrant_direction hX i, hN.isSegal i⟩
  have hA := isInjectivelyFibrant_constantLevels hX
  refine ⟨⟨fun k ↦ kanComplex_classify hi k, fun j k ↦ ?_⟩, fun j k hk ↦ ?_⟩
  · rcases lt_trichotomy j i with h | rfl | h
    · exact GammaSpace.isSegalSpace_classify_of_lt (A := constantLevels X)
        (γ := SegalGamma.mk 0) hA hi k h
        (fun k' m ↦ GammaSpace.rlp_spineMap_vertexFamily (A := constantLevels X)
          (SegalGamma.mk 0) k' hA h.ne' hi (hN.isSegal j) m 1)
        fun k' _ e ↦ fibration_coreMap_vertexFamily hX hN h k' e
    · exact isSegalSpace_direction_classify_self hi k
    · exact GammaSpace.isSegalSpace_classify_of_gt (A := constantLevels X)
        (γ := SegalGamma.mk 0) hA hi k h (hN.isSegal j)
  · rcases lt_trichotomy j i with h | rfl | h
    · exact isWeakEquivalence_classify_toZeroAbove_of_lt hX hN h k hk
    · exact isWeakEquivalence_classify_toZeroAbove hk
    · exact GammaSpace.isWeakEquivalence_classify_toZeroAbove_of_gt (A := constantLevels X)
        (γ := SegalGamma.mk 0) hA hi h (hN.essentiallyConstant j) k hk

end MultiSimplicialSpace

end Canon
