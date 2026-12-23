import Canon.InfinityCat.RelativeTensorProduct
import Canon.Models.FoundationalLemmas.RelativeTensor.ChainAlgebra
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant
import Canon.Lemmas.InfinityCat.TruthValuesBar

/-!
# The two-sided bar construction in the types with products

For a family `v` of objects `v 0`, `v 1`, `v 2` of a category `K`, the bar construction of the
algebra of composition of chains, pushed forward to the types, is the simplicial type of chains
`v 0 ⟶ v 1 ⟶ ⋯ ⟶ v 1 ⟶ v 2`: products of hom-types, multiplied by composition.  A colimit
cocone under it gives a relative tensor product.

## Main definitions and results

* `FoundationalLemmas.Chain.barProd`: the simplicial type of chains.
* `FoundationalLemmas.Chain.exists_isRelativeTensorProduct`: the relative tensor product is the
  colimit of this simplicial type.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace FoundationalLemmas

namespace Chain

variable {K : Type} [Category.{0} K] (v : Fin 3 → K)

/-- The bar construction of the algebra of chains, as a functor to the families of types. -/
def barFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd :=
  DeltaN.bar.{1}.op ⋙ (DeltaN.cellular.{1} DeltaN.two).ι.op ⋙ functor (I := DeltaN.two) v

/-- The morphisms of the bar construction keep every cell. -/
theorem isSome_barFam_index {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    (i : Fin ((barFam v).obj X).card) : (((barFam v).map f).index i).isSome :=
  TypeFam.isSome_map_of_forall_isSome (Φ := DeltaN.cut 1) (⟨_, PropFam.barEnds.{1}⟩ : Cocone _)
    (fun j x => Option.ne_none_iff_isSome.1 (DeltaN.cut_map_ne_none_of_isActive
      (show DeltaN.IsActive (PropFam.barEnds.{1}.app j).unop from fun _ => ⟨rfl, rfl⟩) x)) f i

/-- The simplicial type of chains: the products of the members of the bar construction. -/
def barProd : (DeltaN.{1} 1)ᵒᵖ ⥤ Type where
  obj X := ∀ i, ((barFam v).obj X).mem i
  map f := ↾fun x j => ((barFam v).map f).map j fun i _ => x i
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
    change ((barFam v).map (𝟙 X)).map j (fun i _ => x i) = x j
    rw [(barFam v).map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
    change ((barFam v).map (f ≫ g)).map j (fun i _ => x i) = _
    rw [(barFam v).map_comp]
    rfl

/-- The morphism from a value of the bar construction to the product of its members. -/
def toProdHom (X : (DeltaN.{1} 1)ᵒᵖ) :
    (barFam v).obj X ⟶ TypeProd.single.obj ((barProd v).obj X) :=
  ⟨fun _ => some (0 : Fin 1), fun j x i =>
    x i (congrArg some (Subsingleton.elim (α := Fin 1) (0 : Fin 1) j))⟩

/-- The morphisms to the products of the members form a natural transformation. -/
def toProd : barFam v ⟶ barProd v ⋙ TypeProd.single where
  app X := toProdHom v X
  naturality X Y f := by
    refine TypeProd.hom_ext (funext fun i => ?_) fun j x => ?_
    · change (((barFam v).map f).index i).bind (fun _ => some (0 : Fin 1)) =
        (some (0 : Fin 1)).bind some
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (isSome_barFam_index v f i)
      rw [hk]
      rfl
    · rfl

/-- The value of the cut functor at the ends of the bar construction. -/
theorem cut_barEnds (j : (DeltaN.{1} 1)ᵒᵖ) (i) :
    (DeltaN.cut 1).map (PropFam.barEnds.{1}.app j) i = some (0 : Fin 1) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (Option.ne_none_iff_isSome.1
    (DeltaN.cut_map_ne_none_of_isActive
      (show DeltaN.IsActive (PropFam.barEnds.{1}.app j).unop from fun _ => ⟨rfl, rfl⟩) i))
  exact hk.trans (congrArg some (Subsingleton.elim (α := Fin 1) k 0))

variable {v}

/-- The prism of the products and of a cocone lies over the prism of the ends. -/
theorem prismFunctor_comp_index (k : Cocone (barProd v)) :
    prismFunctor (toProd v) (TypeProd.single.mapCocone k).ι ⋙ TypeProd.index =
      prismFunctor PropFam.barEnds.{1}
        (𝟙 ((Functor.const (DeltaN.{1} 1)ᵒᵖ).obj (op (DeltaN.corolla.{1} 1)))) ⋙ DeltaN.cut 1 := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    have hid : (some : Fin 1 → Option (Fin 1)) = (DeltaN.cut.{1} 1).map
        (𝟙 (op (DeltaN.corolla.{1} 1)) ≫ 𝟙 _) := by
      rw [Category.comp_id, (DeltaN.cut 1).map_id]
      rfl
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      exact congrArg (fun φ => (DeltaN.cut 1).map φ) (Category.id_comp _).symm
    · refine heq_of_eq ?_
      exact (funext fun i => (cut_barEnds j i).symm).trans
        (congrArg (fun φ => (DeltaN.cut 1).map φ) (Category.comp_id _).symm)
    · refine heq_of_eq ?_
      exact (funext fun i => (cut_barEnds j i).symm).trans
        (congrArg (fun φ => (DeltaN.cut 1).map φ)
          ((Category.comp_id _).trans (Category.comp_id _)).symm)
    · exact absurd (show (1 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq hid
    · exact heq_of_eq hid
    · exact absurd (show (2 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact absurd (show (2 : Fin 3) ≤ 1 from leOfHom f) (by decide)
    · exact heq_of_eq hid

/-- **The relative tensor product in the types with products.**  The vertex of a colimit cocone
under the simplicial type of chains is a relative tensor product of the algebra of chains.
Before the colimit is taken, the value at `[0]` is the plain product of the two hom-types. -/
theorem exists_isRelativeTensorProduct (k : Cocone (barProd v)) (hk : IsColimit k) :
    ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
        (alg (I := DeltaN.two) v) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌) x.1) =
        TypeProd.single.obj k.pt := by
  have sq := IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1)
  let p := pullback.snd TypeProd.proj (NDelta.cut.{1} 1)
  let t := pullback.fst TypeProd.proj (NDelta.cut.{1} 1)
  let J := (DeltaN.{1} 1)ᵒᵖ
  let G : nerve J ⊗ Δ[2] ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
    pullback.lift (nervePrism (toProd v) (TypeProd.single.mapCocone k).ι)
      (nervePrism PropFam.barEnds.{1} (𝟙 _))
      (congrArg (fun X => prismMap J 2 ≫ nerveMap X) (prismFunctor_comp_index k))
  have hGt : G ≫ t = nervePrism (toProd v) (TypeProd.single.mapCocone k).ι :=
    pullback.lift_fst _ _ _
  have hGp : G ≫ p = nervePrism PropFam.barEnds.{1} (𝟙 _) := pullback.lift_snd _ _ _
  have h0p : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ p =
      const (nerveEquiv.symm (op (DeltaN.corolla.{1} 1))) := by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hGp).trans
      ((δ_zero_nervePrism _ _).trans
        (TypeFam.nerveHomotopy_id_const (op (DeltaN.corolla.{1} 1)))))
  let h : nerve J ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{1}) :=
    Subcomplex.lift ((nerve J ◁ stdSimplex.δ 0) ≫ G) (range_le_fibre p _ _ h0p)
  have hh : h ≫ (deltaUnderlying 1 p).ι = (nerve J ◁ stdSimplex.δ 0) ≫ G :=
    Subcomplex.lift_ι _ _
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  have hhe : h ≫ e.hom = nerveCocone k ≫ TypeProd.underlyingIso.hom := by
    rw [← cancel_mono (underlying TypeProd.proj).ι, Category.assoc, he, ← Category.assoc, hh,
      Category.assoc, Category.assoc, TypeProd.underlyingIso_hom_ι]
    exact ((congrArg (_ ≫ ·) hGt).trans (δ_zero_nervePrism _ _)).trans
      (nerveCocone_comp_nerveMap k TypeProd.single).symm
  have hcol := ((isColimitCocone_nerveCocone_iff k).2 ⟨hk⟩).comp_iso TypeProd.underlyingIso
  rw [← hhe] at hcol
  have hcol' := hcol.comp_iso e.symm
  rw [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at hcol'
  refine ⟨_, ⟨isDeltaMonoidal_of_isPullback_cut sq TypeProd.isSymmetricMonoidal_proj,
    isDeltaAlg_alg (I := DeltaN.two) v, ι₀ ≫ h, (nerve J ◁ stdSimplex.δ 2) ≫ G, h, fun w => ?_,
    ?_, ?_, rfl, hcol'⟩, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, w = nerveEquiv.symm j :=
      ⟨nerveEquiv w, (nerveEquiv.symm_apply_apply w).symm⟩
    have hact : DeltaN.IsActive (PropFam.barEnds.{1}.app j).unop := fun _ => ⟨rfl, rfl⟩
    have h2t : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveHomotopy (toProd v) := by
      exact (congrArg (_ ≫ ·) hGt).trans (δ_two_nervePrism _ _)
    have h2p : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ p = nerveHomotopy PropFam.barEnds.{1} := by
      exact (congrArg (_ ≫ ·) hGp).trans (δ_two_nervePrism _ _)
    constructor
    · apply IsCoCartesianEdge.of_isPullback sq
      have ht : t.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ ((toProd v).app j) := by
        rw [← component_nerveHomotopy (toProd v) j, ← h2t]
        rfl
      refine (congrArg (IsCoCartesianEdge TypeProd.proj) ht).mpr ?_
      refine TypeProd.isCoCartesianEdge_of_bijective _ fun i => ?_
      exact ⟨fun x y hxy => funext fun a => funext fun _ => congrFun hxy a,
        fun y => ⟨fun a _ => y a, rfl⟩⟩
    · have hp : p.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ (PropFam.barEnds.{1}.app j) := by
        rw [← component_nerveHomotopy PropFam.barEnds.{1} j, ← h2p]
        rfl
      exact (congrArg NDelta.IsActiveEdge hp).mpr hact
  · apply sq.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hGt).trans (δ_two_nervePrism _ _))))).trans ?_
      refine (ι₀_nerveHomotopy (toProd v)).trans ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (NDelta.bar ≫ ·) (alg_fst (I := DeltaN.two) v))).symm
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hGp).trans (δ_two_nervePrism _ _))))).trans ?_
      refine (ι₀_nerveHomotopy PropFam.barEnds.{1}).trans ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (NDelta.bar ≫ ·) (isDeltaAlg_alg (I := DeltaN.two) v).1)).symm
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
      (ι₀_whiskerLeft_δ_zero _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (ι₀ ≫ ·) hh.symm).trans (Category.assoc _ _ _).symm)))
  · have hval : ∀ z : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌,
        t.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z).1 = z.1 := fun z => by
      have h1 := congrFun (congrArg (fun φ => φ.app (op ⦋0⦌)) he) (e.inv.app (op ⦋0⦌) z)
      refine h1.symm.trans ?_
      exact congrArg Subtype.val (congrFun (congrArg
        (fun φ : (underlying TypeProd.proj : SSet.{1}) ⟶ _ => (φ.app (op ⦋0⦌) : _ → _))
          e.inv_hom_id) z)
    refine (congrArg nerveEquiv (hval _)).trans ?_
    exact congrArg nerveEquiv (nerveMap_app_mk₀ TypeProd.single k.pt)

end Chain

end FoundationalLemmas
