import Canon.Lemmas.SingularHomology.CellComplement
import Canon.AlgebraicTopology.SingularChainComplex

/-!
# Naturality of the Mayer-Vietoris connecting morphism

The connecting morphism `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` of the Mayer-Vietoris sequence of two open
subsets of a space commutes with the maps induced by a continuous map that sends the two open
sets of one space into the two open sets of another
(`SingularHomology.unionMayerVietorisδ_naturality`).

The proof follows the construction of the connecting morphism.  A morphism of union squares of
simplicial sets induces a morphism of the Mayer-Vietoris short exact sequences of chain complexes
(`SingularHomology.IsUnionSquare.shortComplexMap`), so that the connecting morphisms of the
squares commute with it (`SingularHomology.IsUnionSquare.δ_naturality`) by the naturality of the
connecting morphism of the homology sequence.  A continuous map that respects two covers induces
a map between the simplicial sets of small singular simplices
(`SingularHomology.smallSubcomplexMap`), hence a morphism between the union squares of the two
covers, and the isomorphism of the theorem on small simplices is induced by an inclusion, so it
is natural too.  This gives the statement for two subsets whose interiors cover the whole space
(`SingularHomology.mayerVietorisδ_naturality`), and the statement for the union of two open
subsets is its case for the restriction of the map to the two unions.

## Main results

* `SingularHomology.IsUnionSquare.δ_naturality`: naturality for union squares of simplicial sets.
* `SingularHomology.mayerVietorisδ_naturality`: naturality for two subsets whose interiors cover
  the space.
* `SingularHomology.unionMayerVietorisδ_naturality`: naturality for two open subsets and their
  union.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

universe w v u

namespace SingularHomology

section UnionSquare

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B T P' A' B' T' : SSet.{w}}
  {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}
  {iA' : P' ⟶ A'} {iB' : P' ⟶ B'} {jA' : A' ⟶ T'} {jB' : B' ⟶ T'}

/-- The morphism between the Mayer-Vietoris short complexes of two union squares of simplicial
sets that is induced by a morphism of squares. -/
noncomputable def IsUnionSquare.shortComplexMap (h : IsUnionSquare iA iB jA jB)
    (h' : IsUnionSquare iA' iB' jA' jB') (fP : P ⟶ P') (fA : A ⟶ A') (fB : B ⟶ B') (fT : T ⟶ T')
    (hiA : iA ≫ fA = fP ≫ iA') (hiB : iB ≫ fB = fP ≫ iB') (hjA : jA ≫ fT = fA ≫ jA')
    (hjB : jB ≫ fT = fB ≫ jB') : h.shortComplex R ⟶ h'.shortComplex R where
  τ₁ := SSet.chainComplexMap fP R
  τ₂ := biprod.map (SSet.chainComplexMap fA R) (SSet.chainComplexMap fB R)
  τ₃ := SSet.chainComplexMap fT R
  comm₁₂ := by
    show SSet.chainComplexMap fP R
        ≫ biprod.lift (SSet.chainComplexMap iA' R) (SSet.chainComplexMap iB' R)
      = biprod.lift (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)
        ≫ biprod.map (SSet.chainComplexMap fA R) (SSet.chainComplexMap fB R)
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        ← Functor.map_comp, ← Functor.map_comp, hiA]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        ← Functor.map_comp, ← Functor.map_comp, hiB]
  comm₂₃ := by
    show biprod.map (SSet.chainComplexMap fA R) (SSet.chainComplexMap fB R)
        ≫ biprod.desc (SSet.chainComplexMap jA' R) (-SSet.chainComplexMap jB' R)
      = biprod.desc (SSet.chainComplexMap jA R) (-SSet.chainComplexMap jB R)
        ≫ SSet.chainComplexMap fT R
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, ← Functor.map_comp,
        ← Functor.map_comp, hjA]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, Preadditive.comp_neg,
        Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp, hjB]

/-- The Mayer-Vietoris connecting morphism of a union square of simplicial sets is natural in
morphisms of squares. -/
theorem IsUnionSquare.δ_naturality (h : IsUnionSquare iA iB jA jB)
    (h' : IsUnionSquare iA' iB' jA' jB') (fP : P ⟶ P') (fA : A ⟶ A') (fB : B ⟶ B') (fT : T ⟶ T')
    (hiA : iA ≫ fA = fP ≫ iA') (hiB : iB ≫ fB = fP ≫ iB') (hjA : jA ≫ fT = fA ≫ jA')
    (hjB : jB ≫ fT = fB ≫ jB') (n : ℕ) :
    h.δ R n ≫ SSet.homologyMap fP R n = SSet.homologyMap fT R (n + 1) ≫ h'.δ R n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (h.shortComplexMap R h' fP fA fB fT hiA hiB hjA hjB)
    (h.shortComplex_shortExact R) (h'.shortComplex_shortExact R) (n + 1) n rfl

end UnionSquare

section Cover

variable {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X']

/-- A continuous map which sends every member of a family of subsets into a member of a second
family sends the singular simplices that are small for the first family to singular simplices
that are small for the second. -/
theorem range_smallSubcomplex_ι_comp_toSSet_map_le (f : C(X, X')) {𝒰 : Set (Set X)}
    {𝒰' : Set (Set X')} (h : ∀ U ∈ 𝒰, ∃ U' ∈ 𝒰', Set.MapsTo f U U') :
    SSet.Subcomplex.range
        ((smallSubcomplex (TopCat.of X) 𝒰).ι ≫ TopCat.toSSet.map (TopCat.ofHom f))
      ≤ smallSubcomplex (TopCat.of X') 𝒰' := by
  rintro n _ ⟨σ, rfl⟩
  obtain ⟨U, hU, hσ⟩ := σ.2
  obtain ⟨U', hU', hf⟩ := h U hU
  refine ⟨U', hU', ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hf (hσ ⟨z, rfl⟩)

/-- The map between the simplicial sets of small singular simplices induced by a continuous map
which sends every member of the first family into a member of the second. -/
noncomputable def smallSubcomplexMap (f : C(X, X')) {𝒰 : Set (Set X)} {𝒰' : Set (Set X')}
    (h : ∀ U ∈ 𝒰, ∃ U' ∈ 𝒰', Set.MapsTo f U U') :
    (smallSubcomplex (TopCat.of X) 𝒰).toSSet ⟶ (smallSubcomplex (TopCat.of X') 𝒰').toSSet :=
  SSet.Subcomplex.lift _ (range_smallSubcomplex_ι_comp_toSSet_map_le f h)

/-- The map on small singular simplices followed by the inclusion into all singular simplices is
the inclusion followed by the map induced on all singular simplices. -/
@[reassoc (attr := simp)]
theorem smallSubcomplexMap_ι (f : C(X, X')) {𝒰 : Set (Set X)} {𝒰' : Set (Set X')}
    (h : ∀ U ∈ 𝒰, ∃ U' ∈ 𝒰', Set.MapsTo f U U') :
    smallSubcomplexMap f h ≫ (smallSubcomplex (TopCat.of X') 𝒰').ι
      = (smallSubcomplex (TopCat.of X) 𝒰).ι ≫ TopCat.toSSet.map (TopCat.ofHom f) :=
  rfl

/-- A continuous map sending `U` into `U'` and `V` into `V'` sends every member of the pair
`{U, V}` into a member of the pair `{U', V'}`. -/
theorem exists_mapsTo_pair (f : C(X, X')) {U V : Set X} {U' V' : Set X'}
    (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V') :
    ∀ W ∈ ({U, V} : Set (Set X)), ∃ W' ∈ ({U', V'} : Set (Set X')), Set.MapsTo f W W' := by
  rintro W (rfl | hW)
  · exact ⟨U', Set.mem_insert U' {V'}, hfU⟩
  · obtain rfl : W = V := hW
    exact ⟨V', Set.mem_insert_of_mem U' rfl, hfV⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The Mayer-Vietoris connecting morphism on the homology of singular simplicial sets is natural
in continuous maps that respect the two covers. -/
theorem coverδ_naturality (f : C(X, X')) {U V : Set X} {U' V' : Set X'}
    (hUV : interior U ∪ interior V = Set.univ) (hUV' : interior U' ∪ interior V' = Set.univ)
    (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (hI : Set.MapsTo f (U ∩ V) (U' ∩ V')) (n : ℕ) :
    coverδ R U V hUV n ≫ SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (restrictPair f hI))) R n =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R (n + 1) ≫
        coverδ R U' V' hUV' n := by
  have hδ := (isUnionSquare_cover U V).δ_naturality R (isUnionSquare_cover U' V')
    (TopCat.toSSet.map (TopCat.ofHom (restrictPair f hI)))
    (TopCat.toSSet.map (TopCat.ofHom (restrictPair f hfU)))
    (TopCat.toSSet.map (TopCat.ofHom (restrictPair f hfV)))
    (smallSubcomplexMap f (exists_mapsTo_pair f hfU hfV))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
    (by
      rw [← cancel_mono (smallSubcomplex (TopCat.of X') {U', V'}).ι, Category.assoc,
        Category.assoc, smallSubcomplexMap_ι, coverMapLeft_ι_assoc, coverMapLeft_ι,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl)
    (by
      rw [← cancel_mono (smallSubcomplex (TopCat.of X') {U', V'}).ι, Category.assoc,
        Category.assoc, smallSubcomplexMap_ι, coverMapRight_ι_assoc, coverMapRight_ι,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl) n
  have hiso : (coverHomologyIso R U V hUV (n + 1)).inv
        ≫ SSet.homologyMap (smallSubcomplexMap f (exists_mapsTo_pair f hfU hfV)) R (n + 1)
      = SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R (n + 1)
        ≫ (coverHomologyIso R U' V' hUV' (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, coverHomologyIso_hom,
      coverHomologyIso_hom, ← SSet.homologyMap_comp, ← SSet.homologyMap_comp,
      smallSubcomplexMap_ι]
  rw [coverδ, coverδ, Category.assoc, hδ, ← Category.assoc, hiso, Category.assoc]

/-- **The Mayer-Vietoris connecting morphism is natural**: for a continuous map `f : X → X'`
sending `U` into `U'` and `V` into `V'`, where the interiors of `U`, `V` cover `X` and those of
`U'`, `V'` cover `X'`, the connecting morphisms `H_(n+1)(X) ⟶ H_n(U ∩ V)` and
`H_(n+1)(X') ⟶ H_n(U' ∩ V')` commute with the maps induced by `f`. -/
theorem mayerVietorisδ_naturality (f : C(X, X')) {U V : Set X} {U' V' : Set X'}
    (hUV : interior U ∪ interior V = Set.univ) (hUV' : interior U' ∪ interior V' = Set.univ)
    (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (hI : Set.MapsTo f (U ∩ V) (U' ∩ V')) (n : ℕ) :
    mayerVietorisδ R U V hUV n ≫
        ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (restrictPair f hI)) =
      ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) ≫
        mayerVietorisδ R U' V' hUV' n :=
  coverδ_naturality R f hUV hUV' hfU hfV hI n

end Cover

section Union

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S S' : Type w} [TopologicalSpace S] [TopologicalSpace S']

/-- **The Mayer-Vietoris connecting morphism of two open sets is natural**: for a continuous
map `f : S → S'` sending the open set `A` into the open set `A'` and the open set `B` into the
open set `B'`, the connecting morphisms `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` and
`H_(n+1)(A' ∪ B') ⟶ H_n(A' ∩ B')` commute with the maps induced by the restrictions of `f`. -/
theorem unionMayerVietorisδ_naturality (f : C(S, S')) {A B : Set S} {A' B' : Set S'}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    (hI : Set.MapsTo f (A ∩ B) (A' ∩ B')) (hU : Set.MapsTo f (A ∪ B) (A' ∪ B'))
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (n : ℕ) :
    unionMayerVietorisδ R A B hA hB n ≫
        ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (restrictPair f hI)) =
      ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom (restrictPair f hU)) ≫
        unionMayerVietorisδ R A' B' hA' hB' n := by
  have hgA : Set.MapsTo (restrictPair f hU) (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
      (Subtype.val ⁻¹' A' : Set ↥(A' ∪ B')) := fun _ hx => hfA hx
  have hgB : Set.MapsTo (restrictPair f hU) (Subtype.val ⁻¹' B : Set ↥(A ∪ B))
      (Subtype.val ⁻¹' B' : Set ↥(A' ∪ B')) := fun _ hx => hfB hx
  have hgI : Set.MapsTo (restrictPair f hU)
      ((Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' B)
      ((Subtype.val ⁻¹' A' : Set ↥(A' ∪ B')) ∩ Subtype.val ⁻¹' B') :=
    fun _ hx => ⟨hgA hx.1, hgB hx.2⟩
  have hsq : (unionInterIso A B).hom ≫ TopCat.ofHom (restrictPair f hI)
      = TopCat.ofHom (restrictPair (restrictPair f hU) hgI) ≫ (unionInterIso A' B').hom :=
    rfl
  have hδ := mayerVietorisδ_naturality R (restrictPair f hU)
    (interior_preimage_union_eq_univ A B hA hB) (interior_preimage_union_eq_univ A' B' hA' hB')
    hgA hgB hgI n
  rw [unionMayerVietorisδ, unionMayerVietorisδ, Category.assoc, ← Functor.map_comp, hsq,
    Functor.map_comp, ← Category.assoc, hδ, Category.assoc]

end Union

end SingularHomology
