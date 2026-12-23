import Canon.Models.SingularCochainExcision
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Singular cohomology of pairs and its long exact sequence

Fix a commutative ring `A` and an `A`-module `V`. For every integer `q` we define by singular
cochains a functor `cohomology A V q` on pairs of spaces, which vanishes when `q < 0`. We also
construct the connecting transformations `δ`, prove that the long sequence they give is exact at each
of its three kinds of term, and prove excision.

The relative chains of a pair `E` are, by definition, the cokernel of the map on chains induced by
`E.map`. Once absolute chains are identified, by `absIso`, with chains relative to the empty space,
the chain sequence of the pair is this cokernel sequence, and so is short exact. It stays exact under
`Hom(-, V)` because the relative chains are projective in every degree.
-/

universe u

noncomputable section

open CategoryTheory Limits
open AlgebraicTopology Simplicial Opposite
open TopPair SingularExcision

namespace SingularCohomology

variable (A : Type u) [CommRing A]

/-- The quotient map from the chains of the ambient space to the relative chains. -/
abbrev relπ (E : TopPair.{u}) : (TopCat.singularChainComplex A).obj E.fst ⟶
    (chainFunctor A).obj E :=
  cokernel.π _

/-- The quotient maps onto relative chains are natural in the pair. -/
theorem relπ_map {E F : TopPair.{u}} (φ : E ⟶ F) : relπ A E ≫ (chainFunctor A).map φ =
    (TopCat.singularChainComplex A).map (Hom.fst φ) ≫ relπ A F := by
  refine cokernel.π_desc ..

/-- Chains of the subspace vanish among the relative chains. -/
theorem map_relπ (E : TopPair.{u}) :
    (TopCat.singularChainComplex A).map E.map ≫ relπ A E = 0 := by
  refine cokernel.condition _

/-- When the subspace is empty, the quotient map onto relative chains is an isomorphism: a simplex
has a vertex, so the empty space has no simplices. -/
theorem isIso_relπ_incl (Z : TopCat.{u}) :
    IsIso (relπ A (incl.obj Z)) := by
  have hempty : IsEmpty (incl.obj Z).snd := inferInstanceAs (IsEmpty PEmpty)
  refine cokernel.π_of_zero (HomologicalComplex.hom_ext _ _ fun i => ?_)
  refine SSet.chainComplex_hom_ext fun x => ?_
  exact (hempty.false (TopCat.toSSetObjEquiv _ _ x (stdSimplex.vertex 0))).elim

/-- Absolute chains are the same as chains relative to the empty space. -/
def absIso (Z : TopCat.{u}) : (TopCat.singularChainComplex A).obj Z ≅
    (chainFunctor A).obj (incl.obj Z) :=
  @asIso _ _ _ _ _
    (isIso_relπ_incl A Z)

/-- Naturality of `absIso` in the space. -/
theorem absIso_hom_naturality {Z W : TopCat.{u}} (φ : Z ⟶ W) :
    (absIso A Z).hom ≫ (chainFunctor A).map (incl.map φ) = (TopCat.singularChainComplex A).map φ ≫
      (absIso A W).hom :=
  relπ_map A (incl.map φ)

/-- The map `j E` puts the subspace of `E` in place of the empty one. After `absIso`, the map it
induces is the quotient map onto relative chains. -/
theorem absIso_hom_comp_map_j (E : TopPair.{u}) :
    (absIso A E.fst).hom ≫ (chainFunctor A).map (j E) = relπ A E := by
  have hfst : Hom.fst (j E) = 𝟙 E.fst := rfl
  refine (relπ_map A (j E)).trans ?_
  rw [hfst]
  refine (congrArg (· ≫ relπ A E) (CategoryTheory.Functor.map_id _ _)).trans ?_
  exact Category.id_comp _

/-- The chains of the subspace, of the ambient space and of the pair, as a short complex. -/
def pairSeq (E : TopPair.{u}) :
    ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) where
  f := (chainFunctor A).map (incl.map E.map)
  g := (chainFunctor A).map (j E)
  zero := by
    refine (cancel_epi (absIso A E.snd).hom).1 ?_
    rw [reassoc_of% absIso_hom_naturality A E.map]
    rw [absIso_hom_comp_map_j, map_relπ, comp_zero]

/-- The chain sequence is short exact, being isomorphic to the cokernel sequence. -/
theorem pairSeq_shortExact (E : TopPair.{u}) :
    (pairSeq A E).ShortExact := by
  have hinj := E.isEmbedding_map.injective
  have hm : Mono ((TopCat.singularChainComplex A).map E.map) :=
    mono_chainComplexMap _ _ (toSSet_map_app_injective _ hinj)
  let C := ShortComplex.mk ((TopCat.singularChainComplex A).map E.map) (relπ A E) (map_relπ A E)
  have hC : C.ShortExact := shortExact_cokernel _
  have e : C ≅ pairSeq A E := by
    refine ShortComplex.isoMk (absIso A E.snd) (absIso A E.fst) (Iso.refl _) ?_ ?_
    · exact absIso_hom_naturality A E.map
    · exact (absIso_hom_comp_map_j A E).trans (Category.comp_id _).symm
  exact ShortComplex.shortExact_of_iso e hC

/-- A map of pairs induces a morphism between their chain sequences. -/
def pairSeqMap {E F : TopPair.{u}} (φ : E ⟶ F) :
    pairSeq A E ⟶ pairSeq A F where
  τ₁ := (chainFunctor A).map (incl.map (Hom.snd φ))
  τ₂ := (chainFunctor A).map (incl.map (Hom.fst φ))
  τ₃ := (chainFunctor A).map φ
  comm₁₂ := by
    simp only [pairSeq, ← CategoryTheory.Functor.map_comp, ← Hom.w]
  comm₂₃ := by
    simp only [pairSeq, ← CategoryTheory.Functor.map_comp]
    congr 1
    ext z
    · exact z.elim
    · rfl

/-- Relative chains are projective in each degree. -/
theorem projective_chainFunctor_obj_X (E : TopPair.{u}) (i : ℕ) :
    Projective (((chainFunctor A).obj E).X i) := by
  have hinj := E.isEmbedding_map.injective
  exact projective_cokernel_chainComplexMap_X _ _ (toSSet_map_app_injective _ hinj) i

variable (V : ModuleCat.{u} A)

/-- The functor `Hom(-, V)` from chain complexes to cochain complexes. -/
abbrev homFunctor :
    (ChainComplex (ModuleCat.{u} A) ℕ)ᵒᵖ ⥤
      HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ).symm :=
  HomologicalComplex.opFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) ⋙
    Functor.mapHomologicalComplex
      ((linearYoneda A (ModuleCat.{u} A)).obj V) _

/-- Singular cohomology of pairs in integer degree `q`; negative degrees give the trivial group. -/
def cohomology (q : ℤ) :
    TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  match q with
  | Int.ofNat d =>
    cochainFunctor A V ⋙
      HomologicalComplex.homologyFunctor _ _ d ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  | Int.negSucc _ =>
    (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- Cohomology is trivial in negative degrees. -/
theorem subsingleton_cohomology_of_neg {q : ℤ} (hq : q < 0)
    (E : TopPair.{u}ᵒᵖ) : Subsingleton ((cohomology A V q).obj E) := by
  rcases q with d | d
  · exact absurd hq (Int.natCast_nonneg d).not_gt
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The image of the chain sequence of a pair under `Hom(-, V)`. -/
def pairCoseq (E : TopPair.{u}) : ShortComplex
    (HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ).symm) :=
  (pairSeq A E).op.map
    (homFunctor A V)

/-- The cochain sequence is short exact, since the chain sequence ends in a projective module in each
degree and therefore splits there. -/
theorem pairCoseq_shortExact (E : TopPair.{u}) :
    (pairCoseq A V E).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  let C := (pairSeq A E).map (HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.down ℕ) i)
  have hlast : Projective C.X₃ := projective_chainFunctor_obj_X A E i
  have hC : C.ShortExact := (pairSeq_shortExact A E).map_of_exact _
  have spl := hC.splittingOfProjective.op.map ((linearYoneda A (ModuleCat.{u} A)).obj V)
  exact ShortComplex.Splitting.shortExact spl

/-- A map of pairs induces a morphism between their cochain sequences, in the other direction. -/
def pairCoseqMap {E F : TopPair.{u}} (φ : E ⟶ F) :
    pairCoseq A V F ⟶ pairCoseq A V E :=
  CategoryTheory.Functor.map (homFunctor A V).mapShortComplex
    (ShortComplex.opMap (pairSeqMap A φ))

/-- Exactness at a trivial group is automatic. -/
private theorem exact_at_subsingleton {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    (htriv : Subsingleton G₂) (α : G₁ →+ G₂) (β : G₂ →+ G₃) : Function.Exact α β := by
  intro y
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [Subsingleton.elim y 0, map_zero]

/-- The connecting transformation, from the cohomology of the subspace in degree `n` to that of the
pair in degree `n + 1`. -/
def δ (n : ℤ) :
    proj₂.op ⋙ incl.op ⋙ cohomology A V n ⟶ cohomology A V (n + 1) := match n with
  | Int.ofNat d =>
    { app := fun E => (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        ((pairCoseq_shortExact A V E.unop).δ d (d + 1) rfl)
      naturality := fun E F φ => by
        have hnat := congrArg (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
          (HomologicalComplex.HomologySequence.δ_naturality (pairCoseqMap A V φ.unop)
            (pairCoseq_shortExact A V E.unop) (pairCoseq_shortExact A V F.unop) d (d + 1) rfl)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hnat
        exact hnat.symm }
  | Int.negSucc _ => 0

/-- In degree a natural number `d`, `δ` is the connecting map that the snake lemma gives for the
cochain sequence. -/
theorem δ_ofNat_app (d : ℕ) (E : TopPair.{u}) :
    (δ A V (Int.ofNat d)).app (op E) =
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        ((pairCoseq_shortExact A V E).δ d (d + 1) rfl) :=
  rfl

/-- In negative degrees `δ` is zero. -/
theorem δ_negSucc (d : ℕ) :
    δ A V (Int.negSucc d) = 0 :=
  rfl

section Exactness

/-- An exact short complex of modules is exact as a pair of functions. -/
theorem function_exact_of_exact (C : ShortComplex (ModuleCat.{u} A))
    (hC : C.Exact) : Function.Exact C.f.hom C.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).1 hC

variable (q : ℤ) (E : TopPair.{u})

/-- Exactness of the long sequence at the cohomology of the ambient space. -/
theorem exact_left : Function.Exact
    ((cohomology A V q).map (j E).op).hom
    ((cohomology A V q).map (incl.map E.map).op).hom := by
  rcases q with d | d
  · exact function_exact_of_exact A _ ((pairCoseq_shortExact A V E).homology_exact₂ d)
  · exact exact_at_subsingleton
      (subsingleton_cohomology_of_neg A V (Int.negSucc_lt_zero d) _) _ _

/-- Exactness of the long sequence at the cohomology of the subspace. -/
theorem exact_mid : Function.Exact
    ((cohomology A V q).map (incl.map E.map).op).hom
    ((δ A V q).app (op E)).hom := by
  rcases q with d | d
  · exact function_exact_of_exact A _
      ((pairCoseq_shortExact A V E).homology_exact₃ d (d + 1) rfl)
  · exact exact_at_subsingleton
      (subsingleton_cohomology_of_neg A V (Int.negSucc_lt_zero d) _) _ _

/-- A cochain map that is mono in degree `0` induces a mono on `H⁰`, because degree `0` has no
coboundaries. -/
theorem mono_homologyMap_zero
    {C D : HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ).symm}
    (ψ : C ⟶ D) [Mono (ψ.f 0)] :
    Mono (HomologicalComplex.homologyMap ψ 0) := by
  have hZ : Mono (HomologicalComplex.cyclesMap ψ 0) :=
    mono_of_mono_fac (HomologicalComplex.cyclesMap_i ψ 0)
  have quotIso (B : HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ).symm) :
      IsIso (B.homologyπ 0) := by
    refine B.isIso_homologyπ _ 0 rfl ?_
    exact B.shape _ _ (Nat.succ_ne_zero _)
  have hC := quotIso C
  have hD := quotIso D
  have factor : HomologicalComplex.homologyMap ψ 0 =
      inv (C.homologyπ 0) ≫ HomologicalComplex.cyclesMap ψ 0 ≫ D.homologyπ 0 :=
    (IsIso.eq_inv_comp _).2 (HomologicalComplex.homologyπ_naturality ψ 0)
  rw [factor]
  infer_instance

/-- Exactness of the long sequence at the cohomology of the pair. -/
theorem exact_right : Function.Exact
    ((δ A V q).app (op E)).hom
    ((cohomology A V (q + 1)).map (j E).op).hom :=
  match q with
  | Int.ofNat d =>
    function_exact_of_exact A _ ((pairCoseq_shortExact A V E).homology_exact₁ d (d + 1) rfl)
  | Int.negSucc 0 => by
    have hmono := (pairCoseq_shortExact A V E).mono_f
    have hH : Mono (HomologicalComplex.homologyMap (pairCoseq A V E).f 0) :=
      mono_homologyMap_zero A _
    have hinj : Function.Injective (HomologicalComplex.homologyMap (pairCoseq A V E).f 0).hom :=
      (ModuleCat.mono_iff_injective _).1 hH
    refine fun y => ⟨fun hy => ?_, fun ⟨_, hx⟩ => hx ▸ map_zero _⟩
    exact ⟨0, hinj ((map_zero _).trans hy.symm)⟩
  | Int.negSucc (d + 1) =>
    exact_at_subsingleton (subsingleton_cohomology_of_neg A V (Int.negSucc_lt_zero d) _) _ _

end Exactness

/-- Excision: removing from the pair `(Z, B)` a set `W` whose closure lies in the interior of `B`
induces an isomorphism on cohomology. -/
theorem excision (q : ℤ) (Z : TopCat.{u}) (B W : Set Z)
    (hWB : closure W ⊆ interior B) :
    IsIso ((cohomology A V q).map (pairIncl Z B Wᶜ).op) := by
  rcases q with d | d
  · have hqis := quasiIso_cochainFunctor_map_pairIncl_compl A V Z B W hWB
    refine Functor.map_isIso
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
      (HomologicalComplex.homologyMap ((cochainFunctor A V).map (pairIncl Z B Wᶜ).op) d)
  · exact inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))

end SingularCohomology
