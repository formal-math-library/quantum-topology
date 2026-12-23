/-
The idempotents of sheaves given by a decomposition into open pieces.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.IdempotentSplitting
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Multiplication by the indicator of a piece

For a decomposition of a space into disjoint open pieces, sending a section to its restriction to
one piece, extended by zero, is a natural idempotent endomorphism of the identity of sheaves of
modules; for finitely many pieces these have sum one.  It kills the sheaves whose stalks on the
piece vanish, so complexes with cohomology sheaves in one degree on each piece are split.

## Main results

* `FarTopology.SkeinFloer.pieceEndo`: the idempotent of a piece.
* `FarTopology.SkeinFloer.sum_pieceEndo`, `FarTopology.SkeinFloer.pieceEndo_idem`.
* `FarTopology.SkeinFloer.pieceEndo_app_eq_zero`: it kills what vanishes on the piece.
* `FarTopology.SkeinFloer.hom_ext_of_pieces`, `FarTopology.SkeinFloer.exists_iso_of_pieces`: maps
  of complexes concentrated on each piece in one degree.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X : TopCat.{u}} {ι : Type*} {S : ι → Opens X}
  (hd : Pairwise fun a b => Disjoint (S a) (S b)) (hc : ⨆ a, S a = ⊤)

include hc in
/-- An open set is covered by its intersections with the pieces. -/
theorem le_iSup_inf_piece (U : Opens X) : U ≤ ⨆ a, U ⊓ S a := by
  rw [← inf_iSup_eq, hc, inf_top_eq]

include hd hc in
open scoped Classical in
/-- A section has a unique extension by zero of its restriction to a piece. -/
theorem existsUnique_pieceSection (F : TopCat.Sheaf (ModuleCat.{u} R) X) (i : ι) (U : Opens X)
    (s : F.obj.obj (op U)) :
    ∃! t : F.obj.obj (op U), ∀ a, F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op t =
      if a = i then F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op s else 0 := by
  refine F.existsUnique_gluing' (fun a => U ⊓ S a) U (fun a => homOfLE inf_le_left)
    (le_iSup_inf_piece hc U) _ fun a b => ?_
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · have : Subsingleton (F.obj.obj (op ((U ⊓ S a) ⊓ (U ⊓ S b)))) := by
      rw [show (U ⊓ S a) ⊓ (U ⊓ S b) = ⊥ from le_bot_iff.1
        ((inf_le_inf inf_le_right inf_le_right).trans (hd hab).le_bot)]
      exact ModuleCat.subsingleton_of_isZero (F.isTerminalOfEmpty).isZero
    exact Subsingleton.elim _ _

open scoped Classical in
/-- The restriction to a piece extended by zero, as a map of sections. -/
def pieceSection (F : TopCat.Sheaf (ModuleCat.{u} R) X) (i : ι) (U : Opens X) :
    F.obj.obj (op U) →ₗ[R] F.obj.obj (op U) where
  toFun s := (existsUnique_pieceSection hd hc F i U s).choose
  map_add' s t := ((existsUnique_pieceSection hd hc F i U (s + t)).choose_spec.2 _ fun a => by
    rw [map_add, (existsUnique_pieceSection hd hc F i U s).choose_spec.1 a,
      (existsUnique_pieceSection hd hc F i U t).choose_spec.1 a, map_add]
    split_ifs <;> simp).symm
  map_smul' c s := ((existsUnique_pieceSection hd hc F i U (c • s)).choose_spec.2 _ fun a => by
    rw [RingHom.id_apply, map_smul, (existsUnique_pieceSection hd hc F i U s).choose_spec.1 a,
      map_smul]
    split_ifs <;> simp).symm

open scoped Classical in
/-- The extension by zero restricts to the section on its piece and to zero on the others. -/
theorem map_pieceSection (F : TopCat.Sheaf (ModuleCat.{u} R) X) (i a : ι) (U : Opens X)
    (s : F.obj.obj (op U)) :
    F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op (pieceSection hd hc F i U s) =
      if a = i then F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op s else 0 :=
  (existsUnique_pieceSection hd hc F i U s).choose_spec.1 a

include hc in
/-- Sections which agree on every piece are equal. -/
theorem section_ext_pieces (F : TopCat.Sheaf (ModuleCat.{u} R) X) {U : Opens X}
    {s t : F.obj.obj (op U)}
    (h : ∀ a, F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op s =
      F.obj.map (homOfLE (inf_le_left : U ⊓ S a ≤ U)).op t) : s = t :=
  F.eq_of_locally_eq' (fun a => U ⊓ S a) U (fun _ => homOfLE inf_le_left)
    (le_iSup_inf_piece hc U) s t h

open scoped Classical in
/-- The idempotent of a piece. -/
def pieceEndo (i : ι) :
    𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) ⟶ 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) where
  app F := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (pieceSection hd hc F i U.unop)
      naturality := fun U V f => ModuleCat.hom_ext <| LinearMap.ext fun s => by
        refine section_ext_pieces hc F fun a => ?_
        have hVU : V.unop ⊓ S a ≤ U.unop ⊓ S a := inf_le_inf_right _ (leOfHom f.unop)
        have e : ∀ t : F.obj.obj U,
            F.obj.map (homOfLE (inf_le_left : V.unop ⊓ S a ≤ V.unop)).op (F.obj.map f t) =
              F.obj.map (homOfLE hVU).op
                (F.obj.map (homOfLE (inf_le_left : U.unop ⊓ S a ≤ U.unop)).op t) := fun t => by
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
            ← F.obj.map_comp]
          rfl
        change F.obj.map _ (pieceSection hd hc F i V.unop (F.obj.map f s)) =
          F.obj.map _ (F.obj.map f (pieceSection hd hc F i U.unop s))
        rw [map_pieceSection, e, e, map_pieceSection]
        split_ifs <;> simp }
  naturality F G φ := by
    refine ObjectProperty.hom_ext _ ?_
    ext U s
    refine section_ext_pieces hc G fun a => ?_
    change G.obj.map _ (pieceSection hd hc G i U.unop (φ.hom.app U s)) =
      G.obj.map _ (φ.hom.app U (pieceSection hd hc F i U.unop s))
    rw [map_pieceSection]
    have e : ∀ t : F.obj.obj U,
        G.obj.map (homOfLE (inf_le_left : U.unop ⊓ S a ≤ U.unop)).op (φ.hom.app U t) =
          φ.hom.app _ (F.obj.map (homOfLE (inf_le_left : U.unop ⊓ S a ≤ U.unop)).op t) := fun t =>
      (ConcreteCategory.congr_hom (φ.hom.naturality _) t).symm
    rw [e, e, map_pieceSection]
    split_ifs <;> simp

/-- The idempotent of a piece is idempotent. -/
theorem pieceEndo_idem (i : ι) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    (pieceEndo (R := R) hd hc i).app F ≫ (pieceEndo hd hc i).app F =
      (pieceEndo hd hc i).app F := by
  refine ObjectProperty.hom_ext _ ?_
  ext U s
  refine section_ext_pieces hc F fun a => ?_
  change F.obj.map _ (pieceSection hd hc F i U.unop (pieceSection hd hc F i U.unop s)) =
    F.obj.map _ (pieceSection hd hc F i U.unop s)
  rw [map_pieceSection, map_pieceSection]
  split_ifs <;> rfl

/-- The idempotents of finitely many pieces have sum one. -/
theorem sum_pieceEndo [Fintype ι] (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    ∑ i, (pieceEndo (R := R) hd hc i).app F = 𝟙 F := by
  classical
  refine ObjectProperty.hom_ext _ ?_
  ext U s
  refine section_ext_pieces hc F fun a => ?_
  have h : ((∑ i, (pieceEndo (R := R) hd hc i).app F).hom.app U) s =
      ∑ i, pieceSection hd hc F i U.unop s :=
    map_sum (AddMonoidHom.mk' (fun φ : F ⟶ F => φ.hom.app U s) fun _ _ => rfl)
      (fun i => (pieceEndo (R := R) hd hc i).app F) _
  refine (congrArg _ h).trans ?_
  rw [map_sum]
  exact (Finset.sum_eq_single a
    (fun b _ hba => (map_pieceSection hd hc F b a _ s).trans (if_neg (Ne.symm hba)))
    (fun h => (h (Finset.mem_univ a)).elim)).trans
    ((map_pieceSection hd hc F a a _ s).trans (if_pos rfl))

/-- The idempotent of a piece kills a sheaf whose stalks at the points of the piece vanish. -/
theorem pieceEndo_app_eq_zero (i : ι) (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (h : ∀ x ∈ S i, IsZero (F.presheaf.stalk x)) : (pieceEndo (R := R) hd hc i).app F = 0 := by
  refine ObjectProperty.hom_ext _ ?_
  ext U s
  refine section_ext_pieces hc F fun a => ?_
  refine ((map_pieceSection hd hc F i a _ s).trans ?_).trans (map_zero _).symm
  split_ifs with ha
  · refine TopCat.Presheaf.section_ext F _ _ _ fun x hx => ?_
    have := ModuleCat.subsingleton_of_isZero (h x (ha ▸ hx.2))
    exact Subsingleton.elim _ _
  · rfl

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] [Finite ι] {d : ι → ℤ}
  {C C' : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
  (hC : ∀ i j, j ≠ d i → ∀ x ∈ S i, IsZero ((C.homology j).presheaf.stalk x))
  (hC' : ∀ i j, j ≠ d i → ∀ x ∈ S i, IsZero ((C'.homology j).presheaf.stalk x))

include hd hc hC hC'

/-- Maps between complexes with cohomology sheaves in one degree on each piece are determined by
the cohomology sheaves. -/
theorem hom_ext_of_pieces (f g : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj C')
    (h : ∀ j, (DerivedCategory.homologyFunctor _ j).map f =
      (DerivedCategory.homologyFunctor _ j).map g) : f = g :=
  have := Fintype.ofFinite ι
  hom_ext_of_idempotents (pieceEndo_idem hd hc) (sum_pieceEndo hd hc)
    (fun i j hj => pieceEndo_app_eq_zero hd hc i _ (hC i j hj))
    (fun i j hj => pieceEndo_app_eq_zero hd hc i _ (hC' i j hj)) f g h

/-- Isomorphisms of the cohomology sheaves lift. -/
theorem exists_iso_of_pieces (φ : ∀ j, C.homology j ≅ C'.homology j) :
    ∃ f : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj C', ∀ j,
      (DerivedCategory.homologyFunctor _ j).map f.hom ≫
          (DerivedCategory.homologyFunctorFactors _ j).hom.app C' =
        (DerivedCategory.homologyFunctorFactors _ j).hom.app C ≫ (φ j).hom :=
  have := Fintype.ofFinite ι
  exists_iso_of_idempotents (pieceEndo_idem hd hc) (sum_pieceEndo hd hc)
    (fun i j hj => pieceEndo_app_eq_zero hd hc i _ (hC i j hj))
    (fun i j hj => pieceEndo_app_eq_zero hd hc i _ (hC' i j hj)) φ

end FarTopology.SkeinFloer

end
