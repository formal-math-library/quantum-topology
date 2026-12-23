/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TensorAdjoints

/-!
# Arrows between tensor products that come from the entries

An arrow between families over `Δ[1]` of tensor products of presentable infinity-categories is right
adjointable if it comes from an arrow between the families of their entries, of which each is
invertible, or has a good right adjoint and joins constant families.

## Main definitions and results

* `InfinityCat.cubeIso`: the cube as the nerve of its corners.
* `Supplements.PrLModel.isAdjointableArrow_tensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (uncurry)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

noncomputable section

namespace InfinityCat

/-- The corners of a cube. -/
abbrev CubeCorner : Type u :=
  SquareCorner.{u} × ULift.{u} (Fin 2)

instance : Quiver.IsThin CubeCorner.{u} := fun _ _ =>
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The cube is the nerve of the category of its corners. -/
def cubeIso : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ≅ nerve CubeCorner.{u} :=
  (prodStdSimplex.isoNerve.{u} 1 1 ⊗ᵢ stdSimplex.isoNerve.{u} 1) ≪≫ (nerveProdIso _ _).symm

/-- The edges of the cube. -/
def cubeHom {a b c d i j : Fin 2} (h : a ≤ c := by decide) (h' : b ≤ d := by decide)
    (h'' : i ≤ j := by decide) :
    ((squareCorner a b, ⟨i⟩) : CubeCorner.{u}) ⟶ (squareCorner c d, ⟨j⟩) :=
  (cornerLe h h', homOfLE h'')

/-- The edges of the cube at one end of the last side. -/
theorem cubeIso_end (a b c d i : Fin 2) (h : a ≤ c) (h' : b ≤ d) :
    cubeIso.{u}.hom.app _ ((unitSquareEdge a b c d h h').edge,
      (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) =
        (nerve.edgeMk (cubeHom.{u} h h' (le_refl i))).edge :=
  nerve_ext_of_thin fun k => by
    fin_cases k <;> rfl

/-- The edges of the cube along the last side. -/
theorem cubeIso_side (a b : Fin 2) :
    cubeIso.{u}.hom.app _ (((Δ[1] : SSet.{u}) ⊗ Δ[1]).σ 0 (unitSquareVertex a b),
      SSet.yonedaEquiv (𝟙 Δ[1])) =
        (nerve.edgeMk (cubeHom.{u} (le_refl a) (le_refl b) (Fin.zero_le 1))).edge :=
  nerve_ext_of_thin fun k => by
    fin_cases k <;> rfl

variable {V K : SSet.{u}} (s : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V)

/-- A family of edges, as a homotopy. -/
abbrev familyHomotopy : K ⊗ Δ[1] ⟶ V :=
  (β_ _ _).hom ≫ uncurry s

/-- The edges of a family at one end. -/
theorem familyHomotopy_end (e : K _⦋1⦌) (i : Fin 2) :
    (familyHomotopy s).app _ (e, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) =
      (SSet.evalAt V (stdSimplex.obj₀Equiv.symm i)).app _ (s.app _ e) := by
  rw [← NatTrans.comp_app_apply, comp_evalAt, ← InfinityCat.const_app_one (A := K) _ e]
  rfl

/-- The edges of a family. -/
theorem familyHomotopy_side (v : K _⦋0⦌) :
    (familyHomotopy s).app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) =
      SSet.yonedaEquiv (homOfVertex (s.app _ v)) := by
  rw [homOfVertex_app, SSet.yonedaEquiv_comp, ← InfinityCat.const_app_one (A := Δ[1]) v
    (SSet.yonedaEquiv (𝟙 Δ[1]))]
  rfl

end InfinityCat

namespace Supplements.PrLModel

open InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {S : PrLModel} {n : ℕ}

/-- Arrows of single presentable infinity-categories have cartesian lifts. -/
theorem exists_isCartesianEdge (f : S.V _⦋1⦌) (hf : S.proj.app _ f = NFin.{1}.σ 0 (NFin.pt 1))
    (y : catElements S.categories _⦋0⦌) (hy : S.V.δ 0 f = S.familyObjectsProj.app _ y) :
    ∃ e : (catElements S.categories) _⦋1⦌, (catElements S.categories).δ 0 e = y ∧
      S.familyObjectsProj.app _ e = f ∧ SSet.IsCartesianEdge S.familyObjectsProj e := by
  have hq := S.isCoCartesianFibration_familyObjectsProj
  have := hq.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.proj
  let e : Edge (S.V.δ 1 f) (S.V.δ 0 f) := Edge.mk f rfl rfl
  have hv (i : Fin 2) : S.proj.app _ (S.V.δ i f) = NFin.pt 1 := by
    rw [δ_naturality_apply, hf]
    fin_cases i
    · exact δ_comp_σ_self_apply 0 _
    · exact δ_comp_σ_succ_apply 0 _
  obtain ⟨β, hβ, hF⟩ := catElements.exists_isEquivalence_fibre S.categories
  have hQ s := quasicategory_fibre S.familyObjectsProj s
  have hP (i : Fin 2) :
      InfinityCat.IsPresentable.{0} (fibre S.familyObjectsProj (S.V.δ i f) : SSet.{1}) :=
    (hβ _).isPresentable_iff.2 (isPresentable (hv i))
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq e
  have hTp : SSet.PreservesSmallColimits.{0} T :=
    preservesSmallColimits_of_comp_isEquivalence (hβ _)
      ((preservesSmallColimits_iff_of_areNaturallyEquivalent (hF e T hT)).2
        (PresentableObj.preservesSmallColimits_comp (hβ _).preservesSmallColimits
          (preservesSmallColimits_functorOf (e := e) hf)))
  exact exists_isCartesianEdge_of_hasTerminalArrows hq e hT
    (hasTerminalArrows_of_preservesSmallColimits (hP 1) (hP 0) hTp) y hy.symm

/-- Invertible entries have good right adjoints. -/
theorem hasAdjointAt_of_isInvertibleEntry {x x' : S.V _⦋0⦌} {d : Edge x x'}
    (hd : S.proj.app _ d.edge = NFin.{1}.σ 0 (NFin.pt n)) {k : Fin n}
    (h : IsInvertibleEntry S.proj k d.edge) : S.HasAdjointAt k d.edge := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory S.V :=
    have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
    have := hS.1
    quasicategory_of_innerFibration S.proj
  have hx' : S.proj.app _ x' = NFin.pt n := by
    rw [← d.tgt_eq, δ_naturality_apply, hd]
    exact δ_comp_σ_self_apply 0 _
  obtain ⟨r, hr, hrp, hrc⟩ := hS.2 x' (NFin.rho n k).edge ((NFin.rho n k).src_eq.trans hx'.symm)
  let r' : Edge x' (S.V.δ 0 r) := Edge.mk r hr rfl
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (E := S.V)
    (SSet.Truncated.HomotopyCategory.homMk d.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk r'.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff d r' s).2 hs.symm
  have hsc : IsCoCartesianEdge S.proj s.edge := by
    have := h t.simplex t.d₂ (by rw [t.d₀]; exact hrp) (by rw [t.d₀]; exact hrc)
    rwa [t.d₁] at this
  have hsp : S.proj.app _ s.edge = (NFin.rho n k).edge := by
    have e₂ : NFin.{1}.δ 2 (S.proj.app _ t.simplex) =
        NFin.{1}.δ 2 (NFin.{1}.σ 0 (NFin.rho n k).edge) := by
      rw [← δ_naturality_apply, t.d₂, hd]
      exact ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
        (congrArg (NFin.{1}.σ 0) (NFin.rho n k).src_eq)).symm
    have e₀ : NFin.{1}.δ 0 (S.proj.app _ t.simplex) =
        NFin.{1}.δ 0 (NFin.{1}.σ 0 (NFin.rho n k).edge) := by
      rw [← δ_naturality_apply, t.d₀]
      exact hrp.trans (δ_comp_σ_self_apply (0 : Fin 2) _).symm
    have e : S.proj.app _ t.simplex = NFin.{1}.σ 0 (NFin.rho n k).edge := nerve_ext_two e₂ e₀
    rw [← t.d₁, δ_naturality_apply, e]
    exact δ_comp_σ_succ_apply (0 : Fin 2) _
  let c := Edge.id (S.V.δ 0 r)
  obtain ⟨G, hG, -, ⟨i⟩, ⟨j⟩⟩ := exists_adjoints_of_isEquivalence (Φ := S.functorOf c)
    (CatTransfer.isEquivalence_functor ((isInvertibleEdge_id (X := SSet.uliftFunctor.{2}.obj S.V)
      ⟨S.V.δ 0 r⟩).map S.categories))
  exact ⟨x, x', _, _, d, s, r', c, s, rfl, ⟨Edge.CompStruct.compId s⟩, ⟨t⟩, ⟨hsp, hsc⟩, ⟨hrp, hrc⟩,
    G, hG, IsEquivalence.preservesSmallColimits ⟨inferInstance, inferInstance, (S.functorOf c).hom,
      (areNaturallyEquivalent_hom_of_iso j).symm, (areNaturallyEquivalent_hom_of_iso i).symm⟩⟩

/-- **Arrows between tensor products that come from the entries are right adjointable.**  Let `s` be
a square of families over `Δ[1]`, from an arrow between families of length `n` to one between their
tensor products.  If each entry is invertible, or joins constant families and has a good right
adjoint, then the arrow of tensor products is right adjointable. -/
theorem isAdjointableArrow_tensor {s : Δ[1] ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{1})).obj S.V}
    (he : ∀ i : Fin 2, S.proj.app _ ((SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
      (s.app _ (unitSquareEdge 0 0 1 0).edge)) = NFin.{1}.σ 0 (NFin.pt n))
    (hf : ∀ a : Fin 2, S.proj.app _ (SSet.yonedaEquiv (homOfVertex
      (s.app _ (unitSquareVertex a 0)))) = NFin.{1}.σ 0 (NFin.pt n))
    (ht : ∀ a i : Fin 2, S.proj.app _ ((SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
        (s.app _ (unitSquareEdge a 0 a 1 le_rfl (by decide)).edge)) = (NFin.fold n).edge ∧
      IsCoCartesianEdge S.proj ((SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
        (s.app _ (unitSquareEdge a 0 a 1 le_rfl (by decide)).edge)))
    (hi : ∀ k : Fin n, (∀ i : Fin 2, IsInvertibleEntry S.proj k ((SSet.evalAt S.V
        (stdSimplex.obj₀Equiv.symm i)).app _ (s.app _ (unitSquareEdge 0 0 1 0).edge))) ∨
      (∀ a : Fin 2, IsInvertibleEntry S.proj k (SSet.yonedaEquiv (homOfVertex
        (s.app _ (unitSquareVertex a 0))))) ∧
      ∀ i : Fin 2, S.HasAdjointAt k ((SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
        (s.app _ (unitSquareEdge 0 0 1 0).edge)))
    {a b : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌} {v : Edge a b}
    (hv : ((ihom (Δ[1] : SSet.{1})).map (underlying S.proj).ι).app _ v.edge =
      s.app _ (unitSquareEdge 0 1 1 1).edge) :
    IsAdjointableArrow (catElements.proj
      (SSet.uliftFunctor.{2, 1}.map (underlying S.proj).ι ≫ S.categories)) v := by
  have hq := S.isCoCartesianFibration_familyObjectsProj
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  have : Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  have ha (i : Fin 2) (k : Fin n) : S.HasAdjointAt k ((SSet.evalAt S.V
      (stdSimplex.obj₀Equiv.symm i)).app _ (s.app _ (unitSquareEdge 0 0 1 0).edge)) :=
    (hi k).elim (fun h => hasAdjointAt_of_isInvertibleEntry
      (d := ((unitSquareEdge 0 0 1 0).map s).map (SSet.evalAt S.V _)) (he i) (h i)) fun h => h.2 i
  have hι : (underlying S.proj).ι ≫ S.proj = SSet.const (NFin.pt 1) := fibre_ι_comp _ _
  have hι' (x : (underlying S.proj : SSet.{1}) _⦋1⦌) :
      S.proj.app _ ((underlying S.proj).ι.app _ x) = NFin.{1}.σ 0 (NFin.pt 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hι _) x).trans (InfinityCat.const_app_one _ _)
  let g : nerve CubeCorner.{1} ⟶ S.V := cubeIso.inv ≫ familyHomotopy s
  have : InnerFibration (pullback.snd S.familyObjectsProj g) :=
    (hq.of_isPullback (.of_hasPullback _ _)).1
  have hg (x) : g.app _ (cubeIso.hom.app _ x) = (familyHomotopy s).app (op ⦋1⦌) x := by
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id_assoc]
  have g₁ (a b c d i : Fin 2) (h : a ≤ c) (h' : b ≤ d) :
      g.app _ (nerve.edgeMk (cubeHom.{1} h h' (le_refl i))).edge =
        (SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
          (s.app _ (unitSquareEdge a b c d h h').edge) :=
    ((congrArg (g.app _) (cubeIso_end a b c d i h h').symm).trans (hg _)).trans
      (familyHomotopy_end s _ i)
  have g₂ (a b : Fin 2) :
      g.app _ (nerve.edgeMk (cubeHom.{1} (le_refl a) (le_refl b) (Fin.zero_le 1))).edge =
        SSet.yonedaEquiv (homOfVertex (s.app _ (unitSquareVertex a b))) :=
    ((congrArg (g.app _) (cubeIso_side a b).symm).trans (hg _)).trans (familyHomotopy_side s _)
  -- the arrow of tensor products
  have hvi (i : Fin 2) : S.proj.app _ ((SSet.evalAt S.V (stdSimplex.obj₀Equiv.symm i)).app _
      (s.app _ (unitSquareEdge 0 1 1 1).edge)) = NFin.{1}.σ 0 (NFin.pt 1) := by
    rw [← hv]
    exact hι' ((SSet.evalAt (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm i)).app _
      v.edge)
  have hvs (c : Fin 2) : S.proj.app _ (SSet.yonedaEquiv (homOfVertex
      (s.app _ (unitSquareVertex c 1)))) = NFin.{1}.σ 0 (NFin.pt 1) := by
    obtain ⟨w, hw⟩ : ∃ w, ((ihom (Δ[1] : SSet.{1})).map (underlying S.proj).ι).app _ w =
        s.app _ (unitSquareVertex c 1) := by
      fin_cases c
      · refine ⟨a, ?_⟩
        rw [← v.src_eq, δ_naturality_apply, hv, ← δ_naturality_apply, Edge.src_eq]
        rfl
      · refine ⟨b, ?_⟩
        rw [← v.tgt_eq, δ_naturality_apply, hv, ← δ_naturality_apply, Edge.tgt_eq]
        rfl
    rw [← hw, homOfVertex_map, SSet.yonedaEquiv_comp]
    exact hι' _
  let m : SquareCorner.{1} ⥤ CubeCorner.{1} :=
    { obj := fun c => (squareCorner c.down.1 1, ⟨c.down.2⟩)
      map := fun {c d} f => cubeHom (leOfHom f).1 le_rfl (leOfHom f).2
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  have along : IsRightAdjointableAlong (pullback.snd S.familyObjectsProj g)
      (m.map (cornerLe (i := 0) (j := 0) (k := 1) (l := 0)))
      (m.map (cornerLe (i := 0) (j := 0) (k := 0) (l := 1)))
      (m.map (cornerLe (i := 1) (j := 0) (k := 1) (l := 1)))
      (m.map (cornerLe (i := 0) (j := 1) (k := 1) (l := 1))) :=
    isRightAdjointableAlong_tensor (n := n)
      (e := cubeHom (a := 0) (b := 0) (c := 1) (d := 0) (i := 0) (j := 0))
      (f := cubeHom (a := 0) (b := 0) (c := 0) (d := 0) (i := 0) (j := 1))
      (f' := cubeHom (a := 1) (b := 0) (c := 1) (d := 0) (i := 0) (j := 1))
      (e' := cubeHom (a := 0) (b := 0) (c := 1) (d := 0) (i := 1) (j := 1))
      (t₀ := cubeHom (a := 0) (b := 0) (c := 0) (d := 1) (i := 0) (j := 0))
      (t₁ := cubeHom (a := 1) (b := 0) (c := 1) (d := 1) (i := 0) (j := 0))
      (t₀' := cubeHom (a := 0) (b := 0) (c := 0) (d := 1) (i := 1) (j := 1))
      (t₁' := cubeHom (a := 1) (b := 0) (c := 1) (d := 1) (i := 1) (j := 1))
      ((congrArg _ (g₁ 0 0 1 0 0 _ _)).trans (he 0)) ((congrArg _ (g₂ 0 0)).trans (hf 0))
      ((congrArg _ (g₂ 1 0)).trans (hf 1)) ((congrArg _ (g₁ 0 0 1 0 1 _ _)).trans (he 1))
      ((congrArg _ (g₁ 0 1 1 1 0 _ _)).trans (hvi 0)) ((congrArg _ (g₂ 0 1)).trans (hvs 0))
      ((congrArg _ (g₂ 1 1)).trans (hvs 1)) ((congrArg _ (g₁ 0 1 1 1 1 _ _)).trans (hvi 1))
      ((g₁ 0 0 0 1 0 le_rfl (Fin.zero_le 1)).symm ▸ ht 0 0)
      ((g₁ 1 0 1 1 0 le_rfl (Fin.zero_le 1)).symm ▸ ht 1 0)
      ((g₁ 0 0 0 1 1 le_rfl (Fin.zero_le 1)).symm ▸ ht 0 1)
      ((g₁ 1 0 1 1 1 le_rfl (Fin.zero_le 1)).symm ▸ ht 1 1)
      (fun k => (g₁ 0 0 1 0 0 (Fin.zero_le 1) le_rfl).symm ▸ ha 0 k)
      (fun k => (g₁ 0 0 1 0 1 (Fin.zero_le 1) le_rfl).symm ▸ ha 1 k)
      fun k => (hi k).imp
        (fun h => ⟨(g₁ 0 0 1 0 0 (Fin.zero_le 1) le_rfl).symm ▸ h 0,
          (g₁ 0 0 1 0 1 (Fin.zero_le 1) le_rfl).symm ▸ h 1⟩)
        fun h => ⟨(g₂ 0 0).symm ▸ h.1 0, (g₂ 1 0).symm ▸ h.1 1⟩
  have key := isRightAdjointableSquare_of_along m hq (fun y f hy hf => exists_isCartesianEdge f (by
    rw [hf]
    exact (congrArg _ (g₁ 0 1 1 1 1 _ _)).trans (hvi 1)) y hy) along
  refine IsRightAdjointableSquare.of_isPullback hq
    (isPullback_elementsPull CatObj.forget (underlying S.proj).ι S.categories)
    (fun y f hy => exists_isCartesianEdge _ (hι' f) y hy) ?_
  have e₀ : (prodStdSimplex.isoNerve.{1} 1 1).hom ≫ nerveMap m =
      SSet.yonedaEquiv.symm (unitSquareEdge 0 1 1 1).edge ▷ Δ[1] ≫ cubeIso.hom :=
    nerve_hom_ext_of_isThin fun k => by
      obtain ⟨c, d, rfl⟩ := exists_eq_unitSquareVertex k
      refine nerve_ext_of_thin fun r => ?_
      fin_cases r
      fin_cases c <;> fin_cases d <;> rfl
  refine (congrArg (IsRightAdjointableSquare S.familyObjectsProj) ?_).mp key
  rw [← Category.assoc, e₀, Category.assoc, Iso.hom_inv_id_assoc, prismOf, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hv,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

end Supplements.PrLModel

end
