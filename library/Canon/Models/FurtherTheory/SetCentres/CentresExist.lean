import Canon.Lemmas.FurtherTheory.SetCentres.ActionOfFunctor
import Canon.Lemmas.FurtherTheory.SetCentres.ActionTransport
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Models.FurtherTheory.SetCentres.EndomorphismCentre
import Canon.Models.FurtherTheory.SetCentres.PointedSets

/-!
# Every algebra over the little `0`-cubes in sets has a centre

The centre is the monoid of all maps of the set to itself.

## Main results

* `FurtherTheory.SetCentres.exists_actsByAll`: an action of the algebra part by all maps.
* `FurtherTheory.SetCentres.exists_isCentre`
* `FurtherTheory.SetCentres.actsByAll_of_isCentre`: every centre acts by all maps.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-- Functors with naturally equivalent maps of nerves are isomorphic. -/
theorem nonempty_iso_of_nerveMap {J D : Type 1} [Category.{0} J] [Category.{0} D] {S : SSet.{1}}
    {q : nerve D ⟶ S} {F G : J ⥤ D} (h : AreNaturallyEquivalentOver q (nerveMap F) (nerveMap G)) :
    Nonempty (F ≅ G) := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  have hi : ∀ x, IsIso (nerve.homEquiv (componentEdge H h₀ h₁ x)) := fun x =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' _) (component_eq_app_σ H x) (hH x))
  refine ⟨NatIso.ofComponents (fun j => @asIso _ _ _ _ _ (hi (nerveEquiv.symm j))) fun f => ?_⟩
  have hf := homEquiv_map_comp_componentEdge H h₀ h₁ (nerve.edgeMk f)
  rw [nerve.homEquiv_edgeMk_map_nerveMap, nerve.homEquiv_edgeMk_map_nerveMap] at hf
  exact hf

/-- The functor of families of colours is the restriction to a family of points. -/
theorem nerveMap_colours (Φ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd)
    (K : RectFam.{1} 0) :
    nerveMap (colours Φ K) = lift (𝟙 _) (SSet.const (nerveEquiv.symm K)) ≫ Φ := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨c, c', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (SSet.const (nerveEquiv.symm K) : nerve ModuleFamily.{1} ⟶ nerve (RectFam.{1} 0)).app
      (op ⦋1⦌) (ComposableArrows.mk₁ f) = (nerve.edgeMk (𝟙 K)).edge :=
    (const_app_one _ _).trans (congrArg Edge.edge (nerve.edgeMk_id K)).symm
  exact (nerveMap_app_mk₁ (F := colours Φ K) f).trans
    (((nerve.mk₁_homEquiv_apply ((pairEdge (nerve.edgeMk f) (𝟙 K)).map Φ)).trans
      (ComposableArrows.mk₁_hom _)).trans (congrArg (Φ.app (op ⦋1⦌)) (Prod.ext rfl h.symm)))

/-- Natural equivalence of maps of two variables gives isomorphic functors of families of
colours. -/
theorem nonempty_colours_iso {Φ Ψ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
    (h : AreNaturallyEquivalentOver TypeProd.proj Φ Ψ) (K : RectFam.{1} 0) :
    Nonempty (colours Φ K ≅ colours Ψ K) :=
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  nonempty_iso_of_nerveMap (q := TypeProd.proj) (by
    rw [nerveMap_colours, nerveMap_colours]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h)

/-- Acting by all maps does not change under natural equivalence. -/
theorem ActsByAll.of_equivalence
    {Φ Ψ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
    (h : ActsByAll (colours Φ onePoint ⋙ total))
    (e : AreNaturallyEquivalentOver TypeProd.proj Φ Ψ) :
    ActsByAll (colours Ψ onePoint ⋙ total) :=
  h.of_iso (Functor.isoWhiskerRight (nonempty_colours_iso e onePoint).some total)

variable (B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌)

/-- The base point of the set of an algebra is the value of its unit. -/
instance : Zero (algebraSet B) :=
  ⟨total.map ((functorOfNerveMap (familyAlgebra B)).map (fromNoPoint onePoint))
    (nonempty_total_noPoint (isFamilyAlgebra_familyAlgebra B).snd_over
      (stdSimplex.obj₀Equiv.symm 0)).some⟩

/-- The unit of an algebra goes to the base point. -/
theorem map_unit_eq (f : noPoint ⟶ onePoint)
    (x : total.obj ((functorOfNerveMap (familyAlgebra B)).obj noPoint)) :
    total.map ((functorOfNerveMap (familyAlgebra B)).map f) x = 0 := by
  obtain rfl : f = fromNoPoint onePoint :=
    Subtype.ext (Subtype.ext (funext fun i : Fin 0 => i.elim0))
  obtain ⟨P, -⟩ := exists_pairIndex (isFamilyAlgebra_familyAlgebra B).snd_over
  exact congrArg _ (funext fun i => (P (stdSimplex.obj₀Equiv.symm 0) noPoint i).2.elim0)

section Standard

variable (A : Type) [Zero A]

/-- The action of all maps of a pointed set on the families of unions of points. -/
def standardMap : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶ nerve TypeProd :=
  have := isIso_rectNerve_zero.{1}
  nerve ModuleFamily.{1} ◁ inv (rectNerve.{1} 0) ≫ endPairing A

/-- On the nerve of the category of families of unions of points this is the action. -/
theorem whiskerLeft_standardMap :
    nerve ModuleFamily.{1} ◁ rectNerve 0 ≫ standardMap A = endPairing A := by
  have := isIso_rectNerve_zero.{1}
  rw [standardMap, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- The action lies over the smash product. -/
theorem standardMap_comp_proj : standardMap A ≫ TypeProd.proj =
    smashProj moduleEnvelope (cubeFamilies.proj.{1} 0) := by
  have := isIso_rectNerve_zero.{1}
  have h : nerve ModuleFamily.{1} ◁ rectNerve 0 ≫ smashProj moduleEnvelope
      (cubeFamilies.proj.{1} 0) = smashProj moduleEnvelope (nerveMap (RectFam.index 0)) := by
    rw [← rectNerve_comp_proj 0]
    rfl
  rw [standardMap, Category.assoc, (isPairing_endPairing A).over, ← h, ← whiskerLeft_comp_assoc,
    IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The action sends pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_standardMap (e : (nerve ModuleFamily.{1}) _⦋1⦌)
    (e' : (cubeFamilies.{1} 0 : SSet.{1}) _⦋1⦌) (he : IsCoCartesianEdge moduleEnvelope e)
    (he' : IsCoCartesianEdge (cubeFamilies.proj.{1} 0) e') :
    IsCoCartesianEdge TypeProd.proj ((standardMap A).app _ (e, e')) := by
  have := isIso_rectNerve_zero.{1}
  obtain ⟨c, c', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨x, rfl⟩ := ((isIso_iff_bijective ((rectNerve.{1} 0).app (op ⦋1⦌))).1 inferInstance).2 e'
  obtain ⟨K, K', g, rfl⟩ := ComposableArrows.mk₁_surjective x
  exact (congrArg (fun φ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd =>
    IsCoCartesianEdge TypeProd.proj (φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f, ComposableArrows.mk₁ g))) (whiskerLeft_standardMap A)).mpr
        ((isPairing_endPairing A).coCartesian f g he he')

/-- The action of all maps of a pointed set is an action on the algebra of the pointed set. -/
theorem exists_standardAction :
    ∃ (B' : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌)
      (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B' : SSet.{1}) _⦋0⦌),
      pairing F = endPairing A := by
  obtain ⟨B', F, hF⟩ := exists_algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj
    (standardMap_comp_proj A) (isCoCartesianEdge_standardMap A)
  exact ⟨B', F, (congrArg (nerve ModuleFamily.{1} ◁ rectNerve 0 ≫ ·) hF).trans
    (whiskerLeft_standardMap A)⟩

variable {A}

/-- The element of the pointed set that is a value at the module colour. -/
def elementAt (w : (colours (endPairing A) onePoint ⋙ total).obj ModuleFamily.module) : A :=
  (colourValues w (0 : Fin 1)).1 0

/-- The values at the module colour are the elements of the pointed set. -/
theorem bijective_elementAt : Function.Bijective (elementAt (A := A)) := by
  refine ⟨fun w w' h => bijective_colourValues.1 (funext fun i => ?_), fun x => ?_⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨a, ha⟩ := (colourValues w (0 : Fin 1)).2 (Set.mem_univ _)
    obtain ⟨a', ha'⟩ := (colourValues w' (0 : Fin 1)).2 (Set.mem_univ _)
    have e : a = a' := (congrFun ha 0).symm.trans (h.trans (congrFun ha' 0))
    exact Subtype.ext (ha.trans ((congrArg (fun b _ => b) e).trans ha'.symm))
  · obtain ⟨w, hw⟩ := (bijective_colourValues (A := A) (c := ModuleFamily.module)).2
      fun _ => ⟨fun _ => x, fun _ => ⟨x, rfl⟩⟩
    exact ⟨w, congrFun (congrArg Subtype.val (congrFun hw (0 : Fin 1))) 0⟩

/-- The unit is the base point. -/
theorem elementAt_unit (f : noPoint ⟶ onePoint)
    (x : total.obj ((slice (endPairing A) (nerveEquiv.symm ModuleFamily.module)).obj noPoint)) :
    elementAt (total.map ((slice (endPairing A) (nerveEquiv.symm ModuleFamily.module)).map f) x) =
      0 := by
  have h₁ : (slice (endPairing A) (nerveEquiv.symm ModuleFamily.module)).map f =
      (endAction A).map (X := (ModuleFamily.module, noPoint)) (Y := (ModuleFamily.module, onePoint))
        (𝟙 ModuleFamily.module, f) :=
    (congrArg (fun e => pairMap (endPairing A) e f)
      (nerve.edgeMk_id ModuleFamily.module)).symm.trans
        (pairMap_endPairing A (𝟙 ModuleFamily.module) f)
  have h₂ : total.map ((slice (endPairing A) (nerveEquiv.symm ModuleFamily.module)).map f) x =
      totalValue (𝟙 ModuleFamily.module) f x :=
    (congrArg (fun φ => total.map φ x) h₁).trans
      (total_map_ofTotal (isLocal_totalValue (𝟙 ModuleFamily.module) f) x)
  have hn : ¬∃ h : onePoint ⟶ noPoint, h ≫ f = 𝟙 onePoint := fun ⟨h, hh⟩ => by
    have h₃ := index_ne_none_of_comp (h := h) (g := f) ((congrArg
      (fun φ : onePoint ⟶ onePoint => (RectFam.index 0).map φ (0 : Fin 1)) hh).trans_ne
        (index_id_onePoint.trans_ne (Option.some_ne_none _)))
    obtain ⟨i, -⟩ := Option.ne_none_iff_exists'.1 h₃
    exact Fin.elim0 i
  have h₄ := (valueAt_totalValue (𝟙 ModuleFamily.module) f x (0 : Fin 1) (h := 𝟙 onePoint)
    (index_id_onePoint.trans_ne (Option.some_ne_none _))).trans
      (pushValue_of_not_exists (𝟙 ModuleFamily.module) (valueAt x) (0 : Fin 1) hn)
  refine (congrArg elementAt h₂).trans ?_
  exact (congrArg (fun v => v.1 0) h₄).trans
    (congrFun (baseValue_of_mem (0 : A) (S := Set.univ) (i := (0 : Fin 1)) (Set.mem_univ _)) 0)

end Standard

/-- Every algebra over the little `0`-cubes in sets has an action of the algebra part by all maps
of the set of the algebra. -/
theorem exists_actsByAll :
    ∃ F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌,
      ActsByAll (colours (pairing F) onePoint ⋙ total) := by
  have := TypeProd.isSymmetricMonoidal_proj
  obtain ⟨B', F', hF'⟩ := exists_standardAction (algebraSet B)
  have hB' : familyAlgebra B' = moduleInclusion _ ≫ endPairing (algebraSet B) :=
    (moduleInclusion_pairing F').symm.trans (congrArg (moduleInclusion _ ≫ ·) hF')
  have key : ∀ β' (_ : IsFamilyAlgebra β') (_ : β' = moduleInclusion _ ≫ endPairing (algebraSet B)),
      AreNaturallyEquivalentOver TypeProd.proj β' (familyAlgebra B) := by
    rintro _ h rfl
    exact areNaturallyEquivalentOver_of_pointedSet h (isFamilyAlgebra_familyAlgebra B)
      (Equiv.toIso (Equiv.ofBijective elementAt bijective_elementAt)) fun f x x' =>
        (elementAt_unit f x).trans (map_unit_eq B f x').symm
  have := isIso_rectNerve_zero.{1}
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (inv (rectNerve.{1} 0))
    (key _ (isFamilyAlgebra_familyAlgebra B') hB')
  rw [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at h
  obtain ⟨F, hF⟩ := exists_action_of_equivalence _ _ F' h
  exact ⟨F, ActsByAll.of_equivalence (Φ := pairing F') (hF' ▸ actsByAll_endPairing)
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ hF)⟩

/-- Every algebra over the little `0`-cubes in sets has a centre. -/
theorem exists_isCentre :
    ∃ F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F :=
  (exists_actsByAll B).imp fun F hF => isCentre_of_actsByAll F hF

variable {B} in
/-- The algebra part of every centre acts by all maps of the set of the algebra. -/
theorem actsByAll_of_isCentre
    {Z : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌}
    (hZ : IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B Z) :
    ActsByAll (colours (pairing Z) onePoint ⋙ total) := by
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  obtain ⟨F, hF⟩ := exists_actsByAll B
  exact hF.of_equivalence (CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerve ModuleFamily.{1} ◁ rectNerve 0)
    (areNaturallyEquivalentOver_of_centres _ _ (isCentre_of_actsByAll F hF) hZ))

end FurtherTheory.SetCentres

end
