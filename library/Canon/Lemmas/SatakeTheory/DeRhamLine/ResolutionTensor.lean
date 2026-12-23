import Canon.Lemmas.DerivedGeometry.DG.ConnectionFibres
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionResolution
import Canon.Lemmas.SatakeTheory.DeRhamLine.LayersTensor
import Canon.Lemmas.SatakeTheory.DeRhamLine.UniversalTensor

/-!
# Complexes with an action as modules with connection: tensor products

The functor from complexes with an action of an algebra over a field to modules with connection
keeps tensor products.

## Main results

* `SatakeTheory.ActionTuple.IsUniversalMap.isStronglyCocartesian_resolution`
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory

section Iso

variable {k : Type u} [CommRing k]

/-- Injective maps of dg modules reflect degrees. -/
theorem DGModule.mem_deg_of_map_mem {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N)
    (hf : Function.Injective f.toLinearMap) {n : ℤ} {x : M.carrier}
    (hx : f.toLinearMap x ∈ N.deg n) : x ∈ M.deg n := by
  have h : ∀ y, f.toLinearMap (M.component n y) = N.component n (f.toLinearMap y) := fun y => by
    induction y using M.induction_on with
    | h₀ => simp only [map_zero]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hmem m y hy =>
      rcases eq_or_ne m n with rfl | hmn
      · rw [M.component_of_mem hy, N.component_of_mem (f.map_mem hy)]
      · rw [M.component_of_mem_ne hy hmn, N.component_of_mem_ne (f.map_mem hy) hmn, map_zero]
  rw [← hf ((h x).trans (N.component_of_mem hx))]
  exact M.component_mem n x

variable {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

/-- Bijective maps of modules with connection are isomorphisms. -/
theorem ConnectionModule.isIso_of_bijective {P Q : ConnectionModule δ} (f : P ⟶ Q)
    (hf : Function.Bijective f.toLinearMap) : IsIso f := by
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have he : ∀ y, f.toLinearMap (e.symm y) = y := e.apply_symm_apply
  refine ⟨⟨e.symm.toLinearMap, fun {n y} hy => ?_, fun y => hf.1 ?_, fun y => hf.1 ?_⟩, ?_, ?_⟩
  · exact DGModule.mem_deg_of_map_mem (ConnectionModule.toDGModuleHom f) hf.1 ((he y).symm ▸ hy)
  · exact (he _).trans ((congrArg _ (he y)).symm.trans (f.map_d _).symm)
  · exact (he _).trans ((congrArg _ (he y)).symm.trans (f.map_del _).symm)
  · exact ConnectionModule.Hom.ext (LinearMap.ext e.symm_apply_apply)
  · exact ConnectionModule.Hom.ext (LinearMap.ext he)

end Iso

namespace SemifreeModule

open DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

theorem conePair_single_zero (j : N.basis) :
    conePair (M := M) (Finsupp.single j 1) 0 = Finsupp.single (Sum.inl j) (1 : A.carrier) := by
  simp [conePair, coneShift]

theorem conePair_zero_single (i : M.basis) :
    conePair (N := N) 0 (Finsupp.single i 1) = Finsupp.single (Sum.inr i) (1 : A.carrier) := by
  simp [conePair, coneShift, Twist.twist_apply (A := A) SetLike.GradedOne.one_mem]

end SemifreeModule

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}

section Generators

variable {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1)

/-- The generators of the module with connection of a member lie in one of its parts. -/
theorem ActionEntry.gen_resolved (e : ActionEntry k A)
    (i : (e.resolved ht hxy).toSemifree.basis) :
    (∃ i', (e.resolved ht hxy).toSemifree.gen i =
        (e.layers ht hxy).inlHomog ((e.underlying.baseChange (unitMap R).hom).gen i')) ∨
      (e.isRight ∧ ∃ i', (e.resolved ht hxy).toSemifree.gen i =
        (e.layers ht hxy).inrHomog ((e.underlying.baseChange (unitMap R).hom).gen i')) := by
  match e with
  | .inl V => exact Or.inl ⟨i, rfl⟩
  | .inr K =>
    match i with
    | .inl i' =>
      exact Or.inl ⟨i', DGModule.Homog.ext rfl (SemifreeModule.conePair_single_zero i').symm⟩
    | .inr i' =>
      exact Or.inr ⟨rfl, i', DGModule.Homog.ext rfl (SemifreeModule.conePair_zero_single i').symm⟩

end Generators

namespace ActionTuple

variable {X Y : ActionTuple k A} {φ : X ⟶ Y}

/-- The base change of a universal map is universal. -/
theorem IsUniversalMap.exists_extended_tensor (hφ : IsUniversalMap φ) {j : Fin Y.index.card}
    (g : MultilinearMap (𝟙 R.obj) (fun a => ConnectionModule.extended R (X.obj a).underlying)
      (fibre φ.1.indexHom j) (ConnectionModule.extended R (Y.obj j).underlying))
    (hg : ∀ x, g.toFun (baseChangeElements (fun a => (X.obj a).underlying) (unitMap R).hom x) =
      (Y.obj j).underlying.toBaseChange (unitMap R).hom
        ((((toComplexes k A).map φ).1.maps j).toFun x)) :
    ∃ c : (semifreeTensor (𝟙 R.obj) (fun a => (X.obj a).underlying.baseChange (unitMap R).hom)
        (fibre φ.1.indexHom j)).toDGModule ⟶ ConnectionModule.extended R (Y.obj j).underlying,
      (∀ x, c.toLinearMap ((semifreeTensorMap (𝟙 R.obj) _ _).toFun x) = g.toFun x) ∧
        Function.Bijective c.toLinearMap := by
  obtain ⟨e, he⟩ := hφ.exists_tensorIso
  obtain ⟨c, hc⟩ := exists_semifreeTensor_liftAlong
    (M := fun a => (X.obj a).underlying.baseChange (unitMap R).hom) g
  refine ⟨c, hc, ?_⟩
  let M := fun a => (X.obj a).underlying
  let S := fibre φ.1.indexHom j
  let E := ConnectionModule.extendedHom R (e j).hom
  let E' := ConnectionModule.extendedHom R (e j).inv
  have h₁ : E ≫ E' = 𝟙 _ := (SemifreeModule.baseChangeHom_comp _ _ _).symm.trans
    ((congrArg _ (e j).hom_inv_id).trans (SemifreeModule.baseChangeHom_id _))
  have h₂ : E' ≫ E = 𝟙 _ := (SemifreeModule.baseChangeHom_comp _ _ _).symm.trans
    ((congrArg _ (e j).inv_hom_id).trans (SemifreeModule.baseChangeHom_id _))
  have hE : Function.Bijective E.toLinearMap := Function.bijective_iff_has_inverse.2
    ⟨E'.toLinearMap, fun u => congrArg (fun f : ConnectionModule.extended R _ ⟶ _ =>
      f.toLinearMap u) h₁, fun u => congrArg (fun f : ConnectionModule.extended R _ ⟶ _ =>
        f.toLinearMap u) h₂⟩
  let T := semifreeTensor (𝟙 R.obj) (fun a => (M a).baseChange (unitMap R).hom) S
  have hgen : ∀ i : Gens M S, c.toLinearMap (T.gen i).val = E.toLinearMap (T.gen i).val :=
    fun i => by
      refine (congrArg c.toLinearMap (semifreeTensorMap_genTuple (𝟙 R.obj)
        (fun a => (M a).baseChange (unitMap R).hom) S i)).symm.trans ((hc _).trans ?_)
      refine (congrArg g.toFun (baseChangeElements_genTuple M (unitMap R).hom i)).symm.trans
        ((hg _).trans ?_)
      refine Eq.trans ?_ (SemifreeModule.baseChangeHom_gen (unitMap R).hom (e j).hom i).symm
      exact congrArg _ ((he j _).symm.trans
        (congrArg (e j).hom.toLinearMap (semifreeTensorMap_genTuple _ M S i)))
  have key : ∀ u : Gens M S →₀ R.obj.carrier, c.toLinearMap u = E.toLinearMap u := fun u =>
    DFunLike.congr_fun (SemifreeModule.addHom_ext_gen (M := T) (f := c.toLinearMap.toAddMonoidHom)
      (g := E.toLinearMap.toAddMonoidHom) fun i r => (map_smul c.toLinearMap r _).trans
        ((congrArg (r • ·) (hgen i)).trans (map_smul E.toLinearMap r _).symm)) u
  exact ⟨fun u v h => hE.1 ((key u).symm.trans (h.trans (key v))), fun y =>
    (hE.2 y).imp fun u hu => (key u).trans hu⟩

variable {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1)

/-- A map out of the tensor product of the modules with connection that gives the value of a
universal map is bijective. -/
theorem IsUniversalMap.bijective_resolution (hφ : IsUniversalMap φ) {j : Fin Y.index.card}
    {c : (connectionTensorModule (fun a => (X.obj a).resolved ht hxy)
        (fibre ((resolution ht hxy).map φ).1.1.indexHom j)).toDGModule ⟶
      ((Y.obj j).resolved ht hxy).toSemifree.toDGModule}
    (hc : ∀ z, c.toLinearMap
        ((connectionTensorMap (fun a => (X.obj a).resolved ht hxy) _).toFun z) =
      (((resolution ht hxy).map φ).1.1.maps j).toFun z) :
    Function.Bijective c.toLinearMap := by
  have hH := isConeMap_resolution ht hxy φ
  have hβ : ((extension δ).map φ).1.indexHom = φ.1.indexHom :=
    (extension_map_indexHom δ φ).trans (toComplexes_map_indexHom φ)
  have hval := extension_map_maps δ φ
  generalize (extension δ).map φ = G at hH hβ hval
  generalize (resolution ht hxy).map φ = H at hH c hc
  obtain ⟨⟨ψ, α, g⟩, hψ⟩ := G
  obtain rfl : ψ = 𝟙 R := hψ
  obtain rfl : α = φ.1.indexHom := hβ
  obtain ⟨α', f, hf, rfl⟩ := ConnectionTuples.exists_eq_homMk H
  obtain rfl : α' = φ.1.indexHom := hH.indexHom
  obtain ⟨c₀, hc₀, hb⟩ := hφ.exists_extended_tensor (g j) (hval j)
  let L := fun a => (X.obj a).layers ht hxy
  let L' := (Y.obj j).layers ht hxy
  have hc' := fun z => (hc z).trans (hH.maps j z)
  have hleft : ∀ a, (X.obj a).isRight = false → ∀ i, ∃ i',
      ((X.obj a).resolved ht hxy).toSemifree.gen i =
        (L a).inlHomog (((X.obj a).underlying.baseChange (unitMap R).hom).gen i') := fun a ha i =>
    ((X.obj a).gen_resolved ht hxy i).resolve_right fun h => by simp [ha] at h
  by_cases hY : (Y.obj j).isRight
  · obtain ⟨a₀, ha₀, hX⟩ := exists_isRight φ hY
    refine Layers.bijective_of_inr L L' hc₀ hc' ha₀ (fun a ha hne i => hleft a ?_ i)
      (fun i => ((X.obj a₀).gen_resolved ht hxy i).imp_right And.right)
      (ActionEntry.layers_snd_inr ht hxy hX) (ActionEntry.layers_snd_inr ht hxy hY) hb
    exact (isRight_or φ ha ha₀ hne).resolve_right (by rw [hX]; decide)
  · have hY' := Bool.eq_false_of_not_eq_true hY
    exact Layers.bijective_of_inl L L' hc₀ hc'
      (fun a ha i => hleft a (isRight_of_left φ hY' ha) i)
      (ActionEntry.layers_inr_of_left ht hxy hY') hb

/-- **Tensor products of complexes with an action** give tensor products of modules with
connection. -/
theorem IsUniversalMap.isStronglyCocartesian_resolution (hφ : IsUniversalMap φ) :
    (ConnectionTuples.positions δ).IsStronglyCocartesian
      ((ConnectionTuples.positions δ).map ((resolution ht hxy).map φ))
        ((resolution ht hxy).map φ) := by
  let X' := resolvedTuple ht hxy X
  let α : X'.index ⟶ FinPtd.of.{u} Y.index.card := ((resolution ht hxy).map φ).1.1.indexHom
  obtain ⟨χ, ⟨hχ, hcomp⟩, -⟩ := ConnectionTuples.existsUnique_toTensor_comp X' α
    (Z := resolvedTuple ht hxy Y) (𝟙 _) ((resolution ht hxy).map φ) (Category.comp_id α).symm
  obtain ⟨f, rfl⟩ := ConnectionTuples.exists_eq_tupleMap χ hχ
  have hb : ∀ j, IsIso (f j) := fun j => ConnectionModule.isIso_of_bijective (f j)
    (hφ.bijective_resolution ht hxy (c := ConnectionModule.toDGModuleHom (f j)) fun z =>
      (comp_familyHom_maps (ConnectionTuples.toTensor X' α).1.1
        (fun j => ConnectionModule.toDGModuleHom (f j)) j z).symm.trans
          (congrArg (fun H : X' ⟶ resolvedTuple ht hxy Y => (H.1.1.maps j).toFun z) hcomp))
  have hi : IsIso f := (isIso_pi_iff f).2 hb
  have : IsIso (ConnectionTuples.tupleMap f) :=
    ⟨ConnectionTuples.tupleMap (inv f), by
      rw [← ConnectionTuples.tupleMap_comp, IsIso.hom_inv_id, ConnectionTuples.tupleMap_id], by
      rw [← ConnectionTuples.tupleMap_comp, IsIso.inv_hom_id, ConnectionTuples.tupleMap_id]⟩
  let p := ConnectionTuples.positions δ
  have h₁ : p.IsStronglyCocartesian (p.map (ConnectionTuples.toTensor X' α))
      (ConnectionTuples.toTensor X' α) := ConnectionTuples.isStronglyCocartesian_toTensor X' α
  have h₂ : p.IsStronglyCocartesian (p.map (ConnectionTuples.tupleMap f))
      (ConnectionTuples.tupleMap f) := inferInstance
  have h₃ : p.IsStronglyCocartesian (p.map (ConnectionTuples.toTensor X' α) ≫
      p.map (ConnectionTuples.tupleMap f)) (ConnectionTuples.toTensor X' α ≫
        ConnectionTuples.tupleMap f) := inferInstance
  rw [← p.map_comp] at h₃
  exact hcomp ▸ h₃

end ActionTuple

end SatakeTheory
