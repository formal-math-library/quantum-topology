/-
The degree on the complement of a slice disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PlaneSequence
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.InteriorData
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Meridian

/-!
# The degree on the complement of a slice disc

When classes away from a slice disc carry the second homology of a filling without first homology,
the first homology of the complement of the disc is infinite cyclic.

Route: push the complement into the interior and remove a flat plane there.

## Main results

* `FarTopology.CG.exists_bijective_degree_compl`: the degree.
-/

open CategoryTheory AlgebraicTopology Set Topology Function TopManifold SingularHomology

noncomputable section

namespace FarTopology.CG

/-- Maps composing to the identity up to homotopy give a left inverse on homology. -/
private theorem map_map_of_homotopic (k : ℕ) {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} {g : C(B, A)} (h : (g.comp f).Homotopic (ContinuousMap.id A))
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of A)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom x) = x := by
  have e := congrArg (fun φ => ModuleCat.Hom.hom φ x) (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k (f := TopCat.ofHom (g.comp f))
    (g := TopCat.ofHom (ContinuousMap.id A)) h)
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at e
  exact e

variable {Q W Y : Type} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y] [TopologicalSpace W]
  {D K : Set Q}

/-- **The degree on the complement of the disc exists.**  If the filling has no first homology and
its second homology comes from a space mapped off the disc, the first homology of the complement
of the disc is infinite cyclic. -/
theorem exists_bijective_degree_compl (hQ : IsTopologicalManifold 4 Q) {e : C(Y, Q)}
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D K)
    (h1 : Subsingleton (integralH1 Q)) (ι : C(W, Q)) (hdisj : Disjoint (range ι) D)
    (hH : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι))) :
    ∃ dQ : integralH1 ↥Dᶜ →+ ℤ, Bijective dQ := by
  have := hQ.t2Space
  let F (k : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let α (k : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ)
  have hopen : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  obtain ⟨f, hf, hfr, hflat⟩ := exists_interiorPlane hD
  have := subsingleton_homologyOne_interior hQ he heb h1
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(boundary 4 Q)ᶜ)) :=
    ((α 1).app (TopCat.of ↥(boundary 4 Q)ᶜ)).toLinearEquiv.symm.injective.subsingleton
  let I₀ := ↥(boundary 4 Q)ᶜ
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_interior_compl hQ he heb hD.isProperSubmanifold.2.1
  obtain ⟨h₀, hh₀⟩ := exists_homotopyEquiv_interior_compl hQ he heb isClosed_empty
  let E := Homeomorph.setCongr (congrArg compl hfr)
  let E' : C(↥(range f)ᶜ, ↥((Subtype.val ⁻¹' D : Set I₀)ᶜ)) := E
  let E'' : C(↥((Subtype.val ⁻¹' D : Set I₀)ᶜ), ↥(range f)ᶜ) := E.symm
  let j : C(I₀, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let v : C(↥Dᶜ, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι' : C(W, ↥Dᶜ) :=
    ⟨fun x => ⟨ι x, disjoint_left.1 hdisj (mem_range_self x)⟩, ι.continuous.subtype_mk _⟩
  have h₂ : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom := by
    intro y
    let eX := ((α 2).app (TopCat.of I₀)).toLinearEquiv
    obtain ⟨y, rfl⟩ := eX.surjective y
    obtain ⟨w, hw⟩ := hH (((F 2).map (TopCat.ofHom j)).hom y)
    set a := ((F 2).map (TopCat.ofHom h.invFun)).hom (((F 2).map (TopCat.ofHom ι')).hom w)
    have ha : ((F 2).map (TopCat.ofHom (complIncl f))).hom (((F 2).map (TopCat.ofHom E'')).hom a) =
        y := by
      let u : C(I₀, ↥((Subtype.val ⁻¹' ∅ : Set I₀)ᶜ)) :=
        ⟨fun x => ⟨x, id⟩, continuous_id.subtype_mk _⟩
      let u' : C(↥((Subtype.val ⁻¹' ∅ : Set I₀)ᶜ), I₀) := ⟨Subtype.val, continuous_subtype_val⟩
      let g₀ : C(Q, I₀) := u'.comp
        (h₀.invFun.comp ⟨fun x => ⟨x, id⟩, continuous_id.subtype_mk _⟩)
      have hg₀ : (g₀.comp j).Homotopic (ContinuousMap.id I₀) := by
        have := ((ContinuousMap.Homotopic.refl u').comp h₀.left_inv).comp
          (ContinuousMap.Homotopic.refl u)
        rwa [hh₀] at this
      refine (LeftInverse.injective (g := ((F 2).map (TopCat.ofHom g₀)).hom)
        (map_map_of_homotopic 2 hg₀)) ?_
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
        ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
        show TopCat.ofHom E'' ≫ TopCat.ofHom (complIncl f) ≫ TopCat.ofHom j =
          TopCat.ofHom h.toFun ≫ TopCat.ofHom v by rw [hh]; rfl]
      rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
        map_map_of_homotopic 2 h.right_inv, ← hw, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← Functor.map_comp]
      rfl
    refine ⟨((α 2).app (TopCat.of ↥(range f)ᶜ)).toLinearEquiv
      (((F 2).map (TopCat.ofHom E'')).hom a), ?_⟩
    conv_rhs => rw [← ha]
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ (((F 2).map (TopCat.ofHom E'')).hom a))
      ((α 2).hom.naturality (TopCat.ofHom (complIncl f)))).symm
  obtain ⟨d, hd⟩ := exists_bijective_degree hf (fun q => hflat hopen q) h₂
  let g : C(↥Dᶜ, ↥(range f)ᶜ) := E''.comp h.invFun
  let g' : C(↥(range f)ᶜ, ↥Dᶜ) := h.toFun.comp E'
  have hg : LeftInverse (integralH1.map g) (integralH1.map g') := fun x => by
    rw [← integralH1.map_comp_apply, show g.comp g' = E''.comp ((h.invFun.comp h.toFun).comp E')
      from rfl, integralH1.map_comp_apply, integralH1.map_comp_apply,
      integralH1.map_eq_of_homotopic h.left_inv, integralH1.map_id, LinearMap.id_apply,
      ← integralH1.map_comp_apply, show E''.comp E' = ContinuousMap.id _ from
        ContinuousMap.ext E.symm_apply_apply, integralH1.map_id, LinearMap.id_apply]
  have hg' : LeftInverse (integralH1.map g') (integralH1.map g) := fun x => by
    rw [← integralH1.map_comp_apply, show g'.comp g = h.toFun.comp ((E'.comp E'').comp h.invFun)
      from rfl, show E'.comp E'' = ContinuousMap.id _ from ContinuousMap.ext E.apply_symm_apply,
      ContinuousMap.id_comp, integralH1.map_eq_of_homotopic h.right_inv, integralH1.map_id,
      LinearMap.id_apply]
  let eA := ((α 1).app (TopCat.of ↥(range f)ᶜ)).toLinearEquiv
  exact ⟨(d.comp eA.toLinearMap.toAddMonoidHom).comp (integralH1.map g).toAddMonoidHom,
    (hd.comp eA.bijective).comp ⟨hg'.injective, hg.surjective⟩⟩

end FarTopology.CG
