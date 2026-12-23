/-
The operators of extended mapping classes compose as the extended mapping class group does.
-/
import Canon.Lemmas.Bordism.MappingCylinderMap
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Canon.WRT.MappingClassOperator

/-!
# The mapping cylinders act as the extended mapping class group

Gluing the mapping cylinder of `f` of weight `n` to a 3-manifold with boundary the surface, then
that of `g` of weight `k`, gives the gluing with the mapping cylinder of `f` followed by `g`,
with the weight of the product of extended mapping classes: the two Maslov corrections combine to
Wall's triple index.  Where the values of `θ_p` are unique, isotopic diffeomorphisms give one
vector, so the mapping cylinders define a representation of the extended mapping class group.

## Main results

* `WRT.PointFilling.mapped_mapped`: gluing two mapping cylinders, with the weights.
* `WRT.HasUniqueValues.mk_mapped_eq_of_isotopic`: isotopic diffeomorphisms give one vector.
* `WRT.HasUniqueValues.exists_isQuantumRepresentation`: the representation exists on every
  surface.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set
open BordismB.ClosedOrientedManifold

noncomputable section

namespace WRT

variable {S : ExtendedSurface}

/-- Carried onto and carried further is carried by the composite. -/
theorem BandedPoints.IsCarried.trans {P Q R : BandedPoints S}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : P.IsCarried Q f) (hg : Q.IsCarried R g) : P.IsCarried R (f.trans g) := by
  obtain ⟨σ, hσ, hf⟩ := hf
  obtain ⟨τ, hτ, hg⟩ := hg
  refine ⟨σ.trans τ, fun i => (hτ (σ i)).trans (hσ i), fun i t ht => ?_⟩
  show g (f (P.interval i t)) = _
  rw [hf i t ht, hg (σ i) t ht]
  rfl

namespace PointFilling

/-- **Gluing two mapping cylinders.**  The mapping cylinder of `f` of weight `n` and then that of
`g` of weight `k` give the mapping cylinder of `f` followed by `g` with the weight of the product
`(g, k) (f, n)` in the extended mapping class group. -/
theorem mapped_mapped {P Q R : BandedPoints S} (f g : OrientedDiffeo S.surface S.surface)
    (hfP : P.IsCarried Q f.1) (hgQ : Q.IsCarried R g.1) (F : PointFilling P) (n k : ℤ) :
    (F.mapped f.2 hfP n).mapped g.2 hgQ k =
      F.mapped (f.trans g).2 (hfP.trans hgQ)
        ((ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
          (IsotopyClass.mk g, k) (IsotopyClass.mk f, n)).2) := by
  set β := S.intersectionForm with hβdef
  have hβ := S.isIntersectionForm_intersectionForm
  set C := (ExtendedBordismB.mappingCylinder (S' := S) f.1 f.2).toBordismB with hC
  set D := (ExtendedBordismB.mappingCylinder (S' := S) g.1 g.2).toBordismB with hD
  set b := S.lagrangian with hb
  set a := F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian with ha
  set e := D.pullLagrangian b with he
  obtain ⟨β₀, hβ₀, hL₀⟩ := F.1.1.isLagrangian
  have haL : β.IsLagrangianB a :=
    F.2.1.toBordismB.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have hbL : β.IsLagrangianB b := S.isLagrangianB_intersectionForm
  have heL : β.IsLagrangianB e := D.isLagrangianB_pullLagrangian hβ hβ hbL
  have hex : β.maslovIndexB a b (C.pullLagrangian b) +
      β.maslovIndexB (C.pushLagrangian a) b e =
      β.maslovIndexB (C.pushLagrangian b) b e + β.maslovIndexB a b (C.pullLagrangian e) :=
    C.maslovIndexB_exchange hβ hβ haL hbL hbL heL
  have hpush : (F.mapped f.2 hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian =
      C.pushLagrangian a := by
    obtain ⟨k₁, k₂, hk, -⟩ := F.exists_isGluing_mapped f.2 hfP n
    exact hk.1.pushLagrangian_eq F.1.1.lagrangian
  have hpull : (ExtendedBordismB.mappingCylinder (S' := S) (f.trans g).1
      (f.trans g).2).toBordismB.pullLagrangian b = C.pullLagrangian e :=
    (map_comap_map_outEnd_relabelIn D f.1 f.2 b).trans
      (map_comap_map_outEnd_relabelIn_cylinder f.1 f.2 e).symm
  have hw : β.maslovIndexB (C.pushLagrangian b) b e =
      -S.wallIndex ((IsotopyClass.mk (f.trans g)).push S.lagrangian)
        ((IsotopyClass.mk g).push S.lagrangian) S.lagrangian
        (S.intersectionForm_push_apply_eq_zero _) (S.intersectionForm_push_apply_eq_zero _)
        S.intersectionForm_apply_eq_zero :=
    maslovIndexB_mappingCylinder S f g
  show (F.mapped f.2 hfP n).relabelOut g.2 hgQ _ = _
  have hweight : (F.mapped f.2 hfP n).2.1.weight + k - (F.mapped f.2 hfP n).mappedCorrection g.2 =
      F.2.1.weight + (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
        (IsotopyClass.mk g, k) (IsotopyClass.mk f, n)).2 - F.mappedCorrection (f.trans g).2 := by
    change F.2.1.weight + n - β.maslovIndexB a b (C.pullLagrangian b) + k -
      β.maslovIndexB ((F.mapped f.2 hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian) b e =
      F.2.1.weight + (k + n + S.wallIndex ((IsotopyClass.mk (f.trans g)).push S.lagrangian)
        ((IsotopyClass.mk g).push S.lagrangian) S.lagrangian
        (S.intersectionForm_push_apply_eq_zero _) (S.intersectionForm_push_apply_eq_zero _)
        S.intersectionForm_apply_eq_zero) -
      β.maslovIndexB a b ((ExtendedBordismB.mappingCylinder (S' := S) (f.trans g).1
        (f.trans g).2).toBordismB.pullLagrangian b)
    rw [hpush, hpull]
    omega
  rw [hweight]
  rfl

end PointFilling

namespace HasUniqueValues

open PointStateSpace

variable {p : ℕ} {A : ℂˣ}

/-- **Isotopic diffeomorphisms give one vector** on a surface without banded points: their
mapping cylinders are the same bordism up to a diffeomorphism fixed near the ends. -/
theorem mk_mapped_eq_of_isotopic (hu : HasUniqueValues p A)
    {f g : OrientedDiffeo S.surface S.surface} (h : f.Isotopic g)
    (hfP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f.1)
    (hgP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) g.1)
    (F : PointFilling (BandedPoints.empty S)) (n : ℤ) :
    mk p A (F.mapped f.2 hfP n) = mk p A (F.mapped g.2 hgP n) := by
  obtain ⟨φ, hφ, hin, hout⟩ : ((cylinder S.surface).relabelIn f.1 f.2).Equiv
      ((cylinder S.surface).relabelIn g.1 g.2) :=
    Hom.mk_eq_mk_iff.1 ((ExtendedTQFTB.mk_mappingCylinder_toBordismB f.2).trans
      (h.ofDiffeo_eq.trans (ExtendedTQFTB.mk_mappingCylinder_toBordismB g.2).symm))
  have hpull : ((cylinder S.surface).relabelIn f.1 f.2).pullLagrangian S.lagrangian =
      ((cylinder S.surface).relabelIn g.1 g.2).pullLagrangian S.lagrangian :=
    CGP.IsBordismEquiv.pullLagrangian_eq ⟨hφ, hin, hout⟩ _
  obtain ⟨j₁, j₂, ⟨hg, β, hβ, hw⟩, hset⟩ := F.exists_isGluing_mapped f.2 hfP n
  obtain ⟨i₁, i₂, hg', hset'⟩ := F.exists_isGluing_mapped g.2 hgP n
  have hstr : (BandedPoints.empty S).strands = ∅ := by
    ext q
    simp [BandedPoints.strands, BandedPoints.cableSet_empty]
  refine hu.mk_eq_mk_of_isGluing (C := { ExtendedBordismB.mappingCylinder g.1 g.2 with
    weight := n }) (K := (BandedPoints.empty S).strands) (L := F.2.2.1)
    (j₁ := j₁ ∘ (Diffeomorph.refl _ _ _).symm) (j₂ := j₂ ∘ φ.symm)
    ⟨hg.of_equiv_source (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ φ hφ hin hout, β, hβ, ?_⟩
    hg' ?_ hset'
  · exact hw.trans (congrArg (fun L => F.2.1.weight + n - β.maslovIndexB
      (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian) S.lagrangian L) hpull)
  · refine hset.trans ?_
    rw [hstr, image_empty]
    exact congrArg (j₁ '' F.2.2.1 ∪ ·) (image_empty (j₂ ∘ φ.symm)).symm

/-- The empty system of banded points is preserved by every diffeomorphism. -/
theorem isCarried_empty (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f :=
  ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩

/-- **The quantum representation exists on every surface** without banded points where the values
of `θ_p` are unique. -/
theorem exists_isQuantumRepresentation (hu : HasUniqueValues p A) (S : ExtendedSurface) :
    ∃ ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)),
      IsQuantumRepresentation p A S ρ := by
  have hex : ∀ (f : OrientedDiffeo S.surface S.surface) (n : ℤ),
      ∃ T : Module.End ℂ (PointStateSpace p A (BandedPoints.empty S)),
        ∀ F, T (mk p A F) = mk p A (F.mapped f.2 (isCarried_empty f.1) n) := fun f n =>
    exists_map_mk (p := p) (A := A)
      (fun F : PointFilling (BandedPoints.empty S) => F.mapped f.2 (isCarried_empty f.1) n)
      (fun E' N K hK => by
        obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff f.2 (isCarried_empty f.1) n N
        exact ⟨E', ⟨N.toBordismB.relabelIn f.1 f.2, w⟩, K,
          hK.comp_prodMap (isCarried_empty f.1), fun F z => hw p A F K z⟩)
      (fun F h => h.mapped f.2 (isCarried_empty f.1) n)
  choose T hT using hex
  have hiso : ∀ n (f g : OrientedDiffeo S.surface S.surface), f.Isotopic g → T f n = T g n :=
    fun n f g h => hom_ext fun F => by
      rw [hT, hT]
      exact hu.mk_mapped_eq_of_isotopic h _ _ F n
  have hid : T ⟨Diffeomorph.refl _ _ _, preserves_refl S.surface⟩ 0 = 1 := hom_ext fun F => by
    refine (hT _ 0 F).trans ?_
    show mk p A _ = mk p A F
    congr 1
    simp only [PointFilling.mapped, PointFilling.relabelOut]
    have hc : F.mappedCorrection (preserves_refl S.surface) = 0 := by
      rw [PointFilling.mappedCorrection, show (ExtendedBordismB.mappingCylinder (S' := S)
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
          (preserves_refl S.surface)).toBordismB.pullLagrangian S.lagrangian = S.lagrangian from
        ((map_comap_map_outEnd_relabelIn_cylinder _ (preserves_refl S.surface) S.lagrangian).trans
          (congrArg (fun L => S.lagrangian.map L) (singularCohomologyB.map_id ℝ ℝ 1))).trans
          (Submodule.map_id _)]
      exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
        S.intersectionForm_apply_eq_zero
    rw [hc, add_zero, sub_zero]
    rfl
  let U : S.extendedMappingClassGroup → Module.End ℂ (PointStateSpace p A (BandedPoints.empty S)) :=
    fun φ => Quot.lift (fun f => T f φ.2) (hiso φ.2) φ.1
  let m : S.extendedMappingClassGroup →*
      Module.End ℂ (PointStateSpace p A (BandedPoints.empty S)) :=
    { toFun := U
      map_one' := hid
      map_mul' := by
        rintro ⟨c, k⟩ ⟨d, n⟩
        obtain ⟨g, rfl⟩ : ∃ g : OrientedDiffeo S.surface S.surface, Quot.mk _ g = c :=
          Quot.exists_rep c
        obtain ⟨f, rfl⟩ : ∃ f : OrientedDiffeo S.surface S.surface, Quot.mk _ f = d :=
          Quot.exists_rep d
        refine hom_ext fun F => ?_
        show T (f.trans g) _ (mk p A F) = T g k (T f n (mk p A F))
        rw [hT f, hT g, hT, PointFilling.mapped_mapped f g _ (isCarried_empty g.1) F n k]
        rfl }
  refine ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ _).toMonoidHom.comp m.toHomUnits,
    fun f n => ⟨(isCarried_empty f.1).isPreserved, fun F X LX hLX j₁ j₂ hg hset => ?_⟩⟩
  obtain ⟨i₁, i₂, hg', hset'⟩ := F.exists_isGluing_mapped f.2 (isCarried_empty f.1) n
  show T f n (mk p A F) = _
  rw [hT]
  exact hu.mk_eq_mk_of_isGluing hg' hg hset'
    ((isCarried_empty f.1).slidStrands_eq ▸ hset)

end HasUniqueValues

end WRT
