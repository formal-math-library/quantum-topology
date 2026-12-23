/-
Cellular chains and chains on moduli spaces of surfaces with outgoing circles.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Representable
import Canon.Lemmas.Supplements.CellularModel.Comparison
import Canon.Lemmas.Supplements.CellularModel.Proofs.CapModule
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.NoLabels
import Canon.Lemmas.StatementNotions.OpenModuli.Proofs.CellularModel
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.AllCaps

/-!
# Cellular chains of surfaces with outgoing circles

Costello's cellular chains of surfaces without incoming circles have the homology of the moduli
spaces of these surfaces, with coefficients in a power of the determinant lines, and the comparison
respects composition with open surfaces.  For open surfaces this is
`StatementNotions.OpenModuli.exists_isCellularComparison`.  Outgoing circles are capped: an annulus
turns each of them into an interval that is alone on its boundary circle, on cells as on families of
surfaces, and the open surfaces with such intervals are compared.

## Main results

* `Supplements.CellularModel.exists_isModuleComparison`: the comparison.
-/

open CategoryTheory ChainFactorization DerivedExtension FurtherNotions FurtherNotions.CircleCap
  FurtherNotions.CircleCapping StatementNotions.OpenModuli
open OrientedCategory
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

universe u

namespace Supplements.CellularModel

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

/-- A map of categories compares the chains on the parts of morphisms that it respects. -/
theorem isModuleComparison_map {S T : OrientedCategory L} {β : OpenBoundary L} {I : S.Sieve β}
    {J : T.Sieve β} (F : S.Hom T) (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
    (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ), (J.part α).mem ((F.map α β).toFun n σ) ↔
      (I.part α).mem σ) (k : ℤ) :
    IsModuleComparison (shiftFunctor (I.chains K d) k) (shiftFunctor (J.chains K d) k)
      (F.chainMap K d) fun α => (Sieve.map F h).app ⟨α⟩ :=
  .of_act_eq (fun α => isHomologyIso_smul (Sieve.isHomologyIso_map F hF h ⟨α⟩) k)
    (fun _ _ _ hx => (Sieve.map F h).app_mem hx) fun _ _ f x => (Sieve.map F h).app_act f x

section Caps

variable [CharZero K] {β : OpenClosedBoundary L} {β' : OpenBoundary L}
  (e : Fin β.numClosed ⊕ Fin β.numOpen ≃ Fin β'.1.numOpen)

variable (K d) in
/-- Capping the outgoing circles of cells. -/
theorem exists_isModuleComparison_fillingRims (b : L)
    (hb : ∀ k, β'.1.src (e (.inl k)) = b ∧ β'.1.tgt (e (.inl k)) = b)
    (he : ∀ k, β'.1.src (e (.inr k)) = β.src k ∧ β'.1.tgt (e (.inr k)) = β.tgt k) :
    ∃ t, IsModuleComparison (homFunctor (openInclusion K d L) ⟨β⟩)
      (shiftFunctor ((fillingRims (orientationTheory L) (.range fun k => e (.inl k))).chains K d)
        (β.numClosed * d)) (Universal.contraction L K d).discSystem.chainMap t := by
  obtain ⟨x, hx⟩ := exists_isCaps K d b β'.2 e hb he
  obtain ⟨r, -, hr⟩ := (isCellCap_of_isCaps (e := (⟨β⟩ : OpenClosed K d L)) hx).exists_hom
    (bijective_map_openInclusion K d L) (ChainDGCategory.id_mem _)
  exact ⟨fun α => r.app (openObj K d α), .of_act_eq (fun α => hr (openObj K d α))
    (fun α _ _ => @r.app_mem (openObj K d α) _ _)
      fun α α' => @r.app_act (openObj K d α) (openObj K d α')⟩

variable (K d) in
/-- The comparison of surfaces with outgoing circles. -/
theorem exists_isModuleComparison_of_nonempty [Nonempty L] (β : OpenClosedBoundary L)
    {s : ∀ α β : OpenBoundary L, ((fillingFlags (orientationTheory L)).object K d α ⟶
      (fillingFlags (orientationTheory L)).object K d β) →ₗ[K]
        ((flaggedSurfaces (orientationTheory L)).object K d α ⟶
          (flaggedSurfaces (orientationTheory L)).object K d β)}
    (hs : ∀ α β f, ChainDGCategory.d _ _ f = 0 → ChainDGCategory.d _ _ (s α β f) = 0 ∧
      AreHomologous ((flaggedSurfacesToFlags (orientationTheory L)).chainMap K d α β (s α β f)) f) :
    let F : ((orientedSystem (orientationTheory L)).category).Hom (surfaceCategory L) :=
      (orientedFamilyMap L).functor
    ∃ t, IsModuleComparison (homFunctor (openInclusion K d L) ⟨β⟩) (moduliModule K d β)
      (fun α β => F.chainMap K d α β ∘ₗ
        (flaggedSurfacesToSurfaces (orientationTheory L)).chainMap K d α β ∘ₗ s α β ∘ₗ
          (Universal.contraction L K d).discSystem.chainMap α β) t := by
  obtain ⟨b⟩ := ‹Nonempty L›
  let β' : OpenBoundary L := ⟨⟨0, β.numClosed + β.numOpen, Fin.append (fun _ => b) β.src,
    Fin.append (fun _ => b) β.tgt⟩, rfl⟩
  let e : Fin β.numClosed ⊕ Fin β.numOpen ≃ Fin β'.1.numOpen := finSumFinEquiv
  have hb k : β'.1.src (e (.inl k)) = b ∧ β'.1.tgt (e (.inl k)) = b :=
    ⟨Fin.append_left (fun _ => b) β.src k, Fin.append_left (fun _ => b) β.tgt k⟩
  have he k : β'.1.src (e (.inr k)) = β.src k ∧ β'.1.tgt (e (.inr k)) = β.tgt k :=
    ⟨Fin.append_right (fun _ => b) β.src k, Fin.append_right (fun _ => b) β.tgt k⟩
  obtain ⟨t₁, h₁⟩ := exists_isModuleComparison_fillingRims K d e b hb he
  obtain ⟨t₂, h₂⟩ := (isModuleComparison_map (K := K) (d := d)
    (flaggedSurfacesToFlags (orientationTheory L)) (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
    (flaggedSurfacesToFlags_mem_iff _ (.range fun k => e (.inl k)))
    (β.numClosed * d)).exists_symm s fun hf => hs _ _ _ hf
  have h₃ := isModuleComparison_map (K := K) (d := d)
    (flaggedSurfacesToSurfaces (orientationTheory L))
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
    (flaggedSurfacesToSurfaces_mem_iff _ (.range fun k => e (.inl k))) (β.numClosed * d)
  have h₄ := isModuleComparison_map (K := K) (d := d) (orientedFamilyMap L).functor
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap)
    (orientedFamilyMap_mem_iff (.range fun k => e (.inl k))) (β.numClosed * d)
  obtain ⟨g, hg⟩ := exists_hom_capSummand K d e
    (fun k => (hb k).1.trans (hb k).2.symm) (fun k => (he k).1) fun k => (he k).2
  have h₅ : IsModuleComparison (moduliModule K d β) (shiftFunctor (capSummand e K d).functor
      (β.numClosed * d)) (a := (surfaceCategory L).object K d)
      (fun _ _ => LinearMap.id) fun α => g.app ⟨α⟩ :=
    .of_act_eq (fun α => hg ⟨α⟩) (fun _ _ _ => g.app_mem) fun _ _ => g.app_act
  obtain ⟨t₅, h₅⟩ := h₅.exists_symm (fun _ _ => LinearMap.id) fun {_ _ f} hf =>
    ⟨hf, Set.mem_of_eq_of_mem (sub_self f) (zero_mem _)⟩
  have c₁ {α α'} {f : cellObject K d α ⟶ cellObject K d α'} (hf : ChainDGCategory.d _ _ f = 0) :
      ChainDGCategory.d _ _ ((Universal.contraction L K d).discSystem.chainMap α α' f) = 0 :=
    d_chainMap_eq_zero hf
  have c₂ {α α'} {f : cellObject K d α ⟶ cellObject K d α'} (hf : ChainDGCategory.d _ _ f = 0) :=
    (hs α α' _ (c₁ hf)).1
  have c₃ {α α'} {f : cellObject K d α ⟶ cellObject K d α'} (hf : ChainDGCategory.d _ _ f = 0) :=
    d_eq_zero_of_isHomologyIso (isQuasiFullyFaithful_flaggedSurfacesToSurfaces
      (isSmooth_orientationTheory L) d ⟨α⟩ ⟨α'⟩) (c₂ hf)
  have c₄ {α α'} {f : cellObject K d α ⟶ cellObject K d α'} (hf : ChainDGCategory.d _ _ f = 0) :=
    d_eq_zero_of_isHomologyIso ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap ⟨α⟩ ⟨α'⟩) (c₃ hf)
  exact ⟨_, (((h₁.comp h₂ c₁).comp h₃ c₂).comp h₄ c₃).comp h₅ c₄⟩

end Caps

variable [CharZero K]

/-- Open surfaces act on the chains of open surfaces by composition. -/
theorem moduliModule_act {α α' β : OpenBoundary L}
    (f : (surfaceCategory L).object K d α ⟶ (surfaceCategory L).object K d α')
    (x : (moduliModule K d β.1).obj ((surfaceCategory L).object K d α')) :
    (moduliModule K d β.1).act f x =
      SurfaceChains.comp K d α α' β x ((SurfaceChains.equiv K d α α').symm f) := by
  have e {a a' : ChainCategory (surfaceCategory L) K d} (f : a ⟶ a')
      (x : (moduliModule K d β.1).obj a') : (moduliModule K d β.1).act f x =
        SurfaceChains.comp K d a.boundary a'.boundary β x
          ((SurfaceChains.equiv K d a.boundary a'.boundary).symm f) :=
    LinearMap.congr_fun₂ (OpenClosedModuli.comp_open K d a.boundary a'.boundary β) x _
  with_reducible_and_instances exact e f x

/-- The comparison of open surfaces as one of modules. -/
theorem exists_isModuleComparison_open
    {φ : ∀ α β : OpenBoundary L, (cellObject K d α ⟶ cellObject K d β) →ₗ[K]
      ((surfaceCategory L).object K d α ⟶ (surfaceCategory L).object K d β)}
    (h : IsCellularComparison fun α β => (SurfaceChains.equiv K d α β).symm.toLinearMap ∘ₗ φ α β)
    (β : OpenBoundary L) : ∃ t, IsModuleComparison (homFunctor (openInclusion K d L) ⟨β.1⟩)
      (moduliModule K d β.1) φ t := by
  let ι (α) := (fullHom (R := K) _ (cellObject K d α) (cellObject K d β)).symm
  refine ⟨fun α => ((SurfaceChains.equiv K d α β).symm.toLinearMap ∘ₗ φ α β) ∘ₗ (ι α).toLinearMap,
    fun α => .comp (.of_bijective (LinearMap.ext fun _ => rfl) (ι α).bijective)
      (h.isHomologyIso α β), fun α n x hx => h.mem α β n _ hx, fun α α' q f x hf hq hx => ?_⟩
  have h' := h.comp α α' β q f (ι α' x) hf hq ((congrArg (ι α') hx).trans (map_zero _))
  exact Set.mem_of_eq_of_mem (congrArg (_ - ·) (moduliModule_act (φ α α' f) _)) h'

variable (K d L) in
/-- **Lemma 6.1.7**: cellular chains and chains on the moduli spaces of surfaces without incoming
circles have the same homology, with coefficients in a power of the determinant lines, compatibly
with composition and disjoint union of open surfaces and with their composition with surfaces that
have outgoing circles. -/
theorem exists_isModuleComparison :
    ∃ φ : ∀ α β : OpenBoundary L, (cellObject K d α ⟶ cellObject K d β) →ₗ[K]
        ((surfaceCategory L).object K d α ⟶ (surfaceCategory L).object K d β),
      IsCellularComparison (fun α β => (SurfaceChains.equiv K d α β).symm.toLinearMap ∘ₗ φ α β) ∧
      ∀ β : OpenClosedBoundary L, ∃ t,
        IsModuleComparison (homFunctor (openInclusion K d L) ⟨β⟩) (moduliModule K d β) φ t := by
  obtain ⟨s, hs, h⟩ := exists_isCellularComparison_flags K d L
  refine ⟨_, h, fun β => ?_⟩
  by_cases hβ : β.numClosed = 0
  · exact exists_isModuleComparison_open h ⟨β, hβ⟩
  cases isEmpty_or_nonempty L
  · have (α : OpenBoundary L) : Subsingleton
        ((homFunctor (openInclusion K d L) ⟨β⟩).obj (cellObject K d α)) :=
      OpenClosedModuli.subsingleton_cellChains α.2 hβ
    have (α : OpenBoundary L) : Subsingleton
        ((moduliModule K d β).obj ((surfaceCategory L).object K d α)) :=
      OpenClosedModuli.subsingleton_surfaceChains α.2 hβ
    exact ⟨0, .of_act_eq (fun _ => isHomologyIso_of_subsingleton) (fun _ _ _ _ => zero_mem _)
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  · exact exists_isModuleComparison_of_nonempty K d β hs

variable (K d) in
/-- The comparison for one boundary type. -/
theorem exists_isHomologyIso (α : OpenBoundary L) (β : OpenClosedBoundary L) :
    ∃ φ : (CellChains K d L).obj (α.1, β) →ₗ[K]
        (moduliComplex K α.1 β).obj (OpenClosedModuli.det K d α.1 β),
      (∀ {n x}, x ∈ (CellChains K d L).deg (α.1, β) n →
        φ x ∈ (moduliComplex K α.1 β).deg (OpenClosedModuli.det K d α.1 β) n) ∧
      IsHomologyIso ((CellChains K d L).d (α.1, β)) ((moduliComplex K α.1 β).d _) φ :=
  let ⟨_, _, h⟩ := exists_isModuleComparison K d L
  let ⟨t, ht⟩ := h β
  ⟨t α, ht.mem α _ _, ht.isHomologyIso α⟩

end Supplements.CellularModel
