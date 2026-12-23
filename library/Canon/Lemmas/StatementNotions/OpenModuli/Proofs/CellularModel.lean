/-
The chains on the moduli spaces of open surfaces have the homology of the cellular chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.DiscValues
import Canon.Lemmas.StatementNotions.OpenModuli.HomologyInverse
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Flags

/-!
# Cellular chains and chains on moduli spaces

Costello's cellular chains on the moduli spaces of open surfaces, with coefficients in a power of
the determinant lines, and the chains of families of surfaces have the same homology, together with
composition, disjoint union and exchange. This is the part of his Lemma 6.1.7 on open surfaces.

## Main definitions

* `StatementNotions.OpenModuli.cellObject`, `StatementNotions.OpenModuli.moduliObject`: boundary types
  as objects of the two categories.
* `StatementNotions.OpenModuli.IsCellularComparison`: quasi-isomorphisms between the complexes of
  morphisms of the two categories that respect their structure up to boundaries.

## Main results

* `Supplements.CellularModel.exists_isCellularComparison_flags`,
  `StatementNotions.OpenModuli.exists_isCellularComparison`: the comparison of the two categories.
-/

open CategoryTheory ChainFactorization DerivedExtension ChainDGCategory DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedCategory SurfaceFamily

/-- Boundary types as objects of a category of chains. -/
abbrev OrientedCategory.object {L : Type u} (S : OrientedCategory L) (K : Type u) [CommRing K]
    (d : ℤ) (α : OpenBoundary L) : ChainCategory S K d := ⟨α⟩

namespace OrientedCategory.Hom

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {S T : OrientedCategory L} (F : S.Hom T)
  {α α' β β' γ : OpenBoundary L}

variable (K d α β) in
/-- The map of chains of morphisms. -/
def chainMap : (S.object K d α ⟶ S.object K d β) →ₗ[K] (T.object K d α ⟶ T.object K d β) :=
  (F.map α β).mapChains K d

variable {F} in
theorem chainMap_mem {n : ℤ} {f : S.object K d α ⟶ S.object K d β} (hf : f ∈ homDeg _ _ n) :
    F.chainMap K d α β f ∈ homDeg (T.object K d α) (T.object K d β) n :=
  (F.chainFunctor K d).map_mem hf

theorem chainMap_comp (f : S.object K d α ⟶ S.object K d β) (g : S.object K d β ⟶ S.object K d γ) :
    F.chainMap K d α γ (f ≫ g) = F.chainMap K d α β f ≫ F.chainMap K d β γ g :=
  (F.chainFunctor K d).map_comp f g

theorem chainMap_tensorHom (f : S.object K d α ⟶ S.object K d α')
    (g : S.object K d β ⟶ S.object K d β') :
    F.chainMap K d (α.union β) (α'.union β') (tensorHom f g) =
      tensorHom (F.chainMap K d α α' f) (F.chainMap K d β β' g) :=
  mapChains_cross _ _ _ _ _ F.map_union f g

theorem chainMap_braiding :
    F.chainMap K d (α.union β) (β.union α) (braiding (S.object K d α) (S.object K d β)).hom =
      (braiding (T.object K d α) (T.object K d β)).hom :=
  F.mapChains_stripChain _

/-- A map of categories that is a quasi-isomorphism on chains has an inverse in homology. -/
theorem exists_chainInverse (hF : IsQuasiFullyFaithful (F.chainFunctor K d)) :
    ∃ s : ∀ α β, (T.object K d α ⟶ T.object K d β) →ₗ[K] (S.object K d α ⟶ S.object K d β),
      (∀ α β, IsHomologyIso (ChainDGCategory.d (T.object K d α) (T.object K d β))
        (ChainDGCategory.d (S.object K d α) (S.object K d β)) (s α β)) ∧
      (∀ α β n, ∀ f ∈ homDeg (T.object K d α) (T.object K d β) n,
        s α β f ∈ homDeg (S.object K d α) (S.object K d β) n) ∧
      (∀ α β (f : S.object K d α ⟶ S.object K d β), ChainDGCategory.d _ _ f = 0 →
        AreHomologous (s α β (F.chainMap K d α β f)) f) ∧
      (∀ α β γ q (f : T.object K d α ⟶ T.object K d β) (g : T.object K d β ⟶ T.object K d γ),
        ChainDGCategory.d _ _ f = 0 → g ∈ homDeg (T.object K d β) (T.object K d γ) q →
        ChainDGCategory.d _ _ g = 0 → AreHomologous (s α γ (f ≫ g)) (s α β f ≫ s β γ g)) ∧
      ∀ α α' β β' p (f : T.object K d α ⟶ T.object K d α') (g : T.object K d β ⟶ T.object K d β'),
        f ∈ homDeg (T.object K d α) (T.object K d α') p → ChainDGCategory.d _ _ f = 0 →
        ChainDGCategory.d _ _ g = 0 → AreHomologous
          (s (α.union β) (α'.union β') (tensorHom f g)) (tensorHom (s α α' f) (s β β' g)) := by
  obtain ⟨s, h, h₁, h₂, h₃, h₄⟩ := hF.exists_inverse F.splitting
  refine ⟨fun α β => s ⟨α⟩ ⟨β⟩, fun α β => h ⟨α⟩ ⟨β⟩, fun α β => h₁ ⟨α⟩ ⟨β⟩, fun α β => h₂ ⟨α⟩ ⟨β⟩,
    fun α β γ => h₃ ⟨α⟩ ⟨β⟩ ⟨γ⟩, fun α α' β β' p f g hf hf0 hg => ?_⟩
  have e : F.splitting.ν (S.object K d α) (S.object K d β) ≫ tensorHom f g ≫
      (F.chainFunctor K d).μ (S.object K d α') (S.object K d β') = tensorHom f g :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact e ▸ h₄ (S.object K d α) (S.object K d α') (S.object K d β) (S.object K d β') p f g hf hf0 hg

end OrientedCategory.Hom

/-- Boundary types as objects of the category of cellular chains. -/
abbrev cellObject (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (α : OpenBoundary L) :
    Open K d L := ⟨⟨α.1⟩, α.2⟩

/-- Boundary types as objects of the category of chains on moduli spaces. -/
abbrev moduliObject (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (α : OpenBoundary L) :
    ModuliChains K d L := ⟨α⟩

namespace Universal.DiscSystem

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {S : OrientedCategory L}
  (D : Universal.DiscSystem S K d) {α α' β β' γ : OpenBoundary L}

variable (α β) in
/-- The map of cellular chains to chains. -/
def chainMap : (cellObject K d α ⟶ cellObject K d β) →ₗ[K] (S.object K d α ⟶ S.object K d β) :=
  mapLinear D.functor (cellObject K d α) (cellObject K d β)

variable {D} in
theorem chainMap_mem {n : ℤ} {f : cellObject K d α ⟶ cellObject K d β}
    (hf : f ∈ homDeg (cellObject K d α) (cellObject K d β) n) :
    D.chainMap α β f ∈ homDeg (S.object K d α) (S.object K d β) n := by
  have h := D.functor.map_mem hf
  exact h

variable {D} in
theorem _root_.Supplements.CellularModel.d_chainMap_eq_zero
    {f : cellObject K d α ⟶ cellObject K d β}
    (hf : ChainDGCategory.d (cellObject K d α) (cellObject K d β) f = 0) :
    ChainDGCategory.d (S.object K d α) (S.object K d β) (D.chainMap α β f) = 0 :=
  (D.functor.map_d f).symm.trans ((congrArg _ hf).trans (map_zero (D.chainMap α β)))

theorem chainMap_comp (f : cellObject K d α ⟶ cellObject K d β)
    (g : cellObject K d β ⟶ cellObject K d γ) :
    D.chainMap α γ (f ≫ g) = D.chainMap α β f ≫ D.chainMap β γ g :=
  D.functor.map_comp f g

theorem chainMap_tensorHom (f : cellObject K d α ⟶ cellObject K d α')
    (g : cellObject K d β ⟶ cellObject K d β') :
    D.chainMap (α.union β) (α'.union β') (tensorHom f g) =
      tensorHom (D.chainMap α α' f) (D.chainMap β β' g) :=
  D.value_tensorHom f g

theorem chainMap_braiding :
    D.chainMap (α.union β) (β.union α) (braiding (cellObject K d α) (cellObject K d β)).hom =
      (braiding (S.object K d α) (S.object K d β)).hom :=
  D.value_braiding (cellObject K d α) (cellObject K d β)

end Universal.DiscSystem

section Comparison

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The maps `φ` from the complexes of cellular chains to the complexes of chains on moduli spaces
are quasi-isomorphisms that keep degrees and, up to boundaries, respect composition, disjoint union
and exchange. -/
structure IsCellularComparison (φ : ∀ α β : OpenBoundary L,
    (cellObject K d α ⟶ cellObject K d β) →ₗ[K] (moduliObject K d α ⟶ moduliObject K d β)) :
    Prop where
  isHomologyIso α β : IsHomologyIso (ChainDGCategory.d (cellObject K d α) (cellObject K d β))
    (ChainDGCategory.d (moduliObject K d α) (moduliObject K d β)) (φ α β)
  mem α β n : ∀ f ∈ homDeg (cellObject K d α) (cellObject K d β) n,
    φ α β f ∈ homDeg (moduliObject K d α) (moduliObject K d β) n
  comp α β γ q (f : cellObject K d α ⟶ cellObject K d β) (g : cellObject K d β ⟶ cellObject K d γ) :
    ChainDGCategory.d _ _ f = 0 → g ∈ homDeg (cellObject K d β) (cellObject K d γ) q →
    ChainDGCategory.d _ _ g = 0 → AreHomologous (φ α γ (f ≫ g)) (φ α β f ≫ φ β γ g)
  tensorHom α α' β β' p (f : cellObject K d α ⟶ cellObject K d α')
    (g : cellObject K d β ⟶ cellObject K d β') :
    f ∈ homDeg (cellObject K d α) (cellObject K d α') p → ChainDGCategory.d _ _ f = 0 →
    ChainDGCategory.d _ _ g = 0 → AreHomologous (tensorHom (φ α α' f) (φ β β' g))
      (φ (α.union β) (α'.union β') (tensorHom f g))
  braiding α β : AreHomologous (braiding (moduliObject K d α) (moduliObject K d β)).hom
    (φ (α.union β) (β.union α) (braiding (cellObject K d α) (cellObject K d β)).hom)

variable {S T U V : OrientedCategory L} {D : Universal.DiscSystem T K d} {G : S.Hom T}
  {F : S.Hom U} {F' : U.Hom V}
  {e : ∀ α β, (V.object K d α ⟶ V.object K d β) →ₗ[K] (moduliObject K d α ⟶ moduliObject K d β)}

/-- The comparison for a span of maps of categories. -/
theorem exists_isCellularComparison_of_span (hD : IsQuasiFullyFaithful D.functor)
    (hG : IsQuasiFullyFaithful (G.chainFunctor K d))
    (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
    (hF' : IsQuasiFullyFaithful (F'.chainFunctor K d))
    (he : ∀ α β, IsHomologyIso (ChainDGCategory.d (V.object K d α) (V.object K d β))
      (ChainDGCategory.d (moduliObject K d α) (moduliObject K d β)) (e α β))
    (he_mem : ∀ α β n, ∀ f ∈ homDeg (V.object K d α) (V.object K d β) n,
      e α β f ∈ homDeg (moduliObject K d α) (moduliObject K d β) n)
    (he_comp : ∀ α β γ (f : V.object K d α ⟶ V.object K d β) (g : V.object K d β ⟶ V.object K d γ),
      e α γ (f ≫ g) = e α β f ≫ e β γ g)
    (he_tensor : ∀ α α' β β' (f : V.object K d α ⟶ V.object K d α')
      (g : V.object K d β ⟶ V.object K d β'),
      tensorHom (e α α' f) (e β β' g) = e (α.union β) (α'.union β') (tensorHom f g))
    (he_braiding : ∀ α β, (braiding (moduliObject K d α) (moduliObject K d β)).hom =
      e (α.union β) (β.union α) (braiding (V.object K d α) (V.object K d β)).hom) :
    ∃ s : ∀ α β : OpenBoundary L,
        (T.object K d α ⟶ T.object K d β) →ₗ[K] (S.object K d α ⟶ S.object K d β),
      (∀ α β (f : T.object K d α ⟶ T.object K d β), ChainDGCategory.d _ _ f = 0 →
        ChainDGCategory.d _ _ (s α β f) = 0 ∧ AreHomologous (G.chainMap K d α β (s α β f)) f) ∧
      IsCellularComparison fun α β =>
        e α β ∘ₗ F'.chainMap K d α β ∘ₗ F.chainMap K d α β ∘ₗ s α β ∘ₗ D.chainMap α β := by
  obtain ⟨s, hs, hdeg, hs', hcomp, htensor⟩ := G.exists_chainInverse hG
  have hD' α β : IsHomologyIso (ChainDGCategory.d (cellObject K d α) (cellObject K d β))
    (ChainDGCategory.d (T.object K d α) (T.object K d β)) (D.chainMap α β) := hD _ _
  have hF₁ α β : IsHomologyIso (ChainDGCategory.d (S.object K d α) (S.object K d β))
    (ChainDGCategory.d (U.object K d α) (U.object K d β)) (F.chainMap K d α β) := hF _ _
  have hF₂ α β : IsHomologyIso (ChainDGCategory.d (U.object K d α) (U.object K d β))
    (ChainDGCategory.d (V.object K d α) (V.object K d β)) (F'.chainMap K d α β) := hF' _ _
  let H α β : (S.object K d α ⟶ S.object K d β) →ₗ[K] (moduliObject K d α ⟶ moduliObject K d β) :=
    e α β ∘ₗ F'.chainMap K d α β ∘ₗ F.chainMap K d α β
  have hH α β : IsHomologyIso (ChainDGCategory.d (S.object K d α) (S.object K d β))
    (ChainDGCategory.d (moduliObject K d α) (moduliObject K d β)) (H α β) :=
    ((hF₁ α β).comp (hF₂ α β)).comp (he α β)
  have hc {α β γ} (f : S.object K d α ⟶ S.object K d β) (g : S.object K d β ⟶ S.object K d γ) :
      H α γ (f ≫ g) = H α β f ≫ H β γ g :=
    (congrArg _ ((congrArg _ (F.chainMap_comp f g)).trans (F'.chainMap_comp _ _))).trans
      (he_comp _ _ _ _ _)
  have ht {α α' β β'} (f : S.object K d α ⟶ S.object K d α')
      (g : S.object K d β ⟶ S.object K d β') :
      tensorHom (H α α' f) (H β β' g) = H (α.union β) (α'.union β') (tensorHom f g) :=
    (he_tensor _ _ _ _ _ _).trans (congrArg (e _ _) ((F'.chainMap_tensorHom _ _).symm.trans
      (congrArg (F'.chainMap K d _ _) (F.chainMap_tensorHom f g).symm)))
  have hb α β : (braiding (moduliObject K d α) (moduliObject K d β)).hom =
      H (α.union β) (β.union α) (braiding (S.object K d α) (S.object K d β)).hom :=
    (he_braiding _ _).trans (congrArg (e _ _) (F'.chainMap_braiding.symm.trans
      (congrArg (F'.chainMap K d _ _) F.chainMap_braiding.symm)))
  have hG' α β : IsHomologyIso (ChainDGCategory.d (S.object K d α) (S.object K d β))
    (ChainDGCategory.d (T.object K d α) (T.object K d β)) (G.chainMap K d α β) := hG _ _
  refine ⟨s, fun α β f hf => ?_,
    fun α β => ((hD' α β).comp (hs α β)).comp (hH α β), fun α β n f hf =>
      he_mem _ _ _ _ (Hom.chainMap_mem (Hom.chainMap_mem (hdeg α β n _ (D.chainMap_mem hf)))),
    fun α β γ q f g hf hg hg0 => ?_, fun α α' β β' p f g hf hf0 hg => ?_, fun α β => ?_⟩
  · have h := d_eq_zero_of_isHomologyIso (hs α β) hf
    have h' := d_eq_zero_of_isHomologyIso (hG' α β) h
    exact ⟨h, (hs α β).2.1 _ (by rw [map_sub, h', hf, sub_zero])
      ((map_sub (s α β) _ f).symm ▸ hs' α β _ h)⟩
  · have h := AreHomologous.of_isHomologyIso (hH _ _) (hcomp α β γ q _ _
      (d_eq_zero_of_isHomologyIso (hD' _ _) hf) (D.chainMap_mem hg)
        (d_eq_zero_of_isHomologyIso (hD' _ _) hg0))
    rw [hc, ← D.chainMap_comp] at h
    exact h
  · have h := AreHomologous.of_isHomologyIso (hH _ _) (htensor α α' β β' p _ _
      (D.chainMap_mem hf) (d_eq_zero_of_isHomologyIso (hD' _ _) hf0)
        (d_eq_zero_of_isHomologyIso (hD' _ _) hg))
    exact (congrArg₂ (fun x y => AreHomologous x (H (α.union β) (α'.union β')
      (s (α.union β) (α'.union β') y))) (ht _ _) (D.chainMap_tensorHom f g)).mpr h.symm
  · have h := AreHomologous.of_isHomologyIso (hH _ _) (hs' (α.union β) (β.union α)
      (braiding (S.object K d α) (S.object K d β)).hom (braiding_mem _ _).2)
    exact (congrArg₂ (fun x y => AreHomologous x (H (α.union β) (β.union α)
      (s (α.union β) (β.union α) y))) (hb α β)
        (D.chainMap_braiding.trans G.chainMap_braiding.symm)).mpr h.symm

variable (K d L) in
/-- Cellular chains are compared with the chains of families of surfaces by way of filling systems
of surfaces. -/
theorem _root_.Supplements.CellularModel.exists_isCellularComparison_flags :
    ∃ s : ∀ α β : OpenBoundary L, ((fillingFlags (orientationTheory L)).object K d α ⟶
        (fillingFlags (orientationTheory L)).object K d β) →ₗ[K]
          ((flaggedSurfaces (orientationTheory L)).object K d α ⟶
            (flaggedSurfaces (orientationTheory L)).object K d β),
      (∀ α β (f : (fillingFlags (orientationTheory L)).object K d α ⟶
        (fillingFlags (orientationTheory L)).object K d β), ChainDGCategory.d _ _ f = 0 →
          ChainDGCategory.d _ _ (s α β f) = 0 ∧ AreHomologous
            ((flaggedSurfacesToFlags (orientationTheory L)).chainMap K d α β (s α β f)) f) ∧
      IsCellularComparison fun α β => (SurfaceChains.equiv K d α β).symm.toLinearMap ∘ₗ
        (orientedFamilyMap L).functor.chainMap K d α β ∘ₗ
          (flaggedSurfacesToSurfaces (orientationTheory L)).chainMap K d α β ∘ₗ s α β ∘ₗ
            (Universal.contraction L K d).discSystem.chainMap α β :=
  exists_isCellularComparison_of_span (V := surfaceCategory L) isQuasiFullyFaithful_discSystem
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap)
    (fun α β => .of_bijective (LinearMap.ext fun f => SurfaceChains.equiv_symm_boundary (α := α)
      (β := β) f) (SurfaceChains.equiv K d α β).symm.bijective)
    (fun α β _ f hf => SurfaceChains.mem_ofDegree_iff.2
      (((SurfaceChains.equiv K d α β).apply_symm_apply f).symm ▸ hf))
    (fun α β γ f g => SurfaceChains.equiv_symm_cross_comp (α := α) (β := β) (γ := γ) g f)
    (fun α α' β β' f g => (SurfaceChains.equiv_symm_cross_union (α := α) (α' := α') (β := β)
      (β' := β') f g).symm)
    fun α β => (SurfaceChains.equiv_symm_stripChain K d (α.union β) (β.union α)
      (.swap α.1 β.1)).symm

variable (K d L) in
/-- **Lemma 6.1.7, open surfaces**: the cellular chains on the moduli spaces of open surfaces and
the chains of families of surfaces are quasi-isomorphic, up to boundaries monoidally so. -/
theorem exists_isCellularComparison :
    ∃ φ : ∀ α β : OpenBoundary L,
      (cellObject K d α ⟶ cellObject K d β) →ₗ[K] (moduliObject K d α ⟶ moduliObject K d β),
      IsCellularComparison φ :=
  let ⟨_, _, h⟩ := Supplements.CellularModel.exists_isCellularComparison_flags K d L
  ⟨_, h⟩

end Comparison

end StatementNotions.OpenModuli
