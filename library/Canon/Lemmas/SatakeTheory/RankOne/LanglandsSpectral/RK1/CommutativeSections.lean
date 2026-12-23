import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.CurveResidue

/-!
# Classes on the overlap for a commutative group of dimension one

On a smooth projective curve the coadjoint bundle of a local system of a commutative group of
dimension one has, over a field, a single section up to scalars.  By residue duality the classes on
the overlap of two affine opens with values in the adjoint bundle are then the multiples of one
class.

## Main results

* `LanglandsSpectral.exists_forall_bundleSections_eq_smul`
* `LanglandsSpectral.exists_overlapClass_generator`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  TensorProduct ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands HopfAlgebra

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The dual of a trivial representation is trivial. -/
theorem coact_dual_of_trivial (M : FDComod.{u, u} k H)
    (h : ∀ v : M, M.coact v = v ⊗ₜ[k] (1 : H)) (φ : Module.Dual k M) :
    M.dualCoact φ = φ ⊗ₜ[k] (1 : H) := by
  apply (dualTensorHomEquiv k M H).injective
  refine LinearMap.ext fun v => ?_
  show ((dualTensorHomEquiv k M H) ((dualTensorHomEquiv k M H).symm _)) v = _
  rw [LinearEquiv.apply_symm_apply]
  show antipode k (M.coeffMap φ v) = φ v • (1 : H)
  simp [FDComod.coeffMap, h]

/-- A module whose dual lies in a cyclic module over a field is cyclic. -/
theorem exists_generator_of_dual {K : Type u} [CommRing K] (hK : IsField K) {M Q : Type u}
    [AddCommGroup M] [Module K M] [AddCommGroup Q] [Module K Q] {N : Submodule K M}
    (Ψ : N ≃ₗ[K] Module.Dual K Q) {s₀ : M} (hs₀ : ∀ s, ∃ c : K, s = c • s₀) :
    ∃ q₀ : Q, ∀ q, ∃ c : K, q = c • q₀ := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have hM : ∀ s : M, ∃ c : K, c • s₀ = s := fun s => (hs₀ s).imp fun _ h => h.symm
  have : Module.Finite K M :=
    ⟨⟨{s₀}, by
      rw [Finset.coe_singleton, eq_top_iff]
      exact fun s _ => Submodule.mem_span_singleton.2 (hM s)⟩⟩
  have : Module.Finite K (Module.Dual K Q) := Module.Finite.equiv Ψ
  have : Module.Finite K Q := (Module.finite_dual_iff K).1 this
  have h : Module.finrank K Q ≤ 1 := Subspace.dual_finrank_eq.symm.le.trans
    (Ψ.finrank_eq.symm.le.trans ((Submodule.finrank_le N).trans (finrank_le_one s₀ hM)))
  obtain ⟨q₀, hq₀⟩ := finrank_le_one_iff.1 h
  exact ⟨q₀, fun q => (hq₀ q).imp fun _ h => h.symm⟩

section Sections

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- The sections of the bundle of a trivial line are the multiples of one of them when the
functions are the constants. -/
theorem exists_forall_bundleSections_eq_smul (V : FDComod.{u, u} k H)
    (b : Module.Basis (Fin 1) k V) (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))
    (hY : Function.Surjective (Scheme.Modules.globalScalars
        (R := CommRingCat.of A.toBunPoint.algebra)
      ((CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))).left ≫ 𝟙 _))) :
    ∃ s₀ : A.bundleSections V, ∀ s, ∃ c : A.toBunPoint.algebra, s = c • s₀ := by
  let P := A.toBunPoint.torsor
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  have hfix := (isTorsorAction_of_schemeTorsor P P.schemeAct rfl
    P.schemeAct_proj).existsUnique_toTotal
  refine ⟨SquareRoot.constSection Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv ⊤ (b 0),
    fun s => ?_⟩
  let s' : ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    V ⊤ := s
  obtain ⟨c, hc⟩ := hY (SquareRoot.coordSection Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    htriv (b.coord 0) hfix ⊤ s')
  refine ⟨c, ?_⟩
  have h := congrArg (fun ψ : associatedBundle Y.hom P.proj.left P.schemeAct P.schemeAct_proj V ⟶
      associatedBundle Y.hom P.proj.left P.schemeAct P.schemeAct_proj V =>
        (Scheme.Modules.Hom.app ψ ⊤).hom s)
    (SquareRoot.sum_coordHom_constHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv b hfix)
  simp only [Fin.sum_univ_one] at h
  let s₀ := SquareRoot.constSection Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv ⊤ (b 0)
  let r := SquareRoot.coordSection Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv (b.coord 0)
    hfix ⊤ s'
  have hid : ∀ a : Γ(Y.left, ⊤), (Y.left.presheaf.map
      (homOfLE (le_top : (⊤ : Y.left.Opens) ≤ ⊤)).op).hom a = a := fun a =>
    congrArg (fun g => g.hom a) (Y.left.presheaf.map_id (op ⊤))
  have hs : s' = r • s₀ := h.symm
  refine hs.trans ((congrArg (fun a : Γ(Y.left, ⊤) => a • s₀) ?_))
  exact hc.symm.trans (hid _).symm

end Sections

section Curve

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The scalars are all the functions on a curve over a field. -/
theorem surjective_globalScalars_curve {K : CommAlgCat.{u} k} :
    Function.Surjective (Scheme.Modules.globalScalars (R := CommRingCat.of K)
      ((CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op K))).left ≫ 𝟙 _)) := by
  let S := (algSpec (CommRingCat.of k)).obj (op K)
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of K)))
  have h := bijective_appTop_snd (IsPullback.of_hasPullback X.hom S.hom)
    (bijective_appTop_of_universallyClosed X.hom)
  have e : ∀ {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K)), Function.Surjective f.appTop →
      Function.Surjective (Scheme.Modules.globalScalars (f ≫ 𝟙 _)) := fun f hf => by
    rw [Category.comp_id]
    exact hf.comp (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective
  exact e _ h.2

variable [CharZero k] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]

/-- **The classes on the overlap with values in the adjoint bundle of a group of dimension one are
the multiples of one of them.** -/
theorem exists_overlapClass_generator (b : Module.Basis (Fin 1) k (PointDerivation k H))
    (C : Picard.TwoChartCover X.hom)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    ∃ q₀ : overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A,
      ∀ q, ∃ c : A.toBunPoint.algebra, q = c • q₀ := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_bundleSections_eq_smul A (coadjointComodule k H) b.dualBasis
    (fun φ => coact_dual_of_trivial (adjointComodule k H) adjointCoact_of_isCocomm φ)
    surjective_globalScalars_curve
  exact exists_generator_of_dual hA (localSystemDuality C (adjointComodule k H).dualEvalPairing
    (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing A hA) hs₀

end Curve

end SatakeTheory.RankOne.LanglandsSpectral
