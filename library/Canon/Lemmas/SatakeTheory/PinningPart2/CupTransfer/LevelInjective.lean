import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.ImageInjective
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Levels
import Canon.Lemmas.SatakeTheory.PinningPart2.ParityStrata
import Canon.Lemmas.SatakeTheory.PinningPart2.RestrictedClass
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# Pushing extensions from a level to the next is injective

The image of the part of a level of the affine Grassmannian in the next level is a closed union of
Iwahori cells, which have extensions in even degrees only. So restriction to it is injective on
extensions, and with the injectivity of the push onto an image, pushing extensions from one level
to the next is injective.

## Main results

* `SatakeTheory.CupTransfer.exists_closedUnion_image_grassmannianPart`
* `SatakeTheory.CupTransfer.isPushInjective`
* `SatakeTheory.CupTransfer.exists_mem_grassmannianCohomology_of_level`: classes of levels extend.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation DerivedCategory

namespace SatakeTheory.CupTransfer

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section Parts

variable {V : Over (Spec (CommRingCat.of k))} {Z W : Set V.left}

variable [IsAlgClosed k] [Smooth V.hom] {Λ : Type*} [PartialOrder Λ] [Finite Λ]
  (S : Strata V.left.toPresheafedSpace.carrier Λ) {m d : Λ → ℕ}

/-- Restriction between closed unions of cells is injective on extensions. -/
theorem exists_restr_injective (hm : ∀ b, IsCellChart V (S.stratum b) (m b))
    (hd : ∀ b, S.stratum b ⊆ dimensionLocus V (d b)) {C D : LowerSet Λ} (h : D ≤ C)
    (hC : S.closedUnion C = Z) (hD : S.closedUnion D = W) (hZ : IsClosed Z) (hW : IsClosed W) :
    ∃ ρ : extendByZero (R := differentialOperatorSheaf V) hZ.isLocallyClosed ⟶
        extendByZero hW.isLocallyClosed,
      (∀ M, IsCanonical (ρ.app M)) ∧
      ∀ n q, Function.Injective fun y : Ext ((extendByZero hW.isLocallyClosed).obj
          (structureModuleOfDim V n)) (structureModuleOfDim V n) q =>
        (Ext.mk₀ (ρ.app (structureModuleOfDim V n))).comp y (zero_add q) := by
  subst hC hD
  obtain ⟨ρ, hρ⟩ := S.exists_natural_restr (R := differentialOperatorSheaf V) h
  refine ⟨ρ, fun M => hρ M ▸ S.isCanonical_restr M h, fun n q => ?_⟩
  let O := structureModuleOfDim V n
  let T := S.toExtStratification O
  rw [← hρ]
  rcases h.eq_or_lt with he | hlt
  · subst he
    have hid : S.restr O (le_refl D) = 𝟙 _ := (S.isCanonical_restr O le_rfl).eq isCanonical_id
    intro y y' hy
    simp only [O, hid] at hy
    exact (Ext.mk₀_id_comp y).symm.trans (hy.trans (Ext.mk₀_id_comp y'))
  · exact T.injective_restr_of_parity O 0 C
      (fun b _ => T.subsingleton_stratum_of_odd O (subsingleton_ext_stratum_ofDim S hm hd n) b)
      hlt q

end Parts

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H)

include hG P in
/-- **The part of a level is a closed union of cells in the next level.** -/
theorem exists_closedUnion_image_grassmannianPart (N : ℕ) :
    ∃ (Λ : Type u) (_ : Finite Λ) (_ : PartialOrder Λ)
      (S : Strata (ρ.latticeAmbient (N + 1) k).left.toPresheafedSpace.carrier Λ) (m d : Λ → ℕ)
      (C D : LowerSet Λ),
      (∀ b, IsCellChart (ρ.latticeAmbient (N + 1) k) (S.stratum b) (m b)) ∧
      (∀ b, S.stratum b ⊆ dimensionLocus (ρ.latticeAmbient (N + 1) k) (d b)) ∧
      D ≤ C ∧ S.closedUnion C = grassmannianPart ρ (N + 1) ∧
      S.closedUnion D = (ρ.ambientInclusion N k).left '' grassmannianPart ρ N := by
  classical
  have := hG.1
  have := ρ.isClosedImmersion_ambientInclusion N k
  obtain ⟨ι, _, Dat, b, F, htor, hroot, hsurj, _, hev, -, -, -, -, -⟩ := P.exists_cellDatum hG
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨hfin, o, S, m, hcell, hsub, -, -, hunion⟩ :=
    exists_iwahoriStrata (N := N + 1) (b := b) hG P ρ hev htor F hroot hsurj Fw
  obtain ⟨C, hC, hCall⟩ := hunion Set.univ isClosed_univ fun _ _ _ _ => Set.subset_univ _
  let s := loopQuotientPoint k H (CommAlgCat.of k k) '' {g | ρ.IsBounded N g}
  have hs : IsClosed s := by
    have h := ρ.isClosed_image_loopClosedPoint_mem (N := N) hG P isClosed_univ
    simpa only [Set.mem_univ, and_true] using h
  obtain ⟨D, hD, -⟩ := hunion s hs <| by
    rintro l x ⟨g, hg, rfl⟩ ⟨g₀, hg₀, he⟩ _ ⟨g', hg', rfl⟩
    obtain ⟨a, -, ha⟩ := exists_arc_of_mem_cell P hev htor hg'
    refine ⟨g', ρ.isBounded_of_class_eq hG P ha.symm
      (ρ.isBounded_toLoopGroup_mul ?_ a), rfl⟩
    exact isBounded_loopPoint_of_mem_cell hG P ρ hev htor hg (ρ.isBounded_of_class_eq hG P he hg₀)
  refine ⟨_, hfin, o, S, m,
    fun a => Fintype.card (Σ j, LatticeSlot Fw a.1 (N + 1) j × OtherSlot Fw a.1 (N + 1) j), C, D,
    hcell, fun a => (hsub a).trans (cellOpen_le_dimensionLocus P ρ Fw a.1 (N + 1)),
    fun a _ => (hCall a).2 trivial, hC, hD.trans ?_⟩
  rw [grassmannianPart, ← (ρ.ambientInclusion N k).left.isClosedEmbedding.closure_image_eq]
  congr 1
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨g, ⟨-, g₀, hg₀, he⟩, rfl⟩
    have hg := ρ.isBounded_of_class_eq hG P he hg₀
    exact ⟨_, ⟨g, ⟨hg, trivial⟩, rfl⟩, ρ.ambientInclusion_loopClosedPoint N hg⟩
  · rintro _ ⟨_, ⟨g, ⟨hg, -⟩, rfl⟩, rfl⟩
    exact ⟨g, ⟨hg.mono (Nat.le_succ N), g, hg, rfl⟩, (ρ.ambientInclusion_loopClosedPoint N hg).symm⟩

variable {ρ} [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

include hG P in
/-- **Pushing extensions of the part of a level to the next level is injective.** -/
theorem isPushInjective (hγ : ∀ n, IsFundamentalClass (γ n)) (a n : ℕ) :
    IsPushInjective γ a n := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have := ρ.isClosedImmersion_ambientInclusion n k
  obtain ⟨Λ, _, _, S, m, e, C, D, hm, he, hDC, hC, hD⟩ :=
    exists_closedUnion_image_grassmannianPart hG P ρ n
  let g := ρ.ambientInclusion n k
  have hW : IsClosed (g.left '' grassmannianPart ρ n) :=
    g.left.isClosedEmbedding.isClosedMap _ (isClosed_grassmannianPart ρ n)
  obtain ⟨r, hr, hinj⟩ := exists_restr_injective S hm he hDC hC hD
    (isClosed_grassmannianPart ρ (n + 1)) hW
  exact (isPushInjectiveAlong_image (hγ n) (isClosed_grassmannianPart ρ n) hW a).of_isCanonical
    (hC ▸ hD ▸ S.closedUnion_mono hDC) hr hinj

include hG P in
/-- **Every class of a level extends to the affine Grassmannian.** -/
theorem exists_mem_grassmannianCohomology_of_level (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ}
    (m : ℕ) (c : Paired.closedCohomology (ρ.latticeAmbient m k) (isClosed_grassmannianPart ρ m) a) :
    ∃ x ∈ Paired.grassmannianCohomology ρ γ a, x m = c :=
  exists_mem_grassmannianCohomology_eq hγ m (fun n _ => isPushInjective hG P hγ a n) c

end SatakeTheory.CupTransfer

end
