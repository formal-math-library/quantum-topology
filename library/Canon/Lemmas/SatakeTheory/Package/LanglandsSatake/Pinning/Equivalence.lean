import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.ClassicalLanglands.Pinning.Principal
import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.DualPinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.HighestWeightObjects
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.PinnedEquivalence
import Canon.Lemmas.SatakeCategory.DualGroup.ClosureWeights

/-!
# The pinned equivalence from a fibre functor graded by cocharacters

Let `(Spec Hd, Pd)` be dual to the pinned group `(Spec H, P)` and let `F` be a monoidal functor
from a semisimple monoidal category to vector spaces with a grading by the cocharacters of `T`,
a grading by degree refined by it through `⟨2ρ, -⟩`, and a derivation of degree two. If the simple
objects are given by dominant cocharacters, their weights are the translations in the closures of
the orbits and the derivation does not kill all vectors of the lowest weights, then the category
is that of the representations of the dual group in the sense of `IsPinnedEquivalence`, and
uniquely so.

## Main results

* `LanglandsSatake.eq_iSup_of_le_degree`: a grading refining another recovers it.
* `LanglandsSatake.principalNilpotent_eq_sum_rootVector`: the principal nilpotent as a sum over a
  base.
* `LanglandsSatake.exists_pinnedEquivalence`: the equivalence and its uniqueness.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor HopfAlgebra
  AlgebraicGeometry RootPairing

namespace SatakePackage.LanglandsSatake

open SatakePackage

/-- If an independent family `D` contains the members of a spanning family `W` through a map of
indices, then each member of `D` is the sum of the members of `W` that lie over it. -/
theorem eq_iSup_of_le_degree {k M ι κ : Type*} [Semiring k] [AddCommMonoid M] [Module k M]
    [IsModularLattice (Submodule k M)]
    {D : κ → Submodule k M} {W : ι → Submodule k M} (deg : ι → κ) (hle : ∀ i, W i ≤ D (deg i))
    (hD : iSupIndep D) (hW : iSup W = ⊤) (e : κ) :
    D e = ⨆ (i : ι) (_ : deg i = e), W i := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => hi ▸ hle i)
  have htop : (⨆ (i : ι) (_ : deg i = e), W i) ⊔ (⨆ (e' : κ) (_ : e' ≠ e), D e') = ⊤ := by
    rw [← top_le_iff, ← hW]
    refine iSup_le fun i => ?_
    by_cases hi : deg i = e
    · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le (deg i) hi (hle i))
  calc D e = ((⨆ (i : ι) (_ : deg i = e), W i) ⊔ (⨆ (e' : κ) (_ : e' ≠ e), D e')) ⊓ D e := by
        rw [htop, top_inf_eq]
    _ = (⨆ (i : ι) (_ : deg i = e), W i) ⊔ ((⨆ (e' : κ) (_ : e' ≠ e), D e') ⊓ D e) :=
        sup_inf_assoc_of_le _ (iSup₂_le fun i hi => hi ▸ hle i)
    _ ≤ ⨆ (i : ι) (_ : deg i = e), W i := by
        rw [((hD e).symm).eq_bot, sup_bot_eq]

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]

/-- The principal nilpotent is the sum of the pinning vectors over the base of any based root
datum of the pinning. -/
theorem principalNilpotent_eq_sum_rootVector {H : Type w} [CommRing H] [HopfAlgebra k H]
    {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    {ι : Type*} {Y : Type w} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
    (hR : P.HasBasedRootDatum R b) :
    P.principalNilpotent = ∑ i : b.support, P.rootVector (R.root i) := by
  classical
  have hs : P.rootVector.support ⊆ ↑(b.support.image R.root) := fun α hα => by
    obtain ⟨i, hi, rfl⟩ := hR.image_support.ge ((P.rootVector_ne_zero_iff α).1 hα)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
  rw [Pinning.principalNilpotent, finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_image fun i _ j _ h => R.root.injective h]
  exact (Finset.sum_coe_sort b.support fun i => P.rootVector (R.root i)).symm

variable {H : Type w} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Hd : Type w} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [∀ Y, Module.Finite k (F.obj Y)]

/-- **The pinned equivalence.** Under the geometric properties of the weights, the degree and
the operator there are a symmetry of the category respected by `F`, a pinned equivalence with the
representations of the dual group sending highest weights to the objects `IC`, and exactly one
isomorphism between any two pinned equivalences. -/
theorem exists_pinnedEquivalence (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd)
    (hsplit : ∀ {Y Z : C} (i : Y ⟶ Z) [Mono i], IsSplitMono i)
    (hswap : ∀ A A' : C, ∃ s : A ⊗ A' ⟶ A' ⊗ A, Functor.LaxMonoidal.μ F A A' ≫ F.map s =
      (β_ (F.obj A) (F.obj A')).hom ≫ Functor.LaxMonoidal.μ F A' A)
    (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))
    (wt : F.Grading (X →+ ℤ)) (hwt : wt.IsMonoidal) (deg : F.Grading ℤ)
    (hle : ∀ Y l, wt.part Y l ≤ deg.part Y (l P.twoRho))
    (c : F ⟶ F) (hder : F.IsMonoidalDerivation c)
    (hcdeg : ∀ (Y : C) (e : ℤ), ∀ x ∈ deg.part Y e, (c.app Y).hom x ∈ deg.part Y (e + 2))
    (isIC : (X →+ ℤ) → ObjectProperty C) (hiso : ∀ l, (isIC l).IsClosedUnderIsomorphisms)
    (hex : ∀ l, P.IsDominant l → ∃ A, isIC l A)
    (hsimple : ∀ l A, P.IsDominant l → isIC l A → Simple A)
    (hall : ∀ A : C, Simple A → ∃ l, P.IsDominant l ∧ isIC l A)
    (hsupp : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ μ A, P.IsDominant μ → isIC μ A → ∀ χ : X →+ ℤ,
        (wt.part A χ ≠ ⊥ ↔ P.grassmannianPoint χ ∈ closure (P.arcOrbit μ)))
    (huniq : ∀ μ A A', P.IsDominant μ → isIC μ A → isIC μ A' → Nonempty (A ≅ A'))
    (hc : ∀ μ A (y : X →+ ℤ), P.IsDominant μ → isIC μ A → P.IsDominant (-y) →
      P.grassmannianPoint y ∈ P.arcOrbit μ → (∃ α ∈ P.simpleRoots, y α < 0) →
      ∃ v ∈ wt.part A y, (c.app A).hom v ≠ 0) :
    ∃ (_ : SymmetricCategory C)
      (hbr : ∀ Y Z : C, Functor.LaxMonoidal.μ F Y Z ≫ F.map (β_ Y Z).hom =
        (β_ (F.obj Y) (F.obj Z)).hom ≫ Functor.LaxMonoidal.μ F Z Y),
      letI : F.Braided := { braided := hbr }
      let IsPair := LanglandsStatement.IsPinnedEquivalence F
        (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus
        Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ C) (_ : S.Braided) (β : S ⋙ F ≅ FDComod.forgetModule),
        IsPair S β ∧
        ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l → isIC l.toAddMonoidHom (S.obj V)) ∧
      ∀ (S S' : FDComod k Hd ⥤ C) [S.Braided] [S'.Braided]
        (β : S ⋙ F ≅ FDComod.forgetModule) (β' : S' ⋙ F ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  classical
  let := zariskiTopologyPoints (loopQuotient k H)
  have := hHd.1
  have : Algebra.FiniteType k Hd := inferInstance
  let W : ∀ Y : C, Module.Dual ℤ X → Submodule k (F.obj Y) := fun Y l =>
    wt.part Y l.toAddMonoidHom
  have hfun : Function.Bijective fun l : Module.Dual ℤ X => l.toAddMonoidHom :=
    (addMonoidHomLequivInt ℤ).symm.bijective
  have hsup : ∀ Y, ⨆ l, W Y l = ⊤ := fun Y =>
    (hfun.2.iSup_comp (wt.part Y)).trans (wt.iSup_eq_top Y)
  have hW : ∀ Y, DirectSum.IsInternal (W Y) := fun Y =>
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((wt.independent Y).comp hfun.1) (hsup Y)
  have hdeg : ∀ Y e, deg.part Y e =
      ⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e), W Y l := fun Y =>
    eq_iSup_of_le_degree _ (fun l => hle Y l.toAddMonoidHom) (deg.independent Y) (hsup Y)
  let IC : Module.Dual ℤ X → C := fun μ =>
    if h : P.IsDominant μ.toAddMonoidHom then (hex _ h).choose else 𝟙_ C
  have hICspec : ∀ μ : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom →
      isIC μ.toAddMonoidHom (IC μ) := fun μ h => by
    simp only [IC, dif_pos h]
    exact (hex _ h).choose_spec
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  obtain ⟨hco, hdom, hcone⟩ := P.toBorelTorus.cocharacter_data hH hev hR
  have hclosure := fun m hm => P.closure_arcOrbit_eq hH (m := m) hm
  have hpair : ∀ (i : b.support) (χ : Module.Dual ℤ X), R.flip.coroot' i χ = χ (R.root i) :=
    fun i χ => hev (R.root i) χ
  have hdom' : ∀ μ : Module.Dual ℤ X, (∀ i : b.support, 0 ≤ R.flip.coroot' i μ) ↔
      P.IsDominant μ.toAddMonoidHom := fun μ => by
    rw [hdom]
    exact forall_congr' fun i => by rw [hpair]
  obtain ⟨sym, hbr, ⟨S, hS, β, hSe, hSl, hβ, hSflip, hwtiff, hN, hhw⟩, hunique⟩ :=
    SatakeCategory.exists_symmetric_pinned_equivalence F hHd
      (show Pd.HasBasedRootDatum R.flip b.flip from hRd) hsplit W hW
      (fun Y Z f a v hv => wt.map_mem f hv)
      (fun Y Z a a' v hv v' hv' => by
        show _ ∈ wt.part _ (a.toAddMonoidHom + a'.toAddMonoidHom)
        simpa [W, tensorImage] using hwt.μ_mem hv hv')
      (show _ ∈ wt.part _ 0 from hwt.ε_mem)
      (fun Y => (c.app Y).hom)
      (fun Y Z f v => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.naturality f)) v).symm)
      (fun Y Z v v' => hder.app_μ Y Z v v')
      (Module.Dual.eval ℤ X P.twoRho).toAddMonoidHom (fun i => (hco i).2)
      (fun Y a v hv => (hdeg Y (a P.twoRho + 2)).le (hcdeg Y _ v (hle Y _ hv)))
      (fun y hy hyneg => by
        have hy' : P.IsDominant (-y).toAddMonoidHom :=
          (hdom' _).1 fun i => by rw [map_neg, Left.nonneg_neg_iff]; exact hy i
        obtain ⟨μ', hμ', hyμ, habove⟩ := P.exists_dominant_above hH hclosure
          (y := y.toAddMonoidHom) (show P.IsDominant (-y.toAddMonoidHom) from hy')
        obtain ⟨μ, rfl⟩ := hfun.2 μ'
        obtain ⟨j, hj⟩ := hyneg
        obtain ⟨v, hv, hne⟩ := hc _ _ y.toAddMonoidHom hμ' (hICspec μ hμ') hy' hyμ ⟨R.root j,
          hR.image_support ▸ Set.mem_image_of_mem _ j.2, lt_of_eq_of_lt (hpair j y).symm hj⟩
        refine ⟨IC μ, v, hv, hne,
          fun χ h => hcone _ _ (habove _ ((hsupp _ _ hμ' (hICspec μ hμ') _).1 h)), fun χ i h => ?_⟩
        refine (hsupp _ _ hμ' (hICspec μ hμ') _).2 ?_
        have hs := ((P.translations_of_closure hH hclosure hμ').2 _
          ((hsupp _ _ hμ' (hICspec μ hμ') _).1 h)).2
          (R.root i) (hR.image_support ▸ Set.mem_image_of_mem _ i.2) _ (hco i).1
        have hg : (χ - R.flip.coroot' i χ • R.flip.root i).toAddMonoidHom =
            χ.toAddMonoidHom - χ.toAddMonoidHom (R.root i) • (R.coroot i).toAddMonoidHom :=
          AddMonoidHom.ext fun x => congrArg (fun c : ℤ => χ x - c • R.coroot i x) (hpair i χ)
        exact hg ▸ hs)
      hswap hline IC (fun μ h => hsimple _ _ ((hdom' μ).1 h) (hICspec μ ((hdom' μ).1 h)))
      (fun Z hZ => by
        obtain ⟨l, hl, hA⟩ := hall Z hZ
        obtain ⟨μ, rfl⟩ := hfun.2 l
        exact ⟨μ, (hdom' μ).2 hl, huniq _ _ _ hl hA (hICspec μ hl)⟩)
      (fun μ h => (hsupp _ _ ((hdom' μ).1 h) (hICspec μ ((hdom' μ).1 h)) _).2
        (P.translations_of_closure hH hclosure ((hdom' μ).1 h)).1)
      (fun μ h χ hχ => hcone _ _ ((P.translations_of_closure hH hclosure ((hdom' μ).1 h)).2 _
        ((hsupp _ _ ((hdom' μ).1 h) (hICspec μ ((hdom' μ).1 h)) _).1 hχ)).1)
  let instF : F.Braided := { braided := hbr }
  refine ⟨sym, hbr, ?_⟩
  intro IsPair
  have he : Pd.principalNilpotent = ∑ i : b.support, Pd.rootVector (R.coroot i) :=
    principalNilpotent_eq_sum_rootVector Pd (show Pd.HasBasedRootDatum R.flip b.flip from hRd)
  let instS : S.Braided :=
    { braided := fun V V' => hSflip V V' }
  refine ⟨⟨S, instS, β, ⟨hSe, hSl.1, hSl.2, hβ, fun V l => ?_, fun V => ?_⟩, ?_⟩, ?_⟩
  · ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hwtiff V l y).1 hy
    · intro hx
      refine ⟨(overEquiv F β V).symm x, (hwtiff V l _).2 ?_, (overEquiv F β V).apply_symm_apply x⟩
      exact ((overEquiv F β V).apply_symm_apply x).symm ▸ hx
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => by rw [he]; exact hN V x)
  · intro l hl V hV hh
    obtain ⟨h₁, h₂, h₃⟩ := SatakeCategory.weightSpace_of_isHighestWeight hHd
      (show Pd.HasBasedRootDatum R.flip b.flip from hRd) hh
    obtain ⟨e⟩ := hhw l h₃ V hV h₁ h₂
    have := hiso l.toAddMonoidHom
    exact (isIC l.toAddMonoidHom).prop_of_iso e.symm (hICspec l hl)
  · intro S₁ S₂ _ _ β₁ β₂ h₁ h₂
    have := h₁.isEquivalence
    have := h₂.isEquivalence
    have := h₁.isMonoidal
    have := h₂.isMonoidal
    exact hunique S₁ S₂ β₁ β₂
      (fun V a x hx => (h₁.map_weight V a).le ⟨x, hx, rfl⟩)
      (fun V a x hx => (h₂.map_weight V a).le ⟨x, hx, rfl⟩)
      (fun V x => he ▸ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.map_endomorphism V)) x)
      (fun V x => he ▸ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₂.map_endomorphism V)) x)

end SatakePackage.LanglandsSatake

end
