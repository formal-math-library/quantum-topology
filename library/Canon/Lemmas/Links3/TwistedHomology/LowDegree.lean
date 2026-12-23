/-
Maps from the singular chains of the universal cover to the bar resolution of the fundamental group.
-/
import Canon.Lemmas.TwistedAlexander.LiftedResolution
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Group homology in low degrees, from maps to the bar resolution

Let `K` be a complex of representations of a group `G` that resolves the trivial representation in
low degrees, in the sense of `groupHomology.isoOfLowExact`: the homology of `G` in the degrees `0`
and `1` is the homology of `K` tensored with the coefficients.

* `Published3.TwistedHomology.isoOfLowExact_inv_eq`: every map from `K` to the bar resolution of `G`
  that preserves the augmentations induces this isomorphism.
* `Published3.TwistedHomology.toBarResolution k x₀`: such a map from the singular chains of the
  universal cover of a space to the bar resolution of its fundamental group.
* `Published3.TwistedHomology.toGroupHomology A n`: the map from the homology of the space with
  coefficients in `A` to the homology of the fundamental group that it induces.
-/

universe u v u' v'

open CategoryTheory

noncomputable section

namespace Published3.TwistedHomology

section Splice

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A complex of projective objects with an augmentation to `Z` has a map to every projective
resolution of `Z` that preserves the augmentations. -/
theorem exists_map_projectiveResolution (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)] {Z : C}
    (ε : K.X 0 ⟶ Z) (w : K.d 1 0 ≫ ε = 0) (P : ProjectiveResolution Z) :
    ∃ g : K ⟶ P.complex, g.f 0 ≫ P.π.f 0 = ε := by
  let π : P.complex.X 0 ⟶ Z := P.π.f 0
  have : Epi π := inferInstanceAs (Epi (P.π.f 0))
  obtain ⟨f, hf⟩ : ∃ f, f ≫ π = ε := ⟨Projective.factorThru ε π, Projective.factorThru_comp _ _⟩
  have h0 : (K.d 1 0 ≫ f) ≫ P.π.f 0 = 0 := (Category.assoc _ _ _).trans ((congrArg _ hf).trans w)
  exact ⟨ChainComplex.mkHom _ _ f (P.exact₀.liftFromProjective _ h0)
    (P.exact₀.liftFromProjective_comp _ h0) fun n ⟨g, g', h⟩ =>
      ⟨(P.exact_succ n).liftFromProjective (K.d (n + 2) (n + 1) ≫ g') (by simp [h]),
        (P.exact_succ n).liftFromProjective_comp _ _⟩, hf⟩

variable [EnoughProjectives C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Two maps of short complexes that agree on the terms in the middle induce the same map on
homology. -/
theorem shortComplex_homologyMap_eq {S T : ShortComplex D} {f g : S ⟶ T} (h : f.τ₂ = g.τ₂) :
    ShortComplex.homologyMap f = ShortComplex.homologyMap g := by
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality]
  refine congrArg (· ≫ T.homologyπ) ?_
  rw [← cancel_mono T.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]

/-- Let `g` be a map from `K` to a complex `L`, and `g'` a map to `L` from a complex that continues
the first three terms of `K`.  If `g` and `g'` agree in the degrees `0` and `1`, then they induce
the same maps on homology in these degrees. -/
theorem mapSpliceHomologyIso_hom_comp (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive]
    {L : ChainComplex C ℕ} (g : K ⟶ L) (g' : ProjectiveResolution.spliceComplex K ⟶ L)
    (h₀ : g'.f 0 = g.f 0) (h₁ : g'.f 1 = g.f 1) (n : ℕ) (hn : n ≤ 1) :
    (ProjectiveResolution.mapSpliceHomologyIso K F n hn).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map g) n =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map g') n := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · change (ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _) ≫
      ShortComplex.homologyMap _ = ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
      ← ShortComplex.homologyMap_comp]
    refine shortComplex_homologyMap_eq ?_
    exact ((congrArg (· ≫ F.map (g.f 0)) ((Category.id_comp _).trans (Category.id_comp _))).trans
      (Category.id_comp _)).trans (congrArg F.map h₀).symm
  · change (ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _) ≫
      ShortComplex.homologyMap _ = ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
      ← ShortComplex.homologyMap_comp]
    refine shortComplex_homologyMap_eq ?_
    exact ((congrArg (· ≫ F.map (g.f 1)) ((Category.id_comp _).trans (Category.id_comp _))).trans
      (Category.id_comp _)).trans (congrArg F.map h₁).symm

end Splice

open Classical in
/-- The isomorphism between group homology and the homology of a projective resolution `P` of the
trivial representation is canonical: its inverse is induced by every map from `P` to the bar
resolution that preserves the augmentations. -/
theorem groupHomologyIso_inv_eq {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (g : P.complex ⟶ (Rep.barResolution k G).complex)
    (hg : g.f 0 ≫ (Rep.barResolution k G).π.f 0 = P.π.f 0) :
    (groupHomologyIso A n P).inv = HomologicalComplex.homologyMap
      ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map g ≫
        (groupHomology.inhomogeneousChainsIso A).inv) n := by
  have h1 := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _) P (Rep.barResolution k G) g
    (hg.trans (Category.comp_id _).symm) ((Rep.coinvariantsTensor k G).obj A) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
  have h2 : (Rep.torIso A P n).inv ≫ (Rep.torIso A (Rep.barResolution k G) n).hom =
      HomologicalComplex.homologyMap
        ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map g) n :=
    (Iso.inv_comp_eq _).2 h1
  have h3 : HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).hom n ≫
      HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).inv n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  have h4 := HomologicalComplex.homologyMap_comp
    ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map g)
    (groupHomology.inhomogeneousChainsIso A).inv n
  have h5 := congrArg (fun e => (Rep.torIso A P n).inv ≫
    (Rep.torIso A (Rep.barResolution k G) n).hom ≫ e) (Iso.inv_ext (f := isoOfQuasiIsoAt
      (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso A)).hom n) h3)
  have h6 := congrArg (· ≫ HomologicalComplex.homologyMap
    (groupHomology.inhomogeneousChainsIso A).inv n) h2
  exact h5.trans ((Category.assoc _ _ _).symm.trans (h6.trans h4.symm))

private theorem inv_comp_comp {C : Type*} [Category* C] {X Y Z W : C} {e : X ≅ Y} {f : Y ⟶ Z}
    {f' : X ⟶ Z} (h : e.hom ≫ f = f') (g : Z ⟶ W) : e.inv ≫ f' ≫ g = f ≫ g := by
  rw [← h, Category.assoc, e.inv_hom_id_assoc]

open Classical in
/-- The isomorphism `groupHomology.isoOfLowExact` is canonical: its inverse is induced by every map
from the partial resolution to the bar resolution that preserves the augmentations. -/
theorem isoOfLowExact_inv_eq {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)
    (K : ChainComplex (Rep.{u} k G) ℕ) [Projective (K.X 0)] [Projective (K.X 1)]
    [Projective (K.X 2)] (ε : K.X 0 ⟶ Rep.trivial k G k) [Epi ε] (w : K.d 1 0 ≫ ε = 0)
    (h₀ : (ShortComplex.mk _ _ w).Exact) (h₁ : K.ExactAt 1) (n : ℕ) (hn : n ≤ 1)
    (g : K ⟶ (Rep.barResolution k G).complex) (hg : g.f 0 ≫ (Rep.barResolution k G).π.f 0 = ε) :
    (groupHomology.isoOfLowExact A K ε w h₀ h₁ n hn).inv = HomologicalComplex.homologyMap
      ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map g ≫
        (groupHomology.inhomogeneousChainsIso A).inv) n := by
  let P := ProjectiveResolution.splice K ε w h₀ h₁
  let B := Rep.barResolution k G
  let F := (Rep.coinvariantsTensor k G).obj A
  let g' : P.complex ⟶ B.complex := ChainComplex.mkHom _ _ (g.f 0) (g.f 1)
    ((g.comm 1 0).trans (congrArg (· ≫ g.f 0) (ProjectiveResolution.spliceComplex_d_1_0 K).symm))
    fun n ⟨f, f', hf⟩ => ProjectiveResolution.liftFSucc P B n f f' hf
  have h1 := groupHomologyIso_inv_eq A n P g'
    (hg.trans (ChainComplex.toSingle₀Equiv_symm_apply_f_zero ε _).symm)
  have h2 := h1.trans (HomologicalComplex.homologyMap_comp _ _ n)
  have h3 := inv_comp_comp (mapSpliceHomologyIso_hom_comp K F g g' rfl rfl n hn)
    (HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).inv n)
  have h4 := HomologicalComplex.homologyMap_comp ((F.mapHomologicalComplex _).map g)
    (groupHomology.inhomogeneousChainsIso A).inv n
  have h5 := congrArg ((ProjectiveResolution.mapSpliceHomologyIso K F n hn).inv ≫ ·) h2
  exact h5.trans (h3.trans h4.symm)

section Space

open AlgebraicTopology

variable {k X : Type u} [CommRing k] [TopologicalSpace X] {x₀ : X}

variable (k x₀) in
/-- A map from the singular chains of the universal cover to the bar resolution of the fundamental
group that preserves the augmentations. -/
def toBarResolution :
    universalCoverChains k X x₀ ⟶ (Rep.barResolution k (FundamentalGroup X x₀)).complex :=
  (exists_map_projectiveResolution _ (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) (Rep.barResolution k (FundamentalGroup X x₀))).choose

/-- The map `toBarResolution` preserves the augmentations. -/
theorem toBarResolution_f_zero_comp :
    (toBarResolution k x₀).f 0 ≫ (Rep.barResolution k (FundamentalGroup X x₀)).π.f 0 =
      universalCoverAugmentation k x₀ :=
  (exists_map_projectiveResolution _ (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) _).choose_spec

variable (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ)

open Classical in
/-- The map from the homology of a space with coefficients in `A` to the homology of its fundamental
group that is induced by `toBarResolution`. -/
def toGroupHomology :
    ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology n ⟶ groupHomology A n :=
  HomologicalComplex.homologyMap
    ((((Rep.coinvariantsTensor k (FundamentalGroup X x₀)).obj A).mapHomologicalComplex _).map
      (toBarResolution k x₀) ≫ (groupHomology.inhomogeneousChainsIso A).inv) n

/-- In the degrees `0` and `1` the map `toGroupHomology` is the inverse of the isomorphism that
comes from a projective resolution that continues the singular chains of the universal cover. -/
theorem groupHomologyIsoUniversalCoverHomology_inv (hn : n ≤ 1) :
    (groupHomologyIsoUniversalCoverHomology k A n hn).inv = toGroupHomology A n :=
  isoOfLowExact_inv_eq A (universalCoverChains k X x₀) (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) (exact_universalCoverAugmentation k)
    (exactAt_one_universalCoverChains k) n hn (toBarResolution k x₀) toBarResolution_f_zero_comp

/-- In the degrees `0` and `1` the map `toGroupHomology` is an isomorphism. -/
theorem isIso_toGroupHomology (hn : n ≤ 1) : IsIso (toGroupHomology A n) := by
  rw [← groupHomologyIsoUniversalCoverHomology_inv A n hn]
  infer_instance

end Space

end Published3.TwistedHomology

end
