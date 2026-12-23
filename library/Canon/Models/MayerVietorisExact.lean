import Canon.Models.EulerCharContractible
import Canon.Models.SingularExcision
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace MayerVietorisExact

section Abelian

variable {C : Type*} [Category C] [Abelian C] {X₁ X₂ X₃ X₄ : C}
  {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- In an abelian category, let `t ≫ r = l ≫ b` be a commutative square with `l` and `r`
monomorphisms, whose map of cokernels `X₃ / X₁ → X₄ / X₂` is an isomorphism. Then
`0 → X₁ → X₂ ⊞ X₃ → X₄ → 0` is short exact, with maps `(t, -l)` and `r + b`. -/
theorem shortExact_of_isIso_cokernelMap (sq : CommSq t l r b) [Mono l] [Mono r]
    [IsIso (cokernel.map l r t b sq.w.symm)] : sq.shortComplex.ShortExact := by
  have hπ : cokernel.π l ≫ cokernel.map l r t b sq.w.symm = b ≫ cokernel.π r :=
    cokernel.π_desc _ _ _
  have hr : (ShortComplex.mk r (cokernel.π r) (cokernel.condition r)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel r)
  have hl : (ShortComplex.mk l (cokernel.π l) (cokernel.condition l)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel l)
  have hm : Mono (biprod.lift t (-l)) := by
    refine Preadditive.mono_of_cancel_zero _ fun x hx => ?_
    have h2 := hx =≫ biprod.snd
    rw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, zero_comp, neg_eq_zero] at h2
    exact zero_of_comp_mono l h2
  have he : Epi (biprod.desc r b) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro T x₄
    obtain ⟨T₁, π₁, _, y, hy⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π l ≫ cokernel.map l r t b sq.w.symm)
        (x₄ ≫ cokernel.π r)
    rw [hπ] at hy
    obtain ⟨T₂, π₂, _, z, hz⟩ := hr.exact_up_to_refinements (π₁ ≫ x₄ - y ≫ b) (by
      change (π₁ ≫ x₄ - y ≫ b) ≫ cokernel.π r = 0
      rw [Preadditive.sub_comp, Category.assoc, hy, Category.assoc, sub_self])
    refine ⟨T₂, π₂ ≫ π₁, inferInstance, biprod.lift z (π₂ ≫ y), ?_⟩
    change π₂ ≫ (π₁ ≫ x₄ - y ≫ b) = z ≫ r at hz
    rw [biprod.lift_desc, ← hz, Category.assoc, Preadditive.comp_sub, Category.assoc,
      sub_add_cancel]
  have hex : (ShortComplex.mk (biprod.lift t (-l)) (biprod.desc r b)
      sq.shortComplex.zero).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    change T ⟶ X₂ ⊞ X₃ at x
    change x ≫ biprod.desc r b = 0 at hx
    have hx' : (x ≫ biprod.fst) ≫ r + (x ≫ biprod.snd) ≫ b = 0 := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← hx]
      congr 1
      ext <;> simp only [biprod.inl_desc, biprod.inr_desc, Preadditive.comp_add,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        zero_comp, add_zero, zero_add]
    have hc : (x ≫ biprod.snd) ≫ cokernel.π l = 0 := by
      rw [← cancel_mono (cokernel.map l r t b sq.w.symm), Category.assoc, hπ, zero_comp,
        ← Category.assoc, eq_neg_of_add_eq_zero_right hx', Preadditive.neg_comp,
        Category.assoc, cokernel.condition, comp_zero, neg_zero]
    obtain ⟨T', π, _, x₁, h₁⟩ := hl.exact_up_to_refinements _ hc
    change π ≫ x ≫ biprod.snd = x₁ ≫ l at h₁
    refine ⟨T', π, inferInstance, -x₁, ?_⟩
    change π ≫ x = (-x₁) ≫ biprod.lift t (-l)
    have e1 := eq_neg_of_add_eq_zero_left hx'
    simp only [Category.assoc] at e1
    ext
    · rw [← cancel_mono r]
      simp only [Category.assoc, biprod.lift_fst]
      rw [e1, sq.w, Preadditive.comp_neg, reassoc_of% h₁, Preadditive.neg_comp]
    · simp only [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, Preadditive.neg_comp,
        neg_neg]
      exact h₁
  exact { exact := hex, mono_f := hm, epi_g := he }

/-- A commutative square with `l`, `r` monomorphisms and an isomorphism on cokernels
`X₃ / X₁ ≅ X₄ / X₂` is a pushout square. -/
theorem isPushout_of_isIso_cokernelMap (sq : CommSq t l r b) [Mono l] [Mono r]
    [IsIso (cokernel.map l r t b sq.w.symm)] : IsPushout t l r b := by
  have h := shortExact_of_isIso_cokernelMap sq
  have := h.epi_g
  exact ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm h.exact.gIsCokernel⟩⟩

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `ℕ`-graded chain complexes, the map
`H_0(X₂) → H_0(X₃)` is an epimorphism: the homology sequence ends with `H_0(X₃) → 0`. -/
theorem epi_homologyMap_zero {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact) :
    Epi (HomologicalComplex.homologyMap S.g 0) := by
  have := hS.epi_g
  have hι (K : ChainComplex C ℕ) : IsIso (K.homologyι 0) :=
    ShortComplex.isIso_homologyι (K.sc 0) (K.shape _ _ fun h => Nat.succ_ne_zero _ h)
  have e : HomologicalComplex.homologyMap S.g 0 =
      S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0 ≫ inv (S.X₃.homologyι 0) := by
    rw [← Category.assoc, ← HomologicalComplex.homologyι_naturality, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end Abelian

section Chains

open SingularExcision

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{u} C] (M : C)
  (X : TopCat.{u}) (A B : Set X)

/-- The square of chain complexes `C(A ∩ B) → C(A)`, `C(A ∩ B) → C(B)`, `C(A) → C(A+B)`,
`C(B) → C(A+B)` commutes. Here `A+B` denotes the small simplices of the cover `{A, B}`. -/
theorem chainsSquare : CommSq (chainsInter M X A B) (chainsIncl M (TopCat.of B) (interIn X A B))
    (chainsInl M X A B) (chainsInr M X A B) :=
  ⟨(chainsInter_comp_chainsInl M X A B).symm⟩

/-- The square `C(A ∩ B) → C(A), C(B) → C(A+B)` of singular chains is a pushout of chain
complexes. No covering hypothesis is needed: `C(A+B)` only has simplices in `A` or in `B`. -/
theorem isPushout_chainsSquare : IsPushout (chainsInter M X A B)
    (chainsIncl M (TopCat.of B) (interIn X A B)) (chainsInl M X A B) (chainsInr M X A B) := by
  have := mono_chainsIncl M (TopCat.of B) (interIn X A B)
  have := mono_chainsInl M X A B
  have : IsIso (cokernel.map _ _ _ _ (chainsSquare M X A B).w.symm) :=
    isIso_relToSmallRel M X A B
  exact isPushout_of_isIso_cokernelMap (chainsSquare M X A B)

/-- The Mayer–Vietoris sequence of chain complexes
`0 → C(A ∩ B) → C(A) ⊞ C(B) → C(A+B) → 0` is short exact. Its maps are `(i, -j)` and the sum of
the two inclusions. -/
theorem mvShortExact : (chainsSquare M X A B).shortComplex.ShortExact := by
  have := mono_chainsIncl M (TopCat.of B) (interIn X A B)
  have := mono_chainsInl M X A B
  have : IsIso (cokernel.map _ _ _ _ (chainsSquare M X A B).w.symm) :=
    isIso_relToSmallRel M X A B
  exact shortExact_of_isIso_cokernelMap (chainsSquare M X A B)

/-- The composite `C(A) ⊞ C(B) → C(A+B) → C(X)` is the sum of the two inclusions of chains. -/
theorem desc_comp_smallChainsι :
    biprod.desc (chainsInl M X A B) (chainsInr M X A B) ≫ smallChainsι M X A B =
      biprod.fst ≫ chainsIncl M X A + biprod.snd ≫ chainsIncl M X B := by
  rw [biprod.desc_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
    chainsInl_comp_smallChainsι, chainsInr_comp_smallChainsι]

end Chains

section Homology

open SingularExcision HomologicalComplex

variable (R : Type u) [CommRing R]

/-- The functor `H_k(-; R)`: singular homology with coefficients `R` on `TopCat.{u}`. -/
abbrev FR (k : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  (singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)

/-- `H_k(X; R)`, singular homology of the space `X` with coefficients `R`. -/
abbrev H (k : ℕ) (X : Type u) [TopologicalSpace X] : ModuleCat.{u} R := (FR R k).obj (TopCat.of X)

/-- Over `ℚ` in universe `0`, `H ℚ k X` is `EulerCharModels.HR k X`. The bridge
`EulerCharModels.finrank_HQ_eq_finrank_HR` then gives the ranks that `eulerChar` reads. -/
theorem H_rat (k : ℕ) (X : Type) [TopologicalSpace X] : H ℚ k X = EulerCharModels.HR k X := rfl

variable {X : Type u} [TopologicalSpace X]

/-- The map `H_k(S; R) → H_k(X; R)` induced by the inclusion of a subspace `S ⊆ X`. -/
abbrev toSpace (k : ℕ) (S : Set X) : H R k S ⟶ H R k X :=
  (FR R k).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- The map `H_k(S; R) → H_k(T; R)` induced by an inclusion `S ⊆ T` of subsets of `X`. -/
abbrev inclH (k : ℕ) {S T : Set X} (h : S ⊆ T) : H R k S ⟶ H R k T :=
  (FR R k).map (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)

/-- On maps, `H_k(-; R)` is the homology of the induced map of singular chain complexes. -/
theorem FR_map_eq {Y Z : TopCat.{u}} (f : Y ⟶ Z) (k : ℕ) : (FR R k).map f =
    homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)) k := rfl

variable (A B : Set X)

/-- `A ∩ B` as a subspace of `B` is homeomorphic to `A ∩ B` as a subspace of `X`. The first
form is `interIn`, the one used by excision. -/
def interHomeo : interIn (TopCat.of X) A B ≃ₜ ↥(A ∩ B) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The homeomorphism `interHomeo` followed by `A ∩ B ⊆ A` is the map `interIn ⊆ A` that
`chainsInter` reads. -/
theorem interHomeo_comp_left : (TopCat.isoOfHomeo (interHomeo A B)).hom ≫
    TopCat.ofHom ⟨Set.inclusion (Set.inter_subset_left (s := A) (t := B)),
      continuous_inclusion Set.inter_subset_left⟩ =
    TopCat.ofHom ⟨fun x : interIn (TopCat.of X) A B => (⟨x.1.1, x.2⟩ : A),
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ := rfl

/-- The homeomorphism `interHomeo` followed by `A ∩ B ⊆ B` is the inclusion `interIn ⊆ B`. -/
theorem interHomeo_comp_right : (TopCat.isoOfHomeo (interHomeo A B)).hom ≫
    TopCat.ofHom ⟨Set.inclusion (Set.inter_subset_right (s := A) (t := B)),
      continuous_inclusion Set.inter_subset_right⟩ =
    subspaceι (interIn (TopCat.of X) A B) := rfl

/-- The chain-level Mayer–Vietoris square of `{A, B}` with coefficients `R`. -/
abbrev mvSq := chainsSquare (ModuleCat.of R R) (TopCat.of X) A B

/-- The sequence `0 → C(A ∩ B) → C(A) ⊞ C(B) → C(A+B) → 0` with coefficients `R` is short
exact. -/
theorem mvSq_shortExact : (mvSq R A B).shortComplex.ShortExact :=
  mvShortExact (ModuleCat.of R R) (TopCat.of X) A B

/-- The homology of the first term of the chain-level sequence is `H_k(A ∩ B; R)`. -/
def isoInter (k : ℕ) : (mvSq R A B).shortComplex.X₁.homology k ≅ H R k ↥(A ∩ B) :=
  (FR R k).mapIso (TopCat.isoOfHomeo (interHomeo A B))

/-- For chain complexes `K`, `L` of `R`-modules, `H_k(K ⊞ L) ≅ H_k(K) × H_k(L)`. -/
def homologyBiprodIso (K L : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    (K ⊞ L).homology k ≅ ModuleCat.of R (K.homology k × L.homology k) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k)
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k).mapBiprod K L ≪≫
    ModuleCat.biprodIsoProd _ _

/-- The first component of `homologyBiprodIso` is the homology of `biprod.fst`. -/
theorem homologyBiprodIso_hom_fst (K L : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    (homologyBiprodIso R K L k).hom ≫ ModuleCat.ofHom (LinearMap.fst R _ _) =
      homologyMap biprod.fst k := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k)
  show (((homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k).mapBiprod K L).hom ≫
    (ModuleCat.biprodIsoProd _ _).hom) ≫ ModuleCat.ofHom (LinearMap.fst R _ _) = _
  rw [Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc,
    Functor.mapBiprod_hom, biprod.lift_fst]
  rfl

/-- The second component of `homologyBiprodIso` is the homology of `biprod.snd`. -/
theorem homologyBiprodIso_hom_snd (K L : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    (homologyBiprodIso R K L k).hom ≫ ModuleCat.ofHom (LinearMap.snd R _ _) =
      homologyMap biprod.snd k := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k)
  show (((homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k).mapBiprod K L).hom ≫
    (ModuleCat.biprodIsoProd _ _).hom) ≫ ModuleCat.ofHom (LinearMap.snd R _ _) = _
  rw [Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc,
    Functor.mapBiprod_hom, biprod.lift_snd]
  rfl

/-- The homology of the middle term `C(A) ⊞ C(B)` is `H_k(A; R) × H_k(B; R)`. -/
def isoMid (k : ℕ) :
    (mvSq R A B).shortComplex.X₂.homology k ≅ ModuleCat.of R (H R k A × H R k B) :=
  homologyBiprodIso R _ _ k

/-- If the interiors of `A` and `B` cover `X`, so do the interiors of the family `![A, B]` used
by small chains. -/
theorem iUnion_interior (h : interior A ∪ interior B = Set.univ) :
    ⋃ j, interior (![A, B] j) = Set.univ :=
  iUnion_interior_pair (TopCat.of X) A B h

/-- Open sets `A`, `B` with `A ∪ B = X` have interiors covering `X`. -/
theorem interior_union_of_isOpen {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (h : A ∪ B = Set.univ) : interior A ∪ interior B = Set.univ := by
  rw [hA.interior_eq, hB.interior_eq, h]

/-- When the interiors of `A` and `B` cover `X`, the homology of the small chains `C(A+B)` is
`H_k(X; R)`, through the inclusion of small chains. -/
def isoSmall (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    (mvSq R A B).shortComplex.X₃.homology k ≅ H R k X := by
  have : QuasiIso (smallChainsι (ModuleCat.of R R) (TopCat.of X) A B) :=
    SmallChains.quasiIso_smallChainComplexι R (TopCat.of X) ![A, B] (iUnion_interior A B h)
  let e := asIso (homologyMap (smallChainsι (ModuleCat.of R R) (TopCat.of X) A B) k)
  exact e

/-- `isoSmall` is the homology of the inclusion of small chains. -/
theorem isoSmall_hom (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    (isoSmall R A B h k).hom =
      homologyMap (smallChainsι (ModuleCat.of R R) (TopCat.of X) A B) k := rfl

/-- `H_k(S) → H_k(X)` is the homology of the inclusion of chains `C(S) → C(X)`. -/
theorem toSpace_eq (k : ℕ) (S : Set X) :
    toSpace R k S = homologyMap (chainsIncl (ModuleCat.of R R) (TopCat.of X) S) k := rfl

/-- The map `H_k(A ∩ B) → H_k(A) × H_k(B)`, `x ↦ (i x, -j x)`, of the Mayer–Vietoris
sequence. -/
def mvDiff (k : ℕ) : H R k ↥(A ∩ B) →ₗ[R] H R k A × H R k B :=
  (inclH R k Set.inter_subset_left).hom.prod (-(inclH R k Set.inter_subset_right).hom)

/-- The map `H_k(A) × H_k(B) → H_k(X)`, `(a, b) ↦ a + b`, of the Mayer–Vietoris sequence. -/
def mvSum (k : ℕ) : H R k A × H R k B →ₗ[R] H R k X :=
  (toSpace R k A).hom.coprod (toSpace R k B).hom

/-- On homology, `C(A ∩ B) → C(A) ⊞ C(B) → C(A)` is `H_k(A ∩ B) → H_k(A)`. -/
theorem homologyMap_f_fst (k : ℕ) :
    homologyMap (mvSq R A B).shortComplex.f k ≫ homologyMap biprod.fst k =
      (isoInter R A B k).hom ≫ inclH R k Set.inter_subset_left := by
  refine (homologyMap_comp _ _ k).symm.trans ?_
  refine (congrArg (fun φ => homologyMap φ k) (biprod.lift_fst _ _)).trans ?_
  exact (congrArg (FR R k).map (interHomeo_comp_left A B)).symm.trans ((FR R k).map_comp _ _)

/-- On homology, `C(A ∩ B) → C(A) ⊞ C(B) → C(B)` is minus `H_k(A ∩ B) → H_k(B)`. -/
theorem homologyMap_f_snd (k : ℕ) :
    homologyMap (mvSq R A B).shortComplex.f k ≫ homologyMap biprod.snd k =
      -((isoInter R A B k).hom ≫ inclH R k Set.inter_subset_right) := by
  refine (homologyMap_comp _ _ k).symm.trans ?_
  refine (congrArg (fun φ => homologyMap φ k) (biprod.lift_snd _ _)).trans ?_
  refine (homologyMap_neg _ k).trans ?_
  exact congrArg Neg.neg
    ((congrArg (FR R k).map (interHomeo_comp_right A B)).symm.trans ((FR R k).map_comp _ _))

/-- On homology, `C(A) ⊞ C(B) → C(A+B) → C(X)` is the sum of `H_k(A) → H_k(X)` and
`H_k(B) → H_k(X)`. -/
theorem homologyMap_g_isoSmall (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    homologyMap (mvSq R A B).shortComplex.g k ≫ (isoSmall R A B h k).hom =
      homologyMap biprod.fst k ≫ toSpace R k A + homologyMap biprod.snd k ≫ toSpace R k B := by
  refine (homologyMap_comp _ _ k).symm.trans ?_
  refine (congrArg (fun φ => homologyMap φ k)
    (desc_comp_smallChainsι _ (TopCat.of X) A B)).trans ?_
  refine (homologyMap_add _ _ k).trans ?_
  exact congrArg₂ (· + ·) (homologyMap_comp _ _ k) (homologyMap_comp _ _ k)

/-- Ladder square: under `isoInter` and `isoMid`, `mvDiff` is the homology of
`C(A ∩ B) → C(A) ⊞ C(B)`. -/
theorem mvDiff_comp (k : ℕ) :
    mvDiff R A B k ∘ₗ (isoInter R A B k).toLinearEquiv.toLinearMap =
      (isoMid R A B k).toLinearEquiv.toLinearMap ∘ₗ
        (homologyMap (mvSq R A B).shortComplex.f k).hom := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · have e := (congrArg (fun φ => homologyMap (mvSq R A B).shortComplex.f k ≫ φ)
      (homologyBiprodIso_hom_fst R _ _ k)).trans (homologyMap_f_fst R A B k)
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ x) e).symm
  · have e := (congrArg (fun φ => homologyMap (mvSq R A B).shortComplex.f k ≫ φ)
      (homologyBiprodIso_hom_snd R _ _ k)).trans (homologyMap_f_snd R A B k)
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ x) e).symm

/-- Ladder square: under `isoMid` and `isoSmall`, `mvSum` is the homology of
`C(A) ⊞ C(B) → C(A+B)`. -/
theorem mvSum_comp (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    mvSum R A B k ∘ₗ (isoMid R A B k).toLinearEquiv.toLinearMap =
      (isoSmall R A B h k).toLinearEquiv.toLinearMap ∘ₗ
        (homologyMap (mvSq R A B).shortComplex.g k).hom := by
  refine LinearMap.ext fun y => ?_
  have e1 := congrArg (fun φ => ModuleCat.Hom.hom φ y) (homologyBiprodIso_hom_fst R _ _ k)
  have e2 := congrArg (fun φ => ModuleCat.Hom.hom φ y) (homologyBiprodIso_hom_snd R _ _ k)
  have e3 := congrArg (fun φ => ModuleCat.Hom.hom φ y) (homologyMap_g_isoSmall R A B h k)
  refine Eq.trans ?_ e3.symm
  exact congrArg₂ (fun a b => (toSpace R k A).hom a + (toSpace R k B).hom b) e1 e2

/-- The Mayer–Vietoris connecting map `δ : H_{k+1}(X; R) → H_k(A ∩ B; R)`. It is the connecting
map of `0 → C(A ∩ B) → C(A) ⊞ C(B) → C(A+B) → 0`, read through `isoSmall` and `isoInter`. -/
def mvδ (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    H R (k + 1) X →ₗ[R] H R k ↥(A ∩ B) :=
  ((isoSmall R A B h (k + 1)).inv ≫ (mvSq_shortExact R A B).δ (k + 1) k rfl ≫
    (isoInter R A B k).hom).hom

/-- Ladder square: under `isoSmall` and `isoInter`, `mvδ` is the connecting map of the short
exact sequence of chain complexes. -/
theorem mvδ_comp (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    mvδ R A B h k ∘ₗ (isoSmall R A B h (k + 1)).toLinearEquiv.toLinearMap =
      (isoInter R A B k).toLinearEquiv.toLinearMap ∘ₗ
        ((mvSq_shortExact R A B).δ (k + 1) k rfl).hom := by
  refine LinearMap.ext fun x => ?_
  exact congrArg (fun φ => ModuleCat.Hom.hom φ x)
    (Iso.hom_inv_id_assoc (isoSmall R A B h (k + 1))
      ((mvSq_shortExact R A B).δ (k + 1) k rfl ≫ (isoInter R A B k).hom))

/-- Exactness at `H_k(A) × H_k(B)`. If the interiors of `A` and `B` cover `X`, then
`H_k(A ∩ B) → H_k(A) × H_k(B) → H_k(X)`, with maps `(i, -j)` and `a + b`, is exact. -/
theorem mv_exact_mid (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    Function.Exact (mvDiff R A B k) (mvSum R A B k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((mvSq_shortExact R A B).homology_exact₂ k)
  exact (Function.Exact.iff_of_ladder_linearEquiv (mvDiff_comp R A B k)
    (mvSum_comp R A B h k)).2 hE

/-- Exactness at `H_{k+1}(X)`. If the interiors of `A` and `B` cover `X`, then
`H_{k+1}(A) × H_{k+1}(B) → H_{k+1}(X) →δ H_k(A ∩ B)` is exact. -/
theorem mv_exact_space (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    Function.Exact (mvSum R A B (k + 1)) (mvδ R A B h k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((mvSq_shortExact R A B).homology_exact₃ (k + 1) k rfl)
  exact (Function.Exact.iff_of_ladder_linearEquiv (mvSum_comp R A B h (k + 1))
    (mvδ_comp R A B h k)).2 hE

/-- Exactness at `H_k(A ∩ B)`. If the interiors of `A` and `B` cover `X`, then
`H_{k+1}(X) →δ H_k(A ∩ B) → H_k(A) × H_k(B)` is exact. -/
theorem mv_exact_inter (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    Function.Exact (mvδ R A B h k) (mvDiff R A B k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((mvSq_shortExact R A B).homology_exact₁ (k + 1) k rfl)
  exact (Function.Exact.iff_of_ladder_linearEquiv (mvδ_comp R A B h k)
    (mvDiff_comp R A B k)).2 hE

/-- The end of the sequence. If the interiors of `A` and `B` cover `X`, then
`H_0(A) × H_0(B) → H_0(X)` is surjective. -/
theorem mvSum_zero_surjective (h : interior A ∪ interior B = Set.univ) :
    Function.Surjective (mvSum R A B 0) := by
  have h1 : Function.Surjective (homologyMap (mvSq R A B).shortComplex.g 0).hom :=
    (ModuleCat.epi_iff_surjective _).1 (epi_homologyMap_zero (mvSq_shortExact R A B))
  intro z
  obtain ⟨y, hy⟩ := h1 ((isoSmall R A B h 0).toLinearEquiv.symm z)
  refine ⟨(isoMid R A B 0).toLinearEquiv y, ?_⟩
  refine (LinearMap.congr_fun (mvSum_comp R A B h 0) y).trans ?_
  change (isoSmall R A B h 0).toLinearEquiv _ = z
  rw [hy, LinearEquiv.apply_symm_apply]

/-- Test of the sequence: if the interiors of `A` and `B` cover `X` and
`H_k(A ∩ B) → H_k(A) × H_k(B)` is injective, then `H_{k+1}(A) × H_{k+1}(B) → H_{k+1}(X)` is
surjective. That is, `H_{k+1}(X)` is spanned by the images of `H_{k+1}(A)` and `H_{k+1}(B)`. -/
theorem mvSum_surjective_of_injective (h : interior A ∪ interior B = Set.univ) (k : ℕ)
    (hinj : Function.Injective (mvDiff R A B k)) :
    Function.Surjective (mvSum R A B (k + 1)) := by
  intro z
  have hδ : mvδ R A B h k z = 0 :=
    hinj (((mv_exact_inter R A B h k) (mvδ R A B h k z)).2 ⟨z, rfl⟩ |>.trans (map_zero _).symm)
  exact (mv_exact_space R A B h k z).1 hδ

/-- Test on a disjoint cover: if the interiors of `A` and `B` cover `X` and `A ∩ B = ∅`, then
`H_{k+2}(A) × H_{k+2}(B) → H_{k+2}(X)` is surjective, because `H_{k+1}(∅) = 0`. -/
theorem mvSum_surjective_of_disjoint (h : interior A ∪ interior B = Set.univ)
    (hd : A ∩ B = ∅) (k : ℕ) : Function.Surjective (mvSum R A B (k + 2)) := by
  have : IsEmpty ↥(A ∩ B) := by
    rw [hd]
    infer_instance
  have : TotallyDisconnectedSpace ↥(A ∩ B) :=
    ⟨fun s _ _ => Set.subsingleton_of_subsingleton⟩
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) (k + 1)
    (ModuleCat.of R R) (TopCat.of ↥(A ∩ B)) (Nat.succ_ne_zero k)
  have := ModuleCat.isZero_iff_subsingleton.1 hz
  exact mvSum_surjective_of_injective R A B h (k + 1) (Function.injective_of_subsingleton _)

end Homology

end MayerVietorisExact
