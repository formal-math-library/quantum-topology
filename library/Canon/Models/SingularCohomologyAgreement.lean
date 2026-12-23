import Canon.Models.SingularCohomologyAdditive
import Canon.AlgebraicTopology.SingularHomology.Cohomology

/-!
# Two descriptions of relative singular cohomology agree

The singular cohomology of a pair can be defined in two ways. The first uses functions on singular
simplices that vanish on the simplices of the subspace, with a signed coboundary. The second
dualises the complex of relative chains. A linear form is determined by its values on the classes
of simplices, and this correspondence is bijective in each degree and respects the coboundaries up
to sign. This identifies the two cohomologies, naturally in the pair.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial
open Opposite TopPair SingularExcision

namespace SingularCohomology

variable (R : Type u) [CommRing R]
  (M : Type u) [AddCommGroup M] [Module R M]
  (X : TopCat.{u}) (A : Set X)

/-- The singular chain complex of the pair `(X, A)`. -/
abbrev relChain :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (chainFunctor R).obj <| TopPair.ofSubset A

/-- The complex of linear forms on the chains of `(X, A)` with values in `M`. -/
abbrev relComplex :
    HomologicalComplex (ModuleCat.{u} R) (ComplexShape.symm (ComplexShape.down ℕ)) :=
  (cochainFunctor R (ModuleCat.of R M)).obj <| op <| TopPair.ofSubset A

/-- The projection from the chains of `X` onto the chains of the pair. -/
def proj :
    (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R) ⟶
      relChain R X A :=
  relπ R <| TopPair.ofSubset A

/-- The projection onto relative chains is an epimorphism. -/
instance : Epi (proj R X A) where
  left_cancellation _ _ w := coequalizer.hom_ext w

/-- The class of a single simplex among relative chains. -/
def gen (k : ℕ) (s : (TopCat.toSSet.obj X) _⦋k⦌) :
    ModuleCat.of R R ⟶ (relChain R X A).X k :=
  (TopCat.toSSet.obj X).ιChainComplex s ≫
    (proj R X A).f k

/-- Degree by degree, chains coming from `A` project to zero. -/
private theorem incl_proj_f (k : ℕ) : (chainsIncl (ModuleCat.of R R) X A).f k ≫
    (proj R X A).f k = 0 := by
  refine (HomologicalComplex.comp_f _ _ k).symm.trans ?_
  exact congrArg (fun φ => HomologicalComplex.Hom.f φ k) (map_relπ R (TopPair.ofSubset A))

/-- A simplex whose image lies in `A` has zero class among relative chains. -/
private theorem gen_eq_zero {k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋k⦌) (hs : Set.range (X.toSSetObjEquiv _ s) ⊆ A) :
    gen R X A k s = 0 := by
  obtain ⟨t, ht⟩ := exists_simplex_of_range_subset A s hs
  subst ht
  unfold gen
  rw [← SSet.ι_chainComplexMap_f_assoc, incl_proj_f, comp_zero]

/-- The boundary of the class of a simplex is the alternating sum of the classes of its faces. -/
private theorem gen_d (k : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    gen R X A (k + 1) s ≫ (relChain R X A).d (k + 1) k = ∑ j : Fin (k + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • gen R X A k ((TopCat.toSSet.obj X).δ j s) := by
  simp only [gen, Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    SSet.ιChainComplex_d_assoc, (proj R X A).comm (k + 1) k]

/-! ### Values of linear forms on simplices -/

/-- Evaluation of a linear form on relative chains at the classes of simplices. -/
private def evalForm (k : ℕ) :
    ((relChain R X A).X k ⟶ ModuleCat.of R M) →ₗ[R] ((TopCat.toSSet.obj X) _⦋k⦌ → M) where
  toFun φ s := (gen R X A k s ≫ φ).hom 1
  map_add' φ ψ := funext fun s =>
    (congrArg (fun g => g.hom 1) (Preadditive.comp_add _ _ _ (gen R X A k s) φ ψ) :)
  map_smul' a φ := funext fun s =>
    (congrArg (fun g => g.hom 1) (Linear.comp_smul _ _ _ (gen R X A k s) a φ) :)

/-- The function on simplices that a cochain of the dual complex defines. -/
def ev (k : ℕ) :
    (relComplex R M X A).X k →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋k⦌ → M) :=
  evalForm R M X A k

/-- A linear form on relative chains is determined by its values on simplices. -/
private theorem evalForm_injective (k : ℕ) :
    Function.Injective (evalForm R M X A k) := by
  intro φ ψ e
  have hepi : Epi ((proj R X A).f k) := by infer_instance
  apply (cancel_epi ((proj R X A).f k)).1
  refine SSet.chainComplex_hom_ext fun s => ?_
  rw [← Category.assoc _ _ φ, ← Category.assoc _ _ ψ]
  exact ModuleCat.hom_ext (LinearMap.ext_ring (congrFun e s))

/-- The functions given by linear forms on relative chains are exactly those that vanish on the
simplices of `A`. -/
private theorem range_evalForm (k : ℕ) : LinearMap.range (evalForm R M X A k) =
    relativeSingularCochains R M X {A} k := by
  ext w
  simp only [relativeSingularCochains, Submodule.mem_iInf, Set.mem_singleton_iff, exists_eq_left,
    LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨φ, rfl⟩ s hs
    change (gen R X A k s ≫ φ).hom 1 = 0
    rw [gen_eq_zero R X A s hs, zero_comp]
    rfl
  · -- The linear extension of `w` to all chains factors through the quotient by chains of `A`.
    let L : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R M :=
      Cofan.IsColimit.desc
        ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) k)
        fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (w s))
    have hL (s) : (TopCat.toSSet.obj X).ιChainComplex s ≫ L =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R M (w s)) := Cofan.IsColimit.fac _ _ s
    have hL0 : (chainsIncl (ModuleCat.of R R) X A).f k ≫ L = 0 :=
      SSet.chainComplex_hom_ext fun t => by
        rw [comp_zero, SSet.ι_chainComplexMap_f_assoc, hL, hw _ (range_simplex_subset A t)]
        ext
        simp
    have hmono := mono_chainsIncl (ModuleCat.of R R) X A
    have hcok := shortExact_cokernel (chainsIncl (ModuleCat.of R R) X A)
    have hE : (ShortComplex.mk _ _ (incl_proj_f R X A k)).ShortExact :=
      hcok.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) k)
    have hepi := hE.epi_g
    have hfac : (proj R X A).f k ≫ hE.exact.desc L hL0 = L := hE.exact.g_desc L hL0
    refine ⟨hE.exact.desc L hL0, funext fun s => ?_⟩
    change ((TopCat.toSSet.obj X).ιChainComplex s ≫ (proj R X A).f k ≫
      hE.exact.desc L hL0).hom 1 = w s
    rw [hfac, hL]
    simp

/-- Evaluating a form and then taking the coboundary is the same, up to the sign `(-1) ^ k`, as
evaluating the form precomposed with the boundary. -/
private theorem coboundary_evalForm (k : ℕ)
    (α : (relChain R X A).X k ⟶ ModuleCat.of R M) :
    singularCochainCoboundary R M X k (evalForm R M X A k α) = (-1 : ℤ) ^ k •
      evalForm R M X A (k + 1) ((relChain R X A).d (k + 1) k ≫ α) := by
  have expand (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
      evalForm R M X A (k + 1) ((relChain R X A).d (k + 1) k ≫ α) s = ∑ j : Fin (k + 2),
        ((-1 : ℤ) ^ (j : ℕ)) • evalForm R M X A k α ((TopCat.toSSet.obj X).δ j s) := by
    change (gen R X A (k + 1) s ≫ (relChain R X A).d (k + 1) k ≫ α).hom 1 = _
    simp only [gen_d, ← Category.assoc, Preadditive.zsmul_comp, Preadditive.sum_comp,
      LinearMap.sum_apply, ModuleCat.hom_sum]
    rfl
  funext s
  rw [Pi.smul_apply, expand s]
  simp only [singularCochainCoboundary, Finset.sum_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.funLeft_apply]
  rfl

/-- Multiplying by a power of `-1` does not change whether an element is zero. -/
theorem neg_one_pow_smul_eq_zero_iff {G : Type*} [AddCommGroup G] (m : ℕ) (g : G) :
    (-1 : ℤ) ^ m • g = 0 ↔ g = 0 := by
  rcases neg_one_pow_eq_or ℤ m with h | h
  · simp [h]
  · simp [h]

/-- Cochains of the dual complex define functions that vanish on the simplices of `A`. -/
theorem ev_mem (k : ℕ) (a : (relComplex R M X A).X k) :
    ev R M X A k a ∈ relativeSingularCochains R M X {A} k := by
  rw [← range_evalForm R M X A k]
  exact ⟨a, rfl⟩

/-- Every function that vanishes on the simplices of `A` is defined by a cochain. -/
private theorem exists_ev_eq (k : ℕ)
    (w : (TopCat.toSSet.obj X) _⦋k⦌ → M)
    (hw : w ∈ relativeSingularCochains R M X {A} k) : ∃ a, ev R M X A k a = w := by
  rw [← range_evalForm R M X A k] at hw
  exact hw

/-- Distinct cochains define distinct functions. -/
private theorem ev_injective (k : ℕ) :
    Function.Injective (ev R M X A k) :=
  evalForm_injective R M X A k

/-- Up to the sign `(-1) ^ k`, the coboundary of functions matches the differential of the dual
complex. -/
private theorem coboundary_ev (k : ℕ)
    (a : (relComplex R M X A).X k) :
    singularCochainCoboundary R M X k (ev R M X A k a) = (-1 : ℤ) ^ k •
      ev R M X A (k + 1) (((relComplex R M X A).d k (k + 1)).hom a) :=
  coboundary_evalForm R M X A k a

/-! ### Passing to cohomology -/

/-- Cocycles of the dual complex define relative cocycles. -/
theorem ev_iCycles_mem (k : ℕ)
    (c : (relComplex R M X A).cycles k) :
    ev R M X A k (((relComplex R M X A).iCycles k).hom c) ∈ relativeSingularCocycles R M X {A} k := by
  have hc := comp_eq_apply ((relComplex R M X A).iCycles_d k (k + 1)) c
  refine ⟨ev_mem R M X A k _, ?_⟩
  refine LinearMap.mem_ker.2 ?_
  rw [coboundary_ev, hc]
  refine (neg_one_pow_smul_eq_zero_iff k _).2 ?_
  exact map_zero _

/-- The map taking a cocycle of the dual complex to the relative class of its function. -/
def cyclesToRel (k : ℕ) :
    (relComplex R M X A).cycles k →ₗ[R]
      relativeSingularCohomology R M X {A} k :=
  (Submodule.mkQ _).comp <|
    LinearMap.codRestrict (relativeSingularCocycles R M X {A} k)
      ((ev R M X A k).comp ((relComplex R M X A).iCycles k).hom)
      (ev_iCycles_mem R M X A k)

/-- The value of `cyclesToRel` at a cocycle is the class of the function it defines. -/
theorem cyclesToRel_apply (k : ℕ)
    (c : (relComplex R M X A).cycles k) :
    cyclesToRel R M X A k c =
      Submodule.Quotient.mk (⟨ev R M X A k (((relComplex R M X A).iCycles k).hom c),
        ev_iCycles_mem R M X A k c⟩ : relativeSingularCocycles R M X {A} k) :=
  rfl

/-- Coboundaries of the dual complex define relative coboundaries. -/
private theorem ev_d_mem (j k : ℕ) (b : (relComplex R M X A).X j) :
    ev R M X A k (((relComplex R M X A).d j k).hom b) ∈ relativeSingularCoboundaries R M X {A} k := by
  by_cases hjk : (ComplexShape.down ℕ).symm.Rel j k
  · obtain rfl : j + 1 = k := hjk
    refine ⟨(-1 : ℤ) ^ j • ev R M X A j b,
      zsmul_mem (ev_mem R M X A j b) _, ?_⟩
    rcases neg_one_pow_eq_or ℤ j with h | h
    · simp [coboundary_ev, h]
    · simp [coboundary_ev, h]
  · rw [(relComplex R M X A).shape j k hjk]
    simp

/-- The map that `cyclesToRel` induces on the cohomology of the dual complex. -/
private def agreeHom (k : ℕ) :
    (relComplex R M X A).homology k ⟶
      ModuleCat.of R (relativeSingularCohomology R M X {A} k) :=
  ((relComplex R M X A).sc k).descHomology
    (ModuleCat.ofHom (cyclesToRel R M X A k)) <| by
      ext b
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change ev R M X A k
        (((relComplex R M X A).iCycles k).hom (((relComplex R M X A).toCycles _ k).hom b)) ∈
          relativeSingularCoboundaries R M X {A} k
      rw [comp_eq_apply ((relComplex R M X A).toCycles_i _ k) b]
      exact ev_d_mem R M X A _ k b

/-- The value of `agreeHom` at the class of a cocycle is given by `cyclesToRel`. -/
private theorem agreeHom_homologyπ (k : ℕ)
    (c : (relComplex R M X A).cycles k) :
    (agreeHom R M X A k).hom
      (((relComplex R M X A).homologyπ k).hom c) = cyclesToRel R M X A k c :=
  comp_eq_apply
    (((relComplex R M X A).sc k).π_descHomology _ _) c

/-- A cocycle whose function is a relative coboundary has trivial cohomology class. -/
private theorem homologyπ_eq_zero (k : ℕ)
    (c : (relComplex R M X A).cycles k)
    (hc : ev R M X A k (((relComplex R M X A).iCycles k).hom c) ∈
      relativeSingularCoboundaries R M X {A} k) : ((relComplex R M X A).homologyπ k).hom c = 0 := by
  have hinj : Function.Injective ((relComplex R M X A).iCycles k).hom :=
    (ModuleCat.mono_iff_injective ((relComplex R M X A).iCycles k)).1 inferInstance
  cases k with
  | zero =>
    have hc0 : c = 0 :=
      hinj ((ev_injective R M X A 0 (((Submodule.mem_bot R).1 hc).trans (map_zero _).symm)).trans
        (map_zero _).symm)
    rw [hc0, map_zero]
  | succ j =>
    obtain ⟨w, hw, hwc⟩ := hc
    obtain ⟨a, rfl⟩ := exists_ev_eq R M X A j w hw
    rw [coboundary_ev] at hwc
    have ha : ((relComplex R M X A).toCycles j (j + 1)).hom ((-1 : ℤ) ^ j • a) = c := by
      apply hinj
      apply ev_injective R M X A (j + 1)
      rw [comp_eq_apply ((relComplex R M X A).toCycles_i j (j + 1)), map_zsmul, map_zsmul, hwc]
    have hzero := (relComplex R M X A).toCycles_comp_homologyπ j (j + 1)
    rw [← ha]
    exact comp_eq_apply hzero _

/-- Cocycles of the dual complex represent all relative cohomology classes of functions. -/
private theorem surjective_cyclesToRel (k : ℕ) : Function.Surjective
    (cyclesToRel R M X A k) := by
  intro q
  obtain ⟨⟨w, hwA, hwδ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, rfl⟩ := exists_ev_eq R M X A k w hwA
  rw [singularCocycles, SetLike.mem_coe, LinearMap.mem_ker] at hwδ
  rw [coboundary_ev, neg_one_pow_smul_eq_zero_iff] at hwδ
  have hrel : (ComplexShape.down ℕ).symm.Rel k (k + 1) := rfl
  have hnext : (ComplexShape.down ℕ).symm.next k = k + 1 :=
    (ComplexShape.down ℕ).symm.next_eq' hrel
  obtain ⟨c, hca⟩ := exists_cycle (relComplex R M X A) k a
    (by rw [hnext]; exact ev_injective R M X A (k + 1) (hwδ.trans (map_zero _).symm))
  exact ⟨c, congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (ev R M X A k) hca))⟩

/-- The map `agreeHom` is a bijection. -/
private theorem bijective_agreeHom (k : ℕ) :
    Function.Bijective (agreeHom R M X A k).hom := by
  constructor
  · have hsurj : Function.Surjective ((relComplex R M X A).homologyπ k).hom :=
      (ModuleCat.epi_iff_surjective ((relComplex R M X A).homologyπ k)).1 inferInstance
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    rw [agreeHom_homologyπ, cyclesToRel_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact homologyπ_eq_zero R M X A k c hx
  · intro q
    obtain ⟨c, rfl⟩ := surjective_cyclesToRel R M X A k q
    exact ⟨((relComplex R M X A).homologyπ k).hom c, agreeHom_homologyπ R M X A k c⟩

/-- The cohomology of the dual of relative chains is isomorphic to the relative cohomology defined
by functions on simplices. -/
def agree (k : ℕ) : (relComplex R M X A).homology k ≃ₗ[R]
    relativeSingularCohomology R M X {A} k :=
  LinearEquiv.ofBijective
    (agreeHom R M X A k).hom
    (bijective_agreeHom R M X A k)

/-- The value of `agree` at the class of a cocycle is given by `cyclesToRel`. -/
theorem agree_homologyπ (k : ℕ)
    (c : (relComplex R M X A).cycles k) :
    agree R M X A k (((relComplex R M X A).homologyπ k).hom c) =
      cyclesToRel R M X A k c :=
  agreeHom_homologyπ R M X A k c

/-- The isomorphism `agree`, stated for the integer-graded cohomology of pairs in a degree that is
a natural number. -/
def agreeCohomology (m : ℕ) :
    (cohomology R (ModuleCat.of R M) (Int.ofNat m)).obj
      (op (TopPair.ofSubset A)) ≃+ relativeSingularCohomology R M X {A} m :=
  (agree R M X A m).toAddEquiv

/-! ### Compatibility with maps of pairs -/

section Naturality

variable {X A}
variable {Y : TopCat.{u}} {B : Set Y}
variable (f : X ⟶ Y) (hf : Set.MapsTo f A B)

/-- A continuous map sending `A` into `B`, viewed as a map of pairs `(X, A) ⟶ (Y, B)`. -/
def pairMap :
    TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom f
    (TopCat.ofHom ⟨fun a => ⟨f a.1, hf a.2⟩,
      Continuous.subtype_mk (f.hom.continuous.comp continuous_subtype_val) _⟩)
    (by ext; rfl)

/-- The pullback of cochains along a map of pairs, as a morphism of dual complexes. -/
abbrev relComplexMap :
    relComplex R M Y B ⟶
      relComplex R M X A :=
  (cochainFunctor R (ModuleCat.of R M)).map
    (pairMap f hf).op

/-- The function of a pulled back cochain is obtained by composing with the map on simplices. -/
private theorem ev_relComplexMap (k : ℕ)
    (b : (relComplex R M Y B).X k) :
    ev R M X A k
        (((relComplexMap R M f hf).f k).hom b) = LinearMap.funLeft R M
      ((TopCat.toSSet.map f).app (op ⦋k⦌))
      (ev R M Y B k b) := by
  have hsq : (proj R X A).f k ≫ ((chainFunctor R).map (pairMap f hf)).f k =
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (ModuleCat.of R R)).f k ≫ (proj R Y B).f k :=
    (HomologicalComplex.congr_hom (relπ_map R (pairMap f hf)) k :)
  funext s
  have hgen : gen R X A k s ≫ ((chainFunctor R).map (pairMap f hf)).f k =
      gen R Y B k ((TopCat.toSSet.map f).app (op ⦋k⦌) s) := by
    rw [gen, Category.assoc, hsq, SSet.ι_chainComplexMap_f_assoc]
    rfl
  change (gen R X A k s ≫ ((chainFunctor R).map (pairMap f hf)).f k ≫
    (show (relChain R Y B).X k ⟶
      ModuleCat.of R M from b)).hom 1 = _
  rw [← Category.assoc, hgen]
  rfl

/-- The isomorphism `agree` is natural in the pair. -/
theorem agree_naturality (k : ℕ)
    (z : (relComplex R M Y B).homology k) :
    agree R M X A k
        ((HomologicalComplex.homologyMap
          (relComplexMap R M f hf) k).hom z) =
      relativeSingularCohomologyMap R M f hf k
        (agree R M Y B k z) := by
  have hπ : Function.Surjective ((relComplex R M Y B).homologyπ k).hom :=
    (ModuleCat.epi_iff_surjective ((relComplex R M Y B).homologyπ k)).1 inferInstance
  rcases hπ z with ⟨c, rfl⟩
  have hrep := congrArg (ev R M X A k)
    (square_apply (HomologicalComplex.cyclesMap_i (relComplexMap R M f hf) k) c)
  have hval := hrep.trans (ev_relComplexMap R M f hf k _)
  rw [square_apply (HomologicalComplex.homologyπ_naturality (relComplexMap R M f hf) k) c]
  rw [agree_homologyπ, cyclesToRel_apply, agree_homologyπ, cyclesToRel_apply]
  refine congrArg Submodule.Quotient.mk <| Subtype.ext ?_
  exact hval

end Naturality

end SingularCohomology
