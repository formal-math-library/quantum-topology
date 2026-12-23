import Canon.Lemmas.DerivedGeometry.SmoothCrystals.StableSubmodules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SupportedQuotients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.TransferHom

/-!
# The largest quotient with support in a closed subset of a chart

Let `N` be a half-twisted crystal in the heart on the stack of bundles, and `b` a chart of the gerbe
of square roots with a closed subset. If the module of `N` on `b` has a largest quotient supported
on the subset, this comes from a quotient of `N` as soon as the subset has the same inverse image
under both projections of the self-intersection of the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.eq_zero_of_forall_eq_top`: modules without quotients supported on
  a closed subset, and smooth maps.
* `SatakeTheory.CoarseFunctor.Joint.exists_quotient_of_le_radical`: crystals on a prestack.
* `SatakeTheory.MainEquivalence.exists_quotient_of_le_radical`: half-twisted crystals on the stack of
  bundles.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals PointModels
open ClassicalPrestack Limits Pretriangulated Triangulated
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

attribute [local instance] functionsModule

namespace DerivedCategory

/-- A map out of the cohomology module of an object and the inclusion of its kernel lift through an
equivalence with complexes. -/
theorem exists_lift_kernel {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜] {D : Type u} [Ring D]
    [HasDerivedCategory.{u} (ModuleCat.{u} D)] (T : 𝒜 ⥤ DerivedCategory (ModuleCat.{u} D))
    [T.IsEquivalence] {A : 𝒜} [(T.obj A).IsGE 0] [(T.obj A).IsLE 0] {K M : ModuleCat.{u} D}
    {r : (T ⋙ homologyFunctor _ 0).obj A ⟶ M} {u : K ⟶ (T ⋙ homologyFunctor _ 0).obj A}
    (hu : ∀ x, r.hom x = 0 ↔ ∃ y, u.hom y = x) :
    ∃ (W B : 𝒜) (_ : T.obj W ≅ (singleFunctor _ 0).obj M) (_ : T.obj B ≅ (singleFunctor _ 0).obj K)
      (f : A ⟶ W) (κ : B ⟶ A),
      (∀ x, ((T ⋙ homologyFunctor _ 0).map f).hom x = 0 ↔ r.hom x = 0) ∧
        ∀ x, ((T ⋙ homologyFunctor _ 0).map f).hom x = 0 →
          ∃ y, ((T ⋙ homologyFunctor _ 0).map κ).hom y = x := by
  obtain ⟨f, hf⟩ := exists_map_of_homology (L := T.obj A) r
  obtain ⟨W, j, f', hf'⟩ := T.exists_lift_map (homologyFunctor _ 0) f
  have h x : ((homologyFunctor _ 0).map (T.map f' ≫ j.hom)).hom x = 0 ↔ r.hom x = 0 := by
    rw [Functor.map_comp, ← hf, ← hf']
    exact _root_.map_eq_zero_iff _ ((homologyFunctor _ 0).mapIso j).toLinearEquiv.injective
  obtain ⟨κ, hκ, hκ'⟩ := exists_map_to_homology (L := T.obj A) u
  obtain ⟨B, i, κ', -, h'⟩ := T.exists_lift (homologyFunctor _ 0)
    (hκ' M (T.map f' ≫ j.hom) (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (h _).2 ((hu _).2 ⟨x, rfl⟩)))) fun x hx => hκ x ((hu x).1 ((h x).1 hx))
  exact ⟨W, B, j, i, f', κ', fun x => (hf' x).trans (hf x), h'⟩

end DerivedCategory

namespace SatakeTheory.CoarseFunctor.Joint

section Modules

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra.Smooth k R]

/-- **Inverse images of a module without quotients supported along `I`** have no such quotients. -/
theorem eq_zero_of_forall_eq_top [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth R S]
    {I : Ideal R} {K : ModuleCat.{u} (differentialOperators k R)}
    (hK : ∀ L : Submodule (differentialOperators k R) K,
      (∀ x, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) → L = ⊤)
    {N : ModuleCat.{u} (differentialOperators k S)}
    (hN : ∀ y : N, ∃ n : ℕ, ∀ a ∈ I ^ n, algebraMap R S a • y = 0)
    (f : (inverseImage k R S).obj K ⟶ N) : f = 0 := by
  have hu (r : R) (x : K) : inverseImageUnit S K (r • x) =
      (mulOperator (algebraMap R S r) : differentialOperators k S) • inverseImageUnit S K x :=
    Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
      (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
      (inducedAction_mulOperator K (mulOperator_smul K) _ ((1 : S) ⊗ₜ[R] x)).symm
  let g : K →+ N := f.hom.toAddMonoidHom.comp (inverseImageUnit S K)
  have h := hK
    { toAddSubmonoid := AddMonoidHom.mker g
      smul_mem' := fun P x (hx : g x = 0) => by
        obtain ⟨Q, hQ⟩ := Spencer.exists_lift_operator (C := S) P
        change f.hom (inverseImageUnit S K (P • x)) = 0
        rw [← smul_inverseImageUnit K hQ, map_smul]
        exact (congrArg (Q • ·) hx).trans (smul_zero Q) }
    fun x => by
      obtain ⟨n, hn⟩ := hN (g x)
      exact ⟨n, fun a ha => (congrArg f.hom (hu a x)).trans ((map_smul _ _ _).trans (hn a ha))⟩
  have h₁ (t : S ⊗[R] K) : f.hom (toTensor K t) = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero f.hom
    | add x y hx hy =>
      exact (map_add f.hom (toTensor K x) (toTensor K y)).trans
        ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))
    | tmul s x =>
      have hx : g x = 0 := h.ge (Submodule.mem_top (x := x))
      rw [← mulOperator_smul_inverseImageUnit, map_smul]
      exact (congrArg (_ • ·) hx).trans (smul_zero _)
  exact ModuleCat.hom_ext (LinearMap.ext fun z => h₁ (toTensor K z))

omit [CharZero k] [Algebra.Smooth k R] in
/-- The kernel of a map, as a module, has only those quotients that it has as a submodule. -/
theorem exists_kernel_eq_top {I : Ideal R} {M N : ModuleCat.{u} (differentialOperators k R)}
    {r : M ⟶ N} (hr : ∀ L ≤ LinearMap.ker r.hom,
      (∀ x ∈ LinearMap.ker r.hom, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) → L = LinearMap.ker r.hom) :
    ∃ (K : ModuleCat.{u} (differentialOperators k R)) (u : K ⟶ M),
      (∀ x, r.hom x = 0 ↔ ∃ y, u.hom y = x) ∧ ∀ L : Submodule (differentialOperators k R) K,
        (∀ x : K, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) → L = ⊤ := by
  let K := LinearMap.ker r.hom
  refine ⟨.of _ K, ModuleCat.ofHom K.subtype, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩, fun L hL => ?_⟩
  · rintro ⟨y, rfl⟩
    exact y.2
  · exact Submodule.map_injective_of_injective K.injective_subtype ((hr (L.map K.subtype)
      (K.map_subtype_le L) fun x hx => (hL ⟨x, hx⟩).imp fun _ hn a ha =>
        ⟨_, hn a ha, rfl⟩).trans K.map_subtype_top.symm)

omit [CharZero k] in
/-- The inverse image of a module supported along `I` is supported along the inverse image. -/
theorem exists_pow_smul_inverseImage_eq_zero [Algebra R S] [IsScalarTower k R S] {I : Ideal R}
    {M : ModuleCat.{u} (differentialOperators k R)}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) (y : (inverseImage k R S).obj M) :
    ∃ n : ℕ, ∀ a ∈ (I.map (algebraMap R S)) ^ n, a • y = 0 := by
  have key (t : S ⊗[R] M) : ∃ n : ℕ, ∀ a ∈ (I.map (algebraMap R S)) ^ n, a • t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun a _ => smul_zero a⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨max n m, fun a ha => by
        rw [smul_add, hn a (Ideal.pow_le_pow_right (le_max_left n m) ha),
          hm a (Ideal.pow_le_pow_right (le_max_right n m) ha), add_zero]⟩
    | tmul s x =>
      obtain ⟨n, hn⟩ := hM x
      refine ⟨n, fun a ha => ?_⟩
      rw [← Ideal.map_pow] at ha
      refine Submodule.span_induction (p := fun a _ => a • s ⊗ₜ[R] x = 0) ?_ (zero_smul _ _)
        (fun a b _ _ ha hb => by rw [add_smul, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, mul_smul, ha, smul_zero]) ha
      rintro _ ⟨b, hb, rfl⟩
      rw [algebraMap_smul, ← TensorProduct.tmul_smul, hn b hb, TensorProduct.tmul_zero]
  obtain ⟨n, hn⟩ := key (toTensor M y)
  exact ⟨n, fun a ha => (inducedAction_mulOperator M (mulOperator_smul M) a
    (toTensor M y)).trans (hn a ha)⟩

/-- **A map from the inverse image along `n` of a module without quotients supported along `I` to
the inverse image along `m` of a module supported along `I`** is zero, if the inverse image of the
zeros of `I` along `n` contains that along `m`. -/
theorem eq_zero_of_map_le_radical [Algebra.Smooth k S]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {m n : R →ₐ[k] S} (hm : m.toRingHom.Smooth) (hn : n.toRingHom.Smooth) {I : Ideal R}
    (hI : I.map n ≤ (I.map m).radical) {K M : ModuleCat.{u} (differentialOperators k R)}
    (hK : ∀ L : Submodule (differentialOperators k R) K,
      (∀ x, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) → L = ⊤)
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0)
    (α : (derivedPullback n).obj ((DerivedCategory.singleFunctor _ 0).obj K) ⟶
      (derivedPullback m).obj ((DerivedCategory.singleFunctor _ 0).obj M)) : α = 0 := by
  obtain ⟨N, ⟨j⟩, hN⟩ : ∃ N : ModuleCat.{u} (differentialOperators k S),
      Nonempty ((derivedPullback m).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        (DerivedCategory.singleFunctor _ 0).obj N) ∧
      ∀ y : N, ∃ l : ℕ, ∀ a ∈ (I.map m) ^ l, a • y = 0 := by
    let := m.toRingHom.toAlgebra
    have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => (m.commutes c).symm
    have : Algebra.Smooth R S := hm
    have : Module.Flat R S := inferInstance
    exact ⟨_, nonempty_single_iso (isInverseImageAlong_derivedPullback m) M,
      exists_pow_smul_inverseImage_eq_zero hM⟩
  have := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨q, hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI
    ((isNoetherianRing_iff_ideal_fg R).1 inferInstance I |>.map n.toRingHom)
  let := n.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => (n.commutes c).symm
  have : Algebra.Smooth R S := hn
  have : Module.Flat R S := inferInstance
  obtain ⟨i⟩ := nonempty_single_iso (isInverseImageAlong_derivedPullback n) K
  obtain ⟨a, ha⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective (i.inv ≫ α ≫ j.hom)
  rw [eq_zero_of_forall_eq_top hK (fun y => by
    obtain ⟨l, hl⟩ := hN y
    refine ⟨q * l, fun a ha => hl _ (Ideal.pow_right_mono hq l ?_)⟩
    rw [← pow_mul]
    exact (Ideal.map_pow n.toRingHom I _).le (Ideal.mem_map_of_mem n.toRingHom ha)) a,
    Functor.map_zero] at ha
  exact (cancel_epi i.inv).1 ((cancel_mono j.hom).1 (by
    rw [Category.assoc, ← ha, Limits.comp_zero, Limits.zero_comp]))

end Modules

/-- The same for crystals on charts. -/
theorem eq_zero_of_chartPull {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {b c : X.obj} [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)] {m n : b ⟶ c}
    (hm : (X.p.map m).hom.toRingHom.Smooth) (hn : (X.p.map n).hom.toRingHom.Smooth)
    {I : Ideal (X.p.obj b)} (hI : I.map (X.p.map n).hom ≤ (I.map (X.p.map m).hom).radical)
    {K M : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    (hK : ∀ L : Submodule (differentialOperators k (X.p.obj b)) K,
      (∀ x, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) → L = ⊤)
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {D W : ChartCrystal b}
    (i : (chartOperators b).obj D ≅ (DerivedCategory.singleFunctor _ 0).obj K)
    (j : (chartOperators b).obj W ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (α : (chartPull n).obj D ⟶ (chartPull m).obj W) : α = 0 := by
  obtain ⟨en⟩ := nonempty_chartPull_iso n
  obtain ⟨em⟩ := nonempty_chartPull_iso m
  have h₁ := zero_of_epi_comp _ (zero_of_epi_comp _ (eq_zero_of_map_le_radical hm hn hI hK hM
    ((derivedPullback (X.p.map n).hom).map i.inv ≫ en.hom.app D ≫ (chartOperators c).map α ≫
      em.inv.app W ≫ (derivedPullback (X.p.map m).hom).map j.hom)))
  rw [← Category.assoc] at h₁
  exact (chartOperators c).map_eq_zero_iff.1 (zero_of_comp_mono _ (zero_of_comp_mono _ h₁))

/-- **The largest quotient with support in a closed subset** of a chart comes from a quotient of the
crystal if the subset has the same inverse image under both projections. -/
theorem exists_quotient_of_le_radical {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {b c : X.obj} [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)]
    (hl : X.HasInfinitesimalLifting b)
    (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)))
    (ht : ∀ n F, (t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
        X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
      (t.ge n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
        X.HasInfinitesimalLifting w → ∀ m < n, IsZero ((chartCohomology w m).obj F)))
    {m n : b ⟶ c} (hc : ∀ {y : X.obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hm : (X.p.map m).hom.toRingHom.Smooth) (hn : (X.p.map n).hom.toRingHom.Smooth)
    {I : Ideal (X.p.obj b)} (hI : I.map (X.p.map n).hom ≤ (I.map (X.p.map m).hom).radical)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} [t.IsLE F 0] [t.IsGE F 0]
    {M : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0)
    (r : (chartValues b).obj ((toChart b).obj F) ⟶ M)
    (hr : ∀ L ≤ LinearMap.ker r.hom, (∀ x ∈ LinearMap.ker r.hom, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ L) →
      L = LinearMap.ker r.hom) :
    ∃ (K J : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : K ⟶ F) (q : F ⟶ J)
      (δ : J ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧
        t.IsLE J 0 ∧ t.IsGE J 0 ∧ ∀ x, ((chartValues b).map ((toChart b).map q)).hom x = 0 ↔
          r.hom x = 0 := by
  obtain ⟨_, _⟩ := isGE_isLE_chartOperators hl t ht (F := F)
  obtain ⟨K, u, hu, hK⟩ := exists_kernel_eq_top hr
  obtain ⟨W, D, j, i, f, κ, hf, h⟩ := DerivedCategory.exists_lift_kernel (chartOperators b) hu
  obtain ⟨K, J, i, q, δ, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_quotient_of_comp_eq_zero hl hb hc t ht j f h
      (eq_zero_of_chartPull hm hn hI hK hM i j _)
  exact ⟨K, J, i, q, δ, h₁, h₂, h₃, h₄, h₅, fun x => (h₆ x).trans (hf x)⟩

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry ClassicalLanglands LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The largest quotient of a half-twisted crystal with support in a closed subset of a chart**:
it exists on the stack if it exists on the chart and the subset has the same inverse image under
both projections of the self-intersection of the chart. -/
theorem exists_quotient_of_le_radical (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} (t : TStructure (HoHalfTwisted L))
    (ht : ∀ n N,
      (t.le n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) ∧
      (t.ge n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))))
    {b c : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c)]
    (hl : (squareRootGerbe L).HasInfinitesimalLifting b) {m n : b ⟶ c}
    (hc : ∀ {y : (squareRootGerbe L).obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {I : Ideal ((squareRootGerbe L).p.obj b)}
    (hI : I.map ((squareRootGerbe L).p.map n).hom ≤
      (I.map ((squareRootGerbe L).p.map m).hom).radical)
    {N : HoHalfTwisted L} [t.IsLE N 0] [t.IsGE N 0]
    {M : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0)
    (r : (chartValues b).obj ((toChart b).obj ((onGerbe L).obj N)) ⟶ M)
    (hr : ∀ K ≤ LinearMap.ker r.hom,
      (∀ x ∈ LinearMap.ker r.hom, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x ∈ K) → K = LinearMap.ker r.hom) :
    ∃ (K J : HoHalfTwisted L) (i : K ⟶ N) (q : N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧ t.IsLE J 0 ∧ t.IsGE J 0 ∧
        ∀ x, ((chartValues b).map ((toChart b).map ((onGerbe L).map q))).hom x = 0 ↔
          r.hom x = 0 := by
  obtain ⟨t', ht', h⟩ := exists_triangle_halfTwisted hG t ht
  have hN : t'.IsLE ((onGerbe L).obj N) 0 := ⟨(ht' 0 _).1.2 ((ht 0 N).1.1 (t.le_of_isLE N 0))⟩
  have hN' : t'.IsGE ((onGerbe L).obj N) 0 := ⟨(ht' 0 _).2.2 ((ht 0 N).2.1 (t.ge_of_isGE N 0))⟩
  have hn : ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth :=
    smooth_of_coproduct hl fun f g => by
      obtain ⟨s, hs, hs'⟩ := hc g f
      exact ⟨s, hs.symm, fun s' h => hs' s' h.symm⟩
  exact TStructure.exists_quotient_lift (h N) (toChart b ⋙ chartValues b)
    (Joint.exists_quotient_of_le_radical hl (exists_smooth_coproduct_of_lifting hG L hl) t' ht' hc
      (smooth_of_coproduct hl hc) hn hI hM r hr)

end SatakeTheory.MainEquivalence

end
