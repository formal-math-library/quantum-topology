/-
Base change with unit scalars from test germs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Classes
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Graph
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Cover

/-!
# Base change from test germs

Let `ξ : X → Y` and `p : P → Y` be maps of compact orbifolds and `(η i, q i) : Z i → P × X` maps
covering the fibre product `S`, injective off a small set.  The product with the pulled back class
of the graph of `ξ` gives germs at `S` a value.  When every piece has a test germ, seen by that
piece alone, whose value is its integral over the piece and is not zero, the value is the sum of
the integrals over the pieces, so `ξ^* p_* y = ∑ (q i)_* (η i)^* y` with all coefficients one.

## Main definitions

* `StableMappingClass.Recon.IsGraphCocycle`: a supported cocycle of the class of a graph.
* `StableMappingClass.Recon.HasUnitTest`: the test germs.

## Main results

* `exists_isGraphCocycle`.
* `crossIntegral_cup_eq`, `integral_pullback_of`: the values of cocycles defined everywhere.
* `pullback_eq_sum_of_tests`, `pullback_eq_sum_of_tests_points`: the base change.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P]
  {dX dY dP : ℕ} {wX : X → ℕ} {cX : X → OrbifoldChart dX X} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart dP P}

/-- A cocycle of the push-forward of one along the graph of `ξ`, vanishing off the graph. -/
def IsGraphCocycle (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY) (ξ : C(X, Y))
    (T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)) : Prop :=
  IsPushforward (graphMap ξ) hX.integral (hY.prod hX).integral 1
      (ComplexCohomology.of (2 * dY) (Submodule.Quotient.mk T)) ∧
    IsRelCocycleOn (range (graphMap ξ)) univ T.1

/-- Graphs have such cocycles. -/
theorem exists_isGraphCocycle (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY)
    (hdY : dY ≠ 0) (ξ : C(X, Y)) : ∃ T, IsGraphCocycle hX hY ξ T := by
  obtain ⟨c, hc⟩ := hX.exists_isPushforward (hY.prod hX) (graphMap ξ) (k := 2 * dY) (by omega)
    (by omega)
  obtain ⟨T, rfl, hT⟩ := (hY.prod hX).exists_isRelCocycleOn_of_isPushforward (by omega)
    (k := 2 * dY) (by omega) hc
  exact ⟨T, hc, hT⟩

/-- The supported cocycle on `P × X`. -/
def graphPull (p : C(P, Y)) (T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)) :
    singularCochain (P × X) ℂ (2 * dY) :=
  singularCochainTransport ℂ (p.prodMap (ContinuousMap.id X)) (2 * dY) T.1

/-- The fibre product. -/
def fibreSet (ξ : C(X, Y)) (p : C(P, Y)) : Set (P × X) :=
  {z | p z.1 = ξ z.2}

/-- The value of a cochain on `P × X` on the cross product of the fundamental cycles. -/
def fibreValue (hP : IsOrbifoldAtlas wP cP) (hX : IsOrbifoldAtlas wX cX)
    (v : singularCochain (P × X) ℂ (2 * dP + 2 * dX)) : ℂ :=
  ((hP.fundamentalCycle.2 : ℂ)⁻¹ * (hX.fundamentalCycle.2 : ℂ)⁻¹) *
    Finsupp.linearCombination ℤ v
      (crossChain (2 * dP + 2 * dX) hP.fundamentalCycle.1 hX.fundamentalCycle.1)

variable {ι : Type} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  [∀ i, CompactSpace (Z i)] {m : ℕ} {wZ : ∀ i, Z i → ℕ} {cZ : ∀ i, Z i → OrbifoldChart m (Z i)}

/-- The integral over a piece of the pull-back of a cochain. -/
def pieceValue (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)) (r : ∀ i, C(Z i, P × X)) (i : ι)
    (c : singularCochain (P × X) ℂ (2 * m)) : ℂ :=
  ((hZ i).fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ
    (singularCochainTransport ℂ (r i) (2 * m) c) (hZ i).fundamentalCycle.1

/-- **A test germ of the piece `i`**: for the cocycles of the graph, a germ null near the small
set with integral zero over the other pieces and non-zero over `i`, whose value is the latter. -/
def HasUnitTest (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY)
    (hP : IsOrbifoldAtlas wP cP) (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)) (ξ : C(X, Y))
    (p : C(P, Y)) (r : ∀ i, C(Z i, P × X)) (S₁ : Set (P × X)) (i : ι) : Prop :=
  ∀ T, IsGraphCocycle hX hY ξ T →
    ∃ (c : singularCochain (P × X) ℂ (2 * m))
      (v : singularCochain (P × X) ℂ (2 * dP + 2 * dX)),
      IsGermExtension (graphPull p T) (fibreSet ξ p) c v ∧
        (∃ N, IsOpen N ∧ fibreSet ξ p ∩ S₁ ⊆ N ∧ KillsRelCycles univ N c) ∧
        (∀ j, j ≠ i → pieceValue hZ r j c = 0) ∧
        fibreValue hP hX v = pieceValue hZ r i c ∧ pieceValue hZ r i c ≠ 0

omit [T2Space Y] [CompactSpace Y] in
/-- The value of the extension of a cocycle defined everywhere. -/
theorem crossIntegral_cup_eq (hP : IsOrbifoldAtlas wP cP) (hX : IsOrbifoldAtlas wX cX)
    (p : C(P, Y)) (T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY))
    (hm : 2 * dY + 2 * m = 2 * dP + 2 * dX) (φ : singularCocyclesB ℂ (P × X) ℂ (2 * m)) :
    hP.crossIntegral hX (ComplexCohomology.pullback (p.prodMap (ContinuousMap.id X))
        (ComplexCohomology.of _ (Submodule.Quotient.mk T)) *
      ComplexCohomology.of _ (Submodule.Quotient.mk φ)) =
      fibreValue hP hX (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * dY) (2 * m) (2 * dP + 2 * dX)
        (graphPull p T) φ.1) := by
  have hu : graphPull p T ∈ singularCocyclesB ℂ (P × X) ℂ (2 * dY) :=
    singularCochainTransport_mem_singularCocyclesB _ T.2
  have e : ComplexCohomology.pullback (p.prodMap (ContinuousMap.id X))
      (ComplexCohomology.of (2 * dY) (Submodule.Quotient.mk T)) =
      ComplexCohomology.of (2 * dY) (Submodule.Quotient.mk ⟨_, hu⟩) := by
    refine (singularCohomologyRingMap_of ℂ _ _ _).trans (congrArg _ ?_)
    rw [singularCohomologyB.map_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_singularCocycleMap]
    exact funext fun σ => congrArg T.1 (SingularSimplex.ext_toMap fun t => by
      rw [SingularSimplex.toMap_ofMap, toMap_toSSet_map]; rfl)
  rw [e, IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply, smul_eq_mul,
    evalCycle_mul_of _ _ hm, fibreValue]

omit [T2Space X] [CompactSpace X] [T2Space P] [CompactSpace P] in
/-- The pull-back of a cocycle to a piece. -/
theorem integral_pullback_of (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i))
    (r : ∀ i, C(Z i, P × X)) (i : ι) (φ : singularCocyclesB ℂ (P × X) ℂ (2 * m)) :
    (hZ i).integral (ComplexCohomology.pullback (r i)
      (ComplexCohomology.of _ (Submodule.Quotient.mk φ))) = pieceValue hZ r i φ.1 := by
  have e : ComplexCohomology.pullback (r i)
      (ComplexCohomology.of (2 * m) (Submodule.Quotient.mk φ)) = ComplexCohomology.of (2 * m)
        (Submodule.Quotient.mk ⟨_, singularCochainTransport_mem_singularCocyclesB (r i) φ.2⟩) := by
    refine (singularCohomologyRingMap_of ℂ _ _ _).trans (congrArg _ ?_)
    rw [singularCohomologyB.map_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_singularCocycleMap]
    exact funext fun σ => congrArg φ.1 (SingularSimplex.ext_toMap fun t => by
      rw [SingularSimplex.toMap_ofMap, toMap_toSSet_map]; rfl)
  rw [e, IsOrbifoldAtlas.integral, LinearMap.smul_apply, smul_eq_mul, evalCycle_of_mk, pieceValue]

variable [Finite ι] (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY)
  (hP : IsOrbifoldAtlas wP cP) (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i))
  {ξ : C(X, Y)} {p : C(P, Y)} {q : ∀ i, C(Z i, X)} {η : ∀ i, C(Z i, P)}

/-- The base change from the formula for the values of the cocycles defined everywhere. -/
private theorem pullback_eq_sum_of_value (hdX : dX ≠ 0) (hdY : dY ≠ 0)
    (hκ : (hY.prod hX).integral = hY.crossIntegral hX) (hdim : m + dY = dX + dP)
    {T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)} (hT : IsGraphCocycle hX hY ξ T)
    (h : ∀ φ : singularCocyclesB ℂ (P × X) ℂ (2 * m),
      fibreValue hP hX (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * dY) (2 * m) (2 * dP + 2 * dX)
        (graphPull p T) φ.1) = ∑ᶠ i, pieceValue hZ (fun i => (η i).prodMk (q i)) i φ.1)
    {y : ComplexCohomology P} {β : ComplexCohomology Y}
    (hβ : IsPushforward p hP.integral hY.integral y β) {γ : ι → ComplexCohomology X}
    (hγ : ∀ i, IsPushforward (q i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (η i) y) (γ i)) :
    ComplexCohomology.pullback ξ β = ∑ᶠ i, γ i := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  let r : ∀ i, C(Z i, P × X) := fun i => (η i).prodMk (q i)
  let Γ := ComplexCohomology.pullback (p.prodMap (ContinuousMap.id X))
    (ComplexCohomology.of (2 * dY) (Submodule.Quotient.mk T))
  have hD : ∀ c : ComplexCohomology (P × X), hP.crossIntegral hX (Γ * c) =
      ∑ i, (hZ i).integral (ComplexCohomology.pullback (r i) c) := by
    intro c
    induction c using DirectSum.induction_on with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, mul_add, hc, hc', Finset.sum_add_distrib]
    | of n b =>
      rw [← DirectSum.lof_eq_of ℂ]
      change hP.crossIntegral hX (Γ * ComplexCohomology.of n b) =
        ∑ i, (hZ i).integral (ComplexCohomology.pullback (r i) (ComplexCohomology.of n b))
      by_cases hn : n = 2 * m
      · subst hn
        obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq b
        rw [crossIntegral_cup_eq hP hX p T (by omega), h φ, finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl fun i _ => (integral_pullback_of hZ r i φ).symm
      · have e : ∀ i, (hZ i).integral
            (ComplexCohomology.pullback (r i) (ComplexCohomology.of n b)) = 0 := fun i =>
          (congrArg (hZ i).integral (singularCohomologyRingMap_of ℂ (r i) n b)).trans
            ((hZ i).integral_of_ne hn _)
        rw [Finset.sum_eq_zero fun i _ => e i]
        refine (congrArg (hP.crossIntegral hX) ((congrArg (· * ComplexCohomology.of n b)
          (singularCohomologyRingMap_of ℂ _ _ _)).trans (of_mul_of_eq _ b))).trans ?_
        rw [IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply, evalCycle_of_ne _ _ (by omega),
          smul_zero]
  refine sub_eq_zero.1 (hX.eq_zero_of_forall_integral_mul hdX fun a => ?_)
  have hκ' : ∀ (a : ComplexCohomology Y) (b : ComplexCohomology X),
      (hY.prod hX).integral (pullFst (Y := X) a * pullSnd (X := Y) b) =
        1 * (hY.integral a * hX.integral b) := fun a b => by
    rw [hκ, hY.crossIntegral_cross, one_mul]
  rw [sub_mul, map_sub, sub_eq_zero,
    integral_pullback_mul_eq_crossIntegral hP hY hX hdY hκ' p ξ hT.1 hβ a, one_mul, hD,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hγ i a, map_mul]
  exact congrArg (hZ i).integral (congrArg₂ (· * ·) (singularCohomologyRingMap_map ℂ _ _ y)
    (singularCohomologyRingMap_map ℂ _ _ a))

omit [T2Space P] [CompactSpace P] [Finite ι] [∀ i, T2Space (Z i)] [∀ i, CompactSpace (Z i)] in
/-- The pulled back cocycle of the graph vanishes off the fibre product. -/
theorem isRelCocycleOn_graphPull {T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)}
    (hT : IsGraphCocycle hX hY ξ T) :
    IsRelCocycleOn (fibreSet ξ p) univ (graphPull p T) := by
  refine ⟨?_, ?_⟩
  · refine (isVanishingOn_transport _ hT.2.1).mono fun z hz => ⟨mem_univ _, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hx
    exact hz.2 h1.symm
  · rw [graphPull, ← singularCochainTransport_singularCoboundary]
    exact (isVanishingOn_transport _ hT.2.2).mono fun _ _ => mem_univ _

variable [∀ i, ConnectedSpace (Z i)]

/-- **Base change from test germs**, for pieces of positive dimension. -/
theorem pullback_eq_sum_of_tests (hdX : dX ≠ 0) (hdY : dY ≠ 0) (hm : m ≠ 0)
    (hκ : (hY.prod hX).integral = hY.crossIntegral hX) (hdim : m + dY = dX + dP)
    (hr : ∀ i z, ξ (q i z) = p (η i z))
    (hcov : ∀ x y, ξ x = p y → ∃ i z, η i z = y ∧ q i z = x)
    {S₁ : Set (P × X)} (hS₁c : IsClosed S₁)
    (hinj : ∀ i j z z', (η i z, q i z) ∉ S₁ → η j z' = η i z → q j z' = q i z →
      (⟨j, z'⟩ : Σ i, Z i) = ⟨i, z⟩)
    (hS₁ : ∃ t : Finset (Set (P × X)),
      (∀ F ∈ t, IsCompact F ∧ HasDimLT F (2 * m - 1)) ∧ fibreSet ξ p ∩ S₁ ⊆ ⋃ F ∈ t, F)
    (hS₁' : ∀ i, ∃ t : Finset (Set (Z i)), (∀ F ∈ t, IsCompact F ∧ HasDimLT F (2 * m - 1)) ∧
      (fun z => (η i z, q i z)) ⁻¹' S₁ ⊆ ⋃ F ∈ t, F)
    (htest : ∀ i, HasUnitTest hX hY hP hZ ξ p (fun i => (η i).prodMk (q i)) S₁ i)
    {y : ComplexCohomology P} {β : ComplexCohomology Y}
    (hβ : IsPushforward p hP.integral hY.integral y β) {γ : ι → ComplexCohomology X}
    (hγ : ∀ i, IsPushforward (q i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (η i) y) (γ i)) :
    ComplexCohomology.pullback ξ β = ∑ᶠ i, γ i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T, hT⟩ := exists_isGraphCocycle hX hY hdY ξ
  obtain ⟨b, hb⟩ : ∃ b, 2 * m = b + 1 := ⟨2 * m - 1, by omega⟩
  let r : ∀ i, C(Z i, P × X) := fun i => (η i).prodMk (q i)
  have hS : IsCompact (fibreSet ξ p) := (isClosed_eq (p.continuous.comp continuous_fst)
    (ξ.continuous.comp continuous_snd)).isCompact
  have hW : ∀ z : P × X, IsAcyclicAt z := fun z => isAcyclicAt_of_isOrbifoldAtlas (hP.prod hX) z
  have hex : ∀ j, 2 * m - 1 ≤ j → IsExactNear (fibreSet ξ p ∩ S₁) j := fun j hj => by
    obtain ⟨t, ht, hsub⟩ := hS₁
    exact isExactNear_biUnion _ t ht (fun _ _ z _ => hW z) _ (hS.inter_right hS₁c) hsub j hj
  let f : C(Σ i, Z i, P × X) := ⟨fun z => r z.1 z.2, continuous_sigma fun i => (r i).continuous⟩
  have hex' : ∀ j, 2 * m - 1 ≤ j → IsExactNear (f ⁻¹' (fibreSet ξ p ∩ S₁)) j := fun j hj => by
    choose t' ht' hS₁t' using hS₁'
    exact isExactNear_biUnion _ (Finset.univ.biUnion fun i => (t' i).image (Sigma.mk i '' ·))
      (fun F hF => by
        obtain ⟨i, -, hF⟩ := Finset.mem_biUnion.1 hF
        obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.1 hF
        exact ⟨(ht' i F₀ hF₀).1.image continuous_sigmaMk, (ht' i F₀ hF₀).2.image
          (e := ⟨Sigma.mk i, continuous_sigmaMk⟩) IsOpenEmbedding.sigmaMk
          IsClosedEmbedding.sigmaMk⟩)
      (fun _ _ z _ => isAcyclicAt_sigma hZ z) _
      ((hS.inter_right hS₁c).isClosed.preimage f.continuous).isCompact
      (fun a hz => by
        obtain ⟨i, z⟩ := a
        obtain ⟨F, hF, hzF⟩ := mem_iUnion₂.1 (hS₁t' i hz.2)
        exact mem_iUnion₂.2 ⟨_, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_image_of_mem _ hF⟩, z, hzF, rfl⟩) j hj
  -- the linear combination, stated in the degree of a successor
  have key : ∀ {k : ℕ} (_ : k = b + 1) (zc : ∀ i, singularChain (Z i) k),
      (∀ i ψ, IsRelCocycleOn univ (univ : Set (Z i)) ψ →
        Finsupp.linearCombination ℤ ψ (zc i) = 0 → KillsRelCycles univ (univ : Set (Z i)) ψ) →
      ∃ lam : ι → ℂ, ∀ (c : singularCochain (P × X) ℂ k) v,
        IsGermExtension (graphPull p T) (fibreSet ξ p) c v →
        (∃ N₁, IsOpen N₁ ∧ fibreSet ξ p ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ c) →
        Finsupp.linearCombination ℤ v
            (crossChain (2 * dP + 2 * dX) hP.fundamentalCycle.1 hX.fundamentalCycle.1) =
          ∑ᶠ i, lam i * Finsupp.linearCombination ℤ (singularCochainTransport ℂ (r i) k c)
            (zc i) := by
    rintro k rfl zc htop
    exact exists_coeff_of_cover hS hS₁c (by omega) (even_two_mul dY)
      (isRelCocycleOn_graphPull hX hY hT)
      (singularChainBoundary_crossChain rfl hP.isIntegrationCycle.boundary_eq_zero
        hX.isIntegrationCycle.boundary_eq_zero)
      r (fun i z => (hr i z).symm)
      (fun w hw => by
        obtain ⟨i, z, h1, h2⟩ := hcov w.2 w.1 hw.symm
        exact ⟨i, z, Prod.ext h1 h2⟩)
      (fun i j z z' hz he => hinj i j z z' hz (congrArg Prod.fst he) (congrArg Prod.snd he))
      (fun z _ => hW z) (isAcyclicAt_sigma hZ) (hex' b (by omega)) zc htop
  obtain ⟨lam₀, hlam₀⟩ := key hb (fun i => (hZ i).fundamentalCycle.1) fun i ψ hψ h0 => by
    have hψc : ψ ∈ singularCocyclesB ℂ (Z i) ℂ (2 * m) := mem_singularCocycles_iff.2
      (funext fun σ => (isRelCocycleOn_univ_iff.1 hψ) σ fun t => mem_univ _)
    have hmk : (Submodule.Quotient.mk ⟨ψ, hψc⟩ : singularCohomologyB ℂ (Z i) ℂ (2 * m)) = 0 :=
      eq_zero_of_integral_of_top (hZ i) hm (by
        rw [IsOrbifoldAtlas.integral, LinearMap.smul_apply, evalCycle_of_mk]
        simp [h0])
    intro z _ hdz
    have h1 := congrArg (evalCycle z (eq_zero_of_mem_sdiff_univ hdz))
      (congrArg (ComplexCohomology.of (2 * m)) hmk)
    rw [evalCycle_of_mk] at h1
    exact h1.trans ((congrArg _ (LinearMap.map_zero _)).trans (LinearMap.map_zero _))
  set s : ℂ := (hP.fundamentalCycle.2 : ℂ)⁻¹ * (hX.fundamentalCycle.2 : ℂ)⁻¹
  let P₀ : singularCochain (P × X) ℂ (2 * m) × singularCochain (P × X) ℂ (2 * dP + 2 * dX) → Prop :=
    fun cv => IsGermExtension (graphPull p T) (fibreSet ξ p) cv.1 cv.2 ∧
      ∃ N₁, IsOpen N₁ ∧ fibreSet ξ p ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ cv.1
  refine pullback_eq_sum_of_value hX hY hP hZ hdX hdY hκ hdim hT (fun φ => ?_) hβ hγ
  have hφ : IsRelCocycleOn univ univ φ.1 := isRelCocycleOn_univ_iff.2 fun σ _ => by
    rw [mem_singularCocycles_iff.1 φ.2]; rfl
  obtain ⟨N₁, hN₁, hSN₁, -, hk₁⟩ := hex (2 * m) (by omega) univ isOpen_univ (subset_univ _) φ.1 hφ
  refine value_eq_sum_of_tests (P := P₀) (K := fun cv => fibreValue hP hX cv.2)
    (L := fun i cv => pieceValue hZ r i cv.1)
    (lam := fun i => s * lam₀ i * ((hZ i).fundamentalCycle.2 : ℂ)) (c := (φ.1, _))
    (fun cv hcv => ?_) (fun i => ?_)
    ⟨isGermExtension_of_cocycle (by omega) (even_two_mul dY) (isRelCocycleOn_graphPull hX hY hT)
      hφ, N₁, hN₁, hSN₁, hk₁⟩
  · rw [fibreValue, hlam₀ _ _ hcv.1 hcv.2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : ((hZ i).fundamentalCycle.2 : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 (hZ i).isIntegrationCycle.ne_zero
    simp only [pieceValue, s]
    field_simp
  · obtain ⟨c, v, hcv, hnull, hoff, heq, hne⟩ := htest i T hT
    exact ⟨(c, v), ⟨hcv, hnull⟩, hoff, heq, hne⟩

omit [∀ i, ConnectedSpace (Z i)] in
/-- **Base change from test germs at points.** -/
theorem pullback_eq_sum_of_tests_points [∀ i, Subsingleton (Z i)] (z : ∀ i, Z i)
    (hdX : dX ≠ 0) (hdY : dY ≠ 0) (hm : m = 0)
    (hκ : (hY.prod hX).integral = hY.crossIntegral hX) (hdim : m + dY = dX + dP)
    (hcov : ∀ x y, ξ x = p y → ∃ i w, η i w = y ∧ q i w = x)
    (htest : ∀ i, HasUnitTest hX hY hP hZ ξ p (fun i => (η i).prodMk (q i)) ∅ i)
    {y : ComplexCohomology P} {β : ComplexCohomology Y}
    (hβ : IsPushforward p hP.integral hY.integral y β) {γ : ι → ComplexCohomology X}
    (hγ : ∀ i, IsPushforward (q i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (η i) y) (γ i)) :
    ComplexCohomology.pullback ξ β = ∑ᶠ i, γ i := by
  classical
  have := Fintype.ofFinite ι
  subst hm
  obtain ⟨T, hT⟩ := exists_isGraphCocycle hX hY hdY ξ
  let r : ∀ i, C(Z i, P × X) := fun i => (η i).prodMk (q i)
  obtain ⟨lam₀, hlam₀⟩ := exists_coeff_of_points
    (isClosed_eq (p.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd)).isCompact
    (a := 2 * dY) (n := 2 * dP + 2 * dX) (by omega) (even_two_mul dY)
    (isRelCocycleOn_graphPull hX hY hT (p := p))
    (singularChainBoundary_crossChain rfl hP.isIntegrationCycle.boundary_eq_zero
      hX.isIntegrationCycle.boundary_eq_zero) r z (fun w hw => by
      obtain ⟨i, v, h1, h2⟩ := hcov w.2 w.1 (Eq.symm hw)
      exact ⟨i, by rw [Subsingleton.elim (z i) v]; exact Prod.ext h1 h2⟩)
    fun w _ => isAcyclicAt_of_isOrbifoldAtlas (hP.prod hX) w
  set s : ℂ := (hP.fundamentalCycle.2 : ℂ)⁻¹ * (hX.fundamentalCycle.2 : ℂ)⁻¹
  -- on a point every chain is a multiple of the vertex
  have hval : ∀ i, ∃ k : ℤ, ∀ c : singularCochain (P × X) ℂ (2 * 0),
      pieceValue hZ r i c = ((hZ i).fundamentalCycle.2 : ℂ)⁻¹ *
        (k * c (SingularSimplex.vertexAt (r i (z i)))) := fun i => by
    refine ⟨(hZ i).fundamentalCycle.1 (SingularSimplex.vertexAt (z i)), fun c => ?_⟩
    rw [pieceValue, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_eq_single (SingularSimplex.vertexAt (z i))
        (fun σ _ hσ => absurd (SingularSimplex.ext_toMap fun t => Subsingleton.elim _ _) hσ)
        (fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_smul]), zsmul_eq_mul]
    refine congrArg (fun t => _ * (_ * t)) (congrArg c (SingularSimplex.ext_toMap fun t => ?_))
    rw [SingularSimplex.toMap_ofMap, toMap_vertexAt_apply]
    exact congrArg (r i) (toMap_vertexAt_apply (z i) t)
  choose k hk using hval
  have hk0 : ∀ i, (k i : ℂ) ≠ 0 := fun i hki => by
    obtain ⟨c, v, -, -, -, -, hne⟩ := htest i T hT
    exact hne (by rw [hk, hki, zero_mul, mul_zero])
  let P₀ : singularCochain (P × X) ℂ (2 * 0) × singularCochain (P × X) ℂ (2 * dP + 2 * dX) → Prop :=
    fun cv => IsGermExtension (graphPull p T) (fibreSet ξ p) cv.1 cv.2
  refine pullback_eq_sum_of_value hX hY hP hZ hdX hdY hκ hdim hT (fun φ => ?_) hβ hγ
  refine value_eq_sum_of_tests (P := P₀) (K := fun cv => fibreValue hP hX cv.2)
    (L := fun i cv => pieceValue hZ r i cv.1)
    (lam := fun i => s * lam₀ i * ((hZ i).fundamentalCycle.2 : ℂ) / k i) (c := (φ.1, _))
    (fun cv hcv => ?_) (fun i => ?_)
    (isGermExtension_of_cocycle (by omega) (even_two_mul dY) (isRelCocycleOn_graphPull hX hY hT)
      (isRelCocycleOn_univ_iff.2 fun σ _ => by rw [mem_singularCocycles_iff.1 φ.2]; rfl))
  · rw [fibreValue, hlam₀ _ _ hcv, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ((hZ i).fundamentalCycle.2 : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 (hZ i).isIntegrationCycle.ne_zero
    simp only [hk, s]
    field_simp [hk0 i]
  · obtain ⟨c, v, hcv, -, hoff, heq, hne⟩ := htest i T hT
    exact ⟨(c, v), hcv, hoff, heq, hne⟩

end StableMappingClass.Recon
