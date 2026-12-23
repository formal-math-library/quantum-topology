import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies
import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriTrace

/-!
# Loops in one orbit

The orbit of `t ^ l` under the arcs, `l` dominant, has near `t ^ l` the points `u t ^ l`, where `u`
is a product with one factor for each affine root that moves `t ^ l`.  So a loop over a reduced
algebra of finite type with all of its points in this orbit is, locally, a product `a t ^ l b` with
arcs `a` and `b`.

## Main results

* `SatakeTheory.MainEquivalence.exists_openOrbit`: the points near `t ^ l`.
* `SatakeTheory.MainEquivalence.exists_smooth_arcs`: the product.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement SatakeTheory.OneLabel
  MvPolynomial
open LanglandsTheory (loopTranslation)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

open LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Points of a coordinate subspace are values of its parametrisation. -/
theorem exists_comp_eq_of_bijective {σ ι ι' : Type*} {S : Type*} [CommRing S] [Algebra k S]
    {φ : MvPolynomial (ι ⊕ ι') k ≃ₐ[k] MvPolynomial σ k}
    {Θ : MvPolynomial σ k →ₐ[k] MvPolynomial ι k} (hΘ : ∀ i, Θ (φ (X (Sum.inr i))) = 0)
    (hbij : Function.Bijective ((Θ.comp φ.toAlgHom).comp (rename Sum.inl)))
    {f : MvPolynomial σ k →ₐ[k] S} (hf : ∀ i, f (φ (X (Sum.inr i))) = 0) :
    ∃ g : MvPolynomial ι k →ₐ[k] S, g.comp Θ = f := by
  let E := AlgEquiv.ofBijective _ hbij
  let g : MvPolynomial ι k →ₐ[k] S :=
    ((f.comp φ.toAlgHom).comp (rename Sum.inl)).comp E.symm.toAlgHom
  have h : (g.comp Θ).comp φ.toAlgHom = f.comp φ.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with a | i
    · have h2 : E (X a) = Θ (φ (X (Sum.inl a))) := by simp [E]
      change g (Θ (φ (X (Sum.inl a)))) = f (φ (X (Sum.inl a)))
      rw [← h2]
      change f (φ (rename Sum.inl (E.symm (E (X a))))) = _
      rw [E.symm_apply_apply, rename_X]
    · change g (Θ (φ (X (Sum.inr i)))) = f (φ (X (Sum.inr i)))
      rw [hΘ, map_zero, hf]
  exact ⟨g, AlgHom.ext fun x => by simpa using DFunLike.congr_fun h (φ.symm x)⟩

/-- Products of monomial root points with values in power series are arcs. -/
theorem monomialLoop_mem_range {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) {R : Type u} [CommRing R] [Algebra k R] {d : ℕ} (r : Fin d → ι × ℕ)
    (c : Fin d → R) : D.monomialLoop (fun a => ((r a).1, ((r a).2 : ℤ))) c ∈
      (ArcGroup.toLoopGroup k H R).range := by
  refine Subgroup.list_prod_mem _ fun _ h => ?_
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 h
  refine ⟨D.x (r a).1 (PowerSeries.C (c a) * PowerSeries.X ^ (r a).2),
    (D.map_x _ _ _).trans (congrArg _ ?_)⟩
  change HahnSeries.ofPowerSeries ℤ R _ = _
  simp

variable [IsAlgClosed k] [CharZero k] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ} (hl : P.IsDominant l)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The points of equal loops. -/
theorem exists_windowPoint_eq {R : Type u} [CommRing R] [Algebra k R] {g g' : LoopGroup k H R}
    (e : g = g') (hg : HasLevel ρ N g) :
    ∃ h : HasLevel ρ N g', windowPoint h = windowPoint hg := by
  subst e
  exact ⟨hg, rfl⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- A parametrisation of a coordinate subspace of a chart has all of its points. -/
theorem coordinateLocus_subset_range [Algebra.Smooth k H]
    {Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)} {d p : ℕ}
    {φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
      MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k}
    {Θ : MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k →ₐ[k]
      MvPolynomial (Fin d) k} (hΘ : ∀ i, Θ (φ (X (Sum.inr i))) = 0)
    (hbij : Function.Bijective ((Θ.comp φ.toAlgHom).comp (rename Sum.inl))) :
    coordinateLocus Fw l N φ (Set.range Sum.inr) ⊆
      Set.range (Spec.map (CommRingCat.ofHom Θ.toRingHom) ≫ cellChart Fw l N) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hs : Function.Surjective Θ := .of_comp (g := φ.toAlgHom.comp (rename Sum.inl)) hbij.2
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom Θ.toRingHom) hs
  have key := subset_biUnion_of_closedPoints (fun _ : Unit =>
    Set.range (Spec.map (CommRingCat.ofHom Θ.toRingHom) ≫ cellChart Fw l N))
    (fun _ => Scheme.Hom.isLocallyClosed_range _) {()}
    (isLocallyClosed_coordinateLocus Fw l N φ (Set.range Sum.inr)) ?_
  · intro z hz
    obtain ⟨-, -, h⟩ := Set.mem_iUnion₂.1 (key hz)
    exact h
  rintro z ⟨hz, hzc⟩
  obtain ⟨y, rfl⟩ := exists_eq_cellChartPoint Fw l N hzc hz.1
  have hy := (cellChartPoint_mem_coordinateLocus_iff Fw l N φ _ y).1 hz
  obtain ⟨f, hf⟩ := exists_comp_eq_of_bijective hΘ hbij (f := aeval y) fun i => by
    rw [aeval_eq_eval, hy _ ⟨i, rfl⟩]
  refine Set.mem_biUnion (Finset.mem_singleton_self _) ⟨MvPolynomial.pointToPoint (f ∘ X), ?_⟩
  rw [← cellChart_pointToPoint]
  refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg (cellChart Fw l N)
    (PrimeSpectrum.ext (Ideal.ext fun x => ?_)))
  change Θ x ∈ MvPolynomial.vanishingIdeal k {f ∘ X} ↔ x ∈ MvPolynomial.vanishingIdeal k {y}
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, ← aeval_unique, ← hf]
  rfl

include hG hl in
/-- **The points of the orbit near `t ^ l`.** -/
theorem exists_openOrbit (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (d : ℕ) (a : ArcGroup k H (MvPolynomial (Fin d) k))
      (h : HasLevel ρ N (ArcGroup.toLoopGroup k H _ a * loopTranslation P l _)),
      IsImmersion (windowPoint h) ∧ ∃ O, IsOpen O ∧ ρ.loopClosedPoint N (P.loopPoint l) ∈ O ∧
        ρ.schubertCell P N l ∩ O ⊆ Set.range (windowPoint h) := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  let Fw (j : Fin ρ.count) : FDComod.WeightFrame P.torus (ρ.coeff j) :=
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨d, r, hinj, hrange, hbr⟩ := exists_orbitOrder l F
    (Q := {q | (q.2 : ℤ) < l (D.P.root q.1)}) (fun _ h => h) fun p hp q hq i hi => by
      simp only [Set.mem_ofPred_eq, hi, map_add] at hp hq ⊢
      push_cast
      omega
  have hr (a : Fin d) : ((r a).2 : ℤ) < l (D.P.root (r a).1) := hrange.subset ⟨a, rfl⟩
  obtain ⟨p, φ, h0, hσ, hz, h1⟩ := exists_orbitSlice l F Fw hb hinj hr hbr
  obtain ⟨hU, Θ, hΘ, hσU, hbij⟩ := exists_orbitChart D Fw l N F hroot hr h0 hσ hz h1 hev htor hb
  obtain ⟨_, himm⟩ := exists_isImmersion_windowPoint D Fw l N F hroot hr h0 hσ hz h1 hev htor hb
  have hcell : ρ.schubertCell P N l ∩ cellOpen Fw l N =
      coordinateLocus Fw l N φ (Set.range Sum.inr) := by
    let φ' := (renameEquiv k (Fin.revPerm.sumCongr (Equiv.refl (Fin p)))).trans φ
    have hφl (a : Fin d) : φ' (X (Sum.inl a)) = φ (X (Sum.inl a.rev)) := by simp [φ']
    have hφr (i : Fin p) : φ' (X (Sum.inr i)) = φ (X (Sum.inr i)) := by simp [φ']
    have hmem : P.grassmannianPoint l ∈ P.arcOrbit l := ⟨1,
      congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩
    obtain ⟨h, -⟩ := schubertCell_inter_cellOpen_eq hG Fw hev htor hsurj hpos F φ' hl hmem hb
      (r := fun a => r a.rev) (hinj.comp Fin.rev_injective) (fun q => by
        rw [show Set.range (fun a : Fin d => r a.rev) = Set.range r from
          Fin.rev_surjective.range_comp r, hrange]
        rfl) (by
        rintro (a | i)
        · rw [hφl, h0]
        · rw [hφr, h0]) (fun a i => by rw [hφr, hσ]) (fun a a' h => by
        rw [hφl]
        exact hz _ _ (Fin.rev_lt_rev.2 h)) fun a => by rw [hφl, h1]
    rw [h]
    simp only [coordinateLocus, Set.biUnion_range, hφr]
  obtain ⟨a, ha⟩ := monomialLoop_mem_range D r (MvPolynomial.X (R := k))
  have e : D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l (MvPolynomial.X (R := k)) =
      ArcGroup.toLoopGroup k H _ a * loopTranslation P l _ := by
    have h : loopTranslation P l k = D.tpow (ofAdd l) :=
      (LanglandsTheory.cocharacterUnitPoint_eq_torusPoint P D hev htor l _).trans
        (congrArg (fun v => torusPoint _ (HopfAlgebra.cocharacterPoint _ v)) (Units.ext rfl))
    rw [ha, CellDatum.cellLoop, ← h]
    exact congrArg _ (_root_.MainEquivalence.map_loopTranslation l (Algebra.ofId k _))
  obtain ⟨h, hw⟩ := exists_windowPoint_eq e hU
  refine ⟨d, a, h, ?_, cellOpen Fw l N, (cellOpen Fw l N).2,
    loopClosedPoint_mem_cellOpen Fw l hb, ?_⟩
  · rw [hw]
    exact himm
  · rw [hw, ← hΘ, hcell]
    exact coordinateLocus_subset_range P hσU hbij

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed k] in
/-- The rational points of a family of loops. -/
theorem windowPoint_comap {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) (ψ : R →ₐ[k] k) :
    windowPoint hg (PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k)) =
      ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) := by
  rw [loopClosedPoint, ← windowPoint_eq_loopPoint (hg.map ψ), ← map_windowPoint hg ψ]
  rfl

omit [CharZero k] in
/-- The closed points of an algebra of finite type. -/
theorem exists_comap_closedPoint_eq {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (p : PrimeSpectrum R) [hp : p.asIdeal.IsMaximal] :
    ∃ ψ : R →ₐ[k] k, PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) = p := by
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) p.asIdeal
  exact ⟨ψ, PrimeSpectrum.ext (Eq.trans (by
    ext r
    simp [IsLocalRing.closedPoint, Ideal.mem_comap]) hψ)⟩

include hG hl in
/-- **Families of loops in one orbit**: their points lie in its cell. -/
theorem range_windowPoint_subset_schubertCell_iff {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {g : LoopGroup k H R} (hg : HasLevel ρ N g) :
    Set.range (windowPoint hg) ⊆ ρ.schubertCell P N l ↔ ∀ ψ : R →ₐ[k] k,
      loopQuotientPoint k H (.of k k) (pointsMap k H (mapCoeffAlgHom ψ) g) ∈ P.arcOrbit l := by
  have key (ψ : R →ₐ[k] k) : windowPoint hg (PrimeSpectrum.comap ψ.toRingHom
      (IsLocalRing.closedPoint k)) ∈ ρ.schubertCell P N l ↔
        loopQuotientPoint k H (.of k k) (pointsMap k H (mapCoeffAlgHom ψ) g) ∈ P.arcOrbit l := by
    rw [windowPoint_comap, ← ρ.loopClosedPoint_mem_levelPoints hG P
      (hasLevel_iff_isBounded.1 (hg.map ψ)), ← ρ.schubertCell_inter_closedPoints hG P hl]
    exact ⟨fun h => ⟨h, ρ.isClosed_loopClosedPoint _⟩, fun h => h.1⟩
  refine ⟨fun h ψ => (key ψ).1 (h ⟨_, rfl⟩), fun h => ?_⟩
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (.of R)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum R))
  have hs := subset_biUnion_of_closedPoints
    (fun _ : Unit => windowPoint hg ⁻¹' ρ.schubertCell P N l)
    (fun _ => (ρ.isLocallyClosed_schubertCell P l).preimage (windowPoint hg).continuous) {()}
    isClosed_univ.isLocallyClosed ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨-, -, h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ q))
    exact h
  rintro q ⟨-, hq⟩
  have : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hq
  obtain ⟨ψ, rfl⟩ := exists_comap_closedPoint_eq (k := k) (R := R) q
  exact Set.mem_biUnion (Finset.mem_singleton_self ()) ((key ψ).2 (h ψ))

include hG hl in
/-- Loops in the orbit of `t ^ l` are translations near the points at which they are `t ^ l`. -/
theorem exists_localization_arcs_of_eq {R : Type u} [CommRing R] [Algebra k R] [IsReduced R]
    {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (h : Set.range (windowPoint hg) ⊆ ρ.schubertCell P N l)
    (hb : ρ.IsBounded N (P.loopPoint l)) {p q : PrimeSpectrum R} (hpq : p ⤳ q)
    (hq : windowPoint hg q = ρ.loopClosedPoint N (P.loopPoint l)) :
    ∃ f ∉ p.asIdeal, ∃ a b : ArcGroup k H (Localization.Away f),
      LoopGroup.map k H (IsScalarTower.toAlgHom k R (Localization.Away f)) g =
        ArcGroup.toLoopGroup k H _ a * loopTranslation P l _ * ArcGroup.toLoopGroup k H _ b := by
  obtain ⟨d, a, hU, himm, O, hO, hlO, hsub⟩ := exists_openOrbit hG P hl hb
  obtain ⟨_, ⟨f, rfl⟩, hf, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (hpq.mem_open (hO.preimage (windowPoint hg).continuous) (Set.mem_preimage.2 (hq ▸ hlO)))
      (hO.preimage (windowPoint hg).continuous)
  let S := Localization.Away f
  let θ := IsScalarTower.toAlgHom k R S
  have e (T : Type u) [CommRing T] [Algebra k T] (x : LoopGroup k H T) :
      x = constantLoop k H (.of k T) 1 * x := by
    rw [show constantLoop k H (.of k T) 1 = 1 from map_one _, one_mul]
  obtain ⟨hS, hwS⟩ := exists_windowPoint_eq (e _ _) (hg.map θ)
  obtain ⟨hU', hwU⟩ := exists_windowPoint_eq (e _ _) hU
  have : IsImmersion (windowPoint hU') := by
    rw [hwU]
    exact himm
  obtain ⟨χ, b, hb⟩ := exists_value_of_range_subset hU' hS (by
    rw [hwS, hwU, ← map_windowPoint hg θ]
    rintro _ ⟨q, rfl⟩
    exact hsub ⟨h ⟨_, rfl⟩,
      hfV ((PrimeSpectrum.localization_away_comap_range S f).subset ⟨q, rfl⟩)⟩)
  refine ⟨f, hf, ArcGroup.map k H χ a, b, ?_⟩
  have hχ : pointsMap k H (mapCoeffAlgHom χ) (ArcGroup.toLoopGroup k H _ a *
      loopTranslation P l _) = ArcGroup.toLoopGroup k H S (ArcGroup.map k H χ a) *
        loopTranslation P l S := (map_mul (LoopGroup.map k H χ) _ _).trans
    (congrArg₂ _ (_root_.MainEquivalence.toLoopGroup_arcMap χ a).symm
      (_root_.MainEquivalence.map_loopTranslation l χ))
  rw [hb, hχ, mul_inv_cancel_left]
  rfl

include hG hl in
/-- **Loops over a reduced algebra with points in one orbit** are translations, locally. -/
theorem exists_localization_arcs {B : CommAlgCat.{u} k} {g : LoopGroup k H B}
    (hg : HasLevel ρ N g) (h : Set.range (windowPoint hg) ⊆ ρ.schubertCell P N l)
    [_root_.IsReduced B] [Algebra.FiniteType k B] (p : PrimeSpectrum B) :
    ∃ f ∉ p.asIdeal, ∃ a b : ArcGroup k H (Localization.Away f),
      LoopGroup.map k H (IsScalarTower.toAlgHom k B (Localization.Away f)) g =
        ArcGroup.toLoopGroup k H _ a * loopTranslation P l _ * ArcGroup.toLoopGroup k H _ b := by
  have horb := (range_windowPoint_subset_schubertCell_iff hG P hl hg).1 h
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨ψ, hψ⟩ := exists_comap_closedPoint_eq (k := k) (R := B) ⟨m, hm.isPrime⟩ (hp := hm)
  obtain ⟨c, hc⟩ := horb ψ
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 hc
  let c' := ArcGroup.map k H (Algebra.ofId k B) c
  have hg' : HasLevel ρ N (ArcGroup.toLoopGroup k H B c'⁻¹ * g) := by
    have := hg.mul_loops_mul (DiscChange.id B) c'⁻¹ 1
    rwa [map_one, mul_one, DiscChange.loops_id] at this
  have hval (ψ : B →ₐ[k] k) : pointsMap k H (mapCoeffAlgHom ψ)
      (ArcGroup.toLoopGroup k H B c'⁻¹ * g) =
        (ArcGroup.toLoopGroup k H k c)⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g := by
    refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
    rw [map_inv, map_inv]
    refine congrArg _ ((_root_.MainEquivalence.toLoopGroup_arcMap ψ c').symm.trans
      (congrArg _ (Points.toAlgHom_injective (AlgHom.ext fun x => PowerSeries.ext fun n => ?_))))
    exact ψ.commutes _
  have hb' : pointsMap k H (mapCoeffAlgHom ψ) (ArcGroup.toLoopGroup k H B c'⁻¹ * g) =
      P.loopPoint l * ArcGroup.toLoopGroup k H k b := by
    rw [hval, hb]
    group
  have hlb : HasLevel ρ N (P.loopPoint l) := by
    have := (hb' ▸ hg'.map ψ).mul_toLoopGroup (R := .of k k) b⁻¹
    rwa [map_inv, mul_inv_cancel_right] at this
  obtain ⟨f, hf, a, b', e⟩ := exists_localization_arcs_of_eq hG P hl hg'
    ((range_windowPoint_subset_schubertCell_iff hG P hl hg').2 fun ψ => by
      obtain ⟨a, ha⟩ := horb ψ
      obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
      refine ⟨c⁻¹ * a, loopQuotientPoint_ground_eq_iff.2 ⟨b, hb.trans ?_⟩⟩
      rw [hval, map_mul, map_inv]
      group) (hasLevel_iff_isBounded.1 hlb) (hψ ▸ (PrimeSpectrum.le_iff_specializes p
        ⟨m, hm.isPrime⟩).1 hpm) ((windowPoint_comap hg' ψ).trans (by
      rw [hb']
      exact ((ρ.loopClosedPoint_eq_iff_class hG P (hasLevel_iff_isBounded.1 hlb)
        (hasLevel_iff_isBounded.1 (hb' ▸ hg'.map ψ))).2
          (loopQuotientPoint_ground_eq_iff.2 ⟨b, (inv_mul_cancel_left _ _).symm⟩)).symm))
  refine ⟨f, hf, ArcGroup.map k H (IsScalarTower.toAlgHom k B _) c' * a, b', ?_⟩
  rw [map_mul, _root_.MainEquivalence.toLoopGroup_arcMap, mul_assoc, mul_assoc, ← mul_assoc _ _
    (ArcGroup.toLoopGroup k H _ b'), ← e, map_mul, map_inv, map_inv, mul_inv_cancel_left]

include hG hl in
/-- **Loops in the orbit of a cocharacter** are translations by it, smooth locally. -/
theorem exists_smooth_arcs {B : CommAlgCat.{u} k} {g : LoopGroup k H B} (hg : HasLevel ρ N g)
    (h : Set.range (loopPointOver hg).left ⊆ ρ.schubertCell P N l) [_root_.IsReduced B]
    [Algebra.FiniteType k B] (p : PrimeSpectrum B) :
    ∃ (C : CommAlgCat.{u} k) (φ : B ⟶ C), φ.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧ ∃ a b : ArcGroup k H C,
        (loopGroupPresheaf k H).map φ g = ArcGroup.toLoopGroup k H C a *
          LanglandsTheory.loopTranslation P l C * ArcGroup.toLoopGroup k H C b := by
  obtain ⟨f, hf, a, b, e⟩ := exists_localization_arcs hG P hl hg h p
  exact ⟨.of k (Localization.Away f), CommAlgCat.ofHom (IsScalarTower.toAlgHom k B _),
    RingHom.Smooth.holdsForLocalizationAway _ f,
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).superset hf, a, b, e⟩

end SatakeTheory.MainEquivalence
