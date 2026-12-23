import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.WindowSupport
import Canon.Lemmas.MainEquivalence.StandardChains.SmallPoles

/-!
# Poles at the points of crystals with the windows of a weight

A crystal of the Hecke action with the windows of a dominant weight `κ` vanishes at the points over
algebraically closed fields whose loops have a position that is not at most `κ`.  So at all other
points the loops lie in the Schubert variety of `κ`, and the modifications have small poles.

## Main results

* `MainEquivalence.exists_zpow_mul_eq_of_coeff_eq_zero`: functions on a punctured disc with a pole
  of a given order.
* `MainEquivalence.coeff_pointHom_inv_of_not_vanishesAt`: the poles of the loops.
* `MainEquivalence.hasSmallPoles_of_hasWeightWindows`: the poles of the modifications.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory (variableUnit)
open LanglandsTheory.ChainMoves (discMap)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsSpectral PositiveGradedBialgebra
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.PointFibre (puncture allPunctured)
open SatakeTheory.Tori (VanishesAt)
open scoped LaurentSeries

namespace MainEquivalence

/-- The powers of the variable of Laurent series. -/
theorem val_variableUnit_zpow (R : Type*) [CommRing R] (m : ℤ) :
    ((variableUnit R ^ m : R⸨X⸩ˣ) : R⸨X⸩) = HahnSeries.single m 1 := by
  induction m with
  | zero => rfl
  | succ i h => rw [zpow_add_one, Units.val_mul, h, variableUnit, HahnSeries.single_mul_single,
      one_mul]
  | pred i h =>
    rw [zpow_sub_one, Units.val_mul, h]
    exact HahnSeries.single_mul_single.trans (congrArg _ (one_mul 1))

/-- **Functions on the punctured disc with a pole of order at most `m`** become regular after
multiplication by the power `m` of an equation of the point. -/
theorem exists_zpow_mul_eq_of_coeff_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
    {s : Γ(X.left, V)} {D : PuncturedDiscData X} (hD : IsDiscIn V D) (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {f : (functionsFunctor.obj D : Type u)}
    (hf : graphsFunctionsIdeal D = Ideal.span {f})
    {u : (functionsFunctor.obj (allPunctured D) : Type u)ˣ}
    (hu : (functionsFunctor.map (puncture D)).hom f = u)
    {x : (functionsFunctor.obj (allPunctured D) : Type u)} {m : ℤ}
    (hx : ∀ i < -m, (openLaurent hD hV hs x).coeff i = 0) :
    ∃ a, (u ^ m : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) * x =
      (functionsFunctor.map (puncture D)).hom a := by
  obtain ⟨c, rfl⟩ : ∃ c : (functionsFunctor.obj D : Type u)ˣ, openCoordinate s hD * c = f := by
    have h := (span_openCoordinate hD hV hs).symm.trans hf
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (h.ge (Ideal.mem_span_singleton_self f))
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (h.le (Ideal.mem_span_singleton_self _))
    have hcd : c * d = 1 := (openSeries hD hV hs).injective <| PowerSeries.X_mul_cancel <| by
      rw [← openSeries_openCoordinate hD hV hs, ← map_mul, ← mul_assoc, ← hc, ← hd, map_one,
        mul_one]
    exact ⟨⟨c, d, hcd, (mul_comm d c).trans hcd⟩, hc.symm⟩
  obtain ⟨p, hp⟩ : ∃ p, openLaurent hD hV hs x = HahnSeries.single (-m) 1 *
      LaurentSeries.ofPowerSeriesAlgHom k D.algebra p := exists_ofPowerSeries hx
  let ψ : (functionsFunctor.obj (allPunctured D) : Type u) →* D.algebra⸨X⸩ := openLaurent hD hV hs
  let ι : (functionsFunctor.obj D : Type u) →* functionsFunctor.obj (allPunctured D) :=
    (functionsFunctor.map (puncture D)).hom
  have h : Units.map ψ u = variableUnit D.algebra * Units.map (ψ.comp ι) c := by
    refine Units.ext ((congrArg ψ hu.symm).trans ((map_mul (ψ.comp ι) _ _).trans ?_))
    refine congrArg (· * _) ((openLaurent_puncture hD hV hs _).trans ?_)
    rw [openSeries_openCoordinate]
    exact HahnSeries.ofPowerSeries_X
  have h₁ : openLaurent hD hV hs (u ^ m : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) =
      HahnSeries.single m 1 * openLaurent hD hV hs ((functionsFunctor.map (puncture D)).hom
        (c ^ m : (functionsFunctor.obj D : Type u)ˣ)) := by
    have h' := congrArg (fun w => ((w ^ m : D.algebra⸨X⸩ˣ) : D.algebra⸨X⸩)) h
    rwa [mul_zpow, Units.val_mul, val_variableUnit_zpow, ← map_zpow, ← map_zpow] at h'
  have h₂ : HahnSeries.single m 1 * HahnSeries.single (-m) 1 = (1 : D.algebra⸨X⸩) := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    rfl
  refine ⟨(c ^ m : (functionsFunctor.obj D : Type u)ˣ) * (openSeries hD hV hs).symm p,
    (openLaurent hD hV hs).injective ?_⟩
  rw [map_mul, map_mul, map_mul, openLaurent_puncture _ _ _ (AlgEquiv.symm _ _), hp,
    AlgEquiv.apply_symm_apply, h₁, mul_mul_mul_comm, h₂, one_mul]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H : Type u} [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Loops of position at most `κ` have small poles.** -/
theorem coeff_pointHom_inv_of_dominanceLE (hH : IsReductive k H) {T : BorelTorus k H Λ}
    (σ : MatrixRealisation k H) {κ l : Λ →+ ℤ} (hκ : T.IsDominant κ) (hl : T.IsDominant l)
    (hle : T.DominanceLE l κ) {g : LoopGroup k H K} {c d : ArcGroup k H K}
    (hg : g = ArcGroup.toLoopGroup k H K c * LanglandsTheory.loopTranslation T l K *
      ArcGroup.toLoopGroup k H K d) {V : FDComod.{u, u} k H} {χ : Λ} [Simple V]
    (hV : T.IsHighestWeight V χ) (η : V →ₗ[k] k) (v : V) {i : ℤ} (hi : i < -κ χ) :
    (pointHom g⁻¹ (FDComod.coeffMap V η v)).coeff i = 0 := by
  obtain ⟨N₁, hN₁⟩ := exists_hasLevel σ g
  obtain ⟨N₂, hN₂⟩ := exists_hasLevel σ (T.loopPoint κ)
  obtain ⟨N, h₁, h₂⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N := ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  have hb := (hN₁ N h₁).isBounded
  have hb' := hasLevel_iff_isBounded.1 (hN₂ N h₂)
  obtain ⟨s, hs, hs'⟩ := σ.exists_finset_schubertVariety_eq hH T hκ
    ⟨_, T.loopPoint κ, ⟨hb', 1, by simp⟩, rfl⟩
  refine mem_span_single_iff.1 (pointHom_inv_mem_of_mem_schubertVariety hH hV hκ hb' hb ?_ η v) i hi
  exact hs' ▸ Set.mem_iUnion₂.2 ⟨l, (hs l).2 ⟨hl, hle⟩,
    (FurtherNotions.SchubertVariety.loopPoint_mem_schubertCell hH T σ hl hb hg).2⟩

variable [IsAlgClosed K] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (T : BorelTorus k H Λ) {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}

include hE

attribute [local instance] zariskiTopologyPoints in
/-- **The loops of the points where a crystal with the windows of `κ` does not vanish** have small
poles. -/
theorem coeff_pointHom_inv_of_not_vanishesAt (hκ : T.IsDominant κ) {V : X.left.Opens}
    {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
    (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ) {a : (grassmannianGerbe k H X 0).obj}
    (ha : IsLabelIn V a.obj) (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K)
    (hz : ¬ VanishesAt J ((LocalHecke.grassmannianChains hL 0).obj a))
    {g : LoopGroup k H a.obj.point.chain.algebra}
    (hg : openClass hV hs ha = loopTorsorClass k H a.obj.point.chain.algebra g)
    {W : FDComod.{u, u} k H} {χ : Λ} [Simple W] (hW : T.IsHighestWeight W χ) (η : W →ₗ[k] k)
    (v : W) {i : ℤ} (hi : i < -κ χ) : (pointHom g⁻¹ (FDComod.coeffMap W η v)).coeff i = 0 := by
  obtain ⟨l, hl, c, d, hcd⟩ := LanglandsTheory.exists_cartan_extension T K hH
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom e.hom.hom) g)
  by_cases h' : T.grassmannianPoint l ∈ closure (T.arcOrbit κ)
  · have h := coeff_pointHom_inv_of_dominanceLE hH σ hκ hl
      (T.dominanceLE_of_grassmannianPoint_mem hH hκ h') hcd hW η v hi
    rw [← map_inv] at h
    exact (ConcreteCategory.bijective_of_isIso e.hom).1
      (((LaurentSeries.coeff_mapCoeffAlgHom _ _ _).symm.trans h).trans (map_zero e.hom.hom).symm)
  · exact (hz (vanishesAt_of_position hE hκ hJ ha e h' (((congrArg _ hg).trans
      (OneLabel.map_loopTorsorClass e.hom g)).trans (congrArg _ hcd)))).elim

open scoped MonObj in
/-- **Crystals with the windows of a weight have small poles** at the points over algebraically
closed fields where they do not vanish. -/
theorem hasSmallPoles_of_hasWeightWindows (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {z : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (e : z.1.chain.algebra ≅ CommAlgCat.of k K) (hz : ¬ VanishesAt J z) :
    HasSmallPoles T κ z.1.chain := by
  intro n₀ n₁ N h₀ h₁ hn₀ hn₁ hN s₀ hs₀ s₁ hs₁ b hb f u hf hu W χ hW hχ ξ v
  have hC : (FactorisationOperation.colour z.1.chain.operation).isHecke = true := n₀.isHecke
  obtain rfl : n₀ = (ChainPoint.startNode hC).around Set.univ :=
    ChainNode.ext hn₀.1 hn₀.2.1 hn₀.2.2
  obtain rfl : n₁ = (ChainPoint.endNode hC).around Set.univ :=
    ChainNode.ext hn₁.1 hn₁.2.1 hn₁.2.2
  have hoff : N ≤ (ChainPoint.endNode hC).offPoints Set.univ :=
    ⟨hN.1.ge, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  obtain ⟨S, P, I, _, _, _, _⟩ := N
  obtain ⟨rfl, rfl⟩ : S = Set.univ ∧ P = Set.univ := hN
  -- the point of the Grassmannian with the trivialisation `s₀`
  let A : RootedGrassmannianPoint k H X 0 := ⟨z.1, z.2, s₀, hs₀⟩
  obtain ⟨V, s, hV, hs, ha⟩ := exists_isLabelIn (A := A)
    ((CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K))
  have hid : discMap hoff = 𝟙 _ := by
    refine (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  have hb' := hb.symm.restrict hoff
  rw [hid, Category.id_comp] at hb'
  refine exists_zpow_mul_eq_of_coeff_eq_zero ha.isDiscIn hV hs hf hu fun i hi => ?_
  have h := coeff_pointHom_inv_of_not_vanishesAt hH 𝒜 F T hσ hE hκ (hJ hV hs)
    (a := ⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩) ha e hz
    (openClass_eq_loopTorsorClass hV hs ha hb') hχ ξ v hi
  rwa [map_inv, inv_inv] at h

end MainEquivalence

end
