import Canon.Lemmas.MainEquivalence.CasselmanShalika.GroundPairs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeProducts

/-!
# The support of the kernels of the Satake category

The crystal of an intersection cohomology object vanishes at the pairs of loops with quotient off
the closure of its orbit.  So its kernel with one point fixed vanishes on an open part of a family
of points when it does at the rational points of this part.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_satakeCrystal`: pairs of loops.
* `SatakeTheory.MainEquivalence.zeroColours_pullback_groundPair`: families.
-/

noncomputable section

universe w u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra SatakeTheory.OneLabel LanglandsSpectral
open ClassicalLanglands (IsZeroOn pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap ofFunctor)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.Prestack (QCoh)
open InfinityCat.Operators (isEquivalence_underlyingToColours)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance low] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

/-- A pair of loops is a map from the pair of `1` and its quotient. -/
theorem nonempty_framed_hom {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (c : LoopChain k H (Fin 2)) : Nonempty ((framedToLoops k H 1).obj
      (⟨c.base, fun _ => c.between 0 1⟩ : FramedChain k H 1) ⟶
        (c : (loopPrestack k H (Fin 2)).obj)) := by
  have h {a b : LoopGroup k H c.base} (h : a * b = 1) :
      a * (DiscChange.id c.base).loops H b ∈ (ArcGroup.toLoopGroup k H c.base).range := by
    rw [DiscChange.loops_id, h]
    exact one_mem _
  exact ⟨(⟨DiscChange.id c.base, c.loop 0, Fin.forall_fin_two.2
    ⟨h (b := 1) (by group), h (b := c.between 0 1) (by rw [LoopChain.between]; group)⟩⟩ :
      LoopChain.Hom ⟨c.base, Fin.cons 1 fun _ => c.between 0 1⟩ c)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The lattices of a family of loops avoid a closed set of classes** over an open part of the
family when they do so at its rational points. -/
theorem windowPoint_notMem_closure [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (P : BorelTorus k H X) {B : CommAlgCat.{u} k} [Algebra.FiniteType k B] {g : LoopGroup k H B}
    {N : ℕ} (hg : OneLabel.HasLevel ρ N g) {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : IsClosed s) {T : Set (PrimeSpectrum B)} (hT : IsOpen T) (h : ∀ f : B →ₐ[k] k,
      PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k) ∈ T →
        loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H (mapCoeffAlgHom f) g) ∉ s)
    {p : PrimeSpectrum B} (hp : p ∈ T) : windowPoint hg p ∉ closure (ρ.levelPoints N s) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  intro hp'
  obtain ⟨q, hq, hqc⟩ := nonempty_inter_closedPoints
    (Z := T ∩ windowPoint hg ⁻¹' closure (ρ.levelPoints N s)) ⟨p, hp, hp'⟩
    (hT.isLocallyClosed.inter
      (isClosed_closure.preimage (windowPoint hg).continuous).isLocallyClosed)
  have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hqc
  obtain ⟨f, hf⟩ := exists_algHom_ker_eq (k := k) q.asIdeal
  have e₁ : q = Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) :=
    PrimeSpectrum.ext (hf.symm.trans ((RingHom.ker_eq_comap_bot f.toRingHom).trans
      (congrArg (Ideal.comap f.toRingHom)
        (IsLocalRing.isField_iff_maximalIdeal_eq.1 (Field.toIsField k)).symm)))
  have e₂ := (map_windowPoint hg f).trans (windowPoint_eq_loopPoint (hg.map f))
  have e : windowPoint hg q = ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom f) g) :=
    e₁ ▸ congr($e₂ (IsLocalRing.closedPoint k))
  refine h f ((congrArg (· ∈ T) e₁).mp hq.1) ((ρ.loopClosedPoint_mem_levelPoints hH P
    (OneLabel.hasLevel_iff_isBounded.1 (hg.map f))).1 ?_)
  rw [← ρ.closure_levelPoints_inter_closedPoints_eq hH P hs, ← e]
  exact ⟨hq.2, e ▸ ρ.isClosed_loopClosedPoint _⟩

variable {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) {V : ρ.SatakeCategory P} {κ : X →+ ℤ}
  (hV : ρ.IsIntersectionCohomologySystem P κ V)

include hE hLE hV

/-- **The crystals of intersection cohomology** vanish at the pairs of loops whose quotient avoids
the closure of the orbit. -/
theorem zeroOver_satakeCrystal :
    ZeroOver {c : (loopPrestack k H (Fin 2)).obj | ∃ N₀, ∀ N ≥ N₀,
      ∀ h : OneLabel.HasLevel ρ N (LoopChain.between c 0 1), Set.range (windowPoint h) ⊆
        (closure (ρ.levelPoints N (closure (P.arcOrbit κ))))ᶜ} ((satakeCrystal L).obj V) := by
  obtain ⟨m, hm⟩ := hV
  intro y ⟨N₀, hy⟩ n
  set c : LoopChain k H (Fin 2) := classicalPointAt y
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (LoopChain.between c 0 1)
  let a := max (max N₀ N) (max m (LevelFunctors.start V))
  have ha : OneLabel.HasLevel ρ a (LoopChain.between c 0 1) :=
    hN a ((le_max_right _ _).trans (le_max_left _ _))
  have hs : LevelFunctors.start V ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  let Y : TopologicalSpace.Closeds (ρ.latticeAmbient a k).left :=
    .closure (ρ.levelPoints a (closure (P.arcOrbit κ)))
  obtain ⟨i⟩ := L.nonempty_framedLines_iso (R := k) hs
  have h₀ : ZeroOver {x | pointRange x ⊆ Y.compl}
      ((L.crystal a).obj ⟨_, LevelFunctors.mem hs⟩) := by
    rw [crystal_obj_eq hLE]
    have h : IsZeroOn (StableSystem.obj V.obj a) Y.compl := fun U hU =>
      (hm a ((le_max_left _ _).trans (le_max_right _ _))).2.2.1 U fun _ hx hxc => hU hx
        (closure_minimal (Set.sdiff_subset.trans
          (ρ.schubertVariety_subset_closure_levelPoints P κ)) isClosed_closure hxc)
    exact fun y hy n =>
      ((hE (ambientSmooth ρ _)).vanishesOn_single (Iso.refl _) h).homologyVanishes hy n
  exact zeroOver_reached _ (O := {z | pointRange ((framedLinePoint ρ a).functor.obj z) ⊆ Y.compl})
    (fun f hf => (pointRange_subset ((framedLinePoint ρ a).functor.map f)).trans hf)
    ((zeroOver_crystalPullback (fun _ h => h) h₀).of_iso i.symm) y
      ⟨⟨(⟨c.base, fun _ => LoopChain.between c 0 1⟩ : FramedChain k H 1), ha⟩,
        hy a ((le_max_left _ _).trans (le_max_left _ _)) ha, nonempty_framed_hom c⟩ n

/-- **The kernel with one point fixed** is zero on the open parts of families of points whose
quotients with this point avoid the closure of the orbit. -/
theorem zeroColours_pullback_groundPair [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {B : CommAlgCat.{u} k} [Algebra.FiniteType k B] (u : LoopGroup k H B) (g : LoopGroup k H k)
    (i : Fin 2) {T : Set (PrimeSpectrum B)} (hT : IsOpen T) (hu : ∀ f : B →ₐ[k] k,
      PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k) ∈ T →
        loopQuotientPoint k H (CommAlgCat.of k k) (![(pointsMap k H (mapCoeffAlgHom f) u)⁻¹ * g,
          g⁻¹ * pointsMap k H (mapCoeffAlgHom f) u] i) ∉ closure (P.arcOrbit κ)) :
    zeroColours {z : (ofFunctor (coyoneda.obj (op B))).obj |
        Set.range (PrimeSpectrum.comap z.2.hom.toRingHom) ⊆ T}
      ((colourPullback (deRhamMap (LoopFamily.ofLoop u).point)).obj
        ((colourPullback (deRhamMap (groundPair g i))).obj (satakeKernel L V))) := by
  refine zeroColours_pullback _ (fun z hz => ?_) (zeroColours_pullback _ (fun _ h => h)
    (zeroColours_pullback _ (fun _ h => h) ⟨_, zeroOver_satakeCrystal hE hLE hV, ⟨Iso.refl _⟩⟩))
  obtain ⟨R, φ⟩ := z
  let h : LoopGroup k H B := ![u⁻¹ * constantLoop k H B g, (constantLoop k H B g)⁻¹ * u] i
  have hm {S : CommAlgCat.{u} k} (f : B ⟶ S) : pointsMap k H (mapCoeffAlgHom f.hom) h =
      ![(pointsMap k H (mapCoeffAlgHom f.hom) u)⁻¹ * constantLoop k H S g,
        (constantLoop k H S g)⁻¹ * pointsMap k H (mapCoeffAlgHom f.hom) u] i := by
    have e := map_constantLoop k H f g
    fin_cases i
    · exact (map_mul _ _ _).trans (congrArg₂ _ (map_inv _ _) e)
    · exact (map_mul _ _ _).trans (congrArg₂ _ ((map_inv _ _).trans (congrArg _ e)) rfl)
  have hR : LoopChain.between ((lastPair k H).obj ((groundPair g i).obj
      ((LoopFamily.ofLoop u).point.obj ⟨R, φ⟩))) 0 1 = pointsMap k H (mapCoeffAlgHom φ.hom) h := by
    rw [hm]
    have e₁ : (LoopFamily.ofLoop u).loop ⟨R, φ⟩ = pointsMap k H (mapCoeffAlgHom φ.hom) u :=
      DiscChange.loops_ofUnit_one _ _
    have e₂ : (LoopFamily.ofGround g).loop R = constantLoop k H R g :=
      DiscChange.loops_ofUnit_one _ _
    fin_cases i
    · exact congrArg₂ (fun a b => a⁻¹ * b) e₁ e₂
    · exact congrArg₂ (fun a b => a⁻¹ * b) e₂ e₁
  obtain ⟨N₀, hN₀⟩ := exists_hasLevel ρ h
  refine ⟨N₀, fun N hN h' => ?_⟩
  have hh := hN₀ N hN
  have e {g g' : LoopGroup k H R} (e : g = g') (h : OneLabel.HasLevel ρ N g)
      (h' : OneLabel.HasLevel ρ N g') : Set.range (windowPoint h) = Set.range (windowPoint h') := by
    subst e
    rfl
  refine (e hR h' (hh.map φ.hom)).trans_subset ?_
  rw [← map_windowPoint hh φ.hom]
  rintro _ ⟨p, rfl⟩
  refine windowPoint_notMem_closure hH P hh isClosed_closure hT (fun f hfT hf => hu f hfT ?_)
    (hz ⟨p, rfl⟩)
  have := hm (S := CommAlgCat.of k k) (CommAlgCat.ofHom f)
  rw [constantLoop_self k H g] at this
  exact this ▸ hf

end SatakeTheory.MainEquivalence

end
