import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport
import Canon.Lemmas.MainEquivalence.HighestParts.LeviSchubert
import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles

/-!
# Lattices of bundles induced from a Levi subgroup

Let `M` be a Levi subgroup of `G`.  On framed chains of `M`-bundles the crystals of the Satake
categories of `G` and of `M` are those of D-modules on the same varieties of lattices, and the
Schubert variety of a dominant coweight for `M` is the part of one degree of that for `G`.

## Main definition and results

* `MainEquivalence.inducedLines`: induced bundles.
* `MainEquivalence.nonempty_inducedLines_iso`: crystals on induced bundles.
* `MainEquivalence.windowPoint_mem_schubertVariety_iff`: the Schubert varieties.
* `MainEquivalence.zeroOver_hasDegree_satakeCrystal`: the support of the crystals of intersection
  cohomology.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry SatakeTheory
open LanglandsStatement.MatrixRealisation PositiveGradedBialgebra SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Induced

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] {φ : H →ₐc[k] L} (hφ : Function.Surjective φ)

/-- The restriction of a matrix realisation to a closed subgroup keeps the levels of loops. -/
theorem hasLevel_restrict_iff (σ : MatrixRealisation k H) {N : ℕ} {R : Type u} [CommRing R]
    [Algebra k R] {g : LoopGroup k L R} :
    OneLabel.HasLevel (σ.restrict hφ) N g ↔ OneLabel.HasLevel σ N (Points.comap φ g) := by
  refine and_congr Iff.rfl ?_
  rw [← map_inv]
  rfl

/-- Induced chains have the levels of the chains. -/
theorem hasLevel_between_mapLoops_iff (σ : MatrixRealisation k H) {N : ℕ} {C : Type*}
    (c : LoopChain k L C) (i j : C) :
    OneLabel.HasLevel σ N ((LoopChain.mapLoops φ c).between i j) ↔
      OneLabel.HasLevel (σ.restrict hφ) N (c.between i j) := by
  rw [hasLevel_restrict_iff, LoopChain.between, LoopChain.between, map_mul, map_inv]
  rfl

variable {σ : MatrixRealisation k H}

/-- The bundles induced by the framed chains of bundles of a closed subgroup of a given level. -/
abbrev inducedLines (n : ℕ) : (framedLines (σ.restrict hφ) n).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 2)).toBasedCategory :=
  (show _ ⥤ᵇ (loopPrestack k L (Fin 2)).toBasedCategory from (restrictPointsι (framedChains k L 1)
    (lineLevel (σ.restrict hφ) n) lineLevel_of_hom).comp (framedToLoops k L 1)).comp
      (show (loopPrestack k L (Fin 2)).toBasedCategory ⥤ᵇ _ from LoopChain.induce φ (Fin 2))

variable [IsAlgClosed k] [CharZero k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {hP : ∀ N M, σ.IsSatakeModule T N M →
      σ.IsSatakeModule T (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  (S : LatticeCrystals σ (P := σ.IsSatakeModule T)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k)) hP) {A : σ.SatakeCategory T}

/-- **The value on induced bundles** is the crystal of a member at the lattice. -/
theorem nonempty_inducedLines_iso {n : ℕ} (hA : LevelFunctors.start A ≤ n) :
    Nonempty ((crystalPullback (inducedLines (σ := σ) hφ n)).obj ((satakeCrystal S).obj A) ≅
      (crystalPullback (framedLinePoint (σ.restrict hφ) n).functor).obj
        ((S.crystal n).obj ⟨_, LevelFunctors.mem hA⟩)) := by
  let F := inducedLines (σ := σ) hφ n
  have e (z : (framedLines (σ.restrict hφ) n).obj) :
      LoopChain.between (F.obj z) 0 1 = Points.comap φ (FramedChain.loop z.obj 0) :=
    (congrArg (· * Points.comap φ (FramedChain.loop z.obj 0))
      ((congrArg (·⁻¹) (map_one (Points.comap φ))).trans inv_one)).trans (one_mul _)
  have hF (z) : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) σ n 0 1
      (F.obj z) :=
    (congrArg (OneLabel.HasLevel σ n) (e z)).mpr ((hasLevel_restrict_iff hφ σ).1 z.property)
  refine S.nonempty_pullback_iso_window (F := F) hF hA (comp_windowAtlas_eq hF (fun z => ?_)
    fun f => ?_)
  · exact mk_eq_mk_loopPointOver (hg := (hasLevel_restrict_iff hφ σ).1 z.property) rfl (hF z)
      (e z).symm
  · exact jet_arc_eq_one_of_loop_eq_one rfl (map_one _) (map_one _) (map_one _) _

end Induced

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {N : ℕ}
  {μ : Λ →+ ℤ} {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  {l : Λ →+ ℤ} (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  (σ : MatrixRealisation k H) (hμ : T.IsDominant μ) {χ : Λ}
  (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → 0 ≤ c χ ∧ (c χ = 0 ↔ l α = 0))
  {x : L} (hx : IsGroupLikeElem k x) (hxχ : T'.torus x = .single χ 1)

include hH hM hT hpos hμ hχ hx hxχ

/-- **The Schubert varieties of a Levi subgroup** are the parts of one degree of those of the
group, on the lattices of chains of bundles. -/
theorem windowPoint_mem_schubertVariety_iff (hN : σ.IsBounded N (T.loopPoint μ))
    {c : LoopChain k L (Fin 2)} (h : OneLabel.HasLevel (σ.restrict hφ) N (c.between 0 1))
    (p : PrimeSpectrum c.base) : windowPoint h p ∈ (σ.restrict hφ).schubertVariety T' N μ ↔
      windowPoint h p ∈ σ.schubertVariety T N μ ∧ LoopChain.hasDegree x (μ χ) (1 : Fin 2) 0
        (LoopChain.push c (S := CommAlgCat.of k p.asIdeal.ResidueField)
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.base p.asIdeal.ResidueField))) := by
  let K := p.asIdeal.ResidueField
  let f : c.base ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.base K)
  let g : LoopGroup k L K := pointsMap k L (mapCoeffAlgHom f.hom) (c.between 0 1)
  have hq : Spec.map (CommRingCat.ofHom f.hom.toRingHom) (IsLocalRing.closedPoint K) = p :=
    PrimeSpectrum.ext ((congrArg (Ideal.comap (algebraMap c.base K))
      (Ideal.eq_bot_of_prime (K := K) (IsLocalRing.closedPoint K).asIdeal)).trans
        (Ideal.ker_algebraMap_residueField _))
  have hw : ((σ.restrict hφ).loopPoint N g).left (IsLocalRing.closedPoint K) =
      windowPoint h p := by
    rw [← windowPoint_eq_loopPoint_of_field (h.map f.hom), ← map_windowPoint h f.hom]
    exact congrArg (windowPoint h) hq
  have e : (LoopChain.push c f).between 1 0 = g⁻¹ := by
    have h' : (c.between 0 1)⁻¹ = (c.loop 1)⁻¹ * c.loop 0 := by
      rw [LoopChain.between, mul_inv_rev, inv_inv]
    rw [← map_inv, h', map_mul, map_inv]
    exact congrArg₂ (fun x y => x⁻¹ * y) (DiscChange.loops_ofUnit_one f _)
      (DiscChange.loops_ofUnit_one f _)
  rw [← hw, mem_schubertVariety_restrict_iff hH hM hT hpos hχ hφ σ hμ hN hx hxχ
    (h.map f.hom).isBounded, ← e]
  rfl

/-- The lattices of framed chains of the largest degree in a Schubert variety. -/
theorem range_framedLinePoint_subset (hN : σ.IsBounded N (T.loopPoint μ))
    {b : (framedLines (σ.restrict hφ) N).obj}
    (hb : LoopChain.hasDegree x (μ χ) (1 : Fin 2) 0 ((framedToLoops k L 1).obj b.obj))
    (h : Set.range ((framedLinePoint (σ.restrict hφ) N).functor.obj b).2.left ⊆
      σ.schubertVariety T N μ) :
    Set.range ((framedLinePoint (σ.restrict hφ) N).functor.obj b).2.left ⊆
      (σ.restrict hφ).schubertVariety T' N μ := by
  have key {g : LoopGroup k L b.obj.base}
      (e : FramedChain.loop b.obj 0 = g) : ∃ h : OneLabel.HasLevel (σ.restrict hφ) N g,
        windowPoint h = ((framedLinePoint (σ.restrict hφ) N).functor.obj b).2.left := by
    subst e
    exact ⟨b.property, rfl⟩
  obtain ⟨h', e⟩ := key (g := LoopChain.between ((framedToLoops k L 1).obj b.obj) 0 1)
    ((congrArg (· * FramedChain.loop b.obj 0) inv_one).trans (one_mul _)).symm
  rw [← e] at h ⊢
  rintro _ ⟨p, rfl⟩
  exact (windowPoint_mem_schubertVariety_iff hH hM hφ hT hpos σ hμ hχ hx hxχ hN h' p).2
    ⟨h ⟨p, rfl⟩, LoopChain.hasDegree.map hx (LoopChain.toPush _ _) hb⟩

/-- **The crystals of intersection cohomology of a Levi subgroup** vanish in all degrees but one. -/
theorem zeroOver_hasDegree_satakeCrystal
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y, IsCrystalComparison Y (E Y))
    {hP : ∀ N M, (σ.restrict hφ).IsSatakeModule T' N M → (σ.restrict hφ).IsSatakeModule T' (N + 1)
      ((pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)).obj M)}
    {S : LatticeCrystals (σ.restrict hφ) (P := (σ.restrict hφ).IsSatakeModule T')
      (F := fun N => pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)) hP}
    (hS : S.crystal = levelCrystal (σ.restrict hφ) T' E) {A : (σ.restrict hφ).SatakeCategory T'}
    (hA : (σ.restrict hφ).IsIntersectionCohomologySystem T' μ A) :
    ZeroOver (avoiding _ {P | LoopChain.hasDegree x (μ χ) (1 : Fin 2) 0 P})
      ((satakeCrystal S).obj A) := by
  obtain ⟨m, hm⟩ := id hA
  refine fun y hy => SatakeTheory.MainEquivalence.zeroOver_satakeCrystal hE hS hA y
    ⟨m, fun N hN h => ?_⟩
  rintro _ ⟨p, rfl⟩ hp
  have hb := (hm N hN).1
  have hb' : σ.IsBounded N (T.loopPoint μ) :=
    comap_loopPoint hT μ ▸ (isBounded_restrict_iff hφ).1 hb
  have hp' : windowPoint h p ∈ (σ.restrict hφ).schubertVariety T' N μ :=
    closure_minimal (fun x hx => (((σ.restrict hφ).schubertVariety_inter_closedPoints hM T'
      ⟨_, T'.loopPoint μ, ⟨hb, 1, by simp⟩, rfl⟩).ge hx).1) isClosed_closure hp
  exact hy _ (LoopChain.toPush _ _) (inferInstanceAs
    (Nontrivial (show PrimeSpectrum _ from p).asIdeal.ResidueField))
      ((windowPoint_mem_schubertVariety_iff hH hM hφ hT hpos σ hμ hχ hx hxχ hb' h p).1 hp').2

end MainEquivalence

end
