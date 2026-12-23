import Canon.Lemmas.RefinedNotions.StratifiedComplexes.InverseImage
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Irreducible

/-!
# Constructible sheaves on the affine line

We take the origin and its complement as strata of the affine line, with the constant sheaf of a
field on each of them. The constant sheaves of finite-dimensional spaces on the line are
constructible, because the inverse image of a constant sheaf is constant.

## Main definitions

* `RefinedNotions.StratifiedComplexes.pullConstantIso`: the inverse images of constant sheaves.
* `RefinedNotions.StratifiedComplexes.lineDatum`: the line with its two strata.

## Main results

* `RefinedNotions.StratifiedComplexes.isConstructible_lineDatum_constantSheaf`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial
open ComplementaryLemmas.AdicSheaves (isLocallyConstantFinite_constantSheaf)

noncomputable section

namespace RefinedNotions.StratifiedComplexes

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse image of a constant étale sheaf is the constant sheaf. -/
def pullConstantIso (R : Type u) [CommRing R] {X Z : Scheme.{u}} (i : Z ⟶ X) (M : ModuleCat.{u} R) :
    (pull R i).obj ((constantSheaf X.smallEtaleTopology _).obj M) ≅
      (constantSheaf Z.smallEtaleTopology _).obj M :=
  have : PreservesFiniteLimits i.etaleBaseChange :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback _ ⊤ i))
  (Adjunction.leftAdjointUniq ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R)
    terminalIsTerminal).comp (pullPushAdj R i)) (constantSheafAdj Z.smallEtaleTopology _
      (IsTerminal.isTerminalObj i.etaleBaseChange _ terminalIsTerminal))).app M

variable (κ : Type u) [Field κ]

/-- The affine line over a field. -/
abbrev line : Scheme.{u} := Spec (.of κ[X])

/-- The structure morphism of the affine line. -/
abbrev lineTo : line κ ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom Polynomial.C)

instance : Smooth (lineTo κ) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 {})

/-- The origin of the line. -/
abbrev origin : Spec (.of κ) ⟶ line κ :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

instance : IsClosedImmersion (origin κ) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩

theorem origin_lineTo : origin κ ≫ lineTo κ = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext
  simp

/-- The line without the origin. -/
abbrev punctured : (line κ).Opens := PrimeSpectrum.basicOpen (X : κ[X])

theorem range_origin : Set.range (origin κ) = (punctured κ : Set (line κ))ᶜ := by
  refine (range_comap_of_surjective κ (Polynomial.evalRingHom (0 : κ))
    fun a => ⟨Polynomial.C a, by simp⟩).trans ?_
  rw [Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.zeroLocus_span]
  exact (compl_compl _).symm.trans
    (congrArg compl (PrimeSpectrum.basicOpen_eq_zeroLocus_compl (X : κ[X])).symm)

instance : Nonempty (punctured κ) := by
  refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
  exact (PrimeSpectrum.mem_basicOpen _ _).2 (by simp [Polynomial.X_ne_zero])

instance : ConnectedSpace (punctured κ).toScheme := by
  have : IsIntegral (punctured κ).toScheme := isIntegral_of_isOpenImmersion (punctured κ).ι
  infer_instance

/-- The strata of the affine line: the origin and its complement. -/
def lineStratum : Bool → Scheme.{u}
  | true => Spec (.of κ)
  | false => punctured κ

/-- The inclusions of the strata of the affine line. -/
def lineIncl : ∀ b, lineStratum κ b ⟶ line κ
  | true => origin κ
  | false => (punctured κ).ι

instance : ∀ b, ConnectedSpace (lineStratum κ b)
  | true => inferInstanceAs (ConnectedSpace (Spec (.of κ)))
  | false => inferInstanceAs (ConnectedSpace (punctured κ).toScheme)

theorem range_lineIncl : ∀ b, Set.range (lineIncl κ b) =
    if b then (punctured κ : Set (line κ))ᶜ else punctured κ
  | true => range_origin κ
  | false => Scheme.Opens.range_ι _

/-- The affine line with the origin and its complement as strata, and the constant sheaf of a field
on each of them. -/
def lineDatum (k : Type u) [Field k] : EtaleConstructibilityPair k (lineTo κ) where
  ι := Bool
  finite := inferInstance
  stratum := lineStratum κ
  incl := lineIncl κ
  isImmersion
    | true => inferInstanceAs (IsImmersion (origin κ))
    | false => inferInstanceAs (IsImmersion (punctured κ).ι)
  pairwise_disjoint a b h := by
    change Disjoint (Set.range _) (Set.range _)
    rw [range_lineIncl, range_lineIncl]
    cases a <;> cases b <;> simp_all [disjoint_compl_left, disjoint_compl_right]
  iUnion_eq := by
    simp only [range_lineIncl]
    exact (iSup_bool_eq (f := fun b : Bool => if b then (punctured κ : Set (line κ))ᶜ else
      punctured κ)).trans (Set.compl_union_self _)
  smooth
    | true => by
      change Smooth (origin κ ≫ lineTo κ)
      rw [origin_lineTo]
      infer_instance
    | false => inferInstanceAs (Smooth ((punctured κ).ι ≫ lineTo κ))
  connected := inferInstance
  frontier
    | true => ⟨{true}, by
      rw [range_lineIncl, if_pos rfl, (punctured κ).isOpen.isClosed_compl.closure_eq]
      simp [range_lineIncl]⟩
    | false => ⟨Set.univ, by
      have h : Dense (punctured κ : Set (line κ)) :=
        (punctured κ).isOpen.dense
          (Set.nonempty_coe_sort.1 (inferInstanceAs (Nonempty (punctured κ))))
      simp only [range_lineIncl, Set.mem_univ, Set.iUnion_true]
      exact h.closure_eq.trans (((iSup_bool_eq (f := fun b : Bool => if b then
        (punctured κ : Set (line κ))ᶜ else punctured κ)).trans (Set.compl_union_self _)).symm)⟩
  L _ := Unit
  finite_L _ := inferInstance
  sheaf b _ := (constantSheaf (lineStratum κ b).smallEtaleTopology _).obj (.of k k)
  isLocallyConstant b _ := isLocallyConstantFinite_constantSheaf (R := k) _ (.of k k)
  simple b _ := simple_constField (X := lineStratum κ b) (k := k)

/-- The constant sheaf of a finite-dimensional space on the affine line is constructible. -/
theorem isConstructible_lineDatum_constantSheaf {k : Type u} [Field k] (M : ModuleCat.{u} k)
    [Module.Finite k M] :
    (lineDatum κ k).IsConstructible ((constantSheaf (line κ).smallEtaleTopology _).obj M) := by
  refine (isConstructible_iff k).2 fun b => ⟨?_, ?_⟩
  · exact isLocallyConstantFinite_of_iso (pullConstantIso k ((lineDatum κ k).incl b) M)
      (isLocallyConstantFinite_constantSheaf (R := k) _ M)
  · exact isIteratedExtension_of_iso (pullConstantIso k ((lineDatum κ k).incl b) M).symm
      (isIteratedExtension_constantSheaf _ M)

end RefinedNotions.StratifiedComplexes
