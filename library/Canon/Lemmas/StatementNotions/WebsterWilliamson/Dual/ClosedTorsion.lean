import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ClosedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StratumDual

/-!
# Torsion in the dual of a constant sheaf on a closed substack

Let the sections of the constant `ℓ`-adic sheaf with support in the complement of an open substack
`U` be a sheaf in degree `r` on an open substack `V`. Then `ℓ` kills the cohomology of the dual of
the constant sheaf on this complement in the other degrees, on `V`.

## Main results

* `WebsterWilliamson.embedsUpTo_sheafMaps_cokernel`: the constant `ℓ`-adic sheaf on a closed
  substack and the constant sheaf with values in the coefficients.
* `WebsterWilliamson.smul_restriction_dual_closedConstant_eq_zero`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- If the kernel of a map is killed by `r`, and an exact functor kills the target, then `r` kills
the value of the functor at the source. -/
theorem EmbedsUpTo.smul_eq_zero {A B R : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [Ring R] [Linear R A] [Linear R B] {r : R} {X Y : A} (h : EmbedsUpTo r X Y) (T : A ⥤ B)
    [T.Additive] [T.Linear R] [PreservesFiniteLimits T] (hY : IsZero (T.obj Y)) :
    r • 𝟙 (T.obj X) = 0 := by
  obtain ⟨f, hf⟩ := h.map T
  exact hf (𝟙 _) (hY.eq_of_tgt _ _)

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section

variable {R : Type} [CommRing R] {U : OpenPart S}

/-- The maps from a sheaf whose sections vanish near the complement of an open substack to a sheaf
that vanishes on the open substack. -/
theorem IsExtended.eq_zero {N Y : WeilSheaf S F R} (hN : IsExtended U N.obj)
    (hY : IsZero ((restriction F R U).obj Y)) (f : N ⟶ Y) : f = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ section_ext Y (hN p.unop s) fun q g h ↦ ?_)))
  obtain h | h := h
  · have h₁ := congr($(f.hom.naturality g.op) s)
    exact h₁.symm.trans ((congrArg (f.hom.app (op q)) h).trans
      ((map_zero (f.hom.app (op q)).hom).trans (map_zero (Y.obj.map g.op).hom).symm))
  · exact ((isZero_restriction_iff_subsingleton Y).1 hY q h).elim _ _

/-- The sections on the charts of the next level. -/
theorem IsExtended.comp_nextLevel {N : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R} (hN : IsExtended U N) :
    IsExtended U ((nextLevel S F).op ⋙ N) := fun _ s ↦
  (etaleTopology S F).superset_covering (fun _ _ h ↦ h)
    ((nextLevel S F).cover_lift (etaleTopology S F) (etaleTopology S F) (hN _ s))

variable (U) in
/-- If the restriction from the charts of the next level is divisible by `r` for a sheaf, then so it
is for the restriction of the sheaf to the complement of an open substack. -/
theorem exists_transition_cokernel_eq_smul {M : WeilSheaf S F R} {r : R}
    {β : ((nextLevel S F).sheafPushforwardContinuous _ _ _).obj M ⟶ M}
    (hβ : transition (toNextLevel S F) M = r • β) :
    ∃ β', transition (toNextLevel S F)
      ((cokernel (extensionByZeroAdjunction F R U).counit).obj M) = r • β' := by
  let η := (extensionByZeroAdjunction F R U).counit
  let π := (cokernel.π η).app M
  let G := (nextLevel S F).sheafPushforwardContinuous (ModuleCat.{0} R) (etaleTopology S F)
    (etaleTopology S F)
  have : G.IsLeftAdjoint := ((nextLevel S F).sheafAdjunctionCocontinuous (ModuleCat.{0} R)
    (etaleTopology S F) (etaleTopology S F)).isLeftAdjoint
  have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
  have h : G.map (η.app M) ≫ β ≫ π = 0 :=
    (isExtended_extensionByZero U M).comp_nextLevel.eq_zero (N := G.obj _)
      (kernel_cokernel_counit _ M) _
  have hc := CokernelCofork.mapIsColimit _ (isColimitCokernelApp η M) G
  obtain ⟨β', hβ'⟩ := CokernelCofork.IsColimit.desc' hc _ h
  have h₁ : G.map π ≫ transition (toNextLevel S F) ((cokernel η).obj M) =
      transition (toNextLevel S F) M ≫ π :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      (π.hom.naturality ((toNextLevel S F).app p.unop).op).symm))
  refine ⟨β', Cofork.IsColimit.hom_ext hc (h₁.trans ?_)⟩
  rw [hβ, Linear.smul_comp, ← hβ']
  exact (Linear.comp_smul ..).symm

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O]

/-- Up to a kernel that is killed by `ℓ`, the maps from the restriction of the constant `ℓ`-adic
sheaf to a closed substack are maps from the constant sheaf with values in the coefficients. -/
theorem embedsUpTo_sheafMaps_cokernel (U : OpenPart S) {N : WeilSheaf S F O}
    (hN : IsConstructible ℓ N) (u : Oˣ) (Z : Set (SemiInvariant S)) (n : ℤ) :
    EmbedsUpTo (ℓ : O)
      (((sheafMaps (etaleTopology S F) O).obj (((Plus.singleFunctor _ 0).obj N)⟦n⟧)).obj
        (op ((Plus.singleFunctor _ 0).obj ((cokernel (extensionByZeroAdjunction F O U).counit).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z)))))
      (((sheafMaps (etaleTopology S F) O).obj (((Plus.singleFunctor _ 0).obj N)⟦n⟧)).obj
        (op ((Plus.singleFunctor _ 0).obj ((cokernel (extensionByZeroAdjunction F O U).counit).obj
          (locallyConstantSheaf F (constantValues O) (scalarAut _ u) Z))))) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F O U)
    (restrictionAdjunction F O U)
  obtain ⟨_, h⟩ := exists_shortExact_powerSystem (F := F) (NeZero.ne ℓ) u Z
  obtain ⟨β, hβ⟩ := exists_transition_cokernel_eq_smul U
    (transition_powerSystem (F := F) (ℓ : O) u Z)
  exact embedsUpTo_sheafMaps (etaleTopology S F)
    (h.map_of_exact (cokernel (extensionByZeroAdjunction F O U).counit))
    ((shiftFunctorAdd' _ n (-1) (n - 1) (by ring)).symm.app _) fun X x ↦
      smul_derivedRestriction_eq_zero hβ hN X _ x

variable [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] {U V : OpenPart S} {r : ℤ} {X : WeilSheaf S F O}

/-- Let the sections of the constant `ℓ`-adic sheaf with support in the complement of `U` be a sheaf
in degree `r` on `V`. Then `ℓ` kills the dual of the constant sheaf on this complement in the other
degrees, on `V`. -/
theorem smul_restriction_dual_closedConstant_eq_zero
    (e : Nonempty ((extension F O V false).obj ((Charts.closedPart F O U true).obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))) ≅
      (extension F O V false).obj (((Plus.singleFunctor _ 0).obj X)⟦-r⟧))) {n : ℤ} (hn : n ≠ r) :
    (ℓ : O) • 𝟙 ((restriction F O V).obj (((sheafMaps (etaleTopology S F) O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦n⟧)).obj
        (op ((Plus.singleFunctor _ 0).obj ((cokernel (extensionByZeroAdjunction F O U).counit).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅)))))) = 0 := by
  have : (restriction F O V).Linear O := ⟨fun _ _ ↦ rfl⟩
  have := (extensionByZeroAdjunction F O V).rightAdjoint_preservesLimits
  have h := embedsUpTo_sheafMaps_cokernel U (N := locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅)
    (isConstructible_quotients ℓ _ _) 1 ∅ n
  rw [map_one (scalarAut (adicQuotients ℓ O))] at h
  exact h.smul_eq_zero (restriction F O V) (isZero_restriction_sheafMaps_cokernel e.some hn)

end WebsterWilliamson
