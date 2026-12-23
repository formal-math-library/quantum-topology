import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Filtration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# Restrictions of constant sheaves to the zeros of a function

Let `c` be a function on a quotient stack. The restriction of the sheaf of locally constant
functions on a closed part to a chart `X`, extended by zero, becomes that of the functions on the
zeros of `c` when it is restricted to these zeros.

## Main results

* `WebsterWilliamson.isIso_cokernel_map_extendedRestriction`
* `WebsterWilliamson.isIso_cokernel_π_app_extendedRestriction`
-/

open CategoryTheory Limits MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (U : OpenPart S)

section Presheaf

variable (N : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R)

/-- The maps from the charts of an open part and from those over which a section vanishes. -/
def partSieve {p : Chart S F} (s : N.obj (op p)) : Sieve p where
  arrows q f := N.map f.op s = 0 ∨ openSubstack F U q
  downward_closed {q r f} h g := h.imp (fun h ↦ by
    rw [op_comp, N.map_comp, ConcreteCategory.comp_apply, h, map_zero]) (openSubstack_of_hom F U g)

/-- The sections of a presheaf vanish near every point outside an open part. -/
def IsExtended : Prop := ∀ (p : Chart S F) (s : N.obj (op p)), partSieve U N s ∈ etaleTopology S F p

variable {U N}

/-- A tensor product with an extension from an open part. -/
theorem IsExtended.tensor (hN : IsExtended U N) (P : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) :
    IsExtended U (P ⊗ N) := fun p s ↦ by
  induction s using TensorProduct.induction_on with
  | zero =>
    refine (etaleTopology S F).superset_covering (S := ⊤) (fun q f _ ↦ ?_)
      ((etaleTopology S F).top_mem p)
    exact .inl (map_zero _)
  | tmul a b =>
    refine (etaleTopology S F).superset_covering (fun q f h ↦ ?_) (hN p b)
    exact h.imp_left fun h ↦ (congrArg (P.map f.op a ⊗ₜ[R] ·) h).trans (tmul_zero _ _)
  | add a b ha hb =>
    refine (etaleTopology S F).superset_covering (fun q f h ↦ ?_)
      ((etaleTopology S F).intersection_covering ha hb)
    obtain ⟨h | h, h'⟩ := h
    · exact h'.imp_left fun h' ↦ (map_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (add_zero 0))
    · exact .inr h

/-- The sheaf that belongs to an extension from an open part. -/
theorem IsExtended.sheafification (hN : IsExtended U N) :
    IsExtended U (sheafify (etaleTopology S F) N) := fun p s ↦ by
  let t := toSheafify (etaleTopology S F) N
  refine (etaleTopology S F).transitive (Presheaf.imageSieve_mem (etaleTopology S F) t s) _
    fun q f ⟨y, hy⟩ ↦ ?_
  refine (etaleTopology S F).superset_covering (fun r g h ↦ ?_) (hN q y)
  refine h.imp_left fun h ↦ ?_
  have h₁ := congr($(t.naturality g.op) y)
  refine congr($((sheafify (etaleTopology S F) N).map_comp f.op g.op) s).trans
    ((congrArg _ hy.symm).trans (h₁.symm.trans ?_))
  exact (congrArg (t.app (op r)) h).trans (map_zero _)

end Presheaf

variable (c : SemiInvariant S)

/-- The restriction of an extension from an open part to the zeros of its function vanishes. -/
theorem isZero_cokernel_of_isExtended {N : WeilSheaf S F R} (hN : IsExtended c.openPart N.obj) :
    IsZero ((cokernel (extensionByZeroAdjunction F R c.openPart).counit).obj N) := by
  let η := (extensionByZeroAdjunction F R c.openPart).counit
  have : Presheaf.IsLocallySurjective (etaleTopology S F) (η.app N).hom := ⟨fun {p} s ↦ by
    refine (etaleTopology S F).superset_covering (fun q f h ↦ ?_) (hN p s)
    obtain h | h := h
    · exact ⟨0, (map_zero _).trans h.symm⟩
    · exact exists_counit_eq c N h _⟩
  have : Epi (η.app N) := (Sheaf.isLocallySurjective_iff_epi' _ _).1 this
  have : Epi ((cokernel.π η).app N) := epi_of_isColimit_cofork (isColimitCokernelApp η N)
  exact IsZero.of_epi_eq_zero ((cokernel.π η).app N)
    ((cancel_epi (η.app N)).1 ((cokernel_condition_app η N).trans comp_zero.symm))

variable (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) (Z : Set (SemiInvariant S))

/-- The locally constant functions that vanish on the zeros of `c`. -/
theorem isExtended_kernel : IsExtended c.openPart (kernel ((locallyConstantFunctor F M θ).map
    (homOfLE (Set.subset_insert c Z)))).obj := fun p s P ↦ by
  let f := (locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z))
  let i := kernel.ι f
  let x : LocallyConstant (p.locus Z) (M.obj (.op p.level)) := i.hom.app (op p) s
  have hx (hP : P ∈ p.locus Z) (h : c.value p.point ∈ P.asIdeal) : x ⟨P, hP⟩ = 0 :=
    DFunLike.congr_fun (F := LocallyConstant (p.locus (insert c Z)) (M.obj (.op p.level)))
      (congr(($(kernel.condition f)).hom.app (op p) s)) ⟨P, Set.forall_mem_insert.2 ⟨h, hP⟩⟩
  by_cases h : c.value p.point ∈ P.asIdeal
  · obtain ⟨q, a, ha, hP, h'⟩ := exists_map_eq_const M θ x fun hP ↦ hx hP h
    refine ⟨q, a, .inl ?_, ha, hP⟩
    have : Mono ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q)).map i) := inferInstance
    refine (ModuleCat.mono_iff_injective _).1 this ?_
    exact congr($(i.hom.naturality a.op) s).trans (h'.trans ((congrArg (LocallyConstant.const _)
      (map_zero (valueMap M θ a).hom)).trans (map_zero (i.hom.app (op q)).hom).symm))
  · obtain ⟨q, a, ha, hP, hU⟩ := Chart.exists_isEtale_of_isOpen
      (PrimeSpectrum.basicOpen (c.value p.point)).isOpen h
    refine ⟨q, a, .inr ((Chart.associated_value c a).isUnit ?_), ha, hP⟩
    by_contra h
    obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits h
    exact hU ⟨⟨I, hI.isPrime⟩, rfl⟩ h

/-- The restriction to the zeros of `c` of the locally constant functions over a chart. -/
theorem isIso_cokernel_map_extendedRestriction (X : Chart S F) :
    IsIso ((cokernel (extensionByZeroAdjunction F R c.openPart).counit).map
      (((extendedRestriction (etaleTopology S F) R).obj X).map ((locallyConstantFunctor F M θ).map
        (homOfLE (Set.subset_insert c Z))))) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R c.openPart)
    (restrictionAdjunction F R c.openPart)
  let f := (locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z))
  have : Epi f := epi_locallyConstantFunctor_map M θ _
  let κ := cokernel (extensionByZeroAdjunction F R c.openPart).counit
  let E := (extendedRestriction (etaleTopology S F) R).obj X
  have hS : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact (hS.map_of_exact (E ⋙ κ)).isIso_g_iff.2 (isZero_cokernel_of_isExtended c
    ((isExtended_kernel c M θ Z).tensor _).sheafification)

variable {Z}

/-- The locally constant functions over a chart with support in the zeros of `c`. -/
theorem isIso_cokernel_π_app_extendedRestriction (X : Chart S F) (hc : c ∈ Z) :
    let E := (extendedRestriction (etaleTopology S F) R).obj X
    IsIso ((cokernel.π (extensionByZeroAdjunction F R c.openPart).counit).app
      (E.obj (locallyConstantSheaf F M θ Z))) := by
  intro E
  refine CokernelCofork.IsColimit.isIso_π _ (isColimitCokernelApp _ _)
    (((extensionByZero F R c.openPart).map_isZero ?_).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  ext p x
  let K := (locallyConstantSheaf F M θ Z).obj
  let t := toSheafify (etaleTopology S F) ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K)
  refine StatementNotions.WebsterWilliamson.section_ext (E.obj (locallyConstantSheaf F M θ Z))
    (Presheaf.imageSieve_mem (etaleTopology S F) t x) fun q f ⟨y, hy⟩ ↦ ?_
  let q' : (openSubstack F c.openPart).FullSubcategory := ⟨q, openSubstack_of_hom F _ f p.unop.2⟩
  have hK : IsZero (K.obj (op q)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q')).map_isZero (isZero_restriction M θ c hc)
  have : Subsingleton (((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K).obj (op q)) :=
    ModuleCat.subsingleton_of_isZero
      ((tensorLeft ((yoneda.obj X ⋙ ModuleCat.free R).obj (op q))).map_isZero hK)
  have hy' := hy.symm.trans (congrArg (t.app (op q)) (Subsingleton.elim y 0))
  exact hy'.trans ((map_zero (t.app (op q)).hom).trans (map_zero _).symm)

end WebsterWilliamson
