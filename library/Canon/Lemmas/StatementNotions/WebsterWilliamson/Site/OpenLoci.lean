import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack

/-!
# Locally constant functions and the zeros of one semi-invariant function

A semi-invariant function `c` gives an open and a closed substack. The functions on a closed
substack restrict to the functions on its intersection with the zeros of `c`, and the kernel is the
extension by zero from the open substack.

## Main results

* `WebsterWilliamson.QuotientStack.isIso_cokernel_π_app`: functions on the zeros of `c`.
* `WebsterWilliamson.QuotientStack.isIso_cokernel_map`: the restriction to the zeros of `c`.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A sequence of sheaves is exact, if near every point of a chart a section in the kernel comes
from the first sheaf. -/
theorem exact_of_exists_isEtale (T : ShortComplex (Sheaf (etaleTopology S F) (ModuleCat.{0} R)))
    (h : ∀ (p : Chart S F) (x : T.X₂.obj.obj (.op p)), T.g.hom.app (.op p) x = 0 →
      ∀ P : PrimeSpectrum p.ring, ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
        P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
          ∃ y, T.f.hom.app (.op q) y = T.X₂.obj.map f.op x) : T.Exact := by
  refine exact_of_locally _ fun p x hx ↦
    ⟨{ arrows := fun q f ↦ ∃ y, T.f.hom.app (.op q) y = T.X₂.obj.map f.op x
       downward_closed := ?_ }, fun P ↦ ?_, fun _ _ h ↦ h⟩
  · rintro q r f ⟨y, hy⟩ g
    refine ⟨T.X₁.obj.map g.op y, (ConcreteCategory.congr_hom (T.f.hom.naturality g.op) y).trans
      ((congrArg (T.X₂.obj.map g.op) hy).trans ?_)⟩
    exact (ConcreteCategory.congr_hom (T.X₂.obj.map_comp f.op g.op) x).symm
  · obtain ⟨q, f, hf, hP, h⟩ := h p x hx P
    exact ⟨q, f, h, hf, hP⟩

variable {p : Chart S F}

/-- A point of an open subset of a chart is in the image of an étale chart over the subset. -/
theorem Chart.exists_isEtale_of_isOpen {U : Set (PrimeSpectrum p.ring)} (hU : IsOpen U)
    {P : PrimeSpectrum p.ring} (hP : P ∈ U) : ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ⊆ U := by
  obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hU
  have : Algebra.Etale p.ring (Localization.Away g) := .of_isLocalizationAway g
  let f := p.ofEtaleMap (Localization.Away g)
  have hr : Set.range (PrimeSpectrum.comap f.algHom.toRingHom) = PrimeSpectrum.basicOpen g :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  exact ⟨_, f, p.isEtale_ofEtaleMap _, hr ▸ hg, hr.le.trans hg'⟩

variable (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) {Z : Set (SemiInvariant S)}

/-- A locally constant function on a closed subset that can only have the value `m` at a point is
constant near the point. -/
theorem exists_map_eq_const (x : LocallyConstant (p.locus Z) (M.obj (.op p.level)))
    {P : PrimeSpectrum p.ring} {m : M.obj (.op p.level)}
    (hx : ∀ hP : P ∈ p.locus Z, x ⟨P, hP⟩ = m) :
    ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (locallyConstantPresheaf F M θ Z).map f.op x =
          (.const (q.locus Z) (valueMap M θ f m) : LocallyConstant _ (M.obj (.op q.level))) := by
  have ho : IsOpen {P | ∀ hP : P ∈ p.locus Z, x ⟨P, hP⟩ = m} := by
    convert ((Chart.isClosed_locus Z p).isClosedMap_subtype_val _
      (x.isLocallyConstant.isOpen_fiber m).isClosed_compl).isOpen_compl
    ext P
    by_cases hP : P ∈ p.locus Z <;> simp [hP]
  obtain ⟨q, f, hf, hP, h⟩ := Chart.exists_isEtale_of_isOpen ho hx
  exact ⟨q, f, hf, hP, LocallyConstant.ext fun Q ↦
    congrArg (valueMap M θ f) (h (Set.mem_range_self Q.1) (Chart.locusMap Z f Q).2)⟩

/-- The restriction of locally constant functions to a smaller closed substack is surjective. -/
theorem epi_locallyConstantFunctor_map {Z' : Set (SemiInvariant S)} (h : Z ⟶ Z') :
    Epi ((locallyConstantFunctor F M θ).map h) := by
  refine (ShortComplex.exact_iff_epi (.mk _ (0 : _ ⟶ (locallyConstantFunctor F M θ).obj Z)
    comp_zero) rfl).1 (exact_of_exists_isEtale _ fun p
      (x : LocallyConstant (p.locus Z') (M.obj (.op p.level))) _ P ↦ ?_)
  obtain ⟨m, hm⟩ : ∃ m, ∀ hP : P ∈ p.locus Z', x ⟨P, hP⟩ = m := by
    by_cases hP : P ∈ p.locus Z'
    · exact ⟨x ⟨P, hP⟩, fun _ ↦ rfl⟩
    · exact ⟨0, fun h ↦ (hP h).elim⟩
  obtain ⟨q, f, hf, hP, h⟩ := exists_map_eq_const M θ x hm
  let y : LocallyConstant (q.locus Z) (M.obj (.op q.level)) := .const _ (valueMap M θ f m)
  exact ⟨q, f, hf, hP, y, h.symm⟩

variable (c : SemiInvariant S)

/-- On the open substack the extension by zero has the same sections. -/
theorem exists_counit_eq (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R))
    (hp : openSubstack F c.openPart p) (x : X.obj.obj (.op p)) :
    ∃ y, ((extensionByZeroAdjunction F R c.openPart).counit.app X).hom.app (.op p) y = x :=
  ⟨((extensionByZeroAdjunction F R c.openPart).unit.app _).hom.app (.op ⟨p, hp⟩) x,
    ConcreteCategory.congr_hom
      (congr(($((extensionByZeroAdjunction F R c.openPart).right_triangle_components
      X)).hom.app (.op ⟨p, hp⟩))) x⟩

/-- The functions on a closed substack of the zeros of `c` vanish on the open substack. -/
theorem isZero_restriction (hc : c ∈ Z) :
    IsZero ((restriction F R c.openPart).obj (locallyConstantSheaf F M θ Z)) := by
  rw [IsZero.iff_id_eq_zero]
  ext p x
  have (P : p.unop.1.locus Z) : False := by
    exact P.1.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (P.2 c hc) p.unop.2)
  exact LocallyConstant.ext fun P ↦ (this P).elim

/-- The functions on a closed substack of the zeros of `c` have no part on the open substack. -/
theorem counit_app_eq_zero (hc : c ∈ Z) :
    (extensionByZeroAdjunction F R c.openPart).counit.app (locallyConstantSheaf F M θ Z) = 0 :=
  ((extensionByZero F R c.openPart).map_isZero (isZero_restriction M θ c hc)).eq_of_src _ _

/-- The functions on a closed substack of the zeros of `c` have support in the zeros of `c`. -/
theorem isIso_cokernel_π_app (hc : c ∈ Z) :
    IsIso ((cokernel.π (extensionByZeroAdjunction F R c.openPart).counit).app
      (locallyConstantSheaf F M θ Z)) :=
  CokernelCofork.IsColimit.isIso_π _ (isColimitCokernelApp _ _) (counit_app_eq_zero M θ c hc)

variable (Z)

theorem counit_app_comp_map :
    (extensionByZeroAdjunction F R c.openPart).counit.app ((locallyConstantFunctor F M θ).obj Z) ≫
      (locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z)) = 0 :=
  ((extensionByZeroAdjunction F R c.openPart).counit.naturality _).symm.trans ((congrArg (_ ≫ ·)
    (counit_app_eq_zero M θ c (Set.mem_insert c Z))).trans comp_zero)

/-- The functions that vanish on the zeros of `c` are extensions by zero. -/
theorem exact_map_insert : (ShortComplex.mk _ _ (counit_app_comp_map (F := F) M θ Z c)).Exact := by
  refine exact_of_exists_isEtale _ fun p (x : LocallyConstant (p.locus Z) (M.obj (.op p.level))) hx
    P ↦ ?_
  by_cases h : c.value p.point ∈ P.asIdeal
  · have hx' (hP : P ∈ p.locus Z) : x ⟨P, hP⟩ = 0 :=
      DFunLike.congr_fun (F := LocallyConstant (p.locus (insert c Z)) (M.obj (.op p.level))) hx
        ⟨P, Set.forall_mem_insert.2 ⟨h, hP⟩⟩
    obtain ⟨q, f, hf, hP, hf'⟩ := exists_map_eq_const M θ x hx'
    refine ⟨q, f, hf, hP, 0, (map_zero _).trans (Eq.trans ?_ hf'.symm)⟩
    rw [map_zero]
    rfl
  · obtain ⟨q, f, hf, hP, hU⟩ := Chart.exists_isEtale_of_isOpen
      (PrimeSpectrum.basicOpen (c.value p.point)).isOpen h
    have hq : openSubstack F c.openPart q := by
      refine (Chart.associated_value c f).isUnit ?_
      by_contra h
      obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits h
      exact hU ⟨⟨I, hI.isPrime⟩, rfl⟩ h
    exact ⟨q, f, hf, hP, exists_counit_eq c _ hq _⟩

/-- The functions on the zeros of `c` are the restriction to the closed part. -/
theorem isIso_cokernel_map :
    IsIso ((cokernel (extensionByZeroAdjunction F R c.openPart).counit).map
      ((locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z)))) := by
  have := epi_locallyConstantFunctor_map (F := F) M θ (homOfLE (Set.subset_insert c Z))
  have := isIso_cokernel_π_app (F := F) M θ c (Set.mem_insert c Z)
  let η := (extensionByZeroAdjunction F R c.openPart).counit
  let e := (isColimitCokernelApp η _).coconePointUniqueUpToIso
    (exact_map_insert M θ Z c).gIsCokernel
  have he : (cokernel.π η).app _ ≫ e.hom = _ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitCokernelApp η _) _ .one
  have h : (cokernel η).map _ = e.hom ≫ (cokernel.π η).app _ :=
    Cofork.IsColimit.hom_ext (isColimitCokernelApp η _) <| ((cokernel.π η).naturality _).symm.trans
      ((congrArg (· ≫ (cokernel.π η).app _) he.symm).trans (Category.assoc _ _ _))
  rw [h]
  exact IsIso.comp_isIso' inferInstance this

end WebsterWilliamson.QuotientStack
