import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Finality over a base

Let `p : K ⟶ S` be a right fibration over a quasicategory. A map `v : E ⟶ K` is final, that is
restriction along it preserves and reflects colimit cocones, if for every vertex `s` of `S` its
base change along the slice under `s` is a weak equivalence. Indeed the right fibration of a
factorisation of `v` then has contractible fibres, hence a right anodyne section.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S K E : SSet.{u}}

namespace baseChange

variable {W : SSet.{u}} (ω : W ⟶ S)

/-- Base change respects composites. -/
theorem map_comp_map {B B' B'' : SSet.{u}} {π : B ⟶ S} {π' : B' ⟶ S} {π'' : B'' ⟶ S}
    (i : B ⟶ B') (h : i ≫ π' = π) (j : B' ⟶ B'') (h' : j ≫ π'' = π') (l : B ⟶ B'')
    (hl : i ≫ j = l) (hl' : l ≫ π'' = π) : map ω i h ≫ map ω j h' = map ω l hl' := by
  subst hl
  rfl

/-- The base change is a fibre product. -/
theorem isPullback {B : SSet.{u}} (π : B ⟶ S) :
    IsPullback ((complex ω π).ι ≫ snd _ _) ((complex ω π).ι ≫ fst _ _) ω π := by
  refine ⟨⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ Subcomplex.lift (lift c.snd c.fst) (by
        rintro m - ⟨z, rfl⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition m) z).symm))
      (fun _ ↦ rfl) (fun _ ↦ rfl) fun c f h₁ h₂ ↦ ?_⟩⟩
  apply (cancel_mono (complex ω π).ι).1
  exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans h₂)
    ((Category.assoc _ _ _).trans h₁)

end baseChange

/-- The composite of two right fibrations is one. -/
theorem IsRightFibration_o.comp {p : K ⟶ S} {q : E ⟶ K} (hq : IsRightFibration_o q)
    (hp : IsRightFibration_o p) : IsRightFibration_o (q ≫ p) := fun n i hi ↦ by
  have := hq n i hi
  have := hp n i hi
  infer_instance

/-- A right fibration restricts to one over any subcomplex of its base. -/
theorem IsRightFibration_o.fromPreimage {q : E ⟶ K} (hq : IsRightFibration_o q) (A : K.Subcomplex) :
    IsRightFibration_o (A.fromPreimage q) := fun n i hi ↦ ⟨fun {f g} sq ↦ by
  have := hq n i hi
  have sq' : CommSq (f ≫ (A.preimage q).ι) Λ[n + 1, i].ι q (g ≫ A.ι) :=
    ⟨by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι]⟩
  exact ⟨⟨⟨Subcomplex.lift sq'.lift (by
    rintro m - ⟨x, rfl⟩
    change q.app m (sq'.lift.app m x) ∈ A.obj m
    rw [show q.app m (sq'.lift.app m x) = (g.app m x).1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right m) x]
    exact (g.app m x).2),
    (cancel_mono (A.preimage q).ι).1 (by rw [Category.assoc]; exact sq'.fac_left),
    (cancel_mono A.ι).1 (by rw [Category.assoc]; exact sq'.fac_right)⟩⟩⟩⟩

/-- A right fibration between Kan complexes which is a weak equivalence has contractible
fibres. -/
theorem isWeakEquivalence_vertexFibre_of_weakEquivalence [KanComplex E] [KanComplex K]
    {q : E ⟶ K} (hq : IsRightFibration_o q) (hw : Canon.IsWeakEquivalence q)
    (k : (Δ[0] : SSet.{u}) ⟶ K) :
    Canon.IsWeakEquivalence (terminal.from (vertexFibre q k : SSet.{u})) := by
  have := coconeSpace_o.fibration_apex k
  have hpr := hw.of_isPullback (baseChange.isPullback (coconeSpace_o.apex k) q)
  have hW : Canon.IsWeakEquivalence (terminal.from (coconeSpace_o k)) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (coconeSpace_o.isWeakEquivalence_constantCocone k)).1 ?_
    rw [terminal.comp_from]
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal
      (terminal.from (Δ[0] : SSet.{u}))
    exact Canon.IsWeakEquivalence.of_isIso _
  have := (coconeSpace_o.isWeakEquivalence_fibreInclusion k hq).comp (hpr.comp hW)
  rwa [terminal.comp_from, terminal.comp_from] at this

/-- Over a quasicategory `S`, if the base changes of `v : E ⟶ K` along the slices under vertices of
`S` are weak equivalences, `v` is a right anodyne map followed by a map with a right anodyne
section. -/
theorem exists_finalFactorisation_over [Quasicategory S] {p : K ⟶ S} (hp : IsRightFibration_o p)
    (v : E ⟶ K) (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, Canon.IsWeakEquivalence
      (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl)) :
    ∃ (Z : SSet.{u}) (i : E ⟶ Z) (q : Z ⟶ K) (t : K ⟶ Z),
      rightAnodyne i ∧ rightAnodyne t ∧ i ≫ q = v ∧ t ≫ q = 𝟙 _ := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration v
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      let s := σ ≫ p
      let F := vertexFibre p s
      let ω := coconeSpace_o.apex s
      let b := coconeSpace_o.constantCocone_apex s
      have hqp := hq.comp hp
      have : KanComplex (F : SSet.{u}) := kanComplex_vertexFibre hp s
      have : KanComplex (F.preimage q : SSet.{u}) := kanComplex_vertexFibre hqp s
      -- the base change of the right fibration is a weak equivalence
      have hqs : Canon.IsWeakEquivalence
          (baseChange.map ω (π := q ≫ p) (π' := p) q rfl) := by
        refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
          (anodyneExtensions_of_rightAnodyne (coconeSpace_o.rightAnodyne_baseChange_map hi
            (π := v ≫ p) (π' := q ≫ p) (by rw [reassoc_of% hiq]))))).1 ?_
        rw [baseChange.map_comp_map ω i _ q rfl v hiq rfl]
        exact hv s
      -- so are the fibres over `s`
      have hfib : Canon.IsWeakEquivalence (F.fromPreimage q) := by
        refine (Canon.IsWeakEquivalence.comp_iff_left
          (coconeSpace_o.isWeakEquivalence_fibreInclusion s hp)).1 ?_
        have e : baseChange.fibreInclusion ω b (q ≫ p) ≫
            baseChange.map ω (π := q ≫ p) (π' := p) q rfl =
              F.fromPreimage q ≫ baseChange.fibreInclusion ω b p := rfl
        rw [← e]
        exact (coconeSpace_o.isWeakEquivalence_fibreInclusion s hqp).comp hqs
      let k : (Δ[0] : SSet.{u}) ⟶ (F : SSet.{u}) := Subcomplex.lift σ (by
        rintro m - ⟨y, rfl⟩
        exact ⟨y, rfl⟩)
      have hk := isWeakEquivalence_vertexFibre_of_weakEquivalence (hq.fromPreimage F) hfib k
      let r : (vertexFibre q σ : SSet.{u}) ⟶ (vertexFibre (F.fromPreimage q) k : SSet.{u}) :=
        { app := fun m ↦ ↾fun z ↦ ⟨⟨z.1, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, congrArg (p.app m) hy⟩⟩, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, Subtype.ext hy⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      have : IsIso r := ⟨⟨
        { app := fun m ↦ ↾fun z ↦ ⟨z.1.1, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, congrArg Subtype.val hy⟩⟩
          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
      have := (Canon.IsWeakEquivalence.of_isIso r).comp hk
      rwa [terminal.comp_from] at this)
  exact ⟨Z, i, q, t, hi, ht, hiq, htq⟩

/-- Over a quasicategory `S`, restriction along `v : E ⟶ K` preserves and reflects colimit
cylinders if the base changes of `v` along the slices under vertices of `S` are weak
equivalences. -/
theorem IsColimitCylinder.precomp_iff_over [Quasicategory S] {p : K ⟶ S}
    (hp : IsRightFibration_o p) (v : E ⟶ K) (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl))
    {X : SSet.{u}} [Quasicategory X] {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (v ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hp v hv
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  have hkq : ι₁ ≫ q ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  rw [← hiq, comp_whiskerRight_assoc, IsColimitCylinder.precomp_iff_rightAnodyne hkq i hi,
    ← IsColimitCylinder.precomp_iff_rightAnodyne hkq t ht, ← comp_whiskerRight_assoc, htq,
    id_whiskerRight, Category.id_comp]

end SSet
