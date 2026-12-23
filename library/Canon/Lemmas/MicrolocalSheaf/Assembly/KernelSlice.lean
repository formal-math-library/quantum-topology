import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelRestriction
import Canon.Lemmas.MicrolocalSheaf.Assembly.OpensInduction

/-!
# The slice of a kernel over unions of parameter sets

For a fixed family and interval of times, bijectivity on morphisms of inverse image along the
slice passes from a basis closed under intersections to all open sets of parameters, and the
equivalence of classes then passes to finite unions.

## Main statements

* `MicrolocalSheaf.isSliceHomBijective_of_basis`.
* `MicrolocalSheaf.isSliceEquivalence_foldr_sup`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
  (T : Opens ℝ) (c : T)

/-- Inverse image along the slice at `c` over `W` is bijective in all degrees on morphisms between
objects of the class of the lift. -/
def IsSliceHomBijective (W : Opens M) : Prop :=
  ∀ X Y : SheafDerived k (TopCat.of (M × (W × T))),
    microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A W T) X →
    microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A W T) Y →
      (derivedPullback k (kernelSlice W c)).IsHomBijective X Y

/-- Inverse image along the slice at `c` over `W` is an equivalence from the class of the lift to
that of the conormal of the diagonal. -/
def IsSliceEquivalence (W : Opens M) : Prop :=
  (derivedPullback k (kernelSlice W c)).IsEquivalenceOn
    (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A W T))
    (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (conormalDiagonal W))

variable {k A T c}

/-- The patch of the slice over a smaller set of parameters. -/
abbrev restrictionPatch {W' W : Opens M} (h : W' ≤ W) : SlicePatch (kernelSlice W c) where
  source := TopCat.of (M × W')
  target := TopCat.of (M × (W' × T))
  incl := parameterRestriction h
  incl' := kernelRestriction T h
  slice := kernelSlice W' c
  isOpenEmbedding_incl := (isSmoothOpenEmbedding_parameterRestriction (E := E) h).isOpenEmbedding
  isOpenEmbedding_incl' := (isSmoothOpenEmbedding_kernelRestriction (E := E) T h).isOpenEmbedding
  comm := rfl
  preimage_range := by
    rintro z ⟨v, hv⟩
    exact ⟨(v.1, v.2.1), (congrArg (fun p ↦ (p.1, p.2.1)) hv :)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Nothing is over the empty set of parameters. -/
theorem isZero_of_parameter_bot {P : Type u} [TopologicalSpace P] (f : P → (⊥ : Opens M))
    (X : SheafDerived k (TopCat.of P)) : IsZero X :=
  (isZero_iff_derivedStalk X).2 fun p ↦ ((f p).2 : False).elim

/-- The slice over the empty set is an equivalence of classes. -/
theorem isSliceEquivalence_bot : IsSliceEquivalence k A T c (⊥ : Opens M) where
  mapsTo X _ := by
    have hX : IsZero ((derivedPullback k (kernelSlice (⊥ : Opens M) c)).obj X) :=
      isZero_of_parameter_bot Prod.snd _
    exact ⟨⟨0, 0, fun x _ _ ↦ (x.2.2 : False).elim⟩,
      (microSupport_eq_empty_of_isZero hX).subset.trans (empty_subset _)⟩
  isHomBijective X Y _ _ n := by
    have hY : IsZero Y := isZero_of_parameter_bot (fun p ↦ p.2.1) _
    exact ⟨fun a b _ ↦ hY.eq_of_tgt a b,
      fun g ↦ ⟨0, ((derivedPullback k (kernelSlice (⊥ : Opens M) c)).map_isZero hY).eq_of_tgt _ g⟩⟩
  exists_obj F _ := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := SheafDerived k (TopCat.of (M × ((⊥ : Opens M) × T))))
    refine ⟨Z, ⟨⟨0, 0, fun x _ _ ↦ (x.2.1.2 : False).elim⟩, ?_⟩, ?_⟩
    · exact (microSupport_eq_empty_of_isZero (isZero_of_parameter_bot (fun p ↦ p.2.1) _)).subset.trans
        (empty_subset _)
    · exact ⟨(isZero_of_parameter_bot Prod.snd _).iso (isZero_of_parameter_bot Prod.snd _)⟩

/-- Bijectivity on the slice passes to unions of two sets when it holds on their intersection. -/
theorem IsSliceHomBijective.sup {U V : Opens M} (hU : IsSliceHomBijective k A T c U)
    (hV : IsSliceHomBijective k A T c V) (hUV : IsSliceHomBijective k A T c (U ⊓ V)) :
    IsSliceHomBijective k A T c (U ⊔ V) := by
  intro X Y hX hY
  have hres : ∀ {W' : Opens M} (h : W' ≤ U ⊔ V) {Z : SheafDerived k (TopCat.of (M × (↥(U ⊔ V) × T)))},
      microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A (U ⊔ V) T) Z →
      microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A W' T)
        ((derivedPullback k (kernelRestriction T h)).obj Z) := fun {W'} h {Z} hZ ↦ by
    have := (isSmoothOpenEmbedding_kernelRestriction (E := E) T h).microClass_derivedPullback
      (k := k) hZ
    rwa [restrictCovectors_kernelLift_inclusion] at this
  refine isHomBijective_of_cover (restrictionPatch (E := E) le_sup_left)
    (restrictionPatch (E := E) le_sup_right) (restrictionPatch (E := E) (inf_le_left.trans le_sup_left))
    ?_ ?_ (hU _ _ (hres _ hX) (hres _ hY)) (hV _ _ (hres _ hX) (hres _ hY))
    (hUV _ _ (hres _ hX) (hres _ hY))
  · ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨(v.1, Opens.inclusion inf_le_left v.2.1, v.2.2), rfl⟩,
        ⟨(v.1, Opens.inclusion inf_le_right v.2.1, v.2.2), rfl⟩⟩
    · rintro ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
      have e : (v'.2.1 : M) = v.2.1 := congrArg (fun p ↦ (p.2.1 : M)) (hv'.trans hv.symm)
      exact ⟨(v.1, ⟨v.2.1, v.2.1.2, e ▸ v'.2.1.2⟩, v.2.2), hv⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases (z.2.1.2 : (z.2.1 : M) ∈ (U : Set M) ∪ V) with h | h
    exacts [.inl ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩, .inr ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩]

/-- Bijectivity on the slice passes to increasing unions. -/
theorem IsSliceHomBijective.iSup {U : ℕ → Opens M} (hmono : Monotone U)
    (h : ∀ n, IsSliceHomBijective k A T c (U n)) :
    IsSliceHomBijective k A T c (⨆ n, U n) := by
  intro X Y hX hY
  have hres : ∀ n {Z : SheafDerived k (TopCat.of (M × (↥(⨆ n, U n) × T)))},
      microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A (⨆ n, U n) T) Z →
      microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift A (U n) T)
        ((derivedPullback k (kernelRestriction T (le_iSup U n))).obj Z) := fun n {Z} hZ ↦ by
    have := (isSmoothOpenEmbedding_kernelRestriction (E := E) T
      (le_iSup U n)).microClass_derivedPullback (k := k) hZ
    rwa [restrictCovectors_kernelLift_inclusion] at this
  refine isHomBijective_of_exhaustion (fun n ↦ restrictionPatch (E := E) (le_iSup U n)) ?_ ?_
    fun n ↦ h n _ _ (hres n hX) (hres n hY)
  · rintro n z ⟨v, rfl⟩
    exact ⟨(v.1, Opens.inclusion (hmono (Nat.le_succ n)) v.2.1, v.2.2), rfl⟩
  · intro z
    obtain ⟨n, hn⟩ := Opens.mem_iSup.1 z.2.1.2
    exact ⟨n, (z.1, ⟨_, hn⟩, z.2.2), rfl⟩

/-- Bijectivity on the slice over a basis closed under intersections gives it on every set covered
by it. -/
theorem isSliceHomBijective_of_basis [SecondCountableTopology M] {B : Set (Opens M)}
    (hB : ∀ U ∈ B, IsSliceHomBijective k A T c U) (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B)
    {W : Opens M} (hW : ∀ x ∈ W, ∃ V ∈ B, x ∈ V ∧ V ≤ W) :
    IsSliceHomBijective k A T c W :=
  Opens.induction_of_inf isSliceEquivalence_bot.isHomBijective hB hinf
    (fun _ _ ↦ IsSliceHomBijective.sup) (fun _ ↦ IsSliceHomBijective.iSup) hW

/-- The equivalence passes to a union of two sets when bijectivity holds on the intersection. -/
theorem IsSliceEquivalence.sup {U V : Opens M} (hU : IsSliceEquivalence k A T c U)
    (hV : IsSliceEquivalence k A T c V) (hUV : IsSliceHomBijective k A T c (U ⊓ V)) :
    IsSliceEquivalence k A T c (U ⊔ V) := by
  refine isEquivalenceOn_of_cover (restrictionPatch (E := E) le_sup_left)
    (restrictionPatch (E := E) le_sup_right)
    (restrictionPatch (E := E) (inf_le_left.trans le_sup_left)) ?_ ?_ hU hV hUV
    (fun G ↦ ?_) (fun F ↦ ?_) (fun G hG ↦ ?_) (fun G hG ↦ ?_)
  · ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨(v.1, Opens.inclusion inf_le_left v.2.1, v.2.2), rfl⟩,
        ⟨(v.1, Opens.inclusion inf_le_right v.2.1, v.2.2), rfl⟩⟩
    · rintro ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
      have e : (v'.2.1 : M) = v.2.1 := congrArg (fun p ↦ (p.2.1 : M)) (hv'.trans hv.symm)
      exact ⟨(v.1, ⟨v.2.1, v.2.1.2, e ▸ v'.2.1.2⟩, v.2.2), hv⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases (z.2.1.2 : (z.2.1 : M) ∈ (U : Set M) ∪ V) with h | h
    exacts [.inl ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩, .inr ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩]
  · rw [← restrictCovectors_kernelLift_inclusion A T (le_sup_left : U ≤ U ⊔ V),
      ← restrictCovectors_kernelLift_inclusion A T (le_sup_right : V ≤ U ⊔ V)]
    refine microClass_iff_of_cover (isSmoothOpenEmbedding_kernelRestriction T _)
      (isSmoothOpenEmbedding_kernelRestriction T _) (eq_univ_of_forall fun z ↦ ?_) _ G
    rcases (z.2.1.2 : (z.2.1 : M) ∈ (U : Set M) ∪ V) with h | h
    exacts [.inl ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩, .inr ⟨(z.1, ⟨_, h⟩, z.2.2), rfl⟩]
  · rw [← restrictCovectors_conormalDiagonal_inclusion (le_sup_left : U ≤ U ⊔ V),
      ← restrictCovectors_conormalDiagonal_inclusion (le_sup_right : V ≤ U ⊔ V)]
    refine microClass_iff_of_cover (isSmoothOpenEmbedding_parameterRestriction _)
      (isSmoothOpenEmbedding_parameterRestriction _) (eq_univ_of_forall fun z ↦ ?_) _ F
    rcases (z.2.2 : (z.2 : M) ∈ (U : Set M) ∪ V) with h | h
    exacts [.inl ⟨(z.1, ⟨_, h⟩), rfl⟩, .inr ⟨(z.1, ⟨_, h⟩), rfl⟩]
  · rw [← restrictCovectors_kernelLift_inclusion A T (le_sup_left : U ≤ U ⊔ V)] at hG
    rw [← restrictCovectors_kernelLift_inclusion A T
      (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)]
    refine microClass_of_range_subset (isSmoothOpenEmbedding_kernelRestriction T _)
      (isSmoothOpenEmbedding_kernelRestriction T _) ?_ _ hG
    rintro _ ⟨v, rfl⟩
    exact ⟨(v.1, Opens.inclusion inf_le_left v.2.1, v.2.2), rfl⟩
  · rw [← restrictCovectors_kernelLift_inclusion A T (le_sup_right : V ≤ U ⊔ V)] at hG
    rw [← restrictCovectors_kernelLift_inclusion A T
      (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)]
    refine microClass_of_range_subset (isSmoothOpenEmbedding_kernelRestriction T _)
      (isSmoothOpenEmbedding_kernelRestriction T _) ?_ _ hG
    rintro _ ⟨v, rfl⟩
    exact ⟨(v.1, Opens.inclusion inf_le_right v.2.1, v.2.2), rfl⟩

/-- The equivalence holds on finite unions when it holds on the members and bijectivity holds on
every open set. -/
theorem isSliceEquivalence_foldr_sup (hbij : ∀ W : Opens M, IsSliceHomBijective k A T c W)
    (l : List (Opens M)) (hl : ∀ U ∈ l, IsSliceEquivalence k A T c U) :
    IsSliceEquivalence k A T c (l.foldr (· ⊔ ·) ⊥) := by
  induction l with
  | nil => exact isSliceEquivalence_bot
  | cons U l ih =>
    exact (hl U List.mem_cons_self).sup (ih fun V hV ↦ hl V (List.mem_cons_of_mem _ hV)) (hbij _)

end MicrolocalSheaf
