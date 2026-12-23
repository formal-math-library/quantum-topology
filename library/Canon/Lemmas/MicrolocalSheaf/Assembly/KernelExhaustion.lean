import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelSlice
import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelSliceChart
import Canon.Lemmas.MicrolocalSheaf.Assembly.ProductExhaustion
import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFragmentation
import Canon.MicrolocalSheaf.SheafQuantization

/-!
# The slice equivalence of an isotopy and the uniqueness and existence it gives

Over a finite union of boxes and an interval of times with compact closure in the domain an
isotopy agrees with a composition of fragments, so the slice at time zero is an equivalence of
classes there. Exhausting the manifold and the interval glues these equivalences; existence of a
kernel and uniqueness of isomorphisms between two follow.

## Main statements

* `MicrolocalSheaf.isEquivalenceOn_timeZeroSlice`.
* `MicrolocalSheaf.existsUnique_iso_of_isEquivalenceOn`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

/-- When a functor is bijective on morphisms between the objects of a class, an isomorphism
between the images of two of them lifts to exactly one isomorphism. -/
theorem existsUnique_iso_of_isEquivalenceOn {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    {F : C ⥤ D} {P : ObjectProperty C} {Q : ObjectProperty D} (h : F.IsEquivalenceOn P Q)
    {K K' : C} (hK : P K) (hK' : P K') {Z : D} (α : F.obj K ≅ Z) (α' : F.obj K' ≅ Z) :
    ∃! e : K ≅ K', F.map e.hom ≫ α'.hom = α.hom := by
  obtain ⟨f, hf⟩ := (h.isHomBijective K K' hK hK').map_bijective.2 (α.hom ≫ α'.inv)
  obtain ⟨g, hg⟩ := (h.isHomBijective K' K hK' hK).map_bijective.2 (α'.hom ≫ α.inv)
  refine ⟨⟨f, g, ?_, ?_⟩, by simp [hf], fun e he ↦ Iso.ext ?_⟩
  · exact (h.isHomBijective K K hK hK).map_bijective.1 (by simp [hf, hg])
  · exact (h.isHomBijective K' K' hK' hK').map_bijective.1 (by simp [hf, hg])
  · exact (h.isHomBijective K K' hK hK').map_bijective.1 (by
      rw [hf, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id])

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]

/-- The data from which the slice equivalence is assembled: the equivalence of a model fragment
and propagation along the line. -/
structure SliceInput (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] : Prop where
  model : ∀ a : ChartFragment ℝ E₀ E₀, a.chart = OpenPartialHomeomorph.refl E₀ →
    (∀ x w, a.profile (0, x, w) = 0) → ∀ (σ : E₀ × ℝ →L[ℝ] ℝ)
      (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ × ℝ)) (E₀ × (E₀ × ℝ)))),
      IsAdmissible B →
      (derivedPullback k (timeGraph (M := E₀) (σ : C(E₀ × ℝ, ℝ)))).IsEquivalenceOn
        (microClass (𝓘(ℝ, E₀).prod (𝓘(ℝ, E₀ × ℝ).prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
        (microClass (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ × ℝ)) (familySlice a.toMap σ B))
  propagation : ∀ (U W : Opens M) (σ : C(W × ℝ, ℝ)),
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ σ →
    ∀ B : Set (Manifold.CotangentBundle ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) (U × (W × ℝ))),
      (derivedPullback k (timeGraph (M := U) σ)).IsEquivalenceOn
        (microClass ((𝓡 n).prod (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
          (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle (𝓡 n) U → _) B))
        (microClass ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) B)
  propagation_base : ∀ (W : Opens M),
    (derivedPullback k (timeGraph (M := M) (0 : C(W, ℝ)))).IsEquivalenceOn
      (microClass ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ)))
        (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle (𝓡 n) M → _) (conormalDiagonal W)))
      (microClass ((𝓡 n).prod (𝓡 n)) (conormalDiagonal W))

/-- Over a finite union of boxes the slice at time zero of the lift by a composition of fragments
is an equivalence of classes. -/
theorem SliceInput.isSliceEquivalence (inp : SliceInput (n := n) (M := M) k E₀)
    (L : E₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {T : Opens ℝ} {a b : ℝ}
    (hT : (T : Set ℝ) = Ioo a b) (c : T)
    (l : List (ChartFragment ℝ (EuclideanSpace ℝ (Fin n)) M))
    (h0 : ∀ f ∈ l, ∀ x w, f.profile ((c : ℝ), x, w) = 0) (boxes : List (Opens M))
    (hboxes : ∀ U ∈ boxes, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      IsChartOntoModel e ∧ IsBox e U) :
    IsSliceEquivalence k (composeFragments l) T c (boxes.foldr (· ⊔ ·) ⊥) := by
  obtain ⟨φ, hφ⟩ := exists_timeDiffeomorph hT c
  have hbox : ∀ (U : Opens M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      IsChartOntoModel e → IsBox e U → IsSliceEquivalence k (composeFragments l) T c U := by
    intro U e he hU
    rcases eq_or_ne U ⊥ with rfl | hne
    · exact isSliceEquivalence_bot
    · obtain ⟨d⟩ := hU.diffeomorph (Opens.ne_bot_iff_nonempty U |>.1 hne) he
      let Ls : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓘(ℝ, E₀)⟯ E₀ :=
        L.symm.toContinuousLinearEquiv.toDiffeomorph
      exact isEquivalenceOn_kernelSlice_of_diffeomorph k inp.model (inp.propagation · U)
        (inp.propagation_base U) L (d.trans Ls) φ hφ l h0
  have hchart : ∀ (U : Opens M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      IsChartOntoModel e → (U : Set M) ⊆ e.source →
        IsSliceHomBijective k (composeFragments l) T c U := by
    intro U e he hU
    refine isSliceHomBijective_of_basis (B := {V | IsBox e V})
      (fun V hV ↦ (hbox V e he hV).isHomBijective) (fun V hV V' hV' ↦ hV.inf hV') fun x hx ↦ ?_
    obtain ⟨V, hV, hxV, hVU, -⟩ := exists_isBox (hU hx) he.target_eq hx
    exact ⟨V, hV, hxV, hVU⟩
  have hall : ∀ U : Opens M, IsSliceHomBijective k (composeFragments l) T c U := fun U ↦ by
    refine isSliceHomBijective_of_basis
      (B := {V | ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        IsChartOntoModel e ∧ (V : Set M) ⊆ e.source})
      (fun V ⟨e, he, hV⟩ ↦ hchart V e he hV)
      (fun V ⟨e, he, hV⟩ V' _ ↦ ⟨e, he, inter_subset_left.trans hV⟩) fun x hx ↦ ?_
    obtain ⟨e, he, hxe⟩ := exists_isChartOntoModel (E := EuclideanSpace ℝ (Fin n)) x
    exact ⟨U ⊓ ⟨e.source, e.open_source⟩, ⟨e, he, inter_subset_right⟩, ⟨hx, hxe⟩, inf_le_left⟩
  refine isSliceEquivalence_foldr_sup hall boxes fun U hU ↦ ?_
  obtain ⟨e, he, hU⟩ := hboxes U hU
  exact hbox U e he hU

variable {J : Opens ℝ} {Φ : ℝ → Manifold.CotangentBundle (𝓡 n) M → Manifold.CotangentBundle (𝓡 n) M}
  (hΦ : IsHomogeneousHamiltonianIsotopy (𝓡 n) (J : Set ℝ) Φ)
include hΦ

omit [SecondCountableTopology M] in
/-- Over a finite union of boxes with compact closure and an interval with closure in the domain,
the isotopy agrees with a composition of fragments trivial at time zero. -/
theorem exists_fragments_on {T : Opens ℝ} {a b : ℝ} (hT : (T : Set ℝ) = Ioo a b) (ha : a < 0)
    (hb : 0 < b) (hab : Icc a b ⊆ J) {W : Opens M} {K : Set M} (hK : IsCompact K)
    (hWK : (W : Set M) ⊆ K) :
    ∃ l : List (ChartFragment ℝ (EuclideanSpace ℝ (Fin n)) M),
      (∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) ∧
      ∀ t ∈ T, ∀ q ∈ puncturedCotangent (𝓡 n), q.proj ∈ W → composeFragments l (t, q) = Φ t q ∧
        timeCovariable (composeFragments l) (t, q) =
          -generatingHamiltonian (𝓡 n) Φ t (Φ t q) := by
  obtain ⟨l, T', O, -, -, hT', -, hO, h0, h⟩ :=
    hΦ.exists_composeFragments J.2 ha.le hb.le hab hK
  refine ⟨l, h0, fun t ht q hq hqW ↦ h t (hT' ?_) q hq (hO (hWK hqW))⟩
  exact Ioo_subset_Icc_self (hT ▸ (ht : t ∈ (T : Set ℝ)))

/-- The restriction of the isotopy's class to a product with an interval, compared at time zero. -/
theorem SliceInput.isEquivalenceOn_kernelSlice (inp : SliceInput (n := n) (M := M) k E₀)
    (L : E₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {T : Opens ℝ} {a b : ℝ}
    (hT : (T : Set ℝ) = Ioo a b) (ha : a < 0) (hb : 0 < b) (hab : Icc a b ⊆ J) (hTJ : T ≤ J)
    (h0T : (0 : ℝ) ∈ T) {W : Opens M} {K : Set M} (hK : IsCompact K) (hWK : (W : Set M) ⊆ K)
    (hW : ∃ boxes : List (Opens M), W = boxes.foldr (· ⊔ ·) ⊥ ∧
      ∀ U ∈ boxes, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        IsChartOntoModel e ∧ IsBox e U) :
    (derivedPullback k (kernelSlice W (⟨0, h0T⟩ : T))).IsEquivalenceOn
      (microClass ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ)))
        (restrictCovectors ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ)))
          (kernelInclusion W hTJ) (isotopyLagrangian (𝓡 n) J Φ)))
      (microClass ((𝓡 n).prod (𝓡 n)) (conormalDiagonal W)) := by
  obtain ⟨l, h0, hA⟩ := exists_fragments_on hΦ hT ha hb hab hK hWK
  rw [restrictCovectors_isotopyLagrangian W hTJ hA]
  obtain ⟨boxes, rfl, hboxes⟩ := hW
  exact inp.isSliceEquivalence k L hT ⟨0, h0T⟩ l h0 boxes hboxes

/-- The objects that restrict into the classes of the isotopy on an exhaustion. -/
def kernelClass (W : ℕ → Opens M) (T : ℕ → Opens ℝ) (hTJ : ∀ i, T i ≤ J) :
    ObjectProperty (SheafDerived k (TopCat.of (M × M × J))) :=
  fun G ↦ ∀ i, microClass ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ)))
    (restrictCovectors ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ)))
      (kernelInclusion (W i) (hTJ i)) (isotopyLagrangian (𝓡 n) J Φ))
    ((derivedPullback k (kernelInclusion (W i) (hTJ i))).obj G)

omit hΦ in
/-- The objects that restrict into the classes of the conormal of the diagonal on an exhaustion. -/
def diagonalClass (W : ℕ → Opens M) :
    ObjectProperty (SheafDerived k (TopCat.of (M × M))) :=
  fun F ↦ ∀ i, microClass ((𝓡 n).prod (𝓡 n)) (conormalDiagonal (W i))
    ((derivedPullback k (parameterInclusion (W i))).obj F)

/-- Inverse image along the slice at time zero is an equivalence between the classes of objects on
an exhaustion by finite unions of boxes and intervals. -/
theorem isEquivalenceOn_timeZeroSlice (inp : SliceInput (n := n) (M := M) k E₀)
    (L : E₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (h0 : (0 : ℝ) ∈ J)
    {W : ℕ → Opens M} {K : ℕ → Set M} (hW : Monotone W) (hWcov : ∀ x, ∃ i, x ∈ W i)
    (hK : ∀ i, IsCompact (K i) ∧ (W i : Set M) ⊆ K i)
    (hboxes : ∀ i, ∃ boxes : List (Opens M), W i = boxes.foldr (· ⊔ ·) ⊥ ∧
      ∀ U ∈ boxes, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        IsChartOntoModel e ∧ IsBox e U)
    {T : ℕ → Opens ℝ} {a b : ℕ → ℝ} (hT : ∀ i, (T i : Set ℝ) = Ioo (a i) (b i))
    (hab : ∀ i, a i < 0 ∧ 0 < b i ∧ Icc (a i) (b i) ⊆ J) (hTJ : ∀ i, T i ≤ J) (hTm : Monotone T)
    (hTcov : ∀ t ∈ J, ∃ i, t ∈ T i) :
    (derivedPullback k (timeZeroSlice M J h0)).IsEquivalenceOn
      (kernelClass (Φ := Φ) k W T hTJ) (diagonalClass (n := n) k W) := by
  have h0T : ∀ i, (0 : ℝ) ∈ T i := fun i ↦ by
    show (0 : ℝ) ∈ (T i : Set ℝ)
    rw [hT]
    exact ⟨(hab i).1, (hab i).2.1⟩
  let patch : ℕ → SlicePatch (timeZeroSlice M J h0) := fun i ↦
    { source := TopCat.of (M × W i)
      target := TopCat.of (M × (W i × T i))
      incl := parameterInclusion (W i)
      incl' := kernelInclusion (W i) (hTJ i)
      slice := kernelSlice (W i) ⟨0, h0T i⟩
      isOpenEmbedding_incl :=
        (isSmoothOpenEmbedding_parameterInclusion (E := EuclideanSpace ℝ (Fin n))
          (W i)).isOpenEmbedding
      isOpenEmbedding_incl' :=
        (isSmoothOpenEmbedding_kernelInclusion (E := EuclideanSpace ℝ (Fin n))
          (W i) (hTJ i)).isOpenEmbedding
      comm := rfl
      preimage_range := by
        rintro z ⟨v, hv⟩
        exact ⟨(v.1, v.2.1), (congrArg (fun p ↦ (p.1, p.2.1)) hv :)⟩ }
  have hsub : ∀ i, (patch i).carrier ⊆ (patch (i + 1)).carrier := by
    rintro i _ ⟨v, rfl⟩
    exact ⟨(v.1, Opens.inclusion (hW (Nat.le_succ i)) v.2.1,
      Opens.inclusion (hTm (Nat.le_succ i)) v.2.2), rfl⟩
  refine isEquivalenceOn_of_exhaustion patch hsub (fun z ↦ ?_)
    (fun i ↦ inp.isEquivalenceOn_kernelSlice k hΦ L (hT i) (hab i).1 (hab i).2.1 (hab i).2.2
      (hTJ i) (h0T i) (hK i).1 (hK i).2 (hboxes i))
    (fun G ↦ Iff.rfl) (fun F ↦ Iff.rfl) fun i G hG ↦ ?_
  · obtain ⟨i, hi⟩ := hWcov z.2.1
    obtain ⟨j, hj⟩ := hTcov z.2.2 z.2.2.2
    exact ⟨max i j, (z.1, ⟨_, hW (le_max_left i j) hi⟩, ⟨_, hTm (le_max_right i j) hj⟩), rfl⟩
  · exact microClass_of_range_subset (isSmoothOpenEmbedding_kernelInclusion _ _)
      (isSmoothOpenEmbedding_kernelInclusion _ _) (hsub i) _ hG

omit hΦ [T2Space M] [SecondCountableTopology M] [HasDerivedCategory.{w'} (ModuleCat.{u} k)] in
/-- An object of the class of the isotopy on an exhaustion is locally bounded with micro-support
in the lifted graph and the zero section. -/
theorem isLocallyBounded_and_subset_of_kernelClass {W : ℕ → Opens M} {T : ℕ → Opens ℝ}
    {hTJ : ∀ i, T i ≤ J} (hcov : ∀ z : M × M × J, ∃ i, z.2.1 ∈ W i ∧ (z.2.2 : ℝ) ∈ T i)
    {G : SheafDerived k (TopCat.of (M × M × J))} (hG : kernelClass (Φ := Φ) k W T hTJ G) :
    IsLocallyBounded G ∧ microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) G ⊆
      isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} := by
  refine ⟨fun z ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨i, hW, hT⟩ := hcov z
    obtain ⟨a, b, h⟩ := (hG i).1
    have hj := (isSmoothOpenEmbedding_kernelInclusion (E := EuclideanSpace ℝ (Fin n))
      (W i) (hTJ i)).isOpenEmbedding
    refine ⟨range (kernelInclusion (W i) (hTJ i)),
      hj.isOpen_range.mem_nhds ⟨(z.1, ⟨_, hW⟩, ⟨_, hT⟩), rfl⟩, a, b, ?_⟩
    rintro _ ⟨v, rfl⟩ j hj'
    exact (h v j hj').of_iso (derivedPullbackHomologyStalkIso _ v j G).symm
  · obtain ⟨i, hW, hT⟩ := hcov q.proj
    exact (isSmoothOpenEmbedding_kernelInclusion (W i) (hTJ i)).mem_of_restrict_subset (hG i) hq
      ⟨(q.proj.1, ⟨_, hW⟩, ⟨_, hT⟩), rfl⟩

end MicrolocalSheaf
