import Canon.Geometry.Manifold.Bordism.SmoothCob.Monoidal
import Canon.Lemmas.Bordism.OpenClosedEquivalence
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.EmbeddingImage
import Canon.Lemmas.Manifold.InducedBoundaryOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Disjoint unions of closed oriented manifolds and of their cobordisms

`ClosedOrientedManifold.IsDisjointUnion i i'` says that the images of two orientation-preserving
smooth embeddings are complementary. This is the case exactly when `i` and `i'` are the two parts of
an orientation-preserving diffeomorphism from the sum manifold. So a disjoint union is determined
by its summands, up to a unique diffeomorphism compatible with the inclusions; it is commutative,
and the empty manifold is its unit.

In the same way a cobordism `V` is the disjoint union of `W` and `W'` exactly when it is
diffeomorphic to the sum of the two, relative to the ends: on the classes this is the tensor product
of the bordism category. The ends of a disjoint union are the disjoint unions of the ends.
-/

open Set Topology Function Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SmoothCob.SumOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {m : ℕ}

/-- A smooth map on a disjoint union preserves orientations exactly when its two parts do. -/
theorem isPreservedBy_sumElim_iff {o : TangentOrientation I M m} {o' : TangentOrientation I M' m}
    {q : TangentOrientation I P m} {f : M → P} {g : M' → P} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) :
    (sum o o').IsPreservedBy q (Sum.elim f g) ↔ o.IsPreservedBy q f ∧ o'.IsPreservedBy q g := by
  refine ⟨fun h => ⟨fun y b b' hb => h (.inl y) b b' fun i => ?_,
    fun y b b' hb => h (.inr y) b b' fun i => ?_⟩, fun h => isPreservedBy_sumElim hf hg h.1 h.2⟩
  · have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hf.sumElim hg (Sum.inl y)).mdifferentiableAt (by simp))
      ((ContMDiff.inl (I := I) (n := ∞) (M' := M') y).mdifferentiableAt (by simp))
    have hcomp : Sum.elim f g ∘ Sum.inl = f := rfl
    rw [hcomp, mfderiv_sumInl (p := Sum.inl y)] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key)
  · have key := mfderiv_comp (I' := I) (I'' := I) y
      ((hf.sumElim hg (Sum.inr y)).mdifferentiableAt (by simp))
      ((ContMDiff.inr (I := I) (n := ∞) (M := M) y).mdifferentiableAt (by simp))
    have hcomp : Sum.elim f g ∘ Sum.inr = g := rfl
    rw [hcomp, mfderiv_sumInr] at key
    exact (hb i).trans (congrArg (fun L => L (b i)) key)

end SmoothCob.SumOrientation

namespace ClosedOrientedManifold

open SmoothCob SmoothCob.SumObject

variable {n : ℕ} {Y Y' Z Z' : ClosedOrientedManifold.{u} n} {i : Y → Z} {i' : Y' → Z}

/-- The sum of two closed oriented manifolds is their disjoint union. -/
theorem isDisjointUnion_sum (Y Y' : ClosedOrientedManifold.{u} n) :
    IsDisjointUnion (Y := Y) (Y' := Y') (Z := sum Y Y') Sum.inl Sum.inr :=
  ⟨.sumInl, .sumInr, SumOrientation.isPreservedBy_inl _ _, SumOrientation.isPreservedBy_inr _ _,
    isCompl_range_inl_range_inr⟩

/-- Disjoint union is commutative. -/
theorem IsDisjointUnion.symm (h : IsDisjointUnion i i') : IsDisjointUnion i' i :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

/-- **A disjoint union is an orientation-preserving diffeomorphism from the sum**: `Z` is the
disjoint union of `Y` and `Y'` along `i` and `i'` exactly when `i` and `i'` are the two parts of
such a diffeomorphism `Y ⊔ Y' → Z`. -/
theorem isDisjointUnion_iff :
    IsDisjointUnion i i' ↔ ∃ φ : OrientedDiffeo (sum Y Y') Z, ⇑φ.toDiffeo = Sum.elim i i' := by
  constructor
  · rintro ⟨h, h', ho, ho', hc⟩
    obtain ⟨φ, hφ⟩ := h.exists_diffeomorph_sum h' hc
    have hφo : (sum Y Y').orientation.IsPreservedBy Z.orientation φ := by
      rw [hφ]
      exact SumOrientation.isPreservedBy_sumElim h.contMDiff h'.contMDiff ho ho'
    exact ⟨⟨φ, hφo, hφo.symm_diffeomorph⟩, hφ⟩
  · rintro ⟨φ, hφ⟩
    have hi : φ.toDiffeo ∘ Sum.inl = i := funext fun y => congrFun hφ (Sum.inl y)
    have hi' : φ.toDiffeo ∘ Sum.inr = i' := funext fun y => congrFun hφ (Sum.inr y)
    have h : IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ i :=
      hi ▸ (IsSmoothEmbedding.sumInl (M := Y) (M' := Y')).diffeomorph_comp φ.toDiffeo
    have h' : IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ i' :=
      hi' ▸ (IsSmoothEmbedding.sumInr (M := Y) (M' := Y')).diffeomorph_comp φ.toDiffeo
    have ho := (SumOrientation.isPreservedBy_sumElim_iff (o := Y.orientation) (o' := Y'.orientation)
      (q := Z.orientation) h.contMDiff h'.contMDiff).1 (hφ ▸ φ.isPreservedBy)
    exact ⟨h, h', ho.1, ho.2, (exists_diffeomorph_eq_sumElim_iff.1 ⟨φ.toDiffeo, hφ⟩).2.2.2.2⟩

/-- **Uniqueness of disjoint unions**: two disjoint unions of the same manifolds are related by an
orientation-preserving diffeomorphism compatible with the inclusions, and by only one map. -/
theorem IsDisjointUnion.exists_orientedDiffeo {j : Y → Z'} {j' : Y' → Z'}
    (h : IsDisjointUnion i i') (h' : IsDisjointUnion j j') :
    ∃ φ : OrientedDiffeo Z Z', (φ.toDiffeo ∘ i = j ∧ φ.toDiffeo ∘ i' = j') ∧
      ∀ f : Z → Z', f ∘ i = j → f ∘ i' = j' → f = φ.toDiffeo := by
  obtain ⟨φ, hφ⟩ := isDisjointUnion_iff.1 h
  obtain ⟨ψ, hψ⟩ := isDisjointUnion_iff.1 h'
  have key : ∀ x, ψ.toDiffeo (φ.toDiffeo.symm (Sum.elim i i' x)) = Sum.elim j j' x := fun x => by
    rw [← hφ, ← hψ]
    exact congrArg ψ.toDiffeo (φ.toDiffeo.symm_apply_apply x)
  have e : ∀ y, ψ.toDiffeo (φ.toDiffeo.symm (i y)) = j y := fun y => key (Sum.inl y)
  have e' : ∀ y, ψ.toDiffeo (φ.toDiffeo.symm (i' y)) = j' y := fun y => key (Sum.inr y)
  refine ⟨φ.symm.trans ψ, ⟨funext e, funext e'⟩, fun f hf hf' => funext fun z => ?_⟩
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ : z ∈ range i ∪ range i' := h.2.2.2.2.sup_eq_top.ge (mem_univ z)
  · exact (congrFun hf y).trans (e y).symm
  · exact (congrFun hf' y).trans (e' y).symm

/-- **The empty manifold is a unit**: `Z` is the disjoint union of `Y` and an empty manifold exactly
when `i` is an orientation-preserving diffeomorphism. -/
theorem isDisjointUnion_iff_of_isEmpty [IsEmpty Y'] :
    IsDisjointUnion i i' ↔ ∃ φ : OrientedDiffeo Y Z, ⇑φ.toDiffeo = i := by
  constructor
  · rintro ⟨h, -, ho, -, hc⟩
    have hr : range i = range (id : Z → Z) := by
      rw [range_id, hc.eq_compl, range_eq_empty, compl_empty]
    obtain ⟨φ, hφ⟩ := h.exists_diffeomorph_of_range_eq (IsSmoothEmbedding.id (I := 𝓡 n)) hr
    have e : ⇑φ = i := funext hφ
    have hφo : Y.orientation.IsPreservedBy Z.orientation φ := e ▸ ho
    exact ⟨⟨φ, hφo, hφo.symm_diffeomorph⟩, e⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨IsSmoothEmbedding.id.diffeomorph_comp φ.toDiffeo,
      ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun y => isEmptyElim y⟩,
        .of_subsingleton _⟩, φ.isPreservedBy, fun y => isEmptyElim y, ?_⟩
    rw [range_eq_empty i', φ.range_eq]
    exact isCompl_top_bot

/-- The two maps of a disjoint union have no value in common. -/
theorem IsDisjointUnion.ne (h : IsDisjointUnion i i') (y : Y) (y' : Y') : i y ≠ i' y' := fun e =>
  disjoint_left.1 h.2.2.2.2.disjoint ⟨y, rfl⟩ ⟨y', e.symm⟩

/-- A connected manifold is not the disjoint union of two nonempty manifolds. -/
theorem not_isDisjointUnion_of_preconnectedSpace [PreconnectedSpace Z] [Nonempty Y] [Nonempty Y'] :
    ¬ IsDisjointUnion i i' := by
  rintro ⟨h, h', -, -, hc⟩
  have hcl : IsClopen (range i) := by
    refine ⟨(isCompact_range h.isEmbedding.continuous).isClosed, ?_⟩
    rw [hc.eq_compl]
    exact (isCompact_range h'.isEmbedding.continuous).isClosed.isOpen_compl
  rcases isClopen_iff.1 hcl with h0 | h0
  · exact (range_nonempty i).ne_empty h0
  · exact (range_nonempty i').ne_empty (by rw [hc.symm.eq_compl, h0, compl_univ])

/-- In a disjoint union the orientation of a nonempty summand cannot be reversed. -/
theorem IsDisjointUnion.not_isPreservedBy_neg [Nonempty Y] (h : IsDisjointUnion i i') :
    ¬ Y.orientation.neg.IsPreservedBy Z.orientation i := by
  intro h'
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i := by
    refine h.1.isLocalDiffeomorph_of_isOpen_range ?_
    rw [h.2.2.2.2.eq_compl]
    exact (isCompact_range h.2.1.isEmbedding.continuous).isClosed.isOpen_compl
  let b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b' := b.map ((hd y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have h1 := h.2.2.1 y b b' fun _ => rfl
  have h2 := h' y b b' fun _ => rfl
  have h3 : b.orientation = -Y.orientation.toFun y ↔ b.orientation ≠ Y.orientation.toFun y :=
    orientation_eq_neg_iff b _
  exact iff_not_self (h1.trans (h2.symm.trans h3))

namespace Cobordism

variable {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : ClosedOrientedManifold.{u} n} {V : Cobordism Z₀ Z₁}
  {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₀' Y₁'} {a : Y₀ → Z₀} {a' : Y₀' → Z₀} {b : Y₁ → Z₁}
  {b' : Y₁' → Z₁}

/-- The sum of two cobordisms is their disjoint union. -/
theorem isDisjointUnion_cobordismSum (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁') :
    (cobordismSum W W').IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr :=
  ⟨Sum.inl, Sum.inr, .sumInl, .sumInr, SumOrientation.isPreservedBy_inl _ _,
    SumOrientation.isPreservedBy_inr _ _, isCompl_range_inl_range_inr, rfl, rfl, rfl, rfl⟩

/-- Disjoint union of cobordisms is commutative. -/
theorem IsDisjointUnion.symm (h : V.IsDisjointUnion W W' a a' b b') :
    V.IsDisjointUnion W' W a' a b' b := by
  obtain ⟨k, k', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨k', k, h2, h1, h4, h3, h5.symm, h7, h6, h9, h8⟩

/-- **A disjoint union of cobordisms is a diffeomorphic copy of their sum**, by a diffeomorphism
that preserves the orientations and respects the ends. -/
theorem isDisjointUnion_iff : V.IsDisjointUnion W W' a a' b b' ↔
    ∃ φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (cobordismSum W W').W V.W ∞,
      (cobordismSum W W').orientation.IsPreservedBy V.orientation φ ∧
        φ ∘ (cobordismSum W W').inclIn = V.inclIn ∘ Sum.elim a a' ∧
          φ ∘ (cobordismSum W W').inclOut = V.inclOut ∘ Sum.elim b b' := by
  constructor
  · rintro ⟨k, k', hk, hk', ho, ho', hc, h1, h2, h3, h4⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (cobordismSum W W').W V.W ∞, ⇑φ = Sum.elim k k' := hk.exists_diffeomorph_sum hk' hc
    refine ⟨φ, ?_, funext ?_, funext ?_⟩
    · rw [hφ]
      exact SumOrientation.isPreservedBy_sumElim hk.contMDiff hk'.contMDiff ho ho'
    · rw [hφ]
      rintro (y | y)
      exacts [congrFun h1 y, congrFun h2 y]
    · rw [hφ]
      rintro (y | y)
      exacts [congrFun h3 y, congrFun h4 y]
  · rintro ⟨φ, hφ, h, h'⟩
    have hk : IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (φ ∘ (Sum.inl : W.W → W.W ⊕ W'.W)) :=
      IsSmoothEmbedding.sumInl.diffeomorph_comp φ
    have hk' : IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (φ ∘ (Sum.inr : W'.W → W.W ⊕ W'.W)) :=
      IsSmoothEmbedding.sumInr.diffeomorph_comp φ
    have e : ⇑φ = Sum.elim (φ ∘ (Sum.inl : W.W → W.W ⊕ W'.W))
        (φ ∘ (Sum.inr : W'.W → W.W ⊕ W'.W)) := funext (by rintro (x | x) <;> rfl)
    have ho := (SumOrientation.isPreservedBy_sumElim_iff (o := W.orientation) (o' := W'.orientation)
      (q := V.orientation) hk.contMDiff hk'.contMDiff).1 (e ▸ hφ)
    exact ⟨_, _, hk, hk', ho.1, ho.2, (exists_diffeomorph_eq_sumElim_iff.1 ⟨φ, e⟩).2.2.2.2,
      funext fun y => congrFun h (Sum.inl y), funext fun y => congrFun h (Sum.inr y),
      funext fun y => congrFun h' (Sum.inl y), funext fun y => congrFun h' (Sum.inr y)⟩

/-- A cobordism between sum manifolds is the disjoint union of `W` and `W'`, along the inclusions of
the summands, exactly when it is diffeomorphic to their sum. -/
theorem isDisjointUnion_iff_diffeomorphic {V : Cobordism (sum Y₀ Y₀') (sum Y₁ Y₁')} :
    V.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr ↔
      (cobordismSum W W').Diffeomorphic V := by
  have e : V.inclIn ∘ Sum.elim (Sum.inl : Y₀ → Y₀ ⊕ Y₀') Sum.inr = V.inclIn :=
    congrArg (V.inclIn ∘ ·) Sum.elim_inl_inr
  have e' : V.inclOut ∘ Sum.elim (Sum.inl : Y₁ → Y₁ ⊕ Y₁') Sum.inr = V.inclOut :=
    congrArg (V.inclOut ∘ ·) Sum.elim_inl_inr
  refine isDisjointUnion_iff.trans (exists_congr fun φ => and_congr_right fun _ => ?_)
  exact and_congr ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
    ⟨fun h => h.trans e', fun h => h.trans e'.symm⟩

open MonoidalCategory in
/-- **The disjoint union is the tensor product of the bordism category**: a cobordism between sum
manifolds is the disjoint union of `W` and `W'`, along the inclusions of the summands, exactly when
its class is the tensor product of their classes. -/
theorem isDisjointUnion_iff_tensorHom {X₀ X₁ X₀' X₁' : SmoothCob.{u} n}
    {W : Cobordism X₀.toManifold X₁.toManifold} {W' : Cobordism X₀'.toManifold X₁'.toManifold}
    {V : Cobordism (X₀ ⊗ X₀').toManifold (X₁ ⊗ X₁').toManifold} :
    V.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr ↔
      @Eq (X₀ ⊗ X₀' ⟶ X₁ ⊗ X₁') ((W.toClass : X₀ ⟶ X₁) ⊗ₘ (W'.toClass : X₀' ⟶ X₁')) V.toClass :=
  isDisjointUnion_iff_diffeomorphic.trans (diffeomorphic_equivalence.quot_mk_eq_iff _ _).symm

/-- An orientation-preserving diffeomorphism of cobordisms which maps the ends into the ends is, on
the incoming end, an orientation-preserving diffeomorphism. -/
theorem exists_orientedDiffeo_in {X₀ X₁ : ClosedOrientedManifold.{u} n} {S : Cobordism X₀ X₁}
    {A : X₀ → Z₀} {B : X₁ → Z₁} (φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) S.W V.W ∞)
    (hφ : S.orientation.IsPreservedBy V.orientation φ) (h : φ ∘ S.inclIn = V.inclIn ∘ A)
    (h' : φ ∘ S.inclOut = V.inclOut ∘ B) : ∃ ψ : OrientedDiffeo X₀ Z₀, ⇑ψ.toDiffeo = A := by
  have hf : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ (φ ∘ S.inclIn) :=
    S.isSmoothEmbedding_inclIn.diffeomorph_comp φ
  have hr : range (φ ∘ S.inclIn) = range V.inclIn := by
    refine Subset.antisymm (h ▸ range_comp_subset_range A V.inclIn) ?_
    rintro _ ⟨z, rfl⟩
    have hz : V.inclIn z ∈ φ '' ((𝓡 n).prod (𝓡∂ 1)).boundary S.W := by
      rw [φ.isLocalDiffeomorph.image_boundary (by simp) φ.surjective, ← V.range_union]
      exact .inl ⟨z, rfl⟩
    rw [← S.range_union] at hz
    obtain ⟨_, ⟨x, rfl⟩ | ⟨x, rfl⟩, hx⟩ := hz
    · exact ⟨x, hx⟩
    · exact absurd ⟨B x, (congrFun h' x).symm.trans hx⟩
        (disjoint_left.1 V.disjoint_range ⟨z, rfl⟩)
  obtain ⟨ψ, hψ⟩ := hf.exists_diffeomorph_of_range_eq V.isSmoothEmbedding_inclIn hr
  have e : ⇑ψ = A := funext fun x =>
    V.isSmoothEmbedding_inclIn.isEmbedding.injective ((hψ x).trans (congrFun h x))
  have hb := fun y c c' hc => TangentOrientation.isPreservedBy_of_isBoundaryOrientation φ ψ
    S.isSmoothEmbedding_inclIn V.isSmoothEmbedding_inclIn (S.range_union ▸ subset_union_left)
    (V.range_union ▸ subset_union_left) (funext fun x => (hψ x).symm) hφ
    S.isBoundaryOrientation_in V.isBoundaryOrientation_in y c c' hc
  have hψo : X₀.orientation.IsPreservedBy Z₀.orientation ψ := fun y c c' hc => by
    have := hb y c c' hc
    rw [orientation_eq_neg_iff c, orientation_eq_neg_iff c'] at this
    exact not_iff_not.1 this
  exact ⟨⟨ψ, hψo, hψo.symm_diffeomorph⟩, e⟩

/-- **The ends of a disjoint union are the disjoint unions of the ends.** -/
theorem IsDisjointUnion.ends (h : V.IsDisjointUnion W W' a a' b b') :
    ClosedOrientedManifold.IsDisjointUnion a a' ∧ ClosedOrientedManifold.IsDisjointUnion b b' := by
  obtain ⟨φ, hφ, h, h'⟩ := isDisjointUnion_iff.1 h
  refine ⟨ClosedOrientedManifold.isDisjointUnion_iff.2 (exists_orientedDiffeo_in φ hφ h h'),
    ClosedOrientedManifold.isDisjointUnion_iff.2 ?_⟩
  exact exists_orientedDiffeo_in (S := (cobordismSum W W').dual) (V := V.dual) φ
    (fun x c c' hc => neg_iff_neg c c' _ _ (hφ x c c' hc)) h' h

/-- **Uniqueness of disjoint unions of cobordisms**: two cobordisms that are disjoint unions of the
same pieces along the same maps are diffeomorphic, relative to the ends. -/
theorem IsDisjointUnion.diffeomorphic {V' : Cobordism Z₀ Z₁} (h : V.IsDisjointUnion W W' a a' b b')
    (h' : V'.IsDisjointUnion W W' a a' b b') : V.Diffeomorphic V' := by
  obtain ⟨φ, hφ, hi, ho⟩ := isDisjointUnion_iff.1 h
  obtain ⟨ψ, hψ, hi', ho'⟩ := isDisjointUnion_iff.1 h'
  obtain ⟨⟨α, hα⟩, β, hβ⟩ := And.intro (ClosedOrientedManifold.isDisjointUnion_iff.1 h.ends.1)
    (ClosedOrientedManifold.isDisjointUnion_iff.1 h.ends.2)
  refine ⟨φ.symm.trans ψ, hφ.symm_diffeomorph.trans_diffeomorph hψ, funext fun z => ?_,
    funext fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := α.toDiffeo.surjective z
    have e := congrFun hi x
    have e' := congrFun hi' x
    rw [← hα] at e e'
    exact (congrArg (fun w => ψ (φ.symm w)) e).symm.trans
      ((congrArg ψ (φ.symm_apply_apply _)).trans e')
  · obtain ⟨x, rfl⟩ := β.toDiffeo.surjective z
    have e := congrFun ho x
    have e' := congrFun ho' x
    rw [← hβ] at e e'
    exact (congrArg (fun w => ψ (φ.symm w)) e).symm.trans
      ((congrArg ψ (φ.symm_apply_apply _)).trans e')

/-- A connected cobordism is not the disjoint union of two nonempty cobordisms. -/
theorem not_isDisjointUnion_of_preconnectedSpace [PreconnectedSpace V.W] [Nonempty W.W]
    [Nonempty W'.W] : ¬ V.IsDisjointUnion W W' a a' b b' := by
  rintro ⟨k, k', hk, hk', -, -, hc, -⟩
  have hcl : IsClopen (range k) := by
    refine ⟨(isCompact_range hk.isEmbedding.continuous).isClosed, ?_⟩
    rw [hc.eq_compl]
    exact (isCompact_range hk'.isEmbedding.continuous).isClosed.isOpen_compl
  rcases isClopen_iff.1 hcl with h0 | h0
  · exact (range_nonempty k).ne_empty h0
  · exact (range_nonempty k').ne_empty (by rw [hc.symm.eq_compl, h0, compl_univ])

/-- **Cylinders**: a mapping cylinder of `f ⊔ f'` is the disjoint union of mapping cylinders of `f`
and of `f'`. With identities: the disjoint union of two identity cobordisms is an identity. -/
theorem isDisjointUnion_of_isMappingCylinderFun {V : Cobordism (sum Y₀ Y₀') (sum Y₁ Y₁')}
    {f : Y₀ → Y₁} {f' : Y₀' → Y₁'} (hf : Surjective f) (hf' : Surjective f')
    (hV : V.IsMappingCylinderFun (Sum.map f f')) (hW : W.IsMappingCylinderFun f)
    (hW' : W'.IsMappingCylinderFun f') :
    V.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr :=
  isDisjointUnion_iff_diffeomorphic.2 (cylinderUnique _ _ _ (hf.sumMap hf')
    (isMappingCylinderFun_cobordismSum hW hW') hV)

/-- **Gluing**: a gluing of two disjoint unions is the disjoint union of gluings of the pieces. -/
theorem IsDisjointUnion.of_isGluing {Y₂ Y₂' : ClosedOrientedManifold.{u} n}
    {V₁ : Cobordism (sum Y₀ Y₀') (sum Y₁ Y₁')} {V₂ : Cobordism (sum Y₁ Y₁') (sum Y₂ Y₂')}
    {V : Cobordism (sum Y₀ Y₀') (sum Y₂ Y₂')} {W₂ : Cobordism Y₁ Y₂} {W₂' : Cobordism Y₁' Y₂'}
    {U : Cobordism Y₀ Y₂} {U' : Cobordism Y₀' Y₂'}
    (h₁ : V₁.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr)
    (h₂ : V₂.IsDisjointUnion W₂ W₂' Sum.inl Sum.inr Sum.inl Sum.inr) (hV : V₁.IsGluing V₂ V)
    (hU : W.IsGluing W₂ U) (hU' : W'.IsGluing W₂' U') :
    V.IsDisjointUnion U U' Sum.inl Sum.inr Sum.inl Sum.inr :=
  isDisjointUnion_iff_diffeomorphic.2 (uniqueP (isGluing_cobordismSum hU hU')
    (BordismConstruction.Associativity.gluing_pre (isDisjointUnion_iff_diffeomorphic.1 h₁)
      (isDisjointUnion_iff_diffeomorphic.1 h₂) hV))

end Cobordism

end ClosedOrientedManifold
