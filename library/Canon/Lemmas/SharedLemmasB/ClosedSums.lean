/-
Connected sums of closed oriented manifolds and of cobordisms without ends.
-/
import Canon.Geometry.Manifold.Bordism.Collar
import Canon.Lemmas.Manifold.ConnectedSum.Arc
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph

/-!
# Connected sums of closed manifolds and of cobordisms

The library has connected sums of oriented manifolds and connected sums of cobordisms.  A closed
oriented manifold is a cobordism without ends, and for these the two relations are the same, in
every dimension.

## Main definition

* `SharedLemmasB.ClosedSums.IsClosedForm M oX`: the cobordism `M` without ends is the closed oriented
  manifold `(X, oX)`.

## Main results

* `SharedLemmasB.ClosedSums.exists_isClosedForm`: every closed oriented manifold is one.
* `SharedLemmasB.ClosedSums.isConnectedSum_iff`: the agreement.
-/

open Set Topology Module Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

namespace SharedLemmasB.ClosedSums

universe u

section Orientations

/-- An isomorphism carries one orientation to the other exactly when it does so for one basis. -/
theorem map_eq_iff {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {k : ℕ} (A : V ≃ₗ[ℝ] V') (b : Basis (Fin k) ℝ V) (σ : Orientation ℝ V (Fin k))
    (σ' : Orientation ℝ V' (Fin k)) :
    Orientation.map (Fin k) A σ = σ' ↔ (b.orientation = σ ↔ (b.map A).orientation = σ') := by
  rw [Basis.orientation_map]
  rcases b.orientation_eq_or_eq_neg σ with rfl | rfl
  · simp
  · rw [Orientation.map_neg, iff_iff_implies_and_implies]
    have h : b.orientation ≠ -b.orientation := Module.Ray.ne_neg_self _
    have h' := (b.map A).orientation_ne_iff_eq_neg σ'
    rw [Basis.orientation_map] at h'
    constructor
    · rintro rfl
      exact ⟨fun e => absurd e h, fun e => absurd e (Module.Ray.ne_neg_self _)⟩
    · exact fun e => (h'.1 fun e' => h (e.2 e'.symm)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {m : ℕ}

/-- The frames which are positive for the family `o` are those which are positive for `o'`. -/
def Counts (o : TangentOrientation I M m) (o' : Manifold.Orientation I M) : Prop :=
  ∃ h : finrank ℝ E = m, ∀ x, o.toFun x = Orientation.reindex ℝ _ (finCongr h) (o'.toFun x)

/-- An orientation read in charts counts the frames of the tangent spaces. -/
theorem exists_counts [FiniteDimensional ℝ E] (hm : finrank ℝ E = m)
    (o' : Manifold.Orientation I M) : ∃ o : TangentOrientation I M m, Counts o o' := by
  subst hm
  exact ⟨o'.toTangentOrientation, rfl, fun _ => (Orientation.reindex_finCongr_self _ _).symm⟩

/-- Where the differential is injective, a map respects positive frames when it preserves
orientation. -/
theorem preservesAt_iff [FiniteDimensional ℝ E] {o : TangentOrientation I M m}
    {o' : Manifold.Orientation I M} (ho : Counts o o') {oN : TangentOrientation I N m}
    {oN' : Manifold.Orientation I N} (hoN : Counts oN oN') {f : M → N} {x : M}
    (hf : Function.Injective (mfderiv I I f x)) :
    o'.PreservesAt oN' f x ↔ ∀ (b : Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Basis (Fin m) ℝ (TangentSpace I (f x))), (∀ i, b' i = mfderiv I I f x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = oN.toFun (f x)) := by
  obtain ⟨rfl, ho⟩ := ho
  obtain ⟨_, hoN⟩ := hoN
  have hr := Orientation.reindex_finCongr_self (V := E) (n := finrank ℝ E)
  have hx : o.toFun x = o'.toFun x := (ho x).trans (hr _ _)
  have hfx : oN.toFun (f x) = oN'.toFun (f x) := (hoN (f x)).trans (hr _ _)
  constructor
  · rintro ⟨A, hA, hAo⟩ b b' hb
    have hb' : b' = b.map A := Basis.eq_of_apply_eq fun i => by
      rw [hb, Basis.map_apply, hA]
    rw [hx, hfx, hb']
    exact (map_eq_iff A b _ _).1 ((hr _ _).symm.trans hAo)
  · intro h
    let A : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo
      (show E →ₗ[ℝ] E from (mfderiv I I f x).toLinearMap) hf
    let b : Basis (Fin (finrank ℝ E)) ℝ E := finBasis ℝ E
    refine ⟨A, fun v => rfl, (hr _ _).trans ((map_eq_iff A b _ _).2 ?_)⟩
    have := h b (b.map A) fun i => rfl
    rwa [hx, hfx] at this

end Orientations

variable {n : ℕ} {W K : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace K]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) K]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ K] {X P : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X] [IsManifold (𝓡 (n + 1)) ∞ X]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) P]
  [IsManifold (𝓡 (n + 1)) ∞ P]

section LocalDiffeomorphisms

/-- The two models have the same dimension, so an injective linear map between them is
bijective. -/
theorem bijective_of_injective
    {L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hL : Function.Injective L) : Function.Bijective L :=
  ⟨hL, LinearMap.injective_iff_surjective.1 (show Function.Injective L.toLinearMap from hL)⟩

/-- A ball chart followed by a diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp {β : EuclideanSpace ℝ (Fin (n + 1)) → W}
    (hβ : IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ β)
    (a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X) :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (a ∘ β) := fun x => by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => a.contMDiff.contMDiffAt.comp y (hβ.contMDiff y))
    (bijective_of_injective ?_)
  rw [mfderiv_comp x (a.mdifferentiable (by simp) _)
    ((hβ.contMDiff x).mdifferentiableAt (by simp))]
  exact (a.mfderivToContinuousLinearEquiv (by simp) (β x)).injective.comp
    ((hβ.isImmersion.isImmersionAt x).mfderiv_injective (by simp))

/-- A map which embeds an open set, read through two diffeomorphisms, is a local diffeomorphism
at its points. -/
theorem isLocalDiffeomorphAt_conj {U : Opens W} {f : W → K}
    (hf : IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ fun x : U => f x)
    (a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X)
    (c : K ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ P) {y : X} (hy : a.symm y ∈ U) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (c ∘ f ∘ a.symm) y := by
  have hs : ∀ z : U, ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ f z := fun z =>
    contMDiffAt_subtype_iff.1 (hf.contMDiff z)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    ?_ (bijective_of_injective ?_)
  · filter_upwards [(U.isOpen.preimage a.symm.continuous).mem_nhds hy] with z hz
    exact c.contMDiff.contMDiffAt.comp z ((hs ⟨_, hz⟩).comp z a.symm.contMDiff.contMDiffAt)
  · obtain ⟨hd, hi⟩ : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f (a.symm y) ∧
        Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f (a.symm y)) :=
      hf.mfderiv_injective_of_opens ⟨_, hy⟩
    have ha : MDifferentiableAt (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (a.symm : X → W) y :=
      a.symm.mdifferentiable (by simp) y
    have hfa : MDifferentiableAt (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (f ∘ (a.symm : X → W)) y :=
      hd.comp y ha
    rw [mfderiv_comp y (c.mdifferentiable (by simp) _) hfa, mfderiv_comp y hd ha]
    exact (c.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (hi.comp (a.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)

end LocalDiffeomorphisms

open ClosedOrientedManifold (Cobordism)

variable {Z Z' Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- The cobordism `M` has no ends, and its oriented manifold is `(X, oX)` up to a diffeomorphism
which preserves orientation. -/
structure IsClosedForm (M : Cobordism Y₀ Y₁) (oX : Manifold.Orientation (𝓡 (n + 1)) X) : Prop where
  /-- There is no incoming end. -/
  isEmpty_in : IsEmpty Y₀
  /-- There is no outgoing end. -/
  isEmpty_out : IsEmpty Y₁
  /-- The manifolds are diffeomorphic, with their orientations. -/
  exists_diffeomorph : ∃ oM : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) M.W,
    Counts M.orientation oM ∧ ∃ a : M.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X, oM.Preserves oX a

/-- Every closed oriented manifold is a cobordism without ends. -/
theorem exists_isClosedForm {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) V] [IsManifold (𝓡 (n + 1)) ∞ V]
    [CompactSpace V] [T2Space V] (o : Manifold.Orientation (𝓡 (n + 1)) V) :
    ∃ M : Cobordism (ClosedOrientedManifold.empty n) (ClosedOrientedManifold.empty n),
      IsClosedForm M o := by
  let oW := ModelChange.orientation (contMDiffOn_euclideanProdHalf n 1)
    (contMDiffOn_euclideanProdHalf_symm n 1)
    (h := chartAt_mem_source_euclideanProdHalf n V) o
  obtain ⟨o', ho'⟩ := exists_counts (Cobordism.finrank_modelProd n) oW
  refine ⟨{
    W := OverProdHalf n V
    orientation := o'
    inclIn := isEmptyElim
    inclOut := isEmptyElim
    isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
    isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
    disjoint_range := by
      rw [range_eq_empty]
      exact empty_disjoint _
    range_union := by
      rw [OverProdHalf.boundary_eq_empty, range_eq_empty, union_empty]
    isBoundaryOrientation_in := isEmptyElim
    isBoundaryOrientation_out := isEmptyElim }, inferInstance, inferInstance, oW, ho',
    (ModelChange.diffeomorph (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (contMDiffOn_euclideanProdHalf n ∞)
      (contMDiffOn_euclideanProdHalf_symm n ∞) V _).symm, ModelChange.preserves_equiv_symm _ _ o⟩

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X']
  [IsManifold (𝓡 (n + 1)) ∞ X'] {M : Cobordism Z Y₁} {N : Cobordism Y₀ Z'} {L : Cobordism Y₀ Y₁}
  {oX : Manifold.Orientation (𝓡 (n + 1)) X} {oX' : Manifold.Orientation (𝓡 (n + 1)) X'}
  {oP : Manifold.Orientation (𝓡 (n + 1)) P}

/-- A map of cobordisms without ends which embeds an open set and preserves positive frames,
read in the closed manifolds, preserves orientation. -/
theorem preservesAt_conj {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)}
    {oW : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) W} (ho : Counts o oW)
    {oK : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) K (n + 1)}
    {oK' : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) K}
    (hoK : Counts oK oK') {U : Opens W} {f : W → K}
    (hf : IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ fun x : U => f x)
    (hfo : o.IsPreservedBy oK f) {a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X}
    (ha : oW.Preserves oX a) {c : K ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ P}
    (hc : oK'.Preserves oP c) {y : X} (hy : a.symm y ∈ U) :
    oX.PreservesAt oP (c ∘ f ∘ a.symm) y := by
  obtain ⟨hd, hi⟩ : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f (a.symm y) ∧
      Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f (a.symm y)) :=
    hf.mfderiv_injective_of_opens ⟨_, hy⟩
  have h1 : oX.PreservesAt oW a.symm y := ha.diffeomorph_symm y
  have h2 : oW.PreservesAt oK' f (a.symm y) := (preservesAt_iff ho hoK hi).2 (hfo _)
  have ha' : MDifferentiableAt (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (a.symm : X → W) y :=
    a.symm.mdifferentiable (by simp) y
  have h3 : oX.PreservesAt oK' (f ∘ a.symm) y := Manifold.Orientation.PreservesAt.comp h2 h1 hd ha'
  exact Manifold.Orientation.PreservesAt.comp (f := f ∘ a.symm) (hc _) h3
    (c.mdifferentiable (by simp) _) (MDifferentiableAt.comp y hd ha')

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ K]
  [IsManifold (𝓡 (n + 1)) ∞ X] [IsManifold (𝓡 (n + 1)) ∞ P] in
/-- The image of a set under a map read through two diffeomorphisms. -/
theorem image_conj (a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X)
    (c : K ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ P) (f : W → K) (S : Set W) :
    (c ∘ f ∘ a.symm) '' (a '' S) = c '' (f '' S) := by
  rw [image_image, image_image]
  exact image_congr fun x _ => by simp

/-- A connected sum of cobordisms without ends is a connected sum of closed manifolds. -/
theorem isConnectedSum_of_cobordisms (hM : IsClosedForm M oX) (hN : IsClosedForm N oX')
    (hL : IsClosedForm L oP) (h : ClosedOrientedManifold.IsConnectedSum M N L) :
    Manifold3.IsConnectedSum oX oX' oP := by
  obtain ⟨-, -, β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, hpe, hpe', -, -⟩ := h
  obtain ⟨-, -, oM, hoM, a, ha⟩ := hM
  obtain ⟨-, -, oN, hoN, b, hb⟩ := hN
  obtain ⟨-, -, oL, hoL, c, hc⟩ := hL
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) := inferInstance
  have hi₁ := isLocalDiffeomorph_comp hβ a
  have hi₂ := isLocalDiffeomorph_comp hβ' b
  have hinj₁ : Function.Injective (a ∘ β) := a.injective.comp hβ.isEmbedding.injective
  have hinj₂ : Function.Injective (b ∘ β') := b.injective.comp hβ'.isEmbedding.injective
  have hy₁ : ∀ {y : X}, y ≠ a (β 0) → a.symm y ≠ β 0 := fun hy h => hy (by rw [← h]; simp)
  have hy₂ : ∀ {y : X'}, y ≠ b (β' 0) → b.symm y ≠ β' 0 := fun hy h => hy (by rw [← h]; simp)
  have hj₁ : ∀ y, y ≠ a (β 0) →
      IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (c ∘ e ∘ a.symm) y :=
    fun y hy => isLocalDiffeomorphAt_conj he a c (hy₁ hy)
  have hj₂ : ∀ y, y ≠ b (β' 0) →
      IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (c ∘ e' ∘ b.symm) y :=
    fun y hy => isLocalDiffeomorphAt_conj he' b c (hy₂ hy)
  have hp₁ : ∀ y, y ≠ a (β 0) → oX.PreservesAt oP (c ∘ e ∘ a.symm) y :=
    fun y hy => preservesAt_conj hoM hoL he hpe ha hc (hy₁ hy)
  have hp₂ : ∀ y, y ≠ b (β' 0) → oX'.PreservesAt oP (c ∘ e' ∘ b.symm) y :=
    fun y hy => preservesAt_conj hoN hoL he' hpe' hb hc (hy₂ hy)
  have hg : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ≠ 0 → (c ∘ e ∘ a.symm) ((a ∘ β) x) =
      (c ∘ e' ∘ b.symm) ((b ∘ β') (EuclideanGeometry.inversion 0 1 x)) := fun x hx => by
    simp [hglue x hx, unitInversion_eq]
  obtain ⟨oE, hE⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hi₁ oX
  obtain ⟨oE', hE'⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hi₂ oX'
  have hc₁ : ({(a ∘ β) 0}ᶜ : Set X) = a '' {β 0}ᶜ := by
    rw [image_compl_eq (f := (a : M.W → X)) a.bijective, image_singleton, Function.comp_apply]
  have hc₂ : ({(b ∘ β') 0}ᶜ : Set X') = b '' {β' 0}ᶜ := by
    rw [image_compl_eq (f := (b : N.W → X')) b.bijective, image_singleton, Function.comp_apply]
  refine Manifold3.isConnectedSum_iff_mapsInto.2 ⟨a ∘ β, b ∘ β', c ∘ e ∘ a.symm, c ∘ e' ∘ b.symm,
    hi₁, hinj₁, hi₂, hinj₂, ⟨oE, hE, ?_⟩, fun y => hj₁ y y.2, ?_, fun y => hj₂ y y.2, ?_, hp₁, hp₂,
    ?_, ?_, hg⟩
  · rcases Orientation.eq_or_eq_neg oE' oE (by simp) with rfl | rfl
    · exact absurd hg (Manifold.Orientation.not_forall_eq_comp_inversion (by simp) hi₁ hinj₁ hi₂
        hinj₂ (fun y => hj₁ y y.2) (fun y => hj₂ y y.2) hE hE' hp₁ hp₂)
    · rw [← Manifold.Orientation.neg_ofModel] at hE'
      exact fun x => Manifold.Orientation.preservesAt_neg_left_iff.1 (hE' x)
  · exact fun x hx y hy h => a.symm.injective (congrArg Subtype.val (he.isEmbedding.injective
      (a₁ := ⟨_, hy₁ hx⟩) (a₂ := ⟨_, hy₁ hy⟩) (c.injective h)))
  · exact fun x hx y hy h => b.symm.injective (congrArg Subtype.val (he'.isEmbedding.injective
      (a₁ := ⟨_, hy₂ hx⟩) (a₂ := ⟨_, hy₂ hy⟩) (c.injective h)))
  · rw [hc₁, hc₂, image_conj, image_conj, ← image_union, hcov, image_univ]
    exact c.surjective.range_eq
  · rw [hc₁, hc₂, image_conj, image_conj, ← image_inter (f := (c : L.W → P)) c.injective, hint,
      image_comp a β, image_conj]

/-- The image of an accumulation point under an embedding is an accumulation point. -/
theorem neBot_nhdsNE {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V'] {f : V → V'}
    (hf : IsEmbedding f) (x : V) [Filter.NeBot (𝓝[≠] x)] : Filter.NeBot (𝓝[≠] (f x)) :=
  Filter.Tendsto.neBot (x := 𝓝[≠] x) (tendsto_nhdsWithin_iff.2
    ⟨(hf.continuous.tendsto x).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy => hf.injective.ne hy⟩)

/-- A map which is injective off a point and open at another can be changed at the point so that
it is not continuous there. -/
theorem exists_not_continuousAt {V V' : Type*} [TopologicalSpace V] [T2Space V]
    [TopologicalSpace V'] {f : V → V'} {p q : V} [Filter.NeBot (𝓝[≠] p)] (hqp : q ≠ p)
    (hf : InjOn f {p}ᶜ) (hq : 𝓝 (f q) ≤ Filter.map f (𝓝 q)) :
    ∃ g : V → V', EqOn g f {p}ᶜ ∧ ¬ContinuousAt g p := by
  classical
  refine ⟨Function.update f p (f q), fun x hx => Function.update_of_ne hx _ _, fun h => ?_⟩
  obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation hqp.symm
  have h1 : f '' B ∈ 𝓝 (Function.update f p (f q) p) := by
    rw [Function.update_self]
    exact hq (Filter.image_mem_map (hB.mem_nhds hqB))
  have h2 : ∀ᶠ x in 𝓝[≠] p, x ∈ A ∧ Function.update f p (f q) x ∈ f '' B :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hA.eventually_mem hpA).and (h h1))
  obtain ⟨x, ⟨hxA, hxB⟩, hxp⟩ := (h2.and self_mem_nhdsWithin).exists
  rw [Function.update_of_ne hxp] at hxB
  obtain ⟨y, hy, hyx⟩ := hxB
  have hyp : y ∈ ({p}ᶜ : Set V) := fun h => disjoint_left.1 hAB hpA (h ▸ hy)
  exact disjoint_left.1 hAB hxA (hf hyp hxp hyx ▸ hy)

/-- A map of closed manifolds which embeds the complement of a point and preserves orientation
there, read in cobordisms without ends. -/
theorem exists_punctured_embedding [T2Space W]
    {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)}
    {oW : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) W} (ho : Counts o oW)
    {oK : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) K (n + 1)}
    {oK' : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) K}
    (hoK : Counts oK oK') {a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X} (ha : oW.Preserves oX a)
    {c : K ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ P} (hc : oK'.Preserves oP c) {j : X → P} {p q : W}
    [Filter.NeBot (𝓝[≠] p)] (hqp : q ≠ p)
    (hj : IsLocalDiffeomorphOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j {a p}ᶜ) (hinj : InjOn j {a p}ᶜ)
    (hp : ∀ x, x ≠ a p → oX.PreservesAt oP j x) :
    ∃ e : W → K, EqOn e (c.symm ∘ j ∘ a) {p}ᶜ ∧
      IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens W) => e x) ∧ o.IsPreservedBy oK e := by
  have hmem : ∀ {x : W}, x ≠ p → a x ∈ ({a p}ᶜ : Set X) := fun hx h => hx (a.injective h)
  have hloc : IsLocalDiffeomorphOn ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (c.symm ∘ j ∘ a)
      {p}ᶜ := fun x =>
    ((a.isLocalDiffeomorph x).comp _ _ (hj ⟨_, hmem x.2⟩)).comp _ _ (c.symm.isLocalDiffeomorph _)
  have hinj' : InjOn (c.symm ∘ j ∘ a) {p}ᶜ := fun x hx y hy h =>
    a.injective (hinj (hmem hx) (hmem hy) (c.symm.injective h))
  obtain ⟨e, he, hep⟩ := exists_not_continuousAt hqp hinj'
    (hloc.isLocalHomeomorphOn.map_nhds_eq hqp).ge
  have : Nonempty W := ⟨p⟩
  let Φ := hloc.toPartialDiffeomorphOfInjOn' hinj' isOpen_compl_singleton
  refine ⟨e, he, ?_, fun x b b' hb => ?_⟩
  · have h := Manifold.isSmoothEmbedding_restrict_of_contMDiffOn Φ.toOpenPartialHomeomorph
      Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun ⟨{p}ᶜ, isOpen_compl_singleton⟩ subset_rfl
    rwa [funext fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens W) => he x.2]
  rcases eq_or_ne x p with rfl | hx
  · have h0 := hb 0
    rw [mfderiv_zero_of_not_mdifferentiableAt fun h => hep h.continuousAt] at h0
    exact absurd h0 (b'.ne_zero 0)
  · have he' : e =ᶠ[𝓝 x] c.symm ∘ j ∘ a :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) he
    have h1 : oW.PreservesAt oP (j ∘ a) x := Manifold.Orientation.PreservesAt.comp
      (hp _ fun h => hx (a.injective h)) (ha x) ((hj ⟨_, hmem hx⟩).mdifferentiableAt (by simp))
      (a.mdifferentiable (by simp) x)
    have h2 : oW.PreservesAt oK' (c.symm ∘ j ∘ a) x := Manifold.Orientation.PreservesAt.comp
      (f := j ∘ a) (hc.diffeomorph_symm _) h1 (c.symm.mdifferentiable (by simp) _)
      (((hj ⟨_, hmem hx⟩).mdifferentiableAt (by simp)).comp x (a.mdifferentiable (by simp) x))
    have h3 : oW.PreservesAt oK' e x :=
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq h2 he'.symm
    obtain ⟨A, hA, -⟩ := id h3
    exact (preservesAt_iff ho hoK fun v w h => A.injective (by rw [hA, hA, h])).1 h3 b b' hb

omit [IsManifold (𝓡 (n + 1)) ∞ X] in
/-- A ball in a closed manifold is a ball chart of its cobordism. -/
theorem isSmoothEmbedding_ball {i : EuclideanSpace ℝ (Fin (n + 1)) → X}
    (hi : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ i) (hinj : Function.Injective i)
    (a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (a.symm ∘ i) ∧
      IsOpen (range (a.symm ∘ i)) := by
  have h : IsLocalDiffeomorph (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (a.symm ∘ i) := fun x =>
    (hi x).comp _ _ (a.symm.isLocalDiffeomorph _)
  have h' : Function.Injective (a.symm ∘ i) := a.symm.injective.comp hinj
  let Φ := h.toPartialDiffeomorphOfInjective' h'
  exact ⟨Manifold.isSmoothEmbedding_of_leftInverse h.isOpen_range h.contMDiff Φ.contMDiffOn_invFun
    mem_range_self (fun x => Φ.left_inv (mem_univ x)) fun _ hw => Φ.right_inv hw, h.isOpen_range⟩

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ K]
  [IsManifold (𝓡 (n + 1)) ∞ X] [IsManifold (𝓡 (n + 1)) ∞ P] in
/-- The maps of a connected sum of cobordisms without ends have the images of those of closed
manifolds. -/
theorem image_punctured {e : W → K} {a : W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ X}
    {c : K ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡 (n + 1)⟯ P} {j : X → P} {x : X}
    (he : EqOn e (c.symm ∘ j ∘ a) {a.symm x}ᶜ) {S : Set X} (hS : S ⊆ {x}ᶜ) :
    e '' (a.symm '' S) = c.symm '' (j '' S) := by
  rw [image_image, image_image]
  refine image_congr fun y hy => ?_
  exact (he (x := a.symm y) fun h => hS hy (a.symm.injective h)).trans (by simp)

/-- A connected sum of closed manifolds is a connected sum of cobordisms without ends. -/
theorem isConnectedSum_to_cobordisms (hM : IsClosedForm M oX) (hN : IsClosedForm N oX')
    (hL : IsClosedForm L oP) (h : Manifold3.IsConnectedSum oX oX' oP) :
    ClosedOrientedManifold.IsConnectedSum M N L := by
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hinj₁, hi₂, hinj₂, -, hj₁, hj₁', hj₂, hj₂', hp₁, hp₂, hcov, hint,
    hglue⟩ := Manifold3.isConnectedSum_iff_mapsInto.1 h
  obtain ⟨hZ, hY₁, oM, hoM, a, ha⟩ := hM
  obtain ⟨hY₀, hZ', oN, hoN, b, hb⟩ := hN
  obtain ⟨-, -, oL, hoL, c, hc⟩ := hL
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨hβ, hβo⟩ := isSmoothEmbedding_ball hi₁ hinj₁ a
  obtain ⟨hβ', hβo'⟩ := isSmoothEmbedding_ball hi₂ hinj₂ b
  have := neBot_nhdsNE hβ.isEmbedding 0
  have := neBot_nhdsNE hβ'.isEmbedding 0
  have h0 : a ((a.symm ∘ i₁) 0) = i₁ 0 := a.apply_symm_apply _
  have h0' : b ((b.symm ∘ i₂) 0) = i₂ 0 := b.apply_symm_apply _
  obtain ⟨e, he, hes, heo⟩ := exists_punctured_embedding hoM hoL ha hc
    (hβ.isEmbedding.injective.ne hu) (h0.symm ▸ hj₁) (h0.symm ▸ hj₁') (h0.symm ▸ hp₁)
  obtain ⟨e', he', hes', heo'⟩ := exists_punctured_embedding hoN hoL hb hc
    (hβ'.isEmbedding.injective.ne hu) (h0'.symm ▸ hj₂) (h0'.symm ▸ hj₂') (h0'.symm ▸ hp₂)
  have hc₁ : ({(a.symm ∘ i₁) 0}ᶜ : Set M.W) = a.symm '' {i₁ 0}ᶜ := by
    rw [image_compl_eq (f := (a.symm : X → M.W)) a.symm.bijective, image_singleton,
      Function.comp_apply]
  have hc₂ : ({(b.symm ∘ i₂) 0}ᶜ : Set N.W) = b.symm '' {i₂ 0}ᶜ := by
    rw [image_compl_eq (f := (b.symm : X' → N.W)) b.symm.bijective, image_singleton,
      Function.comp_apply]
  refine ⟨hZ, hZ', a.symm ∘ i₁, b.symm ∘ i₂, e, e', hβ, hβo, hβ', hβo', hes, hes', ?_, ?_, ?_,
    heo, heo', funext isEmptyElim, funext isEmptyElim⟩
  · rw [hc₁, hc₂, image_punctured he subset_rfl, image_punctured he' subset_rfl, ← image_union,
      hcov, image_univ]
    exact c.symm.surjective.range_eq
  · rw [hc₁, hc₂, image_punctured he subset_rfl, image_punctured he' subset_rfl,
      ← image_inter (f := (c.symm : P → L.W)) c.symm.injective, hint, image_comp a.symm i₁,
      image_punctured he]
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (hinj₁ h)
  · intro x hx
    have hx' : EuclideanGeometry.inversion 0 1 x ≠ 0 := fun h => hx (by simpa using h)
    rw [unitInversion_eq, he (hβ.isEmbedding.injective.ne hx),
      he' (hβ'.isEmbedding.injective.ne hx')]
    simp [hglue x hx]

/-- **The two notions of connected sum agree.**  For cobordisms without ends, the connected sums
of cobordisms are the connected sums of their closed oriented manifolds. -/
theorem isConnectedSum_iff (hM : IsClosedForm M oX) (hN : IsClosedForm N oX')
    (hL : IsClosedForm L oP) :
    ClosedOrientedManifold.IsConnectedSum M N L ↔ Manifold3.IsConnectedSum oX oX' oP :=
  ⟨isConnectedSum_of_cobordisms hM hN hL, isConnectedSum_to_cobordisms hM hN hL⟩

end SharedLemmasB.ClosedSums

end
