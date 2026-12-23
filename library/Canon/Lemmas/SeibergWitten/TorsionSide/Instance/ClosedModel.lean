/-
A closed oriented three-manifold over the half-space model as a manifold with torus ends.
-/
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.SeibergWitten.Pullback
import Canon.Lemmas.SeibergWitten.Pullback.Pairing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The closed model of a three-manifold

A closed connected oriented three-manifold `M` of any universe over the half-space is
diffeomorphic, with its orientation, to a manifold with torus ends without ends, over the
Euclidean model in the lowest universe.  The diffeomorphism identifies `H₁(M) / Tors` with the
first homology modulo torsion of that manifold, the classes of the fields, the Euler structures,
the positive chambers and, by `SeibergWitten.isSuitable_iff_of_diffeomorph` and
`SeibergWitten.isMonopoleCount_iff_of_diffeomorph`, the counts.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_closedModel`: the model.
* `SeibergWitten.TorsionSide.TorusManifold.homologyEquiv`: first homology modulo torsion.
* `SmoothEulerStructure.exists_pullbackEquiv`: the Euler structures.
* `SeibergWitten.TorsionSide.TorusManifold.isHalfChernClass_of_isTuraevClass`: the classes.
* `SeibergWitten.TorsionSide.TorusManifold.exists_isTuraevClass_of_isHalfChernClass`: conversely.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold Module AlgebraicTopology SingularHomology

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N] in
/-- The differential of a diffeomorphism undoes that of its inverse. -/
theorem pullback_diffeomorph_cancel (F : N ≃ₘ^∞⟮I', I⟯ M) (u : ∀ y : M, TangentSpace I y) (y : M) :
    (mfderiv I' I F (F.symm y)
      (mfderiv I I' F.symm (F (F.symm y)) (u (F (F.symm y)))) : TangentSpace I y) = u y := by
  obtain ⟨x, rfl⟩ : ∃ x, F x = y := ⟨F.symm y, F.apply_symm_apply y⟩
  have h : F ∘ F.symm = id := funext F.apply_symm_apply
  have h' := mfderiv_comp (I' := I') (F x) (F.contMDiff.mdifferentiableAt (by simp))
    (F.symm.contMDiff.mdifferentiableAt (by simp))
  rw [h, mfderiv_id] at h'
  rw [F.apply_symm_apply]
  exact (congrArg (fun L : TangentSpace I (F x) →L[ℝ] TangentSpace I (F x) => L (u (F x))) h').symm

/-- **The pull-back of Euler structures along a diffeomorphism is a bijection.** -/
theorem exists_pullbackEquiv (F : N ≃ₘ^∞⟮I', I⟯ M) :
    ∃ Φ : SmoothEulerStructure I M ≃ SmoothEulerStructure I' N,
      ∀ u (hu : IsRelativeVectorField I u),
        Φ (mk u hu) = mk _ (IsRelativeVectorField.pullback_diffeomorph (F := F) hu) := by
  obtain ⟨Φ, hΦ⟩ := exists_pullbackMap (F := F)
  obtain ⟨Ψ, hΨ⟩ := exists_pullbackMap (F := F.symm)
  refine ⟨⟨Φ, Ψ, fun S => ?_, fun S => ?_⟩, hΦ⟩
  · induction S using Quotient.inductionOn with | _ u => ?_
    obtain ⟨u, hu⟩ := u
    refine ((congrArg Ψ (hΦ u hu)).trans (hΨ _ _)).trans (congrArg (Quotient.mk _) (Subtype.ext ?_))
    funext y
    exact pullback_diffeomorph_cancel F u y
  · induction S using Quotient.inductionOn with | _ u => ?_
    obtain ⟨u, hu⟩ := u
    refine ((congrArg Φ (hΨ u hu)).trans (hΦ _ _)).trans (congrArg (Quotient.mk _) (Subtype.ext ?_))
    funext y
    exact pullback_diffeomorph_cancel F.symm u y

end SmoothEulerStructure

/-- The quotients by torsion of isomorphic groups are isomorphic. -/
def AddEquiv.modTorsionCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    A ⧸ AddCommGroup.torsion A ≃+ B ⧸ AddCommGroup.torsion B :=
  QuotientAddGroup.congr _ _ e (AddSubgroup.ext fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    refine (AddSubgroup.mem_map_iff_mem e.injective).trans ?_
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).symm)

namespace SeibergWitten.TorsionSide.TorusManifold

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]

/-- **The closed model**: a manifold with torus ends without ends, diffeomorphic to `M` by an
orientation preserving diffeomorphism. -/
theorem exists_closedModel [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (P : TorusManifold) (Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M), P.numEnds = 0 ∧
      CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧ P.orientation.Preserves o Φ := by
  let d := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let M' := Manifold.OverEuclidean 3 M
  have : T2Space M' := d.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace M' := d.toHomeomorph.compactSpace
  have : Small.{0} M' := Manifold.small_of_compactSpace (𝓡 3) (M := M')
  let φ : Shrink.{0} M' ≃ₜ M' := (Shrink.homeomorph M').symm
  let _ := φ.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := φ.isManifold_pullback (𝓡 3) (∞ : WithTop ℕ∞)
  let Φ : Shrink.{0} M' ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M := (φ.diffeomorphPullback (𝓡 3) ∞).trans d.symm
  have : T2Space (Shrink.{0} M') := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M') := φ.symm.compactSpace
  have : ConnectedSpace (Shrink.{0} M') :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have : SecondCountableTopology (Shrink.{0} M') :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _
  let oN : Manifold.Orientation (𝓡 3) (Shrink.{0} M') :=
    o.comap Φ (Φ.contMDiff.of_le (by simp)) fun x =>
      (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  refine ⟨{
      carrier := Shrink.{0} M'
      orientation := oN
      numEnds := 0
      torusEnd := Fin.elim0
      isOpenEmbedding_torusEnd := fun i => i.elim0
      isLocalDiffeomorph_torusEnd := fun i => i.elim0
      disjoint_torusEnd := fun i => i.elim0
      isClosed_image_torusEnd := fun i => i.elim0
      isCompact_compl := by simpa using isCompact_univ }, Φ, rfl, ‹_›, ‹_›,
    Manifold.Orientation.preserves_comap o _ (Φ.contMDiff.of_le (by simp)) _⟩

variable (P : TorusManifold)

/-- First homology modulo torsion along a homeomorphism with the carrier. -/
def homologyEquiv (φ : P.carrier ≃ₜ M) :
    P.H ≃+ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
  AddEquiv.modTorsionCongr (singularHomologyCongr ℤ φ 1).toAddEquiv

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] in
/-- On the class of a homology class it is the isomorphism of first homology. -/
@[simp]
theorem homologyEquiv_classMap (φ : P.carrier ≃ₜ M) (g : integralH1 P.carrier) :
    P.homologyEquiv φ (P.classMap g) = QuotientAddGroup.mk (singularHomologyCongr ℤ φ 1 g) :=
  rfl

variable {P} {o : Manifold.Orientation (𝓡∂ 3) M} {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
  {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {e' : Fin 3 → P.Field} {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u : (x : M) → TangentSpace (𝓡∂ 3) x} {u' : P.Field}

/-- **The class of a field on the model is half the Chern class of its structure on `M`.** -/
theorem isHalfChernClass_of_isTuraevClass
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hΦo : P.orientation.Preserves o Φ)
    (hΦ : ∀ x i, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (e' i x) = e i (Φ x))
    (hu : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (u' x) = u (Φ x))
    (hu₀ : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) {g : integralH1 P.carrier}
    (h : IsTuraevClass P.orientation he' u' g) :
    IsHalfChernClass o (SmoothEulerStructure.mk u hu₀)
      (P.homologyEquiv Φ.toHomeomorph (P.classMap g)) := by
  have : CompactSpace P.carrier := Φ.symm.toHomeomorph.compactSpace
  exact ⟨e, he, u, hu₀, _, rfl,
    (isTuraevClass_iff_of_diffeomorph (he := he) hΦo hΦ hu g).1 h, rfl⟩

/-- **Half a Chern class on `M` is the class of a pulled back field on the model.** -/
theorem exists_isTuraevClass_of_isHalfChernClass (hΦo : P.orientation.Preserves o Φ)
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    (h : IsHalfChernClass o S c) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu₀ : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (e' : Fin 3 → P.Field)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (u' : P.Field)
      (g : integralH1 P.carrier),
      (∀ x i, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (e' i x) = e i (Φ x)) ∧
      (∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (u' x) = u (Φ x)) ∧
      SmoothEulerStructure.mk u hu₀ = S ∧
      IsTuraevClass o he u (singularHomologyCongr ℤ Φ.toHomeomorph 1 g) ∧
      IsTuraevClass P.orientation he' u' g ∧
      P.homologyEquiv Φ.toHomeomorph (P.classMap g) = c := by
  have : CompactSpace P.carrier := Φ.symm.toHomeomorph.compactSpace
  obtain ⟨e, he, u, hu₀, g, hS, hg, rfl⟩ := h
  obtain ⟨e', he', u', -, hΦ, hu, -, -⟩ := exists_pullback_of_diffeomorph he Φ u 0
  obtain ⟨g', rfl⟩ := (singularHomologyCongr ℤ Φ.toHomeomorph 1).surjective g
  exact ⟨e, he, u, hu₀, e', he', u', g', hΦ, hu, hS, hg,
    (isTuraevClass_iff_of_diffeomorph (he := he) hΦo hΦ hu g').2 hg, rfl⟩

end SeibergWitten.TorsionSide.TorusManifold

end
