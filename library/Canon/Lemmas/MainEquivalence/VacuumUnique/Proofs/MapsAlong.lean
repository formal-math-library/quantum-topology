import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.LanglandsStatement.Whittaker.Untwist
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.TwistedCohomology

/-!
# Maps along a morphism of prestacks, out of a twist

For a morphism `p : W ⟶ B` and a sheaf `y` on `W`, the functor `V ↦ p^* V ⊗ y` has a right adjoint
when `y` has an inverse and pullback along `p` has a right adjoint: it is the pushforward of the
inverse twist.  `IsMapsAlong p y Q c` says that `c` is this right adjoint on the values of `Q`.

## Main results

* `MainEquivalence.VacuumUnique.IsMapsAlong.baseChange`: base change.
* `MainEquivalence.VacuumUnique.IsMapsAlong.comp`: maps along a composite.
* `MainEquivalence.VacuumUnique.IsMapsAlong.areNaturallyEquivalent`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (underlyingPullback structureSheaf dgPointsMap quasicategory_qcoh
  HasPointwisePushforward)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k] {W B W' B' : Prestack k}

/-- The functor `c` gives the maps over `B` from `y` to the values of `Q`: it is right adjoint on
these values to `V ↦ p^* V ⊗ y`. -/
def IsMapsAlong (p : W ⟶ B) (y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌) {Y : SSet.{u + 1}}
    (Q : Y ⟶ Prestack.QCoh W) (c : Y ⟶ Prestack.QCoh B) : Prop :=
  ∃ Ψ : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh W,
    IsTensorWith y (underlyingPullback p) Ψ ∧ IsRightAdjointOn Ψ Q c

/-- The infinity-category of sheaves on a prestack. -/
abbrev sheafQCat (Z : Prestack k) : SSet.QCat.{u + 1} :=
  ⟨(Prestack.QCoh Z : SSet.{u + 1}), quasicategory_qcoh Z⟩

/-- A functor between sheaves. -/
abbrev sheafArrow (Ψ : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh W) :
    sheafQCat B ⟶ sheafQCat W :=
  ObjectProperty.homMk Ψ

/-- Tensor products of the values of a functor. -/
theorem isTensorWith_comp {y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    {U : (Prestack.QCoh W : SSet.{u + 1}) ⟶ Prestack.QCoh W} (hU : IsTensorWith y (𝟙 _) U)
    {Y : SSet.{u + 1}} (Q : Y ⟶ Prestack.QCoh W) : IsTensorWith y Q (Q ≫ U) := by
  simpa only [Category.comp_id] using hU.comp_left Q

attribute [local instance] TwoCells.homCategoryQCat

/-- **The right adjoint of a twisted pullback** is pushforward of the inverse twist. -/
theorem nonempty_adjunction_tensor {p : W ⟶ B} {G : sheafQCat W ⟶ sheafQCat B}
    (adj : InfinityCat.Adjunction (sheafArrow (underlyingPullback p)) G)
    {x y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    {Ψ : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh W}
    (hΨ : IsTensorWith y (underlyingPullback p) Ψ)
    {V : (Prestack.QCoh W : SSet.{u + 1}) ⟶ Prestack.QCoh W} (hV : IsTensorWith x (𝟙 _) V) :
    Nonempty (InfinityCat.Adjunction (sheafArrow Ψ) (sheafArrow V ≫ G)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh W
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  have he := Prestack.isUnitVertex_structureSheaf (k := k) W
  obtain ⟨U, hU⟩ := exists_isTensorWith hW y (𝟙 _)
  have h₁ : AreNaturallyEquivalent (U ≫ V) (𝟙 _) :=
    IsTensorWith.areNaturallyEquivalent_cancel hW he hxy hU (isTensorWith_comp hV U)
  have h₂ : AreNaturallyEquivalent (V ≫ U) (𝟙 _) :=
    IsTensorWith.areNaturallyEquivalent_cancel hW he (hxy.comm hW) hV (isTensorWith_comp hU V)
  have h₃ : AreNaturallyEquivalent (underlyingPullback p ≫ U) Ψ :=
    (isTensorWith_comp hU _).unique hW hΨ (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _)
  obtain ⟨η⟩ := nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 (sheafQCat W))
    (g := sheafArrow U ≫ sheafArrow V) h₁.symm
  obtain ⟨ε⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := sheafArrow V ≫ sheafArrow U) (g := 𝟙 (sheafQCat W)) h₂
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := sheafArrow (underlyingPullback p) ≫ sheafArrow U) (g := sheafArrow Ψ) h₃
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let a : Bicategory.Adjunction (sheafArrow U) (sheafArrow V) :=
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  obtain ⟨b⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  exact (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ((b.comp a).nonempty_of_isoLeft i)

/-- Pullback along `p` has a right adjoint. -/
def HasPushforward (p : W ⟶ B) : Prop :=
  ∃ G, Nonempty (InfinityCat.Adjunction (sheafArrow (underlyingPullback p)) G)

/-- An inverse sheaf stays one after pullback. -/
theorem isTensorWith_pullback_unit {x y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    (a : W' ⟶ W) : IsTensorWith ((underlyingPullback a).app _ x)
      (SSet.const ((underlyingPullback a).app _ y) : Δ[0] ⟶ Prestack.QCoh W')
        (SSet.const (structureSheaf W')) := by
  have := quasicategory_dgAlgebra k
  have h := hxy.pullback (isCoCartesianFamily_moduleFamilyProj k) a
  have ho : (underlyingPullback a).app _ (structureSheaf W) = structureSheaf W' :=
    Subtype.ext (Prestack.pullback_structureSheaf a)
  rwa [const_comp, const_comp, ho] at h

/-- **Maps along a left fibration with pointwise pushforward** commute with changes of the base. -/
theorem IsMapsAlong.baseChange {p : W ⟶ B} (hp : SSet.leftFibrations (Prestack.Hom.points p))
    (hP : HasPointwisePushforward p) {g : B' ⟶ B} {a : W' ⟶ W} {p' : W' ⟶ B'} (w : a ≫ p = p' ≫ g)
    (hsq : IsPullback (dgPointsMap a) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))
    (hp' : HasPushforward p') {x y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    {Y : SSet.{u + 1}} {Q : Y ⟶ Prestack.QCoh W} {c : Y ⟶ Prestack.QCoh B}
    (h : IsMapsAlong p y Q c) :
    IsMapsAlong p' ((underlyingPullback a).app _ y) (Q ≫ underlyingPullback a)
      (c ≫ underlyingPullback g) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh W'
  have := quasicategory_qcoh B'
  have := Prestack.quasicategory_dgPoints B
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hm.1.of_isPullback isPullback_moduleOneProj
  have hW := Prestack.isSymmetricMonoidal_qcohProj hm W
  have hW' := Prestack.isSymmetricMonoidal_qcohProj hm W'
  obtain ⟨G, ⟨adj⟩⟩ := Prestack.exists_adjunction_of_extensions hm.1 p rfl hq hP
    (quasicategory_qcoh W) (quasicategory_qcoh B)
  obtain ⟨G', ⟨adj'⟩⟩ := hp'
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback p' := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp, w]
  obtain ⟨d, ⟨-, -, d₀, d₁, -⟩, hd⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (sheafArrow (underlyingPullback g)) (sheafArrow (underlyingPullback a)) hQ
    fun d => Prestack.isStronglyFinal_mapSquare_of_leftFibration hm.1 hq p hp hP adj g hsq hQ d
  have hG : AreNaturallyEquivalent (G.hom ≫ underlyingPullback g) (underlyingPullback a ≫ G'.hom) :=
    ⟨d, d₀, d₁, hd⟩
  obtain ⟨Ψ, hΨ, hc⟩ := h
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨V', hV'⟩ := exists_isTensorWith hW' ((underlyingPullback a).app _ x) (𝟙 _)
  obtain ⟨Ψ', hΨ'⟩ := exists_isTensorWith hW' ((underlyingPullback a).app _ y)
    (underlyingPullback p')
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj hxy hΨ hV
  obtain ⟨b'⟩ := nonempty_adjunction_tensor adj' (isTensorWith_pullback_unit hxy a) hΨ' hV'
  refine ⟨Ψ', hΨ', (isRightAdjointOn_iff b' _ _).2 ?_⟩
  have h₁ := ((isRightAdjointOn_iff b Q c).1 hc).comp_right (underlyingPullback g)
  have hv : AreNaturallyEquivalent (V ≫ underlyingPullback a) (underlyingPullback a ≫ V') :=
    (by simpa only [Category.id_comp] using hV.pullback hm a :
      IsTensorWith _ (underlyingPullback a) _).unique hW' (isTensorWith_comp hV' _)
        (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
  have h₂ := (hG.comp_left V).trans (by simpa only [Category.assoc] using hv.comp_right G'.hom)
  refine h₁.trans ?_
  change AreNaturallyEquivalent ((Q ≫ V ≫ G.hom) ≫ _) ((Q ≫ _) ≫ V' ≫ G'.hom)
  simpa only [Category.assoc] using h₂.comp_left Q

/-- Right adjoints restrict along maps of the parameters. -/
theorem isMapsAlong_comp_left {p : W ⟶ B} (hp : HasPushforward p)
    {x y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    {Y Y' : SSet.{u + 1}} {Q : Y ⟶ Prestack.QCoh W} {c : Y ⟶ Prestack.QCoh B}
    (h : IsMapsAlong p y Q c) (r : Y' ⟶ Y) : IsMapsAlong p y (r ≫ Q) (r ≫ c) := by
  have := quasicategory_dgAlgebra k
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  obtain ⟨G, ⟨adj⟩⟩ := hp
  obtain ⟨Ψ, hΨ, hc⟩ := h
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj hxy hΨ hV
  refine ⟨Ψ, hΨ, (isRightAdjointOn_iff b _ _).2 ?_⟩
  rw [Category.assoc]
  exact ((isRightAdjointOn_iff b _ _).1 hc).comp_left r

/-- **Maps along a composite.** -/
theorem IsMapsAlong.comp {p : W ⟶ B} (hp : HasPushforward p) {q : B ⟶ B'} (hq : HasPushforward q)
    {x y : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    {x' y' : (Prestack.QCoh B : SSet.{u + 1}) _⦋0⦌}
    (hxy' : IsTensorWith x' (SSet.const y' : Δ[0] ⟶ Prestack.QCoh B)
      (SSet.const (structureSheaf B))) {z : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hz : IsTensorWith y (SSet.const ((underlyingPullback p).app _ y') : Δ[0] ⟶ Prestack.QCoh W)
      (SSet.const z))
    {Y : SSet.{u + 1}} {Q : Y ⟶ Prestack.QCoh W} {c : Y ⟶ Prestack.QCoh B}
    {d : Y ⟶ Prestack.QCoh B'} (h : IsMapsAlong p y Q c) (h' : IsMapsAlong q y' c d) :
    IsMapsAlong (p ≫ q) z Q d := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh B
  have := quasicategory_qcoh B'
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hW := Prestack.isSymmetricMonoidal_qcohProj hm W
  have hB := Prestack.isSymmetricMonoidal_qcohProj hm B
  obtain ⟨G, ⟨adj⟩⟩ := hp
  obtain ⟨G', ⟨adj'⟩⟩ := hq
  obtain ⟨Ψ, hΨ, hc⟩ := h
  obtain ⟨Ψ', hΨ', hd⟩ := h'
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨V', hV'⟩ := exists_isTensorWith hB x' (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj hxy hΨ hV
  obtain ⟨b'⟩ := nonempty_adjunction_tensor adj' hxy' hΨ' hV'
  obtain ⟨e⟩ := b'.nonempty_comp b
  refine ⟨Ψ' ≫ Ψ, ?_, (isRightAdjointOn_iff e Q d).2 ?_⟩
  · have h₁ := hΨ'.pullback hm p
    rw [← Prestack.underlyingPullback_comp] at h₁
    exact h₁.assoc hW (by simpa only [Category.assoc] using hΨ.comp_left Ψ') (hz.const_of_point _)
  · refine ((isRightAdjointOn_iff b' c d).1 hd).trans ?_
    have h₁ := ((isRightAdjointOn_iff b Q c).1 hc).comp_right (sheafArrow V' ≫ G').hom
    rwa [Category.assoc] at h₁

/-- **Functors of maps are unique.** -/
theorem IsMapsAlong.areNaturallyEquivalent {p : W ⟶ B} (hp : HasPushforward p)
    {x y y' : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ Prestack.QCoh W) (SSet.const (structureSheaf W)))
    (hy : Nonempty (hoObj y' ≅ hoObj y)) {Y : SSet.{u + 1}} {Q Q' : Y ⟶ Prestack.QCoh W}
    {c c' : Y ⟶ Prestack.QCoh B} (h : IsMapsAlong p y Q c) (h' : IsMapsAlong p y' Q' c')
    (hQ : AreNaturallyEquivalent Q Q') : AreNaturallyEquivalent c c' := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh B
  have := quasicategory_qcoh W
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hW := Prestack.isSymmetricMonoidal_qcohProj hm W
  obtain ⟨G, ⟨adj⟩⟩ := hp
  obtain ⟨Ψ, hΨ, hc⟩ := h
  obtain ⟨Ψ', hΨ', hc'⟩ := h'
  obtain ⟨i⟩ := hy
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  have hΨ'' : IsTensorWith y (underlyingPullback p) Ψ' := hΨ'.congr hW
    (areNaturallyEquivalent_refl _)
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he)
    (areNaturallyEquivalent_refl _)
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj hxy hΨ hV
  obtain ⟨b'⟩ := nonempty_adjunction_tensor adj hxy hΨ'' hV
  exact ((isRightAdjointOn_iff b Q c).1 hc).trans ((hQ.comp_right _).trans
    ((isRightAdjointOn_iff b' Q' c').1 hc').symm)

end MainEquivalence.VacuumUnique

end
