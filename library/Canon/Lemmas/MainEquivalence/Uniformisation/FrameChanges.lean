import Canon.Lemmas.MainEquivalence.Nilpotency.Velocities
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors

/-!
# Bundles changed by loops, with another frame on the disc

## Main results

* `SatakeTheory.MainEquivalence.IsMoved.exists_isMoved_mul`: loops that differ by an arc.
* `SatakeTheory.MainEquivalence.IsMoved.exists_isMap_act`: another frame of the given bundle.
* `SatakeTheory.MainEquivalence.loopForm_act_velocity`: velocities in another frame.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LaurentSeries Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E : BunPoint X (hopfGroup k H)} {r : DiscFrame ht E}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E} {g : LoopGroup k H E.algebra}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom] in
/-- Maps of covectors over an isomorphism of algebras have inverses. -/
theorem exists_isMap_inv {E' : BunPoint X (hopfGroup k H)} {u : E ⟶ E'}
    {f : E.algebra ⟶ E'.algebra} [IsIso f] (hf : u.map = f)
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'} (h : ξ.IsMap u ξ') :
    ∃ v : E' ⟶ E, v.map = inv f ∧ ξ'.IsMap v ξ := by
  subst hf
  have : IsIso ((bunStack X (hopfGroup k H)).p.map u) := ‹IsIso u.map›
  have := isIso_of_isIso_map (X := bunStack X (hopfGroup k H)) u
  exact ⟨CategoryTheory.inv (C := (bunStack X (hopfGroup k H)).obj) u,
    (bunStack X (hopfGroup k H)).p.map_inv u, h.inv⟩

/-- **Moved covectors in another frame.** -/
theorem isMoved_act (c : ArcGroup k H E.algebra) : IsMoved r ξ (ArcGroup.toLoopGroup k H _ c)
    (F := (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).moveArc c) ξ :=
  fun v => loopForm_act r c ξ v

section Determined

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG

/-- **Loops that differ by an arc** change a covector into isomorphic ones. -/
theorem IsMoved.exists_isMoved_mul {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved r ξ g ξ')
    (c : ArcGroup k H E.algebra) (F₁ : Glueing (r.offPoint.move
      (loopSection k H E.algebra (g * ArcGroup.toLoopGroup k H E.algebra c)))) :
    ∃ (ξ₁ : Covector (X := bunStack X (hopfGroup k H)) F₁.toBun) (u : F.toBun ⟶ F₁.toBun),
      u.map = 𝟙 _ ∧ ξ'.IsMap u ξ₁ ∧
        IsMoved r ξ (g * ArcGroup.toLoopGroup k H E.algebra c) ξ₁ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨ξ₁, h₁⟩ := exists_isMoved r ξ _ F₁ fun v => by
    refine Eq.trans ?_ (loopForm_of_mem_range (discFrame F) ξ' ⟨c, rfl⟩ v)
    refine Eq.trans ?_ (h _).symm
    rw [tangentAdjoint_mul]
    rfl
  obtain ⟨u, hu, hu'⟩ : ∃ u : F₁.toBun ⟶ F.toBun, u.map = 𝟙 E.algebra ∧ ξ₁.IsMap u ξ' :=
    h.exists_isMap_of_mul hG (isMoved_act (r := discFrame F) (ξ := ξ') c) h₁
  have : IsIso (𝟙 E.algebra) := inferInstance
  obtain ⟨v, hv, hv'⟩ := exists_isMap_inv hu hu'
  exact ⟨ξ₁, v, hv.trans IsIso.inv_id, hv', h₁⟩

/-- **Another frame of the given bundle**: the same loop changes a covector there as its product with
an arc changes it in the given frame. -/
theorem IsMoved.exists_isMap_act {c : ArcGroup k H E.algebra}
    {F : Glueing ((r.act c).offPoint.move (loopSection k H E.algebra g))}
    {ξ₁ : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved (r.act c) ξ g ξ₁)
    {F' : Glueing (r.offPoint.move
      (loopSection k H E.algebra (ArcGroup.toLoopGroup k H E.algebra c * g)))}
    {ξ₂ : Covector (X := bunStack X (hopfGroup k H)) F'.toBun}
    (h' : IsMoved r ξ (ArcGroup.toLoopGroup k H E.algebra c * g) ξ₂) :
    ∃ u : F'.toBun ⟶ F.toBun, u.map = 𝟙 E.algebra ∧ ξ₂.IsMap u ξ₁ :=
  have : Algebra.Smooth k H := hG.1
  (isMoved_act c).exists_isMap_of_mul hG h h'

end Determined

/-- **Velocities in another frame.** -/
theorem loopForm_act_velocity {K : Type u} [Field K] [Algebra k K]
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
    (r : DiscFrame ht ⟨.of k K, T⟩) (c : ArcGroup k H K)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H)))
    (g : LoopGroup k H K) : loopForm (r.act c) ξ (velocity (derivationT k K) g) =
      loopForm r ξ (velocity (derivationT k K) (ArcGroup.toLoopGroup k H K c * g)) := by
  rw [velocity_mul, velocity_toLoopGroup, map_add, ← loopForm_act]
  exact (add_eq_right.2 (Glueing.loopForm_integral (E := Glueing.ofFrame (C := pointCover ht)
    ⟨.of k K, T⟩ r.hom r.hom_proj) ξ _)).symm

end SatakeTheory.MainEquivalence

end
