import Canon.Lemmas.CategoryTheory.Triangulated.AmplitudeCriteria
import Canon.Lemmas.LanglandsTheory.LanglandsFunctorColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.ExactTruncations
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PointActions

/-!
# Bounds for the right adjoint of a Langlands functor

A Langlands functor carries the action of a representation at a point of the curve to the tensor
product with a vector bundle, and dual representations act by adjoint functors.  So the values of
all representations at the right adjoint have one lower bound on sheaves that are bounded below.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.ge_obj_of_adjunctions`: the formal part.
* `SatakeTheory.MainEquivalence.exists_ge_representationActions`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands HopfAlgebra
  LanglandsStatement DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor LanglandsSpectral
  LanglandsTheory SatakeTheory.Tori DerivedGeometry.Prestack Pretriangulated Triangulated
  SatakeTheory.CoarseFunctor.Joint MonoidalCategory
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- **Values of adjoint functors that are bounded below.**  Let `c` and `V'` be exact functors with
right adjoints `r` and `V`.  If `c` raises degrees by at most `b` and `V'` keeps the objects that
`c` sends to degrees at most zero, then `V ∘ r` lowers degrees by at most `b`. -/
theorem ge_obj_of_adjunctions {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] {s : TStructure C} {t : TStructure D} {c : C ⥤ D}
    [c.CommShift ℤ] [c.IsTriangulated] {V' V : C ⥤ C} [V'.CommShift ℤ] [V'.IsTriangulated]
    {r : D ⥤ C} (adj : c ⊣ r) (h : V' ⊣ V) {b : ℤ} (hc : ∀ N, s.le 0 N → t.le b (c.obj N))
    (hV : ∀ N, t.le 0 (c.obj N) → t.le 0 (c.obj (V'.obj N))) {m : ℤ} {Y : D} (hY : t.ge m Y) :
    s.ge (m - b) (V.obj (r.obj Y)) := by
  have := (h.comp adj).right_adjoint_additive
  have : t.IsGE Y m := ⟨hY⟩
  refine (t.isGE_obj_of_adjunction s (h.comp adj) b (fun N n hN => ⟨?_⟩) Y m).ge
  have ht : t.le (n + b) (c.obj N) := by
    rw [← t.shift_le n b (n + b) rfl]
    exact (t.le b).prop_of_iso ((c.commShiftIso n).app N)
      (hc _ (s.le_shift n n 0 (add_zero n) N hN.le))
  exact (le_map_iff t (V' ⋙ c) (n + b) N).2 (hV _ ((le_map_iff t c (n + b) N).1 ht))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : HopfAlgebra.IsReductive k Hd) {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hη : IsClassifyingStack k Hd η) {L : StackLine (bunStack X (hopfGroup k H))}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {s : TStructure (HoHalfTwisted L)}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcL : HasLanglandsLaws η S coeff c)
  {t : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
  (ht : ∀ M, t.le 0 M ↔ M.as.as ∈ connectiveSheaves (localSystems X BG))
  {b₁ : ℤ} (hE : ∀ N, s.le 0 N → t.le b₁ ((StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c).obj N))

include hG hGd hη hS hcL ht hE in
/-- **The values of representations at the right adjoint** of a Langlands functor have one lower
bound on sheaves that are bounded below, for a suitable ratio and point. -/
theorem exists_ge_representationActions :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)),
      ∀ {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
        {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
        IsColourValue hS.1 hG' b →
        ∀ {r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L},
          (StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_qcoh (localSystems X BG)) c ⊣ r) →
          ∀ {m : ℤ} {Y}, t.ge m Y → ∀ O,
            s.ge (m - b₁) ((representationActions η b x O).obj (r.obj Y)) := by
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hcL
  obtain ⟨z⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  obtain ⟨x, hx⟩ := exists_withConstant_tuplePart z
  refine ⟨χ, hχ, x, fun {hG' b} hb {r} adj {m Y} hY O => ?_⟩
  obtain ⟨⟨O', V, w, hw, hO'⟩, -, ⟨hO⟩⟩ :=
    exists_representationActions_adjunction hG x hη hS hb O
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG))
    (HasLanglandsLaws.preservesSmallColimits hG hS.1.choose hcL)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_actionAtPoint x O' hG hb)
  refine ge_obj_of_adjunctions adj hO hE (fun N hN => ?_) hY
  obtain ⟨i⟩ := h hb (hx _) hO' N
  exact (t.le 0).prop_of_iso i.symm ((ht _).2 (connectiveHo_tensorClass
    (pullbackClass_mem_connectiveClasses _
      (mem_connectiveClasses_of_isRepresentationClass hη hw)) ((ht _).1 hN)))

end SatakeTheory.MainEquivalence

end
