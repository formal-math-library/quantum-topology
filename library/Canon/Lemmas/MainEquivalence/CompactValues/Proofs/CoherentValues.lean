import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.LocalSystemsEmbedding
import Canon.Lemmas.MainEquivalence.TStructure.CommonBounds

/-!
# Values at coherent sheaves under a right adjoint have one lower bound

Let `c` be a functor to the sheaves on the local systems of a reductive group, bijective on maps to
compact objects, with a left and a right adjoint `e` and `r`, `e` fully faithful.  Each coherent
sheaf `M` of degrees at least zero embeds in a compact one `B`, with cokernel of the same kind, and
`r B = e B`.  So homological functors whose values are seen by maps to objects of bounded degrees
have one lower bound at all objects `r M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_isZero_shift_rightAdjoint`: the common lower bound.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated Simplicial Opposite AlgebraicGeometry SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

/-- **Values at the objects `r M`, `M` coherent, are bounded below by one number**, for a family of
homological functors that maps to objects of bounded degrees see.  Here `r` is the right adjoint of
`c`. -/
theorem exists_forall_isZero_shift_rightAdjoint {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hG : HopfAlgebra.IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {C : SSet.{u + 1}} {hC : IsStableCategory C}
    {c : StableHomotopy hC ⥤ StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    [c.CommShift ℤ] [c.IsTriangulated] [HasCoproducts.{u} (StableHomotopy hC)]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c]
    {e r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ StableHomotopy hC}
    (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit]
    (hc : ∀ F, factorsFiniteSums.{u} _ F → ∀ G, Function.Bijective (c.map : (G ⟶ F) → _))
    {t : TStructure (StableHomotopy hC)} {n : ℤ} (hn : ∀ m F, t.le m F → T.le (m + n) (c.obj F))
    {ι : Type*} {A : ι → Type*} [∀ i, Category* (A i)] [∀ i, Abelian (A i)]
    (F : ∀ i, StableHomotopy hC ⥤ A i) [∀ i, (F i).IsHomological]
    (hF : ∀ i, ∃ a : ℤ, ∀ X, t.ge (-n) X → ∀ m < a, IsZero ((F i).obj (X⟦m⟧))) {a : ℤ}
    (hU : ∀ i (X : StableHomotopy hC) (m : ℤ), ¬ IsZero ((F i).obj (X⟦m⟧)) →
      ∃ G, t.le a G ∧ ∃ f : X⟦m⟧ ⟶ G, f ≠ 0) :
    ∃ b : ℤ, ∀ i (M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))),
      M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) →
      T.ge 0 M → ∀ m < b, IsZero ((F i).obj ((r.obj M)⟦m⟧)) := by
  obtain ⟨d, hd⟩ := exists_embedding_of_mem_supportedCoherent hG hη hT
  let : e.CommShift ℤ := adj.leftAdjointCommShift ℤ
  let : r.CommShift ℤ := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have : r.IsTriangulated := adj'.isTriangulated_rightAdjoint
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  refine ⟨-(a + n + d), fun i M hM hM₀ m hm => isZero_shift_rightAdjoint (P := fun M =>
    M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) ∧ T.ge 0 M)
    adj adj' hn F hF hU (fun _ h => h.2) (fun M hM => ?_) i ⟨hM, hM₀⟩ hm⟩
  obtain ⟨B, M', f, g, δ, h, h₁, h₂, hB, h₃⟩ := hd M hM.1 hM.2
  exact ⟨B, M', f, g, δ, h, ⟨h₁, h₂⟩, nonempty_iso_of_bijective_map adj adj' (hc _
    (Triangulated.factorsFiniteSums_obj adj hB)), h₃⟩

end SatakeTheory.MainEquivalence

end
