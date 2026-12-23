import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SquashedCore

/-!
# Classes of framed tangles and of tangles of bands

Over an oriented surface, thickening along the framing is a bijection from the isotopy classes of
stated tangles of framed curves onto those of stated tangles of bands.

## Main definitions and results

* `Published3.Links.Tangles.thicken`: the class of the thickenings of a framed tangle.
* `Published3.Links.Tangles.classEquiv`: the bijection, with `classEquiv_mk`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {α β : Canon.Skein.StatedTangle F}
  {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}

/-- **Framed tangles with isotopic thickenings are isotopic**, over an oriented surface. -/
theorem IsThickening.isotopyStep (o : ManifoldOrientation (𝓡∂ 2) F) (h : IsThickening α T)
    (h' : IsThickening β T') (hT : T.IsotopicB T') : α.IsotopyStep β := by
  obtain ⟨_, _, _, _, hp, hg, σ, e, s⟩ := h.exists_squashedCore
  obtain ⟨_, _, _, _, hp', hg', σ', e', s'⟩ := h'.exists_squashedCore
  exact statedStep_trans (statedStep_trans s (isotopyStep_squashedCore_of_isotopicB o hp hg hp' hg'
    ((e.symm.trans hT).trans e'))) (statedStep_symm s')

/-- **Every tangle of bands is isotopic to a thickening.** -/
theorem exists_isThickening_isotopicB (T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) :
    ∃ (α : Canon.Skein.StatedTangle F) (T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ),
      IsThickening α T' ∧ T.IsotopicB T' := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  obtain ⟨P, hPu, -, hPp, hP0, -, hPg⟩ := exists_pushFamilies
    (Skein.TangleStack.isSmoothBandDeformation_const h.1) fun _ _ => h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hg : ∀ j, IsGood (P 1 0 j) := fun j p hp he => hPg 1 0 i0 j p hp he (.inl one_pos)
  refine ⟨squashedCore (hPp 1 0 i0) hg σ, _, isThickening_coreTangle _ _ _ _ _, n, m,
    fun u i => Prod.map id (squash u) ∘ c i, fun u j => Prod.map id (squash u) ∘ P u 0 j, σ,
    Skein.TangleStack.isSmoothBandDeformation_push (hPu 0) contDiff_squash,
    fun u _ => isTangleParam_squash (hPp u 0 i0) u, ?_, rfl⟩
  have e : ∀ f : ℝ × ℝ → F × ℝ, Prod.map id (squash 0) ∘ f = f := fun f =>
    funext fun p => Prod.ext rfl (squash_zero _)
  simp only [e, hP0]
  exact Prod.ext hB he

/-- The class of the thickenings of a framed tangle. -/
def thicken : TangleClass F → Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ :=
  Quotient.lift (fun α => Quot.mk _ (exists_isThickening α).choose) fun α β h =>
    Quot.sound ((exists_isThickening α).choose_spec.isotopicB_of_isotopyStep
      (exists_isThickening β).choose_spec (isotopyStep_of_isIsotopic h))

/-- It is the class of any thickening. -/
theorem thicken_mk (h : IsThickening α T) : thicken (TangleClass.mk α) = Quot.mk _ T :=
  Quot.sound ((exists_isThickening α).choose_spec.isotopicB h)

/-- **Isotopy classes of framed tangles are isotopy classes of tangles of bands**, over an oriented
surface. -/
def classEquiv (o : ManifoldOrientation (𝓡∂ 2) F) :
    TangleClass F ≃ Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ :=
  Equiv.ofBijective thicken <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨α⟩ ⟨β⟩ h
      obtain ⟨T, hT⟩ := exists_isThickening α
      obtain ⟨T', hT'⟩ := exists_isThickening β
      have h1 : (Quot.mk _ T : Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) =
          Quot.mk _ T' := (thicken_mk hT).symm.trans (h.trans (thicken_mk hT'))
      exact Quotient.sound (.rel _ _ (hT.isotopyStep o hT'
        ((Skein.KRel.isotopicB_equivalence.quot_mk_eq_iff _ _).1 h1)))
    · rintro ⟨T⟩
      obtain ⟨α, T', hα, hT⟩ := exists_isThickening_isotopicB T
      exact ⟨TangleClass.mk α, (thicken_mk hα).trans (Quot.sound hT).symm⟩

/-- The bijection takes the class of a framed tangle to the class of its thickenings. -/
theorem classEquiv_mk (o : ManifoldOrientation (𝓡∂ 2) F) (h : IsThickening α T) :
    classEquiv o (TangleClass.mk α) = Quot.mk _ T :=
  thicken_mk h

end Published3.Links.Tangles
