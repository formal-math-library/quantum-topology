import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Maps of families with scalars from maps without

Let `P` be the operators without scalars among the operators `O`, and let a functor `b` from `O` to
`P` replace the scalars by colours and add a label to the module.  Let a family over `O` map along
`b` to its part over `P`, as by pullback to the new label, and let a second family come back from
there.  Then a map of the parts over `P` gives a map of the families, which is the given one on the
objects over `P` that the first family maps by transport to the new label, and keeps colimits and
the structures that are given by colours if the given one does.

## Main results

* `SatakeTheory.exists_map_of_plain`: the map of the families.
* `SatakeTheory.areNaturallyEquivalentOver_of_plain`: it keeps structures.
* `SatakeTheory.preservesSmallColimits_of_plain`: it keeps colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace SatakeTheory

variable {O P : Type u} [Category.{0} O] [Category.{0} P] {ι : P ⥤ O} {b : O ⥤ P}
  {A B A' B' B₁ N : SSet.{u}} {QA : A ⟶ nerve O} {QB : B ⟶ nerve O} {a : A' ⟶ A} {qA : A' ⟶ nerve P}
  {a' : B' ⟶ B} {qB : B' ⟶ nerve P} {b' : B₁ ⟶ B'} {q₁ : B₁ ⟶ nerve O}

/-- **A map of families with scalars from a map without.** -/
theorem exists_map_of_plain (hB : IsCoCartesianFibration QB)
    (sA : IsPullback a qA QA (nerveMap ι)) (sB : IsPullback a' qB QB (nerveMap ι))
    (s₁ : IsPullback b' q₁ qB (nerveMap b))
    -- the ends
    (ε : 𝟭 P ⟶ ι ⋙ b) {α : A ⟶ A'} (hα : α ≫ qA = QA ≫ nerveMap b)
    (hαc : ∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge qA (α.app _ e)) {i : N ⟶ A'}
    (hαε : IsTransportOf qA ε (i ≫ qA) i (i ≫ a ≫ α)) {β : B₁ ⟶ B} (hβ : β ≫ QB = q₁)
    (hβc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge QB (β.app _ e))
    (hβε : ∃ T : B' ⟶ B₁, T ≫ q₁ = qB ≫ nerveMap ι ∧ IsTransportOf qB ε qB (𝟙 B') (T ≫ b') ∧
      AreNaturallyEquivalentOver QB (T ≫ β) a')
    -- the map without scalars
    {Φ : A' ⟶ B'} (hΦ : Φ ≫ qB = qA)
    (hΦc : ∀ e, IsCoCartesianEdge qA e → IsCoCartesianEdge qB (Φ.app _ e)) :
    ∃ Ψ : A ⟶ B₁, Ψ ≫ b' = α ≫ Φ ∧ (Ψ ≫ β) ≫ QB = QA ∧
      (∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge QB ((Ψ ≫ β).app _ e)) ∧
      AreNaturallyEquivalentOver QB (i ≫ a ≫ Ψ ≫ β) (i ≫ Φ ≫ a') := by
  have hw : (α ≫ Φ) ≫ qB = QA ≫ nerveMap b := by rw [Category.assoc, hΦ, hα]
  have hqB : IsCoCartesianFibration qB := .of_isPullback sB hB
  have hq₁ : IsCoCartesianFibration q₁ := .of_isPullback s₁ hqB
  refine ⟨s₁.lift _ _ hw, s₁.lift_fst _ _ _, by rw [Category.assoc, hβ, s₁.lift_snd],
    fun e he => hβc _ (.of_isPullback s₁ ?_), ?_⟩
  · have := hΦc _ (hαc e he)
    rwa [← NatTrans.comp_app_apply, ← s₁.lift_fst _ _ hw] at this
  · obtain ⟨T, hT, hTε, hTβ⟩ := hβε
    have := hB.1
    have := hqB.1
    have h₁ : AreNaturallyEquivalentOver q₁ (i ≫ a ≫ s₁.lift _ _ hw) (i ≫ Φ ≫ T) := by
      refine areNaturallyEquivalentOver_of_isPullback s₁ hqB ?_ ?_
      · simp only [Category.assoc, s₁.lift_snd, hT, reassoc_of% hΦ, sA.w]
      · have h₂ := hTε.comp_left (i ≫ Φ)
        rw [Category.assoc, hΦ] at h₂
        have h₃ := (hαε.comp_over hΦ hΦc).equivalent hqB h₂ (by
          rw [Category.comp_id]
          exact CatTransfer.areNaturallyEquivalentOver_rfl _)
        simpa only [Category.assoc, s₁.lift_fst] using h₃
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right β hβ h₁
    have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (i ≫ Φ) hTβ
    simp only [Category.assoc] at h₂ h₃
    exact CatTransfer.areNaturallyEquivalentOver_trans hB h₂ h₃

section Kept

variable {C : Type u} [Category.{0} C] {c : P ⥤ C} {R K R₁ T : SSet.{u}} [Quasicategory K]
  {r : R ⟶ nerve C} {p : K ⟶ T} [InnerFibration p] {i : R₁ ⟶ R} {r₁ : R₁ ⟶ nerve O}
  {m : nerve O ⟶ T} {σ : R₁ ⟶ K} {cA : A' ⟶ R} {cB : B' ⟶ R} {kA : A ⟶ K} {kB : B ⟶ K}
  {uA : A ⟶ R₁} {uB : B₁ ⟶ R₁} {α : A ⟶ A'} {β : B₁ ⟶ B} {Φ : A' ⟶ B'} {Ψ : A ⟶ B₁}

/-- **The map of families with scalars keeps a structure** that both ends give by the colours, if
the map without scalars keeps the colours. -/
theorem areNaturallyEquivalentOver_of_plain (hr : IsCoCartesianFibration r)
    (sR : IsPullback i r₁ r (nerveMap (b ⋙ c))) (hσ : σ ≫ p = r₁ ≫ m)
    (hA₁ : uA ≫ i = α ≫ cA) (hA₂ : uA ≫ r₁ = QA) (hA : AreNaturallyEquivalentOver p (uA ≫ σ) kA)
    (hB₁ : uB ≫ i = b' ≫ cB) (hB₂ : uB ≫ r₁ = q₁)
    (hB : AreNaturallyEquivalentOver p (β ≫ kB) (uB ≫ σ))
    (hΦ : AreNaturallyEquivalentOver r (Φ ≫ cB) cA) (hΨ : Ψ ≫ b' = α ≫ Φ) (hΨ' : Ψ ≫ q₁ = QA) :
    AreNaturallyEquivalentOver p ((Ψ ≫ β) ≫ kB) kA := by
  have h₁ : AreNaturallyEquivalentOver r₁ (Ψ ≫ uB) uA := by
    refine areNaturallyEquivalentOver_of_isPullback sR hr ?_ ?_
    · rw [Category.assoc, hB₂, hΨ', hA₂]
    · rw [Category.assoc, hB₁, reassoc_of% hΨ, hA₁]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left α hΦ
  have h₂ := LanglandsTheory.areNaturallyEquivalentOver_comp_base σ hσ h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left Ψ hB
  rw [Category.assoc] at h₂ ⊢
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans h₃
    (LanglandsSpectral.areNaturallyEquivalentOver_trans h₂ hA)

end Kept

/-- **The map of families with scalars keeps colimits** over an operator, if the ends and the map
without scalars do. -/
theorem preservesSmallColimits_of_plain [InnerFibration qB]
    (s₁ : IsPullback b' q₁ qB (nerveMap b)) {α : A ⟶ A'} (hα : α ≫ qA = QA ≫ nerveMap b)
    {β : B₁ ⟶ B} (hβ : β ≫ QB = q₁) {Φ : A' ⟶ B'} (hΦ : Φ ≫ qB = qA) {Ψ : A ⟶ B₁}
    (hΨ : Ψ ≫ b' = α ≫ Φ) (hΨ' : (Ψ ≫ β) ≫ QB = QA) (s : (nerve O) _⦋0⦌)
    (h₁ : SSet.PreservesSmallColimits.{w} (fibreMapOver (nerveMap b) α hα s))
    (h₂ : SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ ((nerveMap b).app _ s)))
    (h₃ : SSet.PreservesSmallColimits.{w} (fibreMap β hβ s)) :
    SSet.PreservesSmallColimits.{w} (fibreMap (Ψ ≫ β) hΨ' s) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback s₁ (s := s) rfl
  have hq₁ : Ψ ≫ q₁ = QA := by rw [← hβ, ← Category.assoc, hΨ']
  have he' : e.inv ≫ (fibre q₁ s).ι ≫ b' = (fibre qB _).ι := by rw [← he, Iso.inv_hom_id_assoc]
  have h₄ : fibreMapOver (nerveMap b) α hα s ≫ fibreMap Φ hΦ ((nerveMap b).app _ s) ≫ e.inv =
      fibreMap Ψ hq₁ s := by
    rw [← cancel_mono (fibre q₁ s).ι]
    refine s₁.hom_ext ?_ ?_
    · simp only [Category.assoc, he', fibreMap, fibreMapOver, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, hΨ]
    · simp only [Category.assoc, fibre_ι_comp, comp_const]
  have h : fibreMap (Ψ ≫ β) hΨ' s = fibreMapOver (nerveMap b) α hα s ≫
      fibreMap Φ hΦ ((nerveMap b).app _ s) ≫ e.inv ≫ fibreMap β hβ s := by
    have h₅ := congrArg (· ≫ fibreMap β hβ s) h₄
    simp only [Category.assoc] at h₅
    rw [h₅, ← cancel_mono (fibre QB s).ι]
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  have := quasicategory_fibre qB ((nerveMap b).app _ s)
  have hi := isEquivalence_of_isIso e.inv
  have := hi.2.1
  rw [h]
  exact PresentableObj.preservesSmallColimits_comp h₁ (PresentableObj.preservesSmallColimits_comp h₂
    (PresentableObj.preservesSmallColimits_comp hi.preservesSmallColimits h₃))

end SatakeTheory
