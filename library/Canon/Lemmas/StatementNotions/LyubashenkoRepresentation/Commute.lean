import Canon.CategoryTheory.Monoidal.Semisimplification
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.InnerStrand
import Canon.StatementNotions.LyubashenkoRepresentation

/-!
# Lyubashenko's operators of disjoint cycles commute

The operators `A`, `D` and `E` twist groups of strands that are nested or disjoint, and `B` acts on
one factor of the tensor power.

## Main results

* `StatementNotions.IsCycleOperators.exists_castSucc`: the operators of the first handles do not
  depend on the last one.
* `StatementNotions.IsCycleOperators.comm_of_mem_range`: the operators `A`, `D` and `E` commute.
* `StatementNotions.IsCycleOperators.comm_of_ne`: `B j` commutes with the operators of the cycles that
  do not meet `b j`.
-/

open CategoryTheory hiding tensorPow
open MonoidalCategory TensorCat BraidRep

universe v u

namespace StatementNotions.IsCycleOperators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {n : ℕ}
  {A B D E : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1))}

/-- A further handle does not change the operators of the others. -/
theorem exists_castSucc {A B D E : Fin (n + 2) → (tensorPow F (n + 2) ≅ tensorPow F (n + 2))}
    (h : IsCycleOperators θ hF Λ A B D E) :
    ∃ A' B' D' E' : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1)),
      IsCycleOperators θ hF Λ A' B' D' E' ∧ ∀ j : Fin (n + 1),
        A j.castSucc = whiskerLeftIso F (A' j) ∧ B j.castSucc = whiskerLeftIso F (B' j) ∧
          D j.castSucc = whiskerLeftIso F (D' j) ∧ E j.castSucc = whiskerLeftIso F (E' j) := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, hm, hΛ, hR, hT, hS, hA0, hA, h⟩ := h
  refine ⟨Fin.cases (atFactor T _ (Fin.rev 0)) fun j => atPair (Ω ≪≫ (T ⊗ᵢ T)) n j.rev,
    fun j => atFactor (S ≪≫ T ≪≫ S.symm) _ j.rev, fun j => atFactor T _ j.rev,
    fun j => atTail (fun m => (T ⊗ᵢ θ.app (tensorPow F m)) ≪≫ R m) _ j.rev,
    ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, hm, hΛ, hR, hT, hS, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩,
    fun j => ?_⟩
  obtain ⟨hB, hD, hE⟩ := h j.castSucc
  rw [Fin.rev_castSucc] at hB hD hE
  refine ⟨?_, hB, hD, hE⟩
  cases j using Fin.cases with
  | zero => exact hA0.trans hD
  | succ j =>
    rw [← Fin.succ_castSucc, hA, Fin.rev_castSucc]
    rfl

/-- On the legs of the coend `A`, `D` and `E` leave the first strand alone, and they commute. -/
private theorem exists_actsInside_and_comm (h : IsCycleOperators θ hF Λ A B D E)
    {f g : tensorPow F (n + 1) ≅ tensorPow F (n + 1)}
    (hf : f ∈ Set.range A ∪ Set.range D ∪ Set.range E)
    (hg : g ∈ Set.range A ∪ Set.range D ∪ Set.range E) :
    (∃ ψ, ActsInside i f.hom ψ) ∧ f.hom ≫ g.hom = g.hom ≫ f.hom := by
  induction n with
  | zero =>
    obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, hA, -, h⟩ := h
    have hD : (D 0).hom = T.hom ▷ _ := congrArg Iso.hom (h 0).2.1
    have hE : (E 0).hom = (T.hom ⊗ₘ θ.hom.app _) ≫ (R 0).hom := congrArg Iso.hom (h 0).2.2
    have hS : ∀ f ∈ Set.range A ∪ Set.range D ∪ Set.range E, f = D 0 ∨ f = E 0 := by
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;> obtain rfl := Fin.fin_one_eq_zero j
      exacts [.inl hA, .inl rfl, .inr rfl]
    have h1 : ActsInside i (D 0).hom _ := hD ▸ actsInside_twist hθ hT _
    have h2 : ActsInside i (E 0).hom _ := hE ▸ leg_comp_tailTwist hθ hT (hR 0)
    have h3 : (D 0).hom ≫ (E 0).hom = (E 0).hom ≫ (D 0).hom :=
      hE ▸ h1.tailTwist_comm hθ hT (hR 0)
    obtain rfl | rfl := hS f hf <;> obtain rfl | rfl := hS g hg
    exacts [⟨⟨_, h1⟩, rfl⟩, ⟨⟨_, h1⟩, h3⟩, ⟨⟨_, h2⟩, h3.symm⟩, ⟨⟨_, h2⟩, rfl⟩]
  | succ n ih =>
    obtain ⟨A', B', D', E', h', hj⟩ := exists_castSucc h
    obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, hA, h⟩ := h
    have hS : ∀ f ∈ Set.range A ∪ Set.range D ∪ Set.range E,
        (∃ f' ∈ Set.range A' ∪ Set.range D' ∪ Set.range E', f = whiskerLeftIso F f') ∨
          f = A (Fin.last _) ∨ f = D (Fin.last _) ∨ f = E (Fin.last _) := by
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;> cases j using Fin.lastCases with
      | last => simp
      | cast j => ?_
      exacts [.inl ⟨_, .inl (.inl ⟨j, rfl⟩), (hj j).1⟩,
        .inl ⟨_, .inl (.inr ⟨j, rfl⟩), (hj j).2.2.1⟩, .inl ⟨_, .inr ⟨j, rfl⟩, (hj j).2.2.2⟩]
    have hA : (A (Fin.last _)).hom = (α_ F F (tensorPow F n)).inv ≫
        (Ω.hom ≫ (T.hom ⊗ₘ T.hom)) ▷ tensorPow F n ≫ (α_ F F (tensorPow F n)).hom := by
      rw [← Fin.succ_last, hA, Fin.rev_last]; rfl
    have hD : (D (Fin.last _)).hom = T.hom ▷ _ := by rw [(h _).2.1, Fin.rev_last]; rfl
    have hE : (E (Fin.last _)).hom = (T.hom ⊗ₘ θ.hom.app _) ≫ (R (n + 1)).hom := by
      rw [(h _).2.2, Fin.rev_last]; rfl
    obtain ⟨j, -, hJ⟩ := exists_actsInside_joinTwist hθ hT hΩ
    have iA : ActsInside i (A (Fin.last _)).hom _ := hA ▸ hJ (tensorPow F n)
    have iD : ActsInside i (D (Fin.last _)).hom _ := hD ▸ actsInside_twist hθ hT _
    have iE : ActsInside i (E (Fin.last _)).hom _ := hE ▸ leg_comp_tailTwist hθ hT (hR (n + 1))
    have cE : ∀ {φ ψ}, ActsInside i φ ψ → φ ≫ (E (Fin.last _)).hom = (E (Fin.last _)).hom ≫ φ :=
      fun h => hE ▸ h.tailTwist_comm hθ hT (hR _)
    have cD : (D (Fin.last _)).hom ≫ (A (Fin.last _)).hom =
        (A (Fin.last _)).hom ≫ (D (Fin.last _)).hom := by
      rw [hA, hD]; exact joinTwist_comm_twist hθ hT hΩ _
    have cF : ∀ f ∈ Set.range A' ∪ Set.range D' ∪ Set.range E',
        F ◁ f.hom ≫ (A (Fin.last _)).hom = (A (Fin.last _)).hom ≫ F ◁ f.hom ∧
          F ◁ f.hom ≫ (D (Fin.last _)).hom = (D (Fin.last _)).hom ≫ F ◁ f.hom := fun f hf => by
      obtain ⟨ψ, hψ⟩ := (ih h' hf hf).1
      rw [hA, hD]
      exact ⟨hψ.joinTwist_comm hθ hT hΩ, whisker_exchange _ _⟩
    replace hf := hS f hf
    replace hg := hS g hg
    refine ⟨?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ | rfl | rfl | rfl := hf
      exacts [⟨_, actsInside_whiskerLeft i f.hom⟩, ⟨_, iA⟩, ⟨_, iD⟩, ⟨_, iE⟩]
    · obtain ⟨f, hf, rfl⟩ | rfl | rfl | rfl := hf <;> obtain ⟨g, hg, rfl⟩ | rfl | rfl | rfl := hg
      exacts [(MonoidalCategory.whiskerLeft_comp F _ _).symm.trans ((congrArg (F ◁ ·)
          (ih h' hf hg).2).trans (MonoidalCategory.whiskerLeft_comp F _ _)), (cF f hf).1,
        (cF f hf).2, cE (actsInside_whiskerLeft i f.hom), (cF g hg).1.symm, rfl, cD.symm, cE iA,
        (cF g hg).2.symm, cD, rfl, cE iD, (cE (actsInside_whiskerLeft i g.hom)).symm, (cE iA).symm,
        (cE iD).symm, rfl]

/-- The operators `A`, `D` and `E` commute. -/
theorem comm_of_mem_range (h : IsCycleOperators θ hF Λ A B D E)
    {f g : tensorPow F (n + 1) ≅ tensorPow F (n + 1)}
    (hf : f ∈ Set.range A ∪ Set.range D ∪ Set.range E)
    (hg : g ∈ Set.range A ∪ Set.range D ∪ Set.range E) : f ≪≫ g = g ≪≫ f :=
  Iso.ext (exists_actsInside_and_comm h hf hg).2

/-- `B j` commutes with all operators except those of the cycles `a j`, `a (j + 1)`, `d j` and
`e j`. -/
theorem comm_of_ne (h : IsCycleOperators θ hF Λ A B D E) {j l : Fin (n + 1)} (hjl : j ≠ l) :
    B j ≪≫ B l = B l ≪≫ B j ∧ B j ≪≫ D l = D l ≪≫ B j ∧ B j ≪≫ E l = E l ≪≫ B j ∧
      ((l : ℕ) ≠ j + 1 → B j ≪≫ A l = A l ≪≫ B j) := by
  simp only [Iso.ext_iff, Iso.trans_hom]
  induction n with
  | zero => exact absurd (Fin.fin_one_eq_zero j ▸ Fin.fin_one_eq_zero l ▸ rfl) hjl
  | succ n ih =>
    obtain ⟨A', B', D', E', h', hc⟩ := exists_castSucc h
    obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, hA, h⟩ := h
    have hB : (B (Fin.last _)).hom = (S.hom ≫ T.hom ≫ S.inv) ▷ _ := by
      rw [(h _).1, Fin.rev_last]; rfl
    cases j using Fin.lastCases with
    | last =>
      cases l using Fin.lastCases with
      | last => exact absurd rfl hjl
      | cast l =>
        rw [hB, (hc l).1, (hc l).2.1, (hc l).2.2.1, (hc l).2.2.2]
        exact ⟨(whisker_exchange _ _).symm, (whisker_exchange _ _).symm,
          (whisker_exchange _ _).symm, fun _ => (whisker_exchange _ _).symm⟩
    | cast j =>
      rw [(hc j).2.1]
      cases l using Fin.lastCases with
      | last =>
        have hA : (A (Fin.last _)).hom = (α_ F F (tensorPow F n)).inv ≫
            (Ω.hom ≫ (T.hom ⊗ₘ T.hom)) ▷ tensorPow F n ≫ (α_ F F (tensorPow F n)).hom := by
          rw [← Fin.succ_last, hA, Fin.rev_last]; rfl
        have hD : (D (Fin.last _)).hom = T.hom ▷ _ := by rw [(h _).2.1, Fin.rev_last]; rfl
        have hE : (E (Fin.last _)).hom = (T.hom ⊗ₘ θ.hom.app _) ≫ (R (n + 1)).hom := by
          rw [(h _).2.2, Fin.rev_last]; rfl
        rw [hA, hB, hD, hE]
        refine ⟨whisker_exchange _ _, whisker_exchange _ _,
          (actsInside_whiskerLeft i _).tailTwist_comm hθ hT (hR (n + 1)), fun hj => ?_⟩
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (fun h0 : j.rev = 0 => hj (by
          rw [← Fin.rev_rev j, h0]; simp))
        obtain ⟨-, m, ε, hε, Ω', hΩ', R', T', S', -, -, -, -, -, -, -, h'⟩ := h'
        rw [(h' j).1, ← hk]
        exact (actsInside_whiskerLeft i _).joinTwist_comm hθ hT hΩ
      | cast l =>
        have hw : ∀ {f g : tensorPow F (n + 1) ⟶ tensorPow F (n + 1)}, f ≫ g = g ≫ f →
            F ◁ f ≫ F ◁ g = F ◁ g ≫ F ◁ f := fun h => by
          rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
        rw [(hc l).1, (hc l).2.1, (hc l).2.2.1, (hc l).2.2.2]
        obtain ⟨h1, h2, h3, h4⟩ := ih h' fun h0 => hjl (congrArg Fin.castSucc h0)
        exact ⟨hw h1, hw h2, hw h3, fun h0 => hw (h4 h0)⟩

end StatementNotions.IsCycleOperators
