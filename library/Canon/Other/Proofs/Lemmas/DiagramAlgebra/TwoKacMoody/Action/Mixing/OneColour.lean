import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Coupling
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Relations

/-!
# The comparison of one colour in a sum of two mixed actions

Seen through a functor, the comparison of one colour of a sum is bijective when the mates on the
two mixed blocks are invertible and the two comparisons of the summands, coupled, are bijective.

## Main statements

* `Canon.TwoKacMoody.Action.Blocks.bijective_comparisonMap`: this criterion.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action.Blocks

open SignedIndex ComparisonLattice

universe u v w v' w' z

variable {k : Type z} [Field k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I} {X : MixedCrossings A B} (T : Blocks X S)
  {Q : I → I → MvPolynomial (Fin 2) k}
  {E : Type v'} [Category.{w'} E] [Preadditive E] [Linear k E] (Φ : D ⥤ E) [Φ.Additive]
  (i : I) (M : D)

/-- The dotted units of a sum. -/
lemma dottedUnit_eq (m : ℕ) : S.dottedUnit i m M =
    A.dottedUnit i m M ≫ blockIn₂ (T.incl₁ (neg i)) (T.incl₁ (pos i)) M +
      B.dottedUnit i m M ≫ blockIn₂ (T.incl₂ (neg i)) (T.incl₂ (pos i)) M := by
  rw [dottedUnit, T.unit_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
    blockIn₂_map _ (app_dotPow _ (T.dot₁ i) m M), blockIn₂_map _ (app_dotPow _ (T.dot₂ i) m M),
    ← Category.assoc, ← Category.assoc]
  rfl

/-- The dotted counits of a sum on a block of the first action. -/
lemma dottedCounit₁₁ (m : ℕ) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (neg i)) M ≫ S.dottedCounit i m M =
      A.dottedCounit i m M := by
  rw [dottedCounit, reassoc_of% blockIn₂_outer (app_dotPow _ (T.dot₁ i) m), T.counit₁₁]
  rfl

/-- The dotted counits of a sum vanish on a mixed block. -/
lemma dottedCounit₁₂ (m : ℕ) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (neg i)) M ≫ S.dottedCounit i m M = 0 := by
  rw [dottedCounit, reassoc_of% blockIn₂_outer (app_dotPow _ (T.dot₁ i) m), T.counit₁₂,
    Limits.comp_zero]

omit [Linear k E] in
include T in
/-- A morphism into a composite is the sum of its four blocks. -/
lemma sum_blocks (s t : SignedIndex I) {W : E}
    (f : W ⟶ Φ.obj ((S.G s).obj ((S.G t).obj M))) :
    (f ≫ Φ.map (blockIn₂ (T.proj₁ s) (T.proj₁ t) M)) ≫
          Φ.map (blockIn₂ (T.incl₁ s) (T.incl₁ t) M) +
        (f ≫ Φ.map (blockIn₂ (T.proj₁ s) (T.proj₂ t) M)) ≫
          Φ.map (blockIn₂ (T.incl₁ s) (T.incl₂ t) M) +
      ((f ≫ Φ.map (blockIn₂ (T.proj₂ s) (T.proj₁ t) M)) ≫
          Φ.map (blockIn₂ (T.incl₂ s) (T.incl₁ t) M) +
        (f ≫ Φ.map (blockIn₂ (T.proj₂ s) (T.proj₂ t) M)) ≫
          Φ.map (blockIn₂ (T.incl₂ s) (T.incl₂ t) M)) = f := by
  simp only [Category.assoc, ← Φ.map_comp, ← Preadditive.comp_add, ← Φ.map_add, T.total₂,
    Φ.map_id, Category.comp_id]

section components

variable (s t : SignedIndex I) {W : E}
  (x₁₁ : W ⟶ Φ.obj ((A.G s).obj ((A.G t).obj M))) (x₁₂ : W ⟶ Φ.obj ((A.G s).obj ((B.G t).obj M)))
  (x₂₁ : W ⟶ Φ.obj ((B.G s).obj ((A.G t).obj M))) (x₂₂ : W ⟶ Φ.obj ((B.G s).obj ((B.G t).obj M)))

/-- A morphism with given blocks. -/
def assemble : W ⟶ Φ.obj ((S.G s).obj ((S.G t).obj M)) :=
  x₁₁ ≫ Φ.map (blockIn₂ (T.incl₁ s) (T.incl₁ t) M) +
      x₁₂ ≫ Φ.map (blockIn₂ (T.incl₁ s) (T.incl₂ t) M) +
    (x₂₁ ≫ Φ.map (blockIn₂ (T.incl₂ s) (T.incl₁ t) M) +
      x₂₂ ≫ Φ.map (blockIn₂ (T.incl₂ s) (T.incl₂ t) M))

omit [Linear k E] in
/-- The blocks of an assembled morphism are those given. -/
lemma assemble_proj :
    T.assemble Φ M s t x₁₁ x₁₂ x₂₁ x₂₂ ≫ Φ.map (blockIn₂ (T.proj₁ s) (T.proj₁ t) M) = x₁₁ ∧
    T.assemble Φ M s t x₁₁ x₁₂ x₂₁ x₂₂ ≫ Φ.map (blockIn₂ (T.proj₁ s) (T.proj₂ t) M) = x₁₂ ∧
    T.assemble Φ M s t x₁₁ x₁₂ x₂₁ x₂₂ ≫ Φ.map (blockIn₂ (T.proj₂ s) (T.proj₁ t) M) = x₂₁ ∧
    T.assemble Φ M s t x₁₁ x₁₂ x₂₁ x₂₂ ≫ Φ.map (blockIn₂ (T.proj₂ s) (T.proj₂ t) M) = x₂₂ := by
  have z₁ : ∀ (s : SignedIndex I) N, (T.incl₁ s ≫ T.proj₂ s).app N = 0 := T.incl_proj₁₂
  have z₂ : ∀ (s : SignedIndex I) N, (T.incl₂ s ≫ T.proj₁ s).app N = 0 := T.incl_proj₂₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [assemble, Preadditive.add_comp, Category.assoc, ← Φ.map_comp, blockIn₂_comp,
    blockIn₂_eq_zero_left (z₁ _), blockIn₂_eq_zero_left (z₂ _),
    blockIn₂_eq_zero_right _ (z₁ _ M), blockIn₂_eq_zero_right _ (z₂ _ M), T.incl_proj₁₁,
    T.incl_proj₂₂, blockIn₂_id, Φ.map_zero, Φ.map_id, Limits.comp_zero, Category.comp_id,
    add_zero, zero_add]

end components

variable (hA : A.IsQuiverHecke Q) (hB : B.IsQuiverHecke Q)

include T in
/-- The criterion for a bijective comparison of one colour. -/
theorem bijective_comparisonMap (n : ℤ) (W : E)
    (h₁₂ : IsIso (Φ.map (X.mate i i M))) (h₂₁ : IsIso (Φ.map (X.symm.mate i i M)))
    (h : Function.Bijective (coupledMap ((A.homDatum Φ hA i M).datum (k := k) W)
      ((B.homDatum Φ hB i M).datum W) (Linear.rightComp k W (Φ.map (X.coupling i M)))
      (Linear.rightComp k W (Φ.map (X.symm.coupling i M))) n)) :
    Function.Bijective (S.comparisonMap Φ n i M W) := by
  have e₁₁ := T.sigma₁₁_self i M
  have e₁₂ := T.sigma₁₂ i i M
  have e₂₁ : blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (neg i)) M ≫ S.sigma i i M =
      X.symm.mate i i M ≫ blockIn₂ (T.incl₁ (neg i)) (T.incl₂ (pos i)) M :=
    T.symm.sigma₁₂ i i M
  have e₂₂ : blockIn₂ (T.incl₂ (pos i)) (T.incl₂ (neg i)) M ≫ S.sigma i i M =
      B.sigma i i M ≫ blockIn₂ (T.incl₂ (neg i)) (T.incl₂ (pos i)) M +
        X.symm.coupling i M ≫ blockIn₂ (T.incl₁ (neg i)) (T.incl₁ (pos i)) M :=
    T.symm.sigma₁₁_self i M
  have c₂₂ : ∀ m, blockIn₂ (T.incl₂ (pos i)) (T.incl₂ (neg i)) M ≫ S.dottedCounit i m M =
      B.dottedCounit i m M := T.symm.dottedCounit₁₁ i M
  have c₂₁ : ∀ m, blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (neg i)) M ≫ S.dottedCounit i m M = 0 :=
    T.symm.dottedCounit₁₂ i M
  set L := coupledMap ((A.homDatum Φ hA i M).datum (k := k) W) ((B.homDatum Φ hB i M).datum W)
    (Linear.rightComp k W (Φ.map (X.coupling i M)))
    (Linear.rightComp k W (Φ.map (X.symm.coupling i M))) n with hL
  have hmap : ∀ (a₁₁ : W ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M)))
      (a₁₂ : W ⟶ Φ.obj ((A.G (pos i)).obj ((B.G (neg i)).obj M)))
      (a₂₁ : W ⟶ Φ.obj ((B.G (pos i)).obj ((A.G (neg i)).obj M)))
      (a₂₂ : W ⟶ Φ.obj ((B.G (pos i)).obj ((B.G (neg i)).obj M)))
      (t : Fin (-n).toNat → (W ⟶ Φ.obj M)),
      S.comparisonMap Φ n i M W (T.assemble Φ M (pos i) (neg i) a₁₁ a₁₂ a₂₁ a₂₂, t) =
        (T.assemble Φ M (neg i) (pos i)
          (L (a₁₁, a₂₂, t)).1
          (a₂₁ ≫ Φ.map (X.symm.mate i i M)) (a₁₂ ≫ Φ.map (X.mate i i M))
          (L (a₁₁, a₂₂, t)).2.1,
         (L (a₁₁, a₂₂, t)).2.2) := by
    intro a₁₁ a₁₂ a₂₁ a₂₂ t
    rw [comparisonMap_apply]
    refine Prod.ext ?_ (funext fun m => ?_)
    · refine Eq.trans ?_ (show T.assemble Φ M (neg i) (pos i)
        (a₁₁ ≫ Φ.map (A.sigma i i M) + a₂₂ ≫ Φ.map (X.symm.coupling i M) +
          ((A.homDatum Φ hA i M).datum (k := k) W).delta (tuple k _ _ t))
        (a₂₁ ≫ Φ.map (X.symm.mate i i M)) (a₁₂ ≫ Φ.map (X.mate i i M))
        (a₁₁ ≫ Φ.map (X.coupling i M) + a₂₂ ≫ Φ.map (B.sigma i i M) +
          ((B.homDatum Φ hB i M).datum (k := k) W).delta (tuple k _ _ t)) = _ from rfl)
      rw [homDatum_delta_tuple, homDatum_delta_tuple]
      simp only [assemble, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
        ← Φ.map_comp, e₁₁, e₁₂, e₂₁, e₂₂, T.dottedUnit_eq, Φ.map_add, Preadditive.comp_add,
        Finset.sum_add_distrib]
      abel
    · show T.assemble Φ M (pos i) (neg i) a₁₁ a₁₂ a₂₁ a₂₂ ≫ _ =
        ((A.homDatum Φ hA i M).datum (k := k) W).counit
            ((((A.homDatum Φ hA i M).datum (k := k) W).x ^ (m : ℕ)) a₁₁) +
          ((B.homDatum Φ hB i M).datum (k := k) W).counit
            ((((B.homDatum Φ hB i M).datum (k := k) W).x ^ (m : ℕ)) a₂₂)
      rw [homDatum_counit_x_pow, homDatum_counit_x_pow]
      simp only [assemble, Preadditive.add_comp, Category.assoc, ← Φ.map_comp, T.dottedCounit₁₁,
        T.dottedCounit₁₂, c₂₁, c₂₂, Φ.map_zero, Limits.comp_zero, add_zero, zero_add]
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨f, t⟩ hf => ?_, fun ⟨g, s⟩ => ?_⟩
  · set a₁₁ := f ≫ Φ.map (blockIn₂ (T.proj₁ (pos i)) (T.proj₁ (neg i)) M)
    set a₁₂ := f ≫ Φ.map (blockIn₂ (T.proj₁ (pos i)) (T.proj₂ (neg i)) M)
    set a₂₁ := f ≫ Φ.map (blockIn₂ (T.proj₂ (pos i)) (T.proj₁ (neg i)) M)
    set a₂₂ := f ≫ Φ.map (blockIn₂ (T.proj₂ (pos i)) (T.proj₂ (neg i)) M)
    have hs : T.assemble Φ M (pos i) (neg i) a₁₁ a₁₂ a₂₁ a₂₂ = f := T.sum_blocks Φ M _ _ f
    have hf' := (hmap a₁₁ a₁₂ a₂₁ a₂₂ t).symm.trans
      (show S.comparisonMap Φ n i M W (T.assemble Φ M (pos i) (neg i) a₁₁ a₁₂ a₂₁ a₂₂, t) = 0 by
        rw [hs]; exact hf)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hf'
    obtain ⟨p₁₁, p₁₂, p₂₁, p₂₂⟩ := T.assemble_proj Φ M (neg i) (pos i) (L (a₁₁, a₂₂, t)).1
      (a₂₁ ≫ Φ.map (X.symm.mate i i M)) (a₁₂ ≫ Φ.map (X.mate i i M)) (L (a₁₁, a₂₂, t)).2.1
    simp only [show T.assemble Φ M (neg i) (pos i) (L (a₁₁, a₂₂, t)).1
      (a₂₁ ≫ Φ.map (X.symm.mate i i M)) (a₁₂ ≫ Φ.map (X.mate i i M)) (L (a₁₁, a₂₂, t)).2.1 = 0
      from h₁, Limits.zero_comp] at p₁₁ p₁₂ p₂₁ p₂₂
    obtain ⟨ha, hbt⟩ := Prod.ext_iff.1 ((injective_iff_map_eq_zero _).1 h.injective
      (a₁₁, a₂₂, t) (Prod.ext p₁₁.symm (Prod.ext p₂₂.symm h₂)))
    obtain ⟨hb, ht⟩ := Prod.ext_iff.1 hbt
    have hd : a₂₁ = 0 := (cancel_mono (Φ.map (X.symm.mate i i M))).1
      (p₁₂.symm.trans Limits.zero_comp.symm)
    have hc : a₁₂ = 0 := (cancel_mono (Φ.map (X.mate i i M))).1
      (p₂₁.symm.trans Limits.zero_comp.symm)
    refine Prod.ext ?_ ht
    show f = 0
    rw [← hs, hd, hc, show a₁₁ = 0 from ha, show a₂₂ = 0 from hb]
    simp [assemble]
  · obtain ⟨⟨a₁₁, a₂₂, t⟩, ha⟩ := h.surjective
      (g ≫ Φ.map (blockIn₂ (T.proj₁ (neg i)) (T.proj₁ (pos i)) M),
        g ≫ Φ.map (blockIn₂ (T.proj₂ (neg i)) (T.proj₂ (pos i)) M), s)
    refine ⟨(T.assemble Φ M (pos i) (neg i) a₁₁
      ((g ≫ Φ.map (blockIn₂ (T.proj₂ (neg i)) (T.proj₁ (pos i)) M)) ≫
        inv (Φ.map (X.mate i i M)))
      ((g ≫ Φ.map (blockIn₂ (T.proj₁ (neg i)) (T.proj₂ (pos i)) M)) ≫
        inv (Φ.map (X.symm.mate i i M))) a₂₂, t), ?_⟩
    simp only [hmap, ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact Prod.ext (T.sum_blocks Φ M (neg i) (pos i) g) rfl

end Canon.TwoKacMoody.Action.Blocks

end
