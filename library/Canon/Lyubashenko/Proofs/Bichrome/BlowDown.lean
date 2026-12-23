import Canon.Lyubashenko.Proofs.Bichrome.BlowDownWords
import Canon.Lyubashenko.Proofs.Bichrome.CircleValue
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws

/-!
# Blowing down a red circle round a graph

A red circle of framing `±1` on the horizontal unit circle, beside an admissible graph that misses
the wall of the cylinder over it, goes away for the scalar of the kinked circle of its sign and
leaves the graph with the opposite full twist.

## Main results

* `Lyubashenko.Bichrome.graphValue_redLoops_blowDown`: the blow-down, given a further colour.
* `Lyubashenko.Bichrome.redLaws_graphValue`: the laws behind the surgery formula.
-/

open CategoryTheory MonoidalCategory Limits Set
open Canon Canon.SlicedTangle Canon.RibbonCategory Canon.RibbonValue TensorCat
open Lyubashenko.Contraction
open Canon.Skein Canon.Skein.Encircled Canon.Skein.RibbonLevel

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {red red' : C → Prop}

/-- The normal form sees the red colours of the minima alone. -/
theorem nf_congr_red : ∀ {W : List (Sl C)},
    (∀ x ∈ W, ∀ a, x.gen = .cup a → (red a.1 ↔ red' a.1)) → nf red W = nf red' W
  | [], _ => rfl
  | x :: W, h => by
    have hk : keep red x.gen = keep red' x.gen := by
      have hx := h x List.mem_cons_self
      cases hg : x.gen with
      | cup a => by_cases hr : red a.1 <;> simp [keep, hr, ← hx a hg]
      | _ => rfl
    have hl : low red x = low red' x := by simp only [low, hk]
    simp only [nf, hl, nf_congr_red fun y hy => h y (List.mem_cons_of_mem x hy)]

end Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red red' : C → Prop}
  {I : ObjectProperty C}

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of a graph sees the red colours of its strands alone. -/
theorem graphValue_congr_red {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
    (G : ClosedGraph C) (h : ∀ e, red (G.1.strandColour e) ↔ red' (G.1.strandColour e)) :
    graphValue j α red t G = graphValue j α red' t G := by
  classical
  obtain ⟨hiso, hdraw⟩ := (exists_isIsotopic_isDrawing G).choose_spec.choose_spec
  have hnf : nf red (exists_isIsotopic_isDrawing G).choose_spec.choose.slices =
      nf red' (exists_isIsotopic_isDrawing G).choose_spec.choose.slices :=
    nf_congr_red fun x hx a hg => by
      obtain ⟨i, hi⟩ := hdraw.exists_strandColour_eq hx (e := a)
        (by simp [Slice.src, Slice.tgt, hg, Generator.src, Generator.tgt])
      obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
      rw [← hi, ← (Equiv.sumCongr eL eE).apply_symm_apply i, hcol]
      exact h _
  have key : ∀ N N' : Normal C (Box C), N = N' →
      (if h : IsPath [] N.vec N.ends ∧ I (lineObj N.ends) then
          t ⟨lineObj N.ends, h.2⟩ (zv j α (evs N.word) N.ends ≫ evalPath id boxMap N.vec h.1)
        else 0) =
      if h : IsPath [] N'.vec N'.ends ∧ I (lineObj N'.ends) then
          t ⟨lineObj N'.ends, h.2⟩ (zv j α (evs N'.word) N'.ends ≫ evalPath id boxMap N'.vec h.1)
        else 0 := by
    rintro _ _ rfl
    rfl
  exact key _ _ hnf

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The words of an admissible graph are admissible and have its value. -/
theorem graphValue_eq_of_isGraphWord {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
    (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G) {w : List (Sl C)} (hw : IsGraphWord G w) :
    IsAdmissible red I w ∧ graphValue j α red t G = value j α red t w := by
  obtain ⟨G', d, hiso, hd, p, q, e⟩ := hw
  have h := value_eq_of_equivalent (α := α) (red := red) hj hI ht e
  have had := isAdmissible_of_isDrawing (hG.of_isIsotopic hiso) hd
  exact ⟨h.1.1 had, (graphValue_eq_of_isDrawing hj hI ht hG hiso hd).trans (h.2 had)⟩

/-- **The blow-down.** A red circle of framing `ε = ±1` on the horizontal unit circle, beside an
admissible graph that misses the wall of the cylinder over it, gives the scalar of `ε` times the
value of the graph with `-ε` full twists, given a further colour absent from the graph. -/
theorem graphValue_redLoops_blowDown (hj : IsRightDualCoend F j)
    (hI : ModifiedTrace.IsIdeal I) (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {dp dm : k}
    (hΦ : ∀ (o : Bool) (A : C), ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = (bif o then dp else dm) • ((ρ_ A).hom ≫ kinkMap (!o) A))
    {ρ ρ' : C} (hρ : red ρ) (hne : ρ' ≠ ρ) (R R' : ClosedGraph C)
    (hR : IsAdmissibleGraph red I R) (hρ' : ∀ e, R.1.strandColour e ≠ ρ')
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (hf : ∀ i, K.framingNumber i = ε)
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) R.1 R'.1)
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    graphValue j α red (fun P f => t P f) (redLoops ρ R K hd) =
      signFactor dp dm ε * graphValue j α red (fun P f => t P f) R' := by
  obtain ⟨e, he, heI⟩ := hR.2
  obtain ⟨o, σ, hd', s, r, b, a, rfl, hb, ha, hocc, hw, hw'⟩ :=
    exists_blowDown_words_of_framing ρ R R' e hρ' ε hε K hK hcirc hf hwall hR' hd
  have hR'₀ : IsAdmissibleGraph red I R' := hR.of_isCarriedBy hR' R'.1.isCarriedBy_id
  obtain ⟨had, hv'⟩ :=
    graphValue_eq_of_isGraphWord (α := α) (t := fun P f => t P f) hj hI ht hR'₀ hw'
  obtain ⟨sb, sa⟩ := isSeparated_append.1 had.1
  obtain ⟨x, hx, y, hy, hye⟩ := hocc e
  obtain ⟨z, hz, hzy⟩ := exists_mem_ends_of_mem (red := red) (hb.append ha) hx
    (List.mem_append_right _ hy) (hye ▸ he)
  rw [← graphValue_redLoops_reverse hj hI (t := fun P f => t P f) ht hα hR hρ hne hρ' K σ hd hd',
    (graphValue_eq_of_isGraphWord hj hI ht (hR.withLoops _ _ hd') hw).2, hv',
    value_kinkedCircle hj hI t ht o hρ (hΦ o) hb ha sb (isSeparated_append.1 sa).2
      (by simpa [nf_append, Normal.below] using hz) (hzy.trans hye ▸ heI)]
  cases o <;> simp [signFactor]

/-- **The value of admissible graphs obeys the laws of red loops**, when the element is fixed by
reversals, blows kinked circles down for nonzero scalars and every finite set misses a colour. -/
theorem redLaws_graphValue (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {dp dm : k} (hp : dp ≠ 0) (hm : dm ≠ 0)
    (hΦ : ∀ (o : Bool) (A : C), ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = (bif o then dp else dm) • ((ρ_ A).hom ≫ kinkMap (!o) A))
    (hfresh : ∀ S : Set C, S.Finite → ∃ X, X ∉ S) {ρ : C} (hρ : red ρ) :
    RedLaws (graphValue j α red fun P f => t P f) ρ (IsAdmissibleGraph red I) dp dm := by
  have fresh : ∀ G : ClosedGraph C, ∃ ρ', ρ' ≠ ρ ∧ ∀ e, G.1.strandColour e ≠ ρ' := fun G => by
    obtain ⟨ρ', h⟩ := hfresh _ ((Set.finite_range G.1.strandColour).insert ρ)
    exact ⟨ρ', fun e => h (e ▸ mem_insert _ _), fun e he => h (mem_insert_of_mem _ ⟨e, he⟩)⟩
  exact {
    adm_congr := fun h hG => hG.of_isIsotopic h
    adm_carried := fun hf hg hG => hG.of_isCarriedBy hf hg
    adm_withLoops := fun L hd hG => hG.withLoops L _ hd
    value_congr := fun h hG => graphValue_eq_of_isIsotopic hj hI ht hG h
    value_reverse := fun G L s hd hd' hG => by
      obtain ⟨ρ', hne, hρ'⟩ := fresh G
      exact graphValue_redLoops_reverse hj hI ht hα hG hρ hne hρ' L s hd hd'
    blowDown := fun R R' ε hε K hK hcirc hf hwall hcar hd hR => by
      obtain ⟨ρ', hne, hρ'⟩ := fresh R
      exact graphValue_redLoops_blowDown hj hI t ht hα hΦ hρ hne R R' hR hρ' ε hε K hK hcirc hf
        hwall hcar hd
    dp_ne_zero := hp
    dm_ne_zero := hm }

end Lyubashenko.Bichrome

end
