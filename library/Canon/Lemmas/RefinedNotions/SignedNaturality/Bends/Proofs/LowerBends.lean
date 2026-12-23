/-
Bend morphisms of theories of necks and changes of the lower circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperBends

/-!
# Bend morphisms and changes of the lower circles

A disc is off three families `a', a, b` of circles, and the model surface has one handle more there,
with the circles of a thin triple of the torus.  Over short necks changes of the lower circles
commute with the maps `x ↦ x × {c}`.  So they commute with the bend morphisms.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.lowerHom_comp_of_isBendHom`: changes of the lower
  circles.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable {C : Type u} [Category.{v} C]

/-- Two composites with one morphism between their middle objects. -/
private theorem comp_eq_of_square {A A' B B' V : C} {t : A ⟶ A'} {i : A ⟶ B} {i' : A' ⟶ B'}
    {t' : B ⟶ B'} {j : B ⟶ V} {j' : B' ⟶ V} (h : t ≫ i' = i ≫ t') (h' : t' ≫ j' = j) :
    t ≫ i' ≫ j' = i ≫ j := by
  rw [← h', ← Category.assoc, h, Category.assoc]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k}
  {M N : NeckPlace E} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {K : CircleTheory f m C} {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K')
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {Z : MarkedSurface E.Surface}
  {a' a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {ha' : IsDiagramFamily E a'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}

include hM in
/-- **Bend morphisms and changes of the lower circles.** -/
theorem lowerHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (h : Q .minus ![a', a, b] {0, 1} {2}) (H : AreFamilies E ![a', a, b])
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb ra' hs hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 1 2 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha' hb hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S a' b} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a', b, ha', hb, hx', ra', rb, hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hw : (⟨a', b, ha', hb, hx', ra', rb, hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    {g g'} (hg : B.IsBendHom hB hQ' hR' hu v g) (hg' : B.IsBendHom hB hQ' hR' hw v g') :
    K.lowerHom (hQ.isSided (hQ.of_minus h)) ⟨_, r⟩ ⟨_, q⟩ ≫ g' = g := by
  have haM : ∀ i, M.Misses (![a', a, b] i) := Fin.forall_fin_succ.2
    ⟨hw'.lower, Fin.forall_fin_two.2 ⟨hu'.lower, hu'.upper⟩⟩
  have hm : ∀ i, N.Misses (![a', a, b] i) := Fin.forall_fin_succ.2
    ⟨hw.lower, Fin.forall_fin_two.2 ⟨hu.lower, hu.upper⟩⟩
  have HS : IsSideSetting H.multi m .minus {0, 1} {2} (H.gens S) := (hQ.isSided h).choose_spec
  obtain ⟨n, hn, hn'⟩ := HS.exists_lowBounds_lower (V := H.lowTurnGens m S S) rfl rfl rfl
  obtain ⟨ψ, hψ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨p, ⟨σ, hσ, hδ, hσu, ht, key⟩, hpu, hpw, hp⟩ :=
    ((B.lower H hm haM hM hn hn' hΔ hu'.isKeptBy hr hq (hQ.isSided (hQ.of_minus h))).and_eventually
      ((hg.eventually_translated hQ hM hu' hψ h0 hor hid hev).and
        ((hg'.eventually_translated hQ hM hw' hψ h0 hor hid hev).and hev))).exists
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key⟩ := key (ψ p) ⟨hor p, hid p, hp⟩
  let H' := H.addCircle N hc hm hδ
  have h' := hB.lower_triple (hm 0) (hm 1) (hm 2) hσ hδ ht (hQ.of_minus (f := f) h)
  have A₁ : AreTuplesAbove H hm hδ 1 2 S S' := fun x p hp =>
    hB.mem_iff hu.lower hu.upper ha hb hx hσ isTorusMotion_refl hσ (range_comp ..).symm hσu ra rb
      x.1 x.2 p hp
  have A₀ : AreTuplesAbove H hm hδ 0 2 S S' := fun x p hp =>
    hB.mem_iff hw.lower hw.upper ha' hb hx' isTorusMotion_refl isTorusMotion_refl
      isTorusMotion_refl (image_id _) (image_id _) ra' rb x.1 x.2 p hp
  have r₁ := hB.lower hu.lower ha hσ ra
  have r₂ := hB.upper (σ := .refl _ _ _) hu.upper hb isTorusMotion_refl rb
  have r₀ := hB.lower (σ := .refl _ _ _) hw.lower ha' isTorusMotion_refl ra'
  have s₁ := hQ'.pair h' (i := 1) (j := 2) (by decide) (by simp) (by simp)
  have s₀ := hQ'.pair h' (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have k₁ := hpu.lifted H hm (i := 1) (j := 2) hδ hS' hX' hσ (range_comp σ torusLower) hσu.symm
    A₁ (h₀' := H'.isDiagramFamily 1) (h₁' := H'.isDiagramFamily 2)
    (h₀₁' := H'.crosses 1 2 (by decide)) (ra' := r₁) (rb' := r₂) (hs' := s₁) U hU κ l hl S₁ hS₁
  have k₀ := hpw.lifted H hm (i := 0) (j := 2) hδ hS' hX' isTorusMotion_refl (image_id _).symm
    (image_id _).symm A₀ (h₀' := H'.isDiagramFamily 0) (h₁' := H'.isDiagramFamily 2)
    (h₀₁' := H'.crosses 0 2 (by decide)) (ra' := r₀) (rb' := r₂) (hs' := s₀) U hU κ l hl S₀ hS₀
  obtain ⟨b, ⟨X, Δ', P', R', hP₁, hR₁, hP₂, hR₂, hsq⟩, k₁, k₀⟩ := (key.and (k₁.and k₀)).exists
  obtain ⟨O₁, hO₁, k₁⟩ := k₁ X Δ' P' hP₁ hP₂
  obtain ⟨O₀, hO₀, k₀⟩ := k₀ X Δ' R' hR₁ hR₂
  obtain ⟨W₁, hW₁, W₀, hW₀, hsq⟩ := hsq S' A₁ A₀
  obtain ⟨P₁, hP₁', hP₁O⟩ := ((frequently_isRegularPath (markedMultiData (M := H'.multi) X Δ')
    (show (1 : Fin 3) ≠ 2 by decide) hP₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₁ hW₁))).exists
  obtain ⟨P₀, hP₀', hP₀O⟩ := ((frequently_isRegularPath (markedMultiData (M := H'.multi) X Δ')
    (show (0 : Fin 3) ≠ 2 by decide) hR₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₀ hW₀))).exists
  obtain ⟨i₁, hi₁, rfl⟩ := k₁ (lowPathOf _ hP₁') hP₁O.1
  obtain ⟨i₀, hi₀, rfl⟩ := k₀ (lowPathOf _ hP₀') hP₀O.1
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' :=
    ⟨_, _, H'.isDiagramFamily 1, H'.isDiagramFamily 2, H'.crosses 1 2 (by decide), r₁, r₂, s₁, X,
      ⟨Δ'.pairData 1 2 (by decide), lowPathOf _ hP₁'⟩⟩
  let w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' :=
    ⟨_, _, H'.isDiagramFamily 0, H'.isDiagramFamily 2, H'.crosses 0 2 (by decide), r₀, r₂, s₀, X,
      ⟨Δ'.pairData 0 2 (by decide), lowPathOf _ hP₀'⟩⟩
  have e := (K'.isEdgeRelation_vertexIso hQ' hR').lower u (hc := w.isLower) (hx := w.crosses)
    (hc₀ := r₀) (hs := s₀) w.path (hQ'.isSided h') h'
  exact comp_eq_of_square (hsq ⟨_, lowPathOf _ hP₁'⟩ ⟨_, lowPathOf _ hP₀'⟩ rfl rfl hP₁O.2 hP₀O.2
    hP₁' hP₀' (hQ'.isSided h') hi₁ hi₀) ((congrArg (· ≫ (K'.vertexIso hQ' hR' w v).hom)
      e).symm.trans (K'.vertexIso_comp hQ' hR' u w v))

end RefinedNotions.SignedNaturality.NeckTheory
