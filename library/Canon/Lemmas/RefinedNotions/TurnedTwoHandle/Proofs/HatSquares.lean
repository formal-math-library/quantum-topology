/-
Two exchanges of disjoint circles of the second handlebody commute.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatComposites
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatModel

/-!
# Commuting exchanges

The circle of a cut is exchanged for a dual circle, and on the surface after surgery some circles
are exchanged as well. Both orders of the two exchanges give the same morphism between the complexes
of pairs of handlebodies in the hat flavour, when it is summed over all labels in the middle.

## Main definition

* `RefinedNotions.HasHatComposites`: an exchange is the sum of the composites through a handlebody.

## Main results

* `RefinedNotions.hasHatComposites`: two exchanges in a row, on all surfaces.
* `RefinedNotions.hasHatComposites_handle`: the two orders of two exchanges.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {F F' : BasedSurface} {P R : BodyPair F} {X : Body F}

/-- Handlebodies with a property of three of their systems are carried along. -/
theorem hasTriple_map {T : ∀ D : MultiDiagram 3, Fin D.k → Fin 3 → Fin 3 → Fin 3 → Prop}
    {E : PointedDiagram} {m : Fin E.k} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {X Y Z : Body F}
    (h : HasTriple T E m d X Y Z) (g : Diffeo F F') : HasTriple T E m (d.trans g.toDiffeomorph)
      (X.map g.loops) (Y.map g.loops) (Z.map g.loops) :=
  let ⟨c, hc, i, j, l, hij, hjl, hil, hadm, hX, hY, hZ, hS⟩ := h
  ⟨c, hc, i, j, l, hij, hjl, hil, hadm, hX.map g, hY.map g, hZ.map g, hS⟩

/-- Two exchanges in a row are carried along. -/
theorem isDoubleExchangeSystem_map {V X Y Z : Body F} {g : ℕ}
    {x y z : Fin g → SimpleClosedCurve (𝓡 2) F} (h : IsDoubleExchangeSystem V X Y Z x y z)
    (hV : V.Normal) (f : Diffeo F F') : IsDoubleExchangeSystem (V.map f.loops) (X.map f.loops)
      (Y.map f.loops) (Z.map f.loops) (fun i => (x i).mapDiffeomorph f.toDiffeomorph)
        (fun i => (y i).mapDiffeomorph f.toDiffeomorph)
          fun i => (z i).mapDiffeomorph f.toDiffeomorph where
  fst := h.fst.map hV f
  snd := h.snd.map hV f
  both := h.both.map hV f
  kept i := by
    simp only [SimpleClosedCurve.range_mapDiffeomorph]
    exact (h.kept i).imp (congrArg _) (congrArg _)

variable (P X) in
/-- The labels in the middle are carried along by a diffeomorphism. -/
def middleEquiv (g : Diffeo F F') :
    MiddlePair P X ≃ MiddlePair (BodyPair.move g P) (X.map g.loops) where
  toFun Q := ⟨BodyPair.move g Q.1, congrArg (Subgroup.map g.loops) Q.2.1,
    congrArg (Subgroup.map g.loops) Q.2.2⟩
  invFun Q := ⟨BodyPair.move g.symm Q.1, (congrArg (Subgroup.map g.symm.loops) Q.2.1).trans
    (congrArg BodyPair.lower (bodyPairs.move_symm_eq (g := g) (P := P) rfl)),
      (congrArg (Subgroup.map g.symm.loops) Q.2.2).trans (by
        rw [Subgroup.map_map, g.loops_symm_comp, Subgroup.map_id])⟩
  left_inv _ := Subtype.ext (bodyPairs.move_symm_eq rfl)
  right_inv _ := Subtype.ext (bodyPairs.move_symm_eq (g := g.symm) rfl)

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} {x y z : Fin n → SimpleClosedCurve (𝓡 2) F}
  (hX : IsDoubleExchangeSystem R.upper P.upper X R.upper x y z) (h : R.lower = P.lower)
  (ht : ∀ (E : PointedDiagram) (m : Fin E.k) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), E.k = 1 →
    F.IsReadOn (E.w m) d → HasTopTriple E m d P.upper X R.upper)
include ht

/-- Two exchanges in a row, over a model surface. -/
theorem exists_sum_hatNaturalHoms_comp {g : ℕ} (c : Diffeo F (modelSurface g)) :
    ∃ s : Finset (MiddlePair P X), ∀ s' ⊇ s,
      ∑ Q ∈ s', hatNaturalHoms.hom ((Q.fst hX).move c) ≫ hatNaturalHoms.hom ((Q.snd hX h).move c) =
        hatNaturalHoms.hom (IsUpperExchange.move c ⟨h, n, x, z, hX.both.mono le_top⟩) := by
  cases g with
  | zero => exact (isEmpty_bodyPair.false (BodyPair.move c P)).elim
  | succ g =>
    let S := modelStage g
    have hd := S.isReadOn_chart.trans c.symm
    have ht' := hasTriple_map (ht S.diagram S.index _ S.k_eq_one hd) c
    have e : (S.chart.trans c.symm.toDiffeomorph).trans c.toDiffeomorph = S.chart :=
      Diffeomorph.ext fun x => c.toDiffeomorph.apply_symm_apply _
    rw [e] at ht'
    obtain ⟨s, hs⟩ := exists_sum_hatHom_comp (P := BodyPair.move c P)
      (R := BodyPair.move c R) (isDoubleExchangeSystem_map hX R.normal_upper c) S.k_eq_one
      S.isReadOn_chart (congrArg (Subgroup.map c.loops) h) ht'
    refine ⟨s.map (middleEquiv P X c).symm.toEmbedding, fun s' hs' => ?_⟩
    have := hs (s'.map (middleEquiv P X c).toEmbedding) (fun Q hQ => ?_) (S.vertex .hat _)
      (fun Q => S.vertex .hat Q.1) (S.vertex .hat _)
    · rw [Finset.sum_map] at this
      exact this
    · exact Finset.mem_map.2 ⟨_, hs' (Finset.mem_map_of_mem _ hQ),
        (middleEquiv P X c).apply_symm_apply Q⟩

omit ht in
variable (P X R) in
/-- The map of the exchange of the second handlebody of `P` for that of `R` is the sum of the
composites through the pairs with `X`, and finitely many labels of these pairs matter. -/
def HasHatComposites : Prop :=
  ∃ (h₀ : IsUpperExchange P R) (h₁ : ∀ Q : MiddlePair P X, IsUpperExchange P Q.1)
    (h₂ : ∀ Q : MiddlePair P X, IsUpperExchange Q.1 R) (s : Finset (MiddlePair P X)),
      ∀ s' ⊇ s, ∑ Q ∈ s', hatHoms.hom (h₁ Q) ≫ hatHoms.hom (h₂ Q) = hatHoms.hom h₀

include hX h in
/-- **Two exchanges in a row** are one exchange, when the product of the top generators is a top
generator. -/
theorem hasHatComposites : HasHatComposites P R X :=
  ⟨⟨h, n, x, z, hX.both.mono le_top⟩, fun Q => Q.fst hX, fun Q => Q.snd hX h,
    exists_sum_hatNaturalHoms_comp hX h ht ((pairModel .hat).chart F)⟩

omit ht in
/-- **Two exchanges commute**: some circles of the surface after surgery, and the circle of the cut
for a dual one. In both orders they are the one exchange from the first to the last handlebody. -/
theorem hasHatComposites_handle {K : Cut F} (e : K.Dual) {U V : Body K.base} {g : ℕ}
    {a b : Fin g → SimpleClosedCurve (𝓡 2) K.base} (hUV : IsExchangeSystem ⊤ U V a b)
    (hP : P.upper = K.addDual e U) (hR : R.upper = K.addCut V) (h : R.lower = P.lower) :
    HasHatComposites P R (K.addDual e V) ∧ HasHatComposites P R (K.addCut U) := by
  have hUV' : IsExchangeSystem V U V a b := ⟨hUV.left, hUV.right, hUV.disjoint, fun i =>
    (hUV.exchange i).imp_right fun h => ⟨hUV.right.isOfSystem.2.2.2.2.1 i, h.2⟩⟩
  obtain ⟨⟨c, c', c'', hc⟩, b, b', b'', hb⟩ :=
    hUV'.exists_double_handle hUV.right.isOfSystem.2.2.2.1 e
  rw [← hP, ← hR] at hc hb
  refine ⟨hasHatComposites hc h fun E m d hk hd => ?_, hasHatComposites hb h fun E m d hk hd => ?_⟩
  all_goals rw [hP, hR]
  exacts [(hUV'.hasTopTriple e hk hd).1, (hUV'.hasTopTriple e hk hd).2]

end RefinedNotions

end
