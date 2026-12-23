/-
Two pure exchanges of the second handlebody in a row, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CountedTriangles
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.MiddleLabels
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureTriples
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatComposites

/-!
# Two exchanges in a row, with signs

Let the second handlebody of a pair be exchanged for another one and this for a third one, such that
the product of the two top generators is the top generator.  Then the morphism of the exchange for
the third one is the composite through the second one for one label of the pair in the middle, and
the composites for all other labels are zero.

## Main results

* `RefinedNotions.exists_pureTurn_comp`: two exchanges in a row.
-/

open CategoryTheory Limits Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso exchangeHom IsExchangeClass turnHom
open BasedSurface RefinedNotions.SignedNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {F : BasedSurface} {P R : BodyPair F} {X : Body F} {E : PointedDiagram} {m : Fin E.k}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **The generators of a pair of handlebodies** are those with its label. -/
theorem gens_pairTuples_eq {κ : H1 F} (hκ : P.label = chernLabel P.lower P.upper κ) {N : ℕ}
    {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j : Fin N} (hij : i ≠ j)
    (hi : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (c i))
    (hj : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (c j)) :
    hc.gens (pairTuples d m P) i j =
      labelGenerators hc.multi m (pullback (d.toHomeomorph : C(E.Surface, F)) κ) i j :=
  congrArg (preimage Subtype.val) (pairTuples_eq hk hd hκ (hc.isDiagramFamily i)
    (hc.isDiagramFamily j) (hc.crosses i j hij) hi hj)

/-- **Admissible families with a product of tops** for four handlebodies. -/
theorem exists_isAdmissibleFamily_of_hasTopTriple {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))]
    {C : Type*} [Category C] {K : CircleMaps f m C} {X Y Z : Body F} (ht : K.HasTopTriple d X Y Z)
    {β : Fin 4 → CircleFamily E} (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) (hX : X.IsReadBy d (β 1))
    (hY : Y.IsReadBy d (β 2)) (hZ : Z.IsReadBy d (β 3)) :
    ∃ (a b b' b'' : CircleFamily E) (S : MarkedSurface E.Surface),
      IsAdmissibleFamily m β ![a, b, b', b''] id ∧ K.TopTriple ![b, b', b''] S := by
  obtain ⟨c, hc, hadm, hX', hY', hZ', S, hS⟩ := ht
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  have hg : IsAdmissibleFamily m β c Fin.succ := ⟨hc, hadm, Fin.forall_fin_succ.2
    ⟨hX.areEquivalentFamilies hX' hd (hβ _).isSmoothEmbedding (hsm _), Fin.forall_fin_two.2
      ⟨hY.areEquivalentFamilies hY' hd (hβ _).isSmoothEmbedding (hsm _),
        hZ.areEquivalentFamilies hZ' hd (hβ _).isSmoothEmbedding (hsm _)⟩⟩⟩
  obtain ⟨a, ha, -⟩ := hg.exists_common hg hk (hβ 0)
  refine ⟨a, c 0, c 1, c 2, S, ?_, ?_⟩
  · have h := ha.comp hk (e := ![3, 0, 1, 2]) (by decide) (by norm_num)
    convert h using 1 <;> funext i <;> fin_cases i <;> rfl
  · convert hS
    exact funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)

/-- **Changes of the vertices** commute with pure exchanges. -/
theorem exists_comp_pureTurn [Fact (1 ≤ (3 : ℝ≥0∞))] {C : Type*} [Category C]
    {T : SurfaceTheory .hat C} (hT : T.HasPureExchanges) :
    ∃ s : ∀ (P : BodyPair F) (v v' : PairVertex d m .hat P),
      (T.on E m 0).complex v ⟶ (T.on E m 0).complex v', (∀ P v v', IsIso (s P v v')) ∧
        ∀ {P Q : BodyPair F} (h : IsPureExchange P Q) (v v' w w'),
          pureTurn hk hd hT h 0 v w ≫ s Q w w' = s P v v' ≫ pureTurn hk hd hT h 0 v' w' := by
  refine ⟨fun P v v' => T.signHom hk hk hd hd (P := .ofBodyPair P) (P' := .ofBodyPair P)
    (isSignClass_zero rfl) (isSignClass_zero rfl) (SignedPair.move_refl _) v v', fun P v v' => ?_,
      fun {P Q} h v v' w w' => ?_⟩
  · exact T.isIso_signHom hk hk hd hd (P := .ofBodyPair P) (P' := .ofBodyPair P) _ _ _ v v'
  · exact pureTurn_comp_signHom hk hk hd hd hT (P := .ofBodyPair P) (P' := .ofBodyPair P)
      (Q := .ofBodyPair Q) (Q' := .ofBodyPair Q) ⟨h, rfl, rfl⟩ ⟨h, rfl, rfl⟩ _ _ v w v' w'

omit hk hd in
/-- Submodules `B`, `B'`, `B''` of which the second one is a sum of parts of the others. -/
theorem inf_le_inf_sup_inf {M : Type*} [AddCommGroup M] {A B B' B'' : Submodule ℤ M}
    (middle : B' ≤ B' ⊓ B ⊔ B' ⊓ B'') (ends : B ⊓ B'' ≤ B') (hs : B ⊓ (A ⊔ B'') ≤ A ⊔ B ⊓ B'') :
    A ⊓ B' ≤ A ⊓ B' ⊓ B ⊔ A ⊓ B' ⊓ B'' := by
  rintro L ⟨hL, hL'⟩
  obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.1 (middle hL')
  obtain ⟨A₁, hA, W, hW, rfl⟩ := Submodule.mem_sup.1 (hs ⟨hU.2, by
    rw [← add_sub_cancel_right U V]
    exact sub_mem (Submodule.mem_sup_left hL) (Submodule.mem_sup_right hV.2)⟩)
  have hW' := ends hW
  have e : A₁ + W + V - A₁ = W + V := by abel
  rw [add_assoc]
  exact Submodule.add_mem_sup ⟨⟨hA, by simpa using sub_mem hU.1 hW'⟩, by
    simpa using sub_mem hU.2 hW.1⟩ ⟨⟨e ▸ sub_mem hL hA, add_mem hW' hV.1⟩, add_mem hW.2 hV.2⟩

variable {g : ℕ} {x y z : Fin g → SimpleClosedCurve (𝓡 2) F}
  (hX : IsDoubleExchangeSystem R.upper P.upper X R.upper x y z) (h : R.lower = P.lower)
  (hs : P.upper.windings ⊓ (P.lower.windings ⊔ R.upper.windings) ≤
    P.lower.windings ⊔ P.upper.windings ⊓ R.upper.windings)
include hX h hs

/-- **Two exchanges in a row**, for four families of circles: they are one exchange for one label in
the middle and zero for all others. -/
theorem exists_turnHom_comp [Fact (1 ≤ (3 : ℝ≥0∞))] {K : CircleTheory .hat m SignedGroup.{0}}
    (hK : K.CountsTriangles) {a b b' b'' : CircleFamily E} (hc : AreFamilies E ![a, b, b', b''])
    (hadm : hc.multi.IsAdmissible) (hj : ∀ i, AreEquivalentFamilies (E.w m)
      ((![bodyCircles d m P.lower, bodyCircles d m P.upper, bodyCircles d m X,
        bodyCircles d m R.upper] : Fin 4 → CircleFamily E) i) ((![a, b, b', b''] : Fin 4 → _) i))
    {Z : MarkedSurface E.Surface} (ht : K.TopTriple ![b, b', b''] Z)
    (h₁ : ∀ Q : MiddlePair P X,
      K.Exchanged (pairTuples d m P) (pairTuples d m Q.1) ![a, b, b'] ![0, 1, 2])
    (h₂ : ∀ Q : MiddlePair P X,
      K.Exchanged (pairTuples d m Q.1) (pairTuples d m R) ![a, b', b''] ![0, 1, 2])
    (h₃ : K.Exchanged (pairTuples d m P) (pairTuples d m R) ![a, b, b''] ![0, 1, 2])
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
    {hb'' : IsDiagramFamily E b''} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {hx'' : CurveFamily.Crosses a b''} (r : CirclePath (pairTuples d m P) ha hb hx Z)
    (q : ∀ Q : MiddlePair P X, CirclePath (pairTuples d m Q.1) ha hb' hx' Z)
    (t : CirclePath (pairTuples d m R) ha hb'' hx'' Z) :
    ∃ Q₀ : MiddlePair P X, K.turnHom (h₁ Q₀) r (q Q₀) ≫ K.turnHom (h₂ Q₀) (q Q₀) t =
        K.turnHom h₃ r t ∧
      ∀ Q, Q ≠ Q₀ → K.turnHom (h₁ Q) r (q Q) ≫ K.turnHom (h₂ Q) (q Q) t = 0 := by
  have := E.isOfType.compactSpace
  have hX' : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a :=
    ⟨g, y, hX.fst.right⟩
  obtain rfl : g = E.d := by
    have := hX.fst.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  have hsm i := (hc.isDiagramFamily i).isSmoothEmbedding
  have r₀ := Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily 0) (hj 0)
  have r₁ := Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 1) (hj 1)
  have r₂ := Body.isReadBy_of_bodyCircles hk hd hX' (hc.isDiagramFamily 2) (hj 2)
  have r₃ := Body.isReadBy_of_bodyCircles hk hd R.exists_upper (hc.isDiagramFamily 3) (hj 3)
  have S := hX.hasDoubleExchangeSpan hd r₃ r₁ r₂ r₃ (hsm 3) (hsm 1) (hsm 2) (hsm 3)
  have hs' : familySpan hc.multi 1 ⊓ (familySpan hc.multi 0 ⊔ familySpan hc.multi 3) ≤
      familySpan hc.multi 0 ⊔ familySpan hc.multi 1 ⊓ familySpan hc.multi 3 := by
    rw [windings_eq_map r₀, windings_eq_map r₁, windings_eq_map r₃, ← Submodule.map_sup,
      ← Submodule.map_inf _ (pullbackEquiv d.toHomeomorph).dualMap.injective,
      ← Submodule.map_inf _ (pullbackEquiv d.toHomeomorph).dualMap.injective,
      ← Submodule.map_sup] at hs
    exact (Submodule.map_le_map_iff_of_injective
      (pullbackEquiv d.toHomeomorph).dualMap.injective _ _).1 hs
  have hspan : familySpan hc.multi 0 ⊓ familySpan hc.multi 2 ≤
      familySpan hc.multi 0 ⊓ familySpan hc.multi 2 ⊓ familySpan hc.multi 1 ⊔
        familySpan hc.multi 0 ⊓ familySpan hc.multi 2 ⊓ familySpan hc.multi 3 :=
    inf_le_inf_sup_inf S.middle S.ends hs'
  obtain ⟨κ, hκ⟩ := P.exists_label
  obtain ⟨κ'', hκ''⟩ := R.exists_label
  let e : C(E.Surface, F) := d.toHomeomorph
  have g₁ : hc.gens (pairTuples d m P) 0 1 = labelGenerators hc.multi m (pullback e κ) 0 1 :=
    gens_pairTuples_eq hk hd hκ hc (i := 0) (j := 1) (by decide) (hj 0) (hj 1)
  have g₃ : hc.gens (pairTuples d m R) 0 3 = labelGenerators hc.multi m (pullback e κ'') 0 3 :=
    gens_pairTuples_eq hk hd hκ'' hc (i := 0) (j := 3) (by decide) (h.symm ▸ hj 0) (hj 3)
  by_cases H : ∀ L ∈ familySpan hc.multi 0 ⊓ familySpan hc.multi 1 ⊓ familySpan hc.multi 3,
    L (pullback e κ) = L (pullback e κ'')
  · obtain ⟨κ', e₁, e₂⟩ := exists_label_between (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3)
      hk m hspan H
    let Q₀ : MiddlePair P X := ⟨⟨P.lower, X, chernLabel P.lower X
      ((pullbackEquiv d.toHomeomorph).symm κ'), P.exists_lower, hX', _, rfl⟩, rfl, rfl⟩
    have g₂ : hc.gens (pairTuples d m Q₀.1) 0 2 = labelGenerators hc.multi m κ' 0 2 :=
      (gens_pairTuples_eq (P := Q₀.1) hk hd rfl hc (i := 0) (j := 2) (by decide) (hj 0)
        (hj 2)).trans
        (congrArg (fun κ => labelGenerators hc.multi m κ 0 2)
          ((pullbackEquiv d.toHomeomorph).apply_symm_apply κ'))
    have HR := isRectangleSetting_labelGenerators (D := hc.multi) (m := m) (i := 0) (j := 1)
      (l := 2) (o := 3) hk hadm (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hspan S.ends e₁ e₂
    rw [← g₁, ← g₂, ← g₃] at HR
    refine ⟨Q₀, hK.comp_eq hc hadm HR (S.middle.trans (sup_le_sup inf_le_right inf_le_right))
      S.snd.pure ht _ _ _ r _ t, fun Q hQ => hK.comp_eq_zero hc hadm
        (fun x hx y hy p hp z hz v hv ψ => ⟨fun ψ' => hQ (Subtype.ext ?_)⟩) _ _ r _ t⟩
    exact eq_of_mem_pairTuples hk (hc.isDiagramFamily 0) (hc.isDiagramFamily 2)
      (hc.crosses 0 2 (by decide)) p.2 r₀ r₂ Q.2.1 Q.2.2 (HR.mem hx hy hz hv ψ ψ') hp
  · push Not at H
    obtain ⟨L, ⟨⟨h₀, hL⟩, hL'⟩, hne⟩ := H
    have key (Q : MiddlePair P X) :
        K.turnHom (h₁ Q) r (q Q) ≫ K.turnHom (h₂ Q) (q Q) t = 0 := by
      refine hK.comp_eq_zero hc hadm (fun x hx y hy p _ z hz v hv ψ => ⟨fun ψ' => hne ?_⟩) _ _ r _ t
      obtain ⟨μ, hμ⟩ := exists_mem_labelGenerators (D := hc.multi) hk m (i := 0) (j := 2)
        (by decide) p
      rw [g₁] at hx
      rw [g₃] at hv
      have h₂ : L ∈ familySpan hc.multi 2 := S.ends ⟨hL, hL'⟩
      exact (apply_eq_of_triClass (D := hc.multi) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
        (by decide) hx hy hμ ψ h₀ hL h₂).trans (apply_eq_of_triClass (D := hc.multi) (i := 0)
          (j := 2) (l := 3) (by decide) (by decide) (by decide) hμ hz hv ψ' h₀ h₂ hL')
    have e₃ : (![a, b, b', b''] : Fin 4 → CircleFamily E) ∘ ![0, 1, 3] = ![a, b, b''] :=
      funext fun i => by fin_cases i <;> rfl
    have hc' : AreFamilies E ![a, b, b''] := e₃ ▸ hc.comp (by decide) (by norm_num)
    refine ⟨⟨⟨P.lower, X, chernLabel P.lower X κ, P.exists_lower, hX', _, rfl⟩, rfl, rfl⟩,
      (key _).trans (hK.turnHom_eq_zero hc' (fun x hx y hy v hv => ⟨fun ψ => hne ?_⟩) h₃ r t).symm,
      fun Q _ => key Q⟩
    rw [gens_pairTuples_eq hk hd hκ hc' (i := 0) (j := 1) (by decide) (hj 0) (hj 1)] at hx
    rw [gens_pairTuples_eq hk hd hκ'' hc' (i := 0) (j := 2) (by decide) (h.symm ▸ hj 0)
      (hj 3)] at hv
    exact apply_eq_of_triClass (D := hc'.multi) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) hx hy hv ψ h₀ hL hL'

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}}
  (hT : T.HasPureExchanges) (hK : (T.on E m 0).CountsTriangles)
  (h₁ : ∀ Q : MiddlePair P X, IsPureExchange P Q.1)
  (h₂ : ∀ Q : MiddlePair P X, IsPureExchange Q.1 R) (h₃ : IsPureExchange P R)
  (ht : (T.on E m 0).HasTopTriple d P.upper X R.upper)
include hK ht

omit h in
/-- **Two exchanges in a row** are one exchange for one label in the middle and zero for all others,
when the product of the top generators is the top generator. -/
theorem exists_pureTurn_comp (v : PairVertex d m .hat P)
    (w : ∀ Q : MiddlePair P X, PairVertex d m .hat Q.1) (u : PairVertex d m .hat R) :
    ∃ Q₀ : MiddlePair P X, pureTurn hk hd hT (h₁ Q₀) 0 v (w Q₀) ≫
        pureTurn hk hd hT (h₂ Q₀) 0 (w Q₀) u = pureTurn hk hd hT h₃ 0 v u ∧
      ∀ Q, Q ≠ Q₀ →
        pureTurn hk hd hT (h₁ Q) 0 v (w Q) ≫ pureTurn hk hd hT (h₂ Q) 0 (w Q) u = 0 := by
  have hX' : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a :=
    ⟨g, y, hX.fst.right⟩
  have h := h₃.lower_eq
  have s₀ := bodyCircles_spec hk hd P.exists_lower
  have s₁ := bodyCircles_spec hk hd P.exists_upper
  have s₂ := bodyCircles_spec hk hd hX'
  have s₃ := bodyCircles_spec hk hd R.exists_upper
  obtain ⟨a, b, b', b'', Z, hg, ht⟩ := exists_isAdmissibleFamily_of_hasTopTriple hk hd ht
    (β := ![bodyCircles d m P.lower, bodyCircles d m P.upper, bodyCircles d m X,
      bodyCircles d m R.upper]) (fun i => by
        fin_cases i
        exacts [s₀.1, s₁.1, s₂.1, s₃.1]) s₁.2 s₂.2 s₃.2
  obtain ⟨hc, hadm, hj⟩ := id hg
  have h₁' : ∀ Q : MiddlePair P X,
      IsAdmissibleFamily m (exchangeSides d m P Q.1) ![a, b, b'] ![0, 1, 2] := fun Q => by
    rw [exchangeSides, Q.2.2]
    exact hg.triple hk (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h₂' : ∀ Q : MiddlePair P X,
      IsAdmissibleFamily m (exchangeSides d m Q.1 R) ![a, b', b''] ![0, 1, 2] := fun Q => by
    rw [exchangeSides, Q.2.1, Q.2.2]
    exact hg.triple hk (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  have h₃' : IsAdmissibleFamily m (exchangeSides d m P R) ![a, b, b''] ![0, 1, 2] :=
    hg.triple hk (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath (pairTuples d m P) (hc.isDiagramFamily 0) (hc.isDiagramFamily 1)
    (hc.crosses 0 1 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath (pairTuples d m R) (hc.isDiagramFamily 0) (hc.isDiagramFamily 3)
    (hc.crosses 0 3 (by decide)) Z) := nonempty_pathDatum _ _
  have q (Q : MiddlePair P X) : CirclePath (pairTuples d m Q.1) (hc.isDiagramFamily 0)
    (hc.isDiagramFamily 2) (hc.crosses 0 2 (by decide)) Z := (nonempty_pathDatum _ _).some
  have hP {P : BodyPair F} := isSidedClass_isPairSetting hk hd (P := P)
  let v₀ : PairVertex d m .hat P := ⟨a, b, _, _, _, hj 0, hj 1,
    hP.pair (isPairSetting_hat hk h₃' (i := 0) (j := 1) (by decide) rfl rfl) (i := 0) (j := 1)
      (by decide) (by simp) (by simp), Z, r⟩
  let u₀ : PairVertex d m .hat R := ⟨a, b'', _, _, _, by rw [h]; exact hj 0, hj 3,
    hP.pair (isPairSetting_hat hk h₃' (i := 0) (j := 2) (by decide)
      (congrArg (bodyCircles d m) h) rfl) (i := 0) (j := 2) (by decide) (by simp) (by simp), Z, t⟩
  let w₀ (Q : MiddlePair P X) : PairVertex d m .hat Q.1 := ⟨a, b', _, _, _,
    by rw [Q.2.1]; exact hj 0, by rw [Q.2.2]; exact hj 2,
    hP.pair (isPairSetting_hat hk (h₁' Q) (i := 0) (j := 2) (by decide)
      (congrArg (bodyCircles d m) Q.2.1) rfl) (i := 0) (j := 2) (by decide) (by simp) (by simp),
        Z, q Q⟩
  have e₁ (Q : MiddlePair P X) : pureTurn hk hd hT (h₁ Q) 0 v₀ (w₀ Q) =
      (T.on E m 0).turnHom _ r (q Q) := pureTurn_eq_turnHom hk hd hT (h₁ Q) 0 (h₁' Q) r (q Q)
  have e₂ (Q : MiddlePair P X) : pureTurn hk hd hT (h₂ Q) 0 (w₀ Q) u₀ =
      (T.on E m 0).turnHom _ (q Q) t := pureTurn_eq_turnHom hk hd hT (h₂ Q) 0 (h₂' Q) (q Q) t
  have e₃ : pureTurn hk hd hT h₃ 0 v₀ u₀ = (T.on E m 0).turnHom _ r t :=
    pureTurn_eq_turnHom hk hd hT h₃ 0 h₃' r t
  obtain ⟨Q₀, H, H'⟩ := exists_turnHom_comp hk hd hX h hs hK hc hadm hj ht
    (fun Q => hT 0 ⟨hk, F, d, P, Q.1, hd, h₁ Q, rfl, rfl, h₁' Q⟩)
    (fun Q => hT 0 ⟨hk, F, d, Q.1, R, hd, h₂ Q, rfl, rfl, h₂' Q⟩)
    (hT 0 ⟨hk, F, d, P, R, hd, h₃, rfl, rfl, h₃'⟩) r q t
  obtain ⟨s, hs, e⟩ := exists_comp_pureTurn hk hd hT
  have key (Q : MiddlePair P X) : (pureTurn hk hd hT (h₁ Q) 0 v (w Q) ≫
      pureTurn hk hd hT (h₂ Q) 0 (w Q) u) ≫ s R u u₀ =
        s P v v₀ ≫ pureTurn hk hd hT (h₁ Q) 0 v₀ (w₀ Q) ≫ pureTurn hk hd hT (h₂ Q) 0 (w₀ Q) u₀ := by
    rw [Category.assoc, e (h₂ Q) (w Q) (w₀ Q), ← Category.assoc, e (h₁ Q) v v₀, Category.assoc]
  have H₀ : pureTurn hk hd hT (h₁ Q₀) 0 v₀ (w₀ Q₀) ≫ pureTurn hk hd hT (h₂ Q₀) 0 (w₀ Q₀) u₀ =
      pureTurn hk hd hT h₃ 0 v₀ u₀ :=
    (congrArg₂ CategoryStruct.comp (e₁ Q₀) (e₂ Q₀)).trans (H.trans e₃.symm)
  have H₁ Q (hQ : Q ≠ Q₀) :
      pureTurn hk hd hT (h₁ Q) 0 v₀ (w₀ Q) ≫ pureTurn hk hd hT (h₂ Q) 0 (w₀ Q) u₀ = 0 :=
    (congrArg₂ CategoryStruct.comp (e₁ Q) (e₂ Q)).trans (H' Q hQ)
  refine ⟨Q₀, (cancel_mono (s R u u₀)).1 ?_, fun Q hQ => (cancel_mono (s R u u₀)).1 ?_⟩
  · rw [key, e h₃ v v₀, H₀]
  · rw [key, H₁ Q hQ, comp_zero, zero_comp]

end RefinedNotions
