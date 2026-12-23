/-
The quantum skein algebra induces Goldman's bracket on the ring of characters.
-/
import Canon.CharacterVariety.GoldmanBracket
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Goldman.Diagram.Commutator
import Canon.Lemmas.Goldman.Diagram.CrossingSum
import Canon.Lemmas.Goldman.Loops.TransversePairs
import Canon.Lemmas.Skein.QuantumReduction

/-!
# Commutators in the skein algebra and Goldman's bracket

For two closed curves that form a diagram the commutator of their lifts in the quantum skein
algebra is `h` times an element that reduces to Goldman's sum over the crossings.  Since that sum
depends only on the free homotopy classes of transversal curves, the bracket induced by the skein
algebra is Goldman's, and it is the only one because trace functions generate the invariant ring.

## Main results

* `Skein.bracket_eq_crossingSum_of_isDiagram`: the induced bracket of the curves of a diagram.
* `CharacterVariety.crossingSum_eq`: Goldman's sum depends only on the classes.
* `CharacterVariety.IsGoldmanBracket.unique`: uniqueness of Goldman's bracket.
* `Skein.exists_quantization_isGoldmanBracket`: the quantization.
-/

open scoped Manifold ContDiff
open Goldman FundamentalGroup PowerSeries

noncomputable section

namespace Goldman.IsDiagram

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- Two curves of a diagram are in general position. -/
theorem meetsInGeneralPosition {c : Fin 2 → C^∞⟮𝓡 1, Circle; J, F⟯}
    (h : IsDiagram J fun i => circleCurve (c i)) : MeetsInGeneralPosition (c 0) (c 1) := by
  refine ⟨h.circleVelocity_ne_zero 0, h.circleVelocity_ne_zero 1, ?_, fun s t e =>
    ⟨h.linearIndependent_circleVelocity e (Or.inl Fin.zero_ne_one), fun s' e' => ?_,
      fun t' e' => ?_⟩⟩
  · refine ((h.mixedPoints.finite_toSet).image fun p : ℝ × ℝ =>
      (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))).subset ?_
    rintro ⟨s, t⟩ hst
    obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul s
    obtain ⟨v, rfl⟩ := Circle.exists_exp_two_pi_mul t
    exact ⟨_, h.fract_mem_mixedPoints hst, Prod.ext
      (exp_two_pi_mul_eq_iff.2 ⟨⌊u⌋, (Int.fract_add_floor u).symm⟩)
      (exp_two_pi_mul_eq_iff.2 ⟨⌊v⌋, (Int.fract_add_floor v).symm⟩)⟩
  · rcases h.eq_or_eq_circle (i := 0) (j := 0) (l := 1) e' (e'.trans e) with h1 | h1 | h1
    · exact h1.2
    · exact absurd h1.1 Fin.zero_ne_one
    · exact absurd h1.1 Fin.zero_ne_one
  · rcases h.eq_or_eq_circle (i := 1) (j := 1) (l := 0) e' (e'.trans e.symm) with h1 | h1 | h1
    · exact h1.2
    · exact absurd h1.1.symm Fin.zero_ne_one
    · exact absurd h1.1.symm Fin.zero_ne_one

end Goldman.IsDiagram

namespace CharacterVariety

variable {Γ : Type*} [Group Γ]

/-- The trace function of an element as an invariant function. -/
def invariantTrace (g : Γ) : invariantRing Γ :=
  ⟨traceFun Matrix.SpecialLinearGroup.coeMonoidHom g, traceFun_mem_invariantRing g⟩

/-- The invariant trace function is a class function. -/
theorem invariantTrace_conj (a g : Γ) : invariantTrace (a * g * a⁻¹) = invariantTrace g :=
  Subtype.ext (traceFun_conj (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a g)

/-- The invariant trace function does not see inversion. -/
theorem invariantTrace_inv (g : Γ) : invariantTrace g⁻¹ = invariantTrace g :=
  Subtype.ext (traceFun_inv _ (fun A => A.det_coe) g)

/-- The trace identity for invariant trace functions. -/
theorem invariantTrace_mul (a b : Γ) :
    invariantTrace a * invariantTrace b = invariantTrace (a * b) + invariantTrace (a * b⁻¹) :=
  Subtype.ext (traceFun_mul_add_traceFun_mul_inv _ (fun A => A.det_coe) a b).symm

/-- Poisson brackets on the invariant ring which agree on trace functions are equal. -/
theorem poisson_ext {P P' : PoissonAlgebra ℂ (invariantRing Γ)}
    (h : ∀ a b : Γ, P.bracket (invariantTrace a) (invariantTrace b) =
      P'.bracket (invariantTrace a) (invariantTrace b)) : P = P' := by
  have hskew : ∀ (Q : PoissonAlgebra ℂ (invariantRing Γ)) (a b : invariantRing Γ),
      Q.bracket a b = -Q.bracket b a := fun Q a b => by
    have := Q.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, Q.bracket_self, zero_add, add_zero] at this
    linear_combination this
  have hone : ∀ (Q : PoissonAlgebra ℂ (invariantRing Γ)) (a : invariantRing Γ),
      Q.bracket a 1 = 0 := fun Q a => by simpa using Q.leibniz a 1 1
  have hgen : ∀ a : invariantRing Γ, (∀ g, P.bracket a (invariantTrace g) =
      P'.bracket a (invariantTrace g)) → P.bracket a = P'.bracket a := by
    intro a ha
    refine LinearMap.ext fun ⟨f, hf⟩ => ?_
    have hf' : f ∈ traceAlgebra (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ :=
      (traceAlgebra_eq_invariantRing (G := Γ)).symm ▸ hf
    induction hf' using Algebra.adjoin_induction with
    | mem f hm =>
      obtain ⟨g, rfl⟩ := hm
      exact ha g
    | algebraMap r =>
      have e : (⟨algebraMap ℂ _ r, (invariantRing Γ).algebraMap_mem r⟩ : invariantRing Γ) =
          r • 1 := Subtype.ext (Algebra.algebraMap_eq_smul_one r)
      exact (congrArg (P.bracket a) e).trans (((map_smul _ _ _).trans
        ((congrArg (r • ·) ((hone P a).trans (hone P' a).symm)).trans (map_smul _ _ _).symm)).trans
          (congrArg (P'.bracket a) e).symm)
    | add f f' hm hm' h1 h2 =>
      have e := traceAlgebra_eq_invariantRing (G := Γ)
      exact (map_add (P.bracket a) ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).trans
        ((congrArg₂ (· + ·) (h1 _) (h2 _)).trans
          (map_add (P'.bracket a) ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).symm)
    | mul f f' hm hm' h1 h2 =>
      have e := traceAlgebra_eq_invariantRing (G := Γ)
      refine (P.leibniz a ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).trans ?_
      rw [h1, h2]
      exact (P'.leibniz a _ _).symm
  have hall : P.bracket = P'.bracket := LinearMap.ext fun a => hgen a fun g => by
    rw [hskew P, hskew P', hgen (invariantTrace g) (h g)]
  cases P
  cases P'
  cases hall
  rfl

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  [PathConnectedSpace F]

/-- Goldman's sum over the crossings of two transversal closed curves, the second one immersed,
depends only on their free homotopy classes. -/
theorem crossingSum_eq (o : Manifold.Orientation J F) {x : F}
    {α β α' β' : C^∞⟮𝓡 1, Circle; J, F⟯} (hβ : ∀ z, circleVelocity β z ≠ 0)
    (hβ' : ∀ z, circleVelocity β' z ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t])
    (h' : ∀ s t, α' s = β' t → LinearIndependent ℝ ![circleVelocity α' s, circleVelocity β' t])
    (ha : curveClass α = curveClass α') (hb : curveClass β = curveClass β')
    (hfin : {st : Circle × Circle | α st.1 = β st.2}.Finite)
    (hfin' : {st : Circle × Circle | α' st.1 = β' st.2}.Finite)
    (g : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x)
    (hg : ∀ st, RepresentsLoop (g st) (productLoop α β st.1.1 st.1.2 st.2))
    (g' : {st : Circle × Circle // α' st.1 = β' st.2} → FundamentalGroup F x)
    (hg' : ∀ st, RepresentsLoop (g' st) (productLoop α' β' st.1.1 st.1.2 st.2))
    (K : invariantRing (FundamentalGroup F x)) :
    ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : invariantRing (FundamentalGroup F x)) *
        (invariantTrace (g st) - K) =
      ∑ᶠ st, (intersectionSign o α' β' st.1.1 st.1.2 : invariantRing (FundamentalGroup F x)) *
        (invariantTrace (g' st) - K) := by
  classical
  have hex : ∀ q : FreeLoopClass F, ∃ γ : FundamentalGroup F x,
      ∀ c, FreeLoopClass.mk c = q → RepresentsLoop γ c := by
    intro q
    induction q using Quotient.inductionOn with | h c =>
    obtain ⟨γ, hγ⟩ := exists_representsLoop x c
    exact ⟨γ, fun c' hc' => hγ.of_homotopic (Quotient.exact hc').symm⟩
  choose rep hrep using hex
  let L : (FreeLoopClass F →₀ ℤ) →+ invariantRing (FundamentalGroup F x) :=
    Finsupp.liftAddHom fun q => zmultiplesHom _ (invariantTrace (rep q) - K)
  have key : ∀ {α β : C^∞⟮𝓡 1, Circle; J, F⟯}, {st : Circle × Circle | α st.1 = β st.2}.Finite →
      ∀ g : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x,
      (∀ st, RepresentsLoop (g st) (productLoop α β st.1.1 st.1.2 st.2)) →
      ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : invariantRing (FundamentalGroup F x)) *
        (invariantTrace (g st) - K) = L (loopBracket o α β) := by
    intro α β hf g hg
    have : Finite {st : Circle × Circle // α st.1 = β st.2} := hf.to_subtype
    rw [loopBracket, L.map_finsum (Set.toFinite _)]
    refine finsum_congr fun st => ?_
    obtain ⟨a, ha⟩ := isConj_iff.1 ((hrep _ _ rfl).isConj (hg st))
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, zsmul_eq_mul, ← ha,
      invariantTrace_conj]
  rw [key hfin g hg, key hfin' g' hg', loopBracket_eq_of_transverse o hβ hβ' h h' ha hb]

omit [T2Space F] [PathConnectedSpace F] in
/-- An invariant function with the values of a trace function is that trace function. -/
theorem eq_invariantTrace {x : F} {γ : FundamentalGroup F x}
    {a : invariantRing (FundamentalGroup F x)}
    (ha : ∀ ρ, a.1 ρ = traceFun Matrix.SpecialLinearGroup.coeMonoidHom γ ρ) :
    a = invariantTrace γ :=
  Subtype.ext (funext ha)

/-- **The Goldman bracket is unique.**  Any two classes have representatives in general position,
and trace functions generate the invariant ring. -/
theorem IsGoldmanBracket.unique {o : Manifold.Orientation J F} {x : F} {c₀ : ℂ}
    {P P' : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))}
    (hP : IsGoldmanBracket o x c₀ P) (hP' : IsGoldmanBracket o x c₀ P') : P = P' := by
  refine poisson_ext fun a b => ?_
  have hloop : ∀ a : FundamentalGroup F x, ∃ c : C(Circle, F), RepresentsLoop a c := by
    intro a
    induction a using Quotient.inductionOn with | h p =>
    exact ⟨circleMapOfLoop p, representsLoop_fromPath p _ (circleMapOfLoop_exp p)⟩
  obtain ⟨ca, hca⟩ := hloop a
  obtain ⟨cb, hcb⟩ := hloop b
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![FreeLoopClass.mk ca, FreeLoopClass.mk cb]
  have h0 : RepresentsLoop a ⟨c 0, (c 0).contMDiff.continuous⟩ :=
    hca.of_homotopic (Quotient.exact (hcls 0)).symm
  have h1 : RepresentsLoop b ⟨c 1, (c 1).contMDiff.continuous⟩ :=
    hcb.of_homotopic (Quotient.exact (hcls 1)).symm
  choose g hg using fun st : {st : Circle × Circle // c 0 st.1 = c 1 st.2} =>
    exists_representsLoop x (productLoop (c 0) (c 1) st.1.1 st.1.2 st.2)
  have hpos := hc.meetsInGeneralPosition
  refine Subtype.ext (funext fun ρ => ?_)
  exact (hP _ _ hpos a b h0 h1 g hg _ _ (fun _ => rfl) (fun _ => rfl) ρ).trans
    (hP' _ _ hpos a b h0 h1 g hg _ _ (fun _ => rfl) (fun _ => rfl) ρ).symm

end CharacterVariety

namespace Skein

open CharacterVariety

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  [PathConnectedSpace F] (o : Manifold.Orientation J F) (x : F)

/-- **The induced bracket of the curves of a diagram.**  A bracket induced by the commutators of
the quantum skein algebra, through a reduction sending a link to the product of minus the trace
functions of its components, takes on the traces of two curves of a diagram Goldman's sum. -/
theorem bracket_eq_crossingSum_of_isDiagram
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x)))
    (π : SkeinAlgebra o ℂ⟦X⟧ quantumParameter →+* invariantRing (FundamentalGroup F x))
    (halg : ∀ f, π (algebraMap ℂ⟦X⟧ _ f) = algebraMap ℂ _ (constantCoeff f))
    (hP : ∀ a b c, a * b - b * a = (X : ℂ⟦X⟧) • c → P.bracket (π a) (π b) = π c)
    (hval : ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L) =
            ∏ i, -invariantTrace (γ i))
    {c : Fin 2 → C^∞⟮𝓡 1, Circle; J, F⟯} (h : IsDiagram J fun i => circleCurve (c i))
    {γα γβ : FundamentalGroup F x} (hα : RepresentsLoop γα ⟨c 0, (c 0).contMDiff.continuous⟩)
    (hβ : RepresentsLoop γβ ⟨c 1, (c 1).contMDiff.continuous⟩)
    (g : {st : Circle × Circle // c 0 st.1 = c 1 st.2} → FundamentalGroup F x)
    (hg : ∀ st, RepresentsLoop (g st) (productLoop (c 0) (c 1) st.1.1 st.1.2 st.2)) :
    P.bracket (invariantTrace γα) (invariantTrace γβ) =
      ∑ᶠ st, (intersectionSign o (c 0) (c 1) st.1.1 st.1.2 :
          invariantRing (FundamentalGroup F x)) *
        (invariantTrace (g st) -
          (1 / 2 : ℂ) • (invariantTrace γα * invariantTrace γβ)) := by
  obtain ⟨K, κ, hK, hκ, hcomm⟩ := h.exists_commutator o invariantTrace_conj invariantTrace_inv
    (fun L => π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L)) hval
  obtain ⟨Q, hQ, hQv⟩ := hcomm ℂ⟦X⟧ quantumParameter
  obtain ⟨d, hd, hd0⟩ := exists_quantumParameter_sub_inv
  rw [hd, mul_smul] at hQ
  have hπ : ∀ i, π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter (K i)) =
      -invariantTrace (![γα, γβ] i) := by
    intro i
    refine (hval 1 (K i) _ (hK i) (fun _ => ![γα, γβ] i) fun _ => ?_).trans (Fin.prod_univ_one _)
    have e : ContinuousMap.fst.comp (κ i) = ⟨c i, (c i).contMDiff.continuous⟩ :=
      ContinuousMap.ext (hκ i)
    rw [e]
    fin_cases i
    · exact hα
    · exact hβ
  have hb := hP _ _ _ hQ
  rw [hπ, hπ] at hb
  simp only [map_neg, LinearMap.neg_apply, neg_neg, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hb
  rw [hb, Algebra.smul_def, map_mul, halg, hd0, ← Algebra.smul_def, map_list_sum, List.map_map]
  have hfun : (⇑π ∘ fun q : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) ×
      FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
        SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter q.1 -
          SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter q.2) =
      fun q => π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter q.1) -
        π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter q.2) :=
    funext fun q => map_sub π _ _
  rw [hfun, hQv, h.sum_crossValue o invariantTrace_conj invariantTrace_mul hα hβ g hg,
    smul_neg, neg_smul, neg_neg, smul_finsum]
  refine finsum_congr fun st => ?_
  rw [← mul_smul_comm, smul_sub]
  congr 2
  rw [two_mul, smul_add, ← add_smul]
  norm_num

variable {o x}

/-- **The skein algebra quantizes Goldman's bracket.**  The completed quantum skein algebra of a
compact connected surface quantizes Goldman's bracket, and a link reduces to the product of minus
the trace functions of its components. -/
theorem exists_quantization_isGoldmanBracket {F : Type*} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
    (o : Manifold.Orientation J F) (x : F) :
    ∃ (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x)))
      (Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ
        (SkeinModule (thickenedOrientation o) ℂ⟦X⟧ quantumParameter))),
      IsGoldmanBracket o x 1 P ∧
      ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          Q.reduction (Hadic.toCompletion ℂ _
            (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L)) =
            ∏ i, -invariantTrace (γ i) := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨P, Q, π, hQ, halg, hP, hval⟩ := exists_quantization_completion o x
  have hval' : ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (c : Fin k → C(Circle, F × ℝ)), L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
      (∀ i, RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
      π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L) =
        ∏ i, -invariantTrace (γ i) := fun k L c hc γ hγ => Subtype.ext <| by
    rw [hval k L c hc γ hγ, SubmonoidClass.coe_finsetProd]
    simp [Finset.prod_neg, invariantTrace]
  refine ⟨P, Q, fun α β hαβ γα γβ hα hβ g hg a b ha hb ρ => ?_,
    fun k L c hc γ hγ => (hQ _).trans (hval' k L c hc γ hγ)⟩
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o
    ![Goldman.curveClass α, Goldman.curveClass β]
  have h0 : RepresentsLoop γα ⟨c 0, (c 0).contMDiff.continuous⟩ :=
    hα.of_homotopic (Quotient.exact (hcls 0)).symm
  have h1 : RepresentsLoop γβ ⟨c 1, (c 1).contMDiff.continuous⟩ :=
    hβ.of_homotopic (Quotient.exact (hcls 1)).symm
  choose g' hg' using fun st : {st : Circle × Circle // c 0 st.1 = c 1 st.2} =>
    exists_representsLoop x (productLoop (c 0) (c 1) st.1.1 st.1.2 st.2)
  have hpos := hc.meetsInGeneralPosition
  rw [eq_invariantTrace ha, eq_invariantTrace hb,
    bracket_eq_crossingSum_of_isDiagram o x P π halg hP hval' hc h0 h1 g' hg',
    crossingSum_eq o hpos.2.1 hαβ.2.1 (fun s t e => (hpos.2.2.2 s t e).1)
      (fun s t e => (hαβ.2.2.2 s t e).1) (hcls 0) (hcls 1) hpos.2.2.1 hαβ.2.2.1 g' hg' g hg]
  have : Finite {st : Circle × Circle // α st.1 = β st.2} := hαβ.2.2.1.to_subtype
  let ev : invariantRing (FundamentalGroup F x) →+ ℂ :=
    { toFun := fun f => f.1 ρ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [inv_one, one_mul]
  refine (ev.map_finsum (Set.toFinite _)).trans (finsum_congr fun st => ?_)
  simp [ev, invariantTrace]

end Skein
