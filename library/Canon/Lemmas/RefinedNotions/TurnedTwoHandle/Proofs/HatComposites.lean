/-
Two exchanges of the second handlebody in a row, in the hat flavour.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatSurgeries
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatTriples
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums

/-!
# Two exchanges in a row, over all labels

Let the second handlebody of a pair be exchanged for another one and this for a third one, such that
the product of the two top generators is a top generator. Then the morphism of the exchange of the
first handlebody for the third one is the sum of the composites through the second one, over all
labels that this has with the first handlebody.

## Main results

* `RefinedNotions.sum_hom_comp`: the classes of the triangle maps.
* `RefinedNotions.exists_sum_hatHom_comp`: the morphisms of exchanges.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.Isotopy
open FloerAnalysis.FlavourLevels (IsSummable isClassClosed_univ levelMap_apply
  levelMap_single_apply)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

section Levels

variable {R : Type*} [CommRing R] {G G' G'' ι : Type*}

/-- The composite of two maps of chains at the level zero. -/
theorem levelMap_levelMap_hat [Fintype G'] [Finite G''] (c : G → G' → ℤ → R) (d : G' → G'' → ℤ → R)
    (x : G) (i : Flavour.hat.levels) (r : R) (z : G'') (k : Flavour.hat.levels) :
    levelMap d Flavour.hat.levels (levelMap c Flavour.hat.levels (.single (x, i) r)) (z, k) =
      ∑ y, r * c x y 0 * d y z 0 := by
  have hs : ∀ x : Flavour.hat.levels, x = ⟨0, rfl⟩ := fun x => Subtype.ext x.2
  have : Unique Flavour.hat.levels := ⟨⟨⟨0, rfl⟩⟩, hs⟩
  have hc : IsSummable c Flavour.hat.levels :=
    fun _ _ _ _ => (finite_singleton (0 : ℤ)).subset fun _ hk => hk.1
  have hd : IsSummable d Flavour.hat.levels :=
    fun _ _ _ _ => (finite_singleton (0 : ℤ)).subset fun _ hk => hk.1
  rw [levelMap_apply hd, Finsupp.sum_fintype _ _ fun _ => zero_mul _, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_unique, levelMap_single_apply hc, hs i, hs k, hs default]
  rfl

variable [Finite G'] [Finite G''] [Fintype ι] {A : ι → Type*} {e : ∀ q, A q → G'}

/-- **Composites through the parts of a partition** add up to the composite. -/
theorem sum_levelMap_comp (he : Bijective fun p : Σ q, A q => e p.1 p.2) (c : G → G' → ℤ → R)
    (d : G' → G'' → ℤ → R) :
    ∑ q, levelMap (fun y z => d (e q y) z) Flavour.hat.levels ∘ₗ
        levelMap (fun x y => c x (e q y)) Flavour.hat.levels =
      levelMap d Flavour.hat.levels ∘ₗ levelMap c Flavour.hat.levels := by
  have := fun q => Finite.of_injective (e q) fun y y' h =>
    eq_of_heq (Sigma.mk.inj (he.injective (a₁ := ⟨q, y⟩) (a₂ := ⟨q, y'⟩) h)).2
  have := fun q => Fintype.ofFinite (A q)
  have := Fintype.ofFinite G'
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun z => ?_
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp only [LinearMap.comp_apply]
  refine (Finset.sum_congr rfl fun q _ => levelMap_levelMap_hat _ _ p.1 p.2 r z.1 z.2).trans ?_
  refine Eq.trans ?_ (levelMap_levelMap_hat c d p.1 p.2 r z.1 z.2).symm
  rw [← Fintype.sum_sigma', ← Fintype.sum_bijective _ he _ _ fun _ => rfl]

end Levels

/-- The morphism of a finite sum. -/
theorem sum_homMk {R : Type*} [CommRing R] {C C' : VariableComplex R} {ι : Type*} (s : Finset ι)
    {φ : ι → C.carrier →ₗ[R] C'.carrier} (h : ∀ i, IsEquivariantChainMap C.variableMap
      C.differential C'.variableMap C'.differential (φ i)) :
    ∃ h', ∑ i ∈ s, VariableComplex.homMk (φ i) (h i) =
      VariableComplex.homMk (∑ i ∈ s, φ i) h' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.zero, rfl⟩
  | insert i s hi ih =>
    obtain ⟨h', e⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, e, ← homMk_add]
    exact ⟨_, rfl⟩

section Classes

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}
  {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} {hk : D.k = 1}
  {ι : Type*} [Fintype ι] {S₁ : Set (D.Generator i j)} {T : ι → Set (D.Generator i l)}
  {S₃ : Set (D.Generator i o)}

/-- Triangle maps through a partition of the generators in the middle. -/
theorem exists_isUpperMap_sum {Δ : MultiAnalyticData D} {P R V Q Q' : D.PathOn} {θ θ'}
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i o))
    (hT : Pairwise (Disjoint on T)) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ)
    (hQ' : Δ.IsRegularPath 3 l o hlo Q')
    (hθ' : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) Q' θ') :
    ∃ (ψ : (S₁ × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (↥(⋃ q, T q) × Flavour.hat.levels →₀ ZMod 2))
      (ψ' : (↥(⋃ q, T q) × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (S₃ × Flavour.hat.levels →₀ ZMod 2))
      (φ : ∀ q, (S₁ × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (T q × Flavour.hat.levels →₀ ZMod 2))
      (φ' : ∀ q, (T q × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (S₃ × Flavour.hat.levels →₀ ZMod 2)),
      IsUpperMap Δ m .hat hjl P R ψ ∧ IsUpperMap Δ m .hat hlo R V ψ' ∧
        (∀ q, IsUpperMap Δ m .hat hjl P R (φ q)) ∧ (∀ q, IsUpperMap Δ m .hat hlo R V (φ' q)) ∧
          ∑ q, φ' q ∘ₗ φ q = ψ' ∘ₗ ψ := by
  obtain ⟨_, Q, θ, c, hQ, hθ, hc, -⟩ :=
    exists_isUpperMap_of_isTopGenerator (f := .hat) S₁ (⋃ q, T q) hP hQ hR hθ
  obtain ⟨_, Q', θ', c', hQ', hθ', hc', -⟩ :=
    exists_isUpperMap_of_isTopGenerator (f := .hat) (⋃ q, T q) S₃ hR hQ' hV hθ'
  let a (x : S₁) (v : D.Generator i l) : ℤ → ZMod 2 := cornerSum (fun (x : S₁)
    (y : torsionGenerators D m j l) (v : D.Generator i l) => c x y v) (torsionPart m θ) x v
  let a' (x : D.Generator i l) (v : S₃) : ℤ → ZMod 2 := cornerSum (fun (x : D.Generator i l)
    (y : torsionGenerators D m l o) (v : S₃) => c' x y v) (torsionPart m θ') x v
  refine ⟨levelMap (fun x (v : ↥(⋃ q, T q)) => a x v) _,
    levelMap (fun (x : ↥(⋃ q, T q)) v => a' x v) _, fun q => levelMap (fun x (v : T q) => a x v) _,
    fun q => levelMap (fun (x : T q) v => a' x v) _, ⟨Q, θ, c, hQ, hθ, hc, rfl⟩,
    ⟨Q', θ', c', hQ', hθ', hc', rfl⟩, fun q => ⟨Q, θ, c, hQ, hθ, fun b => ?_, rfl⟩,
    fun q => ⟨Q', θ', c', hQ', hθ', fun b => ?_, rfl⟩, ?_⟩
  · exact (hc b).imp fun K h =>
      ⟨h.1, fun x hx y hy v hv => h.2 x hx y hy v (mem_iUnion_of_mem q hv)⟩
  · exact (hc' b).imp fun K h => ⟨h.1, fun x hx => h.2 x (mem_iUnion_of_mem q hx)⟩
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o hio).finite_generator
  refine sum_levelMap_comp (e := fun q (x : T q) => (⟨x, mem_iUnion_of_mem q x.2⟩ : ⋃ q, T q))
    ⟨?_, ?_⟩ (fun x v => a x v) fun x v => a' x v
  · rintro ⟨q, x, hx⟩ ⟨q', x', hx'⟩ h
    obtain rfl : x = x' := congrArg Subtype.val h
    obtain rfl : q = q' := by_contra fun h => disjoint_left.1 (hT h) hx hx'
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    exact ⟨⟨q, x, hq⟩, rfl⟩

/-- **The classes of triangle maps** that compose over a partition. -/
theorem sum_hom_comp {Z : MarkedSurface D.Surface} {Δ : MultiAnalyticData D}
    (H : HaveComposites hij hil hio hjl hlo hjo m .hat S₁ (⋃ q, T q) S₃ Z Δ)
    (hT : Pairwise (Disjoint on T)) {hS : IsDiscSetting (D.pair i j hij) .hat S₁}
    {hS' : ∀ q, IsDiscSetting (D.pair i l hil) .hat (T q)}
    {hS'' : IsDiscSetting (D.pair i o hio) .hat S₃} {g : ∀ q, PathMaps hij hil m .hat S₁ (T q)}
    {g' : ∀ q, PathMaps hil hio m .hat (T q) S₃} {g'' : PathMaps hij hio m .hat S₁ S₃}
    (hg : ∀ q, IsRuleHom m (IsTurnRule hjl m .hat S₁ (T q)) hk hS (hS' q) (g q))
    (hg' : ∀ q, IsRuleHom m (IsTurnRule hlo m .hat (T q) S₃) hk (hS' q) hS'' (g' q))
    (hg'' : IsRuleHom m (IsTurnRule hjo m .hat S₁ S₃) hk hS hS'' g'')
    (hunit : HasTopImage (markedMultiData Z Δ) m hjl hlo hjo)
    (r : PathDatum (D := D.pair i j hij) S₁ Z) (q : ∀ p, PathDatum (D := D.pair i l hil) (T p) Z)
    (t : PathDatum (D := D.pair i o hio) S₃ Z) :
    ∑ p, g p Z r (q p) ≫ g' p Z (q p) t = g'' Z r t := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨Q, Q'', θ, θ'', -, hQ, hQ'', hθ, hθ'', ⟨Q', θ', -, hQ', hθ', -⟩, -⟩ := id hunit
  have hT' : Pairwise (Disjoint on fun p => markedPoint D Z i l '' T p) := fun p p' h =>
    (disjoint_image_iff (markedPoint D Z i l).injective).2 (hT h)
  obtain ⟨ψ, ψ', φ, φ', hψ, hψ', hφ, hφ', hsum⟩ := exists_isUpperMap_sum
    (D := markedMulti D Z) (m := m) (Δ := markedMultiData Z Δ) (markedPoint D Z i j '' S₁)
    (markedPoint D Z i o '' S₃) hT' hP hR hV hQ hθ hQ' hθ'
  obtain ⟨φ₃, h₃, ⟨ψ₃, hψ₃, hφ₃⟩, e₃⟩ := hg''.exists_eq hQ'' hθ'' hP hV
  choose φ₁ hφ₁ using fun p => exists_isReadOn (φ p)
  choose φ₂ hφ₂ using fun p => exists_isReadOn (φ' p)
  choose h₁ e₁ using fun p => (hg p).eq_homMk (r := ⟨_, lowPathOf S₁ hP⟩)
    (q := ⟨_, lowPathOf (T p) hR⟩) (lowPathOf S₁ hP).2.1 (lowPathOf (T p) hR).2.1
    ⟨φ p, hφ p, hφ₁ p⟩
  choose h₂ e₂ using fun p => (hg' p).eq_homMk (r := ⟨_, lowPathOf (T p) hR⟩)
    (q := ⟨_, lowPathOf S₃ hV⟩) (lowPathOf (T p) hR).2.1 (lowPathOf S₃ hV).2.1
    ⟨φ' p, hφ' p, hφ₂ p⟩
  rw [HaveComposites, image_iUnion] at H
  obtain ⟨h, e⟩ := sum_homMk Finset.univ fun p => (h₂ p).comp (h₁ p)
  refine (Finset.sum_congr rfl fun p _ => ((hg p).conj_comp_eq (hg' p) r ⟨_, lowPathOf S₁ hP⟩ (q p)
    ⟨_, lowPathOf (T p) hR⟩ t ⟨_, lowPathOf S₃ hV⟩).symm).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← hg''.conj_eq r ⟨_, lowPathOf S₁ hP⟩ t ⟨_, lowPathOf S₃ hV⟩, e₃]
  congr 2
  refine (Finset.sum_congr rfl fun p _ => by rw [e₁, e₂, VariableComplex.homMk_comp]).trans
    (e.trans ((VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hio ?_
      hφ₃ (H hP hR hV hψ hψ' hψ₃))))
  rw [FurtherProofs.FloerNaturality.IsReadOn, ← hsum]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ => LinearMap.congr_fun (comp_comp_eq (hφ₁ p) (hφ₂ p)) v

end Classes

section Families

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k} {ι : Type*} [Fintype ι]
  {S S'' : TupleSystem E} {S' : ι → TupleSystem E} {a b b' b'' : CircleFamily E}

/-- Triangle maps of exchanges in a row, over systems of pairs of circles in the middle. -/
theorem sum_turnHom_comp_of_haveComposites (hk : E.k = 1) (hc : AreFamilies E ![a, b, b', b''])
    (h₁ : ∀ p, IsExchanged m .hat S (S' p) ![a, b, b'] ![0, 1, 2])
    (h₂ : ∀ p, IsExchanged m .hat (S' p) S'' ![a, b', b''] ![0, 1, 2])
    (h₃ : IsExchanged m .hat S S'' ![a, b, b''] ![0, 1, 2]) {Z : MarkedSurface E.Surface}
    {Δ : MultiAnalyticData hc.multi}
    (H : HaveComposites (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) m .hat (hc.gens S 0 1)
      (⋃ p, hc.gens (S' p) 0 2) (hc.gens S'' 0 3) Z Δ)
    (hT : Pairwise (Disjoint on fun p => hc.gens (S' p) 0 2))
    (hunit : HasTopImage (markedMultiData Z Δ) m (show (1 : Fin 4) ≠ 2 by decide)
      (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide))
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
    {hb'' : IsDiagramFamily E b''} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {hx'' : CurveFamily.Crosses a b''} (r : CirclePath S ha hb hx Z)
    (q : ∀ p, CirclePath (S' p) ha hb' hx' Z) (t : CirclePath S'' ha hb'' hx'' Z) :
    ∑ p, turnHom (h₁ p) r (q p) ≫ turnHom (h₂ p) (q p) t = turnHom h₃ r t :=
  sum_hom_comp (i := 0) (j := 1) (l := 2) (o := 3) (hij := by decide) (hil := by decide)
    (hio := by decide) (hk := hk) H hT
    (hS := h₃.isDiscSetting_fst (i := 0) (j := 1) (hc := h₃.choose) (hij := by decide) rfl rfl)
    (hS' := fun p => (h₁ p).isDiscSetting_snd (i := 0) (j := 2) (hc := (h₁ p).choose)
      (hij := by decide) rfl rfl)
    (hS'' := h₃.isDiscSetting_snd (i := 0) (j := 2) (hc := h₃.choose) (hij := by decide) rfl rfl)
    (g := fun p => turnMaps (h₁ p)) (g' := fun p => turnMaps (h₂ p)) (g'' := turnMaps h₃)
    (fun p => isRuleHom_turnMaps hc (i := 0) (j := 1) (l := 2) (h₁ p))
    (fun p => isRuleHom_turnMaps hc (i := 0) (j := 2) (l := 3) (h₂ p))
    (isRuleHom_turnMaps hc (i := 0) (j := 1) (l := 3) h₃) hunit r q t

end Families

open BasedSurface

variable {F : BasedSurface} {P R : BodyPair F} {X : Body F}

/-- The pairs of the first handlebody of `P` with the handlebody `X`, one for each label. -/
abbrev MiddlePair (P : BodyPair F) (X : Body F) : Type :=
  {Q : BodyPair F // Q.lower = P.lower ∧ Q.upper = X}

variable {g : ℕ} {x y z : Fin g → SimpleClosedCurve (𝓡 2) F}
  (hX : IsDoubleExchangeSystem R.upper P.upper X R.upper x y z)
include hX

/-- The first of two exchanges in a row. -/
theorem MiddlePair.fst (Q : MiddlePair P X) : IsUpperExchange P Q.1 :=
  ⟨Q.2.1, g, x, y, by rw [Q.2.2]; exact hX.fst.mono le_top⟩

/-- The second of two exchanges in a row. -/
theorem MiddlePair.snd (Q : MiddlePair P X) (h : R.lower = P.lower) : IsUpperExchange Q.1 R :=
  ⟨h.trans Q.2.1.symm, g, y, z, by rw [Q.2.2]; exact hX.snd.mono le_top⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (h : R.lower = P.lower)

include hk hd h in
/-- Two exchanges in a row, for four families of circles. -/
theorem sum_turnHom_comp {a b b' b'' : CircleFamily E} (hg : IsAdmissibleFamily m
      ![bodyCircles d m P.lower, bodyCircles d m P.upper, bodyCircles d m X,
        bodyCircles d m R.upper] ![a, b, b', b''] id) {Z : MarkedSurface E.Surface}
    (hZ : ∀ Δ : MultiAnalyticData hg.choose.multi, HasTopImage (markedMultiData Z Δ) m
      (show (1 : Fin 4) ≠ 2 by decide) (show (2 : Fin 4) ≠ 3 by decide)
        (show (1 : Fin 4) ≠ 3 by decide)) {s : Finset (MiddlePair P X)}
    (hs : ∀ p : hg.choose.multi.Generator 0 2, ∃ Q ∈ s, p.1 ∈ pairTuples d m Q.1 a b')
    (h₁ : ∀ Q : MiddlePair P X, IsExchanged m .hat (pairTuples d m P) (pairTuples d m Q.1)
      ![a, b, b'] ![0, 1, 2])
    (h₂ : ∀ Q : MiddlePair P X, IsExchanged m .hat (pairTuples d m Q.1) (pairTuples d m R)
      ![a, b', b''] ![0, 1, 2])
    (h₃ : IsExchanged m .hat (pairTuples d m P) (pairTuples d m R) ![a, b, b''] ![0, 1, 2])
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
    {hb'' : IsDiagramFamily E b''} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {hx'' : CurveFamily.Crosses a b''} (r : CirclePath (pairTuples d m P) ha hb hx Z)
    (q : ∀ Q : MiddlePair P X, CirclePath (pairTuples d m Q.1) ha hb' hx' Z)
    (t : CirclePath (pairTuples d m R) ha hb'' hx'' Z) :
    ∑ Q ∈ s, turnHom (h₁ Q) r (q Q) ≫ turnHom (h₂ Q) (q Q) t = turnHom h₃ r t := by
  have hX' : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a :=
    ⟨g, y, hX.fst.right⟩
  obtain ⟨hc, hadm, hj⟩ := id hg
  obtain ⟨Δ⟩ := hc.multi.nonempty_multiAnalyticData
  have hr := Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily 0) (hj 0)
  have hr₁ := Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 1) (hj 1)
  have hr₂ := Body.isReadBy_of_bodyCircles hk hd hX' (hc.isDiagramFamily 2) (hj 2)
  have hr₃ := Body.isReadBy_of_bodyCircles hk hd R.exists_upper (hc.isDiagramFamily 3) (hj 3)
  let T : s → Set (hc.multi.Generator 0 2) := fun Q => hc.gens (pairTuples d m Q.1.1) 0 2
  have hT : Pairwise (Disjoint on T) := fun Q Q' hne => disjoint_left.2 fun p hp hp' =>
    hne (Subtype.ext (Subtype.ext (eq_of_mem_pairTuples hk (hc.isDiagramFamily 0)
      (hc.isDiagramFamily 2) (hc.crosses 0 2 (by decide)) p.2 (by rw [Q'.1.2.1]; exact hr)
        (by rw [Q'.1.2.2]; exact hr₂) (Q.1.2.1.trans Q'.1.2.1.symm) (Q.1.2.2.trans Q'.1.2.2.symm)
          hp' hp)))
  have hU : ⋃ Q, T Q = univ := eq_univ_of_forall fun p =>
    let ⟨Q, hQ, hp⟩ := hs p
    mem_iUnion.2 ⟨⟨Q, hQ⟩, hp⟩
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings (d := d) P hk
  obtain ⟨χ', hχ'⟩ := nonempty_pairPairings (d := d) R hk
  have H : HaveComposites (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) m .hat
      (hc.gens (pairTuples d m P) 0 1) (⋃ Q, T Q) (hc.gens (pairTuples d m R) 0 3) Z Δ := by
    rw [hU]
    exact haveComposites_of_isDoubleExchangeSystem (by simp [Flavour.hat]) hk hadm hd hX hr₁ hr₂ hr₃
      ((isPairedSystem_pairTuples hk hd hχ).closed hc (by decide) (hj 0) (hj 1))
      (isClassClosed_univ _)
      ((isPairedSystem_pairTuples hk hd hχ').closed hc (by decide) (by rw [h]; exact hj 0) (hj 3))
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (hZ Δ)
  rw [← Finset.sum_coe_sort]
  exact sum_turnHom_comp_of_haveComposites hk hc (fun Q : s => h₁ Q.1) (fun Q => h₂ Q.1) h₃ H hT
    (hZ Δ) r (fun Q => q Q.1) t

include hk hd h in
/-- **Two exchanges in a row** of the second handlebody are one exchange, when the product of the
top generators is a top generator. The sum is over finitely many labels in the middle, and no others
matter. -/
theorem exists_sum_hatHom_comp (ht : HasTopTriple E m d P.upper X R.upper) :
    ∃ s : Finset (MiddlePair P X), ∀ s' ⊇ s, ∀ (v : PairVertex d m .hat P)
      (w : ∀ Q : MiddlePair P X, PairVertex d m .hat Q.1) (u : PairVertex d m .hat R),
      ∑ Q ∈ s', hatHom hk hd (Q.fst hX) v (w Q) ≫ hatHom hk hd (Q.snd hX h) (w Q) u =
        hatHom hk hd ⟨h, g, x, z, hX.both.mono le_top⟩ v u := by
  have hX' : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a :=
    ⟨g, y, hX.fst.right⟩
  have h₀ := bodyCircles_spec hk hd P.exists_lower
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd hX'
  have h₃ := bodyCircles_spec hk hd R.exists_upper
  obtain ⟨a, b, b', b'', hg, Z, hZ⟩ := ht.exists_isAdmissibleFamily (β := ![bodyCircles d m P.lower,
    bodyCircles d m P.upper, bodyCircles d m X, bodyCircles d m R.upper]) hk hd hX (fun i => by
      fin_cases i
      exacts [h₀.1, h₁.1, h₂.1, h₃.1]) h₁.2 h₂.2 h₃.2
  have hc := hg.choose
  have hj := hg.choose_spec.2
  have : Finite (hc.multi.Generator 0 2) := (hc.multi.pair 0 2 (by decide)).finite_generator
  choose Q hQ hQ' hp using fun p : hc.multi.Generator 0 2 => exists_mem_pairTuples (d := d) (m := m)
    hk (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) (hc.crosses 0 2 (by decide)) p.2 P.exists_lower
    hX'
  classical
  have := Fintype.ofFinite (hc.multi.Generator 0 2)
  refine ⟨Finset.univ.image fun p => ⟨Q p, hQ p, hQ' p⟩, fun s hs v w u => ?_⟩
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
  have hP' {P : BodyPair F} := hasReferences_isPairSetting hk hd (P := P)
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
  have e₁ (Q : MiddlePair P X) : hatHom hk hd (Q.fst hX) v₀ (w₀ Q) = turnHom _ r (q Q) :=
    hatHom_eq_turnHom hk hd (Q.fst hX) (h₁' Q) r (q Q)
  have e₂ (Q : MiddlePair P X) : hatHom hk hd (Q.snd hX h) (w₀ Q) u₀ = turnHom _ (q Q) t :=
    hatHom_eq_turnHom hk hd (Q.snd hX h) (h₂' Q) (q Q) t
  have e₀ : ∑ Q ∈ s, hatHom hk hd (Q.fst hX) v₀ (w₀ Q) ≫ hatHom hk hd (Q.snd hX h) (w₀ Q) u₀ =
      hatHom hk hd ⟨h, g, x, z, hX.both.mono le_top⟩ v₀ u₀ :=
    (Finset.sum_congr rfl fun Q _ => congrArg₂ CategoryStruct.comp (e₁ Q) (e₂ Q)).trans
      ((sum_turnHom_comp hX hk hd h hg hZ (fun p => ⟨⟨Q p, hQ p, hQ' p⟩,
        hs (Finset.mem_image_of_mem _ (Finset.mem_univ p)), hp p⟩) _ _ _ r q t).trans
          (hatHom_eq_turnHom hk hd _ h₃' r t).symm)
  have key (Q : MiddlePair P X) :
      hatHom hk hd (Q.fst hX) v (w Q) ≫ hatHom hk hd (Q.snd hX h) (w Q) u =
        (vertexIso hP hP' v v₀).hom ≫ (hatHom hk hd (Q.fst hX) v₀ (w₀ Q) ≫
          hatHom hk hd (Q.snd hX h) (w₀ Q) u₀) ≫ (vertexIso hP hP' u₀ u).hom := by
    rw [Category.assoc, hatHom_comp_vertexIso, ← Category.assoc, vertexIso_comp_hatHom,
      ← vertexIso_comp_hatHom hk hd (Q.snd hX h) (w Q) (w₀ Q), ← Category.assoc,
      hatHom_comp_vertexIso]
  rw [Finset.sum_congr rfl fun Q _ => key Q, ← Preadditive.comp_sum, ← Preadditive.sum_comp, e₀,
    hatHom_comp_vertexIso, vertexIso_comp_hatHom]

end RefinedNotions

end
