import Canon.Lemmas.SatakeTheory.Existence.SplitProducts
import Canon.Lemmas.SatakeTheory.Existence.SumMaps
import Canon.Lemmas.SatakeTheory.Unique.DiscreteValues
import Canon.Lemmas.SatakeTheory.Unique.StepSections

/-!
# Sections with sums as values at one label

Let a category over the operators of the factorisation operad have triangulated fibres with strata,
and let the universal images of tuples of some one-label objects be rigid.  A section with exterior
products as values whose value at one label is a sum of the given objects is, on the strata, a
retract of such images.  So the mapping spaces from its values to rigid objects are discrete.

## Main definitions and results

* `SatakeTheory.steps_induction`: maps between steps are built from convolutions of pairs.
* `SatakeTheory.tupleImages`: universal images of tuples.
* `SatakeTheory.Stratification.IsRigid.of_keepsSums`: rigidity passes to sums.
* `SatakeTheory.IsExteriorSection.isCovered`: sections with a split convolution are covered.
* `SatakeTheory.IsSumSection`, `SatakeTheory.IsSumSection.exists_filler_mapSpace`: discrete mapping
  spaces.
-/

universe w v v' u u' t

open CategoryTheory Limits Pretriangulated Functor InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

open Stratification.Realisation (exists_stronglyCocartesian_factor)

/-- **Maps between steps** are built from single steps and convolutions of pairs. -/
theorem steps_induction {W : ∀ {p q : ℕ}, (steps.{w} p ⟶ steps q) → Prop}
    (single : ∀ {p : ℕ} (i : Fin p), W (singleStep i))
    (convolve : ∀ {p : ℕ} (g : steps.{w} p ⟶ steps 2), W g → W (g ≫ convolvePair))
    (tuple : ∀ {p q : ℕ} (g : steps.{w} p ⟶ steps q), (∀ i, W (g ≫ singleStep i)) → W g) {p q : ℕ}
    (g : steps.{w} p ⟶ steps q) : W g := by
  refine tuple g fun i => ?_
  generalize g ≫ singleStep i = g
  induction hn : StepAlgebra.inputCount g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    obtain ⟨i, rfl | ⟨g, h, rfl⟩⟩ := exists_first_step g
    · exact single i
    · exact convolve g (tuple g (Fin.forall_fin_two.2
        ⟨h ▸ single i, ih _ (hn ▸ StepAlgebra.inputCount_lt h) _ rfl⟩))

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {H : FactorisationOperad.{w} ⥤ 𝒳}

namespace IsExteriorSection

variable (hP : HasTuples P) (hH : IsExteriorSection P H) {p : ℕ} {U : FactorisationOperad.{w}}
  (hU : IsSeparate U) (g : steps.{w} p ⟶ U)

include hP hH hU

/-- Maps from the values at steps to those at separate labels are split if the convolution is. -/
theorem isSplitOver (hm : IsSplitOver P convolvePair (H.map convolvePair)) :
    IsSplitOver P g (H.map g) := by
  obtain ⟨g, rfl, -⟩ := existsUnique_comp_joinLabels g hU
  rw [H.map_comp]
  refine IsSplitOver.comp hP.hasImages ?_
    (.of_isStronglyCocartesian (hH.isStronglyCocartesian_join hU))
  exact steps_induction (W := fun g => IsSplitOver P g (H.map g))
    (fun i => .of_isStronglyCocartesian (hH.isStronglyCocartesian_step i))
    (fun g h => H.map_comp g convolvePair ▸ h.comp hP.hasImages hm)
    (fun g h => hP.hasStepTuples.isSplitOver (fun i => H.map (singleStep i))
      (fun i => hH.isStronglyCocartesian_step i) g (hH.isHomLift_map g)
        fun i => H.map_comp g (singleStep i) ▸ h i) g

/-- The values at separate labels are retracts of universal images of those at steps if the value at
one step is one of the convolution of two. -/
theorem exists_isSplitOver
    (hm : ∃ ψ : H.obj (steps 2) ⟶ H.obj (steps 1), IsSplitOver P convolvePair ψ) :
    ∃ ψ : H.obj (steps p) ⟶ H.obj U, IsSplitOver P g ψ := by
  obtain ⟨g, rfl, -⟩ := existsUnique_comp_joinLabels g hU
  obtain ⟨χ, hχ⟩ := hm
  suffices ∃ ψ : H.obj (steps p) ⟶ H.obj (steps _), IsSplitOver P g ψ from
    ⟨_, this.choose_spec.comp hP.hasImages
      (.of_isStronglyCocartesian (hH.isStronglyCocartesian_join hU))⟩
  refine steps_induction
    (W := fun {p q} g => ∃ ψ : H.obj (steps p) ⟶ H.obj (steps q), IsSplitOver P g ψ)
    (fun i => ⟨_, .of_isStronglyCocartesian (hH.isStronglyCocartesian_step i)⟩)
    (fun g ⟨ψ, h⟩ => ⟨ψ ≫ χ, h.comp hP.hasImages hχ⟩) (fun {p q} g h => ?_) g
  choose ψ h using h
  have hp := hH.isHomLift_map (𝟙 (steps p))
  obtain ⟨θ, ⟨hθ, e⟩, -⟩ := hH.existsUnique_steps hP.hasMembers g
    (IsHomLift.domain_eq P (𝟙 (steps p)) (H.map (𝟙 (steps p)))) ψ fun i => by
      obtain ⟨y, φ, μ, σ, hφ, hμ, -, e, -⟩ := h i
      exact e ▸ isHomLift_comp_id hφ.toIsHomLift hμ
  exact ⟨θ, hP.hasStepTuples.isSplitOver (fun i => H.map (singleStep i))
    (fun i => hH.isStronglyCocartesian_step i) g hθ fun i => (e i).symm ▸ h i⟩

end IsExteriorSection

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} (M : S.Realisation P) {𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- The universal images of tuples over steps whose members belong to a class. -/
def tupleImages (𝒱 : ObjectProperty 𝒳) (Y : FactorisationOperad.{w}) : ObjectProperty (𝒯 Y) :=
  fun J => ∃ (p : ℕ) (F : 𝒳) (D : Fin p → 𝒳) (e : ∀ a, F ⟶ D a) (f : steps.{w} p ⟶ Y)
    (φ : F ⟶ (M.incl Y).obj J), (∀ a, P.IsStronglyCocartesian (singleStep a) (e a)) ∧
      (∀ a, 𝒱 (D a)) ∧ P.IsStronglyCocartesian f φ

/-- Objects have universal images in the fibres. -/
theorem Stratification.Realisation.exists_image {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {x : 𝒳}
    (hx : P.obj x = X) :
    ∃ (J : 𝒯 Y) (φ : x ⟶ (M.incl Y).obj J), P.IsStronglyCocartesian f φ := by
  obtain ⟨A, i, hi⟩ := M.exists_iso x hx
  exact ⟨_, _, isStronglyCocartesian_iso_comp i hi (M.isStronglyCocartesian f A)⟩

variable {M}

/-- **Local sections with a split convolution are covered** by their values at steps. -/
theorem IsExteriorSection.isCovered (hP : HasTuples P) (hH : IsExteriorSection P H)
    (hm : IsSplitOver P convolvePair (H.map convolvePair)) (hl : M.IsLocal H 𝒩 IsSeparate) :
    M.IsCovered H joinLabels (tupleImages M fun D => D = H.obj (steps 1)) 𝒩 IsSeparate where
  toIsLocal := hl
  source {X Y} f := by
    have := hH.isHomLift_map (𝟙 (steps (labelCount X)))
    obtain ⟨J, φ, hφ⟩ := M.exists_image (joinLabels X ≫ f)
      (IsHomLift.domain_eq P (𝟙 (steps (labelCount X))) (H.map (𝟙 (steps (labelCount X)))))
    exact ⟨J, φ, hφ, _, _, _, fun a => H.map (singleStep a), _, φ,
      fun a => hH.isStronglyCocartesian_step a, fun _ => rfl, hφ⟩
  exists_split {X U} r _ hU := by
    obtain ⟨y, φ, μ, σ, h⟩ := hH.isSplitOver hP hU (joinLabels X ≫ r) hm
    exact ⟨y, φ, μ, σ, h⟩

/-- **Rigidity passes to sums** that are kept in tuples. -/
theorem Stratification.IsRigid.of_keepsSums {𝒱 : ObjectProperty 𝒳}
    (h : S.IsRigid (tupleImages M 𝒱) 𝒩) (hP : HasTuples P) {Λ : Type t} [Nonempty Λ] {E : Λ → 𝒳}
    {K : 𝒳} {κ : ∀ l, E l ⟶ K} (hK : P.obj K = steps 1) (hE : ∀ l, 𝒱 (E l))
    (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) (hs : KeepsSums P κ) :
    S.IsRigid (tupleImages M fun D => D = K) 𝒩 := by
  have key : ∀ {Y : FactorisationOperad.{w}} {F N : 𝒯 Y}, tupleImages M (fun D => D = K) Y F →
      ∀ φ : F ⟶ N, (∀ J, tupleImages M 𝒱 Y J → ∀ i : J ⟶ F, i ≫ φ = 0) → φ = 0 := by
    rintro Y F N ⟨p, G, D, m, f, q, hm, hD, hq⟩ φ hφ
    obtain rfl : D = fun _ => K := funext hD
    have hG : P.obj G = steps p := IsHomLift.domain_eq P f q
    -- the tuples of summands
    choose T e hT he using fun x : Fin p → Λ => hP.hasStepTuples.exists_tuple (fun a => E (x a))
      fun a => IsHomLift.domain_eq P (𝟙 (steps 1)) (κ (x a))
    choose t ht _ using fun x => hP.hasStepTuples.existsUnique_lift m hG hm (𝟙 (steps p)) (hT x)
      (fun a => e x a ≫ κ (x a)) fun a => by
        have := he x a
        infer_instance
    -- maps to the members of the target
    have hφ' := M.isHomLift φ
    have hN : P.obj ((M.incl Y).obj N) = Y := IsHomLift.codomain_eq P (𝟙 Y) ((M.incl Y).map φ)
    choose B b hb using fun i => hP.hasImages (positionMap Y i) _ hN
    have hl : ∀ (χ : F ⟶ N) i, P.IsHomLift (f ≫ positionMap Y i) ((q ≫ (M.incl Y).map χ) ≫ b i) :=
      fun χ i => by
        have := M.isHomLift χ
        have := (hb i).toIsHomLift
        infer_instance
    have h₀ := M.isHomLift (0 : F ⟶ N)
    refine (M.existsUnique_desc q hq (q ≫ (M.incl Y).map φ) inferInstance).unique rfl
      ((hP.hasMembers f hG hN b hb _ (hl φ)).unique ⟨inferInstance, fun i => ?_⟩
        ⟨inferInstance, fun _ => rfl⟩)
    refine hs.eq_of_tuple hP hK hκ hG m hm e he t (fun x => (ht x).1) (fun x => (ht x).2) (hl 0 i)
      (hl φ i) fun x => ?_
    have := (ht x).1
    obtain ⟨J, u, hu⟩ := M.exists_image f (hT x)
    obtain ⟨i', hi', -⟩ := M.existsUnique_desc u hu (t x ≫ q)
      (Category.id_comp f ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ f) (t x ≫ q)))
    have h : ∀ χ : F ⟶ N, i' ≫ χ = 0 → t x ≫ (q ≫ (M.incl Y).map χ) ≫ b i =
        (u ≫ (M.incl Y).map 0) ≫ b i := fun χ hχ => by
      rw [← hχ, Functor.map_comp, reassoc_of% hi', Category.assoc, Category.assoc, Category.assoc]
    exact (h 0 comp_zero).trans
      (h φ (hφ J ⟨p, T x, _, e x, f, u, he x, fun a => hE _, hu⟩ i')).symm
  exact
  { source f _ J := fun ⟨p, F, D, e, g, φ, he, hD, hφ⟩ =>
      have := M.isStronglyCocartesian f J
      ⟨p, F, D, e, g ≫ f, φ ≫ (M.push f).app J, he, hD, inferInstance⟩
    target := h.target
    shift := h.shift
    eq_zero_of_isStratum hU _ _ hF hN φ :=
      key hF φ fun _ hJ _ => h.eq_zero_of_isStratum hU hJ hN _
    eq_zero_of_toOpen hF hN φ hφ := key hF φ fun J hJ i => h.eq_zero_of_toOpen hJ hN _ fun a => by
      rw [Functor.map_comp, hφ, comp_zero] }

variable (P) in
/-- A section with exterior products as values at separate labels that is universal over some
restrictions.  Its value at one label is a sum of objects of a class that is kept in tuples, and a
retract of a convolution of two copies of it. -/
structure IsSumSection (𝓡 : MorphismProperty FactorisationOperad.{w}) (𝒱 : ObjectProperty 𝒳)
    (H : FactorisationOperad.{w} ⥤ 𝒳) : Prop extends IsExteriorSection P H where
  isStronglyCocartesian {X U : FactorisationOperad.{w}} (r : X ⟶ U) (hr : 𝓡 r)
    (hU : IsSeparate U) : P.IsStronglyCocartesian r (H.map r)
  exists_split : ∃ ψ : H.obj (steps 2) ⟶ H.obj (steps 1), IsSplitOver P convolvePair ψ
  exists_sum : ∃ (Λ : Type t) (E : Λ → 𝒳) (κ : ∀ l, E l ⟶ H.obj (steps 1)), Nonempty Λ ∧
    (∀ l, 𝒱 (E l)) ∧ (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) ∧ KeepsSums P κ

/-- Universal images of the values are, on the strata, retracts of those of tuples. -/
theorem IsSumSection.isRetractOnStrata {𝒱 : ObjectProperty 𝒳} {𝒥 : ∀ X, ObjectProperty (𝒯 X)}
    (hP : HasTuples P) (hH : IsSumSection P S.restriction 𝒱 H) (h : S.IsSeparated 𝒥 𝒩 IsSeparate)
    {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {A : 𝒯 Y} {p : H.obj X ⟶ (M.incl Y).obj A}
    (hp : P.IsStronglyCocartesian f p) :
    S.IsRetractOnStrata (tupleImages M fun D => D = H.obj (steps 1)) A := by
  have hN := hH.isHomLift_map (𝟙 (steps (labelCount X)))
  obtain ⟨J, q, hq⟩ := M.exists_image (joinLabels X ≫ f)
    (IsHomLift.domain_eq P (𝟙 (steps (labelCount X))) (H.map (𝟙 (steps (labelCount X)))))
  refine ⟨J, ⟨_, _, _, fun a => H.map (singleStep a), _, q,
    fun a => hH.isStronglyCocartesian_step a, fun _ => rfl, hq⟩, fun {U} r hr hU => ?_⟩
  obtain ⟨Z, x, g, hZ, hx, e⟩ := h.exists_factor hU (f ≫ r)
  obtain ⟨-, y, s, μ, σ, hs, hμ, hσ, -, hσμ⟩ :=
    hH.toIsExteriorSection.exists_isSplitOver hP hZ (joinLabels X ≫ x) hH.exists_split
  have hA := M.isStronglyCocartesian r A
  have hJ := M.isStronglyCocartesian r J
  obtain ⟨a, ha, -⟩ := exists_stronglyCocartesian_factor (hH.isStronglyCocartesian x hx hZ)
    e.symm (ψ := p ≫ (M.push r).app A) inferInstance
  obtain ⟨b, hb, -⟩ := exists_stronglyCocartesian_factor hs (g := g)
    (k := (joinLabels X ≫ f) ≫ r) (by rw [Category.assoc, Category.assoc, e])
    (ψ := q ≫ (M.push r).app J) inferInstance
  obtain ⟨i, hi, -⟩ := M.existsUnique_desc a ha (σ ≫ b) inferInstance
  obtain ⟨ρ, hρ, -⟩ := M.existsUnique_desc b hb (μ ≫ a) inferInstance
  refine ⟨⟨i, ρ, (M.existsUnique_desc a ha a inferInstance).unique ?_ ?_⟩⟩
  · rw [Functor.map_comp, reassoc_of% hi, hρ, reassoc_of% hσμ]
  · rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Rigid classes over tuples of colours are known on separate labels. -/
theorem HasColourStrata.isSeparated
    {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T)
    {𝒥 : ∀ X, ObjectProperty (𝒯 X)} (hR : h.stratification.IsRigid 𝒥 𝒩) :
    h.stratification.IsSeparated 𝒥 𝒩 IsSeparate where
  toIsRigid := hR
  of_isStratum := fun ⟨_, hc⟩ a => hc.1 a ▸ hc.2
  exists_factor := fun ⟨_, hc⟩ f => by
    obtain ⟨Y, x, g, e, hx, hg⟩ := exists_unary_separate f hc
    exact ⟨Y, x, g, hg.cluster_eq, hx, e⟩

section Spaces

open Simplicial SSet
open SSet.Truncated (HomotopyCategory)

variable {E : SSet.{w}} {q : E ⟶ nerve FactorisationOperad.{w}} [InnerFibration q]
  {hq : IsCoCartesianFibration q}
  {hst : ∀ X : FactorisationOperad.{w}, IsStableCategory (fibreQCat q X).obj}
  {h : HasColourStrata fun {X Y} => fibreTransport hq hst (X := X) (Y := Y)}
  {𝒱 : ObjectProperty ((truncation 2).obj E).HomotopyCategory}
  {𝒩 : ∀ X, ObjectProperty (StableHomotopy (hst X))}
  {H : FactorisationOperad.{w} ⥤ ((truncation 2).obj E).HomotopyCategory}

/-- **Mapping spaces from the values of sums of rigid objects are discrete.** -/
theorem IsSumSection.exists_filler_mapSpace (hP : HasTuples (indexFunctor q))
    (hR : h.stratification.IsRigid (tupleImages h.realisation 𝒱) 𝒩)
    (hH : IsSumSection (indexFunctor q) h.stratification.restriction 𝒱 H)
    {X Y : FactorisationOperad.{w}} {x y : E _⦋0⦌} (hx : HomotopyCategory.mk x = H.obj X)
    (hy : h.realisation.IsIn 𝒩 Y (HomotopyCategory.mk y)) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{w}) ⟶ E.mapSpace x y) :
    ∃ σ : Δ[n + 2] ⟶ E.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β := by
  obtain ⟨Λ, D, κ, _, hD, hκ, hs⟩ := hH.exists_sum
  have hK := hH.isHomLift_map (𝟙 (steps 1))
  have hX := hH.isHomLift_map (𝟙 X)
  have hR' := hR.of_keepsSums hP (IsHomLift.domain_eq _ (𝟙 (steps 1)) (H.map (𝟙 (steps 1)))) hD
    hκ hs
  refine hR'.exists_filler_mapSpace (hx ▸ IsHomLift.domain_eq _ (𝟙 X) (H.map (𝟙 X))) ?_ hy n β
  rw [hx]
  exact fun f A p hp => hH.isRetractOnStrata hP (h.isSeparated hR') f hp

end Spaces

end SatakeTheory
