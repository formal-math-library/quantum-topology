import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture
import Canon.Lemmas.MainEquivalence.HighestParts.TorusFactors
import Canon.Lemmas.MainEquivalence.StandardChains.StepPoles

/-!
# Bundles between the ends of a chain

Let the steps of a chain over a field have poles of order at most a cocharacter `κ`, and let its
last bundle differ from the first by the value of `κ` at the product of the equations of the labels
of all steps.  Then every bundle between them differs from the first by the value of `κ` at the
product of the equations of the labels of the steps made: the poles leave no room for another one.

## Main results

* `MainEquivalence.finite_maximalSpectrum_disc`: discs over fields are semi-local.
* `MainEquivalence.exists_isMove_cocharacterPoint`: the bundles between the ends.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral PositiveGradedBialgebra FactorisationOperation
open LanglandsTheory (aroundAll testPointsEquiv cocharacterPoint_mul cocharacterPoint_eq
  pierce_injective graphsFunctionsIdeal_le_jacobson)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory (LabelFunctions NodeFunctions mapUnit)
open scoped MonObj

namespace MainEquivalence

section Semilocal

/-- Ideals in the radical see all maximal ideals. -/
theorem finite_maximalSpectrum_of_le_jacobson {S : Type*} [CommRing S] {I : Ideal S}
    (hI : I ≤ Ideal.jacobson ⊥) [Finite (MaximalSpectrum (S ⧸ I))] :
    Finite (MaximalSpectrum S) := by
  have hle (m : MaximalSpectrum S) : I ≤ m.asIdeal :=
    hI.trans (sInf_le ⟨bot_le, m.isMaximal⟩)
  have hm (m : MaximalSpectrum S) : (m.asIdeal.map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle m)
  refine Finite.of_injective (fun m => (⟨_, hm m⟩ : MaximalSpectrum (S ⧸ I))) fun m m' h => ?_
  have e := congrArg (fun p : MaximalSpectrum (S ⧸ I) => p.asIdeal.comap (Ideal.Quotient.mk I)) h
  refine MaximalSpectrum.ext ?_
  simpa [Ideal.comap_map_of_surjective, Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    hle] using e

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}

/-- **The functions on a disc over a field have finitely many maximal ideals.** -/
theorem finite_maximalSpectrum_disc (hD : D.punctured = ∅) [IsArtinianRing D.algebra] :
    Finite (MaximalSpectrum (functionsFunctor.obj D : Type u)) := by
  have h := (isMonogenicOfDegree_graphs hD).finite_quotient 1
  rw [pow_one] at h
  have := IsArtinianRing.of_finite D.algebra (_ ⧸ graphsFunctionsIdeal D)
  exact finite_maximalSpectrum_of_le_jacobson (graphsFunctionsIdeal_le_jacobson hD)

end Semilocal

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  (κ : Λ →+ ℤ)

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- The characters of the value of a cocharacter at a unit. -/
@[reducible] def cocharacterValues {A : Type*} [CommRing A] (u : Aˣ) : Multiplicative Λ →* A :=
  (Units.coeHom A).comp ((zpowersHom Aˣ u).comp κ.toMultiplicative)

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem cocharacterValues_inv_neg {A : Type*} [CommRing A] (u : Aˣ) (χ : Λ) :
    cocharacterValues κ u⁻¹ (.ofAdd (-χ)) = (u ^ κ χ : Aˣ) := by
  simp [cocharacterValues]

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem cocharacterValues_mul {A : Type*} [CommRing A] (u v : Aˣ) :
    cocharacterValues κ (u * v) = cocharacterValues κ u * cocharacterValues κ v :=
  MonoidHom.ext fun x => by simp [cocharacterValues, mul_zpow]

/-- The value of a cocharacter at a unit as a point of the torus. -/
theorem pointMap_cocharacterPoint {A : CommAlgCat.{u} k} (u : (A : Type u)ˣ) :
    pointMap (AlgHom.id k A) (cocharacterPoint T κ u) =
      torusPoint (T.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (cocharacterValues κ u) := by
  rw [cocharacterPoint_eq]
  exact (pointMap_toAlgHom (AlgEquiv.refl (R := k) (A₁ := A)) _).trans
    (LanglandsTheory.testPointsEquiv_algHomEquivSpec AlgEquiv.refl _)

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {B : ChainPoint.{u, v} X (hopfGroup k H)} [IsArtinianRing B.algebra]
  (hB : (colour B.operation).isHecke = true)
  (hP : ∀ a ∈ heckeInputs B.operation, ∃ (C : ChainPoint.{u, v} X (hopfGroup k H))
    (m : ChainPoint.Hom B C), IsIso m.map ∧ inputsBelow m.operation = {a} ∧
      (colour C.operation).isHecke = true ∧ HasSmallPoles T κ C)
  (z : LabelFunctions B.disjoint) {j : Fin B.operation.src.index.card → Label B.operation}
  (hj : ∀ a ∈ heckeInputs B.operation, ∀ i, Reaches B.operation a i → i = j a)
  (hz : ∀ i (n : ChainNode B.operation), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc B.points) = Ideal.span {z.fn i n})
  {u : Label B.operation → (NodeFunctions B.points (topNode hB))ˣ}
  (hu : ∀ i, z.fn i (topNode hB) = u i)
  (hS : ∀ c : ChainNode B.operation,
    ∃ s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot,
      s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)

include hH hP hj hz hu hS in
/-- **The bundles between the ends of a chain whose whole step is a point of the torus.** -/
theorem exists_isMove_cocharacterPoint {c₀ c₁ : ChainNode B.operation} (h₀ : c₀.inputs = ∅)
    (h₁ : c₁.inputs = heckeInputs B.operation)
    {s₀ : Disc B (aroundAll c₀ ∅) ⟶ (B.torsor (aroundAll c₀ ∅)).tot}
    {hs₀ : s₀ ≫ (B.torsor (aroundAll c₀ ∅)).proj = 𝟙 _}
    {s₁ : Disc B (aroundAll c₁ ∅) ⟶ (B.torsor (aroundAll c₁ ∅)).tot}
    {hs₁ : s₁ ≫ (B.torsor (aroundAll c₁ ∅)).proj = 𝟙 _}
    (hb : IsMove (le_topNode hB c₀ ∅) (le_topNode hB c₁ ∅) hs₀ hs₁
      (cocharacterPoint T κ (∏ᶠ a ∈ heckeInputs B.operation, u (j a))))
    (c : ChainNode B.operation) :
    ∃ (s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot)
      (hs : s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _),
      IsMove (le_topNode hB c₀ ∅) (le_topNode hB c ∅) hs₀ hs
        (cocharacterPoint T κ (∏ᶠ a ∈ c.inputs, u (j a))) := by
  obtain ⟨s, hs⟩ := hS c
  obtain ⟨b₁, hb₁, -⟩ := existsUnique_isMove (le_topNode hB c₁ ∅) (le_topNode hB c ∅) hs₁ hs
  obtain ⟨b₂, hb₂, -⟩ := existsUnique_isMove (le_topNode hB c ∅) (le_topNode hB c₀ ∅) hs hs₀
  let U := ∏ᶠ a ∈ c.inputs, u (j a)
  let U' := ∏ᶠ a ∈ c₁.inputs \ c.inputs, u (j a)
  have hU : U * U' = ∏ᶠ a ∈ heckeInputs B.operation, u (j a) := by
    rw [← h₁]
    exact finprod_mem_mul_sdiff (h₁ ▸ c.inputs_subset) (Set.toFinite _)
  let A := functionsFunctor.obj ((aroundAll c ∅).disc B.points)
  let r := (functionsFunctor.map (ChainNode.discHom B.disjoint (le_topNode hB c ∅))).hom
  have hr : Function.Injective r := pierce_injective ((aroundAll c ∅).disc B.points)
  have hemp : ((aroundAll c ∅).disc B.points).punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => ((ChainNode.mem_pointsAt _).1 hq).choose_spec.1
  have := finite_maximalSpectrum_disc hemp
  have hinv (w : (NodeFunctions B.points (topNode hB))ˣ) :
      cocharacterPoint T κ w * cocharacterPoint T κ w⁻¹ = 1 := by
    rw [← cocharacterPoint_mul, mul_inv_cancel, SatakeTheory.NodeUnits.cocharacterPoint_one]
  have hb' : b₁ * b₂ = cocharacterPoint T κ (U' * U)⁻¹ := by
    rw [(hb₁.trans hb₂).unique hb.symm, mul_comm U', hU]
    exact inv_eq_of_mul_eq_one_right (hinv _)
  obtain ⟨n, hn⟩ := exists_mul_pointsMap_eq_torusPoint hH T hr (t := cocharacterValues κ U'⁻¹)
    (t' := cocharacterValues κ U⁻¹) (g := pointMap (AlgHom.id k _) b₁) (fun hV hχ ξ v => by
      rw [cocharacterValues_inv_neg]
      exact exists_restrict_eq_of_subset hB hP z hj hz hu hS (h₁ ▸ c.inputs_subset) hb₁ hV hχ ξ v)
    (fun hV hχ ξ v => by
      rw [cocharacterValues_inv_neg, ← cocharacterValues_mul, ← mul_inv,
        ← pointMap_cocharacterPoint, ← hb', map_mul, inv_mul_cancel_left]
      obtain ⟨x, hx⟩ := exists_restrict_eq_of_subset hB hP z hj hz hu hS
        (h₀ ▸ Set.empty_subset _) hb₂ hV hχ ξ v
      rw [h₀, Set.sdiff_empty] at hx
      exact ⟨x, hx⟩)
  let e : (testScheme A ⟶ hopfGroup k H) ≃* Points k H A := testPointsEquiv AlgEquiv.refl
  have hs' := hb₁.act_right (e.symm n)
  have key : b₁ * (discMap (le_topNode hB c ∅) ≫ e.symm n) = cocharacterPoint T κ U'⁻¹ := by
    refine (testPointsEquiv (k := k) (H := H) AlgEquiv.refl).injective ?_
    rw [map_mul]
    refine Eq.trans (congrArg₂ (· * ·) (pointMap_toAlgHom AlgEquiv.refl b₁).symm
      ((LanglandsTheory.testPointsEquiv_comp (φ := AlgEquiv.refl)
        (f := functionsFunctor.map (ChainNode.discHom B.disjoint (le_topNode hB c ∅))) (g := r)
          (fun _ => rfl) _).trans (congrArg _ (e.apply_symm_apply n)))) ?_
    exact hn.trans ((pointMap_cocharacterPoint T κ _).symm.trans
      (pointMap_toAlgHom AlgEquiv.refl _))
  have he : cocharacterPoint T κ (∏ᶠ a ∈ heckeInputs B.operation, u (j a)) *
      cocharacterPoint T κ U'⁻¹ = cocharacterPoint T κ U := by
    rw [← hU, ← cocharacterPoint_mul, mul_inv_cancel_right]
  exact ⟨_, _, he ▸ key ▸ hb.trans hs'⟩

end MainEquivalence

end
