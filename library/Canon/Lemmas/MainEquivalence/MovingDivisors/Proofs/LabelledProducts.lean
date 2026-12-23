import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.NumberOfZeros
import Canon.Lemmas.MainEquivalence.MovingDivisors.RelabelledLoops

/-!
# Labelled kernels have the values of products of kernels

A retract of the sheaf of a Hecke colour on labelled chains has products of kernels as its values,
if the colour has such values along all ways in which its labels can be equal.

## Main results

* `SatakeTheory.MainEquivalence.hasProductValues_of_isLabelledRetract`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral InfinityCat SSet Simplicial
  Opposite MainEquivalence
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsStatement.HeckeActionOperad
open ClassicalLanglands (pushforwardDModule)
open LaurentSeries (mapCoeffAlgHom)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.MainEquivalence

/-- Orders of finitely many points with multiplicities. -/
theorem exists_order_of_card {J : Type u} [Fintype J] {n : J → ℕ} (hn : ∀ j, 0 < n j) {m : ℕ}
    (h : Fintype.card (Σ j, Fin (n j)) = m + 1) :
    ∃ (r : ℕ) (e : ULift.{u} (Fin (r + 1)) ≃ J) (a : Fin (m + 1) ≃ Σ j, Fin (n j))
      (q : Fin (m + 1) → Fin (r + 1)), Function.Surjective q ∧ (∀ i, e ⟨q i⟩ = (a i).1) ∧
        ∀ j, Nat.card {i // q i = j} = n (e ⟨j⟩) := by
  have a := (Fintype.equivFinOfCardEq h).symm
  have : Nonempty J := ⟨(a 0).1⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  let e := Equiv.ulift.trans (Fintype.equivFinOfCardEq hr).symm
  refine ⟨r, e, a, fun i => (e.symm (a i).1).down, fun j => ⟨a.symm ⟨e ⟨j⟩, 0, hn _⟩, by simp⟩,
    fun i => e.apply_symm_apply _, fun j => ?_⟩
  have f : {i // (e.symm (a i).1).down = j} ≃ Fin (n (e ⟨j⟩)) :=
    (a.subtypeEquiv (q := fun x => x.1 = e ⟨j⟩) fun i => by
      rw [← e.symm_apply_eq, ULift.ext_iff]).trans (Equiv.sigmaSubtype _)
  rw [Nat.card_congr f, Nat.card_fin]

/-- Labels at points that do not meet. -/
theorem exists_labels_of_areApart {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {R : CommAlgCat.{u} k} {J : Type u} {y : J → (testScheme R ⟶ X)} (hy : AreApart y) {n t : ℕ}
    {e : Fin (n + 1) → Fin t} (he : Function.Injective e) (σ : Fin (n + 1) → J) :
    ∃ z : Fin t → (testScheme R ⟶ X), (∀ i, z (e i) = y (σ i)) ∧
      ∀ i j, z i = z j ∨ LiesOffGraphs (fun _ : PUnit.{1} => (z i).left) (𝟙 _) (z j).left := by
  refine ⟨fun i => y (Function.extend e σ (fun _ => σ 0) i), fun i =>
    congrArg y (he.extend_apply _ _ _), fun i j => ?_⟩
  by_cases h : Function.extend e σ (fun _ => σ 0) i = Function.extend e σ (fun _ => σ 0) j
  · exact .inl (congrArg y h)
  · exact .inr (hy h)

/-- Zeros with other labels. -/
theorem hasZeros_comp_equiv {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {x : κ → (S ⟶ X)} (h : s.HasZeros x) (e : ι ≃ κ) : s.HasZeros (x ∘ e) :=
  (congrArg (fun I : Scheme.IdealSheafData _ => I.comap L.proj.left)
    (graphsIdeal_comp_equiv e x)).trans h

/-- **Labelled kernels have product values.** -/
theorem hasProductValues_of_isLabelledRetract {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    [InnerFibration (automorphicFamily.proj k H X)]
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
        ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    {ι : Type u} [Finite ι] (D : CellDatum k H ι Λ (Λ →+ ℤ))
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n t : ℕ} {e : Fin (n + 1) → Fin t}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (he : Function.Injective e)
    {W : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} (hW : W.1 = ⟨_, v₀, hv₀⟩)
    {l : ℕ → SheafClasses (CrystalPoint.schemePrestack X).deRham}
    {J : ℕ → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q),
      HasValuesAlong hL W hq fun j => pullbackClass (deRhamMap (stepPoint hL))
        (l (Nat.card {i // q i = j})) * sheafClass (J (Nat.card {i // q i = j})).as.as)
    {V : ℕ → ρ.SatakeCategory P} (hV : ∀ n, HasWindowsOf hL hH 𝒜 F hρ C (J n) (V n))
    {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
    {s : SectionOfLine ℓ} (hs : s.HasDegree (n + 1))
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : IsLabelledRetract hG e hv₀ s K) : HasProductValues C D s V K := by
  intro Q I _ G m g σ u w μ i hB hB' hσ hi hG' hm hz hu hl
  -- the zeros in an order
  obtain ⟨r, ε, a, q, hq, hqa, hqc⟩ := exists_order_of_card hm (hs.card_eq hz)
  obtain ⟨o, ho, hc⟩ := hl.comp_equiv ε
  have hG₁ : AreApart ((fun j => (G j).point) ∘ ε) := hG'.comp_of_injective ε.injective
  obtain ⟨z, hz₁, hz₂⟩ := exists_labels_of_areApart hG₁ he fun i => ⟨q i⟩
  have hz₃ : (s.pullback (X ◁ testHom (rootStructure Q))).HasZeros
      (fun i => z (actionLabels.{u} e i)) := by
    have h : (fun i => z (actionLabels.{u} e i)) =
        (fun i : Σ j, Fin (m j) => (G i.1).point) ∘ Equiv.ulift.trans a := funext fun i =>
      (hz₁ i.down).trans (congrArg (fun j => (G j).point) (hqa i.down))
    rw [h]
    exact hasZeros_comp_equiv hz _
  have hA := hK (rootStructure Q) z hB hB' hz₃ hz₂
  obtain ⟨U, p, q', hq', hA₁⟩ := hA
  obtain ⟨d, hd, hA₂⟩ := hA₁
  obtain ⟨c, hA₃⟩ := hA₂
  obtain ⟨α, ⟨ret⟩⟩ := hA₃
  obtain ⟨R, b, N, hR₁, hR₂, hb, key⟩ := exists_labelledValue hL hH 𝒜 F hρ C D hG hv₀ hW (hJ hq)
    (fun j => hV _) hB hB' (G := G ∘ ε) hG₁ (fun i => hz₁ i.down) α ret μ hσ i hi
    (g := fun j => g (ε ⟨j⟩)) (u := fun j => u (ε ⟨j⟩)) (fun j => hu _) rfl ho (fun j => hc ⟨j⟩)
  refine ⟨R, b, N, hR₁, hR₂, hb, fun {w'} m' r' hr => ?_⟩
  obtain ⟨Y, hY, ret'⟩ := key m' r' hr
  exact ⟨Y, hY.trans (congrArg (_ * ·) (Fintype.prod_equiv (Equiv.ulift.symm.trans ε) _ _ fun j =>
    by rw [hqc]; rfl)), ret'⟩

end SatakeTheory.MainEquivalence

end
