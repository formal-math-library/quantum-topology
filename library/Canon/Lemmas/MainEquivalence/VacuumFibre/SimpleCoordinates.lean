import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.Lemmas.MainEquivalence.Centre.RootProductMatrix
import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Chart.SimpleRootClasses
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor
import Canon.Lemmas.MainEquivalence.Groups.SimplyConnectedTypeA
import Canon.Lemmas.MainEquivalence.VacuumFibre.RootedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift
import Canon.Lemmas.MainEquivalence.VacuumFibre.UnipotentCocycles

/-!
# Bundles with the same simple coordinates

On a curve of positive genus, the bundles of a special linear group that are glued by products of
root elements depend only on the parameters of the simple roots, if these are not zero.

## Main results

* `MainEquivalence.gluesSame_of_pointMatrix`: matrices that glue the same bundle.
* `LanglandsStatement.TorusFrame.IsGluedBy.nonempty_groupPoint_hom`: maps of glued bundles.
* `MainEquivalence.exists_pointMatrix_gluing`: the matrix of a gluing.
* `MainEquivalence.nonempty_hom_of_simple_coordinates`: bundles with the same simple coordinates.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix TensorProduct HopfAlgebra LanglandsStatement
  ClassicalLanglands DerivedGeometry
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.SpecialLinearFunctions (entry pointMatrix pointMatrix_mul pointMatrix_injective
  exists_pointMatrix_eq)
open SatakeTheory.CoarseFunctor.Presentation (restriction exists_hom_of_square_eq span_square_self)
open SatakeTheory.MainEquivalence (curveGenus)
open Multiplicative (ofAdd)

namespace MainEquivalence

/-- Points of a special linear group glue the same bundle if unipotent matrices over the charts
carry one matrix to the other. -/
theorem gluesSame_of_pointMatrix {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : TwoChartCurve k} [CommRing R] [Algebra k R] {m : ℕ}
    (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H) {γ γ' : Points k H (R ⊗[k] C.A)}
    {p : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀)}
    {q : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)}
    (hpq : ∀ i j, j ≤ i → p i j = (1 : Matrix _ _ _) i j ∧ q i j = (1 : Matrix _ _ _) i j)
    (h : p.map (C.res₀ R) * pointMatrix e γ = pointMatrix e γ' * q.map (C.res₁ R)) :
    C.GluesSame γ γ' := by
  have hdet {B : Type u} [CommRing B] {p : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
      (hp : ∀ i j, j ≤ i → p i j = (1 : Matrix _ _ _) i j) : p.det = 1 := by
    rw [det_of_isUpperTriangular fun i j hij => (hp i j hij.le).trans (one_apply_ne hij.ne')]
    exact Finset.prod_eq_one fun i _ => (hp i i le_rfl).trans (one_apply_eq i)
  obtain ⟨ε, rfl⟩ := exists_pointMatrix_eq e (hdet fun i j hij => (hpq i j hij).1)
  obtain ⟨δ, rfl⟩ := exists_pointMatrix_eq e (hdet fun i j hij => (hpq i j hij).2)
  refine ⟨ε⁻¹, δ, ?_⟩
  rw [map_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
  refine pointMatrix_injective e ?_
  rw [pointMatrix_mul, pointMatrix_mul]
  exact h

end MainEquivalence

namespace ClassicalLanglands.BunG.TwoChartTorsor

/-- A family is glued by all points that glue the same bundle. -/
theorem IsGluedBy.of_gluesSame {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : TwoChartCurve k} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {γ γ' : Points k H (R ⊗[k] C.A)} (h : T.IsGluedBy γ') (hγ : C.GluesSame γ γ') :
    T.IsGluedBy γ := by
  obtain ⟨τ₀, τ₁, h⟩ := h
  obtain ⟨ε, δ, rfl⟩ := hγ
  refine ⟨AffineTorsor.translateLeft ε τ₀, AffineTorsor.translateLeft δ⁻¹ τ₁, ?_⟩
  refine (congrArg (AffineTorsor.translateLeft _)
    (T.ι₁.mapTrivialisation_translateLeft _ τ₁)).trans (.trans ?_
      (T.ι₀.mapTrivialisation_translateLeft _ τ₀).symm)
  rw [AffineTorsor.translateLeft_translateLeft, map_inv, mul_inv_cancel_right,
    ← AffineTorsor.translateLeft_translateLeft]
  exact congrArg _ h

end ClassicalLanglands.BunG.TwoChartTorsor

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- A map of the parameters carries a gluing to the gluing of the images. -/
theorem pointsMap_gluing {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {R R' : Type u}
    [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {n : ℕ} (i : Fin n → ι)
    (f : Fin n → w.curve.A) (x : Fin n → R) (g : R →ₐ[k] R') :
    pointsMap k H (Algebra.TensorProduct.map g (.id k w.curve.A)) (w.gluing D i f x) =
      w.gluing D i f (g ∘ x) := by
  rw [gluing, gluing, map_mul, map_list_prod, List.map_ofFn, CellDatum.tor, pointsMap_torusPoint]
  refine congrArg₂ (fun g t ↦ (List.ofFn g).prod * HopfAlgebra.torusPoint _ t)
    (funext fun t ↦ pointsMap_rootPoint ..) (MonoidHom.ext fun _ ↦ ?_)
  exact congrArg (· ⊗ₜ _) (map_one g)

variable [Algebra.FinitePresentation k H] {w}

/-- Points that glue the same bundle give maps of the bundles of the group. -/
theorem IsGluedBy.nonempty_groupPoint_hom {a a' : BunUnipotentPoint P X F}
    {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)}
    {γ' : Points k H (a'.borel.algebra ⊗[k] w.curve.A)} (h : w.IsGluedBy a γ)
    (h' : w.IsGluedBy a' γ') (f : a.borel.algebra →ₐ[k] a'.borel.algebra)
    (hγ : w.curve.GluesSame (pointsMap k H (Algebra.TensorProduct.map f (.id k w.curve.A)) γ) γ') :
    Nonempty (a.groupPoint ⟶ a'.groupPoint) := by
  let r := restriction w.cover a.groupPoint
  let r' := restriction w.cover a'.groupPoint
  obtain ⟨φ⟩ := (h.isGluedBy_family r).nonempty_hom_of_eq
    ((h'.isGluedBy_family r').of_gluesSame hγ) (f := f) rfl
  obtain ⟨t, -⟩ := r.exists_hom_eq r' (f := CommAlgCat.ofHom f) φ
  exact ⟨⟨_, t⟩⟩

end LanglandsStatement.TorusFrame

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Maps of points out of a square root over the ground field to one over a polynomial algebra lift
to the square roots. -/
theorem nonempty_hom_of_point {X : ClassicalPrestack k} {L : StackLine X} {x b : SquareRootPoint L}
    (hx : Function.Bijective (algebraMap k (X.p.obj x.point))) {r : ℕ}
    (hb : Nonempty (X.p.obj b.point ≃ₐ[k] MvPolynomial (Fin r) k)) (χ : x.point ⟶ b.point) :
    Nonempty (x ⟶ b) := by
  obtain ⟨σ⟩ := hb
  obtain ⟨δ, hδ⟩ := SatakeTheory.CoarseFunctor.exists_span_singleton_of_iso
    (CommAlgCat.isoMk ((AlgEquiv.ofBijective (Algebra.ofId k _) hx).symm.trans
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm)) x.root
  have he := span_square_self x hδ
  obtain ⟨μ, -⟩ := exists_hom_ofGenerator_of_iso b (CommAlgCat.isoMk σ) he χ
  obtain ⟨ν, -⟩ := exists_hom_of_square_eq (Q := .ofGenerator x.point _ he) hδ (𝟙 x.point)
    (ε := (1 : X.p.obj x.point))
    (((congrArg (fun c : X.p.obj x.point ↦ c • x.square δ δ) (one_mul 1)).trans
      (one_smul _ _)).trans (L.map_id _ _).symm)
  exact ⟨ν ≫ μ⟩

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  (w : TorusFrame F)

/-- **The matrix of a gluing** of a special linear group. -/
theorem exists_pointMatrix_gluing {m : ℕ} {α : Fin m → Λ}
    (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H) {χ : Fin (m + 1) → Λ}
    (he : ∀ i j, P.torus (e (entry k (m + 1) i j)) =
      diagonal (fun i ↦ AddMonoidAlgebra.single (χ i) (1 : k)) i j)
    (hα : IsTypeA P α) (hχ : ∀ i : Fin m, χ i.castSucc - χ i.succ = α i) {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} (U : RootDecomposition P.torus D.P) (hD : D.torus = P.torus)
    (c : w.RootCocycles D) {ξ : Fin c.number → k}
    (hξ : ∀ i, ∃ l, D.P.root (c.index l) = α i ∧ ξ l ≠ 0) :
    ∃ z : Fin m → w.curve.A, (∀ i, z i ∉ w.coboundaries (α i)) ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] {y : Fin c.number → R},
        (∀ l, D.P.root (c.index l) ∈ P.simpleRoots → y l = algebraMap k R (ξ l)) →
        ∃ N : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] w.curve.A),
          (∀ i j, j ≤ i → N i j = (1 : Matrix _ _ _) i j) ∧
          (∀ i : Fin m, N i.castSucc i.succ = 1 ⊗ₜ z i) ∧
          pointMatrix e (w.gluing D c.index c.value y) =
            N * diagonal fun i ↦ 1 ⊗ₜ w.point (ofAdd (χ i)) := by
  classical
  obtain ⟨u, hu, h⟩ := exists_pointMatrix_rootProduct e he hα hχ U hD c.root_mem
  refine ⟨fun i ↦ u i • ∑ l with D.P.root (c.index l) = α i, ξ l • c.value l, fun i hi ↦ ?_,
    fun {R} _ _ y hy ↦ ⟨_, (h fun l ↦ y l ⊗ₜ c.value l).1, fun i ↦ ?_, ?_⟩⟩
  · obtain ⟨l₀, h₀, hξ₀⟩ := hξ i
    let d (l) := if c.index l = c.index l₀ then ξ l else 0
    have h3 := c.eq_zero_of_mem_coboundaries (c.index l₀) d (fun l hl ↦ if_neg hl) (by
      rw [h₀]
      convert (Submodule.smul_mem_iff _ (hu i)).1 hi using 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← h₀, D.P.root.injective.eq_iff]
      split_ifs with hl
      · simp [d, hl]
      · simp [d, hl])
    exact hξ₀ (by simpa [d] using congrFun h3 l₀)
  · rw [(h fun l ↦ y l ⊗ₜ c.value l).2 i]
    change _ = (1 : R) ⊗ₜ[k] (u i • ∑ l with D.P.root (c.index l) = α i, ξ l • c.value l)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
    rw [hy l ((Finset.mem_filter.1 hl).2 ▸ hα.range_eq ▸ Set.mem_range_self i),
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · rw [TorusFrame.gluing, pointMatrix_mul]
    exact congrArg _ ((standardRep e (hD ▸ he) : WeightRep D.torus (m + 1)).mat_tor _)

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hF : IsRhoTorsor P.toBorelTorus θ F) {L : StackLine (bunStack X (hopfGroup k H))}

include hG hθω hF in
/-- **Bundles with the same simple coordinates**: on a curve of positive genus, all families of
bundles glued by root elements, whose parameters at the simple roots are constant and not zero,
receive a map from one bundle. -/
theorem nonempty_hom_of_simple_coordinates (hX : 1 ≤ curveGenus X) {m : ℕ} {α : Fin m → Λ}
    (hα : IsTypeA P α) (hP : AddSubgroup.closure P.positiveCoroots = ⊤) {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} (U : RootDecomposition P.torus D.P) (hD : D.torus = P.torus)
    (c : w.RootCocycles D) {ξ : Fin c.number → k}
    (hξ : ∀ i, ∃ l, D.P.root (c.index l) = α i ∧ ξ l ≠ 0) {x b : SquareRootPoint L}
    {a a' : BunUnipotentPoint P.toBorelTorus X F}
    (ha : w.IsGluedBy a (w.gluing D c.index c.value fun l => algebraMap k _ (ξ l)))
    (hx : x.point = a.groupPoint)
    (hxk : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x))) {r : ℕ}
    (hb : Nonempty ((squareRootGerbe L).p.obj b ≃ₐ[k] MvPolynomial (Fin r) k))
    (hba : b.point = a'.groupPoint) {y : Fin c.number → a'.borel.algebra}
    (ha' : w.IsGluedBy a' (w.gluing D c.index c.value y))
    (hy : ∀ l, D.P.root (c.index l) ∈ P.simpleRoots → y l = algebraMap k _ (ξ l)) :
    Nonempty ((x : (squareRootGerbe L).obj) ⟶ b) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨e, χ, he, hχ, -⟩ := exists_equiv_specialLinear hG hα hP
  obtain ⟨z, hz, h⟩ := exists_pointMatrix_gluing w e he hα hχ U hD c hξ
  have hk : Function.Bijective (algebraMap k a.borel.algebra) := by
    have (p : (bunStack X (hopfGroup k H)).obj) (h : p = a.groupPoint)
        (h' : Function.Bijective (algebraMap k ((bunStack X (hopfGroup k H)).p.obj p))) :
        Function.Bijective (algebraMap k a.borel.algebra) := by
      subst h
      exact h'
    exact this _ hx hxk
  let f : a.borel.algebra →ₐ[k] a'.borel.algebra :=
    (Algebra.ofId k _).comp (AlgEquiv.ofBijective (Algebra.ofId k _) hk).symm.toAlgHom
  -- the characters between two diagonal entries
  have hs (i j : Fin (m + 1)) (hij : i ≤ j) :
      ∃ s : Multiset Λ, (∀ β ∈ s, β ∈ P.simpleRoots) ∧ s.sum = χ i - χ j := by
    induction j using Fin.induction with
    | zero => exact ⟨0, by simp, by rw [Fin.le_zero_iff.1 hij, sub_self, Multiset.sum_zero]⟩
    | succ j ih =>
      obtain rfl | hij := hij.eq_or_lt
      · exact ⟨0, by simp, by rw [sub_self, Multiset.sum_zero]⟩
      · obtain ⟨s, hs, h⟩ := ih (Fin.le_castSucc_iff.2 hij)
        refine ⟨α j ::ₘ s, fun β hβ ↦ ?_, ?_⟩
        · obtain rfl | hβ := Multiset.mem_cons.1 hβ
          · exact hα.range_eq ▸ Set.mem_range_self j
          · exact hs β hβ
        · rw [Multiset.sum_cons, h, ← hχ]
          abel
  have hglue : w.curve.GluesSame (w.gluing D c.index c.value fun l ↦ algebraMap k _ (ξ l))
      (w.gluing D c.index c.value y) := by
    obtain ⟨N, hN, hNz, hγ⟩ := h (R := a'.borel.algebra) (y := fun l ↦ algebraMap k _ (ξ l))
      fun _ _ ↦ rfl
    obtain ⟨N', hN', hNz', hγ'⟩ := h hy
    let t (i : Fin (m + 1)) : w.curve.Aˣ := Units.map w.point (toUnits (ofAdd (χ i)))
    have ht (i j) : ((t i / t j : w.curve.Aˣ) : w.curve.A) = w.point (ofAdd (χ i - χ j)) := by
      rw [← map_div, ← map_div, ← ofAdd_sub]
      rfl
    obtain ⟨p, q, hpq, h⟩ := exists_unipotent_of_superdiagonal (t := t) (e := z)
      (fun i l hil a ↦ by
        obtain ⟨s, hs, hsχ⟩ := hs i _ hil.le
        obtain ⟨x, x', y, y', h₁, h₂⟩ := exists_eq_section_mul_add w hG hθω hF hX hs
          (hα.range_eq ▸ Set.mem_range_self l) (hz l) a
        refine ⟨x, x', y, y', ?_, ?_⟩
        · rw [ht, ← hsχ, h₁]
        · rw [ht, h₂, hsχ, ← hχ l, sub_add_sub_cancel]) hN hN' hNz hNz'
    refine gluesSame_of_pointMatrix e hpq ?_
    rw [hγ, hγ']
    exact h
  obtain ⟨μ⟩ := ha.nonempty_groupPoint_hom ha' f (by
    rw [TorusFrame.pointsMap_gluing]
    convert hglue using 2
    exact funext fun l ↦ f.commutes _)
  exact nonempty_hom_of_point hxk hb (eqToHom hx ≫ μ ≫ eqToHom hba.symm)

end MainEquivalence

end
