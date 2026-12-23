import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.FormalSection.ConnectionFirstOrder

/-!
# The transport of the formal section of a connection to first order

To a point close to `a` modulo an ideal of square zero with first order coordinates `c j` the
formal section of derivatives transports a point `p` over `(a, v)` to the point with the values
`p^* s + ∑ c j p^* (∇_j s)`.

## Main definitions

* `LanglandsSpectral.specCoefficient`: an element of an algebra as a function on an open of its
  spectrum.
* `LanglandsSpectral.TangentFrame.combination`: the point with given first order coordinates.

## Main results

* `LanglandsSpectral.IsConnectionSection.lineValue_transportPoint`: the values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry DeRhamCrystal AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.SchemeTorsor (lineValue)

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {B : Type u} [CommRing B] [Algebra k B] {χ : UnitChart A B}

section Scaled

variable {n : ℕ} (G : TangentFrame χ n) {T : Type u} [CommRing T] [Algebra k T]

/-- An element of square zero as a map from the dual numbers. -/
abbrev scaleEps (x : T) (hx : x * x = 0) : k[ε] →ₐ[k] T :=
  DualNumber.lift ⟨(Algebra.ofId k T, x), hx, fun _ => Commute.all _ _⟩

/-- An element of square zero as a map from the dual numbers over the algebra. -/
abbrev scaleEval (x : T) (hx : x * x = 0) : T[ε] →ₐ[k] T :=
  DualNumber.lift ⟨(AlgHom.id k T, x), hx, fun _ => Commute.all _ _⟩

namespace TangentFrame

variable [IsCommMonObj A]

/-- The point with first order coordinates `c`. -/
def combination (c : Fin n → T) (hc : ∀ i, c i * c i = 0) (s : Finset (Fin n)) : closeUnit A T :=
  ∏ i ∈ s, pullClose (scaleEval (c i) (hc i)) (G.point T i)

end TangentFrame

end Scaled

/-- An element of an algebra as a function on an open of its spectrum. -/
abbrev specCoefficient {T : Type u} [CommRing T] [Algebra k T]
    (W : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) (x : T) :
    Γ(((Spec (.of T)).asOver (Spec (.of k))).left, W) :=
  (((Spec (.of T)).asOver (Spec (.of k))).left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of T)).inv x)

/-- It is multiplicative. -/
theorem specCoefficient_mul {T : Type u} [CommRing T] [Algebra k T]
    (W : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) (x y : T) :
    specCoefficient (k := k) W (x * y) =
      specCoefficient (k := k) W x * specCoefficient (k := k) W y :=
  (congrArg _ (map_mul (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom x y)).trans (map_mul _ _ _)

variable {F : InvariantFrame A} {G : TangentFrame χ F.rank}
  (hG : ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = (F.tangent i).1)
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {a : FrameDerivative F E.characterLine}
  {e₀ : V ⟶ E.tot} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) {Φ : E.Addition e₀}
  [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A]
  {S : Φ.FormalSection} (hS : IsConnectionSection G a S)

include hG he₀ hS in
/-- **The values of the transport along a combination of tangent vectors.** -/
theorem IsConnectionSection.lineValue_transportPoint {T : Type u} [CommRing T] [Algebra k T]
    (c : Fin F.rank → T) (hc : ∀ i j, c i * c j = 0) (R : Finset (Fin F.rank))
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b = lift ((p ≫ E.proj ≫ fst A V) * (G.combination c (fun i => hc i i) R).1)
      (p ≫ E.proj ≫ snd A V))
    (h : IsCloseFst T (p ≫ E.proj) b) :
    (∀ U, b.left ⁻¹ᵁ U = (p ≫ E.proj).left ⁻¹ᵁ U) ∧
      ∀ {U : (A ⊗ V).left.Opens} {W} (hW : W ≤ (p ≫ E.proj).left ⁻¹ᵁ U) (hW')
        (s : Γ(E.characterLine, U)),
        lineValue (S.transportPoint p b h) (W := W) hW' s =
          lineValue p hW s + ∑ j ∈ R, specCoefficient W (c j) * lineValue p hW (a.op j U s) := by
  induction R using Finset.induction_on generalizing b with
  | empty =>
    have e : b = p ≫ E.proj := by
      rw [hb]
      apply CartesianMonoidalCategory.hom_ext <;> simp [TangentFrame.combination]
    subst e
    refine ⟨fun U => rfl, fun {U W} hW hW' s => ?_⟩
    rw [Finset.sum_empty, add_zero,
      SchemeTorsor.lineValue_congr (S.transportPoint_self he₀ p h) hW' s]
  | insert i R hi ih =>
    let t := G.combination c (fun i => hc i i) R
    let b' := lift ((p ≫ E.proj ≫ fst A V) * t.1) (p ≫ E.proj ≫ snd A V)
    have h' : IsCloseFst T (p ≫ E.proj) b' := by
      refine ⟨?_, by simp [b']⟩
      rw [lift_fst, Category.assoc]
      have := (IsClose.refl (p ≫ E.proj ≫ fst A V)).mul (isClose_closeUnit t)
      rw [mul_one] at this
      exact this.symm
    obtain ⟨hpre, hval⟩ := ih b' rfl h'
    let q := S.transportPoint p b' h'
    have hq : q ≫ E.proj = b' := S.transportPoint_proj p b' h'
    let ψ := scaleEps (k := k) (c i) (hc i i)
    have hψ : ψ ε = c i := by simp [ψ]
    have hbt : b = tangentTranslate (dualPoint ψ) (F.tangent i) (q ≫ E.proj) := by
      rw [hb, hq, tangentTranslate, lift_fst, lift_snd, TangentFrame.combination,
        Finset.prod_insert hi, Submonoid.coe_mul]
      congr 1
      rw [mul_comm (pullClose _ _).1, ← mul_assoc]
      congr 1
      change algHomEquivSpec _ ≫ (G.point T i).1 = _
      rw [point_eq_dualPoint G hG, ← algHomEquivSpec_comp_assoc]
      congr 2
      exact DualNumber.algHom_ext (by simp [ψ, dualNumberMap])
    subst hbt
    have h₂ : IsCloseFst T (q ≫ E.proj)
        (tangentTranslate (dualPoint ψ) (F.tangent i) (q ≫ E.proj)) :=
      (hq.symm ▸ h'.symm).trans h
    have hm := hS.isMovedPoint_transportPoint hG he₀ i ψ q h₂
    have htr := S.transportPoint_trans he₀ p b' _ h' h₂ h
    refine ⟨fun U => by rw [preimage_tangentTranslate, hq, hpre], fun {U W} hW hW' s => ?_⟩
    have hWq : W ≤ (q ≫ E.proj).left ⁻¹ᵁ U := by rw [hq, hpre]; exact hW
    rw [SchemeTorsor.lineValue_congr htr.symm hW' s, hm.value hWq,
      movedValue_apply, hval hW hWq s, hval hW hWq (a.op i U s), Finset.sum_insert hi,
      epsOn, epsSection_dualPoint, hψ, mul_add, Finset.mul_sum, Finset.sum_eq_zero
        (f := fun j => specCoefficient W (c i) * (specCoefficient W (c j) *
          lineValue p hW (a.op j U (a.op i U s)))) fun j _ => by
          rw [← mul_assoc, ← specCoefficient_mul, hc i j, specCoefficient, map_zero, map_zero,
            zero_mul]]
    abel

end SatakeTheory.RankOne.LanglandsSpectral

end
