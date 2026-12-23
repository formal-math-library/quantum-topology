import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IdleLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelEquations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# Where two families of points of the affine Grassmannian agree

Two points of the affine Grassmannian over an algebra agree exactly when their loops differ by an
arc.  This is a closed condition, given by finitely many equations.

## Main results

* `SatakeTheory.OneLabel.FramedChain.exists_hom_iff`: points that agree.
* `SatakeTheory.MainEquivalence.cutOut_agree`: the locus where two families of points agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement SatakeTheory.OneLabel
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

namespace SatakeTheory.OneLabel.FramedChain

/-- The map of algebras that a map of framed chains lifts. -/
theorem base_eq_of_isHomLift {P Q : FramedChain k H 1} (φ : P.base ⟶ Q.base) (f : P ⟶ Q)
    (hf : (framedChains k H 1).p.IsHomLift φ f) : Hom.base f = φ :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ (framedChains k H 1).p P Q φ f hf).symm

/-- **Two points of the affine Grassmannian agree** when their loops differ by an arc. -/
theorem exists_hom_iff {R : CommAlgCat.{u} k} {g h : Fin 1 → LoopGroup k H R} :
    (∃ f : (⟨R, g⟩ : FramedChain k H 1) ⟶ ⟨R, h⟩, (framedChains k H 1).p.IsHomLift (𝟙 R) f) ↔
      (h 0)⁻¹ * g 0 ∈ (ArcGroup.toLoopGroup k H R).range := by
  have e : (DiscChange.ofUnit (𝟙 R) 1).loops H (g 0) = g 0 := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
  constructor
  · rintro ⟨f, hf⟩
    have := Hom.isArc f 0
    rwa [base_eq_of_isHomLift (𝟙 R) f hf, e] at this
  · intro hg
    let f : Hom ⟨R, g⟩ ⟨R, h⟩ := ⟨𝟙 R, fun i => by
      rw [Subsingleton.elim i 0]
      rwa [← e] at hg⟩
    exact ⟨f, IsHomLift.map (framedChains k H 1).p
      (f : (⟨R, g⟩ : FramedChain k H 1) ⟶ ⟨R, h⟩)⟩

/-- The equations for two points to agree over other algebras. -/
theorem exists_equations_agree (ρ : MatrixRealisation k H) {R : CommAlgCat.{u} k}
    {P Q : (framedChains k H 1).obj} (hP : (framedChains k H 1).p.obj P = R)
    (hQ : (framedChains k H 1).p.obj Q = R) :
    ∃ t : Finset R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (P' Q' : (framedChains k H 1).obj)
      (f : P ⟶ P') (g : Q ⟶ Q'), (framedChains k H 1).p.IsHomLift φ f →
      (framedChains k H 1).p.IsHomLift φ g →
      ((∃ f : P' ⟶ Q', (framedChains k H 1).p.IsHomLift (𝟙 S) f) ↔ ∀ x ∈ t, φ.hom x = 0) := by
  obtain ⟨R₀, x⟩ := P
  obtain ⟨R₁, y⟩ := Q
  obtain rfl : R₀ = R := hP
  obtain rfl : R₁ = R₀ := hQ
  have ht := finite_levelEquations (ρ := ρ) ((y 0)⁻¹ * x 0) 0
  refine ⟨ht.toFinset, fun S φ P' Q' f g hf hg => ?_⟩
  obtain ⟨S₀, x'⟩ := P'
  obtain ⟨S₁, y'⟩ := Q'
  obtain rfl : S₀ = S := IsHomLift.codomain_eq (framedChains k H 1).p φ f
  obtain rfl : S₁ = S₀ := IsHomLift.codomain_eq (framedChains k H 1).p φ g
  obtain ⟨a, ha⟩ := Hom.isArc f 0
  obtain ⟨b, hb⟩ := Hom.isArc g 0
  rw [base_eq_of_isHomLift φ f hf] at ha
  rw [base_eq_of_isHomLift φ g hg] at hb
  have e : (y' 0)⁻¹ * x' 0 = ArcGroup.toLoopGroup k H S₁ b *
      (DiscChange.ofUnit φ 1).loops H ((y 0)⁻¹ * x 0) * ArcGroup.toLoopGroup k H S₁ a⁻¹ := by
    rw [map_inv, ha, hb, map_mul, map_inv]
    group
  refine exists_hom_iff.trans ?_
  rw [← hasLevel_zero_iff (ρ := ρ), e, hasLevel_mul_loops_mul_iff]
  refine ⟨fun h r hr => ?_, fun h => ⟨fun l p q n hn => h _ (ht.mem_toFinset.2
    ⟨l, p, q, n, hn, Or.inl rfl⟩), fun l p q n hn => h _ (ht.mem_toFinset.2
    ⟨l, p, q, n, hn, Or.inr rfl⟩)⟩⟩
  obtain ⟨l, p, q, n, hn, rfl | rfl⟩ := ht.mem_toFinset.1 hr
  · exact h.1 l p q n hn
  · exact h.2 l p q n hn

end SatakeTheory.OneLabel.FramedChain

namespace SatakeTheory.MainEquivalence

/-- **The locus where two families of points of the affine Grassmannian agree** is cut out by
equations. -/
theorem cutOut_agree [Algebra.FiniteType k H] {W : ClassicalPrestack k}
    (u v : W.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory) :
    CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, (framedChains k H 1).p.IsHomLift (𝟙 (W.p.obj w)) f}
      (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w,
        (framedChains k H 1).p.IsHomLift (𝟙 (W.p.obj w)) f}) := by
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  refine cutOut_avoiding fun a => ?_
  obtain ⟨t, ht⟩ := FramedChain.exists_equations_agree ρ (u.w_obj a) (v.w_obj a)
  exact ⟨t, fun b φ => ht _ (W.p.map φ) _ _ (u.map φ) (v.map φ) inferInstance inferInstance⟩

end SatakeTheory.MainEquivalence

end
