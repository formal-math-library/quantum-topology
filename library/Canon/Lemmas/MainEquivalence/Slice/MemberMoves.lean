import Canon.Lemmas.MainEquivalence.Slice.MovedMembers

/-!
# The multiplicative group acts on the members of a slice

The cocharacter of a slice acts on its bundle, so that the points `t` of the multiplicative group
move the members `(a, b)` to members `(t a, t⁻¹ b)`. The action is natural in the local system.

## Main results

* `MainEquivalence.FamilyAction.comp_move`: the action is natural.
* `MainEquivalence.SliceBundle.Member.exists_move`: the moved member.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

/-- Units are the points of the multiplicative group. -/
theorem exists_monoidHom_eq_zpow {B : Type u} [CommRing B] (v : Bˣ) :
    ∃ t : Multiplicative (ULift.{u} ℤ) →* B, ∀ i : ℤ, t (ofAdd ⟨i⟩) = (v ^ i : Bˣ) :=
  ⟨(Units.coeHom B).comp ((zpowersHom Bˣ v).comp
    (AddMonoidHom.toMultiplicative AddEquiv.ulift.toAddMonoidHom)), fun _ => rfl⟩

namespace FamilyAction

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing R''] [Algebra k R''] {T : TwoChartTorsor H C R} {U : TwoChartTorsor H C R'}
  {U' : TwoChartTorsor H C R''} {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} (W : FamilyAction T Λ)

/-- The unit acts trivially. -/
theorem one_move (φ : TwoChartTorsor.Hom f T U) : W.move 1 φ = φ := by
  refine TwoChartTorsor.Hom.ext ((congrArg (W.act₀.act · _) ?_).trans (W.act₀.one_act φ.map₀))
    ((congrArg (W.act₁.act · _) ?_).trans (W.act₁.one_act φ.map₁))
    ((congrArg (W.act.act · _) ?_).trans (W.act.one_act φ.map)) <;>
  simp only [MonoidHom.comp_one]

/-- Products act one after the other. -/
theorem mul_move (t t' : Multiplicative Λ →* R') (φ : TwoChartTorsor.Hom f T U) :
    W.move (t * t') φ = W.move t (W.move t' φ) := by
  refine TwoChartTorsor.Hom.ext ((congrArg (W.act₀.act · _) ?_).trans (W.act₀.mul_act _ _ φ.map₀))
    ((congrArg (W.act₁.act · _) ?_).trans (W.act₁.mul_act _ _ φ.map₁))
    ((congrArg (W.act.act · _) ?_).trans (W.act.mul_act _ _ φ.map)) <;>
  simp only [MonoidHom.comp_mul]

/-- The action is natural. -/
theorem comp_move (t : Multiplicative Λ →* R') (h : TwoChartTorsor.Hom g U U')
    (φ : TwoChartTorsor.Hom f T U) :
    h.comp (W.move t φ) = W.move ((g : R' →* R'').comp t) (h.comp φ) := by
  refine TwoChartTorsor.Hom.ext ((W.act₀.comp_act h.map₀ _ φ.map₀).trans
      (congrArg (W.act₀.act · _) (MonoidHom.ext fun a => (h.map_algebraMap₀ _).trans ?_)))
    ((W.act₁.comp_act h.map₁ _ φ.map₁).trans
      (congrArg (W.act₁.act · _) (MonoidHom.ext fun a => (h.map_algebraMap₁ _).trans ?_)))
    ((W.act.comp_act h.map _ φ.map).trans
      (congrArg (W.act.act · _) (MonoidHom.ext fun a => (h.map_algebraMap _).trans ?_)))
  all_goals exact congrArg _ ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl))

end FamilyAction

namespace SliceBundle.Member

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}
  {ρ ρ' ρ'' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (x : S.Member ρ)

/-- The image of a member under a composite. -/
theorem map_comp (m : ρ ⟶ ρ') (m' : ρ' ⟶ ρ'') : x.map (m ≫ m') = (x.map m).map m' := by
  have h := (restriction C ρ.toBunPoint).hom_comp (restriction C ρ'.toBunPoint)
    (restriction C ρ''.toBunPoint) m.toBunHom m'.toBunHom
  refine Member.ext rfl rfl (TwoChartTorsor.Hom.ext ?_ ?_ ?_)
  · exact congrArg (fun h => h.map₀.comp x.hom.map₀) h
  · exact congrArg (fun h => h.map₁.comp x.hom.map₁) h
  · exact congrArg (fun h => h.map.comp x.hom.map) h

private theorem map_hom_map₀ (m : ρ ⟶ ρ') : (x.map m).hom.map₀ =
    (((restriction C ρ.toBunPoint).hom (restriction C ρ'.toBunPoint) m.toBunHom).comp
      x.hom).map₀ :=
  rfl

private theorem map_hom_map₁ (m : ρ ⟶ ρ') : (x.map m).hom.map₁ =
    (((restriction C ρ.toBunPoint).hom (restriction C ρ'.toBunPoint) m.toBunHom).comp
      x.hom).map₁ :=
  rfl

private theorem map_hom_map (m : ρ ⟶ ρ') : (x.map m).hom.map =
    (((restriction C ρ.toBunPoint).hom (restriction C ρ'.toBunPoint) m.toBunHom).comp
      x.hom).map :=
  rfl

/-- Maps of local systems carry moved members to moved members. -/
theorem map_hom_eq_move {Λ : Type u} [AddCommGroup Λ] {W : FamilyAction S.torsor Λ}
    {t : Multiplicative Λ →* ρ.toBunPoint.algebra} {x y : S.Member ρ} (h : y.hom = W.move t x.hom)
    (m : ρ ⟶ ρ') :
    (y.map m).hom = W.move ((m.toBunHom.map.hom : _ →* _).comp t) (x.map m).hom := by
  have h' := W.comp_move t
    ((restriction C ρ.toBunPoint).hom (restriction C ρ'.toBunPoint) m.toBunHom) x.hom
  rw [← h] at h'
  exact TwoChartTorsor.Hom.ext
    ((map_hom_map₀ y m).trans ((congrArg (fun h => h.map₀) h').trans
      (congrArg (W.act₀.act _) (map_hom_map₀ x m).symm)))
    ((map_hom_map₁ y m).trans ((congrArg (fun h => h.map₁) h').trans
      (congrArg (W.act₁.act _) (map_hom_map₁ x m).symm)))
    ((map_hom_map y m).trans ((congrArg (fun h => h.map) h').trans
      (congrArg (W.act.act _) (map_hom_map x m).symm)))

/-- **The cocharacter moves the members of a slice.** -/
theorem exists_move (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W)
    (t : Multiplicative (ULift ℤ) →* ρ.toBunPoint.algebra) :
    ∃ y : S.Member ρ, y.hom = W.move t x.hom ∧ y.pos = t (ofAdd ⟨1⟩) * x.pos ∧
      y.neg = t (ofAdd ⟨-1⟩) * x.neg :=
  ⟨⟨_, _, W.move t x.hom, fun K hK => (x.isMember K hK).move hψ hD hV hW t⟩, rfl, rfl, rfl⟩

end SliceBundle.Member

end MainEquivalence
