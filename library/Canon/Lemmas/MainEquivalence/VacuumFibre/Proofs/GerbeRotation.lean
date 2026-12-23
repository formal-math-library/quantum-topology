import Canon.Lemmas.MainEquivalence.Atlas.Proofs.BundleRotation
import Canon.Lemmas.MainEquivalence.Centre.Proofs.GerbeAction
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.TorusCharacter
import Canon.Lemmas.MainEquivalence.VacuumFibre.RotationFactor

/-!
# The rotation of the atlas in the gerbe of square roots

A cocharacter of the torus multiplies the coordinates of a glued bundle by powers of a parameter.
This rotation lifts to the gerbe of square roots of the determinant line, and it ends at the action
of a central point if the cocharacter does.

## Main results

* `SatakeTheory.MainEquivalence.exists_rootSection_rotation`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsStatement ClassicalLanglands DerivedGeometry
  LaurentPolynomial
open Multiplicative (ofAdd)
open SatakeTheory.Parabolic (cocharacterPoint)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  {L : StackLine (bunStack X (hopfGroup k H))} (hG : IsReductive k H)
  (hZ : IsCentralPoint (centreMap P)) (hL : IsDetLine L) {θ : X.left.Modules}
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {κ Y : Type u} [AddCommGroup Y] {D : CellDatum k H κ Λ Y} (hD : D.torus = P.torus)
  {a : BunUnipotentPoint P.toBorelTorus X F} {n : ℕ} {j : Fin n → κ}
  (hj : ∀ q, D.P.root (j q) ∈ P.positiveRoots) {f : Fin n → w.curve.A}
  {x : Fin n → a.borel.algebra} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
  (ha : w.IsGluedBy a (w.gluing D j f x)) (l : Λ →+ ℤ)

include hG hD hj hx ha hθ hθω

/-- **The rotation of the atlas in the gerbe of square roots**: multiplication of the coordinates by
the powers of a parameter that a cocharacter gives comes from a map of square roots, and where the
cocharacter ends at a central point it is the action of this point. -/
theorem exists_rootSection_rotation {M : ModuleCat.{u} k} [Module.Invertible k M]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
      (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
        (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))) :
    let c : SquareRootPoint L := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a
    ∃ (b : (squareRootGerbe L).obj) (m s : c ⟶ b)
      (e : ((squareRootGerbe L).p.obj c)[T;T⁻¹] ≃ₐ[k] (squareRootGerbe L).p.obj b),
      (∀ r, ((squareRootGerbe L).p.map m).hom r = e (C r)) ∧
      (∀ q, ((squareRootGerbe L).p.map s).hom (x q) = e (.single (l (D.P.root (j q))) (x q))) ∧
      ∀ (ζ : kˣ) (z : 𝟙_ _ ⟶ centre P),
        (∀ β : Λ, pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z = ζ ^ l β) →
          ∃ τ : b ⟶ b, m ≫ τ = m ∧
            ((squareRootGerbe L).p.map τ).hom (e (T 1)) = (ζ : k) • e (T 1) ∧ s ≫ τ =
              (gerbeAction hZ (bunCentre_mem_lineStabiliser hZ · hL) (z, 1)).1.app c ≫ s := by
  obtain ⟨b, m, e, s, hm, hs, hcen⟩ := exists_hom_rotate w hG hZ hD hj hx ha l
  obtain ⟨r, hr, hr'⟩ := exists_forall_map_group_eq_smul F hG hL hθ hθω
  obtain ⟨q, hq, hqr⟩ := exists_isRotationFactor_zpow (i := i) hx m e hm l s _ hs r hr'
  let Q := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i
  let δ : Multiplicative ℤ →* b.borel.algebraˣ :=
    ((e : a.borel.algebra[T;T⁻¹] →* b.borel.algebra).comp (AddMonoidAlgebra.of _ ℤ)).toHomUnits
  replace hq : IsRotationFactor i b (e.toAlgHom.toMonoidHom.comp (cocharacterPoint l _))
    (δ (ofAdd q) * δ (ofAdd q)) := hq
  refine ⟨Q.obj b, Q.map m, Q.map s ≫ hq.rootMap, e, fun y => ?_, fun p => ?_, fun ζ z hz => ?_⟩
  · exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom m.group_map) y).trans (hm y)
  · have h : s.group.map ≫ 𝟙 _ = s.borel.map := (Category.comp_id _).trans s.group_map
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) (x p)).trans (hs p)
  have hζ : ζ ^ q = 1 := by
    classical
    rw [← hqr ζ ((zpowersHom kˣ ζ).comp l.toMultiplicative) fun _ => rfl]
    refine hr _ fun α hα => (hz α).symm.trans ?_
    obtain ⟨deg, -, hdeg, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
    rw [(QuotientAddGroup.eq_zero_iff α).2 (mem_closure_simpleRoots hdeg hα)]
    exact Units.ext (map_one (algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver _) ≫ z)))
  let d : b.borel.algebraˣ := Units.map (algebraMap k b.borel.algebra : k →* _) ζ * δ (ofAdd 1)
  have hd : d ^ q = δ (ofAdd q) := by
    rw [mul_zpow, ← map_zpow, hζ, map_one, one_mul, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  obtain ⟨f, hf, hf'⟩ := exists_algHom_laurent ((e : a.borel.algebra[T;T⁻¹] →ₐ[k] _).comp
    (IsScalarTower.toAlgHom k a.borel.algebra a.borel.algebra[T;T⁻¹])) d
  let g : b.borel.algebra ⟶ b.borel.algebra :=
    CommAlgCat.ofHom (f.comp (e.symm : b.borel.algebra →ₐ[k] _))
  have hg (y : a.borel.algebra[T;T⁻¹]) : g (e y) = f y := congrArg f (e.symm_apply_apply y)
  have hg₀ : m.borel.map ≫ g = m.borel.map := CommAlgCat.hom_ext (AlgHom.ext fun y => by
    change g (m.borel.map y) = m.borel.map y
    rw [hm, hg, hf]
    rfl)
  obtain ⟨τ, ⟨hτ, hi⟩, -⟩ := (bunUnipotentStack P.toBorelTorus X F).existsUnique_factor m m g hg₀
  replace hτ : τ.borel.map = g := hτ
  have hτT : τ.borel.map (e (T 1)) = (ζ : k) • e (T 1) := by
    rw [hτ, hg, hf', zpow_one, Algebra.smul_def]
    rfl
  have h₁ := hcen ζ z hz τ hi hτT
  have h₂ : s.borel.map ≫ τ.borel.map = s.borel.map := by
    have h : s.group.map ≫ τ.group.map = 𝟙 _ ≫ s.group.map := congrArg BunPoint.Hom.map h₁
    rw [s.group_map, τ.group_map] at h
    exact h.trans (Category.id_comp _)
  have h₃ : τ.borel.map (δ (ofAdd q) : b.borel.algebra) = δ (ofAdd q) := by
    rw [hτ]
    exact (hg (T q)).trans ((hf' q).trans (congrArg Units.val hd))
  refine ⟨Q.map τ, (Q.map_comp m τ).symm.trans (congrArg Q.map hi),
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom τ.group_map) (e (T 1))).trans hτT,
    hq.comp_rootMap s h₃ h₂ _ (h₁.trans (congrArg (· ≫ s.group) (Category.id_comp _).symm)) rfl⟩

end SatakeTheory.MainEquivalence

end
