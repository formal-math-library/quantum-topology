import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily
import Canon.Lemmas.MainEquivalence.Chart.RootWeights
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Gluing by exponentials of root derivations

Let a torsor on a curve be glued from trivial torsors over two charts by a point of the torus. If it
is twisted by exponentials of root derivations, it is glued by the product of the root elements and
this point.

## Main results

* `SatakeTheory.CoarseFunctor.expWord_mapTrivialisation`: words of exponentials are translations.
* `SatakeTheory.CoarseFunctor.isGluedBy_twist`: the twisted families.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct ClassicalLanglands.BunG
open HopfAlgebra.AffineTorsor (translateLeft unit translateLeft_translateLeft)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type u}
  [Fintype ι] [DecidableEq ι] [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- **Words of exponentials of root derivations** translate a trivialisation by the inverse of the
product of the root elements. -/
theorem expWord_mapTrivialisation {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P) {n : ℕ} (i : Fin n → ι) (b : Fin n → B)
    {L : Fin n → B × nilpotentDerivations P} (hL : ∀ j, (scale (L j).1 (L j).2).1 =
      (cellDerivation D σ (0, Pi.single (i j) (-b j))).1) :
    (expWord (List.ofFn L)).mapTrivialisation σ =
      translateLeft (List.ofFn fun j ↦ D.x (i j) (b j)).prod⁻¹ σ := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, inv_one, AffineTorsor.translateLeft_one]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    have h := ih (fun j ↦ i j.succ) (fun j ↦ b j.succ) fun j ↦ hL j.succ
    have h₁ := expHom_mapTrivialisation D σ (hL 0)
    have h₂ : (expWord (L 0 :: List.ofFn fun j ↦ L j.succ)).mapTrivialisation σ =
        (expHom (scale (L 0).1 (L 0).2)).mapTrivialisation
          ((expWord (List.ofFn fun j ↦ L j.succ)).mapTrivialisation σ) := rfl
    have h₃ (g : Points k H B) : pointsMap k H (AlgHom.id k B) g = g :=
      Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)
    rw [h₂, h, AffineTorsor.Hom.mapTrivialisation_translateLeft, h₁, translateLeft_translateLeft,
      h₃, ← D.x_inv, List.prod_cons, mul_inv_rev]

omit [CharZero k] [DecidableEq ι] in
/-- Derivations over the base are multiplied by functions on the base as their coordinates. -/
theorem cellDerivation_smul {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P) (b : B) (x : (Λ →+ B) × (ι → B)) :
    (cellDerivation D σ (b • x)).1 = algebraMap B P b • (cellDerivation D σ x).1 := by
  have h := (show IsTorsorDerivation _ _ _ from (cellDerivation D σ x).2).smul b
  rw [smul_zero] at h
  refine eq_of_toConv_comp_eq (σ := σ) (Subtype.property _) h ?_
  refine (toConv_leftDerivation_comp σ (D.tangent B (b • x))).trans
    (WithConv.ext (LinearMap.ext fun a ↦ ?_))
  have h' := congrArg (fun g ↦ algebraMap B P b * g.ofConv a)
    (toConv_leftDerivation_comp σ (D.tangent B x))
  refine Eq.trans ?_ h'.symm
  rw [map_smul]
  simp only [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]
  | tmul y z => simp [mul_assoc]

variable {C : TwoChartCurve k} {T₀ : TwoChartTorsor H C k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} {t : Multiplicative Λ →* C.A}

/-- **Families twisted by exponentials of root derivations** are glued by the product of the root
elements. -/
theorem isGluedBy_twist (hT : translateLeft (overlapPoint D t k) (T₀.ι₁.mapTrivialisation τ₁) =
      T₀.ι₀.mapTrivialisation τ₀) {n : ℕ} (i : Fin n → ι) (f : Fin n → C.A)
    {η : Fin n → nilpotentDerivations T₀.P} (hη : ∀ j, (η j).1 =
      (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (0, Pi.single (i j) (-1 ⊗ₜ f j))).1)
    {R : Type u} [CommRing R] [Algebra k R] (T₁ : TwoChartTorsor H C R)
    (q : TwoChartTorsor.Hom (Algebra.ofId k R) T₀ T₁) (x : Fin n → R) :
    (T₁.twist (paramExp q η x)).IsGluedBy
      ((List.ofFn fun j ↦ D.x (i j) (x j ⊗ₜ[k] f j)).prod * overlapPoint D t R) := by
  let σ := T₀.ι₀.mapTrivialisation τ₀
  have hpush (j : Fin n) : (pushNilpotent q.homOverlap (η j)).1 =
      (cellDerivation D (q.homOverlap.mapTrivialisation σ) (0, Pi.single (i j) (-1 ⊗ₜ f j))).1 := by
    refine IsTorsorDerivation.ext_of_apply q.homOverlap (e := AffineTorsor.Hom.id T₁.P) (d := 0)
      (pushNilpotent q.homOverlap (η j)).2.1 (Subtype.property _) fun a ↦ ?_
    rw [pushNilpotent_apply, hη, apply_cellDerivation]
    refine congrArg (fun x ↦ (cellDerivation D _ (0, x)).1 _) (funext fun l ↦ ?_)
    by_cases h : l = i j
    · subst h
      simp
    · simp [h]
  have hθ : (paramExp q η x).mapTrivialisation (q.homOverlap.mapTrivialisation σ) =
      translateLeft (List.ofFn fun j ↦ D.x (i j) (x j ⊗ₜ[k] f j)).prod⁻¹
        (q.homOverlap.mapTrivialisation σ) := by
    rw [paramExp, paramWord, List.map_ofFn]
    refine expWord_mapTrivialisation D _ i _ fun j ↦ ?_
    refine (congrArg (algebraMap _ T₁.P (x j ⊗ₜ 1) • ·) (hpush j)).trans ?_
    rw [← cellDerivation_smul]
    refine congrArg (fun x ↦ (cellDerivation D _ x).1) (Prod.ext (smul_zero _) (funext fun l ↦ ?_))
    by_cases h : l = i j
    · subst h
      simp
    · simp [h]
  have h₀ : T₁.ι₀.mapTrivialisation (q.hom₀.mapTrivialisation τ₀) =
      q.homOverlap.mapTrivialisation σ :=
    AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ (DFunLike.congr_fun q.comm₀ (τ₀.toAlgHom a)).symm)
  have h₁ : T₁.ι₁.mapTrivialisation (q.hom₁.mapTrivialisation τ₁) =
      q.homOverlap.mapTrivialisation (T₀.ι₁.mapTrivialisation τ₁) :=
    AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ (DFunLike.congr_fun q.comm₁ (τ₁.toAlgHom a)).symm)
  have hid (g : Points k H (R ⊗[k] C.A)) : pointsMap k H (AlgHom.id k _) g = g :=
    Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)
  have ht : pointsMap k H (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k C.A))
      (overlapPoint D t k) = overlapPoint D t R := by
    refine (D.map_tor _ _).trans (congrArg D.tor (MonoidHom.ext fun x ↦ ?_))
    simp
  have h₂ := (q.homOverlap.mapTrivialisation_translateLeft _ _).symm.trans
    (congrArg q.homOverlap.mapTrivialisation hT)
  rw [ht, ← h₁] at h₂
  refine ⟨q.hom₀.mapTrivialisation τ₀, q.hom₁.mapTrivialisation τ₁, .trans ?_ h₀.symm⟩
  rw [← translateLeft_translateLeft]
  have h₃ := (paramExp q η x).mapTrivialisation_translateLeft (overlapPoint D t R)
    (T₁.ι₁.mapTrivialisation (q.hom₁.mapTrivialisation τ₁))
  rw [hid, h₂] at h₃
  refine (congrArg _ (h₃.symm.trans hθ)).trans
    ((translateLeft_translateLeft (U := T₁.P) _ _ _).trans ?_)
  rw [mul_inv_cancel, AffineTorsor.translateLeft_one]

end SatakeTheory.CoarseFunctor
