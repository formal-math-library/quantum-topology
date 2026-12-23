import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.HandleLoops
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenTorus
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Toric
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.TwistCoordinates

/-!
# The toric code and the mapping class groups of all closed surfaces

The mapping class group of the standard surface of genus `n + 1` acts on the classes of maps to the
circle modulo two, and so permutes the basis of a tensor power of the coend of the toric code. After
a Fourier transform of the second coordinates the inverses of the twists about the cycles of the
handles act by the operators of the coend.

## Main results

* `StatementNotions.exists_toricRepresentation`
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidRep TensorCat TensorCat.VecG Surface
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

/-- The projective action of the permutations of the basis of a tensor power on its points,
conjugated by the Fourier transform of the second coordinates. -/
def toricAction (n : ℕ) : Equiv.Perm (tensorPow toricCoend n).ι →*
    LinearEquiv.ProjGenLinGroup (ZMod 3)
      (𝟙_ (VecG (ZMod 3) (toCocycle toricThree)) ⟶ tensorPow toricCoend n) :=
  MonoidHom.mk' (fun σ => QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _)
    (atAll toricHalf n ≪≫ permute deg_toricCoend σ ≪≫ (atAll toricHalf n).symm))) fun σ τ => by
      rw [← mk_homCongr_trans, permute_mul]
      simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The action of an automorphism that is conjugate to a permutation. -/
theorem toricAction_eq {n : ℕ} {σ : Equiv.Perm (tensorPow toricCoend n).ι}
    {z : tensorPow toricCoend n ≅ tensorPow toricCoend n}
    (h : z ≪≫ atAll toricHalf n = atAll toricHalf n ≪≫ permute deg_toricCoend σ) :
    toricAction n σ = QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _) z) := by
  change QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _) (atAll toricHalf n ≪≫
    permute deg_toricCoend σ ≪≫ (atAll toricHalf n).symm)) = _
  rw [← Iso.trans_assoc, ← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The permutations of the basis act faithfully. -/
theorem toricAction_injective (n : ℕ) : Function.Injective (toricAction n) := by
  intro σ τ h
  let Ψ := atAll toricHalf n
  let z := fun σ => Ψ ≪≫ permute deg_toricCoend σ ≪≫ Ψ.symm
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    (h : QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _) (z σ)) =
      QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _) (z τ)))
  ext p
  let v : 𝟙_ (VecG (ZMod 3) (toCocycle toricThree)) ⟶ tensorPow toricCoend n :=
    ofMat (.of fun _ q => if p = q then 1 else 0) fun _ q h =>
      absurd (deg_tensorPow deg_toricCoend n q).symm h
  have hz : ∀ ρ, (𝟙 _ ≫ v ≫ Ψ.inv) ≫ (z ρ).hom = (v ≫ (permute deg_toricCoend ρ).hom) ≫ Ψ.inv :=
    fun ρ => by simp [z]
  have h1 := hc (v ≫ Ψ.inv)
  rw [Linear.homCongr_apply, Linear.homCongr_apply, Iso.refl_inv, hz, hz, Units.smul_def,
    ← Linear.smul_comp, cancel_mono] at h1
  have h2 := congrArg (fun f => mat f PUnit.unit (τ p)) h1
  have h3 : ∀ ρ : Equiv.Perm (tensorPow toricCoend n).ι,
      mat (v ≫ (permute deg_toricCoend ρ).hom) PUnit.unit (τ p) =
        if p = ρ.symm (τ p) then 1 else 0 := fun ρ =>
    (mat_comp_mono _ _ (degPreserving_tensorPow deg_toricCoend ρ) _ _ _).trans (mul_one _)
  rw [h3, mat_smul_apply, h3, τ.symm_apply_apply, if_pos rfl] at h2
  by_contra h4
  rw [if_neg fun h5 => h4 (σ.eq_symm_apply.1 h5), mul_zero] at h2
  exact absurd h2 one_ne_zero

/-- **The action of the mapping class group** of the standard surface of genus `n + 1` for the toric
code. The inverses of the twists about the cycles of the handles go to the operators, and the kernel
is that of the action on the classes of maps to the circle modulo two. -/
theorem exists_toricRepresentation (n : ℕ) :
    ∃ (ρ : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))) →*
        LinearEquiv.ProjGenLinGroup (ZMod 3)
          (𝟙_ (VecG (ZMod 3) (toCocycle toricThree)) ⟶ tensorPow toricCoend (n + 1)))
      (U : Set (standard (n + 1))) (a b d e : Fin (n + 1) → Set (standard (n + 1))),
      FurtherTheory.IsHandleCycles U a b d e ∧
        let Acts (γ : Set (standard (n + 1)))
            (z : tensorPow toricCoend (n + 1) ≅ tensorPow toricCoend (n + 1)) : Prop :=
          (∃ s, IsDehnTwist (standardOrientation (n + 1)) ∅ γ s) ∧
            ∀ s, IsDehnTwist (standardOrientation (n + 1)) ∅ γ s →
              ρ s⁻¹ = QuotientGroup.mk (Linear.homCongr (ZMod 3) (Iso.refl _) z)
        (∀ j : Fin n, Acts (a j.succ) (atPair (coendMonodromyIso toricThree ≪≫
          (coendTwistIso toricThree ⊗ᵢ coendTwistIso toricThree)) n j.rev)) ∧
        (∀ j, Acts (b j) (atFactor
          (toricFourier ≪≫ coendTwistIso toricThree ≪≫ toricFourier.symm) (n + 1) j.rev)) ∧
        (∀ j, Acts (d j) (atFactor (coendTwistIso toricThree) (n + 1) j.rev)) ∧
        (∀ j, Acts (e j) (atFactor (coendTwistIso toricThree) (n + 1) j.rev)) ∧
        ∀ s, ρ s = 1 ↔ modTwoAction (standardOrientation (n + 1)) s = 1 := by
  obtain ⟨U, a, b, d, e, h, ht⟩ := exists_isHandleCycles_standard (n + 1)
  obtain ⟨ν, hde, hb, ha⟩ := exists_handleCoordinates (o := standardOrientation (n + 1))
    h.isHandleCurves (fun j => ht j _ (by simp)) fun j => ht j _ (by simp)
  let N := ν.trans (toricCoordinates (n + 1)).symm
  let π := N.permCongrHom.toMonoidHom.comp (modTwoAction (standardOrientation (n + 1)))
  have hN : ∀ v, toricCoordinates (n + 1) (N v) = ν v := fun v => Equiv.apply_symm_apply _ _
  have hπ : ∀ s v, π s (N v) = N (modTwoAction _ s v) := fun s v =>
    congrArg (fun w => N (modTwoAction _ s w)) (N.symm_apply_apply v)
  refine ⟨(toricAction (n + 1)).comp π, U, a, b, d, e, h,
    fun j => ⟨ht j.succ _ (by simp), fun s hs => toricAction_eq (atPair_join_toric fun p => ?_)⟩,
    fun j => ⟨ht j _ (by simp), fun s hs => toricAction_eq (atFactor_fourier_toric fun p => ?_)⟩,
    fun j => ⟨ht j _ (by simp), fun s hs => toricAction_eq (atFactor_twist_toric fun p => ?_)⟩,
    fun j => ⟨ht j _ (by simp), fun s hs => toricAction_eq (atFactor_twist_toric fun p => ?_)⟩,
    fun s => (map_eq_one_iff _ (toricAction_injective _)).trans (map_eq_one_iff N.permCongrHom
      N.permCongrHom.injective)⟩
  all_goals
    obtain ⟨v, rfl⟩ := N.surjective p
    rw [hπ, hN, hN]
  exacts [ha j s hs v, hb j s hs v, hde j s (.inl hs) v, hde j s (.inr hs) v]

end StatementNotions

end
