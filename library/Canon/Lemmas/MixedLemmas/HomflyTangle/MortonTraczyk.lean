/-
The theorem of Morton and Traczyk: the skein of oriented tangles is the skein of braids.
-/
import Canon.Homfly.SkeinTower
import Canon.Lemmas.FurtherTheory.HomflySkein.Faithful
import Canon.Lemmas.Homfly.SkeinLimit
import Canon.Lemmas.KazhdanWenzl.TLPlace
import Canon.Lemmas.MixedLemmas.HomflyTangle.StrandBeside

/-!
# The skein of braids and the skein of tangles

The braid group algebra on `n` strands modulo the HOMFLY relation `t σ - t⁻¹ σ⁻¹ = z` is isomorphic
to the algebra of endomorphisms of `n` upward points in the framed HOMFLY-PT skein category, for
`z = s - s⁻¹` not zero, any value of a kink and the value of a circle that belongs to it.  The class
of a braid goes to the class of this braid as a tangle, and a straight strand added to a braid goes
to a straight strand beside the tangle.

## Main results

* `MixedLemmas.skeinAlgebraEquiv`: the isomorphism.
* `MixedLemmas.skeinAlgebraEquiv_ofBraid`: its values at the braids.
* `MixedLemmas.skeinAlgebraEquiv_incl`: one more strand.
-/

open BraidRep CategoryTheory Homfly MonoidalCategory

noncomputable section

namespace MixedLemmas

variable {K : Type} [Field K] (t v s : Kˣ) {z δ : K} (hz : z = (s : K) - (↑s⁻¹ : K)) (hz0 : z ≠ 0)
  (hδ : z * δ = (↑v⁻¹ : K) - v)

/-- **The theorem of Morton and Traczyk.**  The skein algebra of braids is the algebra of
endomorphisms of upward points in the skein category of oriented tangles. -/
def skeinAlgebraEquiv (n : ℕ) : SkeinAlgebra K (t : K) z n ≃ₐ[K]
    End (tensorPow (SkeinCategory.obj t⁻¹ v z δ [false]) n) :=
  (SkeinAlgebra.heckeEquiv (t : K) z t.ne_zero t t.ne_zero z 1 (mul_comm _ _) (one_mul _)
    n).symm.trans (FurtherTheory.HomflySkein.heckeEquiv t⁻¹ v s hz hz0 hδ n)

/-- The class of a braid goes to the class of the braid as a tangle. -/
theorem skeinAlgebraEquiv_ofBraid {n : ℕ} (b : Braid.BraidGroup n) :
    skeinAlgebraEquiv t v s hz hz0 hδ n (SkeinAlgebra.ofBraid (t : K) z b) =
      End.of (rep (SkeinCategory.obj t⁻¹ v z δ [false]) n b).hom := by
  refine Eq.trans ?_ (heckeEnd_crossingHom t⁻¹ z _ (SkeinCategory.crossing_point t⁻¹ v z δ) n b)
  refine congrArg (heckeEnd t⁻¹ z _ (SkeinCategory.crossing_point t⁻¹ v z δ) n)
    ((AlgEquiv.symm_apply_eq _).2 ?_)
  refine DFunLike.congr_fun (Braid.BraidGroup.monoidHom_ext
    (φ := SkeinAlgebra.ofBraid (t : K) z)
    (ψ := (SkeinAlgebra.heckeEquiv (t : K) z t.ne_zero t t.ne_zero z 1 (mul_comm _ _) (one_mul _)
      n : HeckeAlgebraB K z 1 n →* _).comp (crossingHom t⁻¹ z n)) fun i => ?_) b
  rw [MonoidHom.comp_apply, crossingHom_σ]
  refine Eq.trans ?_ (map_smul (SkeinAlgebra.heckeEquiv (t : K) z t.ne_zero t t.ne_zero z 1
    (mul_comm _ _) (one_mul _) n) _ _).symm
  rw [SkeinAlgebra.heckeEquiv_T, smul_smul, Units.inv_mul, one_smul]

/-- A straight strand added to a braid goes to a straight strand on the right of the tangle. -/
theorem skeinAlgebraEquiv_incl (n : ℕ) (a : SkeinAlgebra K (t : K) z n) :
    skeinAlgebraEquiv t v s hz hz0 hδ (n + 1) (SkeinAlgebra.incl (t : K) z n.le_succ a) =
      KazhdanWenzl.conjEndAlgEquiv (k := K)
        (Semisimple.tensorPowSuccIso (SkeinCategory.obj t⁻¹ v z δ [false]) n).symm
        (KazhdanWenzl.whiskerRightAlgHom K _ (SkeinCategory.obj t⁻¹ v z δ [false])
          (skeinAlgebraEquiv t v s hz hz0 hδ n a)) := by
  refine DFunLike.congr_fun (SkeinAlgebra.algHom_ext _ _
    (f := (skeinAlgebraEquiv t v s hz hz0 hδ (n + 1)).toAlgHom.comp
      (SkeinAlgebra.incl (t : K) z n.le_succ))
    (g := ((KazhdanWenzl.conjEndAlgEquiv (k := K) (Semisimple.tensorPowSuccIso
      (SkeinCategory.obj t⁻¹ v z δ [false]) n).symm).toAlgHom.comp
        (KazhdanWenzl.whiskerRightAlgHom K _ (SkeinCategory.obj t⁻¹ v z δ [false]))).comp
          (skeinAlgebraEquiv t v s hz hz0 hδ n).toAlgHom) fun i => ?_) a
  refine (congrArg _ (SkeinAlgebra.incl_ofBraid_σ _ _ n.le_succ i)).trans
    ((skeinAlgebraEquiv_ofBraid t v s hz hz0 hδ _).trans (Eq.trans ?_ (congrArg (fun f =>
      (Semisimple.tensorPowSuccIso _ n).hom ≫ f ▷ _ ≫ (Semisimple.tensorPowSuccIso _ n).inv)
        (skeinAlgebraEquiv_ofBraid t v s hz hz0 hδ _)).symm))
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine (congrArg Iso.hom (rep_σ _ (n + 1) i.castSucc)).trans ?_
    refine Eq.trans ?_ (congrArg (fun f => (Semisimple.tensorPowSuccIso _ (n + 1)).hom ≫
      f ▷ _ ≫ (Semisimple.tensorPowSuccIso _ (n + 1)).inv) (congrArg Iso.hom (rep_σ _ n i)).symm)
    rw [gen_whiskerRight, Iso.hom_inv_id_assoc]

end MixedLemmas

end
