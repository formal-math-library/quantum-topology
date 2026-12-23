import Canon.Other.Proofs.Lemmas.Category.Center.Factorizable
import Canon.Other.Proofs.Lemmas.Category.Center.PairProjective
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Category.SphericalDimension

/-!
# A trivial Müger centre forces a non-zero dimension

Over every field a ribbon fusion category with split simple objects and trivial Müger centre has
non-zero dimension, and so an invertible S-matrix. The unit of the centre is pair-projective, so
the evaluations, moved past each object, reach every natural transformation of the identity.
Reaching the projection to the unit says that a combination of the columns of loop scalars is a
coordinate vector, and pairing it with the squares of the dimensions gives `1` on one side and a
multiple of the dimension on the other.

## Main statements

* `Canon.sphericalDim_ne_zero_of_hasTrivialMuegerCentre`: the dimension is not zero.
* `Canon.isUnit_sMatrix_of_hasTrivialMuegerCentre`: the S-matrix is invertible.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

section Loop

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [BraidedCategory C] [PivotalCategory C]

omit [Abelian C] [MonoidalPreadditive C] in
open DrinfeldCenter in
/-- The pivotal coevaluation into a pair of dual objects, moved past an object and evaluated, is
the loop of the dual round that object. -/
theorem pivotalCoevaluation_crossing (S T : C) :
    pivotalCoevaluation S ▷ T ≫
        (crossing ((ofBraided C).obj (Sᘁ : C) ⊗ (ofBraidedInv C).obj S) (ε_ S (Sᘁ : C))).app T =
      (λ_ T).hom ≫ rightPartialTrace (Sᘁ : C) ((β_ T (Sᘁ : C)).hom ≫ (β_ (Sᘁ : C) T).hom) := by
  let S' : C := Sᘁ
  have hinv : (β_ T (S' ⊗ S)).inv ≫ (α_ T S' S).inv ≫ (β_ T S').hom ▷ S =
      (α_ S' S T).hom ≫ S' ◁ (β_ T S).inv ≫ (α_ S' T S).inv := by
    rw [Iso.inv_comp_eq, BraidedCategory.braiding_tensor_right_hom]
    simp
  rw [← loopRight_pivotal]
  change pivotalCoevaluation S ▷ T ≫ ((α_ S' S T).hom ≫ S' ◁ (β_ T S).inv ≫ (α_ S' T S).inv ≫
      (β_ S' T).hom ▷ S ≫ (α_ T S' S).hom) ≫ T ◁ ε_ S (Sᘁ : C) ≫ (ρ_ T).hom =
    (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ pivotalCoevaluation S ≫ (α_ T S' S).inv ≫
      ((β_ T S').hom ≫ (β_ S' T).hom) ▷ S ≫ (α_ T S' S).hom ≫ T ◁ ε_ S (Sᘁ : C) ≫ (ρ_ T).hom
  simp only [Category.assoc, comp_whiskerRight]
  rw [← reassoc_of% hinv, BraidedCategory.braiding_inv_naturality_left_assoc]
  simp [braiding_inv_tensorUnit_right]

end Loop

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

variable {C} in
include k in
/-- With a trivial Müger centre every monomorphism of the centre into the pairing object
splits. -/
theorem isSplitMono_pairingObj (hC : HasTrivialMuegerCentre C) ⦃J : DrinfeldCenter C⦄
    (i : J ⟶ DrinfeldCenter.pairingObj C) [Mono i] : IsSplitMono i := by
  cases nonempty_fintype (SimpleClass C)
  have hsep : ∀ ⦃T : DrinfeldCenter C⦄ (g : T ⟶ J),
      (∀ s, g ≫ i ≫ biproduct.π (DrinfeldCenter.pairingSummand C) s = 0) → g = 0 := fun T g hg =>
    zero_of_comp_mono i <| biproduct.hom_ext _ _ fun s =>
      (Category.assoc _ _ _).trans ((hg s).trans zero_comp.symm)
  obtain ⟨r, hr⟩ := DrinfeldCenter.IsPairProjective.exists_sum_comp_eq_id_of_unit
    (DrinfeldCenter.isPairProjective_unit k hC) (fun s : SimpleClass C => (s.repᘁ : C))
    (fun s => s.rep) (fun s => i ≫ biproduct.π _ s) hsep
  refine ⟨⟨⟨∑ s, biproduct.π (DrinfeldCenter.pairingSummand C) s ≫ r s, ?_⟩⟩⟩
  rw [Preadditive.comp_sum, ← hr]
  exact Finset.sum_congr rfl fun s _ => (Category.assoc _ _ _).symm

open DrinfeldCenter in
/-- The dimension of a ribbon fusion category with split simple objects and trivial Müger centre
is not zero, over any field. -/
theorem sphericalDim_ne_zero_of_hasTrivialMuegerCentre (hC : HasTrivialMuegerCentre C) :
    sphericalDim k C ≠ 0 := by
  classical
  intro h0
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  have hN : ∑ t : SimpleClass C, qdim k t.rep ^ 2 = 0 := by
    convert h0 using 1
    unfold sphericalDim
    congr!
  have hs := isSplittingFamily_simpleRep k (C := C)
  obtain ⟨e₁⟩ := SimpleClass.rep_mk (𝟙_ C)
  set u := SimpleClass.mk (𝟙_ C)
  obtain ⟨η, hη⟩ := hs.exists_natTrans (F := tensorLeft (𝟙_ C)) (G := 𝟭 C)
    fun t => (if t = u then (1 : k) else 0) • (λ_ t.rep).hom
  obtain ⟨f, hf⟩ := (bijective_crossing_pairingCounit k hC
    (fun _ i _ => isSplitMono_pairingObj k hC i) (𝟙_ C)).2 η
  have hcomp : ∀ s, ∃ c : k,
      f ≫ (biproduct.π (pairingSummand C) s).f = c • pivotalCoevaluation s.rep := fun s => by
    let g := f ≫ (biproduct.π (pairingSummand C) s).f
    let E := tensorLeftHomEquiv (𝟙_ C) (s.repᘁ : C) ((s.repᘁ)ᘁ : C) s.rep
    obtain ⟨c, hc⟩ := hs.exists_smul s
      ((PivotalCategory.pivotalIso s.rep).hom ≫ (ρ_ _).inv ≫ E.symm g)
    refine ⟨c, (E.apply_symm_apply g).symm.trans ?_⟩
    have h : E.symm g = (ρ_ _).hom ≫ (c • (PivotalCategory.pivotalIso s.rep).inv) := by
      rw [← Category.comp_id (PivotalCategory.pivotalIso s.rep).inv, ← Linear.comp_smul, ← hc]
      simp
    rw [h]
    simp [E, tensorLeftHomEquiv, pivotalCoevaluation, unitors_inv_equal]
  choose c hc using hcomp
  have hcol : ∀ t : SimpleClass C,
      ∑ s, c s * loopScalar k t.rep (s.repᘁ : C) = if t = u then 1 else 0 := fun t => by
    have hsum : f = ∑ s, (c s • pivotalCoevaluation s.rep) ≫
        (biproduct.ι (pairingSummand C) s).f := by
      refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => congrArg (· ≫ _) (hc s))
      have htot : ∑ s, (biproduct.π (pairingSummand C) s).f ≫
          (biproduct.ι (pairingSummand C) s).f = 𝟙 (pairingObj C).1 :=
        (Functor.map_sum (forget C) _ _).symm.trans
          (congrArg (fun g => g.f) (IsBilimit.total (biproduct.isBilimit (pairingSummand C))))
      exact ((Category.comp_id f).symm.trans (congrArg (f ≫ ·) htot.symm)).trans
        ((Preadditive.comp_sum _ _ _).trans
          (Finset.sum_congr rfl fun s _ => (Category.assoc _ _ _).symm))
    have hι : ∀ s, (biproduct.ι (pairingSummand C) s).f ▷ t.rep ≫
        (crossing (pairingObj C) (pairingCounit C)).app t.rep =
        (crossing (pairingSummand C s) (ε_ s.rep (s.repᘁ : C))).app t.rep := fun s => by
      have hε : (biproduct.ι (pairingSummand C) s).f ≫ pairingCounit C =
          ε_ s.rep (s.repᘁ : C) := by
        have hπ : ∀ r, (biproduct.ι (pairingSummand C) s ≫ biproduct.π (pairingSummand C) r).f ≫
            ε_ r.rep (r.repᘁ : C) = (biproduct.ι (pairingSummand C) s).f ≫
              (biproduct.π (pairingSummand C) r).f ≫ ε_ r.rep (r.repᘁ : C) := fun r =>
          Category.assoc _ _ _
        refine Eq.trans (Preadditive.comp_sum _ _ _) ?_
        refine (Finset.sum_congr rfl fun r _ => (hπ r).symm).trans ?_
        rw [Finset.sum_eq_single s]
        · rw [biproduct.ι_π_self]; exact Category.id_comp _
        · intro r _ hrs
          rw [biproduct.ι_π_ne _ hrs.symm]; exact zero_comp
        · simp
      exact (whiskerRight_comp_crossing _ _ _).trans
        (congrArg (fun φ => (crossing (pairingSummand C s) φ).app t.rep) hε)
    have hterm : ∀ s, ((c s • pivotalCoevaluation s.rep) ≫
        (biproduct.ι (pairingSummand C) s).f) ▷ t.rep ≫
          (crossing (pairingObj C) (pairingCounit C)).app t.rep =
        (c s * loopScalar k t.rep (s.repᘁ : C)) • (λ_ t.rep).hom := fun s => by
      have h1 := pivotalCoevaluation_crossing s.rep t.rep
      rw [rightPartialTrace_monodromy k, Linear.comp_smul, Category.comp_id] at h1
      refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg ((c s • pivotalCoevaluation s.rep) ▷ t.rep ≫ ·) (hι s)).trans ?_
      refine (congrArg (· ≫ _) (MonoidalLinear.smul_whiskerRight _ _ _)).trans ?_
      exact (Linear.smul_comp _ _ _ _ _ _).trans
        ((congrArg (c s • ·) h1).trans (smul_smul _ _ _))
    have h := (hη t).symm.trans (congrArg (fun φ => NatTrans.app φ t.rep) hf).symm
    change _ = f ▷ t.rep ≫ (crossing (pairingObj C) (pairingCounit C)).app t.rep at h
    rw [hsum] at h
    have h' := h.trans ((congrArg (· ≫ _) (sum_whiskerRight _ _ _)).trans
      ((Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun s _ => hterm s).trans
        Finset.sum_smul.symm)))
    refine (smul_left_injective k (fun h0 => id_nonzero t.rep ?_) h').symm
    exact (cancel_epi (λ_ t.rep).hom).1 ((Category.comp_id _).trans (h0.trans comp_zero.symm))
  have horth : ∀ s : SimpleClass C,
      ∑ t : SimpleClass C, qdim k t.rep * hopfLinkScalar k t.rep (s.repᘁ : C) = 0 := fun s => by
    obtain ⟨σ, ⟨e⟩⟩ := exists_dualClass k s
    simp only [← hopfLinkScalar_congr (k := k) (Iso.refl _) e]
    by_cases hu : σ = u
    · subst hu
      rw [← hN]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hopfLinkScalar_congr (k := k) (Iso.refl _) e₁, hopfLinkScalar_unit_right, sq]
    · by_contra hne
      obtain ⟨e'⟩ := hasTrivialMuegerCentre_iff_simple.1 hC σ.rep inferInstance
        (muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k σ hne)
      exact hu (SimpleClass.eq_of_iso (e' ≪≫ e₁.symm))
  refine one_ne_zero (α := k) ?_
  calc (1 : k) = ∑ t : SimpleClass C, qdim k t.rep ^ 2 *
        ∑ s, c s * loopScalar k t.rep (s.repᘁ : C) := by
        simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [qdim_congr (k := k) e₁, qdim_tensorUnit, one_pow]
    _ = ∑ s, c s * ∑ t : SimpleClass C, qdim k t.rep * hopfLinkScalar k t.rep (s.repᘁ : C) := by
        simp only [Finset.mul_sum, hopfLinkScalar_eq_loopScalar_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    _ = 0 := by simp only [horth, mul_zero, Finset.sum_const_zero]

/-- The S-matrix of a ribbon fusion category with split simple objects and trivial Müger centre
is invertible, over any field. -/
theorem isUnit_sMatrix_of_hasTrivialMuegerCentre (hC : HasTrivialMuegerCentre C) :
    IsUnit (sMatrix k C) :=
  (isUnit_sMatrix_iff k).2 ⟨by
    convert sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC using 2
    unfold sphericalDim
    congr!, hC⟩

end Canon
