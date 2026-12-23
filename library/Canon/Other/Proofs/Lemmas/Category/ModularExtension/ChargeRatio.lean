import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalSummand
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddPairing
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.TwistRatio

/-!
# The ratio of the central charges of two extensions

Let two minimal modular extensions `M'`, `M` of a super-modular category `B` map to commuting
images in a category `Q`, the second one with inverted twists, and let `L` be the algebra of `Q`
gluing the two copies of `B`. A local module over `L` on a pair of odd objects exists, and its
multiplicities intertwine the actions of `B` on the two odd sectors: the central charges differ by
the twist of that local module.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe v u v₁ u₁

open CentralAlgebra (centralOf)
open FreeModule

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]

namespace MinimalModularExtension

variable (M : MinimalModularExtension B)

/-- The dual of a simple object outside the image of `B` is outside it. -/
theorem not_essImage_dualClass {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) {m : SimpleClass M.carrier}
    (hm : ¬ M.incl.essImage m.rep) :
    ¬ M.incl.essImage (GrothendieckRing.dualClass ℂ m).rep := by
  let := M.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hf.simple
  have hfM := M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ f)
  have := hfM.simple
  obtain ⟨i⟩ := SimpleClass.rep_mk (M.incl.obj f)
  simp only [M.essImage_iff_centralizes hfc hall] at hm ⊢
  refine fun hc => hm (hfM.centralizes_of_hopfLinkScalar_eq hpos _ ?_)
  have h := map_sMatrix_conj (RingHom.id ℂ) (RingHom.id ℂ) (sMatrix ℂ M.carrier) (fun _ _ => rfl)
    (SimpleClass.mk (M.incl.obj f)) m
  simp only [RingHom.id_apply, sMatrix, Matrix.of_apply] at h
  rw [hopfLinkScalar_congr i (Iso.refl m.rep), hopfLinkScalar_congr i (Iso.refl _),
    hopfLinkScalar_comm (M.incl.obj f) m.rep, hopfLinkScalar_comm (M.incl.obj f),
    hopfLinkScalar_of_centralizes ℂ hc, hfM.qdim_eq_one hpos, mul_one, qdim_dualClass] at h
  obtain ⟨r, -, hr⟩ := hpos.exists_qdim_eq m.rep
  simpa [hr] using congrArg (starRingEnd ℂ) h

end MinimalModularExtension

variable (M' M : MinimalModularExtension B) {Q : Type u₁} [Category.{v₁} Q] [Abelian Q]
  [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q]
  [BraidedCategory Q] [RibbonCategory Q] [IsFusionCategory ℂ Q]
  (J' : M'.carrier ⥤ Q) [J'.Monoidal] [J'.Additive] (J : M.carrier ⥤ Q) [J.Monoidal] [J.Additive]
  (eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
  (heqv : ∀ p, Nonempty ((eqv p).rep ≅ J'.obj p.1.rep ⊗ J.obj p.2.rep))

include heqv

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B]
  [BraidedCategory Q] [RibbonCategory Q] [J'.Monoidal] [J.Monoidal] in
/-- Multiplicities in a product of images of two extensions are products of multiplicities. -/
theorem MinimalModularExtension.multiplicity_obj_tensor_obj (X : M'.carrier) (Y : M.carrier)
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) :
    multiplicity ℂ (J'.obj X ⊗ J.obj Y) (eqv p) =
      multiplicity ℂ X p.1 * multiplicity ℂ Y p.2 := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M'.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass M'.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass M.carrier)
  let := Fintype.ofFinite (SimpleClass M'.carrier)
  have hbase : ∀ a b, multiplicity ℂ (J'.obj a.rep ⊗ J.obj b.rep) (eqv p) =
      if (a, b) = p then 1 else 0 := fun a b => by
    rw [← multiplicity_congr ℂ (heqv (a, b)).some, multiplicity_simple, SimpleClass.mk_rep]
    simp only [eqv.apply_eq_iff_eq]
  rw [show multiplicity ℂ (J'.obj X ⊗ J.obj Y) (eqv p) =
      multiplicity ℂ ((J' ⋙ tensorRight (J.obj Y)).obj X) (eqv p) from rfl,
    multiplicity_map (k := ℂ) (J' ⋙ tensorRight (J.obj Y)) X,
    Finset.sum_eq_single p.1]
  · refine congrArg _ ?_
    change multiplicity ℂ ((J ⋙ tensorLeft (J'.obj p.1.rep)).obj Y) (eqv p) = _
    rw [multiplicity_map (k := ℂ) (J ⋙ tensorLeft (J'.obj p.1.rep)) Y, Finset.sum_eq_single p.2]
    · change _ * multiplicity ℂ (J'.obj p.1.rep ⊗ J.obj p.2.rep) (eqv p) = _
      rw [hbase, if_pos rfl, mul_one]
    · intro b _ hb
      change _ * multiplicity ℂ (J'.obj p.1.rep ⊗ J.obj b.rep) (eqv p) = _
      rw [hbase, if_neg (fun h => hb (congrArg Prod.snd h)), mul_zero]
    · simp
  · intro a _ ha
    change _ * multiplicity ℂ ((J ⋙ tensorLeft (J'.obj a.rep)).obj Y) (eqv p) = _
    rw [multiplicity_map (k := ℂ) (J ⋙ tensorLeft (J'.obj a.rep)) Y, Finset.sum_eq_zero,
      mul_zero]
    intro b _
    change _ * multiplicity ℂ (J'.obj a.rep ⊗ J.obj b.rep) (eqv p) = _
    rw [hbase, if_neg (fun h => ha (congrArg Prod.fst h)), mul_zero]
  · simp

variable (L : Q) [MonObj L] [IsCommMonObj L] (hL : (RibbonCategory.twist L).hom = 𝟙 L)

open scoped Classical in
include hL in
/-- A simple pair of odd objects generates a local module over the gluing algebra whose twist is
the ratio of the central charges of the two extensions. -/
theorem MinimalModularExtension.exists_local_idempotent_and_charge_ratio
    {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    [Fintype (SimpleClass B)]
    (htwist : letI := M.ribbon; letI := M'.ribbon; ∀ p,
      twistScalar ℂ (eqv p).rep = twistScalar ℂ p.1.rep * (twistScalar ℂ p.2.rep)⁻¹)
    (hsep : IsSeparableAlgebraObject L) [ExactPairing L L] {t : L ⟶ 𝟙_ Q}
    (hp : ε_ L L = μ[L] ≫ t)
    (hlink : letI := M.ribbon; letI := M'.ribbon; ∀ p,
      hopfLinkScalar ℂ (eqv p).rep L =
        ∑ b : SimpleClass B, hopfLinkScalar ℂ p.1.rep (M'.incl.obj b.rep) *
          starRingEnd ℂ (hopfLinkScalar ℂ p.2.rep
            (M.incl.obj (GrothendieckRing.dualClass ℂ b).rep)))
    (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
      M'.incl.essImage p.1.rep ∧ M.incl.essImage p.2.rep)
    (hglue : ∀ b : B, Nonempty ((⟨J'.obj (M'.incl.obj b)⟩ : FreeModule (centralOf L)) ≅
      ⟨J.obj (M.incl.obj b)⟩)) :
    letI := M.ribbon; letI := M'.ribbon
    ∃ (p : SimpleClass M'.carrier × SimpleClass M.carrier),
      ¬ M'.incl.essImage p.1.rep ∧ ¬ M.incl.essImage p.2.rep ∧
      (∃ e : (⟨(eqv p).rep⟩ : FreeModule (centralOf L)) ⟶ ⟨(eqv p).rep⟩,
        e ≫ e = e ∧ AbsorbsMonodromy e ∧ e.map ≠ 0) ∧
      multiplicativeCentralCharge M'.carrier =
        twistScalar ℂ (eqv p).rep * multiplicativeCentralCharge M.carrier := by
  let := M.ribbon
  let := M'.ribbon
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M'.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass M'.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass M.carrier)
  let := Fintype.ofFinite (SimpleClass M'.carrier)
  let := Fintype.ofFinite (SimpleClass Q)
  -- a pair of odd objects linked with `L`
  obtain ⟨x, m₀, hx, hm₀, hxo, hmo, hne⟩ := M.exists_odd_pairing_ne_zero M' hf hfc hM hM'
  obtain ⟨ix⟩ := SimpleClass.rep_mk x
  obtain ⟨im⟩ := SimpleClass.rep_mk m₀
  set p : SimpleClass M'.carrier × SimpleClass M.carrier :=
    (SimpleClass.mk x, GrothendieckRing.dualClass ℂ (SimpleClass.mk m₀))
  have hp1 : ¬ M'.incl.essImage p.1.rep := fun h => hxo (Functor.essImage.ofIso ix h)
  have hp2 : ¬ M.incl.essImage p.2.rep := M.not_essImage_dualClass hf hfc hall hM
    fun h => hmo (Functor.essImage.ofIso im h)
  have hopf : hopfLinkScalar ℂ (eqv p).rep L ≠ 0 := by
    rw [hlink]
    refine fun h => hne ((Finset.sum_congr rfl fun b _ => ?_).trans h)
    have := M.simple_obj_incl (GrothendieckRing.dualClass ℂ b).rep
    obtain ⟨ib⟩ := SimpleClass.rep_mk (M.incl.obj (GrothendieckRing.dualClass ℂ b).rep)
    have h := map_sMatrix_conj (RingHom.id ℂ) (RingHom.id ℂ) (sMatrix ℂ M.carrier) (fun _ _ => rfl)
      (SimpleClass.mk (M.incl.obj (GrothendieckRing.dualClass ℂ b).rep)) p.2
    simp only [RingHom.id_apply, sMatrix, Matrix.of_apply, p,
      GrothendieckRing.dualClass_dualClass] at h
    rw [hopfLinkScalar_congr ib (Iso.refl _), hopfLinkScalar_congr ib im] at h
    rw [hopfLinkScalar_comm p.2.rep, h, hopfLinkScalar_congr ix (Iso.refl _),
      hopfLinkScalar_comm x]
  obtain ⟨e, hee, hea, he0⟩ := exists_local_idempotent hL hsep hp hopf
  refine ⟨p, hp1, hp2, ⟨e, hee, hea, he0⟩, ?_⟩
  -- the underlying object of the local module
  obtain ⟨U, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split _ e.map
    ((comp_map e e).symm.trans (congrArg Hom.map hee))
  let N : SimpleClass M'.carrier → SimpleClass M.carrier → ℕ :=
    fun x m => multiplicity ℂ U (eqv (x, m))
  refine M.multiplicativeCentralCharge_eq_of_twist_ratio M' hf hfc hall hM hM' N ?_ _ ?_ ?_
  · -- `U` is not zero
    have hU : ¬ Limits.IsZero U := fun h => he0 (by rw [← hri, h.eq_of_tgt r 0, Limits.zero_comp])
    obtain ⟨s, hs⟩ : ∃ s, multiplicity ℂ U s ≠ 0 := by
      obtain ⟨n, g, hg, ⟨j⟩⟩ := exists_iso_biproduct U
      rcases n with _ | n
      · exact absurd ((Limits.IsZero.iff_id_eq_zero _).2 (by
          rw [← j.hom_inv_id, show j.hom = 0 from Limits.biproduct.hom_ext _ _ (fun a => a.elim0),
            Limits.zero_comp])) hU
      · refine ⟨SimpleClass.mk (g 0), ?_⟩
        rw [multiplicity_eq_card ℂ j]
        exact Finset.card_ne_zero.2 ⟨0, by simp⟩
    exact ⟨(eqv.symm s).1, (eqv.symm s).2, by simpa [N] using hs⟩
  · intro x' m' h
    rw [show N x' m' = multiplicity ℂ U (eqv (x', m')) from rfl, multiplicity_eq_finrank_hom,
      ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero] at h
    obtain ⟨a, ha⟩ := h
    have hai : (a ≫ i) ≫ e.map ≠ 0 := fun h0 => ha (by
      have h1 := congrArg (· ≫ r) h0
      simpa [← hri, reassoc_of% hir, hir] using h1)
    have hai' : a ≫ i ≠ 0 := fun h0 => hai (by rw [h0, Limits.zero_comp])
    -- it is a constituent of the product with a constituent of `L`
    have hmul : multiplicity ℂ ((eqv p).rep ⊗ L) (eqv (x', m')) ≠ 0 := by
      rw [multiplicity_eq_finrank_hom, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨a ≫ i, hai'⟩
    rw [show (eqv p).rep ⊗ L = (tensorLeft (eqv p).rep).obj L from rfl,
      multiplicity_map (k := ℂ)] at hmul
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
    obtain ⟨q, rfl⟩ := eqv.surjective s
    obtain ⟨hLs, hZs⟩ := mul_ne_zero_iff.1 hs
    obtain ⟨hq1, hq2⟩ := hsupp q hLs
    change multiplicity ℂ ((eqv p).rep ⊗ (eqv q).rep) (eqv (x', m')) ≠ 0 at hZs
    rw [multiplicity_congr ℂ (((heqv p).some ⊗ᵢ (heqv q).some) ≪≫
      ⟨tensorμ _ _ _ _, tensorδ (J'.obj p.1.rep) (J.obj p.2.rep) (J'.obj q.1.rep) (J.obj q.2.rep),
        by simp, by simp⟩ ≪≫
        (Functor.Monoidal.μIso J' p.1.rep q.1.rep ⊗ᵢ Functor.Monoidal.μIso J p.2.rep q.2.rep)),
      M'.multiplicity_obj_tensor_obj M J' J eqv heqv] at hZs
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hZs
    obtain ⟨a', ⟨ia⟩⟩ := hq1
    obtain ⟨c', ⟨ic⟩⟩ := hq2
    rw [multiplicity_congr ℂ (β_ _ _ ≪≫ whiskerRightIso ia.symm _)] at h1
    rw [multiplicity_congr ℂ (β_ _ _ ≪≫ whiskerRightIso ic.symm _)] at h2
    have htw := hea.twistScalar_eq (k := ℂ) hL (a ≫ i) hai
    rw [htwist] at htw
    refine ⟨fun hc => hp1
        ((M'.essImage_iff_of_multiplicity_ne_zero hf hfc hall hM' a' _ _ h1).1 hc),
      fun hc => hp2 ((M.essImage_iff_of_multiplicity_ne_zero hf hfc hall hM c' _ _ h2).1 hc), ?_⟩
    rw [← htw, inv_mul_cancel_right₀ (twistScalar_ne_zero _)]
  · intro b x' m'
    obtain ⟨θ⟩ := hglue b.rep
    obtain ⟨j⟩ := nonempty_tensor_iso_of_iso θ e i r hir hri
    have h := congrFun (multiplicity_congr ℂ j) (eqv (x', m'))
    rw [show J'.obj (M'.incl.obj b.rep) ⊗ U = (tensorLeft _).obj U from rfl,
      multiplicity_map (k := ℂ),
      show J.obj (M.incl.obj b.rep) ⊗ U = (tensorLeft _).obj U from rfl,
      multiplicity_map (k := ℂ), ← eqv.sum_comp, ← eqv.sum_comp] at h
    simp only [Fintype.sum_prod_type] at h
    have e1 : ∀ y n, multiplicity ℂ ((tensorLeft (J'.obj (M'.incl.obj b.rep))).obj (eqv (y, n)).rep)
        (eqv (x', m')) =
        multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x' * multiplicity ℂ n.rep m' := fun y n => by
      change multiplicity ℂ (J'.obj (M'.incl.obj b.rep) ⊗ (eqv (y, n)).rep) (eqv (x', m')) = _
      rw [multiplicity_congr ℂ (whiskerLeftIso _ (heqv (y, n)).some ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Functor.Monoidal.μIso J' _ _) _),
        M'.multiplicity_obj_tensor_obj M J' J eqv heqv]
    have e2 : ∀ y n, multiplicity ℂ ((tensorLeft (J.obj (M.incl.obj b.rep))).obj (eqv (y, n)).rep)
        (eqv (x', m')) =
        multiplicity ℂ y.rep x' * multiplicity ℂ (M.incl.obj b.rep ⊗ n.rep) m' := fun y n => by
      change multiplicity ℂ (J.obj (M.incl.obj b.rep) ⊗ (eqv (y, n)).rep) (eqv (x', m')) = _
      rw [multiplicity_congr ℂ (whiskerLeftIso _ (heqv (y, n)).some ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (Functor.Monoidal.μIso J _ _)),
        M'.multiplicity_obj_tensor_obj M J' J eqv heqv]
    simp only [e1, e2, multiplicity_simple, SimpleClass.mk_rep] at h
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simpa [N, mul_comm] using h

end Canon
