import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalPairs

/-!
# Torsors under a central subgroup

Let `K = Spec C` be a central subgroup of `G = Spec B` and `G ⟶ Q = Spec A` a torsor under `K`.
Pairs of points of `G` with one image in `Q` are points of `K × G`, so the functions form a pushout;
the torsor is flat, and when `K` is smooth points of `Q` lift étale locally.

## Main results

* `SatakeTheory.MainEquivalence.isPushout_of_isTorsor`: the pushout.
* `SatakeTheory.MainEquivalence.flat_groupFunctionMap`
* `SatakeTheory.MainEquivalence.exists_etale_groupFunctionMap`
-/

universe u

open CategoryTheory Limits DerivedGeometry TensorProduct WithConv RightComodule
open RightComodule.IsAlgebraCoaction

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {A B C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] {φ : A →ₐc[k] B} {i : B →ₐc[k] C}

/-- **A torsor under a central subgroup**: pairs of points with one image are points with an
element of the subgroup. -/
theorem isPushout_of_isTorsor
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g) {m j : B →ₐc[k] C ⊗[k] B}
    (hm : ∀ b, m b = i.toCoalgHom.toLinearMap.rTensor B (Coalgebra.comul b))
    (hj : ∀ b, j b = 1 ⊗ₜ b) :
    IsPushout (CommAlgCat.ofHom (φ : A →ₐ[k] B)) (CommAlgCat.ofHom (φ : A →ₐ[k] B))
      (CommAlgCat.ofHom (m : B →ₐ[k] C ⊗[k] B)) (CommAlgCat.ofHom (j : B →ₐ[k] C ⊗[k] B)) := by
  have hl (T : CommAlgCat.{u} k) (z : C →ₐ[k] T) (y : B →ₐ[k] T) (b : B) :
      Algebra.TensorProduct.lift z y (fun _ _ => Commute.all _ _) (m b) =
        (isAlgebraCoaction_subgroupCoaction i).act y (toConv z) b := by
    have e : (toConv y * toConv (z.comp (i : B →ₐ[k] C)) : WithConv (B →ₐ[k] T)) =
        toConv (z.comp (i : B →ₐ[k] C)) * toConv y :=
      (congrArg Units.val (hc T (HopfAlgebra.Points.ofAlgHom k C z)
        (HopfAlgebra.Points.ofAlgHom k B y)).eq).symm
    refine Eq.trans ?_ (DFunLike.congr_fun ((act_subgroupCoaction i y
      (HopfAlgebra.Points.ofAlgHom k C z)).trans (congrArg WithConv.ofConv e)) b).symm
    rw [hm, AlgHom.convMul_apply]
    induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
      rfl
  have w (a : A) : m (φ a) = j (φ a) := by
    have e := (hl (CommAlgCat.of k (C ⊗[k] B)) Algebra.TensorProduct.includeLeft
      Algebra.TensorProduct.includeRight (φ a)).trans
        (act_algebraMap _ h.isInvariantOver _ _ (⟨φ a, a, rfl⟩ : (φ : A →ₐ[k] B).range))
    exact (DFunLike.congr_fun Algebra.TensorProduct.lift_includeLeft_includeRight _).symm.trans
      (e.trans (hj _).symm)
  have hs (s : PushoutCocone (CommAlgCat.ofHom (φ : A →ₐ[k] B)) (CommAlgCat.ofHom (φ : A →ₐ[k] B)))
      (r : (φ : A →ₐ[k] B).range) :
      s.inr.hom (algebraMap _ B r) = s.inl.hom (algebraMap _ B r) := by
    obtain ⟨_, a, rfl⟩ := r
    exact (congrArg (fun f => f.hom a) s.condition).symm
  refine ⟨⟨CommAlgCat.hom_ext (AlgHom.ext w)⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s =>
    CommAlgCat.ofHom (Algebra.TensorProduct.lift (h.translation _ _ (hs s)).ofConv
      s.inr.hom fun _ _ => Commute.all _ _)) (fun s => ?_) (fun s => ?_) fun s f h₁ h₂ => ?_⟩⟩
  · refine CommAlgCat.hom_ext (AlgHom.ext fun b => (hl _ _ _ b).trans ?_)
    exact DFunLike.congr_fun (h.act_translation _ _ (hs s)) b
  · refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    refine (congrArg (Algebra.TensorProduct.lift (h.translation _ _ (hs s)).ofConv s.inr.hom
      fun _ _ => Commute.all _ _) (hj b)).trans ?_
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  · have h₂' (b : B) : f.hom (1 ⊗ₜ b) = s.inr.hom b :=
      (congrArg f.hom (hj b)).symm.trans (congrArg (fun f => f.hom b) h₂)
    let z : C →ₐ[k] s.pt := f.hom.comp Algebra.TensorProduct.includeLeft
    have hf : f.hom = Algebra.TensorProduct.lift z s.inr.hom fun _ _ => Commute.all _ _ := by
      refine Algebra.TensorProduct.ext' fun c b => ?_
      rw [Algebra.TensorProduct.lift_tmul, ← h₂' b]
      exact (congrArg f.hom (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])).trans
        (map_mul f.hom (c ⊗ₜ[k] (1 : B)) ((1 : C) ⊗ₜ[k] b))
    have hz : toConv z = h.translation _ _ (hs s) := h.eq_translation (hs s) (AlgHom.ext fun b =>
      (hl _ z s.inr.hom b).symm.trans ((DFunLike.congr_fun hf (m b)).symm.trans
        (congrArg (fun f => f.hom b) h₁)))
    exact CommAlgCat.hom_ext (hz ▸ hf)

/-- Functions over the ground ring. -/
def functionIso (X : CommAlgCat.{u} k) : X ≅ CommAlgCat.of k (k ⊗[k] X) :=
  CommAlgCat.isoMk (Algebra.TensorProduct.lid k X).symm

/-- Maps of functions over the ground ring. -/
theorem functionIso_naturality {X Y : CommAlgCat.{u} k} (f : X ⟶ Y) :
    f ≫ (functionIso Y).hom = (functionIso X).hom ≫ groundTensorMap (CommAlgCat.of k k) f :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    simp [functionIso])

/-- A torsor is flat over its base. -/
theorem flat_groupFunctionMap (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range) :
    (groupFunctionMap φ).hom.toRingHom.Flat := by
  have := h.faithfullyFlat
  have h₁ : (algebraMap (φ : A →ₐ[k] B).range B).Flat :=
    RingHom.flat_algebraMap_iff.2 inferInstance
  have h₂ := (RingHom.Flat.of_bijective (f := (φ : A →ₐ[k] B).rangeRestrict.toRingHom)
    ⟨fun a b e => hφ (congrArg Subtype.val e), (φ : A →ₐ[k] B).rangeRestrict_surjective⟩).comp h₁
  have e : groupFunctionMap φ = (functionIso (CommAlgCat.of k A)).inv ≫
      CommAlgCat.ofHom (φ : A →ₐ[k] B) ≫ (functionIso (CommAlgCat.of k B)).hom := by
    rw [functionIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  exact (RingHom.Flat.of_bijective (Algebra.TensorProduct.lid k A).bijective).comp
    (h₂.comp (RingHom.Flat.of_bijective (Algebra.TensorProduct.lid k B).symm.bijective))

/-- The points of the base of a smooth torsor lift étale locally. -/
theorem exists_etale_groupFunctionMap [Infinite k] [Algebra.Smooth k C] (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range) :
    ∃ (T : CommAlgCat.{u} k) (g : CommAlgCat.of k (k ⊗[k] B) ⟶ T),
      (groupFunctionMap φ ≫ g).hom.toRingHom.Etale ∧
        (groupFunctionMap φ ≫ g).hom.toRingHom.FaithfullyFlat := by
  let e : A ≃ₐ[k] (φ : A →ₐ[k] B).range := AlgEquiv.ofInjective (φ : A →ₐ[k] B) hφ
  obtain ⟨T, f, x, hf, hf', hx⟩ := h.exists_etale_point (T := CommAlgCat.of k (k ⊗[k] A))
    ((functionIso (CommAlgCat.of k A)).hom.hom.comp (e.symm : _ →ₐ[k] A))
  have hg : groupFunctionMap φ ≫ (functionIso (CommAlgCat.of k B)).inv ≫
      CommAlgCat.ofHom x = f := by
    rw [← cancel_epi (functionIso (CommAlgCat.of k A)).hom,
      ← reassoc_of% (functionIso_naturality (CommAlgCat.ofHom (φ : A →ₐ[k] B))),
      Iso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun a => (hx (e a)).trans
      (congrArg (fun a => f.hom ((functionIso (CommAlgCat.of k A)).hom.hom a))
        (e.symm_apply_apply a)))
  exact ⟨T, _, hg.symm ▸ hf, hg.symm ▸ hf'⟩

end SatakeTheory.MainEquivalence
