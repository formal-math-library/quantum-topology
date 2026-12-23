/-
Schur's lemma along the glueing of a sphere of boxes to another surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TensorSchur

/-!
# Schur's lemma along a glueing

A natural map of a glued surface, one piece of which is a sphere of boxes, is the product of an
intertwiner of this sphere and a map of the other piece.

## Main results

* `FarTopology.ConformalBlocks.exists_gluedHom`: morphisms of the pieces lift to the glued surface.
* `FarTopology.ConformalBlocks.exists_isPairCompatible`: the factor of a natural map.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- A non-zero vector has a functional which does not vanish on it. -/
theorem exists_dual_ne_zero {K X : Type*} [Field K] [AddCommGroup X] [Module K X] {x : X}
    (h : x ≠ 0) : ∃ ψ : X →ₗ[K] K, ψ x ≠ 0 := by
  by_contra h0
  push Not at h0
  exact h ((Module.forall_dual_apply_eq_zero_iff K x).1 h0)

/-- Contraction commutes with maps of the first factor. -/
theorem contract_map {K A B Y : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup Y] [Module K Y] (φ : Y →ₗ[K] K) (f : A →ₗ[K] B)
    (z : A ⊗[K] Y) : contract φ (TensorProduct.map f LinearMap.id z) = f (contract φ z) := by
  induction z with
  | zero => simp
  | tmul x y => simp [contract_tmul]
  | add u v hu hv => simp [hu, hv]

variable {Λ : Type}

/-- A morphism of labelled surfaces carries the point `a` to `a'`. -/
def MapsPoint {A A' : Labeled Λ} (f : A ⟶ A') (a : A.toMarkedSurface.points)
    (a' : A'.toMarkedSurface.points) : Prop :=
  ∀ φ, Quot.mk _ φ = f.toMorphism.isotopyClass → φ.1 a = a'

/-- One diffeomorphism of the class decides where the points go. -/
theorem mapsPoint_of_mk {A A' : Labeled Λ} {f : A ⟶ A'} {a : A.toMarkedSurface.points}
    {a' : A'.toMarkedSurface.points}
    (φ : Morphism.MarkedDiffeo A.toMarkedSurface A'.toMarkedSurface)
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) (h : φ.1 a = a') : MapsPoint f a a' :=
  fun _ hψ => ((Morphism.mk_eq_mk_iff.1 (hψ.trans hφ.symm)).apply_eq a.2).trans h

/-- The identity fixes the points. -/
theorem mapsPoint_id (A : Labeled Λ) (a : A.toMarkedSurface.points) : MapsPoint (𝟙 A) a a :=
  mapsPoint_of_mk (f := 𝟙 A) ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ rfl rfl

variable [LabelSet Λ] {A B Z A' B' Z' : Labeled Λ} {a : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points}
  {a' : A'.toMarkedSurface.points} {b' : B'.toMarkedSurface.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A.toMarkedSurface B.toMarkedSurface a :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A.toMarkedSurface B.toMarkedSurface b :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A'.toMarkedSurface B'.toMarkedSurface a' :
        (A'.toMarkedSurface.union B'.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A'.toMarkedSurface B'.toMarkedSurface b' :
        (A'.toMarkedSurface.union B'.toMarkedSurface).surface.carrier))}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}
  {G' : (A'.toMarkedSurface.union B'.toMarkedSurface).Glueing (sumInl _ _ a') (sumInr _ _ b') c'
    Z'.toMarkedSurface}

/-- **Morphisms of the pieces lift** to a morphism of the glued surfaces. -/
theorem exists_gluedHom (h : IsPairLabelling G) (h' : IsPairLabelling G')
    (f : A ⟶ A') (g : B ⟶ B') (hf : MapsPoint f a a') (hg : MapsPoint g b b') :
    ∃ k : Z ⟶ Z',
      G.IsGluedMorphism G' (Morphism.sum f.toMorphism g.toMorphism) k.toMorphism := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
  obtain ⟨k, hk⟩ := exists_isGluedMorphism G G' (φ.sum ψ) (congrArg Sum.inl (hf φ hφ))
    (congrArg Sum.inr (hg ψ hψ))
  have hcls : (Morphism.sum f.toMorphism g.toMorphism).isotopyClass = Quot.mk _ (φ.sum ψ) := by
    simp only [Morphism.sum]
    rw [← hφ, ← hψ]
    rfl
  have hglue : G.IsGluedMorphism G' (Morphism.sum f.toMorphism g.toMorphism)
      ⟨Quot.mk _ k, (Morphism.sum f.toMorphism g.toMorphism).weight⟩ := by
    obtain ⟨-, u, u', hu, hu', h1⟩ := hk
    exact ⟨rfl, u, u', hu.trans hcls.symm, hu', h1⟩
  obtain ⟨-, u, u', hu, hu', -, -, hoff⟩ := id hglue
  refine ⟨⟨⟨Quot.mk _ k, _⟩, Morphism.preservesLabels_of_mk u' hu' fun y => ?_⟩, hglue⟩
  obtain ⟨hy, hx⟩ := (G.mem_points_iff y).1 y.2
  have e := hoff y hy
  have h1 := G'.label_collapse Z'.label (A'.label a') ⟨u'.1 y, (u'.2.apply_mem_points_iff y).2 y.2⟩
    ⟨u.1 (G.collapse y), (u.2.apply_mem_points_iff _).2 hx⟩ e
  refine h1.symm.trans ((h' _).trans ?_)
  exact ((preservesLabels_sum f g) u hu ⟨_, hx⟩).trans
    ((h _).symm.trans (G.label_collapse Z.label (A.label a) y ⟨_, hx⟩ rfl))

variable [Finite Λ] {V W : BordismB.ModularFunctor Λ} {β : Λ}

omit [Finite Λ] in
/-- Facts on the components with the old labels follow from those with the labels `A.label a`. -/
theorem of_relabel_self (h : IsPairLabelling G)
    (P : ∀ (la : A.toMarkedSurface.points → Λ) (lb : B.toMarkedSurface.points → Λ),
      IsPairLabelling (A := Labeled.mk A.toMarkedSurface la)
        (B := Labeled.mk B.toMarkedSurface lb) G → Prop)
    (hP : P _ _ (h.relabel (A.label a))) : P A.label B.label h := by
  classical
  have hA : Function.update A.label a (A.label a) = A.label := Function.update_eq_self a A.label
  have hB : Function.update B.label b (LabelSet.dual (A.label a)) = B.label := by
    rw [← h.label_right]
    exact Function.update_eq_self b B.label
  revert hP
  generalize h.relabel (A.label a) = h'
  revert h'
  unfold relabel
  generalize Function.update A.label a (A.label a) = la at hA ⊢
  generalize Function.update B.label b (LabelSet.dual (A.label a)) = lb at hB ⊢
  subst hA hB
  exact fun _ hP => hP

/-- A natural map has no blocks between different labels of a sphere of boxes. -/
theorem pairComponent_map_pairEmbedding_eq_zero (D : BoxData V W β) (h : IsPairLabelling G)
    (hA : IsBoxy β A a) (J : V.obj Z →ₗ[ℂ] W.obj Z)
    (hJ : ∀ (k : Z ⟶ Z) x, J (V.map k x) = W.map k (J x)) {ν ν' : Λ} (hν : ν ≠ ν')
    (y : V.obj (relabel A a ν) ⊗[ℂ] V.obj (relabel B b (LabelSet.dual ν))) :
    pairComponent W (h.relabel ν') (J (pairEmbedding V (h.relabel ν) y)) = 0 := by
  induction y with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | tmul x y =>
    refine eq_of_contract fun φ => ?_
    let T : V.obj (relabel A a ν) →ₗ[ℂ] W.obj (relabel A a ν') :=
      contract φ ∘ₗ pairComponent W (h.relabel ν') ∘ₗ J ∘ₗ pairEmbedding V (h.relabel ν) ∘ₗ
        (TensorProduct.mk ℂ _ _).flip y
    have hT : T = 0 := D.schur_ne A a hA ν ν' hν T fun σ hσ f f' hf hf' x => by
      obtain ⟨k, hk⟩ := exists_gluedHom (h.relabel ν) (h.relabel ν) f (𝟙 _)
        (mapsPoint_of_mk σ (congrArg Morphism.isotopyClass hf).symm hσ) (mapsPoint_id _ b)
      have hk' : G.IsGluedMorphism G (Morphism.sum f'.toMorphism
          (Morphism.id B.toMarkedSurface)) k.toMorphism :=
        (congrArg (fun m => G.IsGluedMorphism G (Morphism.sum m (Morphism.id B.toMarkedSurface))
          k.toMorphism) (hf'.trans hf.symm)).mpr hk
      have e : V.map k (pairEmbedding V (h.relabel ν) (x ⊗ₜ y)) =
          pairEmbedding V (h.relabel ν) (V.map f x ⊗ₜ y) := by
        refine (pairEmbedding_natural (h.relabel ν) (h.relabel ν) f (𝟙 _) k rfl hk _).trans ?_
        refine congrArg _ ((TensorProduct.map_tmul _ _ _ _).trans ?_)
        rw [V.map_id]
        rfl
      show contract φ (pairComponent W (h.relabel ν')
          (J (pairEmbedding V (h.relabel ν) (V.map f x ⊗ₜ y)))) =
        W.map f' (contract φ (pairComponent W (h.relabel ν')
          (J (pairEmbedding V (h.relabel ν) (x ⊗ₜ y)))))
      rw [← e, hJ, pairComponent_natural (h.relabel ν') (h.relabel ν') f' (𝟙 _) k rfl hk',
        W.map_id]
      exact contract_map _ _ _
    exact (LinearMap.congr_fun hT x).trans (map_zero (contract φ)).symm

/-- **The factor of a natural map**: along a sphere of boxes with an intertwiner `S` a natural
map of the glued sphere is the product of `S` and a map of the other piece, which is bijective
with it. -/
theorem exists_isPairCompatible (D : BoxData V W β) (h : IsPairLabelling G)
    (hA : IsBoxy β A a) [Nontrivial (V.obj A)]
    (S : V.obj A →ₗ[ℂ] W.obj A) (hS : Function.Bijective S)
    (hScomm : CommutesWithFixing V W _ a A.label A.label S) (J : V.obj Z →ₗ[ℂ] W.obj Z)
    (hJ : ∀ (k : Z ⟶ Z) x, J (V.map k x) = W.map k (J x)) :
    ∃ JB : V.obj B →ₗ[ℂ] W.obj B, IsPairCompatible h 1 S JB J ∧
      (Function.Bijective J → Function.Bijective JB) := by
  let Φ := pairComponent W h ∘ₗ J ∘ₗ pairEmbedding V h
  obtain ⟨JB, hΦ⟩ := exists_eq_map_of_contract Φ hS.injective fun y φ => by
    let T : V.obj A →ₗ[ℂ] W.obj A :=
      contract φ ∘ₗ Φ ∘ₗ (TensorProduct.mk ℂ _ _).flip y
    obtain ⟨r, hr⟩ := D.schur A a hA T S (fun σ hσ f f' hf hf' x => by
      obtain rfl : f' = f := Labeled.Hom.ext (hf'.trans hf.symm)
      obtain ⟨k, hk⟩ := exists_gluedHom h h f' (𝟙 B)
        (mapsPoint_of_mk σ (congrArg Morphism.isotopyClass hf).symm hσ) (mapsPoint_id _ b)
      have e : V.map k (pairEmbedding V h (x ⊗ₜ y)) = pairEmbedding V h (V.map f' x ⊗ₜ y) := by
        refine (pairEmbedding_natural h h f' (𝟙 B) k rfl hk _).trans ?_
        refine congrArg _ ((TensorProduct.map_tmul _ _ _ _).trans ?_)
        rw [V.map_id]
        rfl
      show contract φ (pairComponent W h (J (pairEmbedding V h (V.map f' x ⊗ₜ y)))) =
        W.map f' (contract φ (pairComponent W h (J (pairEmbedding V h (x ⊗ₜ y)))))
      rw [← e, hJ, pairComponent_natural h h f' (𝟙 B) k rfl hk, W.map_id]
      exact contract_map _ _ _) hScomm hS
    exact ⟨r, fun x => LinearMap.congr_fun hr x⟩
  have hdiag : ∀ y, pairComponent W h (J (pairEmbedding V h y)) = TensorProduct.map S JB y :=
    fun y => LinearMap.congr_fun hΦ y
  have hoff : ∀ μ, μ ≠ A.label a → ∀ y,
      pairComponent W h (J (pairEmbedding V (h.relabel μ) y)) = 0 := fun μ hμ y =>
    of_relabel_self h (fun la lb h' => pairComponent W h' (J (pairEmbedding V (h.relabel μ) y)) = 0)
      (pairComponent_map_pairEmbedding_eq_zero D h hA J hJ hμ y)
  have hcompat : pairComponent W h ∘ₗ J = TensorProduct.map S JB ∘ₗ pairComponent V h := by
    refine pairEmbedding_ext h fun μ y => ?_
    simp only [LinearMap.comp_apply]
    by_cases hμ : μ = A.label a
    · subst hμ
      exact of_relabel_self h (fun la lb h' =>
        (∀ z, pairComponent W h (J (pairEmbedding V h' z)) =
          TensorProduct.map S JB (pairComponent V h (pairEmbedding V h' z))) →
        ∀ z, pairComponent W h (J (pairEmbedding V (h.relabel (A.label a)) z)) =
          TensorProduct.map S JB (pairComponent V h (pairEmbedding V (h.relabel (A.label a)) z)))
        (fun hQ => hQ) (fun z => (hdiag z).trans
          (congrArg (TensorProduct.map S JB) (pairComponent_pairEmbedding h z).symm)) y
    · rw [hoff μ hμ y, pairComponent_pairEmbedding_of_ne h hμ, map_zero]
  refine ⟨JB, fun x => ?_, fun hb => ⟨(injective_iff_map_eq_zero JB).2 fun y hy => ?_, fun w => ?_⟩⟩
  · rw [one_smul]
    exact LinearMap.congr_fun hcompat x
  · obtain ⟨a₀, ha₀⟩ := exists_ne (0 : V.obj A)
    have hw : J (pairEmbedding V h (a₀ ⊗ₜ y)) = 0 := eq_zero_of_pairComponent h fun μ => by
      by_cases hμ : μ = A.label a
      · subst hμ
        refine of_relabel_self h (fun la lb h' => pairComponent W h'
            (J (pairEmbedding V h (a₀ ⊗ₜ y))) = 0 →
          pairComponent W (h.relabel (A.label a)) (J (pairEmbedding V h (a₀ ⊗ₜ y))) = 0)
          (fun hQ => hQ) ?_
        exact (hdiag _).trans ((TensorProduct.map_tmul _ _ _ _).trans
          ((congrArg _ hy).trans (TensorProduct.tmul_zero _ _)))
      · exact of_relabel_self h (fun la lb h' => ∀ z,
            pairComponent W (h.relabel μ) (J (pairEmbedding V h' z)) = 0)
          (pairComponent_map_pairEmbedding_eq_zero D h hA J hJ (Ne.symm hμ)) _
    have h0 := congrArg (pairComponent V h) (hb.injective (hw.trans (map_zero J).symm))
    rw [pairComponent_pairEmbedding, map_zero] at h0
    by_contra hy0
    obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (K := ℂ) hy0
    exact smul_ne_zero hψ ha₀ ((contract_tmul ψ a₀ y).symm.trans
      ((congrArg (contract ψ) h0).trans (map_zero _)))
  · obtain ⟨a₀, ha₀⟩ := exists_ne (0 : V.obj A)
    obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (K := ℂ) ((map_ne_zero_iff S hS.injective).2 ha₀)
    obtain ⟨x, hx⟩ := surjective_pairComponent (V := W) h (S a₀ ⊗ₜ w)
    obtain ⟨x₀, rfl⟩ := hb.surjective x
    have e : S a₀ ⊗ₜ[ℂ] w = TensorProduct.map S JB (pairComponent V h x₀) := by
      rw [← hx]
      refine LinearMap.congr_fun (?_ : pairComponent W h ∘ₗ J =
        TensorProduct.map S JB ∘ₗ pairComponent V h) x₀
      exact hcompat
    let L := (TensorProduct.lid ℂ (W.obj B)).toLinearMap ∘ₗ ψ.rTensor (W.obj B)
    have hL : ∀ z, L (TensorProduct.map S JB z) =
        JB (TensorProduct.lid ℂ (V.obj B) ((ψ ∘ₗ S).rTensor (V.obj B) z)) := fun z => by
      induction z with
      | zero => simp
      | tmul u v => simp [L]
      | add u v h1 h2 => simp [h1, h2]
    refine ⟨(ψ (S a₀))⁻¹ • TensorProduct.lid ℂ (V.obj B)
      ((ψ ∘ₗ S).rTensor (V.obj B) (pairComponent V h x₀)), ?_⟩
    rw [map_smul, ← hL, ← e]
    simp [L, smul_smul, inv_mul_cancel₀ hψ]

end FarTopology.ConformalBlocks
