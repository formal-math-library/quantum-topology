/-
The factors by which a natural family of maps of spheres commutes with their glueings.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SpherePairs

/-!
# Factors of glueings of spheres

A natural family of isomorphisms of two modular functors on the labelled spheres has a factor on
each pair of spheres of boxes with non-zero spaces; the factor does not depend on the glueing, and
the factors of three spheres in a line or a star determine each other.

## Main results

* `FarTopology.ConformalBlocks.IsPairCompatible.of_hom`: morphisms carry factors along.
* `FarTopology.ConformalBlocks.exists_factor`: the factor of two spheres of boxes.
* `FarTopology.ConformalBlocks.IsPairCompatible.factor_eq`: it is unique.
* `FarTopology.ConformalBlocks.factor_of_line`, `FarTopology.ConformalBlocks.factor_of_star`:
  cancellation.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ} {β : Λ}
  {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A.toMarkedSurface B.toMarkedSurface a :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A.toMarkedSurface B.toMarkedSurface b :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier))}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- The maps of the spheres are bijective and natural. -/
structure IsSphereFamily (J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) : Prop where
  /-- The maps are bijective. -/
  bijective : ∀ X, IsSphere X.toMarkedSurface → Function.Bijective (J X)
  /-- The maps are natural. -/
  natural : ∀ (X Y : Labeled Λ) (f : X ⟶ Y), IsSphere X.toMarkedSurface →
    IsSphere Y.toMarkedSurface → ∀ x, J Y (V.map f x) = W.map f (J X x)

/-- An extension to all labels is such a family. -/
theorem IsClusterExtension.isSphereFamily {D : BoxData V W β}
    {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X} (hJ : ∀ r, IsClusterExtension D r J) :
    IsSphereFamily J :=
  ⟨fun X hX => (hJ (nonBox β X)).bijective X hX le_rfl,
    fun X Y f hX hY => (hJ (nonBox β X)).natural X Y f hX hY le_rfl⟩

/-- A compatible triple gives an equation of maps. -/
theorem IsPairCompatible.comp_eq {h : IsPairLabelling G} {t : ℂ} {fA : V.obj A →ₗ[ℂ] W.obj A}
    {fB : V.obj B →ₗ[ℂ] W.obj B} {fZ : V.obj Z →ₗ[ℂ] W.obj Z}
    (H : IsPairCompatible h t fA fB fZ) :
    pairComponent W h ∘ₗ fZ = t • TensorProduct.map fA fB ∘ₗ pairComponent V h :=
  LinearMap.ext H

/-- A factor may be moved to the second map. -/
theorem IsPairCompatible.of_smul {h : IsPairLabelling G} {t k : ℂ} {fA : V.obj A →ₗ[ℂ] W.obj A}
    {fB : V.obj B →ₗ[ℂ] W.obj B} {fZ : V.obj Z →ₗ[ℂ] W.obj Z}
    (H : IsPairCompatible h t fA (k • fB) fZ) : IsPairCompatible h (t * k) fA fB fZ := fun x => by
  rw [H x, TensorProduct.map_smul_right, LinearMap.smul_apply, smul_smul]

/-- With a zero space every factor will do. -/
theorem isPairCompatible_of_subsingleton (h : IsPairLabelling G) (t : ℂ)
    {fA : V.obj A →ₗ[ℂ] W.obj A} (hA : Function.Surjective fA) {fB : V.obj B →ₗ[ℂ] W.obj B}
    (hB : Function.Surjective fB) (fZ : V.obj Z →ₗ[ℂ] W.obj Z)
    (h0 : Subsingleton (V.obj A) ∨ Subsingleton (V.obj B)) : IsPairCompatible h t fA fB fZ := by
  intro x
  have : Subsingleton (W.obj A ⊗[ℂ] W.obj B) := by
    rcases h0 with h0 | h0
    · have := hA.subsingleton
      infer_instance
    · have := hB.subsingleton
      infer_instance
  exact Subsingleton.elim _ _

/-- **The factor is unique** when the spaces are not zero. -/
theorem IsPairCompatible.factor_eq {h : IsPairLabelling G} {t t' : ℂ}
    {fA : V.obj A →ₗ[ℂ] W.obj A} {fB : V.obj B →ₗ[ℂ] W.obj B} {fZ : V.obj Z →ₗ[ℂ] W.obj Z}
    (H : IsPairCompatible h t fA fB fZ) (H' : IsPairCompatible h t' fA fB fZ)
    (hA : Function.Injective fA) (hB : Function.Injective fB) [Nontrivial (V.obj A)]
    [Nontrivial (V.obj B)] : t = t' := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj A)
  obtain ⟨y, hy⟩ := exists_ne (0 : V.obj B)
  obtain ⟨z, hz⟩ := surjective_pairComponent (V := V) h (x ⊗ₜ y)
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := ℂ) ((map_ne_zero_iff fB hB).2 hy)
  have e := congrArg (contract φ) ((H z).symm.trans (H' z))
  rw [hz, TensorProduct.map_tmul, map_smul, map_smul, contract_tmul, smul_smul, smul_smul] at e
  exact mul_right_cancel₀ hφ (smul_left_injective ℂ ((map_ne_zero_iff fA hA).2 hx) e)

variable {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X} (hJ : IsSphereFamily J)

include hJ in
/-- **Morphisms carry factors along.** -/
theorem IsPairCompatible.of_hom {A' B' Z' : Labeled Λ} {a' : A'.toMarkedSurface.points}
    {b' : B'.toMarkedSurface.points} {c' : _}
    {G' : (A'.toMarkedSurface.union B'.toMarkedSurface).Glueing (sumInl _ _ a') (sumInr _ _ b') c'
      Z'.toMarkedSurface}
    {h : IsPairLabelling G} {t : ℂ} (H : IsPairCompatible h t (J A) (J B) (J Z))
    (h' : IsPairLabelling G') (hA : IsSphere A.toMarkedSurface)
    (hA' : IsSphere A'.toMarkedSurface) (hB : IsSphere B.toMarkedSurface)
    (hB' : IsSphere B'.toMarkedSurface) (hZ : IsSphere Z.toMarkedSurface)
    (hZ' : IsSphere Z'.toMarkedSurface) (f : A ⟶ A') (g : B ⟶ B') (hf : MapsPoint f a a')
    (hg : MapsPoint g b b') : IsPairCompatible h' t (J A') (J B') (J Z') := by
  intro z'
  obtain ⟨k, hk⟩ := exists_gluedHom h h' f g hf hg
  obtain ⟨z, rfl⟩ := (bijective_map V k).surjective z'
  have e : ∀ w, TensorProduct.map (W.map f).hom.hom (W.map g).hom.hom
      (TensorProduct.map (J A) (J B) w) =
        TensorProduct.map (J A') (J B') (TensorProduct.map (V.map f).hom.hom (V.map g).hom.hom w) :=
    fun w => by
      induction w with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul]
        exact congrArg₂ (· ⊗ₜ[ℂ] ·) (hJ.natural A A' f hA hA' u).symm
          (hJ.natural B B' g hB hB' v).symm
      | add u v h1 h2 => simp only [map_add, h1, h2]
  rw [hJ.natural Z Z' k hZ hZ', pairComponent_natural h h' f g k hf.label_eq hk,
    pairComponent_natural h h' f g k hf.label_eq hk, H z, map_smul, e]

include hJ in
/-- The second map of a compatible triple commutes with the morphisms fixing the glued point. -/
theorem commutesWithFixing_factor {h : IsPairLabelling G} {JB : V.obj B →ₗ[ℂ] W.obj B}
    (H : IsPairCompatible h 1 (J A) JB (J Z)) (hA : IsSphere A.toMarkedSurface)
    (hZ : IsSphere Z.toMarkedSurface) [Nontrivial (V.obj A)] :
    CommutesWithFixing V W _ b B.label B.label JB := by
  intro σ hσ f f' hf hf' x
  obtain rfl : f' = f := Labeled.Hom.ext (hf'.trans hf.symm)
  have hg : MapsPoint (A := B) (A' := B) f' b b :=
    mapsPoint_of_mk σ (congrArg Morphism.isotopyClass hf).symm hσ
  obtain ⟨k, hk⟩ := exists_gluedHom h h (𝟙 A) f' (mapsPoint_id _ _) hg
  refine LinearMap.congr_fun (eq_of_map_eq_map (hJ.bijective A hA).injective
    (f := JB ∘ₗ (V.map f').hom.hom) (g := (W.map f').hom.hom ∘ₗ JB) ?_) x
  refine TensorProduct.ext' fun u y => ?_
  obtain ⟨z, hz⟩ := surjective_pairComponent (V := V) h (u ⊗ₜ y)
  have e := H (V.map k z)
  rw [hJ.natural Z Z k hZ hZ, pairComponent_natural h h (𝟙 A) f' k rfl hk,
    pairComponent_natural h h (𝟙 A) f' k rfl hk, H z, hz, one_smul, one_smul] at e
  simp only [V.map_id, W.map_id] at e
  exact e.symm

include hJ in
/-- **The factor of two spheres of boxes** with spaces which are not zero. -/
theorem exists_factor (D : BoxData V W β) (h : IsPairLabelling G) (hA : IsBoxy β A a)
    (hB : IsBoxy β B b) (hZ : IsSphere Z.toMarkedSurface) [Nontrivial (V.obj A)]
    [Nontrivial (V.obj B)] : ∃ t : ℂˣ, IsPairCompatible h t (J A) (J B) (J Z) := by
  obtain ⟨JB, hc, hbij⟩ := exists_isPairCompatible D h hA (J A)
    (hJ.bijective A hA.1)
    (fun σ _ f f' hf hf' x => by
      obtain rfl : f' = f := Labeled.Hom.ext (hf'.trans hf.symm)
      exact hJ.natural A A f' hA.1 hA.1 x)
    (J Z) (fun k x => hJ.natural Z Z k hZ hZ x)
  obtain ⟨k, rfl⟩ := D.schur B b hB JB (J B) (commutesWithFixing_factor hJ hc hA.1 hZ)
    (fun σ _ f f' hf hf' x => by
      obtain rfl : f' = f := Labeled.Hom.ext (hf'.trans hf.symm)
      exact hJ.natural B B f' hB.1 hB.1 x) (hJ.bijective B hB.1)
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := exists_ne (0 : V.obj B)
    exact hy ((hbij (hJ.bijective Z hZ)).injective (by simp))
  exact ⟨Units.mk0 k hk, fun x => (hc.of_smul x).trans (by rw [Units.val_mk0, one_mul])⟩

section Cancel

variable {C AB : Labeled Λ} {p : C.toMarkedSurface.points} {S : V.obj C →ₗ[ℂ] W.obj C}
  {s t₁ t₂ : ℂ}

/-- The factor of the inner glueing of three surfaces in a line. -/
theorem factor_of_line {CA : Labeled Λ} {j : A.toMarkedSurface.points}
    {a' : CA.toMarkedSurface.points} {j' : AB.toMarkedSurface.points} {e : _}
    {GC : (C.toMarkedSurface.union A.toMarkedSurface).Glueing (sumInl _ _ p) (sumInr _ _ j) e
      CA.toMarkedSurface} {hC : IsPairLabelling GC} {d : _}
    {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) d
      AB.toMarkedSurface} {k : IsPairLabelling H} {c₂ : _}
    {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing (sumInl _ _ p) (sumInr _ _ j') c₂
      Z.toMarkedSurface} {h' : IsPairLabelling G'} {d₁ : _}
    {H' : (CA.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a') (sumInr _ _ b) d₁
      Z.toMarkedSurface} {k' : IsPairLabelling H'}
    (hid : ∀ (U : BordismB.ModularFunctor Λ) (z : U.obj Z),
      TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent U hC) LinearMap.id
        (pairComponent U k' z)) =
      TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z))
    [Nontrivial (V.obj C)] (hinj : Function.Injective S)
    (H₁ : IsPairCompatible hC t₁ S (J A) (J CA))
    (H₂ : IsPairCompatible k' t₂ (J CA) (J B) (J Z)) (hs : s ≠ 0)
    (H₃ : IsPairCompatible h' s S (J AB) (J Z)) :
    IsPairCompatible k (t₁ * t₂ / s) (J A) (J B) (J AB) := by
  have key : s • (pairComponent W k ∘ₗ J AB) =
      (t₁ * t₂) • (TensorProduct.map (J A) (J B) ∘ₗ pairComponent V k) := by
    refine eq_of_map_eq_map hinj (LinearMap.ext fun u => ?_)
    obtain ⟨z, rfl⟩ := surjective_pairComponent (V := V) h' u
    have e := hid W (J Z z)
    rw [H₃ z, H₂ z, map_smul, map_smul, map_smul] at e
    have e1 : ∀ w, TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent W hC)
        LinearMap.id (TensorProduct.map (J CA) (J B) w)) =
        t₁ • TensorProduct.map S (TensorProduct.map (J A) (J B))
          (TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent V hC) LinearMap.id w)) :=
      fun w => by
        induction w with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, H₁ u, ← TensorProduct.smul_tmul',
            map_smul]
          congr 1
          induction pairComponent V hC u with
          | zero => simp
          | tmul x y => simp
          | add x y h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
        | add u v h1 h2 => simp only [map_add, h1, h2, smul_add]
    have e2 : ∀ w, TensorProduct.map LinearMap.id (pairComponent W k)
        (TensorProduct.map S (J AB) w) =
        TensorProduct.map S (pairComponent W k ∘ₗ J AB) w := fun w => by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [e1, hid V z, e2, smul_smul] at e
    rw [TensorProduct.map_smul_right, TensorProduct.map_smul_right, LinearMap.smul_apply,
      LinearMap.smul_apply, ← e, mul_comm t₁ t₂]
    congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  intro x
  have e := LinearMap.congr_fun key x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply] at e
  rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ hs]

/-- The factor of an inner glueing of three surfaces in a star. -/
theorem factor_of_star {CB : Labeled Λ} {i : B.toMarkedSurface.points}
    {b' : CB.toMarkedSurface.points} {i' : AB.toMarkedSurface.points} {e : _}
    {GC : (C.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ p) (sumInr _ _ i) e
      CB.toMarkedSurface} {hC : IsPairLabelling GC} {d : _}
    {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) d
      AB.toMarkedSurface} {k : IsPairLabelling H} {c₂ : _}
    {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing (sumInl _ _ p) (sumInr _ _ i') c₂
      Z.toMarkedSurface} {h' : IsPairLabelling G'} {d₁ : _}
    {H' : (A.toMarkedSurface.union CB.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b') d₁
      Z.toMarkedSurface} {k' : IsPairLabelling H'}
    (hid : ∀ (U : BordismB.ModularFunctor Λ), HasSymmetricUnion U → ∀ z : U.obj Z,
      TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id (pairComponent U hC)
        (pairComponent U k' z)) =
      TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z))
    (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    [Nontrivial (V.obj C)] (hinj : Function.Injective S)
    (H₁ : IsPairCompatible hC t₁ S (J B) (J CB))
    (H₂ : IsPairCompatible k' t₂ (J A) (J CB) (J Z)) (hs : s ≠ 0)
    (H₃ : IsPairCompatible h' s S (J AB) (J Z)) :
    IsPairCompatible k (t₁ * t₂ / s) (J A) (J B) (J AB) := by
  have key : s • (pairComponent W k ∘ₗ J AB) =
      (t₁ * t₂) • (TensorProduct.map (J A) (J B) ∘ₗ pairComponent V k) := by
    refine eq_of_map_eq_map hinj (LinearMap.ext fun u => ?_)
    obtain ⟨z, rfl⟩ := surjective_pairComponent (V := V) h' u
    have e := hid W hW (J Z z)
    rw [H₃ z, H₂ z, map_smul, map_smul, map_smul] at e
    have e1 : ∀ w, TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id
        (pairComponent W hC) (TensorProduct.map (J A) (J CB) w)) =
        t₁ • TensorProduct.map S (TensorProduct.map (J A) (J B))
          (TensorProduct.leftComm ℂ _ _ _
            (TensorProduct.map LinearMap.id (pairComponent V hC) w)) := fun w => by
      induction w with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, H₁ v, TensorProduct.tmul_smul,
          map_smul]
        congr 1
        induction pairComponent V hC v with
        | zero => simp
        | tmul x y => simp
        | add x y h1 h2 => simp only [TensorProduct.tmul_add, map_add, h1, h2]
      | add u v h1 h2 => simp only [map_add, h1, h2, smul_add]
    have e2 : ∀ w, TensorProduct.map LinearMap.id (pairComponent W k)
        (TensorProduct.map S (J AB) w) =
        TensorProduct.map S (pairComponent W k ∘ₗ J AB) w := fun w => by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [e1, hid V hV z, e2, smul_smul] at e
    rw [TensorProduct.map_smul_right, TensorProduct.map_smul_right, LinearMap.smul_apply,
      LinearMap.smul_apply, ← e, mul_comm t₁ t₂]
    congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  intro x
  have e := LinearMap.congr_fun key x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply] at e
  rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ hs]

end Cancel

end FarTopology.ConformalBlocks
