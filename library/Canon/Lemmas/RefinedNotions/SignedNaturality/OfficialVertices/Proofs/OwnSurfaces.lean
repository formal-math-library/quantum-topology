/-
The morphisms of hat tops on the surface of a diagram itself.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TriangleCounts

/-!
# Morphisms of hat tops on the surface itself

A surface is marked by itself, with its own points.  So a regular family over the triangle on the
surface of a multi-diagram, with a hat top in the first or in the second corner, gives a morphism
between the signed complexes over the surface marked by itself, whose matrix is the signed count of
the triangles.  The official signed numbers of triangles, with a chain in one corner, are such a
matrix, up to signs of the generators at the other corners.

## Main results

* `RefinedNotions.SignedNaturality.exists_isSurfaceUpperHom_refl`,
  `RefinedNotions.SignedNaturality.exists_isSurfaceLowerHom_refl`: hat tops.
* `RefinedNotions.SignedNaturality.exists_isSurfaceUpperHom_levelCount`,
  `RefinedNotions.SignedNaturality.exists_isSurfaceLowerHom_levelCount`: official numbers of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.ContactIndependence
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Supplements.TriangleRatio
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {W : C(M.Surface, Circle)} {T : Set (Fin N)}
  {m : Fin M.k}

/-- Over the surface marked by itself the generators are those of the diagram. -/
theorem markedPoint_refl (x : M.Generator i j) :
    markedPoint M (MarkedSurface.refl M.Surface) i j x = x :=
  Subtype.ext (symmetricHomeomorph_refl x.1)

/-- So are sets of generators. -/
theorem image_markedPoint_refl (S : Set (M.Generator i j)) :
    markedPoint M (MarkedSurface.refl M.Surface) i j '' S = S :=
  (image_congr fun x _ => markedPoint_refl x).trans (image_id S)

/-- So are chains of torsion generators. -/
theorem equivMapDomain_torsionEquiv_refl (hij : i ≠ j) (θ : torsionGenerators M m i j →₀ ℤ) :
    θ.equivMapDomain (torsionEquiv hij (MarkedSurface.refl M.Surface)) = θ :=
  Finsupp.ext fun y => (Finsupp.equivMapDomain_apply _ _ _).trans
    (congrArg θ ((Equiv.symm_apply_eq _).2 (Subtype.ext (markedPoint_refl y.1).symm)))

/-- On discs between the two sides of a multi-diagram only the first edge counts. -/
theorem disc_classTwist_image (hi : i ∈ T) (hj : j ∉ T) {x y : Gen (M.curve i) (M.curve j)}
    (φ : Cls (M.curve i) (M.curve j) x y) :
    (classTwist W (M.curve '' T)).disc φ = (classTwist W {M.curve i}).disc φ :=
  disc_classTwist_congr (B := {M.curve i}) (iff_of_true (mem_image_of_mem _ hi) (mem_singleton _))
    (iff_of_false (mt (injective_curve M).mem_set_image.1 hj)
      fun h => hj (injective_curve M (mem_singleton_iff.1 h) ▸ hi)) φ

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M} {L : Fin N → Fin N → M.PathOn}
  {K : M.FamilyOn} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- **A hat top in the second corner** on the surface itself. -/
theorem exists_isSurfaceUpperHom_refl (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T)
    {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} (H : IsUpperCorner M m S₁ S₃)
    (hP : Δ.IsRegularPath 3 i j hij (L i j)) (hQ : Δ.IsRegularPath 3 j l hjl (L j l))
    (hR : Δ.IsRegularPath 3 i l hil (L i l)) (hK : Δ.IsRegularFamily 3 L i j l K)
    {θ : torsionGenerators M m j l →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W (M.curve '' T))).IsHatTop m (L j l) θ) :
    ∃ (Δ' : MultiAnalyticData M) (f : (S₁ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ))
      (h : (surfaceComplex (M.pair i j hij) W m S₁ (X := MarkedSurface.refl M.Surface)
        (L i j)).IsMap (surfaceComplex (M.pair i l hil) W m S₃ (X := MarkedSurface.refl M.Surface)
          (L i l)) f),
      markedMultiData (MarkedSurface.refl M.Surface) Δ' = Δ ∧
      IsSurfaceUpperHom W T m (X := MarkedSurface.refl M.Surface) hij hjl hil S₁ S₃ Δ' (L i j)
        (L i l) (ClassComplex.hom f h) ∧
      ∀ x v, f (.single x 1) v = ((absoluteRule _ _).twist
        (classTwist W (M.curve '' T))).upperMap m K S₁ S₃ θ (.single x 1) v := by
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  obtain ⟨Δ', rfl⟩ := exists_markedMultiData_eq (MarkedSurface.refl M.Surface) Δ
  obtain ⟨h, hφ⟩ := isSurfaceUpperHom_hom (M := M) (W := W) (X := MarkedSurface.refl M.Surface) hij
    hjl hil hi hj hl ((image_markedPoint_refl S₁).symm ▸ (image_markedPoint_refl S₃).symm ▸ H)
    (L := L) hP hQ hR hK ((equivMapDomain_torsionEquiv_refl hjl θ).symm ▸ hθ)
  refine ⟨Δ', _, h, rfl, hφ, fun x v => ?_⟩
  rw [upperMap_single_apply]
  delta surfaceUpper
  rw [LinearMap.flip_apply, productMap_single, one_smul, matrixMap_apply]
  refine finsum_congr fun y => ?_
  rw [markedPoint_refl, markedPoint_refl, markedPoint_refl]
  rfl

/-- **A hat top in the first corner** on the surface itself. -/
theorem exists_isSurfaceLowerHom_refl (hi : i ∈ T) (hj : j ∈ T) (hl : l ∉ T)
    {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)} (H : IsLowerCorner M m S₂ S₃)
    (hP : Δ.IsRegularPath 3 i j hij (L i j)) (hQ : Δ.IsRegularPath 3 j l hjl (L j l))
    (hR : Δ.IsRegularPath 3 i l hil (L i l)) (hK : Δ.IsRegularFamily 3 L i j l K) {n : ℕ}
    {θ : torsionGenerators M m i j →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W (M.curve '' T))).IsHatTop m (L i j) θ)
    (hn : ((absoluteRule _ _).twist (classTwist W (M.curve '' T))).HasParity m (L i j) θ n) :
    ∃ (Δ' : MultiAnalyticData M) (f : (S₂ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ))
      (h : (surfaceComplex (M.pair j l hjl) W m S₂ (X := MarkedSurface.refl M.Surface)
        (L j l)).IsMap (surfaceComplex (M.pair i l hil) W m S₃ (X := MarkedSurface.refl M.Surface)
          (L i l)) f),
      markedMultiData (MarkedSurface.refl M.Surface) Δ' = Δ ∧
      IsSurfaceLowerHom W T m (X := MarkedSurface.refl M.Surface) hij hjl hil S₂ S₃ Δ' (L j l)
        (L i l) (ClassComplex.hom f h) ∧
      ∀ y v, f (.single y 1) v = ((absoluteRule _ _).twist
        (classTwist W (M.curve '' T))).lowerMap m K S₂ S₃ n θ (.single y 1) v := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  obtain ⟨Δ', rfl⟩ := exists_markedMultiData_eq (MarkedSurface.refl M.Surface) Δ
  obtain ⟨h, hφ⟩ := isSurfaceLowerHom_hom (M := M) (W := W) (X := MarkedSurface.refl M.Surface) hij
    hjl hil hi hj hl ((image_markedPoint_refl S₂).symm ▸ (image_markedPoint_refl S₃).symm ▸ H)
    (L := L) hP hQ hR hK ((equivMapDomain_torsionEquiv_refl hij θ).symm ▸ hθ)
    ((equivMapDomain_torsionEquiv_refl hij θ).symm ▸ hn)
  refine ⟨Δ', _, h, rfl, hφ, fun y v => ?_⟩
  rw [lowerMap_single_apply, mul_finsum]
  delta surfaceLower
  rw [LinearMap.comp_apply, SignRule.involution_pow_single, one_mul, productMap_apply]
  refine finsum_congr fun x => ?_
  rw [markedPoint_refl, matrixMap_single_apply, markedPoint_refl, markedPoint_refl, mul_left_comm]
  rfl

/-- Regular families depend on the members of the paths of their three pairs only. -/
theorem isRegularFamily_of_eqOn {J : Fin N → Fin N → M.PathOn} (h₁ : L i j = J i j)
    (h₂ : L j l = J j l) (h₃ : EqOn (L i l) (J i l) (Icc 0 1))
    (hK : Δ.IsRegularFamily 3 J i j l K) : Δ.IsRegularFamily 3 L i j l K := by
  rw [MultiAnalyticData.IsRegularFamily, h₁, h₂]
  exact ⟨hK.1, hK.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun z hz hzT =>
    (h.2.2.2.2.2 z hz hzT).trans (h₃ (stripCoordinate_mem_Icc_of_mem hz)).symm⟩⟩

section Official

variable {J : Fin N → Fin N → M.PathOn} (h₁ : L i j = J i j) (h₂ : L j l = J j l)
  (h₃ : EqOn (L i l) (J i l) (Icc 0 1))
  (hs : windingSpan (range (range ∘ M.curve l)) ⊓ (windingSpan (range (range ∘ M.curve i)) ⊔
    windingSpan (range (range ∘ M.curve j))) ≤ windingSpan (range (range ∘ M.curve l)) ⊓
      windingSpan (range (range ∘ M.curve i)) ⊔ windingSpan (range (range ∘ M.curve j)))
  {𝒥ab 𝒥bc : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  (hab : J i j ∈ 𝒥ab) (hbc : J j l ∈ 𝒥bc)
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ M.curve j)) (torus (range ∘ M.curve l))}
  {oac : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (torus (range ∘ M.curve i)) (torus (range ∘ M.curve l))}
  {p : M.Generator i j → ℤˣ} {q : M.Generator j l → ℤˣ} {r : M.Generator i l → ℤˣ}
  (r₁ : Δ.IsRegularPath 3 i j hij (J i j)) (r₂ : Δ.IsRegularPath 3 j l hjl (J j l))
  (r₃ : Δ.IsRegularPath 3 i l hil (J i l)) (r₃' : Δ.IsRegularPath 3 i l hil (L i l))
  (hK : Δ.IsRegularFamily 3 J i j l K)
include h₁ h₂ h₃ hs hab hbc r₁ r₂ r₃ r₃' hK

/-- **Official triangles with a chain in the second corner** are a morphism of its hat top, up to
signs at the other corners, between generators that are joined. -/
theorem exists_isSurfaceUpperHom_levelCount (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T)
    {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} (H : IsUpperCorner M m S₁ S₃)
    {A : Set (M.Generator i j)} {C : Set (M.Generator i l)}
    (H₀ : IsProductSetting M m .hat .hat .hat A (torsionGenerators M m j l) C)
    {θ : M.Generator j l × ↥(Iic (0 : ℤ)) →₀ ℤ} {G : Set (M.Generator i j)}
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
      (families Δ i j l (J i j) (J j l) (J i l)) G)
    (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (M.DiscClass x x'))
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (M.DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve M i) (isSmoothFamily_curve M j)
      (M.transverse i j hij) oab (classTwist W {M.curve i}) A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve M j) (isSmoothFamily_curve M l)
      (M.transverse j l hjl) obc 1 (torsionGenerators M m j l) q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve M i) (isSmoothFamily_curve M l)
      (M.transverse i l hil) oac (classTwist W {M.curve i}) C r)
    (hθ : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators M m j l)
    (ht : (absoluteRule _ _).IsHatTop m (J j l) (zeroPart m q θ)) :
    ∃ (c : ℤˣ) (Δ' : MultiAnalyticData M) (f : (S₁ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ))
      (h : (surfaceComplex (M.pair i j hij) W m S₁ (X := MarkedSurface.refl M.Surface)
        (L i j)).IsMap (surfaceComplex (M.pair i l hil) W m S₃ (X := MarkedSurface.refl M.Surface)
          (L i l)) f),
      markedMultiData (MarkedSurface.refl M.Surface) Δ' = Δ ∧
      IsSurfaceUpperHom W T m (X := MarkedSurface.refl M.Surface) hij hjl hil S₁ S₃ Δ' (L i j)
        (L i l) (ClassComplex.hom f h) ∧
      (∀ x v, f (.single x 1) v ≠ 0 →
        ∃ y : torsionGenerators M m j l, Nonempty (M.TriClass x.1 y.1 v.1)) ∧
      ∀ x v, x.1 ∈ A → v.1 ∈ C → f (.single x 1) v = (c * (p x * r v) : ℤˣ) *
        θ.sum fun t k => k * τ.levelCount (M.w m) K x.1 t.1 v.1 (0 + t.2) := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  have h : M.curve j ∈ M.curve '' T ↔ M.curve l ∈ M.curve '' T :=
    iff_of_false (mt (injective_curve M).mem_set_image.1 hj)
      (mt (injective_curve M).mem_set_image.1 hl)
  obtain ⟨c, n, hc⟩ := exists_sum_eq_upperMap (χ := classTwist W (M.curve '' T)) hs hab hbc
    H₀ r₁ r₂ r₃ hK τ hA ht.hasOneTorsionClass hC
    (hp.of_disc_eq (disc_classTwist_image hi hj)) (hq.of_disc_eq (disc_classTwist_eq_one h))
    (hr.of_disc_eq (disc_classTwist_image hi hl)) hθ
  obtain ⟨Δ', f, hf, hΔ, hφ, hfe⟩ := exists_isSurfaceUpperHom_refl (L := L) (W := W) (T := T) hij
    hjl hil hi hj hl H (h₁.symm ▸ r₁) (h₂.symm ▸ r₂) r₃' (isRegularFamily_of_eqOn h₁ h₂ h₃ hK)
    (h₂.symm ▸ SignRule.IsHatTop.involution_pow (isLawful_twist_absoluteRule _ _) r₂
      ((isHatTop_twist_iff h).2 ht) n)
  refine ⟨c, Δ', f, hf, hΔ, hφ, fun x v hv => SignRule.exists_triClass_of_upperMap_ne_zero
    (hfe x v ▸ hv), fun x v hx hv => (hfe x v).trans ?_⟩
  rw [hc ⟨x, hx⟩ ⟨v, hv⟩, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul,
    upperMap_single_apply, upperMap_single_apply]

/-- **Official triangles with a chain in the first corner** are a morphism of its hat top, up to
signs at the other corners. -/
theorem exists_isSurfaceLowerHom_levelCount (hi : i ∈ T) (hj : j ∈ T) (hl : l ∉ T)
    {B : Set (M.Generator j l)} {C : Set (M.Generator i l)} (H : IsLowerCorner M m B C)
    {θ : M.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
      (families Δ i j l (J i j) (J j l) (J i l)) {x | ∃ k, (x, k) ∈ θ.support})
    (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (M.DiscClass y y'))
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (M.DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve M i) (isSmoothFamily_curve M j)
      (M.transverse i j hij) oab 1 (torsionGenerators M m i j) p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve M j) (isSmoothFamily_curve M l)
      (M.transverse j l hjl) obc (classTwist W {M.curve j}) B q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve M i) (isSmoothFamily_curve M l)
      (M.transverse i l hil) oac (classTwist W {M.curve i}) C r)
    (hθ : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators M m i j)
    (ht : (absoluteRule _ _).IsHatTop m (J i j) (zeroPart m p θ)) :
    ∃ (c : ℤˣ) (Δ' : MultiAnalyticData M) (f : (B →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ))
      (h : (surfaceComplex (M.pair j l hjl) W m B (X := MarkedSurface.refl M.Surface)
        (L j l)).IsMap (surfaceComplex (M.pair i l hil) W m C (X := MarkedSurface.refl M.Surface)
          (L i l)) f),
      markedMultiData (MarkedSurface.refl M.Surface) Δ' = Δ ∧
      IsSurfaceLowerHom W T m (X := MarkedSurface.refl M.Surface) hij hjl hil B C Δ' (L j l)
        (L i l) (ClassComplex.hom f h) ∧
      ∀ y v, f (.single y 1) v = (c * (q y * r v) : ℤˣ) *
        θ.sum fun t k => k * τ.levelCount (M.w m) K t.1 y.1 v.1 (0 + t.2) := by
  have h : M.curve i ∈ M.curve '' T ↔ M.curve j ∈ M.curve '' T :=
    iff_of_true (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
  have ht' := (isHatTop_twist_iff (W := W) h).2 ht
  obtain ⟨n₀, hn₀⟩ := SignRule.IsHatTop.exists_hasParity (isLawful_twist_absoluteRule _ _) r₁ ht'
  obtain ⟨c, n, hn, hc⟩ := exists_sum_eq_lowerMap (χ := classTwist W (M.curve '' T)) hs hab hbc
    H.product r₁ r₂ r₃ hK τ ht.hasOneTorsionClass hB hC
    (hp.of_disc_eq (disc_classTwist_eq_one h)) (hq.of_disc_eq (disc_classTwist_image hj hl))
    (hr.of_disc_eq (disc_classTwist_image hi hl)) hθ hn₀
  obtain ⟨Δ', f, hf, hΔ, hφ, hfe⟩ := exists_isSurfaceLowerHom_refl (L := L) (W := W) (T := T) hij
    hjl hil hi hj hl H (h₁.symm ▸ r₁) (h₂.symm ▸ r₂) r₃' (isRegularFamily_of_eqOn h₁ h₂ h₃ hK)
    (h₁.symm ▸ ht') (h₁.symm ▸ hn)
  refine ⟨c, Δ', f, hf, hΔ, hφ, fun x v => (hfe x v).trans ?_⟩
  rw [hc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end Official

end RefinedNotions.SignedNaturality
