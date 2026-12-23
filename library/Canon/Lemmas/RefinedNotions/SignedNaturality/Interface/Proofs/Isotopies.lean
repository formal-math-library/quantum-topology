/-
Isotopies act trivially on the transitive systems of a theory of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.LocalTransport

/-!
# Isotopies and transitive systems of a theory of surfaces

Let every diffeomorphism of the surface of a diagram that is isotopic to the identity with the
basepoints at rest carry a transitive system to itself.  Then its morphisms are the identifications
of the system.

## Main definition

* `RefinedNotions.SignedNaturality.IsImage`: the images of the circles of a vertex.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.carryVertex_eq_of_isIsotopyOn`: isotopies off the
  circles.
* `RefinedNotions.SignedNaturality.SurfaceTheory.carryVertex_eq_vertexIso`: all isotopies.
* `RefinedNotions.SignedNaturality.SurfaceTheory.carryHom_eq_vertexIso`: the morphisms of isotopies.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Diffeomorphisms that are isotopic to the identity keep the classes of degree one. -/
theorem _root_.FurtherProofs.FloerNaturality.SurfaceMotion.IsTrivial.agreeOn {E : PointedDiagram}
    {X : SurfaceMotion E} (hX : X.IsTrivial) (L : Submodule ℤ (H1 E.Surface →ₗ[ℤ] ℤ))
    (κ : H1 E.Surface) : AgreeOn X.map L κ κ := fun l _ => by
  obtain ⟨Φ, hΦ, h⟩ := hX
  have e : (X.map.toHomeomorph : C(E.Surface, E.Surface)).Homotopic (.id _) :=
    ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => Φ p.1 p.2, hΦ.contMDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => hΦ.apply_zero x, fun x => by rw [← h]; rfl⟩⟩
  rw [pullback_eq_of_homotopic e, pullback_id]

/-- **Isotopies away from the circles** of a diagram: a path over each marked surface is joined to
itself over the surface that is marked by the end of the isotopy first. -/
theorem exists_isJoined_of_isIsotopyOn [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram}
    {S : Set D.Generator} (hS : IsClassClosed D S) {K P : Set D.Surface} (hK : IsCompact K)
    (hl : ∀ i t, D.lower i t ∉ K) (hu : ∀ i t, D.upper i t ∉ K)
    {φ : ℝ → D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : IsIsotopyOn K P φ)
    (hor : IsOrientationPreservingOn (φ 1) univ) (Y : MarkedSurface D.Surface) :
    ∃ (A : AnalyticData D)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d))
      (h₀ : _) (h₁ : _) (h₂ : _) (h₃ : _), PositiveDatum.IsJoined (S := S) ⟨Y, A, J, h₀, h₁⟩
        ⟨markedThrough ⟨D.Surface, φ 1, hor⟩ Y, A, J, h₂, h₃⟩ := by
  have hO : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨A, hA⟩ := exists_analyticData_of_isOpen hO hl hu
  obtain ⟨⟨J, hJ, hreg⟩⟩ := nonempty_lowPath (A := A) (p := 3) (S := S) (by norm_num)
    ENNReal.ofNat_ne_top Y
  have hor' := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy φ hφ.contMDiff hφ.apply_zero
  have hp := fun t => isPath_of_rest hO hA (hor' t) (hφ.eq_of_notMem t) Y hJ
  have hpos := fun t => LowPath.isPositivePath hS (X := markedThrough ⟨D.Surface, φ t, hor' t⟩ Y)
    (A := A) ⟨J, hp t, isLowRegular_of_rest hA (hor' t) (hφ.eq_of_notMem t) Y hl hu hreg⟩
  have h := PositiveDatum.IsStep.curve (S := S) (fun t => markedThrough ⟨D.Surface, φ t, hor' t⟩ Y)
    A (fun _ => J) (fun t₀ => isContinuousCurve_of_rest hO hA (φ := fun t => φ (t₀ + t))
      (hφ.contMDiff.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd))
      (fun t => hor' (t₀ + t)) (fun t => hφ.eq_of_notMem (t₀ + t)) Y hJ) hp 0 1 fun t _ => hpos t
  have h0 : ∀ (g : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hg) (_ : g = .refl _ _ _) (h₀ h₁)
      (q : PositiveDatum S), PositiveDatum.IsStep (S := S)
        ⟨markedThrough ⟨D.Surface, g, hg⟩ Y, A, J, h₀, h₁⟩ q →
      ∃ h₀ h₁, PositiveDatum.IsStep (S := S) ⟨Y, A, J, h₀, h₁⟩ q := by
    rintro _ _ rfl h₀ h₁ q h
    exact ⟨h₀, h₁, h⟩
  obtain ⟨h₀, h₁, h⟩ := h0 (φ 0) (hor' 0) (Diffeomorph.ext hφ.apply_zero) _ _ _ h
  exact ⟨A, J, h₀, h₁, _, _, .single h⟩

section Images

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))] {X : SurfaceMotion E}
  {v w : CircleVertex m f S R a₀ b₀}

/-- The circles of `w` are the images of those of `v`. -/
def IsImage (X : SurfaceMotion E) (v w : CircleVertex m f S R a₀ b₀) : Prop :=
  w.lower = X.family v.lower ∧ w.upper = X.family v.upper

/-- The circles of a vertex and their images. -/
theorem IsImage.isCarriedDiagram (h : IsImage X v w) (hk : E.k = 1) :
    IsCarriedDiagram (withCircles v.isLower v.isUpper v.crosses)
      (withCircles w.isLower w.isUpper w.crosses) X.map :=
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  ⟨hk, hk, X.isOrientationPreservingOn, fun k k' =>
    (congrFun X.comp_w k).trans (congrArg E.w (Subsingleton.elim k k')),
    congrArg (fun c => range (range ∘ c)) h.1.symm, congrArg (fun c => range (range ∘ c)) h.2.symm⟩

variable (hX : X.Carries m S R a₀ b₀ S R a₀ b₀)
include hX

/-- The generators of a vertex and their images. -/
theorem IsImage.mem (h : IsImage X v w) (hk : E.k = 1) : ∀ p ∈ {p | p.1 ∈ S v.lower v.upper},
    (h.isCarriedDiagram hk).generatorEquiv p ∈ {p | p.1 ∈ S w.lower w.upper} := fun p hp => by
  have e := (Conjugation.carries_iff_eq X.map.toHomeomorph _ _).1
    ((h.isCarriedDiagram hk).carries_iff.2 (rfl : (h.isCarriedDiagram hk).generatorEquiv p = _))
  show ((h.isCarriedDiagram hk).generatorEquiv p).1 ∈ S w.lower w.upper
  rw [← e, congrArg₂ S h.1 h.2]
  exact (hX.mem_iff v.isLower v.isUpper v.crosses v.related_lower v.related_upper _ p.2).2 hp

/-- **Images of a vertex**, with one path over each marked surface. -/
theorem exists_isImage (hR : IsSidedClass m S R) (hk : E.k = 1) (v : CircleVertex m f S R a₀ b₀)
    (Y : MarkedSurface E.Surface) : ∃ (r : CirclePath S v.isLower v.isUpper v.crosses (X.marked Y))
      (x : CircleVertex m f S R a₀ b₀), IsImage X v x ∧ IsCarried X.map r x.path := by
  obtain ⟨t⟩ : Nonempty (CirclePath S (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
    (X.crosses v.isLower v.isUpper v.crosses) Y) := nonempty_pathDatum _ _
  let x : CircleVertex m f S R a₀ b₀ := ⟨_, _, _, _, _, hX.lower v.related_lower,
    hX.upper v.related_upper, hX.setting_pair v.isSetting, Y, t⟩
  have i : IsImage X v x := ⟨rfl, rfl⟩
  exact ⟨_, x, i, isCarried_datum (i.isCarriedDiagram hk) (i.mem hX hk) (hR.isClassClosed v) t⟩

end Images

namespace SurfaceTheory

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} {κ : H1 E.Surface} {C : Type u} [Category.{v} C]
  [Fact (1 ≤ (3 : ℝ≥0∞))] (T : SurfaceTheory f C) (hR : IsSidedClass m S R)
  (hE : HasReferences m R a₀ b₀)

section Images

variable {X : SurfaceMotion E} (hX : X.Carries m S R a₀ b₀ S R a₀ b₀)
  {v u w x : CircleVertex m f S R a₀ b₀} (hκ : AgreeOn X.map (circleSpan a₀ ⊓ circleSpan b₀) κ κ)
include hX

/-- **The identifications with the object of a reference vertex**: a vertex and its image. -/
theorem vertexIso_comp_carryVertex_image
    (hv : IsCarried X.map v.path w.path) (hu : IsCarried X.map u.path x.path)
    (hw : IsImage X v w) (hx : IsImage X u x)
    (h₁ : R f ![v.lower, v.upper, u.upper] {0} {1, 2})
    (h₂ : R .minus ![u.lower, v.lower, u.upper] {0, 1} {2}) :
    ((T.on E m κ).vertexIso hR hE v u).hom ≫ T.carryVertex hκ hu =
      T.carryVertex hκ hv ≫ ((T.on E m κ).vertexIso hR hE w x).hom := by
  refine T.vertexIso_comp_carryVertex_reference hκ hR hE hR hE hv hu h₁ h₂ ?_ ?_
    fun {y z} hy hyS hyz => ?_
  · rw [hw.1, hw.2, hx.2]
    exact hX.setting_triple h₁
  · rw [hw.1, hx.1, hx.2]
    exact hX.setting_triple h₂
  · obtain rfl := (Conjugation.carries_iff_eq X.map.toHomeomorph _ _).1 hyz
    rw [hw.1, hx.2]
    exact (hX.mem_iff v.isLower u.isUpper ((hR.isSided h₂).choose.crosses 1 2 (by decide))
      v.related_lower u.related_upper _ hy).2 hyS

/-- **Isotopies off the circles** of a vertex carry each vertex to its image by the
identification. -/
theorem carryVertex_eq_of_isIsotopyOn {K : Set E.Surface} (hK : IsCompact K)
    {Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hΦ : IsIsotopyOn K (range E.w) Φ)
    (hXΦ : X.map = Φ 1) (hu : R .minus ![u.lower, u.upper] {0} {1})
    (hl : ∀ i t, u.lower i t ∉ K) (hu' : ∀ i t, u.upper i t ∉ K)
    (hv : IsCarried X.map v.path w.path) (hw : IsImage X v w) :
    T.carryVertex hκ hv = ((T.on E m κ).vertexIso hR hE v w).hom := by
  obtain ⟨X, hor, hb⟩ := X
  obtain rfl : X = Φ 1 := hXΦ
  have hs := hR.isSided hu
  have hk := hs.choose_spec.one
  have hst := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨A, J, h₀, h₁, h₂, h₃, hJ⟩ := exists_isJoined_of_isIsotopyOn
    (D := withCircles u.isLower u.isUpper u.crosses) hst.1 hK hl hu' hΦ hor u.surface
  obtain ⟨r, q, h, e⟩ := T.exists_carry_eq_transport (m := m) (κ := κ) hor
    (fun j => hΦ.eq_of_mem 1 _ (mem_range_self j)) (fun i t => hΦ.eq_of_notMem 1 _ (hl i t))
    (fun i t => hΦ.eq_of_notMem 1 _ (hu' i t)) hJ hk hst.1 hst.2
  let u₁ : CircleVertex m f S R a₀ b₀ := { u with surface := _, path := q }
  let u₂ : CircleVertex m f S R a₀ b₀ := { u with path := r }
  have e₁ : T.carryVertex (v := u₁) (w := u₂) hκ h = ((T.on E m κ).vertexIso hR hE u₁ u₂).hom :=
    (e _).trans (((T.on E m κ).isEdgeRelation_vertexIso hR hE).transport u₁ r (hk := hk)
      (hS := hst.1) (hord := hst.2) hu).symm
  have := hE.choose_spec.1
  have href := fun v : CircleVertex m f S R a₀ b₀ => (hE.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨⟨a, b⟩, ⟨hra, hrb⟩, k, k'⟩ :=
    (hE.choose_spec.2.1.and ((href v).and (href u))).exists
  have H := (hR.isSided k.2).choose
  obtain ⟨t⟩ : Nonempty (CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 2)
    (H.crosses 0 2 (by decide)) u.surface) := nonempty_pathDatum _ _
  obtain ⟨r', z, iz, hz⟩ := exists_isImage hX hR hk ⟨a, b, _, _, _, hra, hrb, hR.of_minus (hR.pair
    k.2 (i := 0) (j := 2) (by decide) (by simp) (by simp)), u.surface, t⟩ u.surface
  let y : CircleVertex m f S R a₀ b₀ := ⟨a, b, _, _, _, hra, hrb, hR.of_minus (hR.pair
    k.2 (i := 0) (j := 2) (by decide) (by simp) (by simp)), _, r'⟩
  have c₁ := T.vertexIso_comp_carryVertex_image hR hE hX hκ (v := u₁) (w := u₂) (u := y) h hz
    ⟨funext fun i => funext fun t => (hΦ.eq_of_notMem 1 _ (hl i t)).symm,
      funext fun i => funext fun t => (hΦ.eq_of_notMem 1 _ (hu' i t)).symm⟩ iz k'.1 k'.2
  have c₂ := T.vertexIso_comp_carryVertex_image hR hE hX hκ (u := y) hv hz hw iz k.1 k.2
  rw [e₁, (T.on E m κ).vertexIso_comp, ← (T.on E m κ).vertexIso_comp hR hE u₁ y z,
    cancel_epi] at c₁
  rw [c₁, (T.on E m κ).vertexIso_comp, ← (T.on E m κ).vertexIso_comp hR hE v w z, cancel_mono] at c₂
  exact c₂.symm

end Images

variable (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S R a₀ b₀ S R a₀ b₀)
include H

/-- **Isotopies carry each vertex to its image** by the identification. -/
theorem carryVertex_eq_vertexIso {X : SurfaceMotion E} (hX : X.IsTrivial)
    {v w : CircleVertex m f S R a₀ b₀} (hv : IsCarried X.map v.path w.path) (hw : IsImage X v w) :
    T.carryVertex (hX.agreeOn _ κ) hv = ((T.on E m κ).vertexIso hR hE v w).hom := by
  have hk : E.k = 1 := (hR.isSided v.isSetting).choose_spec.one
  obtain ⟨Φ, hΦ, hX'⟩ := id hX
  choose u hu hl hu' using v.exists_notMem hR hE H
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real E.Surface
  let O : E.Surface → Set E.Surface := fun p =>
    ((⋃ i, range ((u p).lower i)) ∪ ⋃ i, range ((u p).upper i))ᶜ
  have hO : ∀ p, IsOpen (O p) := fun p => by
    have hc := (withCircles (u p).isLower (u p).isUpper (u p).crosses).isClosed_circles
    exact ((isClosed_iUnion_of_finite fun i => (hc i).1).union
      (isClosed_iUnion_of_finite fun i => (hc i).2)).isOpen_compl
  have hcov : ⋃ p, O p = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, by
    rintro (h | h) <;> obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exacts [hl p i t ht, hu' p i t ht]⟩
  let A : (E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) → Prop := fun g =>
    ∃ Y : SurfaceMotion E, Y.map = g ∧ ∃ hY : Y.IsTrivial, ∀ {v w : CircleVertex m f S R a₀ b₀}
      (hv : IsCarried Y.map v.path w.path), IsImage Y v w →
        T.carryVertex (hY.agreeOn _ κ) hv = ((T.on E m κ).vertexIso hR hE v w).hom
  have hfrag : ∀ p, ∀ K ⊆ O p, IsCompact K → ∀ Ψ, IsIsotopyOn K (range E.w) Ψ → A (Ψ 1) := by
    intro p K hK hKc Ψ hΨ
    obtain ⟨Y, hYΨ, hY⟩ := exists_motion hΨ
    exact ⟨Y, hYΨ, hY, T.carryVertex_eq_of_isIsotopyOn hR hE (H Y hY) (hY.agreeOn _ κ) hKc hΨ hYΨ
      (hu p) (fun i t h => hK h (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
        fun i t h => hK h (.inr (mem_iUnion.2 ⟨i, t, rfl⟩))⟩
  have htrans : ∀ g g', A g → A g' → A (g.trans g') := by
    rintro _ _ ⟨Y, rfl, hY, h⟩ ⟨Y', rfl, hY', h'⟩
    refine ⟨Y.trans Y', rfl, hY.trans hY', fun {v w} hv hw => ?_⟩
    obtain ⟨-, y₀, i, -⟩ := exists_isImage (H Y hY) hR hk v w.surface
    have i' : IsImage Y' y₀ w := by
      rw [IsImage, i.1, i.2]
      exact hw
    let y : CircleVertex m f S R a₀ b₀ := { y₀ with
      surface := Y'.marked w.surface
      path := (i'.isCarriedDiagram hk).datum (i'.mem (H Y' hY') hk) w.path }
    have h₁ : IsCarried Y'.map y.path w.path :=
      isCarried_datum _ (i'.mem (H Y' hY') hk) (hR.isClassClosed y₀) w.path
    have h₂ : IsCarried Y.map v.path y.path :=
      ⟨i.isCarriedDiagram hk, i.mem (H Y hY) hk, hR.isClassClosed v, hv.path⟩
    have e : T.carryVertex (v := v) (w := y) (hY.agreeOn _ κ) h₂ ≫
        T.carryVertex (v := y) (w := w) (hY'.agreeOn _ κ) h₁ =
          T.carryVertex ((hY.trans hY').agreeOn _ κ) hv := T.carry_comp h₂ h₁ hv _ _ _
    rw [← e, h (w := y) h₂ i, h' (v := y) h₁ i', (T.on E m κ).vertexIso_comp]
  have hrefl : A (.refl _ _ _) := hfrag (E.w m) ∅ (empty_subset _) isCompact_empty
    (fun _ => .refl _ _ _) ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨Y, hYX, hY, h⟩ := isotopy_induction hO hcov hrefl htrans hfrag hΦ
  obtain rfl : Y = X := by
    cases X
    cases Y
    congr 1
    exact hYX.trans hX'
  exact h hv hw

/-- **Isotopies act as the identifications** on a transitive system that they carry to itself. -/
theorem carryHom_eq_vertexIso
    (H' : ∀ X : SurfaceMotion E, X.IsTrivial → IsSystemMap X.map m κ S R a₀ b₀ m κ S R a₀ b₀)
    {X : SurfaceMotion E} (hX : X.IsTrivial) (v v' : CircleVertex m f S R a₀ b₀) :
    T.carryHom (H' X hX) hR hE hR hE v v' = ((T.on E m κ).vertexIso hR hE v v').hom := by
  obtain ⟨r, x, i, h⟩ := exists_isImage (H X hX) hR (H' X hX).one v v'.surface
  rw [T.carryHom_eq (H' X hX) hR hE hR hE v v' (u := { v with surface := _, path := r }) h,
    T.carryVertex_eq_vertexIso hR hE H hX (v := { v with surface := _, path := r }) h i,
    (T.on E m κ).vertexIso_comp, (T.on E m κ).vertexIso_comp]

end SurfaceTheory

end RefinedNotions.SignedNaturality
