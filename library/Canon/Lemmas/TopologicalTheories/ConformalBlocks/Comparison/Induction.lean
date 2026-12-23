/-
Genus zero decides a comparison of modular functors: the induction on the rank of the surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport

/-!
# The induction on the rank

A comparison on the surfaces of rank `2 * k` extends to those of rank `2 * (k + 1)`: transport it
along a non-separating cut, which may be replaced by any other one.

## Main results

* `FarTopology.ConformalBlocks.cutTransport_eq_of_nonseparating`: the cut does not matter.
* `FarTopology.ConformalBlocks.exists_isComparisonOn_succ`: the step of the induction.
* `FarTopology.ConformalBlocks.exists_isComparisonOn_all`: genus zero decides.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- A rank bound holds beyond. -/
theorem HasRankLE.mono {j k : ℕ} {S : MarkedSurface} (h : HasRankLE j S) (hjk : j ≤ k) :
    HasRankLE k S := fun x => (h x).trans (by omega)

/-- Maps which agree on the cut surface transport alike. -/
theorem glueTransport_congr {I J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A} {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ)
    (h : ∀ m, I (Labeled.mk S m) = J (Labeled.mk S m)) :
    glueTransport V W I G l = glueTransport V W J G l := by
  simp only [glueTransport, h]

/-- Maps which agree on the cut surface transport alike along a cut. -/
theorem cutTransport_congr {I J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A} {Y : MarkedSurface}
    (D : SurfaceCut Y) (l : Y.points → Λ)
    (h : ∀ m, I (Labeled.mk D.source m) = J (Labeled.mk D.source m)) :
    cutTransport V W I D l = cutTransport V W J D l := by
  rw [cutTransport, cutTransport, glueTransport_congr D.glueing _ h]

/-- Transport of bijective maps is bijective. -/
theorem bijective_glueTransport {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A} {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ)
    (h : ∀ m, Function.Bijective (I (Labeled.mk S m))) :
    Function.Bijective (glueTransport V W I G l) := by
  set E := DFinsupp.mapRange.linearEquiv fun μ =>
    LinearEquiv.ofBijective (I (Labeled.mk S (G.label l μ))) (h _)
  have hE : glueTransport V W I G l =
      ((V.glueIso G l).trans (E.trans (W.glueIso G l).symm)).toLinearMap := rfl
  rw [hE]
  exact LinearEquiv.bijective _

/-- The cut by glueing data and the identity. -/
def idCut {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') : SurfaceCut S' :=
  ⟨S, S', p, q, c, G, ⟨Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞,
    Morphism.isMarkedDiffeo_refl S'⟩⟩

/-- The cut by glueing data and the identity transports as the glueing does. -/
theorem cutTransport_idCut (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A) {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S')
    (hI : ∀ (m m₂ : S.points → Λ) (g : Labeled.mk S m ⟶ Labeled.mk S m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (l : S'.points → Λ) : cutTransport V W I (idCut G) l = glueTransport V W I G l := by
  refine LinearMap.ext fun x => ?_
  have h := map_cutTransport I (idCut G) hI (𝟙 (Labeled.mk S' l)) rfl x
  have hW : ∀ y : W.obj (Labeled.mk S' l), W.map (𝟙 (Labeled.mk S' l)) y = y := fun y => by
    rw [W.map_id]
    rfl
  have hV : ∀ y : V.obj (Labeled.mk S' l), V.map (𝟙 (Labeled.mk S' l)) y = y := fun y => by
    rw [V.map_id]
    rfl
  exact (hW _).symm.trans (h.trans (congrArg _ (hV x)))

/-- Transport of bijective maps along a cut is bijective. -/
theorem bijective_cutTransport {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A} {Y : MarkedSurface}
    (D : SurfaceCut Y) (l : Y.points → Λ)
    (h : ∀ m, Function.Bijective (I (Labeled.mk D.source m))) :
    Function.Bijective (cutTransport V W I D l) := by
  unfold cutTransport
  simp only [LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp
    ((bijective_glueTransport D.glueing _ h).comp (bijective_map V _))

variable
  (hdouble : ∀ {Y : MarkedSurface} (D D' : SurfaceCut Y), Disjoint D.curve D'.curve →
    ∃ (S S₁ S₂ U : MarkedSurface) (p q a b : S.points) (a₁ b₁ : S₁.points) (p₂ q₂ : S₂.points)
      (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier)))
      (d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier)))
      (c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier)))
      (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ U) (G₂ : S.Glueing a b d S₂)
      (G₂₁ : S₂.Glueing p₂ q₂ c₂ U) (k₁ : Morphism.MarkedDiffeo D.source S₁)
      (k₂ : Morphism.MarkedDiffeo D'.source S₂) (e : Morphism.MarkedDiffeo D.target U)
      (e' : Morphism.MarkedDiffeo D'.target U),
      G₁.collapse a₁ = a ∧ G₁.collapse b₁ = b ∧ G₂.collapse p₂ = p ∧ G₂.collapse q₂ = q ∧
      (∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)) ∧
      Morphism.Isotopic (D.diffeo.trans e) (D'.diffeo.trans e') ∧
      D.glueing.IsGluedMorphism G₁₂ ⟨Quot.mk _ k₁, 0⟩ ⟨Quot.mk _ e, 0⟩ ∧
      D'.glueing.IsGluedMorphism G₂₁ ⟨Quot.mk _ k₂, 0⟩ ⟨Quot.mk _ e', 0⟩)
  (hinduction : ∀ {Y : MarkedSurface}, ConnectedSpace Y.surface.carrier →
    ∀ (Q : SurfaceCut Y → Prop) (D₀ D₁ : SurfaceCut Y),
    ConnectedSpace D₀.source.surface.carrier → ConnectedSpace D₁.source.surface.carrier →
    (∀ (D : SurfaceCut Y) (e : Morphism.MarkedDiffeo Y D.target),
      Morphism.Isotopic D.diffeo e → Q D → Q { D with diffeo := e }) →
    (∀ D D' : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → Disjoint D.curve D'.curve → Q D → Q D') →
    (∀ D D' : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → CrossesOnce D.curve D'.curve → Q D → Q D') →
    Q D₀ → Q D₁)
  (hthird : ∀ {Y : MarkedSurface}, ConnectedSpace Y.surface.carrier →
    ∀ D D' : SurfaceCut Y, CrossesOnce D.curve D'.curve → ¬ HasRankLE 1 Y →
    ∃ D'' : SurfaceCut Y, ConnectedSpace D''.source.surface.carrier ∧
      Disjoint D.curve D''.curve ∧ Disjoint D'.curve D''.curve)
  (hexists : ∀ {Y : MarkedSurface}, ConnectedSpace Y.surface.carrier → ¬ HasRankLE 0 Y →
    ∃ D : SurfaceCut Y, ConnectedSpace D.source.surface.carrier)
  (haway : ∀ {Y : MarkedSurface}, ConnectedSpace Y.surface.carrier → ¬ HasRankLE 0 Y →
    ∀ D : SurfaceCut Y, ∃ D' : SurfaceCut Y, ConnectedSpace D'.source.surface.carrier ∧
      Disjoint D.curve D'.curve)
  (hsource : ∀ {Y : MarkedSurface} {k : ℕ} (D : SurfaceCut Y),
    ConnectedSpace D.source.surface.carrier → HasRankLE (k + 1) Y → HasRankLE k D.source)
  (hglueing : ∀ {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (_ : S.Glueing p q c S') {k : ℕ}, HasRankLE k S' → HasRankLE k S)
  (hdiffeo : ∀ {S T : MarkedSurface} (_ : Morphism.MarkedDiffeo S T) (k : ℕ),
    HasRankLE k S ↔ HasRankLE k T)
  (htorus : ∀ (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A),
    IsComparisonOn V W (HasRankLE 0) I → ∀ {Y : MarkedSurface},
    ConnectedSpace Y.surface.carrier → HasRankLE 1 Y → ∀ D D' : SurfaceCut Y,
    CrossesOnce D.curve D'.curve → ∀ (l : Y.points → Λ) (lD : D.target.points → Λ)
    (lD' : D'.target.points → Λ) (f : Labeled.mk Y l ⟶ Labeled.mk D.target lD)
    (f' : Labeled.mk Y l ⟶ Labeled.mk D'.target lD'),
    f.toMorphism.isotopyClass = Quot.mk _ D.diffeo →
    f'.toMorphism.isotopyClass = Quot.mk _ D'.diffeo →
    f.toMorphism.weight = 0 → f'.toMorphism.weight = 0 →
    ∀ (x : V.obj (Labeled.mk Y l)) (y z : W.obj (Labeled.mk Y l)),
    W.map f y = glueTransport V W I D.glueing lD (V.map f x) →
    W.map f' z = glueTransport V W I D'.glueing lD' (V.map f' x) → y = z)

include hdouble hglueing hdiffeo in
/-- Cuts along disjoint curves transport alike. -/
theorem cutTransport_eq_of_disjoint {j k : ℕ} (hkj : k ≤ j)
    (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE j A.toMarkedSurface →
      ∀ x, I B (V.map f x) = W.map f (I A x))
    (hg : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (m : S'.points → Λ), HasRankLE k S → HasRankLE j S' →
      I (Labeled.mk S' m) = glueTransport V W I G m)
    {Y : MarkedSurface} (D D' : SurfaceCut Y) (hD : HasRankLE j D.source)
    (hD' : HasRankLE k D'.source) (hdisj : Disjoint D.curve D'.curve) (l : Y.points → Λ) :
    cutTransport V W I D l = cutTransport V W I D' l := by
  obtain ⟨S, S₁, S₂, U, p, q, a, b, a₁, b₁, p₂, q₂, c, d, d₁, c₂, G₁, G₁₂, G₂, G₂₁, k₁, k₂, e,
    e', ha, hb, hp, hq, hG, hiso, hk₁, hk₂⟩ := hdouble D D' hdisj
  have h2 : HasRankLE k S₂ := (hdiffeo k₂ k).1 hD'
  have hS : HasRankLE k S := hglueing G₂ h2
  exact cutTransport_eq_of_doubleCut I D D' G₁ G₁₂ G₂ G₂₁ k₁ k₂ e e' ha hb hp hq hG hiso hk₁ hk₂
    (fun _ _ g => hn _ _ g hD) (fun _ _ g => hn _ _ g (hD'.mono hkj))
    (fun _ _ g => hn _ _ g hD) (fun _ _ g => hn _ _ g (hD'.mono hkj))
    (fun _ _ g => hn _ _ g (hS.mono hkj)) (fun m => hg G₁ m hS ((hdiffeo k₁ j).1 hD))
    (fun m => hg G₂ m hS (h2.mono hkj)) l

include hdouble hinduction hthird hsource hglueing hdiffeo htorus in
/-- **The non-separating cut does not matter.** -/
theorem cutTransport_eq_of_nonseparating {k : ℕ} (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hI : IsComparisonOn V W (HasRankLE k) I) {Y : MarkedSurface}
    (hY : ConnectedSpace Y.surface.carrier) (hk : ¬ HasRankLE k Y) (hk1 : HasRankLE (k + 1) Y)
    (D₀ D₁ : SurfaceCut Y) (h₀ : ConnectedSpace D₀.source.surface.carrier)
    (h₁ : ConnectedSpace D₁.source.surface.carrier) (l : Y.points → Λ) :
    cutTransport V W I D₁ l = cutTransport V W I D₀ l := by
  have hn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      ∀ x, I B (V.map f x) = W.map f (I A x) := fun A B f hA x => by
    obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    exact hI.natural A B f hA ((hdiffeo φ k).1 hA) x
  have hdisj : ∀ D D' : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → Disjoint D.curve D'.curve →
      cutTransport V W I D l = cutTransport V W I D' l := fun D D' hc hc' h =>
    cutTransport_eq_of_disjoint hdouble hglueing hdiffeo le_rfl I hn
      (fun G m h1 h2 => hI.glue G m h1 h2) D D' (hsource D hc hk1) (hsource D' hc' hk1) h l
  refine (hinduction hY (fun D => ConnectedSpace D.source.surface.carrier ∧
    cutTransport V W I D l = cutTransport V W I D₀ l) D₀ D₁ h₀ h₁ ?_ ?_ ?_ ⟨h₀, rfl⟩).2
  · rintro D e he ⟨hc, hQ⟩
    refine ⟨hc, Eq.trans (LinearMap.ext fun x => ?_) hQ⟩
    have hnat : ∀ (m m₂ : D.source.points → Λ)
        (g : Labeled.mk D.source m ⟶ Labeled.mk D.source m₂),
        ∀ x, I _ (V.map g x) = W.map g (I _ x) := fun _ _ g => hn _ _ g (hsource D hc hk1)
    refine (bijective_map W (pushHom e l 0)).injective ?_
    rw [map_cutTransport I { D with diffeo := e } hnat (pushHom e l 0) rfl,
      map_cutTransport I D hnat (pushHom e l 0) (Quot.sound he.symm)]
  · rintro D D' hc hc' h ⟨-, hQ⟩
    exact ⟨hc', (hdisj D D' hc hc' h).symm.trans hQ⟩
  · rintro D D' hc hc' h ⟨-, hQ⟩
    refine ⟨hc', Eq.trans ?_ hQ⟩
    by_cases h1 : HasRankLE 1 Y
    · obtain rfl : k = 0 := by
        by_contra h0
        exact hk (h1.mono (by omega))
      have hnat : ∀ D'' : SurfaceCut Y, ConnectedSpace D''.source.surface.carrier →
          ∀ (m m₂ : D''.source.points → Λ)
            (g : Labeled.mk D''.source m ⟶ Labeled.mk D''.source m₂),
          ∀ x, I _ (V.map g x) = W.map g (I _ x) :=
        fun D'' hc'' _ _ g => hn _ _ g (hsource D'' hc'' hk1)
      exact LinearMap.ext fun x => (htorus I hI hY h1 D D' h l _ _ (pushHom D.diffeo l 0)
        (pushHom D'.diffeo l 0) rfl rfl rfl rfl x _ _
        (map_cutTransport I D (hnat D hc) _ rfl x)
        (map_cutTransport I D' (hnat D' hc') _ rfl x)).symm
    · obtain ⟨D'', hc'', hd, hd'⟩ := hthird hY D D' h h1
      exact (hdisj D' D'' hc' hc'' hd').trans (hdisj D D'' hc hc'' hd).symm

variable
  (hextend : ∀ (k : ℕ) (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A),
    (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → Function.Bijective (I A)) →
    (∀ (A B : Labeled Λ) (f : A ⟶ B), ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → ∀ x, I B (V.map f x) = W.map f (I A x)) →
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A,
      (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
        HasRankLE k A.toMarkedSurface → J A = I A) ∧
      (∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
        W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x)) ∧
      (∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Function.Bijective (J A)) ∧
      (∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
        ∀ x, J B (V.map f x) = W.map f (J A x)) ∧
      ∀ j : ℕ, (∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ), ConnectedSpace S'.surface.carrier →
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l) →
        ∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ),
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l)
  (hunique : ∀ (k : ℕ) (I J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A),
    (∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Function.Bijective (I A)) →
    (∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Function.Bijective (J A)) →
    (∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      HasRankLE k B.toMarkedSurface → ∀ x, I B (V.map f x) = W.map f (I A x)) →
    (∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      HasRankLE k B.toMarkedSurface → ∀ x, J B (V.map f x) = W.map f (J A x)) →
    (∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
      W.unionIso A B (I (A.sum B) x) = TensorProduct.map (I A) (I B) (V.unionIso A B x)) →
    (∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
      W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x)) →
    (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → I A = J A) →
    ∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → I A = J A)

include hdouble hinduction hthird hexists haway hsource hglueing hdiffeo htorus hextend hunique in
/-- **The step of the induction.** -/
theorem exists_isComparisonOn_succ {k : ℕ} (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hI : IsComparisonOn V W (HasRankLE k) I) :
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A, IsComparisonOn V W (HasRankLE (k + 1)) J ∧
      ∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → J A = I A := by
  classical
  have hn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      ∀ x, I B (V.map f x) = W.map f (I A x) := fun A B f hA x => by
    obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    exact hI.natural A B f hA ((hdiffeo φ k).1 hA) x
  let I' : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A := fun A =>
    if h : ConnectedSpace A.toMarkedSurface.surface.carrier ∧ ¬ HasRankLE k A.toMarkedSurface then
      cutTransport V W I
        (hexists h.1 fun h0 => h.2 (h0.mono (Nat.zero_le k))).choose A.label
    else I A
  have hI'eq : ∀ (A : Labeled Λ), HasRankLE k A.toMarkedSurface → I' A = I A := fun A hA =>
    dif_neg fun h => h.2 hA
  have hI'cut : ∀ (Y : MarkedSurface) (l : Y.points → Λ),
      ConnectedSpace Y.surface.carrier → ¬ HasRankLE k Y → HasRankLE (k + 1) Y →
      ∀ D : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      I' (Labeled.mk Y l) = cutTransport V W I D l := by
    intro Y l hc hk hk1 D hD
    refine (dif_pos (show ConnectedSpace (Labeled.mk Y l).toMarkedSurface.surface.carrier ∧
      ¬ HasRankLE k (Labeled.mk Y l).toMarkedSurface from ⟨hc, hk⟩)).trans ?_
    exact cutTransport_eq_of_nonseparating hdouble hinduction hthird hsource hglueing hdiffeo
      htorus I hI hc hk hk1 D _ hD
      (hexists hc fun h0 => hk (h0.mono (Nat.zero_le k))).choose_spec l
  have hbij : ∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE (k + 1) A.toMarkedSurface → Function.Bijective (I' A) := by
    rintro ⟨Y, l⟩ hc hk1
    by_cases hk : HasRankLE k Y
    · rw [hI'eq ⟨Y, l⟩ hk]
      exact hI.bijective _ hk
    obtain ⟨D, hD⟩ := hexists hc fun h0 => hk (h0.mono (Nat.zero_le k))
    change Function.Bijective (I' (Labeled.mk Y l))
    rw [hI'cut Y l hc hk hk1 D hD]
    exact bijective_cutTransport D l fun m => hI.bijective _ (hsource D hD hk1)
  have hnat : ∀ (A B : Labeled Λ) (f : A ⟶ B),
      ConnectedSpace A.toMarkedSurface.surface.carrier → HasRankLE (k + 1) A.toMarkedSurface →
      ∀ x, I' B (V.map f x) = W.map f (I' A x) := by
    rintro ⟨Y, l⟩ ⟨Z, l'⟩ f hc hk1 x
    obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    by_cases hk : HasRankLE k Y
    · rw [hI'eq ⟨Y, l⟩ hk, hI'eq ⟨Z, l'⟩ ((hdiffeo φ k).1 hk)]
      exact hn ⟨Y, l⟩ ⟨Z, l'⟩ f hk x
    have hcZ : ConnectedSpace Z.surface.carrier :=
      φ.1.surjective.connectedSpace φ.1.continuous
    have hkZ : ¬ HasRankLE k Z := fun h => hk ((hdiffeo φ k).2 h)
    have hk1Z : HasRankLE (k + 1) Z := (hdiffeo φ _).1 hk1
    obtain ⟨D, hD⟩ := hexists hcZ fun h0 => hkZ (h0.mono (Nat.zero_le k))
    let D' : SurfaceCut Y := ⟨D.source, D.target, D.fst, D.snd, D.glueingMap, D.glueing,
      φ.trans D.diffeo⟩
    have hnD : ∀ (m m₂ : D.source.points → Λ)
        (g : Labeled.mk D.source m ⟶ Labeled.mk D.source m₂),
        ∀ x, I _ (V.map g x) = W.map g (I _ x) := fun _ _ g => hn _ _ g (hsource D hD hk1Z)
    change I' (Labeled.mk Z l') (V.map f x) = W.map f (I' (Labeled.mk Y l) x)
    rw [hI'cut Z l' hcZ hkZ hk1Z D hD, hI'cut Y l hc hk hk1 D' hD]
    refine (bijective_map W (pushHom D.diffeo l' 0)).injective ?_
    refine (map_cutTransport I D hnD (pushHom D.diffeo l' 0) rfl _).trans ?_
    refine Eq.trans ?_ (map_comp_apply W f (pushHom D.diffeo l' 0) _)
    refine Eq.trans ?_ (map_cutTransport I D' hnD (f ≫ pushHom D.diffeo l' 0)
      (by
        change Morphism.compClass (Quot.mk _ D.diffeo) f.toMorphism.isotopyClass = _
        rw [← hφ]
        rfl) x).symm
    exact congrArg _ (map_comp_apply V f (pushHom D.diffeo l' 0) x).symm
  obtain ⟨J, hJI, hJu, hJb, hJn, hJg⟩ := hextend (k + 1) I' hbij hnat
  have hJn' : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      HasRankLE k B.toMarkedSurface → ∀ x, J B (V.map f x) = W.map f (J A x) :=
    fun A B f hA _ => hJn A B f (hA.mono k.le_succ)
  have hJold : ∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → J A = I A :=
    hunique k J I (fun A hA => hJb A (hA.mono k.le_succ)) hI.bijective hJn' hI.natural
      (fun A B hA hB => hJu A B (hA.mono k.le_succ) (hB.mono k.le_succ)) hI.union
      fun A hc hA => (hJI A hc (hA.mono k.le_succ)).trans (hI'eq A hA)
  have hlow : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ), HasRankLE k S → HasRankLE (k + 1) S' →
      J (Labeled.mk S' l) = glueTransport V W J G l := @hJg k fun {S S'} {p q} {c} G l hc hS hS' => by
    rw [glueTransport_congr G l fun m => hJold (Labeled.mk S m) hS]
    by_cases hk : HasRankLE k S'
    · rw [hJold (Labeled.mk S' l) hk]
      exact hI.glue G l hS hk
    obtain ⟨D', hD', hd⟩ := haway hc (fun h0 => hk (h0.mono (Nat.zero_le k))) (idCut G)
    rw [hJI (Labeled.mk S' l) hc hS', hI'cut S' l hc hk hS' D' hD',
      ← cutTransport_idCut I G (fun _ _ g => hn _ _ g hS) l]
    exact (cutTransport_eq_of_disjoint hdouble hglueing hdiffeo le_rfl I hn
      (fun G m h1 h2 => hI.glue G m h1 h2) (idCut G) D' hS (hsource D' hD' hS') hd l).symm
  have hall : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ), HasRankLE (k + 1) S → HasRankLE (k + 1) S' →
      J (Labeled.mk S' l) = glueTransport V W J G l :=
    @hJg (k + 1) fun {S S'} {p q} {c} G l hc hS hS' => by
    by_cases hk : HasRankLE k S'
    · exact hlow G l (hglueing G hk) hS'
    obtain ⟨D', hD', hd⟩ := haway hc (fun h0 => hk (h0.mono (Nat.zero_le k))) (idCut G)
    rw [hJI (Labeled.mk S' l) hc hS', hI'cut S' l hc hk hS' D' hD',
      ← cutTransport_congr D' l fun m => hJold (Labeled.mk D'.source m) (hsource D' hD' hS'),
      ← cutTransport_idCut J G (fun _ _ g => hJn _ _ g hS) l]
    exact (cutTransport_eq_of_disjoint hdouble hglueing hdiffeo k.le_succ J hJn hlow (idCut G) D'
      hS (hsource D' hD' hS') hd l).symm
  exact ⟨J, ⟨hJb, fun A B f hA _ => hJn A B f hA, hJu, fun G l hS hS' => hall G l hS hS'⟩, hJold⟩

variable
  (hbound : ∀ S : MarkedSurface, ∃ k, HasRankLE k S)
  (hunion : ∀ {k : ℕ} {S T : MarkedSurface},
    HasRankLE k S → HasRankLE k T → HasRankLE k (S.union T))

include hdouble hinduction hthird hexists haway hsource hglueing hdiffeo htorus hextend hunique
  hbound hunion in
/-- **Genus zero decides**: a comparison on the surfaces of rank zero gives one on all. -/
theorem exists_isComparisonOn_all (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hI : IsComparisonOn V W (HasRankLE 0) I) :
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A, IsComparisonOn V W (fun _ => True) J := by
  classical
  have step := fun (k : ℕ) (J : {J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A //
      IsComparisonOn V W (HasRankLE k) J}) =>
    exists_isComparisonOn_succ hdouble hinduction hthird hexists haway hsource hglueing hdiffeo
      htorus hextend hunique J.1 J.2
  let seq : ∀ k : ℕ, {J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A //
      IsComparisonOn V W (HasRankLE k) J} := fun k =>
    Nat.rec ⟨I, hI⟩ (fun k J => ⟨(step k J).choose, (step k J).choose_spec.1⟩) k
  have hseq : ∀ (j m : ℕ), j ≤ m → ∀ A : Labeled Λ, HasRankLE j A.toMarkedSurface →
      (seq m).1 A = (seq j).1 A := by
    intro j m h
    induction h with
    | refl => exact fun A _ => rfl
    | @step m hjm ih =>
      exact fun A hA => ((step m (seq m)).choose_spec.2 A (hA.mono hjm)).trans (ih A hA)
  let J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A := fun A =>
    (seq (Nat.find (hbound A.toMarkedSurface))).1 A
  have hJ : ∀ (m : ℕ) (A : Labeled Λ), HasRankLE m A.toMarkedSurface → J A = (seq m).1 A :=
    fun m A hA => (hseq _ m (Nat.find_min' _ hA) A (Nat.find_spec (hbound A.toMarkedSurface))).symm
  refine ⟨J, fun A _ => ?_, fun A B f _ _ x => ?_, fun A B _ _ x => ?_,
    fun {S S'} {p q} {c} G l _ _ => ?_⟩
  · obtain ⟨m, hm⟩ := hbound A.toMarkedSurface
    rw [hJ m A hm]
    exact (seq m).2.bijective A hm
  · obtain ⟨m, hm⟩ := hbound A.toMarkedSurface
    obtain ⟨φ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    rw [hJ m A hm, hJ m B ((hdiffeo φ m).1 hm)]
    exact (seq m).2.natural A B f hm ((hdiffeo φ m).1 hm) x
  · obtain ⟨m₁, h₁⟩ := hbound A.toMarkedSurface
    obtain ⟨m₂, h₂⟩ := hbound B.toMarkedSurface
    have hA := h₁.mono (le_max_left m₁ m₂)
    have hB := h₂.mono (le_max_right m₁ m₂)
    rw [hJ _ A hA, hJ _ B hB, hJ (max m₁ m₂) (A.sum B) (hunion hA hB)]
    exact (seq _).2.union A B hA hB x
  · obtain ⟨m, hm⟩ := hbound S'
    rw [hJ m (Labeled.mk S' l) hm,
      glueTransport_congr G l fun n => hJ m (Labeled.mk S n) (hglueing G hm)]
    exact (seq m).2.glue G l (hglueing G hm) hm

end FarTopology.ConformalBlocks
