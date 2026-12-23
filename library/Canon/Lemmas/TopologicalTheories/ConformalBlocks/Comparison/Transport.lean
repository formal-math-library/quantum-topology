/-
Transport of a comparison of modular functors along cuts of a marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Cuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom

/-!
# Transport along cuts

A cut of a marked surface transports a comparison of the cut surface to the surface.  The map does
not see the integers of the morphisms used, is carried along by diffeomorphisms, and is the same
for two cuts which come from one double cut.

## Main results

* `FarTopology.ConformalBlocks.cutTransport`: the transported map.
* `FarTopology.ConformalBlocks.map_cutTransport`: its defining property, for every morphism over
  the diffeomorphism of the cut.
* `FarTopology.ConformalBlocks.glueTransport_natural`: glued morphisms commute with transport.
* `FarTopology.ConformalBlocks.cutTransport_eq_of_doubleCut`: cuts from one double cut agree.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} {X Y : MarkedSurface}

/-- The labelling carried to the target of a diffeomorphism of marked surfaces. -/
def pushLabel (φ : Morphism.MarkedDiffeo X Y) (l : X.points → Λ) : Y.points → Λ := fun y =>
  l ⟨φ.1.symm y, (φ.2.symm.apply_mem_points_iff y).2 y.2⟩

/-- A diffeomorphism carries a labelling to the pushed labelling. -/
theorem pushLabel_apply (φ : Morphism.MarkedDiffeo X Y) (l : X.points → Λ) (x : X.points) :
    pushLabel φ l ⟨φ.1 x, (φ.2.apply_mem_points_iff x).2 x.2⟩ = l x :=
  congrArg l (Subtype.ext (φ.1.symm_apply_apply x))

/-- A labelling preserved by a morphism is the pushed one. -/
theorem eq_pushLabel {f : Morphism X Y} {φ : Morphism.MarkedDiffeo X Y}
    (hφ : Quot.mk _ φ = f.isotopyClass) {l : X.points → Λ} {l' : Y.points → Λ}
    (hf : f.PreservesLabels l l') : l' = pushLabel φ l := by
  funext y
  unfold pushLabel
  rw [← hf φ hφ ⟨φ.1.symm y, (φ.2.symm.apply_mem_points_iff y).2 y.2⟩]
  exact congrArg l' (Subtype.ext (φ.1.apply_symm_apply y).symm)

/-- The morphism of labelled marked surfaces of a diffeomorphism and an integer. -/
def pushHom (φ : Morphism.MarkedDiffeo X Y) (l : X.points → Λ) (s : ℤ) :
    Labeled.mk X l ⟶ Labeled.mk Y (pushLabel φ l) :=
  ⟨⟨Quot.mk _ φ, s⟩, Morphism.preservesLabels_of_mk φ rfl fun x => pushLabel_apply φ l x⟩

variable [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- A morphism acts invertibly. -/
theorem bijective_map (W : BordismB.ModularFunctor Λ) {A B : Labeled Λ} (f : A ⟶ B) :
    Function.Bijective (W.map f) := by
  have := isIso_labeledHom f
  exact (FGModuleCat.isoToLinearEquiv (W.toFunctor.mapIso (asIso f))).bijective

/-- The value of a morphism on a composite. -/
theorem map_comp_apply (W : BordismB.ModularFunctor Λ) {A B C : Labeled Λ} (f : A ⟶ B)
    (g : B ⟶ C) (x : W.obj A) : W.map (f ≫ g) x = W.map g (W.map f x) := by
  rw [W.map_comp]
  rfl

section Glued

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

omit [Finite Λ] in
/-- A morphism from which a morphism preserving two labellings is glued preserves the labellings
of the cut surfaces. -/
theorem preservesLabels_of_isGluedMorphism {G : S.Glueing p q c S'}
    {G₂ : T.Glueing p₂ q₂ c₂ T'} {f : Morphism S T} {f' : Morphism S' T'}
    (hf : G.IsGluedMorphism G₂ f f') {l : S'.points → Λ} {l₂ : T'.points → Λ}
    (hl : f'.PreservesLabels l l₂) (μ : Λ) :
    f.PreservesLabels (G.label l μ) (G₂.label l₂ μ) := by
  obtain ⟨-, h, h', hh, hh', hp, hq, hoff⟩ := hf
  refine Morphism.preservesLabels_of_mk h hh fun x => ?_
  by_cases h1 : x = p
  · subst h1
    rw [G.label_left]
    exact (congrArg _ (Subtype.ext hp)).trans (G₂.label_left _ _)
  by_cases h2 : x = q
  · subst h2
    rw [G.label_right]
    exact (congrArg _ (Subtype.ext hq)).trans (G₂.label_right _ _)
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x h1 h2
  have e : G₂.collapse (h'.1 y) = h.1 x := by
    rw [hoff y ((G.mem_points_iff y).1 y.2).1, hy]
  rw [G.label_collapse _ μ y x hy,
    G₂.label_collapse _ μ ⟨h'.1 y, (h'.2.apply_mem_points_iff y).2 y.2⟩ _ e, hl h' hh' y]

/-- Glued morphisms commute with transport. -/
theorem glueTransport_natural (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') {l : S'.points → Λ}
    {l₂ : T'.points → Λ} (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂) (f : Morphism S T)
    (hf : G.IsGluedMorphism G₂ f f'.toMorphism)
    (hI : ∀ (m : S.points → Λ) (m₂ : T.points → Λ) (g : Labeled.mk S m ⟶ Labeled.mk T m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (x : V.obj (Labeled.mk S' l)) :
    glueTransport V W I G₂ l₂ (V.map f' x) = W.map f' (glueTransport V W I G l x) := by
  let F : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ) := fun μ =>
    ⟨f, preservesLabels_of_isGluedMorphism hf f'.preservesLabels μ⟩
  refine (W.glueIso G₂ l₂).injective (DFinsupp.ext fun μ => ?_)
  rw [glueIso_glueTransport_apply, V.glueIso_map G G₂ l l₂ f' F (fun _ => hf) x μ, hI,
    W.glueIso_map G G₂ l l₂ f' F (fun _ => hf), glueIso_glueTransport_apply]

omit [Finite Λ] in
/-- The same diffeomorphisms glue with any one integer on both. -/
theorem isGluedMorphism_weight {G : S.Glueing p q c S'} {G₂ : T.Glueing p₂ q₂ c₂ T'}
    {f : Morphism S T} {f' : Morphism S' T'} (hf : G.IsGluedMorphism G₂ f f') (s : ℤ) :
    G.IsGluedMorphism G₂ ⟨f.isotopyClass, s⟩ ⟨f'.isotopyClass, s⟩ :=
  ⟨rfl, hf.2⟩

end Glued

variable (V W) in
/-- The map which a cut transports to the surface from the maps of the cut surface. -/
def cutTransport (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A) (D : SurfaceCut X)
    (l : X.points → Λ) : V.obj (Labeled.mk X l) →ₗ[ℂ] W.obj (Labeled.mk X l) :=
  (LinearEquiv.ofBijective (W.map (pushHom D.diffeo l 0)).hom.hom
      (bijective_map W _)).symm.toLinearMap ∘ₗ
    glueTransport V W I D.glueing (pushLabel D.diffeo l) ∘ₗ
      (V.map (pushHom D.diffeo l 0)).hom.hom

/-- A morphism over the diffeomorphism of a cut carries the transported map to the transport of
the glueing. -/
theorem map_cutTransport (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A) (D : SurfaceCut X)
    (hI : ∀ (m m₂ : D.source.points → Λ)
      (g : Labeled.mk D.source m ⟶ Labeled.mk D.source m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    {l : X.points → Λ} {l' : D.target.points → Λ}
    (f : Labeled.mk X l ⟶ Labeled.mk D.target l')
    (hf : f.toMorphism.isotopyClass = Quot.mk _ D.diffeo) (x : V.obj (Labeled.mk X l)) :
    W.map f (cutTransport V W I D l x) = glueTransport V W I D.glueing l' (V.map f x) := by
  obtain rfl : l' = pushLabel D.diffeo l := eq_pushLabel hf.symm f.preservesLabels
  set e := pushHom D.diffeo l 0
  have h0 : W.map e (cutTransport V W I D l x) =
      glueTransport V W I D.glueing _ (V.map e x) :=
    LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (W.map e).hom.hom (bijective_map W _)) _
  let id0 : ℤ → (Labeled.mk D.target (pushLabel D.diffeo l) ⟶
      Labeled.mk D.target (pushLabel D.diffeo l)) := fun s =>
    ⟨⟨(Morphism.id D.target).isotopyClass, s⟩,
      (Morphism.preservesLabels_id D.target (pushLabel D.diffeo l) :)⟩
  obtain ⟨s, hs⟩ : ∃ s, f = e ≫ id0 s := by
    refine ⟨f.toMorphism.weight - (e ≫ id0 0).toMorphism.weight, Labeled.Hom.ext ?_⟩
    refine Morphism.ext ?_ ?_
    · rw [hf]
      change Quot.mk _ D.diffeo = Morphism.compClass (Morphism.id D.target).isotopyClass
        (Quot.mk _ D.diffeo)
      exact Quot.sound (Morphism.mk_eq_mk_iff.1 rfl)
    · change f.toMorphism.weight = (Morphism.comp _ _).weight
      rw [show (e ≫ id0 0).toMorphism.weight =
        (Morphism.comp (id0 0).toMorphism e.toMorphism).weight from rfl]
      simp only [Morphism.comp, id0, Labeled.Hom.toMorphism]
      ring
  rw [hs, map_comp_apply, map_comp_apply, h0]
  exact (glueTransport_natural I D.glueing D.glueing (id0 s) ⟨(Morphism.id D.source).isotopyClass, s⟩
    (isGluedMorphism_weight D.glueing.isGluedMorphism_id s) hI _).symm

/-- Two cuts of one surface which come from one double cut transport alike. -/
theorem cutTransport_eq_of_doubleCut (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (D D' : SurfaceCut X) {S S₁ S₂ U : MarkedSurface} {p q a b : S.points}
    {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
    (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ U) (G₂ : S.Glueing a b d S₂)
    (G₂₁ : S₂.Glueing p₂ q₂ c₂ U) (k₁ : Morphism.MarkedDiffeo D.source S₁)
    (k₂ : Morphism.MarkedDiffeo D'.source S₂) (e : Morphism.MarkedDiffeo D.target U)
    (e' : Morphism.MarkedDiffeo D'.target U)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (hiso : Morphism.Isotopic (D.diffeo.trans e) (D'.diffeo.trans e'))
    (hk₁ : D.glueing.IsGluedMorphism G₁₂ ⟨Quot.mk _ k₁, 0⟩ ⟨Quot.mk _ e, 0⟩)
    (hk₂ : D'.glueing.IsGluedMorphism G₂₁ ⟨Quot.mk _ k₂, 0⟩ ⟨Quot.mk _ e', 0⟩)
    (hD : ∀ (m m₂ : D.source.points → Λ)
      (g : Labeled.mk D.source m ⟶ Labeled.mk D.source m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (hD' : ∀ (m m₂ : D'.source.points → Λ)
      (g : Labeled.mk D'.source m ⟶ Labeled.mk D'.source m₂),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (h1 : ∀ (m : D.source.points → Λ) (m₂ : S₁.points → Λ)
      (g : Labeled.mk D.source m ⟶ Labeled.mk S₁ m₂), ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (h2 : ∀ (m : D'.source.points → Λ) (m₂ : S₂.points → Λ)
      (g : Labeled.mk D'.source m ⟶ Labeled.mk S₂ m₂), ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (hS : ∀ (m m' : S.points → Λ) (g : Labeled.mk S m ⟶ Labeled.mk S m'),
      ∀ x, I _ (V.map g x) = W.map g (I _ x))
    (hG₁ : ∀ m, I (Labeled.mk S₁ m) = glueTransport V W I G₁ m)
    (hG₂ : ∀ m, I (Labeled.mk S₂ m) = glueTransport V W I G₂ m) (l : X.points → Λ) :
    cutTransport V W I D l = cutTransport V W I D' l := by
  set f := pushHom D.diffeo l 0
  set f' := pushHom D'.diffeo l 0
  let lU := pushLabel (D.diffeo.trans e) l
  have hlU : ∀ y : X.points, lU ⟨e'.1 (D'.diffeo.1 y),
      ((D'.diffeo.trans e').2.apply_mem_points_iff y).2 y.2⟩ = l y := fun y => by
    rw [← pushLabel_apply (D.diffeo.trans e) l y]
    exact congrArg _ (Subtype.ext (hiso.apply_eq y.2).symm)
  have hl' : lU = pushLabel e' (pushLabel D'.diffeo l) := by
    funext u
    have key := hlU ⟨D'.diffeo.1.symm (e'.1.symm u), ((D'.diffeo.trans e').2.symm.apply_mem_points_iff u).2 u.2⟩
    refine (congrArg lU (Subtype.ext ?_)).trans key
    exact ((congrArg e'.1 (D'.diffeo.1.apply_symm_apply _)).trans (e'.1.apply_symm_apply _)).symm
  have hl : lU = pushLabel e (pushLabel D.diffeo l) := rfl
  let E : ℤ → (Labeled.mk D.target (pushLabel D.diffeo l) ⟶ Labeled.mk U lU) := fun s =>
    ⟨⟨Quot.mk _ e, s⟩, hl ▸ (pushHom e (pushLabel D.diffeo l) s).preservesLabels⟩
  let E' : ℤ → (Labeled.mk D'.target (pushLabel D'.diffeo l) ⟶ Labeled.mk U lU) := fun s =>
    ⟨⟨Quot.mk _ e', s⟩, hl' ▸ (pushHom e' (pushLabel D'.diffeo l) s).preservesLabels⟩
  obtain ⟨s, hs⟩ : ∃ s, f' ≫ E' s = f ≫ E 0 := by
    refine ⟨(f ≫ E 0).toMorphism.weight - (f' ≫ E' 0).toMorphism.weight, Labeled.Hom.ext ?_⟩
    refine Morphism.ext (Quot.sound hiso.symm) ?_
    rw [show (f' ≫ E' 0).toMorphism.weight =
      (Morphism.comp (E' 0).toMorphism f'.toMorphism).weight from rfl]
    change (Morphism.comp _ _).weight = _
    simp only [Morphism.comp, E', Labeled.Hom.toMorphism]
    ring
  have h12 := glueTransport_eq_of_doubleCut I G₁ G₁₂ G₂ G₂₁ ha hb hp hq hG hS hG₁ hG₂ lU
  refine LinearMap.ext fun x => (bijective_map W (f ≫ E 0)).injective ?_
  rw [map_comp_apply, map_cutTransport I D hD f rfl,
    ← glueTransport_natural I D.glueing G₁₂ (E 0) ⟨Quot.mk _ k₁, 0⟩ hk₁ h1, ← map_comp_apply, h12,
    ← hs, map_comp_apply, map_comp_apply, map_cutTransport I D' hD' f' rfl,
    ← glueTransport_natural I D'.glueing G₂₁ (E' s) ⟨Quot.mk _ k₂, s⟩
      (isGluedMorphism_weight hk₂ s) h2]

end FarTopology.ConformalBlocks
