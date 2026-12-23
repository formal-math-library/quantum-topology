/-
The functor of skein categories induced by an embedding of surfaces: its values, its
linearity, and the functors of identities, inclusions and composites.
-/
import Canon.Lemmas.RibbonGraph.Surface.FunctorExt
import Canon.Lemmas.RibbonGraph.Surface.BoundaryMap

/-!
# The functor induced by an embedding of surfaces

This file computes `RibbonGraphB.SkeinCat.induced`: its values on objects and on the morphisms
of diagrams, its linearity, and the functors induced by an identity, by an inclusion and by a
composite. A linear functor with these values on objects and diagrams is the induced functor.

The functor sends the object of a boundary `X` to the object of the image of `X`, an equality
of objects that does not hold by definition. So its value on the morphism of a diagram and the
morphism of the image diagram, which lie between equal objects, are compared with `HEq`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P]
  [IsOrientedAtlas P]

/-! ### Differentials of identities and composites -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The differential of the identity times the identity of the line is the identity. -/
theorem mapDeriv_id (p : M) (v : ℝ × ℝ × ℝ) : mapDeriv (id : M → M) p v = v := by
  unfold mapDeriv
  rw [mfderiv_id]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The differential of the identity of a surface has a positive determinant. -/
theorem det_mfderiv_id_pos (p : M) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_id]
  have h : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
    simp [ContinuousLinearMap.det]
  exact one_pos.trans_eq h.symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P] [IsOrientedAtlas P] in
/-- The chain rule for the differentials of the maps `f × id`. -/
theorem mapDeriv_comp {f : M → N} {g : N → P} {p : M}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (f p))
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) (v : ℝ × ℝ × ℝ) :
    mapDeriv (g ∘ f) p v = mapDeriv g (f p) (mapDeriv f p v) := by
  unfold mapDeriv
  rw [mfderiv_comp p hg hf]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P] [IsOrientedAtlas P] in
/-- The determinant of the differential of a composite of maps of surfaces is the product of
the determinants of their differentials. -/
theorem det_mfderiv_comp {f : M → N} {g : N → P} {p : M}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (f p))
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (f p) : ℝ × ℝ →L[ℝ] ℝ × ℝ).det *
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  (congrArg ContinuousLinearMap.det (mfderiv_comp p hg hf)).trans (LinearMap.det_comp _ _)

/-! ### Equal diagrams -/

namespace SurfaceDiagram

/-- Two diagrams over a surface whose bottoms are equal, whose tops are equal, and which have
the same graph, colouring, ribbons, framings and coupons are equal. -/
theorem heq_of_data {U : Opens M} {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hA : A = A')
    (hB : B = B') {S : SurfaceDiagram U A B} {S' : SurfaceDiagram U A' B'}
    (hg : S.graph = S'.graph) (hc : HEq S.colouring S'.colouring) (hs : HEq S.strand S'.strand)
    (hf : HEq S.framing S'.framing) (hp : HEq S.plaque S'.plaque) : HEq S S' := by
  subst hA hB
  cases S
  cases S'
  simp only at hg
  subst hg
  simp only [heq_eq_eq] at hc hs hf hp
  subst hc hs hf hp
  rfl

/-- Equal diagrams between equal boundaries have the same figure. -/
theorem figure_eq_of_heq {U : Opens M} {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A = A') (hB : B = B') {S : SurfaceDiagram U A B} {S' : SurfaceDiagram U A' B'}
    (h : HEq S S') : S.figure = S'.figure := by
  subst hA hB
  rw [eq_of_heq h]

variable {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The image of a diagram over `U` under the identity, as a diagram over a larger open subset
`V`, is the diagram itself over `V`. -/
theorem map_id_heq (S : SurfaceDiagram U A B) {V : Opens M} (h : U ≤ V)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : M → M)) (hV : ∀ p ∈ U, id p ∈ V)
    (hinj : InjOn (id : M → M) U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    HEq (S.map id V hf hV hinj hdet) (S.inclusion h) :=
  heq_of_data (A.map_id_eq_inclusion h hV hinj _) (B.map_id_eq_inclusion h hV hinj _) rfl HEq.rfl
    (heq_of_eq rfl) (heq_of_eq (funext fun _ => funext fun _ => mapDeriv_id _ _)) (heq_of_eq rfl)

/-- The image of the image of a diagram is its image under the composite. -/
theorem map_map_heq (S : SurfaceDiagram U A B) (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (g : N → P) (W : Opens P) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g)
    (hW : ∀ p ∈ V, g p ∈ W) (hinj' : InjOn g V)
    (hdet' : ∀ p ∈ V, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hgf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ f)) (hW' : ∀ p ∈ U, (g ∘ f) p ∈ W)
    (hinj'' : InjOn (g ∘ f) U)
    (hdet'' : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    HEq ((S.map f V hf hV hinj hdet).map g W hg hW hinj' hdet')
      (S.map (g ∘ f) W hgf hW' hinj'' hdet'') :=
  heq_of_data
    (A.map_map f V hV hinj _ g W hW hinj' _ (fun p _ => hf.mdifferentiableAt (by simp))
      (fun p _ => hg.mdifferentiableAt (by simp)) hW' hinj'' _)
    (B.map_map f V hV hinj _ g W hW hinj' _ (fun p _ => hf.mdifferentiableAt (by simp))
      (fun p _ => hg.mdifferentiableAt (by simp)) hW' hinj'' _) rfl HEq.rfl (heq_of_eq rfl)
    (heq_of_eq (funext fun _ => funext fun _ => (mapDeriv_comp (hg.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) _).symm)) (heq_of_eq rfl)

/-- The image of the vertical ribbon over a framed point under an embedding of surfaces is the
vertical ribbon over the image of the framed point. -/
theorem map_vertical_heq (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (X : C) (ε : Bool) (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    HEq ((vertical U ξ hξ hv X ε).map f V hf hV hinj hdet)
      (vertical V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ) (hV _ hξ)
        ((map_ne_zero_iff _ (injective_of_det_pos (hdet _ hξ))).2 hv) X ε) :=
  heq_of_data (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj _)
    (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj _) rfl HEq.rfl (heq_of_eq rfl)
    (heq_of_eq rfl) (heq_of_eq (funext fun c => c.elim0))

end SurfaceDiagram

/-! ### Functors out of the skein category -/

namespace SkeinCat

section Ext

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M}

/-- Equal diagrams between equal boundaries give the same morphism of the skein category. -/
theorem homMk_heq {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hA : A = A') (hB : B = B')
    {S : SurfaceDiagram U A B} {S' : SurfaceDiagram U A' B'} (h : HEq S S') :
    HEq (homMk k θ S) (homMk k θ S') := by
  subst hA hB
  rw [eq_of_heq h]

/-- A functor sends equal morphisms between equal objects to equal morphisms. -/
theorem map_heq {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (G : 𝒜 ⥤ ℬ) {a b a' b' : 𝒜}
    (ha : a = a') (hb : b = b') {φ : a ⟶ b} {ψ : a' ⟶ b'} (h : HEq φ ψ) :
    HEq (G.map φ) (G.map ψ) := by
  subst ha hb
  rw [eq_of_heq h]

/-- Linear combinations, with the same coefficients, of equal morphisms between equal objects
are equal. -/
theorem sum_smul_heq {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟] {a b a' b' : 𝒟}
    (ha : a = a') (hb : b = b') {n : ℕ} (c : Fin n → k) {φ : Fin n → (a ⟶ b)}
    {ψ : Fin n → (a' ⟶ b')} (h : ∀ i, HEq (φ i) (ψ i)) :
    HEq (∑ i, c i • φ i) (∑ i, c i • ψ i) := by
  subst ha hb
  rw [funext fun i => eq_of_heq (h i)]

end Ext

section Induced

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) [T2Space N]
  (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)

include hf in
/-- For an orientation-preserving embedding the induced functor has the values that the
embedding prescribes: it is the one functor that has them. -/
theorem isInduced_induced :
    IsInduced k θ f hV hinj.injOn (fun p _ => hdet p)
      (induced k θ f hV hinj.injOn fun p _ => hdet p) := by
  have h := existsUnique_isInduced k θ f hf hinj hdet hV
  unfold induced
  rw [dif_pos h]
  exact h.exists.choose_spec

include hf in
/-- The functor induced by an embedding is additive on morphisms. -/
theorem induced_map_add {P Q : SkeinCat k θ U} (g h : P ⟶ Q) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).map (g + h) =
      (induced k θ f hV hinj.injOn fun p _ => hdet p).map g +
        (induced k θ f hV hinj.injOn fun p _ => hdet p).map h :=
  (isInduced_induced k θ f hf hinj hdet hV).1 g h

include hf in
/-- The functor induced by an embedding commutes with multiples. -/
theorem induced_map_smul {P Q : SkeinCat k θ U} (r : k) (g : P ⟶ Q) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).map (r • g) =
      r • (induced k θ f hV hinj.injOn fun p _ => hdet p).map g :=
  (isInduced_induced k θ f hf hinj hdet hV).2.1 r g

include hf in
/-- The functor induced by an embedding sends a boundary to its image. -/
theorem induced_obj (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).obj (obj k θ X) =
      obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)) :=
  (isInduced_induced k θ f hf hinj hdet hV).2.2.1 X

/-- The functor induced by an embedding sends the morphism of a diagram to the morphism of its
image. -/
theorem induced_map_homMk {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map (homMk k θ T))
      (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p)) :=
  ((isInduced_iff k θ f hf hinj hdet hV _).1 (isInduced_induced k θ f hf hinj hdet hV)).2.2.2 T

include hf in
/-- The functor induced by an embedding is additive. -/
theorem induced_additive : (induced k θ f hV hinj.injOn fun p _ => hdet p).Additive :=
  ⟨induced_map_add k θ f hf hinj hdet hV _ _⟩

/-- The functor induced by an embedding sends a linear combination of diagrams to the linear
combination, with the same coefficients, of their images. -/
theorem induced_map_sum {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (c : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y) :
    HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map (∑ i, c i • homMk k θ (T i)))
      (∑ i, c i • homMk k θ ((T i).map f V hf hV hinj.injOn fun p _ => hdet p)) := by
  have := induced_additive k θ f hf hinj hdet hV
  rw [Functor.map_sum]
  simp only [induced_map_smul k θ f hf hinj hdet hV]
  exact sum_smul_heq k (induced_obj k θ f hf hinj hdet hV X) (induced_obj k θ f hf hinj hdet hV Y)
    c fun i => induced_map_homMk k θ f hf hinj hdet hV (T i)

include hf in
/-- The functor induced by an embedding is injective on objects. -/
theorem induced_obj_injective :
    Function.Injective (induced k θ f hV hinj.injOn fun p _ => hdet p).obj := by
  intro A B h
  obtain ⟨X, rfl⟩ := (obj_bijective k θ).2 A
  obtain ⟨Y, rfl⟩ := (obj_bijective k θ).2 B
  rw [induced_obj k θ f hf hinj hdet hV, induced_obj k θ f hf hinj hdet hV] at h
  exact congrArg _ (SurfaceBoundary.map_injective f V hV hinj.injOn _ ((obj_bijective k θ).1 h))

/-- A functor of skein categories that is additive, commutes with multiples, sends every
boundary to its image under an embedding and the morphism of every diagram to the morphism of
its image is the functor induced by the embedding. -/
theorem eq_induced {G : SkeinCat k θ U ⥤ SkeinCat k θ V}
    (hadd : ∀ {A B : SkeinCat k θ U} (g h : A ⟶ B), G.map (g + h) = G.map g + G.map h)
    (hsmul : ∀ {A B : SkeinCat k θ U} (a : k) (g : A ⟶ B), G.map (a • g) = a • G.map g)
    (hobj : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, G.obj (obj k θ X) =
      obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)))
    (hmap : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      HEq (G.map (homMk k θ T)) (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p))) :
    G = induced k θ f hV hinj.injOn fun p _ => hdet p :=
  (existsUnique_isInduced k θ f hf hinj hdet hV).unique
    ((isInduced_iff k θ f hf hinj hdet hV G).2 ⟨hadd, hsmul, hobj, hmap⟩)
    (isInduced_induced k θ f hf hinj hdet hV)

include hf in
/-- The functor induced by a composite of embeddings is the composite of the functors that
they induce. -/
theorem induced_comp [T2Space P] (g : N → P)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g) (hinj' : Function.Injective g)
    (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    {W : Opens P} (hW : ∀ p ∈ V, g p ∈ W)
    (hgf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ f)) (hinj'' : Function.Injective (g ∘ f))
    (hdet'' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hW' : ∀ p ∈ U, (g ∘ f) p ∈ W) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p) ⋙
        (induced k θ g hW hinj'.injOn fun p _ => hdet' p) =
      induced k θ (g ∘ f) hW' hinj''.injOn fun p _ => hdet'' p := by
  have := induced_additive k θ f hf hinj hdet hV
  have := induced_additive k θ g hg hinj' hdet' hW
  refine eq_induced k θ (g ∘ f) hgf hinj'' hdet'' hW' (fun a b => Functor.map_add _)
    (fun a b => ?_) (fun X => ?_) (fun {X Y} T => ?_)
  · rw [Functor.comp_map, induced_map_smul k θ f hf hinj hdet hV,
      induced_map_smul k θ g hg hinj' hdet' hW]
    rfl
  · rw [Functor.comp_obj, induced_obj k θ f hf hinj hdet hV, induced_obj k θ g hg hinj' hdet' hW]
    exact congrArg _ (X.map_map f V hV hinj.injOn _ g W hW hinj'.injOn _
      (fun p _ => hf.mdifferentiableAt (by simp)) (fun p _ => hg.mdifferentiableAt (by simp))
      hW' hinj''.injOn _)
  · rw [Functor.comp_map]
    refine (map_heq _ (induced_obj k θ f hf hinj hdet hV X) (induced_obj k θ f hf hinj hdet hV Y)
      (induced_map_homMk k θ f hf hinj hdet hV T)).trans ?_
    refine (induced_map_homMk k θ g hg hinj' hdet' hW _).trans ?_
    exact homMk_heq k θ
      (X.map_map f V hV hinj.injOn _ g W hW hinj'.injOn _
        (fun p _ => hf.mdifferentiableAt (by simp)) (fun p _ => hg.mdifferentiableAt (by simp))
        hW' hinj''.injOn _)
      (Y.map_map f V hV hinj.injOn _ g W hW hinj'.injOn _
        (fun p _ => hf.mdifferentiableAt (by simp)) (fun p _ => hg.mdifferentiableAt (by simp))
        hW' hinj''.injOn _)
      (T.map_map_heq f V hf hV hinj.injOn _ g W hg hW hinj'.injOn _ hgf hW' hinj''.injOn _)

end Induced

section Inclusion

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) [T2Space M] {U V : Opens M}

/-- The functor induced by the identity of a surface, from the skein category of an open
subset to that of a larger one, is the functor of the inclusion. -/
theorem induced_id (h : U ≤ V) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : M → M))
    (hinj : Function.Injective (id : M → M))
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det) (hV : ∀ p ∈ U, id p ∈ V) :
    (induced k θ id hV hinj.injOn fun p _ => hdet p) = inclusion k θ (C := C) h := by
  have := inclusion_additive k θ (C := C) h
  refine (eq_induced k θ id hf hinj hdet hV (fun a b => Functor.map_add _)
    (fun a b => inclusion_map_smul k θ h a b) (fun X => ?_) (fun {X Y} T => ?_)).symm
  · rw [inclusion_obj]
    exact congrArg _ (X.map_id_eq_inclusion h hV hinj.injOn _).symm
  · rw [inclusion_map_homMk]
    exact (homMk_heq k θ (X.map_id_eq_inclusion h hV hinj.injOn _)
      (Y.map_id_eq_inclusion h hV hinj.injOn _) (T.map_id_heq h hf hV hinj.injOn _)).symm

end Inclusion

end SkeinCat

end RibbonGraphB
