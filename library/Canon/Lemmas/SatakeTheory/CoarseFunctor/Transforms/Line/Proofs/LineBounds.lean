import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ClosedParts

/-!
# Upper and lower bounds for the projective line

Characteristic covectors of direct images along the projective line come from the product, and those
that come from finitely many points only are characteristic: the unit is an extension of crystals
that vanish at rational points.

## Main results

* `SatakeTheory.Transforms.hasUpperBound_projectiveLine`: the upper bound.
* `SatakeTheory.Transforms.hasLowerBound_projectiveLine`: the lower bound.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry (Spec projectiveLine IsOpenImmersion IsSeparated LocallyOfFiniteType
  QuasiCompact algSpec)
open AlgebraicGeometry.projectiveLine (chart chart_hom)
open scoped TensorProduct

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k]

/-- The image of a composite of maps of schemes. -/
theorem range_left_comp_subset {S T Q : Over (Spec (.of k))} (f : S ⟶ T) (g : T ⟶ Q) :
    Set.range (f ≫ g).left ⊆ Set.range g.left := by
  rintro _ ⟨v, rfl⟩
  exact ⟨f.left v, rfl⟩

variable [CharZero k]

/-- Finitely many points of the projective line miss a rational point. -/
theorem exists_rationalPoint {S : Set (projectiveLine k).left} (hS : S.Finite) :
    ∃ b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k, Disjoint (Set.range b.left) S := by
  let j : affineLine k ⟶ projectiveLine k := Over.homMk (chart k 0) (chart_hom k 0)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (chart k 0))
  obtain ⟨a, ha⟩ := exists_disjoint_range_lineValue j hS
  have h : Over.mk (𝟙 (Spec (.of k))) = (algSpec (.of k)).obj (op (.of k k)) :=
    congrArg Over.mk (Spec.map_id (.of k)).symm
  exact ⟨eqToHom h ≫ lineValue (algebraMap k (CommAlgCat.of k k) a) ≫ j,
    (ha (.of k k)).mono_left (range_left_comp_subset _ _)⟩

/-- **The unit** of a scheme with a rational point is an extension of a crystal that vanishes there
by one that vanishes elsewhere. -/
theorem exists_triangle_rationalPoint {Q : Over (Spec (.of k))} [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (b : Over.mk (𝟙 (Spec (.of k))) ⟶ Q) :
    ∃ (K K' : Crystals (schemePoints Q)) (f : K ⟶ 𝟙_ _) (g : 𝟙_ _ ⟶ K') (h : K' ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _ ∧ IsZero ((pull (schemeMap b)).obj K') ∧
        ∀ {A : Over (Spec (.of k))} (a : A ⟶ Q), Disjoint (Set.range a.left) (Set.range b.left) →
          IsZero ((pull (schemeMap a)).obj K) := by
  have := isClosedImmersion_left b
  have hb := hasDirectImages_schemeMap b
  have := hb.isRightAdjoint_pull
  let adj := Adjunction.ofIsRightAdjoint (pull (schemeMap b))
  obtain ⟨C, f, d, hT⟩ := distinguished_cocone_triangle (adj.counit.app (𝟙_ _))
  have hδ := adj.isUniversalArrowTo_unit ((pull (schemeMap b)).obj (𝟙_ _))
  exact ⟨_, _, _, _, _, hT, (isZero_pull_and_isIso_map hδ (adj.right_triangle_components _) hT).1,
    fun a ha => isZero_pull_of_disjoint hb ⟨_, hδ⟩ a ha⟩

omit [CharZero k] in
/-- Maps to points over an open affine line have a coordinate. -/
theorem exists_imageMap_eq {C : CommAlgCat.{u} k} {j : affineLine k ⟶ projectiveLine k}
    (F : (affinePoints C).toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory)
    (m : linePoint j ⟶ F.obj (universalPoint C)) :
    ∃ a : C, imageMap F m = CommAlgCat.ofHom (MvPolynomial.aeval fun _ => a) := by
  let a : C := (imageMap F m).hom (MvPolynomial.X 0)
  refine ⟨a, CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun l => ?_)⟩
  rw [Subsingleton.elim l 0]
  exact (MvPolynomial.aeval_X (fun _ => a) 0).symm

/-- Crystals that vanish on an affine line do so along maps to it. -/
private theorem isZero_pull_of_hom {C : CommAlgCat.{u} k} {j : affineLine k ⟶ projectiveLine k}
    {K : Crystals (schemePoints (projectiveLine k))} (hK : IsZero ((pull (schemeMap j)).obj K))
    (F : (affinePoints C).toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory)
    (m : linePoint j ⟶ F.obj (universalPoint C)) : IsZero ((pull F).obj K) := by
  obtain ⟨a, ha⟩ := exists_imageMap_eq F m
  obtain ⟨n, hn⟩ := exists_hom_lineValue j a
  obtain ⟨i⟩ := nonempty_pull_iso m n (ha.trans hn.symm)
  have h : pull (schemeMap (lineValue a ≫ j)) =
      pull (schemeMap j) ⋙ pull (schemeMap (lineValue a)) :=
    (congrArg pull (schemeMap_comp _ _).symm).trans (pull_comp _ _)
  have h' : IsZero ((pull (schemeMap (lineValue a ≫ j))).obj K) :=
    h ▸ (pull (schemeMap (lineValue a))).map_isZero hK
  exact h'.of_iso (i.app K)

variable {E X : ClassicalPrestack k} {Q : Over (Spec (.of k))}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory}

/-- Tensor products with a crystal that vanishes at a rational point do so. -/
theorem vanishesAt_tensor {b : Over.mk (𝟙 (Spec (.of k))) ⟶ Q} {K : Crystals (schemePoints Q)}
    (hK : IsZero ((pull (schemeMap b)).obj K)) (G : Crystals E) :
    VanishesAt t b ((pull t).obj K ⊗ G) := fun W v c h => by
  have h1 : pull t ⋙ pull v = pull (schemeMap b) ⋙ pull c :=
    (pull_comp v t).symm.trans ((congrArg pull h).trans (pull_comp c _))
  have h2 : IsZero ((pull t ⋙ pull v).obj K) := h1 ▸ (pull c).map_isZero hK
  exact ((tensorRight ((pull v).obj G)).map_isZero h2).of_iso
    (Functor.Monoidal.μIso (pull v) _ _).symm

variable {A : Type u} [CommRing A] [Algebra k A]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable [IsNoetherianRing A]

section Away

variable {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}
  {j : affineLine k ⟶ projectiveLine k} {K : Crystals (schemePoints (projectiveLine k))}
  (hK : IsZero ((pull (schemeMap j)).obj K))

include hK

/-- **Crystals that vanish on an affine line** have no covectors there. -/
theorem IsProduct.not_isCharacteristic_tensor [IsOpenImmersion j.left] (hE : IsProduct s t)
    (hE' : E.HasFibreProducts) {G : Crystals E} {α : A →ₐ[k] End ((pull t).obj K ⊗ G)} {e : E.obj}
    [IsDomain (E.p.obj e)] (he : IsField (E.p.obj e)) (hs : HasChartAt (s.obj e))
    (ht : support (t.obj e) ⊆ Set.range j.left) {χ : A →ₐ[k] E.p.obj e} {ξ : Covector e} :
    ¬ IsCharacteristic α χ ξ := fun h => by
  obtain ⟨x, hx, _, ⟨f⟩⟩ := hs
  obtain ⟨ψ, hψ⟩ := exists_hom_of_range_subset (B := .of k (MvPolynomial (Fin 1) k)) j
    (t.obj e).2 ht
  obtain ⟨z, m, n, hz⟩ := hE.exists_tensorPoint x (linePoint j)
  obtain ⟨φ, -, -⟩ := hE.existsUnique_of_tensorPoint hz f (CategoryOfElements.homMk _ _ ψ hψ)
  let P := (schemePoints (projectiveLine k)).p.obj (linePoint j)
  have : Algebra.Smooth k P := { : Algebra.Smooth k (MvPolynomial (Fin 1) k) }
  have : Algebra.Smooth k (P ⊗[k] X.p.obj x) := .comp k P _
  have : Algebra.Smooth k (E.p.obj z) := .of_equiv (AlgEquiv.ofBijective _ hz)
  obtain ⟨w, m', g, l, c, -, hm, hw⟩ := exists_coordinates_near he φ
  have := smooth_of_smooth_map hm
  replace hw := hw (hE.hasInfinitesimalLifting hx (hasInfinitesimalLifting_of_isOpenImmersion j) hz)
  obtain ⟨i, h⟩ := (isChartCharacteristic_iff c g _).1
    ((CoarseFunctor.Joint.isCharacteristic_iff hE' he hw c g).1 h)
  have h1 : IsZero ((pull (pointPrestack w)).obj ((pull t).obj K)) := by
    obtain ⟨m₀, -⟩ := exists_hom_pointPrestack w (universalPoint (E.p.obj w))
    have h := isZero_pull_of_hom hK ((pointPrestack w).comp t) ((n ≫ t.map m') ≫ t.map m₀)
    rwa [pull_comp] at h
  have h2 : IsZero ((affineCohomology (E.p.obj w) i).obj
      ((pull (pointPrestack w)).obj ((pull t).obj K ⊗ G))) :=
    (affineCohomology (E.p.obj w) i).map_isZero
      (((tensorRight ((pull (pointPrestack w)).obj G)).map_isZero h1).of_iso
        (Functor.Monoidal.μIso (pull (pointPrestack w)) _ _).symm)
  exact not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero h2)
    (c.nontrivial_of_isCharacteristic h)

end Away

section Triangles

variable {G : Crystals E} {α : A →ₐ[k] End G} {T : Triangle (Crystals (schemePoints Q))}
  (hT : T ∈ distTriang _)

include hT

/-- **Tensor products with the terms of a triangle**: covectors. -/
theorem isCharacteristic_tensor_of_distinguished {e : E.obj} [IsDomain (E.p.obj e)]
    {χ : A →ₐ[k] E.p.obj e} {ξ : Covector e}
    (h : IsCharacteristic (tensorAction ((pull t).obj T.obj₂) α) χ ξ) :
    IsCharacteristic (tensorAction ((pull t).obj T.obj₁) α) χ ξ ∨
      IsCharacteristic (tensorAction ((pull t).obj T.obj₃) α) χ ξ :=
  Crystals.isCharacteristic_of_distinguished
    ((tensorRight G).map_distinguished _ ((pull t).map_distinguished T hT))
    (α₁ := tensorAction _ α) (α₂ := tensorAction _ α) (α₃ := tensorAction _ α)
    (fun _ => whisker_exchange _ _) (fun _ => whisker_exchange _ _) h

/-- **Tensor products with the terms of a triangle**: covectors of direct images. -/
theorem exists_isPushed_of_distinguished (hs : HasDirectImages s) {V : Crystals X}
    {β : A →ₐ[k] End V} (hV : IsPushed s (tensorAction ((pull t).obj T.obj₂) α) β) {x : X.obj}
    [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} (h : IsCharacteristic β χ ξ) :
    (∃ (V₁ : Crystals X) (β₁ : A →ₐ[k] End V₁),
      IsPushed s (tensorAction ((pull t).obj T.obj₁) α) β₁ ∧ IsCharacteristic β₁ χ ξ) ∨
    ∃ (V₃ : Crystals X) (β₃ : A →ₐ[k] End V₃),
      IsPushed s (tensorAction ((pull t).obj T.obj₃) α) β₃ ∧ IsCharacteristic β₃ χ ξ := by
  obtain ⟨V₁, β₁, h₁⟩ := hs.exists_isPushed (tensorAction ((pull t).obj T.obj₁) α)
  obtain ⟨V₃, β₃, h₃⟩ := hs.exists_isPushed (tensorAction ((pull t).obj T.obj₃) α)
  exact (IsPushed.isCharacteristic_of_distinguished hs
    ((tensorRight G).map_distinguished _ ((pull t).map_distinguished T hT))
    (fun _ => whisker_exchange _ _) (fun _ => whisker_exchange _ _) h₁ hV h₃ h).imp
      (fun h => ⟨V₁, β₁, h₁, h⟩) fun h => ⟨V₃, β₃, h₃, h⟩

end Triangles

/-- **The projective line**: the upper bound. -/
theorem hasUpperBound_projectiveLine : HasUpperBound k (projectiveLine k) := by
  intro E X s t hE hX A _ _ _ G α V β hV x _ χ ξ hx h
  obtain ⟨b, -⟩ := exists_rationalPoint (k := k) Set.finite_empty
  obtain ⟨b', hb⟩ := exists_rationalPoint (k := k) (Set.finite_range b.left)
  obtain ⟨K, K', _, _, _, hT, h₃, h₁⟩ := exists_triangle_rationalPoint b
  obtain ⟨i, hi⟩ := actionIso_tensor_unit α t
  obtain ⟨V₁, β₁, hV₁, h⟩ | ⟨V₃, β₃, hV₃, h⟩ := exists_isPushed_of_distinguished hT
    (hE.hasDirectImages hasDirectImages_toFinal)
    (hV.of_iso i hi (Iso.refl V) fun a => by simp) h
  · obtain ⟨e, he⟩ := (vanishesAt_tensor (h₁ b' hb) G).exists_isHit hE hX hV₁ hx h
    exact ⟨K, e, he.isMet⟩
  · obtain ⟨e, he⟩ := (vanishesAt_tensor h₃ G).exists_isHit hE hX hV₃ hx h
    exact ⟨K', e, he.isMet⟩

/-- **The projective line**: the lower bound. -/
theorem hasLowerBound_projectiveLine : HasLowerBound k (projectiveLine k) := by
  intro E X s t hE hX A _ _ _ G α V β hV x _ χ ξ hx hx' S hS hfin ⟨e, m, he, _, ξ', hξ, h⟩
  obtain ⟨b, hb⟩ := exists_rationalPoint hS
  obtain ⟨K, K', _, _, _, hT, h₃, h₁⟩ := exists_triangle_rationalPoint b
  obtain ⟨j, -, _, -, hj, -⟩ := exists_charts_projectiveLine b
  have hs := hE.hasDirectImages hasDirectImages_toFinal
  have hE' := hE.hasFibreProducts hX (hasFibreProducts_schemePoints _)
  -- crystals that vanish away from the point are not met
  have key {K₀ : Crystals (schemePoints (projectiveLine k))}
      (hK₀ : IsZero ((pull (schemeMap j)).obj K₀)) (e : E.obj) :
      ¬ IsMet s t (tensorAction ((pull t).obj K₀) α) χ ξ e := fun he => by
    have h1 := hfin K₀ e he
    obtain ⟨m, he, _, ξ', η, hξ, h⟩ := he
    exact hE.not_isCharacteristic_tensor hK₀ hE' he (hx'.of_hom m)
      (h1.trans (hj ▸ Set.subset_compl_iff_disjoint_left.2 hb)) h
  have hK : IsZero ((pull (schemeMap j)).obj K) := h₁ j (hj ▸ disjoint_compl_left)
  obtain ⟨i, hi⟩ := actionIso_tensor_unit α t
  have h₂ := isCharacteristic_tensor_of_distinguished hT ((isCharacteristic_congr i hi).1 h)
  obtain ⟨V₃, β₃, hV₃⟩ := hs.exists_isPushed (tensorAction ((pull t).obj K') α)
  have h₄ := (vanishesAt_tensor h₃ G).isCharacteristic hE hX hV₃ hx hx' hS
    (fun e he => hfin K' e he.isMet)
    ⟨e, m, he, ‹_›, ξ', hξ, h₂.resolve_left fun h => key hK e (IsHit.isMet ⟨m, he, ‹_›, ξ', hξ, h⟩)⟩
  obtain ⟨V₁, β₁, hV₁, h⟩ | ⟨V₄, β₄, hV₄, h⟩ :=
    exists_isPushed_of_distinguished (rot_of_distTriang _ hT) hs hV₃ h₄
  · obtain ⟨i, hi⟩ :=
      (hV.of_iso (β' := β) i hi (Iso.refl V) fun a => by simp).exists_iso hV₁
    exact (isCharacteristic_congr i hi).2 h
  · obtain ⟨K₀, e, he⟩ := hasUpperBound_projectiveLine s t hE hX hV₄ hx h
    exact (key (((tensorLeft ((pull (schemeMap j)).obj K₀)).map_isZero
      (isZero_obj_shift (pull (schemeMap j)) hK 1)).of_iso
        (Functor.Monoidal.μIso (pull (schemeMap j)) K₀ (K⟦(1 : ℤ)⟧)).symm) e (he.tensor _ _)).elim

end SatakeTheory.Transforms

end
