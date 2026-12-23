import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.PairElements
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSumReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass

/-!
# Disjoint unions of thickened manifolds as tensor products

A functor from bordisms into `h₁` of bordisms in one direction which takes manifolds to their
thickenings, compatibly with the canonical paths of thickenings and with embedded bordisms, is
symmetric monoidal: the comparison is that of a pair of disjoint thickenings with their union, and
its coherences are read off from disjoint thickenings of three, two and one manifolds.

## Main results

* `Canon.Bordism.isBordismCompatible_of_imageEdge`.
-/

open CategoryTheory Simplicial Opposite Set Function MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open GammaSpace SegalGamma
open SimplicialSpace.HomotopyCategory (imageEdge)

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct
attribute [local instance] kanComplex_pBordOfDim kanComplex_segalSpaces_pBordOfDim

variable {d m : ℕ}

/-- A cylinder on the embedded manifold is one on each diffeomorphic manifold. -/
theorem IsEmbeddedBordism.cylinder_of_refl {k₁ : Fin 1 → ℕ}
    {v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0} {M N : ClosedManifold d} {b : N.carrier → ℕ → ℝ}
    (ψ : Diffeomorph (𝓡 d) (𝓡 d) M.carrier N.carrier ∞)
    (h : IsEmbeddedBordism v (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞))
      (b ∘ ψ) (b ∘ ψ)) :
    IsEmbeddedBordism v (UnorientedBordism.cylinder ψ) (b ∘ ψ) b := by
  obtain ⟨ι, hι, hrange, hin, hout⟩ := h
  refine ⟨ι, hι, hrange, hin, fun y ↦ (hout (ψ.symm y)).trans ?_⟩
  simp

/-- The part of a point at `⟨m⟩` along a map to `⟨1⟩`. -/
abbrev partAt (f : SegalGamma.mk m ⟶ SegalGamma.mk 1)
    (w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌) :
    (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌ :=
  (((PBordOfDim (d + 1) 1).segalSpaces.map f).app (op ⦋0⦌)).app (op ⦋0⦌) w

/-- Parts are compatible with maps of indices. -/
theorem partAt_map {l : ℕ} (h : SegalGamma.mk m ⟶ SegalGamma.mk l)
    {f : SegalGamma.mk l ⟶ SegalGamma.mk 1} {g : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    (e : h ≫ f = g)
    (w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌) :
    partAt f ((((PBordOfDim (d + 1) 1).segalSpaces.map h).app (op ⦋0⦌)).app (op ⦋0⦌) w) =
      partAt g w := by
  subst e
  show _ = (((PBordOfDim (d + 1) 1).segalSpaces.map (h ≫ f)).app (op ⦋0⦌)).app (op ⦋0⦌) w
  rw [Functor.map_comp]
  rfl

/-- Two disjoint sets are pairwise disjoint. -/
theorem pairwise_disjoint_pair {α : Type*} {A B : Set α} (h : Disjoint A B) :
    Pairwise (Function.onFun Disjoint ![A, B]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]

/-- Any two manifolds are disjointly thickened over one grid. -/
theorem exists_disjointPair (M N : ClosedManifold d) :
    ∃ (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
      (a : M.carrier → ℕ → ℝ) (b : N.carrier → ℕ → ℝ),
      IsThickening (partAt (proj 2 0) v) M a ∧ IsThickening (partAt (proj 2 1) v) N b ∧
        IsThickening (partAt (sumMap 2) v) (M.disjointUnion N) (Sum.elim a b) := by
  obtain ⟨x, e, hx⟩ := exists_thickening (M.disjointUnion N)
  let a : M.carrier → ℕ → ℝ := fun z ↦ e (Sum.inl z)
  let b : N.carrier → ℕ → ℝ := fun z ↦ e (Sum.inr z)
  have he : Injective e := by
    obtain ⟨R, -, h⟩ := hx.1
    exact fun z z' hz ↦ h.isEmbedding.injective (funext fun j ↦ congrFun hz _)
  have hab : Disjoint (range a) (range b) :=
    disjoint_left.2 fun _ ⟨_, hz⟩ ⟨_, hz'⟩ ↦ Sum.inl_ne_inr (he (hz.trans hz'.symm))
  obtain ⟨v, -, hv⟩ := exists_labelledThickening (d := d) (BordismFamilyOfDim.intervals x)
    (A := ![range a, range b])
    (Fin.forall_fin_two.2 ⟨⟨M, a, rfl, isEmbedded_comp_inl hx.1⟩,
      ⟨N, b, rfl, isEmbedded_comp_inr hx.1⟩⟩)
    (pairwise_disjoint_pair hab)
  refine ⟨v, a, b, isThickening_map_labelled hv _ (isEmbedded_comp_inl hx.1) fun q ↦ ?_,
    isThickening_map_labelled hv _ (isEmbedded_comp_inr hx.1) fun q ↦ ?_,
    isThickening_map_labelled hv _ ?_ fun q ↦ ?_⟩
  · simp [proj, a]
  · simp [proj, b]
  · rw [show Sum.elim a b = e from funext fun z ↦ by cases z <;> rfl]
    exact hx.1
  · rw [show Sum.elim a b = e from funext fun z ↦ by cases z <;> rfl]
    simp [Fin.exists_fin_two, sumMap, a, b]

/-- The image of a disjoint union of two maps is the union of their images. -/
theorem mem_range_sum_elim {M N : ClosedManifold d} {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {q : ℕ → ℝ} :
    q ∈ range (Sum.elim a b : (M.disjointUnion N).carrier → ℕ → ℝ) ↔ q ∈ range a ∨ q ∈ range b :=
  (Set.ext_iff.1 (Set.Sum.elim_range a b) q).trans Iff.rfl

/-- Any three manifolds are disjointly thickened over one grid, with all sums of neighbours. -/
theorem exists_disjointTriple (X Y Z : ClosedManifold d) :
    ∃ (w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 3)) _⦋0⦌) _⦋0⦌)
      (a : X.carrier → ℕ → ℝ) (b : Y.carrier → ℕ → ℝ) (c : Z.carrier → ℕ → ℝ),
      IsThickening (partAt (proj 3 0) w) X a ∧ IsThickening (partAt (proj 3 1) w) Y b ∧
      IsThickening (partAt (proj 3 2) w) Z c ∧
      IsThickening (partAt first₂ w) (X.disjointUnion Y) (Sum.elim a b) ∧
      IsThickening (partAt last₂ w) (Y.disjointUnion Z) (Sum.elim b c) ∧
      IsThickening (partAt (sumMap 3) w) ((X.disjointUnion Y).disjointUnion Z)
        (Sum.elim (Sum.elim a b) c) ∧
      IsThickening (partAt (sumMap 3) w) (X.disjointUnion (Y.disjointUnion Z))
        (Sum.elim a (Sum.elim b c)) := by
  obtain ⟨x, e, hx⟩ := exists_thickening ((X.disjointUnion Y).disjointUnion Z)
  let a : X.carrier → ℕ → ℝ := fun z ↦ e (Sum.inl (Sum.inl z))
  let b : Y.carrier → ℕ → ℝ := fun z ↦ e (Sum.inl (Sum.inr z))
  let c : Z.carrier → ℕ → ℝ := fun z ↦ e (Sum.inr z)
  let ψ : Diffeomorph (𝓡 d) (𝓡 d) (X.disjointUnion (Y.disjointUnion Z)).carrier
      ((X.disjointUnion Y).disjointUnion Z).carrier ∞ :=
    (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ Y.carrier Z.carrier).symm
  have he : Injective e := by
    obtain ⟨R, -, h⟩ := hx.1
    exact fun z z' hz ↦ h.isEmbedding.injective (funext fun j ↦ congrFun hz _)
  have ea := isEmbedded_comp_inl (isEmbedded_comp_inl hx.1)
  have eb := isEmbedded_comp_inr (isEmbedded_comp_inl hx.1)
  have ec := isEmbedded_comp_inr hx.1
  have eab := isEmbedded_comp_inl hx.1
  have e' := isEmbedded_comp_diffeomorph hx.1 ψ
  have ebc := isEmbedded_comp_inr e'
  have hd : Pairwise (Function.onFun Disjoint ![range a, range b, range c]) := by
    intro i j hij
    refine disjoint_left.2 fun q hi hj ↦ hij ?_
    fin_cases i <;> fin_cases j <;> simp [a, b, c] at hi hj ⊢ <;>
      obtain ⟨z, hz⟩ := hi <;> obtain ⟨z', hz'⟩ := hj <;>
      simpa using he (hz.trans hz'.symm)
  obtain ⟨w, -, hw⟩ := exists_labelledThickening (d := d) (BordismFamilyOfDim.intervals x)
    (A := ![range a, range b, range c])
    (by intro β; fin_cases β; exacts [⟨_, a, rfl, ea⟩, ⟨_, b, rfl, eb⟩, ⟨_, c, rfl, ec⟩]) hd
  have eAB : (fun z ↦ e (Sum.inl z)) = Sum.elim a b := funext fun z ↦ by cases z <;> rfl
  have eBC : (fun z ↦ e (ψ (Sum.inr z))) = Sum.elim b c := funext fun z ↦ by cases z <;> rfl
  have eABC : e = Sum.elim (Sum.elim a b) c := funext fun z ↦ by rcases z with (z | z) | z <;> rfl
  have eABC' : (fun z ↦ e (ψ z)) = Sum.elim a (Sum.elim b c) :=
    funext fun z ↦ by rcases z with z | z | z <;> rfl
  refine ⟨w, a, b, c, isThickening_map_labelled hw _ ea fun q ↦ ?_,
    isThickening_map_labelled hw _ eb fun q ↦ ?_, isThickening_map_labelled hw _ ec fun q ↦ ?_,
    eAB ▸ isThickening_map_labelled hw _ eab fun q ↦ ?_,
    eBC ▸ isThickening_map_labelled hw _ ebc fun q ↦ ?_,
    eABC ▸ isThickening_map_labelled hw _ hx.1 fun q ↦ ?_,
    eABC' ▸ isThickening_map_labelled hw _ e' fun q ↦ ?_⟩
  · simp [proj]
  · simp [proj]
  · simp [proj]
  · rw [eAB, mem_range_sum_elim]; simp [Fin.exists_fin_succ, first₂]
  · rw [eBC, mem_range_sum_elim]; simp [Fin.exists_fin_succ, last₂]
  · rw [eABC]
    refine (mem_range_sum_elim (M := X.disjointUnion Y)).trans ?_
    rw [mem_range_sum_elim]
    simp [Fin.exists_fin_succ, sumMap, or_assoc]
  · rw [eABC']
    refine (mem_range_sum_elim (N := Y.disjointUnion Z)).trans ?_
    rw [mem_range_sum_elim]
    simp [Fin.exists_fin_succ, sumMap]

variable {hB : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace}

/-- An object of bordisms in one direction, in `h₁`. -/
abbrev vertexImage
    (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌) :
    (PBordOfDim (d + 1) 1).HomotopyCategory hB :=
  ⟨((((segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app
    (op ⦋0⦌)) v⟩

/-- The canonical isomorphism of two thickenings, in `h₁`. -/
abbrev canonicalIso {M : ClosedManifold d}
    {v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a a' : M.carrier → ℕ → ℝ} (t : IsThickening v M a) (t' : IsThickening v' M a') :
    vertexImage (hB := hB) v ≅ vertexImage v' :=
  thickeningObjIso t t'

variable {G : UnorientedBord d ⥤ (PBordOfDim (d + 1) 1).HomotopyCategory hB}
  (φ : ∀ (M : UnorientedBord d)
    (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
    (a : M.manifold.carrier → ℕ → ℝ), IsThickening v M.manifold a → (G.obj M ≅ vertexImage v))

/-- The isomorphisms depend on the thickening only. -/
theorem comparison_congr {M : UnorientedBord d}
    {v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a a' : M.manifold.carrier → ℕ → ℝ} (e : v = v') (e' : a = a')
    (t : IsThickening v M.manifold a) (t' : IsThickening v' M.manifold a') :
    (φ M v' a' t').hom = (φ M v a t).hom ≫ eqToHom (congrArg vertexImage e) := by
  subst e e'
  simp

/-- The image of a part of an object at `⟨m⟩` presents a manifold of which the part is a
thickening. -/
def presentation {f : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    {w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌}
    {M : UnorientedBord d} {a : M.manifold.carrier → ℕ → ℝ}
    (t : IsThickening (partAt f w) M.manifold a) :
    (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr f).obj
      (imageObject (𝟙 (PBordOfDim (d + 1) 1)) w) ≅ G.obj M :=
  (φ M _ a t).symm

/-- The comparison of the images of two manifolds with that of their union, at a chosen pair of
disjoint thickenings. -/
def tensorComparison (M N : UnorientedBord d) : G.obj M ⊗ G.obj N ≅ G.obj (M ⊗ N) :=
  let h := exists_disjointPair M.manifold N.manifold
  MonoidalCategory.tensorIso (φ M _ _ h.choose_spec.choose_spec.choose_spec.1)
      (φ N _ _ h.choose_spec.choose_spec.choose_spec.2.1) ≪≫
    imageSumIso (hB := hB) (𝟙 _) h.choose ≪≫
    (φ (M ⊗ N) _ _ h.choose_spec.choose_spec.choose_spec.2.2).symm

variable (hφ : ∀ (M : UnorientedBord d)
  (v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
  (a a' : M.manifold.carrier → ℕ → ℝ) (t : IsThickening v M.manifold a)
  (t' : IsThickening v' M.manifold a'),
  (φ M v' a' t').hom = (φ M v a t).hom ≫ (canonicalIso t t').hom)

include hφ in
/-- The comparison does not depend on the pair. -/
theorem tensorComparison_comp {M N : UnorientedBord d}
    {v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌}
    {a : M.manifold.carrier → ℕ → ℝ} {b : N.manifold.carrier → ℕ → ℝ}
    (t₀ : IsThickening (partAt (proj 2 0) v) M.manifold a)
    (t₁ : IsThickening (partAt (proj 2 1) v) N.manifold b)
    (t : IsThickening (partAt (sumMap 2) v) (M ⊗ N).manifold (Sum.elim a b)) :
    (tensorComparison φ M N).hom ≫ (φ (M ⊗ N) _ (Sum.elim a b) t).hom =
      ((φ M _ a t₀).hom ⊗ₘ (φ N _ b t₁).hom) ≫ (imageSumIso (hB := hB) (𝟙 _) v).hom := by
  obtain ⟨u₀, u₁, u⟩ :=
    (exists_disjointPair M.manifold N.manifold).choose_spec.choose_spec.choose_spec
  have h : ((canonicalIso (hB := hB) u₀ t₀).hom ⊗ₘ (canonicalIso u₁ t₁).hom) ≫
      (imageSumIso (hB := hB) (𝟙 _) v).hom = _ :=
    thickeningObjIso_comp_imageSumIso (hB := hB) u₀ u₁ u t₀ t₁ t
  have general : ∀ {X Y Z x y z x' y' z' : (PBordOfDim (d + 1) 1).HomotopyCategory hB}
      (A : X ≅ x) (B : Y ≅ y) (C : Z ≅ z) (p : x ⟶ x') (q : y ⟶ y') (r : z ⟶ z')
      (S : x ⊗ y ≅ z) (S' : x' ⊗ y' ⟶ z'), (p ⊗ₘ q) ≫ S' = S.hom ≫ r →
      (MonoidalCategory.tensorIso A B ≪≫ S ≪≫ C.symm).hom ≫ C.hom ≫ r =
        ((A.hom ≫ p) ⊗ₘ (B.hom ≫ q)) ≫ S' := by
    intro X Y Z x y z x' y' z' A B C p q r S S' h
    simp [← tensorHom_comp_tensorHom, h]
  rw [hφ _ _ _ _ _ u₀ t₀, hφ _ _ _ _ _ u₁ t₁, hφ (M ⊗ N) _ _ _ _ u t]
  exact general _ _ _ _ _ _ _ _ h

include hφ in
/-- At disjoint thickenings with labels the comparison is that of the sum of two parts. -/
theorem adds_presentation {f g h : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : IsSum f g h)
    {w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌}
    {M N : UnorientedBord d} {a : M.manifold.carrier → ℕ → ℝ} {b : N.manifold.carrier → ℕ → ℝ}
    (t₀ : IsThickening (partAt f w) M.manifold a) (t₁ : IsThickening (partAt g w) N.manifold b)
    (t : IsThickening (partAt h w) (M ⊗ N).manifold (Sum.elim a b)) :
    GammaCategory.Adds G (tensorComparison φ) e (imageObject (𝟙 _) w) (presentation φ t₀)
      (presentation φ t₁) (presentation φ t) := by
  have e₀ := partAt_map (d := d) (pair f g) e.pair_proj_zero w
  have e₁ := partAt_map (d := d) (pair f g) e.pair_proj_one w
  have e₂ := partAt_map (d := d) (pair f g) e.pair_fold w
  have key := tensorComparison_comp φ hφ (t₀ := e₀ ▸ t₀) (t₁ := e₁ ▸ t₁) (t := e₂ ▸ t)
  have c₀ := comparison_congr φ e₀.symm rfl t₀ (e₀ ▸ t₀)
  have c₁ := comparison_congr φ e₁.symm rfl t₁ (e₁ ▸ t₁)
  have c₂ := comparison_congr φ e₂.symm rfl t (e₂ ▸ t)
  rw [adds_iff_imageSumIso]
  rw [c₀, c₁, c₂] at key
  have general : ∀ {X Y Z x y z x' y' z' : (PBordOfDim (d + 1) 1).HomotopyCategory hB}
      (A : X ≅ x) (B : Y ≅ y) (C : Z ≅ z) (px : x = x') (py : y = y') (pz : z = z')
      (μ : X ⊗ Y ≅ Z) (S : x' ⊗ y' ≅ z'),
      μ.hom ≫ C.hom ≫ eqToHom pz = ((A.hom ≫ eqToHom px) ⊗ₘ (B.hom ≫ eqToHom py)) ≫ S.hom →
      ((eqToHom px.symm ≫ A.inv) ⊗ₘ (eqToHom py.symm ≫ B.inv)) ≫ μ.hom =
        S.hom ≫ eqToHom pz.symm ≫ C.inv := by
    rintro X Y Z x y z _ _ _ A B C rfl rfl rfl μ S h
    simp only [eqToHom_refl, Category.comp_id] at h
    simp only [eqToHom_refl, Category.id_comp]
    rw [Iso.eq_comp_inv, Category.assoc, h, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  simp only [presentation, Iso.symm_hom]
  exact general _ _ _ _ _ _ _ _ key

variable (hmap : ∀ (M N : UnorientedBord d) (W : UnorientedBordism M.manifold N.manifold)
  (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
  (a₀ : M.manifold.carrier → ℕ → ℝ) (a₁ : N.manifold.carrier → ℕ → ℝ)
  (t₀ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold a₀)
  (t₁ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold a₁),
  IsEmbeddedBordism v W a₀ a₁ →
    G.map (UnorientedBord.homMk W) ≫ (φ N _ a₁ t₁).hom = (φ M _ a₀ t₀).hom ≫
      imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
        ((segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)) v)

include hmap in
/-- The mapping cylinder of a diffeomorphism goes to the identity of each thickening. -/
theorem map_ofDiffeomorph_comp {M N : UnorientedBord d}
    (ψ : Diffeomorph (𝓡 d) (𝓡 d) M.manifold.carrier N.manifold.carrier ∞)
    {v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a : M.manifold.carrier → ℕ → ℝ} {b : N.manifold.carrier → ℕ → ℝ}
    (t : IsThickening v M.manifold a) (t' : IsThickening v N.manifold b) (hab : b ∘ ψ = a) :
    G.map (UnorientedBord.ofDiffeomorph ψ) ≫ (φ N v b t').hom = (φ M v a t).hom := by
  subst hab
  let σ := (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).map
    (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) v
  have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have e : ∀ i, (SimplicialSpace.vertexMap _ ⦋1⦌ i).app (op ⦋0⦌) σ = v := fun i ↦ by
    simp only [σ, hσ]
    exact SimplicialSpace.HomotopyCategory.vertexMap_σ v i
  have e₀ := e 0
  have e₁ := e 1
  have key := hmap M N (UnorientedBordism.cylinder ψ) σ (b ∘ ψ) b (e₀.symm ▸ t) (e₁.symm ▸ t')
    (IsEmbeddedBordism.cylinder_of_refl ψ t.isEmbeddedBordism_degenerate)
  obtain ⟨p, hp⟩ := SimplicialSpace.HomotopyCategory.imageEdge_degenerate
    (hY := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    ((segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)) v
  rw [hp, comparison_congr φ e₀.symm rfl t (e₀.symm ▸ t),
    comparison_congr φ e₁.symm rfl t' (e₁.symm ▸ t')] at key
  have general : ∀ {C : Type} [Category.{0} C] {x y z z' z'' : C} (f : x ⟶ y) (g : y ⟶ z)
      (k : x ⟶ z) (p : z = z') (q : z = z'') (r : z'' = z'),
      f ≫ g ≫ eqToHom p = (k ≫ eqToHom q) ≫ eqToHom r → f ≫ g = k := by
    intro C _ x y z z' z'' f g k p q r h
    subst p q
    simpa using h
  exact general _ _ _ _ _ _ key

include hmap in
/-- Presentations by diffeomorphic manifolds differ by the diffeomorphism. -/
theorem presentation_comp_map {f : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    {w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌}
    {M N : UnorientedBord d} (ψ : Diffeomorph (𝓡 d) (𝓡 d) M.manifold.carrier N.manifold.carrier ∞)
    {a : M.manifold.carrier → ℕ → ℝ} {b : N.manifold.carrier → ℕ → ℝ}
    (t : IsThickening (partAt f w) M.manifold a) (t' : IsThickening (partAt f w) N.manifold b)
    (hab : b ∘ ψ = a) :
    (presentation φ t).hom ≫ G.map (UnorientedBord.ofDiffeomorph ψ) = (presentation φ t').hom := by
  show (φ M _ a t).inv ≫ _ = (φ N _ b t').inv
  exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 (map_ofDiffeomorph_comp φ hmap ψ t t' hab))

include hφ hmap in
/-- The comparison commutes with pairs of bordisms. -/
theorem tensorComparison_natural {M N M' N' : UnorientedBord d}
    (W : UnorientedBordism M.manifold N.manifold) (W' : UnorientedBordism M'.manifold N'.manifold) :
    (G.map (UnorientedBord.homMk W) ⊗ₘ G.map (UnorientedBord.homMk W')) ≫
        (tensorComparison φ N N').hom =
      (tensorComparison φ M M').hom ≫
        G.map (UnorientedBord.homMk W ⊗ₘ UnorientedBord.homMk W') := by
  obtain ⟨e₀, R₀, he₀⟩ := exists_isSmoothEmbedding_nat (M.manifold.disjointUnion M'.manifold)
  obtain ⟨e₁, R₁, he₁⟩ := exists_isSmoothEmbedding_nat (N.manifold.disjointUnion N'.manifold)
  obtain ⟨σ, ⟨hW, a₀, a₁⟩, ⟨hW', b₀, b₁⟩, hS, s₀, s₁⟩ :=
    exists_isEmbeddedBordism_pair W W' ⟨R₀, he₀⟩ ⟨R₁, he₁⟩
  let P := (PBordOfDim (d + 1) 1).segalSpaces
  let part : (SegalGamma.mk 2 ⟶ SegalGamma.mk 1) →
      (((P.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌) :=
    fun f ↦ ((P.map f).app (op ⦋1⦌)).app (op ⦋0⦌) σ
  let V : Fin 2 → (((P.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) :=
    fun i ↦ ((P.obj (SegalGamma.mk 2)).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σ
  have hv : ∀ i f, ((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ i).app (op ⦋0⦌) (part f) =
      partAt f (V i) := fun i f ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((P.map f).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) _) σ).symm
  let E := fun f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
    eqToHom (imagePart_vertexMap (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) f σ 0) ≫
      imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
        ((segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)) (part f) ≫
      eqToHom (imagePart_vertexMap (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) f σ 1).symm
  have conj : ∀ {x y p p' q q' : (PBordOfDim (d + 1) 1).HomotopyCategory hB} (g : x ⟶ y)
      (A : x ⟶ p) (B : y ⟶ q) (A' : x ⟶ p') (B' : y ⟶ q') (I : p ⟶ q) (ep : p = p') (eq : q = q'),
      g ≫ B = A ≫ I → A' = A ≫ eqToHom ep → B' = B ≫ eqToHom eq →
      g ≫ B' = A' ≫ eqToHom ep.symm ≫ I ≫ eqToHom eq := by
    intro x y p p' q q' g A B A' B' I ep eq h hA hB'
    subst ep eq hA hB'
    simp [h]
  have tr : ∀ {X : ClosedManifold d} {a : X.carrier → ℕ → ℝ} (i : Fin 2)
      (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1),
      IsThickening (((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ i).app (op ⦋0⦌) (part f)) X a →
        IsThickening (partAt f (V i)) X a := fun i f h ↦ by rwa [hv i f] at h
  have along : ∀ {X Y : UnorientedBord d} (U : UnorientedBordism X.manifold Y.manifold)
      (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) {a : X.manifold.carrier → ℕ → ℝ}
      {b : Y.manifold.carrier → ℕ → ℝ} (_ : IsEmbeddedBordism (part f) U a b)
      (ta : IsThickening (((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) (part f))
        X.manifold a)
      (tb : IsThickening (((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) (part f))
        Y.manifold b)
      (a' : X.manifold.carrier → ℕ → ℝ) (b' : Y.manifold.carrier → ℕ → ℝ) (_ : a = a') (_ : b = b')
      (ta' : IsThickening (partAt f (V 0)) X.manifold a')
      (tb' : IsThickening (partAt f (V 1)) Y.manifold b'),
      G.map (UnorientedBord.homMk U) ≫ (φ Y _ b' tb').hom = (φ X _ a' ta').hom ≫ E f := by
    intro X Y U f a b hU ta tb a' b' ha hb ta' tb'
    exact conj _ _ _ _ _ _ (congrArg vertexImage (hv 0 f)) (congrArg vertexImage (hv 1 f))
      (hmap X Y U (part f) a b ta tb hU) (comparison_congr φ (hv 0 f) ha ta ta')
      (comparison_congr φ (hv 1 f) hb tb tb')
  have A₀ : IsThickening (partAt (proj 2 0) (V 0)) M.manifold (e₀ ∘ Sum.inl) := tr 0 _ a₀
  have A₁ : IsThickening (partAt (proj 2 0) (V 1)) N.manifold (e₁ ∘ Sum.inl) := tr 1 _ a₁
  have B₀ : IsThickening (partAt (proj 2 1) (V 0)) M'.manifold (e₀ ∘ Sum.inr) := tr 0 _ b₀
  have B₁ : IsThickening (partAt (proj 2 1) (V 1)) N'.manifold (e₁ ∘ Sum.inr) := tr 1 _ b₁
  have hε₀ := Sum.elim_comp_inl_inr e₀
  have hε₁ := Sum.elim_comp_inl_inr e₁
  have S₀ : IsThickening (partAt (sumMap 2) (V 0)) (M ⊗ M').manifold
      (Sum.elim (e₀ ∘ Sum.inl) (e₀ ∘ Sum.inr)) :=
    hε₀.symm ▸ tr 0 (sumMap 2) s₀
  have S₁ : IsThickening (partAt (sumMap 2) (V 1)) (N ⊗ N').manifold
      (Sum.elim (e₁ ∘ Sum.inl) (e₁ ∘ Sum.inr)) :=
    hε₁.symm ▸ tr 1 (sumMap 2) s₁
  have hA := along W (proj 2 0) hW a₀ a₁ _ _ rfl rfl A₀ A₁
  have hB' := along W' (proj 2 1) hW' b₀ b₁ _ _ rfl rfl B₀ B₁
  have hC : G.map (UnorientedBord.homMk W ⊗ₘ UnorientedBord.homMk W') ≫
      (φ (N ⊗ N') _ _ S₁).hom = (φ (M ⊗ M') _ _ S₀).hom ≫ E (sumMap 2) :=
    along (X := M ⊗ M') (Y := N ⊗ N') (W.sum W') (sumMap 2) hS s₀ s₁ _ _ hε₀.symm hε₁.symm S₀ S₁
  have general : ∀ {X Y X' Y' Z Z' x y z x' y' z' : (PBordOfDim (d + 1) 1).HomotopyCategory hB}
      (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') (μ : X ⊗ Y ⟶ Z) (μ' : X' ⊗ Y' ⟶ Z')
      (A : X ⟶ x) (B : Y ⟶ y) (C : Z ⟶ z) (A' : X' ⟶ x') (B' : Y' ⟶ y') (C' : Z' ≅ z')
      (S : x ⊗ y ⟶ z) (S' : x' ⊗ y' ⟶ z') (p : x ⟶ x') (q : y ⟶ y') (r : z ⟶ z'),
      μ ≫ C = (A ⊗ₘ B) ≫ S → μ' ≫ C'.hom = (A' ⊗ₘ B') ≫ S' → g ≫ A' = A ≫ p → h ≫ B' = B ≫ q →
      k ≫ C'.hom = C ≫ r → (p ⊗ₘ q) ≫ S' = S ≫ r → (g ⊗ₘ h) ≫ μ' = μ ≫ k := by
    intro X Y X' Y' Z Z' x y z x' y' z' g h k μ μ' A B C A' B' C' S S' p q r e e' hg hh hk hpq
    rw [← cancel_mono C'.hom, Category.assoc, Category.assoc, hk, e', reassoc_of% e,
      tensorHom_comp_tensorHom_assoc, hg, hh, ← tensorHom_comp_tensorHom, Category.assoc, hpq]
  exact general _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tensorComparison_comp φ hφ A₀ B₀ S₀)
    (tensorComparison_comp φ hφ A₁ B₁ S₁) hA hB' hC
    (imageSumIso_imageEdge (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) σ)

/-- A part without members is a thickening of the empty manifold. -/
theorem isThickening_map_empty {f : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    (hf : ∀ β, f.toFun β = none)
    (w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌)
    (e : (ClosedManifold.empty d).carrier → ℕ → ℝ) :
    IsThickening (partAt f w) (ClosedManifold.empty d) e := by
  obtain ⟨a, ha⟩ : ∃ a : (ClosedManifold.empty d).carrier → ℕ → ℝ, ∃ N : ℕ,
      (∀ x j, N ≤ j → a x j = 0) ∧ _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ a x j := by
    obtain ⟨a, N, ha⟩ := exists_isSmoothEmbedding_nat (ClosedManifold.empty d)
    exact ⟨a, N, ha⟩
  obtain rfl : a = e := funext isEmptyElim
  refine ⟨ha, ?_⟩
  show (BordismFamilyOfDim.reindex w f.toFun (fun _ ↦ OrderHom.id) (𝟙 ⦋0⦌)).part 0 = _
  ext p
  simp [BordismFamilyOfDim.reindex, reindexPart, hf]

include hφ in
/-- The two comparisons of the unit with the image of the empty manifold at objects of `⟨1⟩`
which are thickenings of the empty manifold agree. -/
theorem baseIso_presentation_eq
    {w w' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a a' b b' : (ClosedManifold.empty d).carrier → ℕ → ℝ}
    (t : IsThickening w (ClosedManifold.empty d) a)
    (t' : IsThickening w' (ClosedManifold.empty d) a')
    (tb : IsThickening (partAt (base 1) w) (𝟙_ (UnorientedBord d)).manifold b)
    (tb' : IsThickening (partAt (base 1) w') (𝟙_ (UnorientedBord d)).manifold b') :
    (GammaCategory.baseIso (imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) w)).hom ≫
        (presentation φ tb).hom =
      (GammaCategory.baseIso (imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) w')).hom ≫
        (presentation φ tb').hom := by
  obtain ⟨γ, hγ⟩ := exists_isThickeningPath t' t
  have hγ' : IsThickeningPath (M := ClosedManifold.empty d) b' b
      (γ.map (((PBordOfDim (d + 1) 1).segalSpaces.map (base 1)).app (op ⦋0⦌))) := by
    obtain ⟨I, f, hf, he, -, -⟩ := hγ
    refine ⟨I, f, hf, BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_), funext isEmptyElim,
      funext isEmptyElim⟩
    · show IntervalGrid.reindex (b := ⦋1⦌) (a := ⦋1⦌) (BordismFamilyOfDim.intervals γ.edge) _ _ = I
      rw [he]
      exact IntervalGrid.reindex_id (a := ⦋1⦌) I
    · refine Set.ext fun p ↦ ⟨?_, ?_⟩
      · rintro ⟨-, γ', hγ', -⟩
        simp [base] at hγ'
      · rintro ⟨-, z, -⟩
        exact isEmptyElim z
  let g : imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) w ⟶
      imageObject (𝟙 (PBordOfDim (d + 1) 1)) w' :=
    (SimplicialSpace.HomotopyCategory.isoOfEdge γ).hom
  have hg : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (base 1)).map g =
      (canonicalIso tb tb').hom :=
    (SimplicialSpace.HomotopyCategory.map_isoOfEdge_hom
      (hY := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
      (hZ := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
      ((PBordOfDim (d + 1) 1).segalSpaces.map (base 1)) γ).trans
      (congrArg Iso.hom (isoOfEdge_eq_thickeningObjIso
        (hX := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1)) tb tb' hγ'))
  have general : ∀ {o x y G₀ : (PBordOfDim (d + 1) 1).HomotopyCategory hB} (i : o ⟶ x) (j : o ⟶ y)
      (k : x ⟶ y) (A : G₀ ≅ x) (B : G₀ ≅ y), i ≫ k = j → B.hom = A.hom ≫ k →
      i ≫ A.symm.hom = j ≫ B.symm.hom := by
    intro o x y G₀ i j k A B h h'
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_comp_inv, Category.assoc, h', A.inv_hom_id_assoc, h]
  exact general _ _ _ _ _
    (GammaCategory.baseIso_naturality g) ((hφ _ _ _ _ _ tb tb').trans (congrArg _ hg.symm))

include hφ hmap in
/-- Any three manifolds are presented, associatively, at one object of `⟨3⟩`. -/
theorem exists_adds_triple (X Y Z : UnorientedBord d) :
    ∃ (W : ((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).Level 3)
      (A : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 3 0)).obj W ≅ G.obj X)
      (B : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 3 1)).obj W ≅ G.obj Y)
      (C : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 3 2)).obj W ≅ G.obj Z)
      (AB : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr first₂).obj W ≅ G.obj (X ⊗ Y))
      (BC : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr last₂).obj W ≅ G.obj (Y ⊗ Z))
      (ABC : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (sumMap 3)).obj W ≅
          G.obj ((X ⊗ Y) ⊗ Z))
      (ABC' : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (sumMap 3)).obj W ≅
          G.obj (X ⊗ Y ⊗ Z)),
      GammaCategory.Adds G (tensorComparison φ) isSum_first₂ W A B AB ∧
      GammaCategory.Adds G (tensorComparison φ) isSum_last₂ W B C BC ∧
      GammaCategory.Adds G (tensorComparison φ) isSum_first₂_last W AB C ABC ∧
      GammaCategory.Adds G (tensorComparison φ) isSum_first_last₂ W A BC ABC' ∧
      ABC.hom ≫ G.map (α_ X Y Z).hom = ABC'.hom := by
  obtain ⟨w, a, b, c, tA, tB, tC, tAB, tBC, tABC, tABC'⟩ :=
    exists_disjointTriple X.manifold Y.manifold Z.manifold
  exact ⟨imageObject (𝟙 _) w, presentation φ tA, presentation φ tB, presentation φ tC,
    presentation φ (M := X ⊗ Y) tAB, presentation φ (M := Y ⊗ Z) tBC,
    presentation φ (M := (X ⊗ Y) ⊗ Z) tABC, presentation φ (M := X ⊗ Y ⊗ Z) tABC',
    adds_presentation φ hφ isSum_first₂ tA tB tAB, adds_presentation φ hφ isSum_last₂ tB tC tBC,
    adds_presentation φ hφ isSum_first₂_last (M := X ⊗ Y) tAB tC tABC,
    adds_presentation φ hφ isSum_first_last₂ (N := Y ⊗ Z) tA tBC tABC',
    presentation_comp_map φ hmap (M := (X ⊗ Y) ⊗ Z) (N := X ⊗ Y ⊗ Z)
      (Diffeomorph.sumAssoc (𝓡 d) X.manifold.carrier ∞ Y.manifold.carrier Z.manifold.carrier)
      tABC tABC' (funext fun z ↦ by rcases z with (z | z) | z <;> rfl)⟩

include hφ hmap in
/-- Any two manifolds are presented, in both orders, at one object of `⟨2⟩`. -/
theorem exists_adds_pair (X Y : UnorientedBord d) :
    ∃ (W : ((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).Level 2)
      (A : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 2 0)).obj W ≅ G.obj X)
      (B : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 2 1)).obj W ≅ G.obj Y)
      (C : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (sumMap 2)).obj W ≅ G.obj (X ⊗ Y))
      (C' : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (sumMap 2)).obj W ≅
          G.obj (Y ⊗ X)),
      GammaCategory.Adds G (tensorComparison φ) isSum_two W A B C ∧
      GammaCategory.Adds G (tensorComparison φ) isSum_two.symm W B A C' ∧
      C.hom ≫ G.map (β_ X Y).hom = C'.hom := by
  obtain ⟨w, a, b, tA, tB, tC⟩ := exists_disjointPair (d := d) X.manifold Y.manifold
  let ψ := Diffeomorph.sumComm (𝓡 d) X.manifold.carrier ∞ Y.manifold.carrier
  have hsymm : Sum.elim a b ∘ ψ.symm = Sum.elim b a := funext fun z ↦ by cases z <;> rfl
  have tC' : IsThickening (partAt (sumMap 2) w) (Y ⊗ X).manifold (Sum.elim b a) :=
    hsymm ▸ tC.comp_diffeomorph (N := (Y ⊗ X).manifold) ψ.symm
  exact ⟨imageObject (𝟙 _) w, presentation φ tA, presentation φ tB,
    presentation φ (M := X ⊗ Y) tC, presentation φ tC',
    adds_presentation φ hφ isSum_two (M := X) (N := Y) tA tB tC,
    adds_presentation φ hφ isSum_two.symm (M := Y) (N := X) tB tA tC',
    presentation_comp_map φ hmap (M := X ⊗ Y) (N := Y ⊗ X) ψ tC tC'
      (funext fun z ↦ by cases z <;> rfl)⟩

include hφ hmap in
/-- Any manifold is presented at an object of `⟨1⟩` as its sum with the empty manifold, which
agrees with the presentation of the unit at any thickening of the empty manifold. -/
theorem exists_adds_single (X : UnorientedBord d)
    {x₀ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a₀ b₀ : (ClosedManifold.empty d).carrier → ℕ → ℝ}
    (t₀ : IsThickening x₀ (ClosedManifold.empty d) a₀)
    (tb₀ : IsThickening (partAt (base 1) x₀) (𝟙_ (UnorientedBord d)).manifold b₀) :
    ∃ (W : ((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).Level 1)
      (O : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (base 1)).obj W ≅
          G.obj (𝟙_ (UnorientedBord d)))
      (A : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 1 0)).obj W ≅ G.obj X)
      (C : (((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).pr (proj 1 0)).obj W ≅
          G.obj (𝟙_ (UnorientedBord d) ⊗ X)),
      GammaCategory.Adds G (tensorComparison φ) (isSum_base_left (proj 1 0)) W O A C ∧
      (GammaCategory.baseIso W).hom ≫ O.hom =
        (GammaCategory.baseIso (imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) x₀)).hom ≫
          (presentation φ tb₀).hom ∧
      C.hom ≫ G.map (λ_ X).hom = A.hom := by
  obtain ⟨x, a, hx⟩ := exists_thickening X.manifold
  let ψ := (Diffeomorph.sumComm (𝓡 d) (ClosedManifold.empty d).carrier ∞ X.manifold.carrier).trans
    (Diffeomorph.sumEmpty (𝓡 d) X.manifold.carrier ∞)
  have hw : ∀ β, BordismFamilyOfDim.part x β =
      {p | timeParam p ∈ (BordismFamilyOfDim.intervals x).box ∧ p.1.1 ∈ ![range a] β} := fun β ↦ by
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hx.2
  have tO : IsThickening (partAt (base 1) x) (𝟙_ (UnorientedBord d)).manifold b₀ :=
    isThickening_map_empty (fun _ ↦ rfl) x b₀
  have tA := isThickening_map_labelled hw (proj 1 0) hx.1 fun q ↦ by
    simp [proj]
  have hC : a ∘ ψ = Sum.elim b₀ a := funext fun z ↦ by
    rcases z with z | z
    · exact isEmptyElim (α := (ClosedManifold.empty d).carrier) z
    · rfl
  have tC : IsThickening (partAt (proj 1 0) x) (𝟙_ (UnorientedBord d) ⊗ X).manifold
      (Sum.elim b₀ a) :=
    hC ▸ tA.comp_diffeomorph (N := (𝟙_ (UnorientedBord d) ⊗ X).manifold) ψ
  refine ⟨imageObject (𝟙 _) x, presentation φ tO, presentation φ tA, presentation φ tC,
    adds_presentation φ hφ (isSum_base_left (proj 1 0)) (M := 𝟙_ _) (N := X) tO tA tC, ?_,
    presentation_comp_map φ hmap (M := 𝟙_ (UnorientedBord d) ⊗ X) (N := X) ψ tC tA hC⟩
  -- pass to the empty part, where the unit was chosen
  let y := partAt (base 1) x
  have ty : IsThickening (partAt (base 1) y) (𝟙_ (UnorientedBord d)).manifold b₀ :=
    isThickening_map_empty (fun _ ↦ rfl) y b₀
  have hy := partAt_map (d := d) (base 1) (comp_base (base 1)) x
  have step : ∀ {o p p' g : (PBordOfDim (d + 1) 1).HomotopyCategory hB} (i : o ⟶ p) (j : o ⟶ p')
      (A : g ≅ p) (B : g ≅ p') (e : p = p'),
      i ≫ eqToHom e = j → B.hom = A.hom ≫ eqToHom e → j ≫ B.symm.hom = i ≫ A.symm.hom := by
    intro o p p' g i j A B e h h'
    subst e
    simp only [eqToHom_refl, Category.comp_id] at h h'
    rw [← h, show B = A from Iso.ext h']
  have hb := GammaCategory.baseIso_levelFunctor (base 1)
    (imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) x)
  rw [GammaCategory.cmp_hom_app] at hb
  exact (step _ _ (φ _ _ _ ty) (φ _ _ _ tO) (congrArg vertexImage hy) hb
    (comparison_congr φ hy rfl ty tO)).trans
    (baseIso_presentation_eq φ hφ (w := y) (w' := x₀) tO t₀ ty tb₀)

include hφ hmap in
/-- A functor which takes manifolds to their thickenings, compatibly with the canonical paths of
thickenings, and bordisms to their embeddings is the comparison with bordisms in one direction. -/
theorem isBordismCompatible_of_imageEdge :
    ∃ _ : G.Braided, IsBordismCompatible (𝟙 (PBordOfDim (d + 1) 1)) G := by
  obtain ⟨x₀, a₀, t₀⟩ := exists_thickening (ClosedManifold.empty d)
  let b₀ : (ClosedManifold.empty d).carrier → ℕ → ℝ := a₀
  have tb₀ : IsThickening (partAt (base 1) x₀) (𝟙_ (UnorientedBord d)).manifold b₀ :=
    isThickening_map_empty (fun _ ↦ rfl) x₀ b₀
  let u : ((PBordOfDim (d + 1) 1).homotopyGammaCategory hB).unitObj ≅ G.obj (𝟙_ _) :=
    GammaCategory.baseIso (imageObject (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) x₀) ≪≫
      presentation φ tb₀
  suffices h : ∃ (_ : G.Braided), ∀ X Y,
      Functor.LaxMonoidal.μ G X Y = (tensorComparison φ X Y).hom by
    obtain ⟨hb, hμ⟩ := h
    refine ⟨hb, φ, hmap, fun M N v a b t₀ t₁ t ↦ ?_⟩
    rw [hμ]
    exact tensorComparison_comp φ hφ t₀ t₁ t
  refine GammaCategory.exists_braided G (tensorComparison φ) u ?_ ?_ ?_ ?_ ?_
  · intro X Y f Z
    obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective f
    have h := tensorComparison_natural φ hφ hmap W
      (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) Z.manifold.carrier ∞))
    change (G.map (UnorientedBord.homMk W) ⊗ₘ G.map (𝟙 Z)) ≫ _ = _ at h
    rw [G.map_id, tensorHom_id] at h
    exact h
  · intro Z X Y f
    obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective f
    have h := tensorComparison_natural φ hφ hmap
      (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) Z.manifold.carrier ∞)) W
    change (G.map (𝟙 Z) ⊗ₘ G.map (UnorientedBord.homMk W)) ≫ _ = _ at h
    rw [G.map_id, id_tensorHom] at h
    exact h
  · exact exists_adds_triple φ hφ hmap
  · exact exists_adds_pair φ hφ hmap
  · exact fun X ↦ exists_adds_single φ hφ hmap X t₀ tb₀

end Canon.Bordism
