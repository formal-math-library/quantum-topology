/-
Paths of maps of algebras from modifications of their transformations.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.Cylinders
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths

/-!
# Paths of maps of algebras

A map between two algebras with `n` compatible multiplications in the rows of a bicategory is a
transformation between their diagrams.  Two maps with given ends are homotopic if a modification
joins their transformations that is invertible and an identity over the sides.

## Main definitions and results

* `PrTensor.AlgebraPoints.mapDiagram`: the diagram of a map.
* `PrTensor.AlgebraPoints.π₀_mk_eq_of_iso`: the path of an invertible modification.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory Opposite Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor)

namespace PrTensor.AlgebraPoints

section Cylinder

variable {B : Type v} [Bicategory.{w, w'} B] {S : SSet.{u}}

/-- A diagram on a cylinder that is constant over a map is constant over all maps that factor
through it. -/
theorem comap_comp_eq {L A A' : SSet.{u}} {Z : Diagram (L ⊗ Δ[1]) B} {φ : A' ⟶ L} {s : A' ⟶ A}
    {ψ : A ⟶ L} (hφ : φ = s ≫ ψ) {V : Diagram A B} (h : Z.comap (ψ ▷ Δ[1]) = V.comap (fst A Δ[1])) :
    Z.comap (φ ▷ Δ[1]) = (V.comap s).comap (fst A' Δ[1]) := by
  subst hφ
  rw [MonoidalCategory.comp_whiskerRight]
  exact (congrArg (Diagram.comap (s ▷ Δ[1])) h).trans
    (congrArg (fun φ => Diagram.comap φ V) (CartesianMonoidalCategory.whiskerRight_fst _ _))

/-- The 1-cells of a diagram on a cylinder are identities where it is constant. -/
theorem map_heq_id_of_comap {L : SSet.{u}} {Z : Diagram (L ⊗ Δ[1]) B} {g : S ⟶ L} {V : Diagram S B}
    (h : Z.comap (g ▷ Δ[1]) = V.comap (fst S Δ[1])) (x : S _⦋0⦌) :
    (∀ p, Z.obj (g.app _ x, p) = V.obj x) ∧
      Z.map (prodEdge (.id (g.app _ x)) edge₁) ≍ 𝟙 (V.obj x) := by
  have hE : ((prodEdge (.id x) edge₁).map (g ▷ Δ[1])).edge =
      (prodEdge (.id (g.app _ x)) edge₁).edge := Prod.ext (σ_naturality_apply g 0 x) rfl
  exact ⟨fun p => congrArg (fun Z : Diagram (S ⊗ Δ[1]) B => Z.obj (x, p)) h,
    ((Z.map_heq hE).symm.trans (congr_arg_heq (fun Z => Diagram.map Z (prodEdge (.id x) edge₁))
      h)).trans (heq_of_eq (V.map_id x))⟩

/-- An invertible modification between two transformations is a diagram on a cylinder, constant at
the ends of the transformations and over the parts where the modification is an identity. -/
theorem exists_cylinder_of_iso {X Y : Diagrams S B} {σ τ : X ⟶ Y} (β : σ ≅ τ)
    {M M' : Diagram (S ⊗ Δ[1]) B} (hM : curry M = arrowDiagram σ)
    (hM' : curry M' = arrowDiagram τ) :
    ∃ Z : Diagram ((S ⊗ Δ[1]) ⊗ Δ[1]) B, Z.comap ι₀ = M ∧ Z.comap ι₁ = M' ∧
      Z.comap (ι₀ ▷ Δ[1]) = X.as.comap (fst S Δ[1]) ∧
      Z.comap (ι₁ ▷ Δ[1]) = Y.as.comap (fst S Δ[1]) ∧
      ∀ {A : SSet.{u}} (g : A ⟶ S), M.comap (g ▷ Δ[1]) = M'.comap (g ▷ Δ[1]) →
        (∃ h, (restrictFunctor g X Y).map β.hom = eqToHom h) →
          Z.comap ((g ▷ Δ[1]) ▷ Δ[1]) = (M.comap (g ▷ Δ[1])).comap (fst (A ⊗ Δ[1]) Δ[1]) := by
  have hF : ∀ {i j : Fin ((⦋1⦌ : SimplexCategory).len + 1)} (u : i ⟶ j),
      IsIso ((ComposableArrows.mk₁ β.hom).map u) := fun {i j} u => by
    obtain rfl | h := eq_or_ne i j
    · rw [Subsingleton.elim u (𝟙 i), CategoryTheory.Functor.map_id]
      infer_instance
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt (lt_of_le_of_ne (leOfHom u) h)
      exact inferInstanceAs (IsIso β.hom)
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := Chains.exists_diagram_of_isIso (l := ⦋1⦌) hF (z := ![M, M'])
    fun i => by
      fin_cases i
      exacts [hM, hM']
  refine ⟨Z, h₁ 0, h₁ 1, h₂, h₃, fun g hg hβ => h₄ g (fun i => ?_) (mk₁_comp_appFunctor hβ)⟩
  fin_cases i
  exacts [rfl, hg.symm]

/-- The restriction of diagrams along an isomorphism is injective. -/
theorem comap_injective {A A' : SSet.{u}} {f : A' ⟶ A} (hf : IsIso f) :
    Function.Injective (Diagram.comap f : Diagram A B → Diagram A' B) := fun X Y h => by
  have h' : X.comap (inv f ≫ f) = Y.comap (inv f ≫ f) := congrArg (Diagram.comap (inv f)) h
  rwa [IsIso.inv_hom_id] at h'

end Cylinder

section Diagram

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {K K' : Fin (n + 1 + 1) → SimplexCategory}
  {I : Fin n → SimplexCategory} {b : SimplexCategory}
  {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) (γ : I ≅ algebraIndex K) (δ : b ≅ mapLength K)
  (y : (X.obj (op K)) _⦋0⦌)

/-- The diagram of a chain of maps of algebras. -/
def mapDiagram : Diagram (NDelta.over.{max v w w'} I ⊗ SSet.stdSimplex.obj b) B :=
  Chains.eval 0 (pointDiagram j (shapeIso γ δ).hom y)

/-- The diagram of a chain of maps determines the diagram of chains. -/
theorem constDiagram_mapDiagram (hK : chainLength K = ⦋0⦌) :
    Chains.constDiagram (chainLength K) (mapDiagram j γ δ y) =
      pointDiagram j (shapeIso γ δ).hom y := by
  have key : ∀ (l : SimplexCategory) (_ : l = ⦋0⦌)
      (D : Diagram (NDelta.over.{max v w w'} I ⊗ SSet.stdSimplex.obj b) (Chains B l)),
        Chains.constDiagram l (Chains.eval 0 D) = D := by
    rintro _ rfl D
    exact Supplements.constDiagram_eval D
  exact key _ hK _

/-- The diagram of a chain of maps is natural in the multi-index. -/
theorem eval_pointDiagram_map_eq {S' : SSet.{max v w w'}} {e' : S' ⟶ chainDomain n 1 K'}
    {s : S' ⟶ NDelta.over I ⊗ SSet.stdSimplex.obj b} {w : K' ⟶ K} (hK : chainLength K = ⦋0⦌)
    (h : e' ≫ chainDomainMap w = s ≫ (shapeIso γ δ).hom) (i : Fin ((chainLength K').len + 1)) :
    Chains.eval i (pointDiagram j e' ((X.map w.op).app _ y)) = (mapDiagram j γ δ y).comap s := by
  have hi : ((dropFunctor (n + 1) 1).map w 0).toOrderHom i = 0 := by
    have : Subsingleton (Fin ((chainLength K).len + 1)) := by
      rw [hK]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  rw [eval_pointDiagram_map j h, hi]
  rfl

variable {y} in
/-- The diagrams of two chains of maps with the same image under a map of multi-indices agree over
it. -/
theorem comap_mapDiagram_eq (hK : chainLength K = ⦋0⦌) (w : K' ⟶ K) {y' : (X.obj (op K)) _⦋0⦌}
    (h : (X.map w.op).app _ y = (X.map w.op).app _ y') :
    (mapDiagram j γ δ y).comap (chainDomainMap w ≫ (shapeIso γ δ).inv) =
      (mapDiagram j γ δ y').comap (chainDomainMap w ≫ (shapeIso γ δ).inv) := by
  have hs : 𝟙 _ ≫ chainDomainMap.{max v w w'} w =
      (chainDomainMap w ≫ (shapeIso γ δ).inv) ≫ (shapeIso γ δ).hom := by simp
  rw [← eval_pointDiagram_map_eq j γ δ y hK hs 0, h, eval_pointDiagram_map_eq j γ δ y' hK hs]

end Diagram

section Ends

variable {n : ℕ} {K K' : Fin (n + 1 + 1) → SimplexCategory} {I : Fin n → SimplexCategory}
  (γ : I ≅ algebraIndex K) (δ : ⦋1⦌ ≅ mapLength K) (w : K' ⟶ K)

/-- The map of products of an isomorphism of simplices is an isomorphism. -/
theorem isIso_whiskerLeft_map (C : SSet.{u}) {a b : SimplexCategory} {f : a ⟶ b} (hf : IsIso f) :
    IsIso (C ◁ SSet.stdSimplex.map f) :=
  have : IsIso (SSet.stdSimplex.{u}.map f) := Functor.map_isIso SSet.stdSimplex.{u} f
  inferInstance

/-- A map of products that is constant in the direction of an edge. -/
theorem exists_whiskerLeft_map_eq {C D : SSet.{u}} {a : SimplexCategory} (ha : a = ⦋0⦌)
    (f : a ⟶ ⦋1⦌) (g : C ⟶ D) : ∃ h : C ⊗ SSet.stdSimplex.obj a ⟶ D,
      C ◁ SSet.stdSimplex.map f ≫ g ▷ Δ[1] = h ≫ ι₀ ∨
        C ◁ SSet.stdSimplex.map f ≫ g ▷ Δ[1] = h ≫ ι₁ := by
  subst ha
  obtain ⟨p, rfl⟩ := SimplexCategory.exists_eq_const_of_zero f
  obtain ⟨h₀, h₁⟩ := whiskerLeft_δ_comp (g ▷ Δ[1])
  rw [ι₀_comp] at h₀
  rw [ι₁_comp] at h₁
  have h {f f' : ⦋0⦌ ⟶ ⦋1⦌} (h : f = f') : C ◁ SSet.stdSimplex.map f' ≫ g ▷ Δ[1] =
      C ◁ SSet.stdSimplex.map f ≫ g ▷ Δ[1] := by rw [h]
  refine ⟨fst _ _ ≫ g, ?_⟩
  fin_cases p
  · exact Or.inl ((h SimplexCategory.δ_one_eq_const).trans (h₀.trans (Category.assoc _ _ _).symm))
  · exact Or.inr ((h SimplexCategory.δ_zero_eq_const).trans (h₁.trans (Category.assoc _ _ _).symm))

/-- The map of shapes of a map of multi-indices is a map of the shapes of the algebras, followed by
a map in the direction of the maps. -/
theorem chainDomainMap_comp_inv_eq : chainDomainMap.{u} w ≫ (shapeIso γ δ).inv =
    (_ ◁ SSet.stdSimplex.map ((takeFunctor (n + 1) 1).map w (Fin.last n) ≫ δ.inv)) ≫
      shapeMap ((initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv) ▷ Δ[1] := by
  refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ?_
  refine Eq.trans ?_ (MonoidalCategory.tensorHom_def' _ _)
  exact congrArg₂ (· ⊗ₘ ·) ((NDelta.overFunctor.{u} n).map_comp _ _).symm
    (SSet.stdSimplex.{u}.map_comp _ _).symm

/-- The map of shapes of an end in the direction of the maps. -/
theorem exists_chainDomainMap_comp_inv_eq (hK' : mapLength K' = ⦋0⦌) :
    ∃ f : chainDomain.{u} n 1 K' ⟶ NDelta.over I,
      chainDomainMap.{u} w ≫ (shapeIso γ δ).inv = f ≫ ι₀ ∨
        chainDomainMap.{u} w ≫ (shapeIso γ δ).inv = f ≫ ι₁ := by
  rw [chainDomainMap_comp_inv_eq]
  exact exists_whiskerLeft_map_eq hK' _ _

end Ends

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l)) {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K)) {H : SSet.{max v w w'}}
  {K : Fin (n + 1 + 1) → SimplexCategory} {I : Fin n → SimplexCategory}
  {m : H ⟶ X.obj (op K)} (hm : IsCellInclusion X m) (γ : I ≅ algebraIndex K)

include hπ hι hj hm

/-- Two cells that are maps of algebras are homotopic if an invertible modification joins their
transformations that is an identity over the sides. -/
theorem π₀_mk_eq_of_iso (δ : ⦋1⦌ ≅ mapLength K) (hK : chainLength K = ⦋0⦌) {z z' : H _⦋0⦌}
    {M M' : Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) B}
    (hM : mapDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z) = M)
    (hM' : mapDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z') = M')
    {A A' : Diagrams (NDelta.over.{max v w w'} I) B} {σ τ : A ⟶ A'} (hσ : curry M = arrowDiagram σ)
    (hτ : curry M' = arrowDiagram τ) (β : σ ≅ τ)
    (hβ : ∀ i, I i ≠ ⦋0⦌ → ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
      ∃ h, (restrictFunctor (shapeMap f) A A').map β.hom = eqToHom h) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  obtain ⟨Z, h₀, h₁, h₂, h₃, h₄⟩ := exists_cylinder_of_iso β hσ hτ
  have hD := constDiagram_mapDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z) hK
  have hD' := constDiagram_mapDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z') hK
  rw [hM] at hD
  rw [hM'] at hD'
  obtain ⟨E, hE⟩ := exists_edge_of_diagram hπ hι hj (shapeIso γ δ)
    (Z := Chains.constDiagram (chainLength K) Z) (y := m.app _ z) (y' := m.app _ z')
    ((congrArg (Chains.constDiagram _) h₀).trans hD)
    ((congrArg (Chains.constDiagram _) h₁).trans hD') fun ⟨s, t⟩ => by
      obtain ⟨p, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases p
      · obtain ⟨h, h'⟩ := map_heq_id_of_comap h₂ s
        exact (isUnitArrow_of_heq (h _) (h _) h').const
      · obtain ⟨h, h'⟩ := map_heq_id_of_comap h₃ s
        exact (isUnitArrow_of_heq (h _) (h _) h').const
  refine hm.π₀_mk_eq E fun i hi K' w hw => ?_
  induction i using Fin.lastCases with
  | last => exact absurd hK hi
  | cast i =>
    have : IsIso ((dropFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a =>
      hw.2 (Fin.natAdd (n + 1) a) fun h =>
        (i.is_lt.trans_le (Nat.le_add_right (n + 1) a)).ne' (congrArg Fin.val h)
    have hz := (hm.hasConstantEnds _ hi).map_eq w hw.1 z z'
    refine ⟨_, hE w hz ?_⟩
    suffices h : ∃ Z' : Diagram (chainDomain n 1 K') B,
        Z.comap ((chainDomainMap w ≫ (shapeIso γ δ).inv) ▷ Δ[1]) = Z'.comap (fst _ _) from
      h.elim fun Z' h => ⟨Chains.constDiagram _ Z', congrArg (Chains.constDiagram _) h⟩
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨f, h | h⟩ := exists_chainDomainMap_comp_inv_eq γ δ w hw.1
      exacts [⟨_, comap_comp_eq h h₂⟩, ⟨_, comap_comp_eq h h₃⟩]
    | cast i =>
      refine ⟨_, comap_comp_eq (chainDomainMap_comp_inv_eq γ δ w) (h₄ _ ?_ (hβ i
        (fun h => hi ((SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩).symm.trans h)) _
          (hw.algebraIndex γ)))⟩
      have h := comap_mapDiagram_eq (j ≫ ι.app (1 : ℕ)) γ δ hK w hz
      rw [hM, hM'] at h
      rw [chainDomainMap_comp_inv_eq] at h
      refine comap_injective (isIso_whiskerLeft_map _ ?_) h
      exact IsIso.comp_isIso' (hw.2 (Fin.last n).castSucc fun h =>
        (Fin.castSucc_lt_last i).ne' (Fin.castSucc_injective _ h)) inferInstance

end PrTensor.AlgebraPoints
