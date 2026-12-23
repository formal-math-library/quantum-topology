import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteHeart
import Canon.Lemmas.SatakeTheory.Existence.DiscreteFamily
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending

/-!
# Discrete mapping spaces between maps

Let `Q` be a class of objects of a family `A` over a category `N` such that the mapping spaces
between members of `Q` are discrete.  Then so are the mapping spaces between maps `T ⟶ A` over `N`
with values in `Q` that are given on a part of `T`.

## Main result

* `SatakeTheory.MapsExtending.exists_filler_mapSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty InfinityCat
open LanglandsTheory (boundary_edge_mem)

namespace SatakeTheory

/-- A map with the right lifting property for monomorphisms extends a lift given on
`B ⊗ D ∪ T ⊗ C`. -/
theorem exists_lift_pushoutProduct_of_rlp {X Y B T C D : SSet.{u}} {q : X ⟶ Y}
    (hq : (monomorphisms SSet.{u}).rlp q) (i : B ⟶ T) [Mono i] (j : C ⟶ D) [Mono j]
    (H : T ⊗ D ⟶ Y) (u : B ⊗ D ⟶ X) (v : T ⊗ C ⟶ X) (hu : u ≫ q = i ▷ D ≫ H)
    (hv : v ≫ q = T ◁ j ≫ H) (huv : i ▷ C ≫ v = B ◁ j ≫ u) :
    ∃ L : T ⊗ D ⟶ X, L ≫ q = H ∧ i ▷ D ≫ L = u ∧ T ◁ j ≫ L = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have : Mono sq.ι := FoundationalLemmas.Joyal.mono_pushoutProduct i j
  have := hq sq.ι (monomorphisms.infer_property _)
  have hinl : sq.inl ≫ sq.ι = T ◁ j := sq.inl_ι
  have hinr : sq.inr ≫ sq.ι = i ▷ D := sq.inr_ι
  let top : sq.pt ⟶ X := sq.isPushout.desc v u huv
  have htl : sq.inl ≫ top = v := sq.isPushout.inl_desc _ _ _
  have htr : sq.inr ≫ top = u := sq.isPushout.inr_desc _ _ _
  have sqc : CommSq top sq.ι q H := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% htl, reassoc_of% hinl, hv]
    · rw [reassoc_of% htr, reassoc_of% hinr, hu]⟩
  exact ⟨sqc.lift, sqc.fac_right, by rw [← hinr, Category.assoc, sqc.fac_left, htr],
    by rw [← hinl, Category.assoc, sqc.fac_left, htl]⟩

/-- Transformations between two maps to the nerve of a category that form a sphere of dimension at
least one are all equal. -/
theorem nerve_transformation_eq {E : Type u} [Category.{u} E] {T : SSet.{u}} {n : ℕ}
    (h : (T ⊗ (∂Δ[n + 2] : SSet.{u})) ⊗ Δ[1] ⟶ nerve E) {F G : T ⟶ nerve E}
    (h₀ : ι₀ ≫ h = fst _ _ ≫ F) (h₁ : ι₁ ≫ h = fst _ _ ≫ G)
    (k₀ : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    h = (fst _ _ ≫ lift (𝟙 T) (SSet.const k₀)) ▷ Δ[1] ≫ h := by
  refine cylinder_hom_ext ?_ ?_ fun ⟨x, k⟩ => ?_
  · rw [ι₀_comp_assoc, h₀]
    simp
  · rw [ι₁_comp_assoc, h₁]
    simp
  · let W : SSet.{u} := (∂Δ[n + 2] : SSet.{u})
    let c : Δ[1] ⊗ W ⟶ nerve E := lift (lift (SSet.const x) (snd _ _)) (fst _ _) ≫ h
    let γ : W ⟶ (nerve E).mapSpace (F.app _ x) (G.app _ x) := mapSpace.ofArrows c
      ((congrArg (lift (SSet.const x) (𝟙 W) ≫ ·) h₀).trans
        ((lift_fst_assoc _ _ _).trans (SSet.const_comp _ _)))
      ((congrArg (lift (SSet.const x) (𝟙 W) ≫ ·) h₁).trans
        ((lift_fst_assoc _ _ _).trans (SSet.const_comp _ _)))
    have e := congrArg (fun f => (mapSpace.arrows f).app _ (SSet.yonedaEquiv (𝟙 Δ[1]), W.σ 0 k))
      ((nerve_sphere_eq_const γ k₀).trans (SSet.const_comp k₀ γ).symm)
    rw [mapSpace.arrows_comp, show mapSpace.arrows γ = c from mapSpace.arrows_ofArrows _ _ _] at e
    let s : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    have hs : T.map s.op x = T.σ 0 x :=
      congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => T.map φ.op x) (Subsingleton.elim _ _)
    have e' : h.app _ ((T.map s.op x, W.σ 0 k), SSet.yonedaEquiv (𝟙 Δ[1])) =
      h.app _ ((T.map s.op x, W.map s.op k₀), SSet.yonedaEquiv (𝟙 Δ[1])) := e
    rw [hs] at e'
    exact e'

namespace MapsExtending

variable {B T N A : SSet.{u}} [N.IsStrictSegal] [Quasicategory A] {t : B ⟶ T} {p : T ⟶ N}
  {q : A ⟶ N} {j : B ⟶ A}

/-- **Maps with values in a class of objects with discrete mapping spaces have discrete mapping
spaces.** -/
theorem exists_filler_mapSpace (Q : Set (A _⦋0⦌))
    (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ A.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ A.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    {Φ Ψ : T ⟶ A} {hΦ : Φ ≫ q = p} {hΦj : t ≫ Φ = j} {hΨ : Ψ ≫ q = p} {hΨj : t ≫ Ψ = j}
    (hΦQ : ∀ x, Φ.app _ x ∈ Q) (hΨQ : ∀ x, Ψ.app _ x ∈ Q) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶
      (MapsExtending t p q j).mapSpace (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj)) :
    ∃ σ : Δ[n + 2] ⟶ (MapsExtending t p q j).mapSpace (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj),
      ∂Δ[n + 2].ι ≫ σ = β := by
  let W : SSet.{u} := (∂Δ[n + 2] : SSet.{u})
  let P := InfinityCat.fullSubcomplex A Q
  obtain ⟨η, -, hη⟩ := LanglandsTheory.exists_trivialFibration_toNerve
    (LanglandsTheory.exists_filler_mapSpace_fullSubcomplex Q hfill)
  let k₀ : W _⦋0⦌ := W.δ 0 ⟨stdSimplex.edge (n + 2) 0 0 le_rfl, boundary_edge_mem 0 0 le_rfl⟩
  -- the sphere as a transformation with parameters, and its part at one parameter
  let c : (T ⊗ W) ⊗ Δ[1] ⟶ A := (α_ _ _ _).hom ≫ T ◁ MappingClass.cylinder β ≫ family t p q j
  have c₀ : ι₀ ≫ c = fst _ _ ≫ Φ := by
    rw [← whiskerLeft_const Φ hΦ hΦj, ← MappingClass.ι₀_cylinder β]
    rfl
  have c₁ : ι₁ ≫ c = fst _ _ ≫ Ψ := by
    rw [← whiskerLeft_const Ψ hΨ hΨj, ← MappingClass.ι₁_cylinder β]
    rfl
  have cB : t ▷ W ▷ Δ[1] ≫ c = fst _ _ ≫ fst _ _ ≫ j := by
    refine Eq.trans ?_ (congrArg (fun f => (α_ _ _ _).hom ≫ B ◁ MappingClass.cylinder β ≫ f)
      (family_base (i := t) (p := p) (q := q) (j := j)))
    rfl
  have cP : Subcomplex.range c ≤ P := range_le_fullSubcomplex c fun w => by
    rcases cylinder_vertex_cases w with hw | hw <;> rw [hw]
    · exact (congrArg (fun f : T ⊗ W ⟶ A => f.app _ w.1) c₀).symm ▸ hΦQ _
    · exact (congrArg (fun f : T ⊗ W ⟶ A => f.app _ w.1) c₁).symm ▸ hΨQ _
  let v : (T ⊗ W) ⊗ Δ[1] ⟶ (P : SSet.{u}) := Subcomplex.lift c cP
  let g : T ⊗ Δ[1] ⟶ (P : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 T) (SSet.const k₀) ▷ Δ[1] ≫ v
  have hv := nerve_transformation_eq (v ≫ η)
    (F := Subcomplex.lift Φ (range_le_fullSubcomplex Φ hΦQ) ≫ η)
    (G := Subcomplex.lift Ψ (range_le_fullSubcomplex Ψ hΨQ) ≫ η)
    (by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ η) ((cancel_mono P.ι).1 c₀))
    (by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ η) ((cancel_mono P.ι).1 c₁)) k₀
  -- it is constant at the ends and on the given part
  let s : (T ⊗ Δ[1]) ⊗ W ⟶ (T ⊗ W) ⊗ Δ[1] := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let T₀ : (T ⊗ Δ[1]).Subcomplex := Subcomplex.range (t ▷ Δ[1]) ⊔
    (Subcomplex.range (ι₀ : T ⟶ T ⊗ Δ[1]) ⊔ Subcomplex.range (ι₁ : T ⟶ T ⊗ Δ[1]))
  have hT₀ : T₀.ι ▷ W ≫ s ≫ v = fst _ _ ≫ T₀.ι ≫ g := by
    rw [← cancel_mono P.ι]
    ext d ⟨⟨x, hx⟩, w⟩
    rcases hx with ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (congrArg (fun f : (B ⊗ W) ⊗ Δ[1] ⟶ A => f.app _ ((b.1, w), b.2)) cB).trans
        (congrArg (fun f : (B ⊗ W) ⊗ Δ[1] ⟶ A => f.app _
          ((b.1, (SSet.const k₀ : T ⟶ W).app _ (t.app _ b.1)), b.2)) cB).symm
    · exact (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, w)) c₀).trans
        (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, (SSet.const k₀ : T ⟶ W).app _ x)) c₀).symm
    · exact (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, w)) c₁).trans
        (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, (SSet.const k₀ : T ⟶ W).app _ x)) c₁).symm
  -- so it extends
  obtain ⟨L, -, hL, hLv⟩ := exists_lift_pushoutProduct_of_rlp hη T₀.ι ∂Δ[n + 2].ι
    (fst _ _ ≫ g ≫ η) (fst _ _ ≫ T₀.ι ≫ g) (s ≫ v) (by simp)
    (by
      rw [Category.assoc, hv]
      rfl)
    (by rw [hT₀, whiskerLeft_fst_assoc])
  let f : T ⊗ (Δ[1] ⊗ Δ[n + 2]) ⟶ A := (α_ _ _ _).inv ≫ L ≫ P.ι
  have hf : ∀ {d : SimplexCategoryᵒᵖ} (x : (T ⊗ Δ[1] : SSet.{u}).obj d) (hx : x ∈ T₀.obj d)
      (y : (Δ[n + 2] : SSet.{u}).obj d), f.app _ (x.1, x.2, y) = (g.app _ x).1 := fun x hx y =>
    congrArg (fun f : (T₀ : SSet.{u}) ⊗ Δ[n + 2] ⟶ (P : SSet.{u}) => (f.app _ (⟨x, hx⟩, y)).1) hL
  have hfq : f ≫ q = fst _ _ ≫ p := congrArg ((α_ _ _ _).inv ≫ ·) <|
    show L ≫ P.ι ≫ q = fst _ _ ≫ fst _ _ ≫ p from hom_ext_of_app_one fun ⟨x, y⟩ => by
      have hy : y ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
        (boundary_obj_eq_univ 1 (n + 2)).symm ▸ trivial
      refine (congrArg (fun f : (T ⊗ Δ[1]) ⊗ W ⟶ (P : SSet.{u}) => q.app _ (f.app _ (x, ⟨y, hy⟩)).1)
        hLv).trans ?_
      exact congrArg (fun f : T ⊗ MapsExtending t p q j ⟶ N => f.app _ (x.1,
        (MappingClass.cylinder β).app _ (⟨y, hy⟩, x.2))) family_comp
  have hfj : t ▷ _ ≫ f = fst _ _ ≫ j := by
    ext d ⟨b, i, y⟩
    exact (hf (t.app _ b, i) (Or.inl ⟨(b, i), rfl⟩) y).trans
      (congrArg (fun f : (B ⊗ W) ⊗ Δ[1] ⟶ A => f.app _
        ((b, (SSet.const k₀ : T ⟶ W).app _ (t.app _ b)), i)) cB)
  refine ⟨mapSpace.ofArrows (MapsExtending.lift f hfq hfj) ?_ ?_, ?_⟩
  · refine MapsExtending.hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_lift, whiskerLeft_const]
    ext d ⟨x, y⟩
    exact (hf (ι₀.app d x) (Or.inr (Or.inl ⟨x, rfl⟩)) y).trans
      (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, (SSet.const k₀ : T ⟶ W).app _ x)) c₀)
  · refine MapsExtending.hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_lift, whiskerLeft_const]
    ext d ⟨x, y⟩
    exact (hf (ι₁.app d x) (Or.inr (Or.inr ⟨x, rfl⟩)) y).trans
      (congrArg (fun f : T ⊗ W ⟶ A => f.app _ (x, (SSet.const k₀ : T ⟶ W).app _ x)) c₁)
  · refine mapSpace.hom_ext (MapsExtending.hom_ext ?_)
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, whiskerLeft_lift]
    exact congrArg (fun f => (α_ _ _ _).inv ≫ f ≫ P.ι) hLv

end MapsExtending

end SatakeTheory
