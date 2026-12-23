/-
The topological manifolds under framed manifolds.
-/
import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover

/-!
# Framed manifolds and topological manifolds

The ∞-operad `FactorizationHomology.FrOp n` consists of framed manifolds and framed embeddings, the
∞-operad `FactorizationHomology.MfldOp n` of topological manifolds with a finite good cover and
topological embeddings.  Forgetting the framings and the smooth structures is a map from the part of
the first on the manifolds with a finite good cover to the second.

## Main definitions and results

* `SharedLemmasB.mem_allManifolds_pts`: the space of points of a piece is a topological manifold.
* `SharedLemmasB.frForget n`: the forgetful map from framed manifolds to all topological manifolds.
* `SharedLemmasB.existsUnique_finitaryFrOp_forget`: the forgetful map from the framed manifolds with a
  finite good cover to the topological ones.
* `SharedLemmasB.vertex_cubes_mem_finitaryFrOp`: the disjoint unions of cubes are among them.
-/

open CategoryTheory Simplicial Opposite Topology InfinityCat FactorizationHomology FurtherTheory
open MonoidalCategory HigherBord Set Metric

noncomputable section

namespace SharedLemmasB

variable {n : ℕ}

/-- Extension by zero is determined by the coordinates that it keeps. -/
theorem toInf_coordinates {r : ℕ} (p : (Fin r → ℝ) × (Fin n → ℝ)) :
    ((fun i : Fin r => (toInf r n p).1 i, (toInf r n p).2) : (Fin r → ℝ) × (Fin n → ℝ)) = p :=
  Prod.ext (funext fun i => by simp [toInf, extendZero]) rfl

/-- Every ball in Euclidean space is the image of an open embedding of the whole space. -/
theorem exists_isOpenEmbedding_range_eq_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsOpenEmbedding β ∧ range β = ball c r := by
  let β := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin n)) c r
  have h : β.source = univ := OpenPartialHomeomorph.univBall_source c r
  refine ⟨β, β.isOpenEmbedding h, ?_⟩
  rw [← image_univ, ← h, β.image_source_eq_target, OpenPartialHomeomorph.univBall_target c hr]

/-- Every point of a framed manifold lies in an open subset homeomorphic to Euclidean space. -/
theorem exists_isOpenEmbedding_support (M : FramedManifold n) (x : M.support) :
    ∃ g : EuclideanSpace ℝ (Fin n) → M.support, IsOpenEmbedding g ∧ x ∈ range g := by
  obtain ⟨r, S, hS, hM⟩ := M.exists_support_eq_image
  obtain ⟨p, hp, hpx⟩ : x.1 ∈ toInf r n '' S := hM ▸ x.2
  obtain ⟨C⟩ := hS.exists_graphChart hp
  obtain ⟨β, hβ, hβr⟩ := exists_isOpenEmbedding_range_eq_ball (0 : EuclideanSpace ℝ (Fin n))
    C.radius_pos
  have hβm : ∀ v, β v ∈ ball 0 C.radius := fun v => hβr ▸ mem_range_self v
  let t : M.support → (Fin r → ℝ) × (Fin n → ℝ) := fun y => (fun i => y.1.1 i, y.1.2)
  have ht : Continuous t := by fun_prop
  let g : EuclideanSpace ℝ (Fin n) → M.support := fun v =>
    ⟨toInf r n (C.param (β v)), hM ▸ ⟨_, (C.param_mem (hβm v)).1, rfl⟩⟩
  have htg : ∀ v, t (g v) = C.param (β v) := fun v => toInf_coordinates _
  have hg : Continuous g := ((continuous_toInf r n).comp
    (C.contDiff_param.continuous.comp hβ.continuous)).subtype_mk _
  have he : IsEmbedding g := by
    refine .of_comp hg (g := fun y => C.proj (t y - p)) (by fun_prop) ?_
    convert hβ.isEmbedding using 1
    exact funext fun v => (congrArg (fun z => C.proj (z - p)) (htg v)).trans (C.proj_param _)
  have hmem : ∀ y : M.support, y ∈ range g ↔ t y ∈ C.nhd := by
    intro y
    obtain ⟨q, hq, hqy⟩ : y.1 ∈ toInf r n '' S := hM ▸ y.2
    have hty : t y = q := by
      rw [← toInf_coordinates q, hqy]
    constructor
    · rintro ⟨v, rfl⟩
      rw [htg]
      exact (C.param_mem (hβm v)).2
    · intro h
      rw [hty] at h
      obtain ⟨h₁, h₂⟩ := C.param_proj hq h
      obtain ⟨v, hv⟩ : C.proj (q - p) ∈ range β := hβr ▸ h₁
      refine ⟨v, Subtype.ext ?_⟩
      change toInf r n (C.param (β v)) = y.1
      rw [hv, h₂, hqy]
  refine ⟨g, ⟨he, ?_⟩, (hmem x).2 ?_⟩
  · rw [show range g = t ⁻¹' C.nhd from Set.ext hmem]
    exact C.isOpen_nhd.preimage ht
  · have : t x = p := by
      rw [← toInf_coordinates p, hpx]
    rw [this]
    exact C.mem_nhd

/-- Every point of a disjoint union of open cubes lies in an open subset homeomorphic to Euclidean
space. -/
theorem exists_isOpenEmbedding_cubes {k : ℕ} (x : Fin k × Cube n) :
    ∃ g : EuclideanSpace ℝ (Fin n) → Fin k × Cube n, IsOpenEmbedding g ∧ x ∈ range g := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((RectMap.isOpen_cube n).preimage e.continuous)
    (e.symm x.2) (by simp [x.2.2])
  obtain ⟨β, hβ, hβr⟩ := exists_isOpenEmbedding_range_eq_ball (e.symm x.2) hr
  let g : EuclideanSpace ℝ (Fin n) → Cube n := fun v => ⟨e (β v), hball (hβr ▸ mem_range_self v)⟩
  have hg : IsOpenEmbedding g := .of_comp g (RectMap.isOpen_cube n).isOpenEmbedding_subtypeVal
    (e.isOpenEmbedding.comp hβ)
  have hc : IsOpenEmbedding fun y : Cube n => (x.1, y) := ⟨isEmbedding_prodMkRight x.1, by
    have : range (fun y : Cube n => (x.1, y)) = Prod.fst ⁻¹' {x.1} := by
      ext ⟨c, y⟩
      simp [eq_comm]
    exact this ▸ (isOpen_discrete _).preimage continuous_fst⟩
  obtain ⟨v, hv⟩ : e.symm x.2 ∈ range β := hβr ▸ mem_ball_self hr
  exact ⟨_, hc.comp hg, v, Prod.ext rfl (Subtype.ext ((congrArg e hv).trans
    (e.apply_symm_apply _)))⟩

/-- The space of points of a piece is a topological manifold. -/
theorem mem_allManifolds_pts (P : Piece n) : (GluedHomology.allManifolds.{0} n).Mem P.pts :=
  match P with
  | Sum.inl _ => ⟨inferInstance, exists_isOpenEmbedding_cubes⟩
  | Sum.inr M => ⟨inferInstance, exists_isOpenEmbedding_support M⟩

namespace FrForget

/-- The topological manifold under a piece. -/
def space (P : Piece n) : GluedHomology.Mfld (GluedHomology.allManifolds.{0} n) :=
  ⟨TopCat.of P.pts, mem_allManifolds_pts P⟩

/-- The topological embedding under a framed embedding. -/
def embedding {P Q : Piece n} (e : Emb1 P Q) : space P ⟶ space Q :=
  ⟨e.map, e.isOpenEmbedding_map.isEmbedding⟩

/-- The topological embedding depends continuously on the framed embedding. -/
theorem continuous_embedding (P Q : Piece n) :
    Continuous (embedding : Emb1 P Q → (space P ⟶ space Q)) :=
  GluedHomology.Mfld.continuous_iff.2 (Emb1.continuous_map P Q)

/-- The family of the topological manifolds under the members of a family of pieces. -/
def family (X : FrFam.{1} n) : GluedHomology.MfldOp.Fam (GluedHomology.allManifolds.{0} n) :=
  ⟨X.card, fun i => space (X.piece i)⟩

variable {X Y Z : FrFam.{1} n}

/-- What a morphism of families of pieces does with a member, on the topological manifold under
it. -/
def component {i : Fin X.card} (s : FrFam.Slot (X.piece i) Y) :
    OperadicNerve.Fam.Component (family X) (family Y) i :=
  Sum.map id (Sigma.map id fun _ => embedding) s

/-- A member that is embedded on the level of topological manifolds is embedded as a piece. -/
theorem component_eq_inr {i : Fin X.card} {s : FrFam.Slot (X.piece i) Y} {j : Fin Y.card}
    {g : space (X.piece i) ⟶ space (Y.piece j)} (h : component s = Sum.inr ⟨j, g⟩) :
    ∃ e, s = Sum.inr ⟨j, e⟩ ∧ embedding e = g := by
  rcases s with u | ⟨j', e⟩
  · exact absurd h nofun
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨e, rfl, eq_of_heq h'⟩

/-- The morphism of families of topological manifolds under a morphism of families of pieces. -/
def hom (f : X ⟶ Y) : family X ⟶ family Y :=
  ⟨fun i => component (f.1 i), fun _ _ g _ => g.2.injective, fun i i' j g g' hii h h' => by
    obtain ⟨e, he, rfl⟩ := component_eq_inr h
    obtain ⟨e', he', rfl⟩ := component_eq_inr h'
    exact f.2 i i' j e e' hii he he'⟩

/-- The morphism of families of topological manifolds depends continuously on the morphism of
families of pieces. -/
theorem continuous_hom : Continuous (hom : (X ⟶ Y) → (family X ⟶ family Y)) := by
  have h (i : Fin X.card) : Continuous (component : FrFam.Slot (X.piece i) Y → _) :=
    continuous_id.sumMap (Continuous.sigma_map fun j => continuous_embedding _ (Y.piece j))
  exact Continuous.subtype_mk (continuous_pi fun i =>
    (h i).comp ((continuous_apply i).comp continuous_subtype_val)) _

variable (n) in
/-- The functor from families of pieces to families of topological manifolds that forgets the
framings and the smooth structures. -/
def functor : FrFam.{1} n ⥤ GluedHomology.MfldOp.Fam (GluedHomology.allManifolds.{0} n) where
  obj := family
  map := hom
  map_id _ := rfl
  map_comp {X Y Z} f g := Subtype.ext <| funext fun i => by
    change component (FrFam.Slot.comp g.1 (f.1 i)) =
      OperadicNerve.Fam.compComponent (component (f.1 i)) fun j => component (g.1 j)
    rcases f.1 i with u | ⟨j, e⟩
    · rfl
    · change component (Sum.map _ _ (g.1 j)) = Sum.map _ _ (component (g.1 j))
      rcases g.1 j with u | ⟨m, e'⟩ <;> rfl

variable (n) in
/-- The simplicial functor that forgets the framings and the smooth structures. -/
def enriched : EnrichedFunctor SSet.{0} (FrFam.{1} n)
    (GluedHomology.MfldOp.Fam (GluedHomology.allManifolds.{0} n)) where
  obj := family
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_hom⟩)
  map_id X := by
    change (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_hom⟩) =
        Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat (family X))
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  map_comp X Y Z := by
    change (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_hom⟩) =
      (TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_hom⟩) ⊗ₘ
          TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_hom⟩)) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map
          (eComp TopCat (family X) (family Y) (family Z))
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2
    ext p
    exact (functor n).map_comp p.1 p.2

/-- The functor underlying the simplicial functor is that of the categories of families. -/
theorem underlying_enriched : CoherentNerve.underlying (enriched n) = functor n := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  rw [CoherentNerve.underlying_map, FrFam.homEquiv'_eq]
  exact OperadicNerve.Fam.homEquiv'_symm_eq _

end FrForget

variable (n) in
/-- The map from the ∞-operad of framed manifolds to that of topological manifolds which forgets
the framings and the smooth structures. -/
def frForget : FrOp.{1} n ⟶ GluedHomology.MfldOp (GluedHomology.allManifolds.{0} n) :=
  CoherentNerve.mapOfEnriched (FrForget.enriched n)

/-- The map that forgets the framings lies over the nerve of pointed finite sets. -/
theorem frForget_comp_proj : frForget n ≫ GluedHomology.MfldOp.proj _ = FrOp.proj n := by
  ext d S
  refine GluedHomology.toNerveApp_comp_enriched (FrForget.enriched n)
    (FrFam.isConstantOnEdges_indexFunctor n)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) ?_ d.unop.len S
  rw [FrForget.underlying_enriched]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (funext fun i => ?_)
  change Sum.elim _ _ (FrForget.component (f.1 i)) = FrFam.Slot.index (f.1 i)
  rcases f.1 i with u | ⟨j, e⟩ <;> rfl

variable (n) in
/-- The ∞-operad of the framed manifolds that have a finite good cover. -/
def finitaryFrOp : (FrOp.{1} n).Subcomplex :=
  InfinityCat.fullSubcomplex (FrOp n)
    {v | ∀ i, IsFinitaryManifold n ((FrOp.family v).piece i).pts}

/-- **The forgetful map from framed manifolds to topological manifolds.**  There is exactly one map
`φ` from the ∞-operad of the framed manifolds with a finite good cover to that of the topological
manifolds with a finite good cover that forgets the framings and the smooth structures.  It lies
over the nerve of pointed finite sets, and a family of framed manifolds goes to the family of their
spaces of points. -/
theorem existsUnique_finitaryFrOp_forget (n : ℕ) :
    ∃! φ : (finitaryFrOp n : SSet.{1}) ⟶ MfldOp.{0} n,
      φ ≫ MfldOp.proj n = (finitaryFrOp n).ι ≫ FrOp.proj n ∧
        (∀ v, MfldOp.family (φ.app _ v) = ⟨(FrOp.family v.1).card, fun i =>
          ⟨TopCat.of ((FrOp.family v.1).piece i).pts, (vertex_mem_fullSubcomplex_iff _).1 v.2 i⟩⟩) ∧
        φ ≫ GluedHomology.goodCoverIncl GluedHomology.allManifolds_of_isFinitaryManifold =
          (finitaryFrOp n).ι ≫ frForget n := by
  let ψ := GluedHomology.goodCoverIncl (n := n) GluedHomology.allManifolds_of_isFinitaryManifold
  have hle : SSet.Subcomplex.range ((finitaryFrOp n).ι ≫ frForget n) ≤ SSet.Subcomplex.range ψ := by
    rintro d _ ⟨x, rfl⟩
    exact GluedHomology.mem_range_goodCoverIncl _ _ fun v => x.2 v
  let φ : (finitaryFrOp n : SSet.{1}) ⟶ MfldOp.{0} n :=
    SSet.Subcomplex.lift _ hle ≫ inv (SSet.Subcomplex.toRange ψ)
  have hφ : φ ≫ ψ = (finitaryFrOp n).ι ≫ frForget n := by
    have e : inv (SSet.Subcomplex.toRange ψ) ≫ ψ = (SSet.Subcomplex.range ψ).ι :=
      (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι ψ).symm
    rw [Category.assoc, e, SSet.Subcomplex.lift_ι]
  refine ⟨φ, ⟨?_, fun v => ?_, hφ⟩, fun φ' h => (cancel_mono ψ).1 (h.2.2.trans hφ.symm)⟩
  · rw [← GluedHomology.goodCoverIncl_comp_proj GluedHomology.allManifolds_of_isFinitaryManifold,
      ← Category.assoc, hφ, Category.assoc, frForget_comp_proj]
  · refine GluedHomology.MfldOp.Fam.ofGoodCoverObj_injective
      GluedHomology.allManifolds_of_isFinitaryManifold ?_
    exact congrArg OperadicNerve.family (congrArg (fun f => f.app (op ⦋0⦌) v) hφ)

/-- The open cube is homeomorphic to Euclidean space. -/
def cubeHomeomorph (n : ℕ) : Cube n ≃ₜ EuclideanSpace ℝ (Fin n) :=
  ((Homeomorph.setCongr (Set.ext fun x => by
    simp [Cube, pi_norm_lt_iff])).trans (Homeomorph.unitBall (E := Fin n → ℝ)).symm).trans
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm

/-- The families of disjoint unions of cubes belong to the framed manifolds with a finite good
cover. -/
theorem vertex_cubes_mem_finitaryFrOp {l : ℕ} (k : Fin l → ℕ) :
    FrOp.vertex (FrFam.of fun i => (Sum.inl (k i) : Piece n)) ∈ (finitaryFrOp n).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun i =>
    GluedHomology.isFinitaryManifold_of_homeomorph_fin_prod
      ((Homeomorph.refl (Fin (k i))).prodCongr (cubeHomeomorph n))

end SharedLemmasB

end
