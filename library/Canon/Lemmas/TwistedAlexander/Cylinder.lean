/-
Lifted singular simplices of a product with a simply connected space, and the simplicial
homotopy that contracts the simply connected factor.
-/
import Canon.Lemmas.TwistedAlexander.LiftedFunctoriality
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Lifted simplices of a product with a contractible space

Let `W` be a simply connected space and `X` a space with base point `x₀`.  A lifted simplex
`(ω, c)` of `W × X` at `(w₀, x₀)` is determined by the singular simplex of `W` under `ω`
(`LiftedSimplex.fstSimplex`) and by its image in the lifted simplices of `X`
(`LiftedSimplex.sndSimplex`), and every such pair arises (`LiftedSimplex.prodMk`,
`LiftedSimplex.ext_prod`): the universal cover of `W × X` is `W` times that of `X`.

When `W` is contractible, a simplicial homotopy on the singular simplices of `W` from the
identity to the constant map at `w₀` acts on the first coordinate, while the second is
repeated by a degeneracy.  This gives the prism operators `prismOp` on the lifted simplices of
`W × X`, which commute with the deck transformations, and a simplicial homotopy
`liftedSimplicesSndRetractionHomotopy` from the identity to the map induced by the retraction
`sndRetraction w₀ : (w, x) ↦ (w₀, x)`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {W : Type} [TopologicalSpace W] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- In a product `W × X` with `W` simply connected, a path class is determined by its image in
`X`. -/
lemma quotient_eq_of_map_snd_eq [SimplyConnectedSpace W] {a b : W × X}
    (c c' : Path.Homotopic.Quotient a b)
    (h : c.map (ContinuousMap.snd : C(W × X, X)) = c'.map ContinuousMap.snd) : c = c' := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rw [← Path.Homotopic.prod_projLeft_projRight c, ← Path.Homotopic.prod_projLeft_projRight c']
  exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) h

/-- The retraction `(w, x) ↦ (w₀, x)` of `W × X` onto the slice at `w₀`. -/
def sndRetraction (w₀ : W) : C(W × X, W × X) :=
  (ContinuousMap.const (W × X) w₀).prodMk ContinuousMap.snd

/-- The homomorphism from the fundamental group of `W × X` to that of `X` induced by the
projection. -/
abbrev fundamentalGroupSnd (w₀ : W) (x₀ : X) :
    FundamentalGroup (W × X) (w₀, x₀) →* FundamentalGroup X x₀ :=
  FundamentalGroup.map (ContinuousMap.snd : C(W × X, X)) (w₀, x₀)

/-- For `W` simply connected, the retraction `(w, x) ↦ (w₀, x)` induces the identity of the
fundamental group of `W × X` at `(w₀, x₀)`. -/
lemma fundamentalGroup_map_sndRetraction [SimplyConnectedSpace W] (w₀ : W) (x₀ : X)
    (g : FundamentalGroup (W × X) (w₀, x₀)) :
    FundamentalGroup.map (sndRetraction w₀) (w₀, x₀) g = g :=
  quotient_eq_of_map_snd_eq (a := (w₀, x₀)) (b := (w₀, x₀))
    (FundamentalGroup.map (sndRetraction w₀) (w₀, x₀) g) g
    (Path.Homotopic.Quotient.map_comp (p := FundamentalGroup.toPath g)
      (f := sndRetraction w₀) (g := (ContinuousMap.snd : C(W × X, X)))).symm

namespace LiftedSimplex

/-- The image of lifted simplices under a composite is the image of the image. -/
lemma push_push (g : C(Y, Z)) (f : C(X, Y)) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X x₀ n) : push g (push f s) = push (g.comp f) s := by
  obtain ⟨σ, c⟩ := s
  refine congrArg (Sigma.mk _) ?_
  exact (Path.Homotopic.Quotient.map_comp (p := c) (f := f) (g := g)).symm

/-- The singular simplex of `W` under a lifted simplex of `W × X`. -/
def fstSimplex {z₀ : W × X} {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex (W × X) z₀ n) :
    (TopCat.toSSet.obj (TopCat.of W)).obj n :=
  ((TopCat.of W).toSSetObjEquiv n).symm
    ((ContinuousMap.fst : C(W × X, W)).comp ((TopCat.of (W × X)).toSSetObjEquiv n s.1))

/-- The lifted simplex of `X` under a lifted simplex of `W × X`. -/
abbrev sndSimplex {w₀ : W} {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex (W × X) (w₀, x₀) n) : LiftedSimplex X x₀ n :=
  push (ContinuousMap.snd : C(W × X, X)) s

/-- For `W` simply connected, the lifted simplex of `W × X` at `(w₀, x₀)` made of a singular
simplex `τ` of `W` and a lifted simplex `s` of `X`: the path class to its vertex `0` is the
product of the unique path class of `W` and the path class of `s`. -/
def prodMk [SimplyConnectedSpace W] (w₀ : W) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (τ : (TopCat.toSSet.obj (TopCat.of W)).obj n) (s : LiftedSimplex X x₀ n) :
    LiftedSimplex (W × X) (w₀, x₀) n :=
  ⟨((TopCat.of (W × X)).toSSetObjEquiv n).symm
      (((TopCat.of W).toSSetObjEquiv n τ).prodMk ((TopCat.of X).toSSetObjEquiv n s.1)),
    Path.Homotopic.prod (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath w₀ _)) s.2⟩

/-- The singular simplex of `W` under `prodMk w₀ τ s` is `τ`. -/
lemma fstSimplex_prodMk [SimplyConnectedSpace W] (w₀ : W) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (τ : (TopCat.toSSet.obj (TopCat.of W)).obj n) (s : LiftedSimplex X x₀ n) :
    fstSimplex (prodMk w₀ τ s) = τ :=
  ((TopCat.of W).toSSetObjEquiv n).symm_apply_apply τ

/-- The lifted simplex of `X` under `prodMk w₀ τ s` is `s`. -/
lemma sndSimplex_prodMk [SimplyConnectedSpace W] (w₀ : W) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (τ : (TopCat.toSSet.obj (TopCat.of W)).obj n) (s : LiftedSimplex X x₀ n) :
    sndSimplex (prodMk w₀ τ s) = s := by
  obtain ⟨σ, c⟩ := s
  refine ext' (((TopCat.of X).toSSetObjEquiv n).symm_apply_apply σ) ?_
  exact (Path.Homotopic.projRight_prod
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath w₀ _)) c).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl c).symm

/-- For `W` simply connected, a lifted simplex of `W × X` is determined by the singular simplex
of `W` and the lifted simplex of `X` under it. -/
lemma ext_prod [SimplyConnectedSpace W] {w₀ : W} {x₀ : X} {n : SimplexCategoryᵒᵖ}
    {s s' : LiftedSimplex (W × X) (w₀, x₀) n} (h₁ : fstSimplex s = fstSimplex s')
    (h₂ : sndSimplex s = sndSimplex s') : s = s' := by
  obtain ⟨ω, c⟩ := s
  obtain ⟨ω', c'⟩ := s'
  have e₁ := ((TopCat.of W).toSSetObjEquiv n).symm.injective h₁
  have e₂ := ((TopCat.of X).toSSetObjEquiv n).symm.injective (congrArg Sigma.fst h₂)
  obtain rfl : ω = ω' := by
    refine ((TopCat.of (W × X)).toSSetObjEquiv n).injective (ContinuousMap.ext fun v => ?_)
    exact Prod.ext (congrArg (fun l : C(_, W) => l v) e₁) (congrArg (fun l : C(_, X) => l v) e₂)
  refine congrArg (Sigma.mk ω) (quotient_eq_of_map_snd_eq c c' ?_)
  exact sigma_mk_injective
    (β := fun τ : (TopCat.toSSet.obj (TopCat.of X)).obj n => Path.Homotopic.Quotient x₀
      ((TopCat.of X).toSSetObjEquiv n τ (stdSimplex.vertex 0))) h₂

/-- The lifted simplex of `X` under the image of a deck transformation is the image under the
deck transformation of the projected loop class. -/
lemma sndSimplex_smul {w₀ : W} {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (g : FundamentalGroup (W × X) (w₀, x₀)) (s : LiftedSimplex (W × X) (w₀, x₀) n) :
    sndSimplex (g • s) = fundamentalGroupSnd w₀ x₀ g • sndSimplex s :=
  push_smul _ g s

/-- Passing to the lifted simplex of `X` commutes with the simplicial operators. -/
lemma sndSimplex_map {w₀ : W} {x₀ : X} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : LiftedSimplex (W × X) (w₀, x₀) n) : sndSimplex (map θ s) = map θ (sndSimplex s) :=
  push_map _ θ s

/-- Passing to the singular simplex of `W` commutes with the simplicial operators. -/
lemma fstSimplex_map {z₀ : W × X} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : LiftedSimplex (W × X) z₀ n) :
    fstSimplex (map θ s) = (TopCat.toSSet.obj (TopCat.of W)).map θ (fstSimplex s) :=
  rfl

/-- The deck transformations do not change the singular simplex of `W`. -/
lemma fstSimplex_smul {z₀ : W × X} {n : SimplexCategoryᵒᵖ} (g : FundamentalGroup (W × X) z₀)
    (s : LiftedSimplex (W × X) z₀ n) : fstSimplex (g • s) = fstSimplex s :=
  rfl

/-- The retraction `(w, x) ↦ (w₀, x)` makes the singular simplex of `W` constant at `w₀`. -/
lemma fstSimplex_push_sndRetraction (w₀ : W) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex (W × X) (w₀, x₀) n) :
    fstSimplex (push (sndRetraction w₀) s) =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const W w₀))).app n (fstSimplex s) :=
  rfl

/-- The retraction `(w, x) ↦ (w₀, x)` does not change the lifted simplex of `X`. -/
lemma sndSimplex_push_sndRetraction (w₀ : W) {x₀ : X} {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex (W × X) (w₀, x₀) n) :
    sndSimplex (push (sndRetraction w₀) s) = sndSimplex s :=
  push_push _ _ s

end LiftedSimplex

/-- For a contractible space `W` and a point `w₀`, there is a simplicial homotopy on the
singular simplices of `W` from the identity to the constant map at `w₀`. -/
lemma nonempty_homotopy_id_const [ContractibleSpace W] (w₀ : W) :
    Nonempty (SimplicialObject.Homotopy (𝟙 (TopCat.toSSet.obj (TopCat.of W)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const W w₀)))) := by
  obtain ⟨w₁, ⟨F⟩⟩ := id_nullhomotopic W
  have G : TopCat.Homotopy (𝟙 (TopCat.of W)) (TopCat.ofHom (ContinuousMap.const W w₀)) :=
    F.trans (PathConnectedSpace.somePath w₁ w₀).toHomotopyConst
  have H := G.toSSet.toSimplicialObjectHomotopy
  rw [TopCat.toSSet.map_id] at H
  exact ⟨H⟩

section Prism

variable [SimplyConnectedSpace W] (w₀ : W) (x₀ : X)

/-- The identity of the lifted simplices of `W × X`, as a map along the homomorphism of
fundamental groups induced by `(w, x) ↦ (w₀, x)`, which is the identity. -/
def liftedSimplicesSndRetractionId :
    liftedSimplicesAction (W × X) (w₀, x₀) ⟶
      liftedSimplicesAction (W × X) (sndRetraction w₀ (w₀, x₀)) ⋙
        Action.res (Type u) (FundamentalGroup.map (sndRetraction w₀) (w₀, x₀)) where
  app n := ⟨↾(fun s : LiftedSimplex (W × X) (w₀, x₀) n => s), fun g =>
    ConcreteCategory.hom_ext _ _ fun s : LiftedSimplex (W × X) (w₀, x₀) n =>
      (congrArg (fun h : FundamentalGroup (W × X) (w₀, x₀) => h • s)
        (fundamentalGroup_map_sndRetraction w₀ x₀ g)).symm⟩
  naturality _ _ _ := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The map `liftedSimplicesSndRetractionId` on simplices is the identity. -/
lemma appRes_liftedSimplicesSndRetractionId {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex (W × X) (w₀, x₀) n) :
    Rep.appRes _ (liftedSimplicesSndRetractionId w₀ x₀) n s = s :=
  rfl

variable (Hs : SimplicialObject.Homotopy (𝟙 (TopCat.toSSet.obj (TopCat.of W)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const W w₀))))

/-- The prism operators on the lifted simplices of `W × X`, for a simplicial homotopy `Hs` on
the singular simplices of `W` from the identity to the constant map at `w₀`: the `i`-th
operator applies the `i`-th operator of `Hs` to the singular simplex of `W` and the `i`-th
degeneracy to the lifted simplex of `X`. -/
def prismOp {n : ℕ} (i : Fin (n + 1)) (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌) :=
  LiftedSimplex.prodMk w₀ (Hs.h i (LiftedSimplex.fstSimplex s))
    (LiftedSimplex.map (SimplexCategory.σ i).op (LiftedSimplex.sndSimplex s))

/-- The singular simplex of `W` under `prismOp i s`. -/
lemma fstSimplex_prismOp {n : ℕ} (i : Fin (n + 1))
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.fstSimplex (prismOp w₀ x₀ Hs i s) = Hs.h i (LiftedSimplex.fstSimplex s) :=
  LiftedSimplex.fstSimplex_prodMk _ _ _

/-- The lifted simplex of `X` under `prismOp i s`. -/
lemma sndSimplex_prismOp {n : ℕ} (i : Fin (n + 1))
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.sndSimplex (prismOp w₀ x₀ Hs i s) =
      LiftedSimplex.map (SimplexCategory.σ i).op (LiftedSimplex.sndSimplex s) :=
  LiftedSimplex.sndSimplex_prodMk _ _ _

/-- The prism operators commute with the deck transformations. -/
lemma prismOp_smul {n : ℕ} (i : Fin (n + 1)) (g : FundamentalGroup (W × X) (w₀, x₀))
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    prismOp w₀ x₀ Hs i (g • s) = g • prismOp w₀ x₀ Hs i s := by
  refine LiftedSimplex.ext_prod ?_ ?_
  · rw [LiftedSimplex.fstSimplex_smul, fstSimplex_prismOp, fstSimplex_prismOp,
      LiftedSimplex.fstSimplex_smul]
  · rw [LiftedSimplex.sndSimplex_smul, sndSimplex_prismOp, sndSimplex_prismOp,
      LiftedSimplex.sndSimplex_smul, LiftedSimplex.map_smul]

/-- The singular simplex of `W` under a simplicial operator applied to `prismOp i s`. -/
lemma fstSimplex_map_prismOp {n : ℕ} {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m)
    (i : Fin (n + 1)) (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.fstSimplex (LiftedSimplex.map θ (prismOp w₀ x₀ Hs i s)) =
      (TopCat.toSSet.obj (TopCat.of W)).map θ (Hs.h i (LiftedSimplex.fstSimplex s)) := by
  rw [LiftedSimplex.fstSimplex_map, fstSimplex_prismOp]

/-- The lifted simplex of `X` under a simplicial operator applied to `prismOp i s`. -/
lemma sndSimplex_map_prismOp {n : ℕ} {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m)
    (i : Fin (n + 1)) (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.sndSimplex (LiftedSimplex.map θ (prismOp w₀ x₀ Hs i s)) =
      LiftedSimplex.map θ (LiftedSimplex.map (SimplexCategory.σ i).op
        (LiftedSimplex.sndSimplex s)) := by
  rw [LiftedSimplex.sndSimplex_map, sndSimplex_prismOp]

/-- The singular simplex of `W` under `prismOp i` applied to the image of a simplicial
operator. -/
lemma fstSimplex_prismOp_map {n : ℕ} {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋n⦌)
    (i : Fin (n + 1)) (s : LiftedSimplex (W × X) (w₀, x₀) m) :
    LiftedSimplex.fstSimplex (prismOp w₀ x₀ Hs i (LiftedSimplex.map θ s)) =
      Hs.h i ((TopCat.toSSet.obj (TopCat.of W)).map θ (LiftedSimplex.fstSimplex s)) := by
  rw [fstSimplex_prismOp, LiftedSimplex.fstSimplex_map]

/-- The lifted simplex of `X` under `prismOp i` applied to the image of a simplicial
operator. -/
lemma sndSimplex_prismOp_map {n : ℕ} {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋n⦌)
    (i : Fin (n + 1)) (s : LiftedSimplex (W × X) (w₀, x₀) m) :
    LiftedSimplex.sndSimplex (prismOp w₀ x₀ Hs i (LiftedSimplex.map θ s)) =
      LiftedSimplex.map (SimplexCategory.σ i).op (LiftedSimplex.map θ
        (LiftedSimplex.sndSimplex s)) := by
  rw [sndSimplex_prismOp, LiftedSimplex.sndSimplex_map]

/-- The face `0` of the prism operator `0` is the retraction `(w, x) ↦ (w₀, x)`. -/
lemma map_δ_zero_prismOp_zero {n : ℕ} (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.map (SimplexCategory.δ 0).op (prismOp w₀ x₀ Hs 0 s) =
      LiftedSimplex.push (sndRetraction w₀) s :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      (congr($(Hs.h_zero_comp_δ_zero n) (LiftedSimplex.fstSimplex s))))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_zero_comp_δ_zero n))
          (LiftedSimplex.sndSimplex s))).trans
        (LiftedSimplex.sndSimplex_push_sndRetraction w₀ s).symm))

/-- The last face of the last prism operator is the identity. -/
lemma map_δ_last_prismOp_last {n : ℕ} (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).op
      (prismOp w₀ x₀ Hs (Fin.last n) s) = s :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      (congr($(Hs.h_last_comp_δ_last n) (LiftedSimplex.fstSimplex s))))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      (congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_last_comp_δ_last n))
          (LiftedSimplex.sndSimplex s))))

/-- The faces `i ≤ j` of the prism operator `j + 1`. -/
lemma map_δ_castSucc_prismOp_succ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i ≤ j.castSucc) (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌)) :
    LiftedSimplex.map (SimplexCategory.δ i.castSucc).op (prismOp w₀ x₀ Hs j.succ s) =
      prismOp w₀ x₀ Hs j (LiftedSimplex.map (SimplexCategory.δ i).op s) :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(Hs.h_succ_comp_δ_castSucc_of_lt i j hij) (LiftedSimplex.fstSimplex s))).trans
        (fstSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_succ_comp_δ_castSucc_of_lt i j hij))
          (LiftedSimplex.sndSimplex s))).trans
        (sndSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))

/-- The face `j + 1` of the prism operators `j + 1` and `j` is the same. -/
lemma map_δ_castSucc_succ_prismOp_succ {n : ℕ} (j : Fin (n + 1))
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌)) :
    LiftedSimplex.map (SimplexCategory.δ j.castSucc.succ).op (prismOp w₀ x₀ Hs j.succ s) =
      LiftedSimplex.map (SimplexCategory.δ j.castSucc.succ).op
        (prismOp w₀ x₀ Hs j.castSucc s) :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(Hs.h_succ_comp_δ_castSucc_succ j) (LiftedSimplex.fstSimplex s))).trans
        (fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).symm))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_succ_comp_δ_castSucc_succ j))
          (LiftedSimplex.sndSimplex s))).trans
        (sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).symm))

/-- The faces `i + 1 > j + 1` of the prism operator `j`. -/
lemma map_δ_succ_prismOp_castSucc {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hji : j.castSucc < i) (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌)) :
    LiftedSimplex.map (SimplexCategory.δ i.succ).op (prismOp w₀ x₀ Hs j.castSucc s) =
      prismOp w₀ x₀ Hs j (LiftedSimplex.map (SimplexCategory.δ i).op s) :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(Hs.h_castSucc_comp_δ_succ_of_lt i j hji) (LiftedSimplex.fstSimplex s))).trans
        (fstSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_castSucc_comp_δ_succ_of_lt i j hji))
          (LiftedSimplex.sndSimplex s))).trans
        (sndSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))

/-- The degeneracies `i ≤ j` of the prism operator `j`. -/
lemma map_σ_castSucc_prismOp {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j)
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.map (SimplexCategory.σ i.castSucc).op (prismOp w₀ x₀ Hs j s) =
      prismOp w₀ x₀ Hs j.succ (LiftedSimplex.map (SimplexCategory.σ i).op s) :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(Hs.h_comp_σ_castSucc_of_le i j hij) (LiftedSimplex.fstSimplex s))).trans
        (fstSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_comp_σ_castSucc_of_le i j hij))
          (LiftedSimplex.sndSimplex s))).trans
        (sndSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))

/-- The degeneracies `i + 1 > j` of the prism operator `j`. -/
lemma map_σ_succ_prismOp {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i)
    (s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌)) :
    LiftedSimplex.map (SimplexCategory.σ i.succ).op (prismOp w₀ x₀ Hs j s) =
      prismOp w₀ x₀ Hs j.castSucc (LiftedSimplex.map (SimplexCategory.σ i).op s) :=
  LiftedSimplex.ext_prod
    ((fstSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(Hs.h_comp_σ_succ_of_lt i j hji) (LiftedSimplex.fstSimplex s))).trans
        (fstSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))
    ((sndSimplex_map_prismOp w₀ x₀ Hs _ _ s).trans
      ((congr($(congrArg Action.Hom.hom ((SimplicialObject.Homotopy.refl
          (𝟙 (liftedSimplicesAction X x₀))).h_comp_σ_succ_of_lt i j hji))
          (LiftedSimplex.sndSimplex s))).trans
        (sndSimplex_prismOp_map w₀ x₀ Hs _ _ s).symm))

/-- The prism operators as maps along the homomorphism of fundamental groups induced by
`(w, x) ↦ (w₀, x)`. -/
def prismHom {n : ℕ} (i : Fin (n + 1)) :
    (liftedSimplicesAction (W × X) (w₀, x₀)) _⦋n⦌ ⟶
      (liftedSimplicesAction (W × X) (sndRetraction w₀ (w₀, x₀)) ⋙
        Action.res (Type u) (FundamentalGroup.map (sndRetraction w₀) (w₀, x₀))) _⦋n + 1⦌ :=
  ⟨↾(prismOp w₀ x₀ Hs i), fun g =>
    ConcreteCategory.hom_ext _ _ fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌) =>
      (prismOp_smul w₀ x₀ Hs i g s).trans
        (congrArg (fun h : FundamentalGroup (W × X) (w₀, x₀) => h • prismOp w₀ x₀ Hs i s)
          (fundamentalGroup_map_sndRetraction w₀ x₀ g)).symm⟩

/-- **The simplicial homotopy of a product with a contractible space.**  On the lifted simplices
of `W × X`, the prism operators are a simplicial homotopy from the identity to the map induced
by the retraction `(w, x) ↦ (w₀, x)`, made of maps that commute with the deck
transformations. -/
def liftedSimplicesSndRetractionHomotopy :
    SimplicialObject.Homotopy (liftedSimplicesSndRetractionId w₀ x₀)
      (liftedSimplicesPush (sndRetraction w₀) (w₀, x₀)) where
  h i := prismHom w₀ x₀ Hs i
  h_zero_comp_δ_zero n := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌) => map_δ_zero_prismOp_zero w₀ x₀ Hs s)
  h_last_comp_δ_last n := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌) => map_δ_last_prismOp_last w₀ x₀ Hs s)
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌) =>
      map_δ_castSucc_prismOp_succ w₀ x₀ Hs i j hij s)
  h_succ_comp_δ_castSucc_succ {n} j := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌) =>
      map_δ_castSucc_succ_prismOp_succ w₀ x₀ Hs j s)
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n + 1⦌) =>
      map_δ_succ_prismOp_castSucc w₀ x₀ Hs i j hji s)
  h_comp_σ_castSucc_of_le {n} i j hij := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌) => map_σ_castSucc_prismOp w₀ x₀ Hs i j hij s)
  h_comp_σ_succ_of_lt {n} i j hji := Action.Hom.ext (ConcreteCategory.hom_ext _ _
    fun s : LiftedSimplex (W × X) (w₀, x₀) (op ⦋n⦌) => map_σ_succ_prismOp w₀ x₀ Hs i j hji s)

end Prism

end AlgebraicTopology
