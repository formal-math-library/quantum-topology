import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Cube
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.RelativeExtension
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Maps out of chains of paths to a last vertex

The maps from the chains of paths into a simplicial set form a simplicial set, into which the
given one maps by composing with the last vertices. For a Kan complex this is a Kan complex and
the map is a weak equivalence: this is the comparison of a space of maps of a simplicial category
with the corresponding space of the coherent nerve.

## Main definitions

* `Canon.coherentNerve.cubeSpace`
* `Canon.coherentNerve.cubeUnit`

## Main results

* `Canon.coherentNerve.kanComplex_cubeSpace`
* `Canon.coherentNerve.isWeakEquivalence_cubeUnit`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed

universe u

namespace Canon.coherentNerve

variable {M M' : SSet.{u}}

/-- The maps from the chains of paths into a simplicial set. -/
def cubeSpace (M : SSet.{u}) : SSet.{u} :=
  cube.op ⋙ yoneda.obj M

/-- The map of cube spaces given by a map. -/
def cubeSpaceMap (f : M ⟶ M') : cubeSpace M ⟶ cubeSpace M' :=
  Functor.whiskerLeft cube.op (yoneda.map f)

/-- A simplex read on the last vertices of chains. -/
def cubeUnit (M : SSet.{u}) : M ⟶ cubeSpace M where
  app n := ↾fun τ ↦ lastVertex.app n.unop ≫ SSet.yonedaEquiv.symm τ
  naturality n n' g := ConcreteCategory.hom_ext _ _ fun τ ↦ by
    show lastVertex.app n'.unop ≫ SSet.yonedaEquiv.symm (M.map g τ) =
      cube.map g.unop ≫ lastVertex.app n.unop ≫ SSet.yonedaEquiv.symm τ
    rw [lastVertex.naturality_assoc]
    refine congrArg _ (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rfl

/-- Reading simplices on last vertices is natural. -/
theorem cubeUnit_naturality (f : M ⟶ M') :
    cubeUnit M ≫ cubeSpaceMap f = f ≫ cubeUnit M' :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun τ ↦
    show (lastVertex.app n.unop ≫ SSet.yonedaEquiv.symm τ) ≫ f =
      lastVertex.app n.unop ≫ SSet.yonedaEquiv.symm (f.app n τ) by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- A map of a standard simplex into a cube space as a map of chains. -/
def ofSimplex {n : SimplexCategory} (f : SSet.stdSimplex.obj n ⟶ cubeSpace M) :
    cube.obj n ⟶ M :=
  SSet.yonedaEquiv f

theorem ofSimplex_comp {n m : SimplexCategory} (φ : m ⟶ n)
    (f : SSet.stdSimplex.obj n ⟶ cubeSpace M) :
    ofSimplex (SSet.stdSimplex.map φ ≫ f) = cube.map φ ≫ ofSimplex f := by
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  rw [SSet.yonedaEquiv_map]
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv f) φ)
  rw [Equiv.symm_apply_apply]

theorem ofSimplex_injective {n : SimplexCategory} :
    Function.Injective (ofSimplex : (SSet.stdSimplex.obj n ⟶ cubeSpace M) → _) :=
  SSet.yonedaEquiv.injective

section Chain

variable {n n' : SimplexCategory} {l : SimplexCategoryᵒᵖ}

theorem Chain.image_injective {f : n ⟶ n'} (hf : Function.Injective f.toOrderHom) :
    Function.Injective fun T : Chain.{u} n l ↦ T.image f :=
  fun _ _ h ↦ Chain.ext (funext fun k ↦
    Finset.image_injective hf (congrFun (congrArg Chain.set h) k))

/-- A chain avoiding a vertex comes from the opposite face. -/
theorem Chain.exists_image_δ_eq {d : ℕ} (T : Chain.{u} ⦋d + 1⦌ l) {j : Fin (d + 2)}
    (h : ∀ k, j ∉ T.set k) : ∃ U : Chain.{u} ⦋d⦌ l, U.image (SimplexCategory.δ j) = T := by
  have hj : ∀ k, (Finset.univ.filter fun a ↦ j.succAbove a ∈ T.set k).image j.succAbove =
      T.set k := fun k ↦ by
    refine Finset.ext fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (Finset.mem_filter.1 ha).2
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun e ↦ h k (e ▸ hb) : b ≠ j)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
  refine ⟨{ set := fun k ↦ Finset.univ.filter fun a ↦ j.succAbove a ∈ T.set k
            monotone := fun i k hik a ha ↦ Finset.mem_filter.2
              ⟨Finset.mem_univ _, T.monotone hik (Finset.mem_filter.1 ha).2⟩
            card_zero := ?_
            le_of_mem := fun k a ha b hb ↦ (Fin.strictMono_succAbove j).le_iff_le.1
              (T.le_of_mem k _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2) },
    Chain.ext (funext hj)⟩
  have := congrArg Finset.card (hj 0)
  rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective] at this
  exact this.trans T.card_zero

theorem Chain.notMem_image_δ {d : ℕ} (U : Chain.{u} ⦋d⦌ l) (j : Fin (d + 2))
    (k : Fin (l.unop.len + 1)) : j ∉ (U.image (SimplexCategory.δ j)).set k := fun h ↦ by
  obtain ⟨a, _, e⟩ := Finset.mem_image.1 h
  exact Fin.succAbove_ne j a e

end Chain

/-- The faces opposite to the vertices in a set. -/
noncomputable def facets {d : ℕ} (s : Finset (Fin (d + 1))) : List (Finset (Fin (d + 1))) :=
  s.toList.map fun j ↦ Finset.univ.erase j

theorem mem_cubeOn_facets {d : ℕ} {s : Finset (Fin (d + 1))} {l : SimplexCategoryᵒᵖ}
    {T : Chain.{u} ⦋d⦌ l} :
    T ∈ (cubeOn (n := ⦋d⦌) (facets s)).obj l ↔ ∃ j ∈ s, ∀ k, j ∉ T.set k := by
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hF
    exact ⟨j, Finset.mem_toList.1 hj, fun k hk ↦ (Finset.mem_erase.1 (h k hk)).1 rfl⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩,
      fun k b hb ↦ Finset.mem_erase.2 ⟨fun e ↦ h k (e ▸ hb), Finset.mem_univ b⟩⟩

theorem mem_simplexOn_facets {d : ℕ} {s : Finset (Fin (d + 1))} {l : SimplexCategoryᵒᵖ}
    {x : (Δ[d] : SSet.{u}).obj l} :
    x ∈ (simplexOn (n := ⦋d⦌) (facets s)).obj l ↔
      ∃ j ∈ s, ∀ k, SSet.stdSimplex.asOrderHom x k ≠ j := by
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hF
    exact ⟨j, Finset.mem_toList.1 hj, fun k hk ↦ (Finset.mem_erase.1 (h k)).1 hk⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩,
      fun k ↦ Finset.mem_erase.2 ⟨h k, Finset.mem_univ _⟩⟩

/-- The inclusion of everything is a weak equivalence. -/
theorem isWeakEquivalence_subcomplex_ι {X : SSet.{u}} {S : X.Subcomplex}
    (hS : ∀ l (x : X.obj l), x ∈ S.obj l) : IsWeakEquivalence S.ι :=
  .of_isHomotopic (g := SSet.Subcomplex.lift (𝟙 X) (fun l x _ ↦ hS l x)) (.of_eq rfl) (.of_eq rfl)

/-- The last vertices of the chains of a simplex are a weak equivalence. -/
theorem isWeakEquivalence_lastVertex_app (n : SimplexCategory) :
    IsWeakEquivalence (lastVertex.{u}.app n) := by
  have h := (isWeakEquivalence_lastVertexOn.{u} (n := n) [Finset.univ]).comp
    (isWeakEquivalence_subcomplex_ι (S := simplexOn [Finset.univ]) fun _ _ ↦
      ⟨_, List.mem_singleton_self _, fun _ ↦ Finset.mem_univ _⟩)
  exact (IsWeakEquivalence.comp_iff_right (isWeakEquivalence_subcomplex_ι
    (S := cubeOn.{u} (n := n) [Finset.univ]) fun _ _ ↦
      ⟨_, List.mem_singleton_self _, fun _ ↦ Finset.subset_univ _⟩)).1 h

/-- Maps on the faces agreeing where they overlap glue on the chains of these faces. -/
theorem exists_glue {d : ℕ} {s : Finset (Fin (d + 2))}
    (g : ∀ j ∈ s, cube.obj ⦋d⦌ ⟶ M)
    (hg : ∀ j hj k hk l (U V : Chain.{u} ⦋d⦌ l),
      U.image (SimplexCategory.δ j) = V.image (SimplexCategory.δ k) →
        (g j hj).app l U = (g k hk).app l V) :
    ∃ σ : (cubeOn (n := ⦋d + 1⦌) (facets s) : SSet.{u}) ⟶ M,
      ∀ j hj l (U : Chain.{u} ⦋d⦌ l) hU,
        σ.app l ⟨U.image (SimplexCategory.δ j), hU⟩ = (g j hj).app l U := by
  have key : ∀ l (T : (cubeOn (n := ⦋d + 1⦌) (facets s) : SSet.{u}).obj l),
      ∃ m : M.obj l, ∀ j hj (U : Chain.{u} ⦋d⦌ l),
        U.image (SimplexCategory.δ j) = T.1 → (g j hj).app l U = m := fun l T ↦ by
    obtain ⟨j, hj, h⟩ := mem_cubeOn_facets.1 T.2
    obtain ⟨U, hU⟩ := T.1.exists_image_δ_eq h
    exact ⟨(g j hj).app l U, fun k hk V hV ↦ hg k hk j hj l V U (hV.trans hU.symm)⟩
  choose σ hσ using key
  refine ⟨{ app := fun l ↦ ↾σ l, naturality := fun l l' φ ↦
    ConcreteCategory.hom_ext _ _ fun T ↦ ?_ }, fun j hj l U hU ↦ (hσ l _ j hj U rfl).symm⟩
  obtain ⟨j, hj, h⟩ := mem_cubeOn_facets.1 T.2
  obtain ⟨U, hU⟩ := T.1.exists_image_δ_eq h
  show σ l' _ = M.map φ (σ l T)
  rw [← hσ l T j hj U hU]
  refine Eq.trans ?_ (NatTrans.naturality_apply (g j hj) φ U)
  exact (hσ l' _ j hj (U.restrict φ)
    ((U.image_restrict (SimplexCategory.δ j) φ).symm.trans (congrArg (Chain.restrict · φ) hU))).symm

/-- The chains of a family of faces are weakly all the chains when its faces are weakly the
simplex. -/
theorem isWeakEquivalence_cubeOn_ι {n : SimplexCategory} (P : List (Finset (Fin (n.len + 1))))
    (h : IsWeakEquivalence (simplexOn.{u} P).ι) : IsWeakEquivalence (cubeOn.{u} P).ι :=
  (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_lastVertex_app n)).1
    ((SSet.Subcomplex.lift_ι ((cubeOn P).ι ≫ lastVertex.app n) _ :
        lastVertexOn P ≫ (simplexOn P).ι = _) ▸ (isWeakEquivalence_lastVertexOn P).comp h)

/-- Maps into a Kan complex extend from the chains of a family of faces which is weakly the
simplex. -/
theorem exists_extension_cubeOn [SSet.KanComplex M] {n : SimplexCategory}
    (P : List (Finset (Fin (n.len + 1)))) (h : IsWeakEquivalence (simplexOn.{u} P).ι)
    (σ : (cubeOn.{u} P : SSet.{u}) ⟶ M) :
    ∃ t : cube.obj n ⟶ M, (cubeOn P).ι ≫ t = σ := by
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence (cubeOn P).ι
    (isWeakEquivalence_cubeOn_ι P h) ‹SSet.KanComplex M›
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      ((MonoidalClosed.pre (cubeOn P).ι).app M) (homVertexEquiv σ) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨t, ht⟩ := homVertexEquiv.surjective sq.lift
  exact ⟨t, homVertexEquiv.injective (by rw [← homVertexEquiv_precomp, ht, sq.fac_right])⟩

/-- The cube space of a Kan complex is a Kan complex. -/
theorem kanComplex_cubeSpace [SSet.KanComplex M] : SSet.KanComplex (cubeSpace M) := by
  rw [SSet.KanComplex.iff]
  intro d i f hf
  obtain ⟨σ, hσ⟩ := exists_glue (M := M) (s := Finset.univ.erase i)
    (fun j hj ↦ ofSimplex (f j (Finset.mem_erase.1 hj).1)) (by
      suffices h : ∀ j hj k hk l (U V : Chain.{u} ⦋d⦌ l), j < k →
          U.image (SimplexCategory.δ j) = V.image (SimplexCategory.δ k) →
            (ofSimplex (f j hj)).app l U = (ofSimplex (f k hk)).app l V by
        intro j hj k hk l U V e
        rcases lt_trichotomy j k with hjk | rfl | hjk
        · exact h j _ k _ l U V hjk e
        · exact congrArg _ (Chain.image_injective (f := SimplexCategory.δ _)
            Fin.succAbove_right_injective e)
        · exact (h k _ j _ l V U hjk e.symm).symm
      intro j hj k hk l U V hjk e
      obtain _ | d := d
      · exfalso
        have h₀ : (j : ℕ) ≠ i := fun h ↦ hj (Fin.ext h)
        have h₁ : (k : ℕ) ≠ i := fun h ↦ hk (Fin.ext h)
        have : (j : ℕ) < k := hjk
        omega
      have hk₀ := Fin.ne_zero_of_lt hjk
      have hjl := Fin.ne_last_of_lt hjk
      have hU : ∀ b, k.pred hk₀ ∉ U.set b := fun b hb ↦ by
        refine Chain.notMem_image_δ V k b (e ▸ ?_)
        exact Finset.mem_image.2 ⟨_, hb, Fin.succAbove_pred_of_lt j k hjk⟩
      obtain ⟨W, rfl⟩ := U.exists_image_δ_eq hU
      have hδ : SimplexCategory.δ (k.pred hk₀) ≫ SimplexCategory.δ j =
          SimplexCategory.δ (j.castPred hjl) ≫ SimplexCategory.δ k := by
        obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
        rw [Fin.pred_succ, Fin.castPred_castSucc]
        exact (SimplexCategory.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hjk)).symm
      rw [← Chain.image_comp, hδ, Chain.image_comp] at e
      rw [← Chain.image_injective (f := SimplexCategory.δ _) Fin.succAbove_right_injective e]
      have h := congrArg ofSimplex ((SSet.horn.isCompatible_iff f).1 hf j k hj hk hjk)
      rw [show SSet.stdSimplex.δ (k.pred hk₀) = SSet.stdSimplex.map _ from rfl,
        show SSet.stdSimplex.δ (j.castPred hjl) = SSet.stdSimplex.map _ from rfl,
        ofSimplex_comp, ofSimplex_comp] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h l) W)
  let P := facets (Finset.univ.erase i)
  have hP : simplexOn.{u} (n := ⦋d + 1⦌) P = Λ[d + 1, i] := by
    refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ mem_simplexOn_facets.trans ?_)
    rw [SSet.mem_horn_iff, ne_eq, Set.eq_univ_iff_forall, not_forall]
    refine exists_congr fun j ↦ ?_
    simp [Finset.mem_erase]
  obtain ⟨t, htσ⟩ := exists_extension_cubeOn P
    (by rw [hP]; exact .of_anodyne (SSet.anodyneExtensions.horn_ι i)) σ
  refine ⟨SSet.yonedaEquiv.symm t, fun j hj ↦ ofSimplex_injective ?_⟩
  rw [show SSet.stdSimplex.δ j = SSet.stdSimplex.map _ from rfl, ofSimplex_comp]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun U ↦ ?_
  have hU : U.image (SimplexCategory.δ j) ∈ (cubeOn (n := ⦋d + 1⦌) P).obj l :=
    mem_cubeOn_facets.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, U.notMem_image_δ j⟩
  refine Eq.trans ?_ (hσ j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) l U hU)
  rw [show ofSimplex (SSet.yonedaEquiv.symm t) = t from Equiv.apply_symm_apply _ _]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app htσ l) ⟨_, hU⟩

/-- The chains of a simplex of the boundary avoid a vertex. -/
theorem mem_cubeOn_image {d : ℕ} {p : SimplexCategory} {α : (Δ[d] : SSet.{u}).obj (op p)}
    (hα : α ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj _) {l : SimplexCategoryᵒᵖ}
    (T : Chain.{u} p l) :
    T.image (SSet.stdSimplex.objEquiv α) ∈ (cubeOn (n := ⦋d⦌) (facets Finset.univ)).obj l := by
  obtain ⟨j, hj⟩ := not_forall.1 hα
  refine mem_cubeOn_facets.2 ⟨j, Finset.mem_univ j, fun k hk ↦ ?_⟩
  obtain ⟨a, _, e⟩ := Finset.mem_image.1 hk
  exact hj ⟨a, e⟩

/-- The last vertices of the chains of the boundary lie in the boundary. -/
theorem simplexOn_facets_univ (d : ℕ) :
    simplexOn.{u} (n := ⦋d⦌) (facets Finset.univ) = ∂Δ[d] := by
  refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ mem_simplexOn_facets.trans ?_)
  change _ ↔ ¬ Function.Surjective _
  simp [Function.Surjective]

/-- Reading simplices on last vertices is a weak equivalence for Kan complexes. -/
theorem isWeakEquivalence_cubeUnit [SSet.KanComplex M] : IsWeakEquivalence (cubeUnit M) := by
  have := kanComplex_cubeSpace (M := M)
  refine isWeakEquivalence_of_deformed_lifts (cubeUnit M) (fst _ _) (fst _ _)
    (SSet.ι₀_fst _) (SSet.ι₀_fst _) (CartesianMonoidalCategory.whiskerRight_fst _ _)
    fun d σ τ hστ ↦ ?_
  let S := cubeOn.{u} (n := ⦋d⦌) (facets Finset.univ)
  let q : (S : SSet.{u}) ⟶ (∂Δ[d] : SSet.{u}) :=
    lastVertexOn (facets Finset.univ) ≫ SSet.Subcomplex.homOfLE (simplexOn_facets_univ d).le
  have hq : IsWeakEquivalence q := (isWeakEquivalence_lastVertexOn _).comp (by
    refine .of_isHomotopic (g := SSet.Subcomplex.homOfLE (simplexOn_facets_univ d).ge)
      (.of_eq rfl) (.of_eq rfl))
  have hS : S.ι ≫ ofSimplex τ = q ≫ σ := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun T ↦ ?_
    obtain ⟨j, -, hj⟩ := mem_cubeOn_facets.1 T.2
    obtain _ | d := d
    · exact absurd (T.1.top_mem 0) ((Fin.subsingleton_one.elim j (T.1.top 0) : j =
        T.1.top 0) ▸ hj 0)
    obtain ⟨U, hU⟩ := T.1.exists_image_δ_eq hj
    have h : cube.map (SimplexCategory.δ j) ≫ ofSimplex τ =
        lastVertex.app _ ≫ SSet.boundary.ι j ≫ σ := by
      refine (ofSimplex_comp _ τ).symm.trans ?_
      show ofSimplex (SSet.stdSimplex.δ j ≫ τ) = _
      rw [← SSet.boundary.ι_ι, Category.assoc, ← hστ, ← Category.assoc]
      refine (SSet.yonedaEquiv_comp _ _).trans ?_
      exact congrArg (lastVertex.app _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _)
    refine Eq.trans (congrArg ((ofSimplex τ).app l) hU.symm)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h l) U).trans ?_)
    refine congrArg (σ.app l) (Subtype.ext ?_)
    refine Eq.trans (SSet.stdSimplex.objEquiv.injective ?_) (congrArg ((lastVertex.app _).app l) hU)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
      by exact (U.top_image (SimplexCategory.δ j) k).symm))
  obtain ⟨L, H, hL, hH₀, hH₁, hH⟩ := exists_extension_homotopy (i := S.ι)
    (i' := (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) (a := q) (b := lastVertex.app ⦋d⦌) rfl hq
    (isWeakEquivalence_lastVertex_app _) (ofSimplex τ) σ hS
  let G : (Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ cubeSpace M :=
    { app := fun p ↦ ↾fun x ↦ lift (cube.map (SSet.stdSimplex.objEquiv x.1))
        (lastVertex.app p.unop ≫ SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.2)) ≫ H
      naturality := fun p p' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        show lift (cube.map (g.unop ≫ SSet.stdSimplex.objEquiv x.1))
            (lastVertex.app p'.unop ≫
              SSet.stdSimplex.map (g.unop ≫ SSet.stdSimplex.objEquiv x.2)) ≫ H =
          cube.map g.unop ≫ lift _ _ ≫ H
        rw [← Category.assoc (cube.map g.unop), CartesianMonoidalCategory.comp_lift,
          lastVertex.naturality_assoc]
        exact congrArg (· ≫ H) (congrArg₂ lift (cube.map_comp _ _) (congrArg _
          (SSet.stdSimplex.map_comp _ _))) }
  refine ⟨L, G, fst _ _ ≫ σ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp, SSet.ι₁_fst, Category.comp_id]
  · rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hL]
  · rw [SSet.ι₁_fst, Category.comp_id]
    refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun α ↦ ?_
    conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    show lift (cube.map (SSet.stdSimplex.objEquiv α)) _ ≫ H =
      cube.map (SSet.stdSimplex.objEquiv α) ≫ ofSimplex τ
    rw [← hH₀]
    rfl
  · refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun α ↦ ?_
    show lift (cube.map (SSet.stdSimplex.objEquiv α)) _ ≫ H =
      lastVertex.app p.unop ≫ SSet.yonedaEquiv.symm (L.app p α)
    refine Eq.trans (b := cube.map (SSet.stdSimplex.objEquiv α) ≫ SSet.ι₁ ≫ H) rfl ?_
    rw [hH₁, lastVertex.naturality_assoc]
    refine congrArg _ (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
      Equiv.symm_apply_apply]
  · refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun T ↦ ?_
    have hT := mem_cubeOn_image x.1.2 T
    let z : ((S : SSet.{u}) ⊗ Δ[1]).obj l := (⟨_, hT⟩,
      (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.2)).app l ((lastVertex.app p.unop).app l T))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH l) z).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hS l) ⟨_, hT⟩).trans ?_
    show σ.app l _ = M.map _ (σ.app p x.1)
    rw [← NatTrans.naturality_apply]
    refine congrArg (σ.app l) (Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
      by exact T.top_image _ k))

/-- A weak equivalence of Kan complexes gives one of cube spaces. -/
theorem IsWeakEquivalence.cubeSpaceMap [SSet.KanComplex M] [SSet.KanComplex M'] {f : M ⟶ M'}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence (coherentNerve.cubeSpaceMap f) :=
  (IsWeakEquivalence.comp_iff_right isWeakEquivalence_cubeUnit).1
    (cubeUnit_naturality f ▸ hf.comp isWeakEquivalence_cubeUnit)

end Canon.coherentNerve
