import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SimplexPoints
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Small simplices

A simplicial set whose simplices can be pulled back along affine maps of topological simplices,
as a singular simplicial set, is weakly equivalent to any of its subcomplexes closed under these
pullbacks which holds every sufficiently small piece of every simplex.

The proof assigns to each simplex a lift defined on all tuples of points of its topological
simplex; these are extended over the cells by the contractibility of complexes of small tuples.

## Main results

* `Canon.AffinePullback.isWeakEquivalence_of_local`
* `Canon.AffinePullback.isWeakEquivalence_of_openCover`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Set
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed

universe u

namespace Canon

open TopologicalSimplex (affinePoint face)

/-- Pullback of the simplices of a simplicial set along affine maps of topological simplices,
given by the images of the vertices. -/
structure AffinePullback (Z : SSet.{u}) where
  /-- The pullback. -/
  pull {m n : ℕ} : (Fin (m + 1) → TopologicalSimplex n) → Z _⦋n⦌ → Z _⦋m⦌
  pull_face {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : Z _⦋n⦌) :
    pull (fun k ↦ stdSimplex.vertex (α.toOrderHom k)) σ = Z.map α.op σ
  pull_pull {a m n : ℕ} (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex n) (σ : Z _⦋n⦌) :
    pull y (pull x σ) = pull (fun k ↦ affinePoint x (y k)) σ

namespace AffinePullback

variable {Z : SSet.{u}} (P : AffinePullback Z) {A : Z.Subcomplex} {m n : ℕ}

/-- The pullbacks of one simplex. -/
def ev (σ : Z _⦋n⦌) : pointSimplices.{u} (TopologicalSimplex n) ⟶ Z where
  app L := ↾fun y ↦ P.pull y.down σ
  naturality L M α := by
    ext y
    change P.pull (fun k ↦ y.down (α.unop.toOrderHom k)) σ = Z.map α.unop.op (P.pull y.down σ)
    rw [← P.pull_face, P.pull_pull]
    simp

theorem ev_pull (x : Fin (m + 1) → TopologicalSimplex n) (σ : Z _⦋n⦌) :
    P.ev (P.pull x σ) = pointSimplices.map (affinePoint x) ≫ P.ev σ := by
  ext L y
  exact P.pull_pull _ _ _

theorem ev_map (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : Z _⦋n⦌) :
    P.ev (Z.map α.op σ) = pointSimplices.map (face α) ≫ P.ev σ := by
  rw [← P.pull_face, P.ev_pull]
  rfl

theorem pull_vertices (σ : Z _⦋n⦌) : P.pull stdSimplex.vertex σ = σ :=
  (P.pull_face (𝟙 _) σ).trans (by simp)

/-- The tuples in one facet of a topological simplex. -/
def facet (j : Fin (n + 1)) : (pointSimplices.{u} (TopologicalSimplex n)).Subcomplex where
  obj _ := {y | ∀ k, (y.down k).1 j = 0}
  map _ _ hy _ := hy _

/-- The small tuples together with the tuples in some facets. -/
def near (A : Z.Subcomplex) (σ : Z _⦋n⦌) (S : Finset (Fin (n + 1))) :
    (pointSimplices.{u} (TopologicalSimplex n)).Subcomplex :=
  A.preimage (P.ev σ) ⊔ ⨆ j ∈ S, facet j

theorem mem_near {σ : Z _⦋n⦌} {S : Finset (Fin (n + 1))} {L : SimplexCategoryᵒᵖ}
    {y : (pointSimplices.{u} (TopologicalSimplex n)).obj L} :
    y ∈ (P.near A σ S).obj L ↔ (P.ev σ).app L y ∈ A.obj L ∨ ∃ j ∈ S, y ∈ (facet j).obj L := by
  simp [near]

theorem δ_injective (j : Fin (n + 2)) :
    Function.Injective (SimplexCategory.δ j).toOrderHom :=
  Fin.succAbove_right_injective

theorem isContractible_facet (j : Fin (n + 2)) :
    IsContractibleSSet (facet.{u} j : SSet.{u}) := by
  refine pointSimplices.isContractible_of_preimage (face (SimplexCategory.δ j))
    (TopologicalSimplex.face_injective _ (δ_injective _)) _
    (fun L y hy k ↦ TopologicalSimplex.exists_face_eq _ (δ_injective _) _
      fun i hi ↦ ?_) ?_
  · obtain rfl : i = j := by
      by_contra h
      exact hi (Fin.exists_succAbove_eq h)
    exact hy k
  · have e : (facet.{u} j).preimage (pointSimplices.map (face (SimplexCategory.δ j))) = ⊤ := by
      ext L y
      exact ⟨fun _ ↦ trivial, fun _ k ↦ TopologicalSimplex.face_apply_eq_zero _ _
        (fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi)⟩
    rw [e]
    exact .of_isWeakEquivalence _ (.of_isIso (SSet.Subcomplex.topIso _).inv)
      pointSimplices.isContractible

variable (hc : ∀ (n : ℕ) (σ : Z _⦋n⦌), IsContractibleSSet (A.preimage (P.ev σ) : SSet.{u}))

include hc in
theorem isContractible_near : ∀ (n : ℕ) (σ : Z _⦋n⦌) (S : Finset (Fin (n + 1))),
    IsContractibleSSet (P.near A σ S : SSet.{u}) := by
  intro n
  induction n with
  | zero =>
    intro σ S
    have : P.near A σ S = A.preimage (P.ev σ) := by
      ext L y
      rw [mem_near]
      refine ⟨fun h ↦ h.elim id fun ⟨j, _, hj⟩ ↦ ?_, Or.inl⟩
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      have h₁ : ∑ i, (y.down 0).1 i = 1 := (y.down 0).2.2
      exact absurd (((Fin.sum_univ_one _).symm.trans h₁).symm.trans (hj 0)) one_ne_zero
    exact this ▸ hc 0 σ
  | succ n ih =>
    intro σ S
    induction S using Finset.induction_on with
    | empty =>
      have : P.near A σ ∅ = A.preimage (P.ev σ) := by simp [near]
      exact this ▸ hc _ σ
    | @insert j S hj ihS =>
      have e : P.near A σ (insert j S) = P.near A σ S ⊔ facet j := by
        ext L y
        simp only [mem_near, Finset.mem_insert, Subfunctor.max_obj, Set.mem_union]
        aesop
      rw [e]
      refine .sup ihS (isContractible_facet j) ?_
      refine pointSimplices.isContractible_of_preimage (face (SimplexCategory.δ j))
        (TopologicalSimplex.face_injective _ (δ_injective _)) _
        (fun L y hy k ↦ TopologicalSimplex.exists_face_eq _ (δ_injective _) _
          fun i hi ↦ ?_) ?_
      · obtain rfl : i = j := by
          by_contra h
          exact hi (Fin.exists_succAbove_eq h)
        exact hy.2 k
      have e : (P.near A σ S ⊓ facet j).preimage
          (pointSimplices.map (face (SimplexCategory.δ j))) =
            P.near A (Z.map (SimplexCategory.δ j).op σ)
              (Finset.univ.filter fun i ↦ j.succAbove i ∈ S) := by
        ext L y
        have hj' : (pointSimplices.map (face (SimplexCategory.δ j))).app L y ∈ (facet j).obj L :=
          fun k ↦ TopologicalSimplex.face_apply_eq_zero _ _
            (fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi)
        change (_ ∈ (P.near A σ S).obj L ∧ _ ∈ (facet j).obj L) ↔ _
        rw [and_iff_left hj', mem_near, mem_near, P.ev_map]
        refine or_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun e ↦ hj (e ▸ hi))
          exact ⟨i', by simp [hi], fun k ↦
            (TopologicalSimplex.face_apply _ (δ_injective _) _ i').symm.trans (h k)⟩
        · exact ⟨_, (Finset.mem_filter.1 hi).2, fun k ↦
            (TopologicalSimplex.face_apply (SimplexCategory.δ j) (δ_injective _) _
              i).trans (h k)⟩
      rw [e]
      exact ih _ _

variable {E B : SSet.{u}} (p : E ⟶ B) (f : (A : SSet.{u}) ⟶ E) (g : Z ⟶ B)

/-- A simplex with a lift on all tuples of points of its topological simplex, which is the given
map on the small ones. -/
@[ext]
structure Datum (L : SimplexCategoryᵒᵖ) where
  /-- The simplex. -/
  σ : Z.obj L
  /-- The lift. -/
  F : pointSimplices.{u} (TopologicalSimplex L.unop.len) ⟶ E
  comm : F ≫ p = P.ev σ ≫ g
  agree (K : SimplexCategoryᵒᵖ) (y : (pointSimplices.{u} _).obj K)
    (h : (P.ev σ).app K y ∈ A.obj K) : F.app K y = f.app K ⟨_, h⟩

/-- The simplicial set of simplices with lifts. -/
noncomputable def data : SSet.{u} where
  obj L := P.Datum p f g L
  map α := ↾fun d ↦
    { σ := Z.map α d.σ
      F := pointSimplices.map (face α.unop) ≫ d.F
      comm := by rw [Category.assoc, d.comm, ← Category.assoc, ← P.ev_map]; rfl
      agree := fun K y h ↦ by
        have e : (P.ev (Z.map α d.σ)).app K y =
            (P.ev d.σ).app K ((pointSimplices.map (face α.unop)).app K y) := by
          rw [show Z.map α d.σ = Z.map α.unop.op d.σ from rfl, P.ev_map]
          rfl
        exact (d.agree K _ (e ▸ h)).trans (congrArg (f.app K) (Subtype.ext e.symm)) }
  map_id L := ConcreteCategory.hom_ext _ _ fun d ↦ by
    refine Datum.ext (by simp) ?_
    ext K y
    refine congrArg (d.F.app K) (congrArg ULift.up (funext fun k ↦ ?_))
    exact TopologicalSimplex.affinePoint_vertices _
  map_comp α β := ConcreteCategory.hom_ext _ _ fun d ↦ by
    refine Datum.ext (by simp) ?_
    ext K y
    refine congrArg (d.F.app K) (congrArg ULift.up (funext fun k ↦ ?_))
    exact (TopologicalSimplex.face_comp β.unop α.unop _).symm

/-- The simplex of a datum. -/
noncomputable def proj : P.data p f g ⟶ Z where
  app _ := ↾Datum.σ
  naturality _ _ _ := rfl

variable {p f g} [SSet.KanComplex E] [SSet.KanComplex B] [Fibration p]

include hc in
theorem rlp_proj (w : f ≫ p = A.ι ≫ g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (P.proj p f g) := by
  classical
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {φ τ} sq ↦ ?_⟩
  let σ : Z _⦋n⦌ := SSet.yonedaEquiv τ
  -- the data on the faces
  let d {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (h : ¬ Function.Surjective α.toOrderHom) :
      P.Datum p f g (op ⦋m⦌) := φ.app (op ⦋m⦌) ⟨SSet.stdSimplex.objEquiv.symm α, h⟩
  have hσ : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) h, (d α h).σ = Z.map α.op σ := fun {m} α h ↦ by
    have hτ : τ = SSet.yonedaEquiv.symm σ := (Equiv.symm_apply_apply _ _).symm
    refine (congr_arg (fun t ↦ t.app (op ⦋m⦌) ⟨SSet.stdSimplex.objEquiv.symm α, h⟩) sq.w).trans ?_
    change τ.app _ (SSet.stdSimplex.objEquiv.symm α) = _
    rw [hτ]
    rfl
  have hd : ∀ {a m : ℕ} (γ : ⦋a⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) h h',
      d (γ ≫ α) h' = (P.data p f g).map γ.op (d α h) := fun γ α h h' ↦
    NatTrans.naturality_apply φ γ.op ⟨SSet.stdSimplex.objEquiv.symm α, h⟩
  let N := P.near A σ Finset.univ
  -- the value on a tuple in the boundary
  have ext' : ∀ {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (α' : ⦋m'⦌ ⟶ ⦋n⦌) (hi : Function.Injective α.toOrderHom)
      (hi' : Function.Injective α'.toOrderHom) h h' {K : SimplexCategoryᵒᵖ}
      (c : (pointSimplices.{u} (TopologicalSimplex m)).obj K)
      (c' : (pointSimplices.{u} (TopologicalSimplex m')).obj K),
      (pointSimplices.map (face α)).app K c = (pointSimplices.map (face α')).app K c' →
        (d α h).F.app K c = (d α' h').F.app K c' := by
    intro m m' α α' hi hi' h h' K c c' e
    have ek : ∀ k, face α (c.down k) = face α' (c'.down k) := fun k ↦
      congrFun (congrArg ULift.down e) k
    let T := Finset.univ.filter fun j ↦ j ∈ range α.toOrderHom ∧ j ∈ range α'.toOrderHom
    have hw : ∀ k j, (face α (c.down k)).1 j ≠ 0 → j ∈ T := fun k j hj ↦ by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact not_not.1 fun hn ↦ hj (TopologicalSimplex.face_apply_eq_zero _ _ hn)
      · exact not_not.1 fun hn ↦ hj (ek k ▸ TopologicalSimplex.face_apply_eq_zero _ _ hn)
    obtain ⟨j, hj⟩ := TopologicalSimplex.exists_pos (face α (c.down 0))
    obtain ⟨r, δ, hδ, hT⟩ := TopologicalSimplex.exists_face_range T ⟨j, hw 0 j hj⟩
    choose z hz using fun k ↦ TopologicalSimplex.exists_face_eq δ hδ (face α (c.down k))
      fun j hj ↦ not_not.1 fun hne ↦ hj (hT ▸ hw k j hne)
    obtain ⟨γ, hγ⟩ := TopologicalSimplex.exists_factor α hi δ
      (hT ▸ fun j hj ↦ (Finset.mem_filter.1 hj).2.1)
    obtain ⟨γ', hγ'⟩ := TopologicalSimplex.exists_factor α' hi' δ
      (hT ▸ fun j hj ↦ (Finset.mem_filter.1 hj).2.2)
    have hδn : ¬ Function.Surjective δ.toOrderHom := fun hs ↦ h fun j ↦
      (Finset.mem_filter.1 (show j ∈ T by rw [← Finset.mem_coe, ← hT]; exact hs j)).2.1
    have e₁ : (pointSimplices.map (face γ)).app K ⟨z⟩ = c := congrArg ULift.up (funext fun k ↦
      TopologicalSimplex.face_injective α hi
        ((TopologicalSimplex.face_comp γ α _).trans (hγ ▸ hz k)))
    have e₂ : (pointSimplices.map (face γ')).app K ⟨z⟩ = c' := congrArg ULift.up (funext fun k ↦
      TopologicalSimplex.face_injective α' hi'
        ((TopologicalSimplex.face_comp γ' α' _).trans (hγ' ▸ (hz k).trans (ek k))))
    have d₁ : (d δ hδn).F.app K ⟨z⟩ = (d α h).F.app K c := by
      subst hγ
      rw [hd γ α h hδn, ← e₁]
      rfl
    have d₂ : (d δ hδn).F.app K ⟨z⟩ = (d α' h').F.app K c' := by
      subst hγ'
      rw [hd γ' α' h' hδn, ← e₂]
      rfl
    exact d₁.symm.trans d₂
  let spec {K : SimplexCategoryᵒᵖ} (y : (N : SSet.{u}).obj K) (v : E.obj K) : Prop :=
    (∀ h : (P.ev σ).app K y.1 ∈ A.obj K, v = f.app K ⟨_, h⟩) ∧
      ∀ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (_ : Function.Injective α.toOrderHom) h
        (c : (pointSimplices.{u} (TopologicalSimplex m)).obj K),
        (pointSimplices.map (face α)).app K c = y.1 → v = (d α h).F.app K c
  have hev : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) h {K : SimplexCategoryᵒᵖ}
      (c : (pointSimplices.{u} (TopologicalSimplex m)).obj K),
      (P.ev (d α h).σ).app K c = (P.ev σ).app K ((pointSimplices.map (face α)).app K c) :=
    fun {m} α h {K} c ↦ by
      rw [hσ α h]
      exact congr_arg (fun t ↦ t.app K c) (P.ev_map α σ)
  have hrep : ∀ {K : SimplexCategoryᵒᵖ} (y : (N : SSet.{u}).obj K),
      ¬ (P.ev σ).app K y.1 ∈ A.obj K → ∃ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌)
        (_ : Function.Injective α.toOrderHom) (_ : ¬ Function.Surjective α.toOrderHom)
        (c : (pointSimplices.{u} (TopologicalSimplex m)).obj K),
        (pointSimplices.map (face α)).app K c = y.1 := by
    intro K y hy
    obtain ⟨j, -, hj⟩ := ((P.mem_near).1 y.2).resolve_left hy
    obtain ⟨i, hi⟩ := TopologicalSimplex.exists_pos (y.1.down 0)
    obtain ⟨m, α, hα, hT⟩ := TopologicalSimplex.exists_face_range (Finset.univ.erase j)
      ⟨i, Finset.mem_erase.2 ⟨fun e ↦ hi (e ▸ hj 0), Finset.mem_univ _⟩⟩
    choose z hz using fun k ↦ TopologicalSimplex.exists_face_eq α hα (y.1.down k) fun i hi ↦ by
      obtain rfl : i = j := by
        by_contra hne
        exact hi (hT ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      exact hj k
    refine ⟨m, α, hα, fun hs ↦ ?_, ⟨z⟩, congrArg ULift.up (funext hz)⟩
    have : j ∈ (Finset.univ.erase j : Finset _) := by rw [← Finset.mem_coe, ← hT]; exact hs j
    simp at this
  have hval : ∀ {K : SimplexCategoryᵒᵖ} (y : (N : SSet.{u}).obj K), ∃ v, spec y v := by
    intro K y
    by_cases hy : (P.ev σ).app K y.1 ∈ A.obj K
    · refine ⟨f.app K ⟨_, hy⟩, fun _ ↦ rfl, fun m α hi h c e ↦ ?_⟩
      have e' : (P.ev (d α h).σ).app K c = (P.ev σ).app K y.1 := by rw [hev, e]
      rw [(d α h).agree K c (e' ▸ hy)]
      exact congrArg (f.app K) (Subtype.ext e'.symm)
    · obtain ⟨m, α, hi, h, c, e⟩ := hrep y hy
      exact ⟨(d α h).F.app K c, fun h ↦ (hy h).elim,
        fun m' α' hi' h' c' e' ↦ ext' α α' hi hi' h h' c c' (e.trans e'.symm)⟩
  have huniq : ∀ {K : SimplexCategoryᵒᵖ} (y : (N : SSet.{u}).obj K) v v', spec y v → spec y v' →
      v = v' := by
    intro K y v v' hv hv'
    by_cases hy : (P.ev σ).app K y.1 ∈ A.obj K
    · rw [hv.1 hy, hv'.1 hy]
    · obtain ⟨m, α, hi, h, c, e⟩ := hrep y hy
      rw [hv.2 m α hi h c e, hv'.2 m α hi h c e]
  let G : (N : SSet.{u}) ⟶ E :=
    { app := fun K ↦ ↾fun y ↦ (hval y).choose
      naturality := fun K K' β ↦ by
        ext y
        refine huniq _ _ _ (hval _).choose_spec ?_
        refine ⟨fun h ↦ ?_, fun m α hi h c e ↦ ?_⟩
        · change E.map β (hval y).choose = _
          by_cases hy : (P.ev σ).app K y.1 ∈ A.obj K
          · rw [(hval y).choose_spec.1 hy]
            refine (NatTrans.naturality_apply f β _).symm.trans (congrArg (f.app K')
              (Subtype.ext ?_))
            exact ((congr_arg (fun t ↦ t y.1) ((P.ev σ).naturality β))).symm
          · obtain ⟨m, α, hi, h', c, e⟩ := hrep y hy
            rw [(hval y).choose_spec.2 m α hi h' c e]
            have e' : (P.ev (d α h').σ).app K' ((pointSimplices.{u} _).map β c) =
                (P.ev σ).app K' ((N : SSet.{u}).map β y).1 :=
              (hev α h' _).trans (congrArg ((P.ev σ).app K')
                (congrArg ((pointSimplices.{u} _).map β) e))
            refine (NatTrans.naturality_apply (d α h').F β c).symm.trans ?_
            refine ((d α h').agree K' _ ((congrArg (· ∈ A.obj K') e').mpr h)).trans ?_
            exact congrArg (f.app K') (Subtype.ext e')
        · change E.map β (hval y).choose = _
          by_cases hy : (P.ev σ).app K y.1 ∈ A.obj K
          · have hy' : (P.ev σ).app K' ((N : SSet.{u}).map β y).1 ∈ A.obj K' :=
              (congrArg (· ∈ A.obj K') (NatTrans.naturality_apply (P.ev σ) β y.1)).mpr
                (A.map β hy)
            have e' : (P.ev (d α h).σ).app K' c = (P.ev σ).app K' ((N : SSet.{u}).map β y).1 :=
              (hev α h c).trans (congrArg ((P.ev σ).app K') e)
            rw [(hval y).choose_spec.1 hy,
              (d α h).agree K' c ((congrArg (· ∈ A.obj K') e').mpr hy')]
            refine (NatTrans.naturality_apply f β _).symm.trans (congrArg (f.app K') (Subtype.ext
              (Eq.trans ?_ e'.symm)))
            exact ((congr_arg (fun t ↦ t y.1) ((P.ev σ).naturality β))).symm
          · obtain ⟨m', α', hi', h', c', e'⟩ := hrep y hy
            rw [(hval y).choose_spec.2 m' α' hi' h' c' e']
            exact (NatTrans.naturality_apply (d α' h').F β c').symm.trans
              (ext' α' α hi' hi h' h _ _
                ((congrArg ((pointSimplices.{u} _).map β) e').trans e.symm)) }
  have hG : G ≫ p = N.ι ≫ P.ev σ ≫ g := by
    ext K y
    change p.app K (hval y).choose = g.app K ((P.ev σ).app K y.1)
    by_cases hy : (P.ev σ).app K y.1 ∈ A.obj K
    · rw [(hval y).choose_spec.1 hy]
      exact congr_arg (fun t ↦ t.app K ⟨_, hy⟩) w
    · obtain ⟨m, α, hi, h, c, e⟩ := hrep y hy
      rw [(hval y).choose_spec.2 m α hi h c e, ← e, ← hev]
      exact congr_arg (fun t ↦ t.app K c) (d α h).comm
  obtain ⟨F, hF, hFp⟩ := exists_lift_of_isWeakEquivalence p N.ι
    (isWeakEquivalence_of_isContractibleSSet _ (P.isContractible_near hc n σ _)
      pointSimplices.isContractible) G (P.ev σ ≫ g) hG
  have hFN : ∀ {K : SimplexCategoryᵒᵖ} (y : (N : SSet.{u}).obj K), spec y (F.app K y.1) :=
    fun {K} y ↦ (show (F.app K y.1 : E.obj K) = (hval y).choose from
      congr_arg (fun t ↦ t.app K y) hF) ▸ (hval y).choose_spec
  let D : P.Datum p f g (op ⦋n⦌) :=
    { σ := σ
      F := F
      comm := hFp
      agree := fun K y h ↦ (hFN ⟨y, (P.mem_near).2 (Or.inl h)⟩).1 h }
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm D, ?_, ?_⟩
  · refine SSet.hom_ext fun K ↦ ConcreteCategory.hom_ext _ _ fun ⟨s, hs⟩ ↦ ?_
    obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    change (P.data p f g).map α.op D = d α hs
    refine Datum.ext (hσ α hs).symm ?_
    refine SSet.hom_ext fun K' ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    change F.app K' ((pointSimplices.map (face α)).app K' c) = (d α hs).F.app K' c
    obtain ⟨r, δ, hδ, hT⟩ := TopologicalSimplex.exists_face_range
      (Finset.univ.image α.toOrderHom) (Finset.univ_nonempty.image _)
    have hr : range δ.toOrderHom = range α.toOrderHom := by simpa using hT
    have hδn : ¬ Function.Surjective δ.toOrderHom := fun h ↦
      (show ¬ Function.Surjective α.toOrderHom from hs)
        (Set.range_eq_univ.1 (hr.symm.trans (Set.range_eq_univ.2 h)))
    obtain ⟨γ, hγ⟩ := TopologicalSimplex.exists_factor δ hδ α hr.ge
    subst hγ
    obtain ⟨j, hj⟩ := not_forall.1 hδn
    have hy : (pointSimplices.map (face (γ ≫ δ))).app K' c ∈ N.obj K' :=
      (P.mem_near).2 (Or.inr ⟨j, Finset.mem_univ _, fun k ↦
        TopologicalSimplex.face_apply_eq_zero _ _ fun hk ↦ hj (hr.ge hk)⟩)
    have := (hFN ⟨_, hy⟩).2 r δ hδ hδn ((pointSimplices.map (face γ)).app K' c)
      (congrArg ULift.up (funext fun k ↦ TopologicalSimplex.face_comp γ δ _))
    rw [this, hd γ δ hδn hs]
    rfl
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm D : _ ⟶ P.data p f g) = D :=
      Equiv.apply_symm_apply _ _
    exact congrArg (fun d : P.Datum p f g (op ⦋n⦌) ↦ d.σ) e

include hc in
/-- When the small tuples of every simplex are weakly contractible, the small simplices lift
against the Kan fibrations between Kan complexes. -/
theorem exists_lift (w : f ≫ p = A.ι ≫ g) : ∃ l : Z ⟶ E, A.ι ≫ l = f ∧ l ≫ p = g := by
  have := P.rlp_proj hc w (⊥ : Z.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to (P.data p f g)) (⊥ : Z.Subcomplex).ι
      (P.proj p f g) (𝟙 Z) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq.lift
  have hs : ∀ L (z : Z.obj L), (s.app L z).σ = z := fun L z ↦
    congr_arg (fun t ↦ t.app L z) sq.fac_right
  let l : Z ⟶ E :=
    { app := fun L ↦ ↾fun z ↦ (s.app L z).F.app L ⟨stdSimplex.vertex⟩
      naturality := fun L M α ↦ by
        ext z
        change (s.app M (Z.map α z)).F.app M _ = E.map α ((s.app L z).F.app L _)
        refine (congrArg (fun d : P.Datum p f g M ↦ d.F.app M ⟨stdSimplex.vertex⟩)
          (NatTrans.naturality_apply s α z)).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (s.app L z).F α _)
        refine congrArg ((s.app L z).F.app M) (congrArg ULift.up (funext fun k ↦ ?_))
        exact TopologicalSimplex.affinePoint_vertex _ k }
  refine ⟨l, ?_, ?_⟩
  · ext L z
    have h : (P.ev (s.app L z.1).σ).app L ⟨stdSimplex.vertex⟩ = z.1 := by
      rw [hs]
      exact P.pull_vertices z.1
    exact ((s.app L z.1).agree L _ (by rw [h]; exact z.2)).trans
      (congrArg (f.app L) (Subtype.ext h))
  · ext L z
    refine (congr_arg (fun t ↦ t.app L ⟨stdSimplex.vertex⟩) (s.app L z).comm).trans ?_
    exact congrArg (g.app L) ((P.pull_vertices _).trans (hs L z))

include hc in
/-- When the small tuples of every simplex are weakly contractible, the inclusion of the small
simplices is a weak equivalence. -/
theorem isWeakEquivalence_of_contractible : IsWeakEquivalence A.ι := by
  intro W hW
  refine mapπ₀_bijective_of_rlp _ fun K L j hj ↦ ⟨fun {v u} sq ↦ ?_⟩
  have : Mono j := hj
  let f : (A : SSet.{u}) ⟶ (ihom L).obj W := curry ((β_ L A).hom ≫ uncurry u)
  let g : Z ⟶ (ihom K).obj W := curry ((β_ K Z).hom ≫ uncurry v)
  have hfib : Fibration ((MonoidalClosed.pre j).app W) :=
    SSet.fibration_pullbackObjObjπ
      (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom j (Limits.terminal.from W)
        Limits.terminalIsTerminal)
  obtain ⟨l, hl, hl'⟩ := P.exists_lift (E := (ihom L).obj W) (B := (ihom K).obj W)
    (p := (MonoidalClosed.pre j).app W) (f := f) (g := g) hc (by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry,
        BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc, ← uncurry_natural_left, ← sq.w,
        uncurry_pre_app])
  refine CommSq.HasLift.mk' ⟨curry ((β_ Z L).hom ≫ uncurry l), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
      ← uncurry_pre_app, hl', uncurry_curry, SymmetricCategory.symmetry_assoc]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left, hl, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The affine functions on a simplex which measure a pulled back tuple at one coordinate. -/
noncomputable def coordinates (N : ℝ) (y : Fin (m + 1) → TopologicalSimplex n) :
    List (TopologicalSimplex m → ℝ) :=
  List.ofFn fun i z ↦ N * (affinePoint y z).1 i

theorem isContractible_coordinates (N : ℝ) (y : Fin (m + 1) → TopologicalSimplex n) :
    IsContractibleSSet (pointSimplices.slabs.{u} (coordinates N y) univ : SSet.{u}) := by
  refine pointSimplices.isContractible_slabs _ _ univ_nonempty (fun a _ b _ t ht ↦ ?_) fun f hf ↦ ?_
  · refine ⟨⟨(1 - t) • a.1 + t • b.1,
      convex_stdSimplex ℝ _ a.2 b.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)⟩, trivial,
      fun f hf ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    simp only [TopologicalSimplex.affinePoint_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    refine ⟨|N|, fun z _ ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg ((affinePoint y z).2.1 i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (stdSimplex.le_one (affinePoint y z) i)

/-- A subcomplex closed under pullback which contains every sufficiently small piece of every
simplex is weakly equivalent to the whole. -/
theorem isWeakEquivalence_of_local
    (hA : ∀ {m n : ℕ} (x : Fin (m + 1) → TopologicalSimplex n) (σ : Z _⦋n⦌),
      σ ∈ A.obj (op ⦋n⦌) → P.pull x σ ∈ A.obj (op ⦋m⦌))
    (hloc : ∀ (n : ℕ) (σ : Z _⦋n⦌), ∃ δ > 0, ∀ (m : ℕ) (x : Fin (m + 1) → TopologicalSimplex n),
      (∀ i j, dist (x i) (x j) < δ) → P.pull x σ ∈ A.obj (op ⦋m⦌)) :
    IsWeakEquivalence A.ι := by
  refine P.isWeakEquivalence_of_contractible fun n σ ↦ ?_
  obtain ⟨δ, hδ, hsmall⟩ := hloc n σ
  let G := A.preimage (P.ev σ)
  let Q := pointSimplices.slabs.{u} (coordinates (m := n) (n := n) (3 / δ) stdSimplex.vertex)
    (univ : Set (TopologicalSimplex n))
  have hQ : Q ≤ G := fun L y hy ↦ hsmall _ y.down fun a b ↦ by
    rw [Subtype.dist_eq, dist_pi_lt_iff hδ]
    intro i
    obtain ⟨j, hj⟩ := hy.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    have ha := hj a
    have hb := hj b
    simp only [TopologicalSimplex.affinePoint_vertices] at ha hb
    rw [Real.dist_eq]
    have h₂ : abs (3 / δ * ((y.down a).1 i - (y.down b).1 i)) < 3 := by
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / δ), div_mul_eq_mul_div,
      div_lt_iff₀ hδ] at h₂
    linarith
  -- the small tuples of the simplex, with their affine pullback
  let P' : AffinePullback (G : SSet.{u}) :=
    { pull := fun {a b} x z ↦ ⟨⟨fun k ↦ affinePoint z.1.down (x k)⟩, by
        change P.pull (fun k ↦ affinePoint z.1.down (x k)) σ ∈ A.obj (op ⦋a⦌)
        rw [← P.pull_pull]
        exact hA x _ z.2⟩
      pull_face := fun α z ↦ Subtype.ext (congrArg ULift.up (funext fun k ↦
        TopologicalSimplex.affinePoint_vertex _ _))
      pull_pull := fun y x z ↦ Subtype.ext (congrArg ULift.up (funext fun k ↦
        TopologicalSimplex.affinePoint_affinePoint _ _ _)) }
  let Q' : (G : SSet.{u}).Subcomplex := Q.preimage G.ι
  have hQ' : ∀ (m : ℕ) (z : (G : SSet.{u}) _⦋m⦌),
      IsContractibleSSet (Q'.preimage (P'.ev z) : SSet.{u}) := by
    intro m z
    have : Q'.preimage (P'.ev z) = pointSimplices.slabs (coordinates (3 / δ) z.1.down) univ := by
      ext L x
      refine ⟨fun h ↦ ⟨fun _ ↦ trivial, fun f hf ↦ ?_⟩, fun h ↦ ⟨fun _ ↦ trivial, fun f hf ↦ ?_⟩⟩
      all_goals
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        obtain ⟨j, hj⟩ := h.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        refine ⟨j, fun k ↦ ?_⟩
        have e := congrArg (fun w : TopologicalSimplex n ↦ abs (3 / δ * w.1 i - j) < 1)
          (TopologicalSimplex.affinePoint_vertices (affinePoint z.1.down (x.down k)))
      · exact e.mp (hj k)
      · exact e.mpr (hj k)
    exact this ▸ isContractible_coordinates _ _
  let q : (Q : SSet.{u}) ⟶ (Q' : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hQ) fun L _ ⟨⟨y, hy⟩, h⟩ ↦ h ▸ hy
  have : ∀ L, IsIso (q.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun y y' e ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) e),
      fun z ↦ ⟨⟨z.1.1, z.2⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app q
  exact .of_isWeakEquivalence (q ≫ Q'.ι)
    ((IsWeakEquivalence.of_isIso q).comp (P'.isWeakEquivalence_of_contractible hQ'))
    (isContractible_coordinates _ _)

variable (pull : ∀ {m n : ℕ}, C(TopologicalSimplex m, TopologicalSimplex n) → Z _⦋n⦌ → Z _⦋m⦌)

/-- Affine pullback from pullback along all continuous maps. -/
noncomputable def ofContinuous
    (hmap : ∀ {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : Z _⦋n⦌),
      pull (TopologicalSimplex.map α) σ = Z.map α.op σ)
    (hcomp : ∀ {a m n : ℕ} (v : C(TopologicalSimplex a, TopologicalSimplex m))
      (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      pull v (pull u σ) = pull (u.comp v) σ) : AffinePullback Z where
  pull x := pull ⟨affinePoint x, TopologicalSimplex.continuous_affinePoint x⟩
  pull_face α σ := by
    rw [← hmap]
    exact congrArg (pull · σ) (ContinuousMap.ext (TopologicalSimplex.face_eq_map α))
  pull_pull y x σ := by
    rw [hcomp]
    exact congrArg (pull · σ) (ContinuousMap.ext fun z ↦
      (TopologicalSimplex.affinePoint_affinePoint x y z).symm)

/-- Small simplices for an open cover: if each simplex has an open cover of its topological
simplex such that the pullbacks along maps into one member are small, the inclusion of the small
simplices is a weak equivalence. -/
theorem isWeakEquivalence_of_openCover
    (hmap : ∀ {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : Z _⦋n⦌),
      pull (TopologicalSimplex.map α) σ = Z.map α.op σ)
    (hcomp : ∀ {a m n : ℕ} (v : C(TopologicalSimplex a, TopologicalSimplex m))
      (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      pull v (pull u σ) = pull (u.comp v) σ)
    (hA : ∀ {m n : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      σ ∈ A.obj (op ⦋n⦌) → pull u σ ∈ A.obj (op ⦋m⦌))
    (hcover : ∀ (n : ℕ) (σ : Z _⦋n⦌), ∃ (ι : Type) (U : ι → Set (TopologicalSimplex n)),
      (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
        ∀ (m : ℕ) (u : C(TopologicalSimplex m, TopologicalSimplex n)) i,
          range u ⊆ U i → pull u σ ∈ A.obj (op ⦋m⦌)) :
    IsWeakEquivalence A.ι := by
  refine (ofContinuous pull hmap hcomp).isWeakEquivalence_of_local (fun x σ ↦ hA _ σ) fun n σ ↦ ?_
  obtain ⟨ι, U, hU, hcov, hsmall⟩ := hcover n σ
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    fun x _ ↦ mem_iUnion.2 (hcov x)
  refine ⟨δ, hδ, fun m x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball (x 0) trivial
  refine hsmall m _ i ?_
  rintro _ ⟨z, rfl⟩
  refine hi ?_
  rw [Metric.mem_ball, Subtype.dist_eq]
  exact (convex_ball (x 0).1 δ).sum_mem (fun k _ ↦ z.2.1 k) z.2.2 fun k _ ↦
    Metric.mem_ball.2 (hx k 0)

end AffinePullback

end Canon
