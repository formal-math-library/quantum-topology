import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Subspaces of multi-simplicial spaces made of components

Components chosen at every index, closed under restriction, form a multi-simplicial space. It is
injectively fibrant with the ambient space. If a simplex belongs to it as soon as its halves in
each direction do, it inherits the Segal condition, completeness and essential constancy.

## Main definitions

* `Canon.MultiSimplicialSpace.ClosedComponents`: components closed under restriction.
* `Canon.MultiSimplicialSpace.ClosedComponents.space`: the space they form.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ}

/-- The directions of an injectively fibrant space are discretely fibrant. -/
theorem isDiscretelyFibrant_direction {U : MultiSimplicialSpace.{u} n}
    (hU : IsInjectivelyFibrant U) (i : Fin n) (k : MultiSimplex n) :
    (U.direction i k).IsDiscretelyFibrant := fun _ _ c _ ↦
  have := mono_discreteSpaceMap c
  mapSpace.fibration_precomp _ (isInjectivelyFibrant_direction hU i k)

/-- Components chosen at every index, closed under restriction. -/
structure ClosedComponents (Z : MultiSimplicialSpace.{u} n) where
  /-- The chosen components. -/
  carrier : ∀ k : MultiSimplex n, Set (SSet.π₀ (Z.obj (op k)))
  /-- Restrictions of chosen components are chosen. -/
  map_mem : ∀ {k' k : MultiSimplex n} (θ : k' ⟶ k) {c : SSet.π₀ (Z.obj (op k))},
    c ∈ carrier k → SSet.mapπ₀ (Z.map θ.op) c ∈ carrier k'

namespace ClosedComponents

variable {Z : MultiSimplicialSpace.{u} n} (Q : ClosedComponents Z)

/-- Restriction of chosen components. -/
def restrict {k k' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k') :
    (componentsSubcomplex (Z.obj k) (Q.carrier k.unop) : SSet) ⟶
      (componentsSubcomplex (Z.obj k') (Q.carrier k'.unop) : SSet) :=
  componentsLift _ ((componentsSubcomplex (Z.obj k) (Q.carrier k.unop)).ι ≫ Z.map f) fun x ↦ by
    have := Q.map_mem f.unop (π₀_mk_mem_of_componentsSubcomplex (Q.carrier k.unop) x)
    rwa [SSet.mapπ₀_mk] at this

@[reassoc (attr := simp)]
theorem restrict_ι {k k' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k') :
    Q.restrict f ≫ (componentsSubcomplex (Z.obj k') (Q.carrier k'.unop)).ι =
      (componentsSubcomplex (Z.obj k) (Q.carrier k.unop)).ι ≫ Z.map f :=
  componentsLift_ι _ _ _

/-- The space formed by chosen components. -/
def space : MultiSimplicialSpace.{u} n where
  obj k := (componentsSubcomplex (Z.obj k) (Q.carrier k.unop) : SSet)
  map f := Q.restrict f
  map_id k := by
    rw [← cancel_mono (componentsSubcomplex (Z.obj k) (Q.carrier k.unop)).ι]
    simp
  map_comp {k k' k''} f g := by
    rw [← cancel_mono (componentsSubcomplex (Z.obj k'') (Q.carrier k''.unop)).ι]
    simp

/-- The inclusion of the chosen components. -/
def ι : Q.space ⟶ Z where
  app k := (componentsSubcomplex (Z.obj k) (Q.carrier k.unop)).ι
  naturality _ _ f := Q.restrict_ι f

instance : Mono Q.ι :=
  have : ∀ k, Mono (Q.ι.app k) := fun k ↦
    inferInstanceAs (Mono (componentsSubcomplex (Z.obj k) (Q.carrier k.unop)).ι)
  NatTrans.mono_of_mono_app _

/-- A map whose points lie in chosen components factors through them. -/
theorem exists_comp_ι {B : MultiSimplicialSpace.{u} n} (v : B ⟶ Z)
    (h : ∀ k x, SSet.π₀.mk ((v.app k).app (op ⦋0⦌) x) ∈ Q.carrier k.unop) :
    ∃ w : B ⟶ Q.space, w ≫ Q.ι = v :=
  ⟨{ app := fun k ↦ componentsLift _ (v.app k) (h k)
     naturality := fun k k' f ↦ by
      refine (cancel_mono (componentsSubcomplex (Z.obj k') (Q.carrier k'.unop)).ι).1 ?_
      change (B.map f ≫ componentsLift _ (v.app k') (h k')) ≫ _ =
        (componentsLift _ (v.app k) (h k) ≫ Q.restrict f) ≫ _
      simp only [Category.assoc, componentsLift_ι, componentsLift_ι_assoc, restrict_ι]
      exact v.naturality f },
    NatTrans.ext (funext fun k ↦ componentsLift_ι _ (v.app k) (h k))⟩

/-- The space of chosen components of an injectively fibrant space is injectively fibrant. -/
theorem isInjectivelyFibrant_space (hZ : IsInjectivelyFibrant Z) :
    IsInjectivelyFibrant Q.space := by
  intro A B c hc hw u
  obtain ⟨v, hv⟩ := hZ c hc hw (u ≫ Q.ι)
  obtain ⟨w, hw'⟩ := Q.exists_comp_ι v fun k x ↦ by
    obtain ⟨d, hd⟩ := (hw k).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := d.mk_surjective
    have := congrArg (SSet.mapπ₀ (v.app k)) hd
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app, hv] at this
    rw [← this]
    exact π₀_mk_mem_of_componentsSubcomplex (Q.carrier k.unop) ((u.app k).app _ y)
  exact ⟨w, (cancel_mono Q.ι).1 (by rw [Category.assoc, hw', hv])⟩

/-- A simplex is chosen as soon as its two halves in a direction are. -/
def IsSegalClosed : Prop :=
  ∀ (i : Fin n) (k : MultiSimplex n) (m l : ℕ)
    (c : SSet.π₀ (Z.obj (op ((directionFunctor i k).obj ⦋m + l⦌)))),
    SSet.mapπ₀ (Z.map ((directionFunctor i k).map (frontIncl m l)).op) c ∈ Q.carrier _ →
      SSet.mapπ₀ (Z.map ((directionFunctor i k).map (backIncl m l)).op) c ∈ Q.carrier _ →
        c ∈ Q.carrier _

/-- The inclusion of the chosen components in a direction. -/
def directionι (i : Fin n) (k : MultiSimplex n) : Q.space.direction i k ⟶ Z.direction i k :=
  Functor.whiskerLeft (directionFunctor i k).op Q.ι

variable (hZ : IsInjectivelyFibrant Z)

include hZ

/-- A direction of the chosen components is a Segal space if the ambient one is and halves
determine membership. -/
theorem isSegalSpace_direction (hQ : Q.IsSegalClosed) (i : Fin n) (k : MultiSimplex n)
    (hC : (Z.direction i k).IsSegalSpace) : (Q.space.direction i k).IsSegalSpace := by
  have hR := Q.isInjectivelyFibrant_space hZ
  have hK : ∀ k, SSet.KanComplex (Q.space.obj k) := hR.kanComplex_obj
  refine ⟨fun a ↦ hK _, fun m l ↦ ?_⟩
  refine ((isDiscretelyFibrant_direction hR i k).isHomotopyPullback_iff (fun a ↦ hK _) m l).2 ?_
  intro A B ρ hρ
  refine ⟨fun {a b} w ↦ ?_⟩
  let X := Z.direction i k
  let Y := Q.space.direction i k
  let G : Y ⟶ X := Q.directionι i k
  have hs := ((isDiscretelyFibrant_direction hZ i k).isHomotopyPullback_iff hC.isKan m l).1
    (hC.segal m l)
  obtain ⟨v, hv, hv₁, hv₂⟩ := exists_lift_pullback hs hρ (u := a ≫ G.app _)
    (a := b ≫ pullback.fst _ _ ≫ G.app (op ⦋m⦌)) (b := b ≫ pullback.snd _ _ ≫ G.app (op ⦋l⦌))
    (by
      simp only [Category.assoc]
      rw [← G.naturality, ← G.naturality, pullback.condition_assoc])
    (by
      have := (w.w =≫ pullback.fst _ _) =≫ G.app _
      simp only [Category.assoc, pairMap, pullback.lift_fst] at this
      rw [Category.assoc, ← G.naturality]
      exact this)
    (by
      have := (w.w =≫ pullback.snd _ _) =≫ G.app _
      simp only [Category.assoc, pairMap, pullback.lift_snd] at this
      rw [Category.assoc, ← G.naturality]
      exact this)
  let v' : B ⟶ Y _⦋m + l⦌ := componentsLift _ v fun x ↦ by
    refine hQ i k m l _ ?_ ?_
    · have := π₀_mk_mem_of_componentsSubcomplex _ ((b ≫ pullback.fst _ _).app (op ⦋0⦌) x)
      refine (SSet.mapπ₀_mk _ _).trans (?_ : _ = _) ▸ this
      exact congrArg (fun φ : B ⟶ X _⦋m⦌ ↦ SSet.π₀.mk (φ.app (op ⦋0⦌) x)) hv₁
    · have := π₀_mk_mem_of_componentsSubcomplex _ ((b ≫ pullback.snd _ _).app (op ⦋0⦌) x)
      refine (SSet.mapπ₀_mk _ _).trans (?_ : _ = _) ▸ this
      exact congrArg (fun φ : B ⟶ X _⦋l⦌ ↦ SSet.π₀.mk (φ.app (op ⦋0⦌) x)) hv₂
  have hv' : v' ≫ G.app _ = v := componentsLift_ι _ _ _
  have hmono : ∀ p, Mono (G.app p) := fun p ↦
    inferInstanceAs (Mono (componentsSubcomplex _ _).ι)
  refine CommSq.HasLift.mk' ⟨v', ?_, ?_⟩
  · rw [← cancel_mono (G.app _), Category.assoc, hv', hv]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, spineMap, pairMap, pullback.lift_fst, ← cancel_mono (G.app _),
        Category.assoc, G.naturality, reassoc_of% hv', hv₁, Category.assoc]
    · rw [Category.assoc, spineMap, pairMap, pullback.lift_snd, ← cancel_mono (G.app _),
        Category.assoc, G.naturality, reassoc_of% hv', hv₂, Category.assoc]

/-- A direction of the chosen components is complete if the ambient one is. -/
theorem isCompleteSegalSpace_direction (hQ : Q.IsSegalClosed) (i : Fin n) (k : MultiSimplex n)
    (hC : (Z.direction i k).IsCompleteSegalSpace) :
    (Q.space.direction i k).IsCompleteSegalSpace := by
  refine ⟨Q.isSegalSpace_direction hZ hQ i k hC.toIsSegalSpace, ?_⟩
  have hK : ∀ k, SSet.KanComplex (Q.space.obj k) :=
    (Q.isInjectivelyFibrant_space hZ).kanComplex_obj
  let X := Z.direction i k
  let Y := Q.space.direction i k
  let G : Y ⟶ X := Q.directionι i k
  let ι := Y.invertibleEdges.ι
  have hσ : ∀ W : SimplicialSpace.{u}, (W.σ 0 : W _⦋0⦌ ⟶ W _⦋1⦌) = W.degeneracy ⦋1⦌ := fun W ↦
    congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ W.map φ.op) (Subsingleton.elim _ _)
  have hι : Y.toInvertibleEdges ≫ ι = Y.degeneracy ⦋1⦌ :=
    (SSet.Subcomplex.lift_ι _ _).trans (hσ Y)
  refine IsWeakEquivalence.of_isHomotopic (g := ι ≫ Y.vertex ⦋1⦌ 0) (IsHomotopic.of_eq ?_) ?_
  · rw [reassoc_of% hι]
    exact Y.degeneracy_vertex _ 0
  · have : SSet.KanComplex (Y _⦋1⦌) := hK _
    refine isHomotopic_of_comp_ι ?_
    change IsHomotopic (((ι ≫ Y.vertex ⦋1⦌ 0) ≫ Y.toInvertibleEdges) ≫ ι) (𝟙 _ ≫ ι)
    rw [Category.assoc, hι, Category.id_comp]
    refine @isHomotopic_of_comp_ι _ _ (hZ.kanComplex_obj _) _ _ _ ?_
    let e := componentsLift X.invertibleClasses (ι ≫ G.app (op ⦋1⦌)) fun x ↦ by
      obtain ⟨f, hf, hf'⟩ := π₀_mk_mem_of_componentsSubcomplex _ x
      refine ⟨_, ?_, hf'.map G⟩
      have := congrArg (SSet.mapπ₀ (G.app (op ⦋1⦌))) hf
      rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    have he : IsHomotopic (ι ≫ G.app (op ⦋1⦌))
        ((ι ≫ G.app (op ⦋1⦌)) ≫ X.vertex ⦋1⦌ 0 ≫ X.degeneracy ⦋1⦌) := by
      have he := (hC.isHomotopic_invertibleEdges 0).precomp e
      change IsHomotopic (e ≫ (componentsSubcomplex _ X.invertibleClasses).ι)
        (e ≫ (componentsSubcomplex _ X.invertibleClasses).ι ≫ _) at he
      rwa [componentsLift_ι, componentsLift_ι_assoc] at he
    refine (IsHomotopic.of_eq ?_).trans he.symm
    change ((ι ≫ Y.vertex ⦋1⦌ 0) ≫ Y.degeneracy ⦋1⦌) ≫ G.app _ =
      (ι ≫ G.app _) ≫ X.vertex ⦋1⦌ 0 ≫ X.degeneracy ⦋1⦌
    simp only [Category.assoc]
    rw [G.naturality, G.naturality_assoc]

/-- The chosen components of a complete `n`-fold Segal space form one if halves determine
membership. -/
theorem isCompleteNFoldSegalSpace_space (hC : Z.IsCompleteNFoldSegalSpace) (hQ : Q.IsSegalClosed) :
    Q.space.IsCompleteNFoldSegalSpace := by
  have hK : ∀ k, SSet.KanComplex (Q.space.obj k) :=
    (Q.isInjectivelyFibrant_space hZ).kanComplex_obj
  refine
    { isKan := hK
      isSegal := fun i k ↦ Q.isSegalSpace_direction hZ hQ i k (hC.isSegal i k)
      essentiallyConstant := fun i k hk ↦ ?_
      isComplete := fun i k hk ↦
        Q.isCompleteSegalSpace_direction hZ hQ i k (hC.isComplete i k hk) }
  have := hC.isKan
  refine isWeakEquivalence_componentsLift (hC.essentiallyConstant i k hk) (fun c ↦ ?_)
    (Q.ι.naturality (toZeroAbove i k).op)
  refine ⟨fun hc ↦ Q.map_mem _ hc, fun hc ↦ ?_⟩
  have := Q.map_mem (fromZeroAbove i k) hc
  rwa [← SSet.mapπ₀_comp_apply, ← Z.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id,
    Z.map_id, SSet.mapπ₀_id_apply] at this

omit hZ

/-- The components all whose restrictions to given indices lie in given components. -/
def ofShapes {A : Type*} (J : A → MultiSimplex n)
    (P : ∀ a, Set (SSet.π₀ (Z.obj (op (J a))))) : ClosedComponents Z where
  carrier j := {c | ∀ (a : A) (θ : J a ⟶ j), SSet.mapπ₀ (Z.map θ.op) c ∈ P a}
  map_mem φ c hc a θ := by
    rw [← SSet.mapπ₀_comp_apply, ← Z.map_comp, ← op_comp]
    exact hc a (θ ≫ φ)

/-- The index with `[1]` in a direction is the value at `[1]` of that direction through it. -/
theorem eq_directionFunctor_obj {i : Fin n} {b : MultiSimplex n} {x : SimplexCategory}
    (h : b i = x) : b = (directionFunctor i b).obj x := funext fun j ↦ by
  by_cases hj : j = i
  · subst hj
    exact h.trans (directionFunctor_obj_self x).symm
  · exact (directionFunctor_obj_of_ne hj x).symm

/-- The inclusion of an index into the triangle of a direction through it as one of the edges. -/
def triangleEdge {i : Fin n} {b : MultiSimplex n} (h : b i = ⦋1⦌) (e : Fin 3) :
    b ⟶ (directionFunctor i b).obj ⦋2⦌ :=
  eqToHom (eq_directionFunctor_obj h) ≫ (directionFunctor i b).map (SimplexCategory.δ e)

/-- Components given by indices with entries `[0]` and `[1]` are closed under composition of
halves when, in each direction with entry `[1]`, they are closed under composition along
triangles. -/
theorem isSegalClosed_ofShapes {A : Type*} {J : A → MultiSimplex n}
    {P : ∀ a, Set (SSet.π₀ (Z.obj (op (J a))))} (hJ : ∀ a i, (J a i).len ≤ 1)
    (hP : ∀ a i (h : J a i = ⦋1⦌) (d : SSet.π₀ (Z.obj (op ((directionFunctor i (J a)).obj ⦋2⦌)))),
      SSet.mapπ₀ (Z.map (triangleEdge h 2).op) d ∈ P a →
      SSet.mapπ₀ (Z.map (triangleEdge h 0).op) d ∈ P a →
      SSet.mapπ₀ (Z.map (triangleEdge h 1).op) d ∈ P a) :
    (ofShapes J P).IsSegalClosed := by
  intro i k m l c hf hb a θ
  let F := directionFunctor i k
  let g : OtherCoordinates i k (J a) := fun j ↦
    θ j.1 ≫ eqToHom (directionFunctor_obj_of_ne j.2 _)
  let μ : J a i ⟶ (⦋m + l⦌ : SimplexCategory) := θ i ≫ eqToHom (directionFunctor_obj_self _)
  have hθ : θ = mixMap i k g ≫ F.map μ := by
    funext j
    change θ j = mixMap i k g j ≫ F.map μ j
    by_cases hj : j = i
    · subst hj
      rw [mixMap, dif_pos rfl, directionFunctor_map_self]
      simp [μ]
    · rw [mixMap, dif_neg hj, directionFunctor_map_of_ne hj]
      simp [g]
  have front : ∀ {b : MultiSimplex n} (a' : A) (η : J a' ⟶ b)
      (χ : b ⟶ F.obj ⦋m⦌), SSet.mapπ₀ (Z.map (η ≫ χ ≫ F.map (frontIncl m l)).op) c ∈ P a' :=
    fun a' η χ ↦ by
      rw [← Category.assoc, op_comp, Z.map_comp, SSet.mapπ₀_comp_apply]
      exact hf a' (η ≫ χ)
  have back : ∀ {b : MultiSimplex n} (a' : A) (η : J a' ⟶ b)
      (χ : b ⟶ F.obj ⦋l⦌), SSet.mapπ₀ (Z.map (η ≫ χ ≫ F.map (backIncl m l)).op) c ∈ P a' :=
    fun a' η χ ↦ by
      rw [← Category.assoc, op_comp, Z.map_comp, SSet.mapπ₀_comp_apply]
      exact hb a' (η ≫ χ)
  by_cases h₁ : ∀ x, (μ.toOrderHom x : ℕ) ≤ m
  · let χ : J a i ⟶ (⦋m⦌ : SimplexCategory) := SimplexCategory.Hom.mk
      ⟨fun x ↦ ⟨μ.toOrderHom x, Nat.lt_succ_of_le (h₁ x)⟩, fun _ _ h ↦ μ.toOrderHom.monotone h⟩
    have : μ = χ ≫ frontIncl m l := by ext x; rfl
    rw [hθ, this, F.map_comp]
    exact front a (mixMap i k g) (F.map χ)
  by_cases h₂ : ∀ x, m ≤ (μ.toOrderHom x : ℕ)
  · let χ : J a i ⟶ (⦋l⦌ : SimplexCategory) := SimplexCategory.Hom.mk
      ⟨fun x ↦ ⟨μ.toOrderHom x - m, by
          have : (μ.toOrderHom x : ℕ) < m + l + 1 := (μ.toOrderHom x).isLt
          show _ < l + 1
          omega⟩,
        fun x y h ↦ Nat.sub_le_sub_right (μ.toOrderHom.monotone h) m⟩
    have : μ = χ ≫ backIncl m l := by
      ext x
      exact (Nat.add_sub_cancel' (h₂ x)).symm
    rw [hθ, this, F.map_comp]
    exact back a (mixMap i k g) (F.map χ)
  -- the edge passes over the common vertex
  have h : J a i = ⦋1⦌ := by
    refine SimplexCategory.ext (le_antisymm (hJ a i) (Nat.one_le_iff_ne_zero.2 fun h₀ ↦ ?_))
    have hx : ∀ x y : Fin ((J a i).len + 1), x = y := fun x y ↦ Fin.ext (by
      have := x.isLt; have := y.isLt; omega)
    simp only [not_forall, not_le] at h₁ h₂
    obtain ⟨x, hx₁⟩ := h₁
    obtain ⟨y, hy₁⟩ := h₂
    rw [hx x y] at hx₁
    omega
  let ν : (⦋1⦌ : SimplexCategory) ⟶ ⦋m + l⦌ := eqToHom h.symm ≫ μ
  have hμ : μ = eqToHom h ≫ ν := by simp [ν]
  have hv : ∀ {P : ℕ → Prop}, (¬ ∀ x, P (μ.toOrderHom x : ℕ)) →
      ¬ ∀ x, P (ν.toOrderHom x : ℕ) := by
    intro P hP hν
    refine hP fun x ↦ ?_
    rw [hμ]
    exact hν _
  have hν := ν.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have hν₁ : m < (ν.toOrderHom 1 : ℕ) := by
    by_contra hc
    refine hv (P := (· ≤ m)) h₁ fun x ↦ ?_
    fin_cases x
    · exact (Fin.le_def.1 hν).trans (not_lt.1 hc)
    · exact not_lt.1 hc
  have hν₀ : (ν.toOrderHom 0 : ℕ) < m := by
    by_contra hc
    refine hv (P := (m ≤ ·)) h₂ fun x ↦ ?_
    fin_cases x
    · exact not_lt.1 hc
    · exact (not_lt.1 hc).trans (Fin.le_def.1 hν)
  let τ : (⦋2⦌ : SimplexCategory) ⟶ ⦋m + l⦌ := SimplexCategory.Hom.mk
    ⟨![ν.toOrderHom 0, ⟨m, by omega⟩, ν.toOrderHom 1], Fin.monotone_iff_le_succ.2 fun x ↦ by
      fin_cases x
      · exact hν₀.le
      · exact hν₁.le⟩
  let F' := directionFunctor i (J a)
  let ψ : ∀ b, F'.obj b ⟶ F.obj b := fun b ↦
    mixMap i k (fun j ↦ eqToHom (directionFunctor_obj_of_ne j.2 b) ≫ g j) ≫
      F.map (eqToHom (directionFunctor_obj_self b))
  have hψ : ∀ {b b' : SimplexCategory} (φ : b ⟶ b'), F'.map φ ≫ ψ b' = ψ b ≫ F.map φ :=
    fun {b b'} φ ↦ by
      funext j
      change F'.map φ j ≫ ψ b' j = ψ b j ≫ F.map φ j
      by_cases hj : j = i
      · subst hj
        change _ ≫ mixMap j k _ j ≫ F.map _ j = (mixMap j k _ j ≫ F.map _ j) ≫ F.map φ j
        simp only [F, F', mixMap, dif_pos, directionFunctor_map_self]
        simp
      · change _ ≫ mixMap i k _ j ≫ F.map _ j = (mixMap i k _ j ≫ F.map _ j) ≫ F.map φ j
        simp only [F, F', mixMap, dif_neg hj, directionFunctor_map_of_ne hj]
        simp
  have hη : mixMap i k g ≫ F.map (eqToHom h) = eqToHom (eq_directionFunctor_obj h) ≫ ψ _ := by
    funext j
    change mixMap i k g j ≫ F.map (eqToHom h) j = eqToHom (eq_directionFunctor_obj h) j ≫ ψ _ j
    by_cases hj : j = i
    · subst hj
      change _ = _ ≫ mixMap j k _ j ≫ F.map _ j
      simp only [F, mixMap, dif_pos, directionFunctor_map_self]
      simp
    · change _ = _ ≫ mixMap i k _ j ≫ F.map _ j
      simp only [F, mixMap, dif_neg hj, directionFunctor_map_of_ne hj]
      simp [g]
  have hedge : ∀ e, triangleEdge h e ≫ ψ _ ≫ F.map τ =
      eqToHom (eq_directionFunctor_obj h) ≫ ψ _ ≫ F.map (SimplexCategory.δ e ≫ τ) := fun e ↦ by
    rw [triangleEdge, Category.assoc, reassoc_of% hψ, F.map_comp]
  have hd : ∀ e, SSet.mapπ₀ (Z.map (triangleEdge h e).op)
      (SSet.mapπ₀ (Z.map (ψ _ ≫ F.map τ).op) c) = SSet.mapπ₀ (Z.map
        (eqToHom (eq_directionFunctor_obj h) ≫ ψ _ ≫ F.map (SimplexCategory.δ e ≫ τ)).op) c :=
    fun e ↦ by rw [← SSet.mapπ₀_comp_apply, ← Z.map_comp, ← op_comp, hedge]
  have key := hP a i h (SSet.mapπ₀ (Z.map (ψ _ ≫ F.map τ).op) c)
  rw [hd, hd, hd] at key
  have e₁ : SimplexCategory.δ 1 ≫ τ = ν := by
    ext x; fin_cases x <;> rfl
  rw [e₁] at key
  rw [hθ, hμ, F.map_comp, reassoc_of% hη]
  refine key ?_ ?_
  · let χ : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
      ⟨![⟨ν.toOrderHom 0, Nat.lt_succ_of_lt hν₀⟩, Fin.last m], Fin.monotone_iff_le_succ.2
        fun x ↦ by fin_cases x; exact Fin.le_last _⟩
    have : SimplexCategory.δ 2 ≫ τ = χ ≫ frontIncl m l := by ext x; fin_cases x <;> rfl
    rw [this, F.map_comp, ← Category.assoc (ψ _), ← Category.assoc (eqToHom _),
      op_comp, Z.map_comp, SSet.mapπ₀_comp_apply]
    exact hf a _
  · let χ : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌ := SimplexCategory.Hom.mk
      ⟨![0, ⟨ν.toOrderHom 1 - m, by
          have : (ν.toOrderHom 1 : ℕ) < m + l + 1 := (ν.toOrderHom 1).isLt
          show _ < l + 1
          omega⟩], Fin.monotone_iff_le_succ.2 fun x ↦ by fin_cases x; exact Fin.zero_le _⟩
    have : SimplexCategory.δ 0 ≫ τ = χ ≫ backIncl m l := by
      ext x; fin_cases x
      · rfl
      · exact (Nat.add_sub_cancel' hν₁.le).symm
    rw [this, F.map_comp, ← Category.assoc (ψ _), ← Category.assoc (eqToHom _),
      op_comp, Z.map_comp, SSet.mapπ₀_comp_apply]
    exact hb a _

end ClosedComponents

end Canon.MultiSimplicialSpace
