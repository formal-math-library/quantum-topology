import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Spaces of chains of morphisms with given objects

For objects `x 0, …, x a` the space of chains is the strict fibre of the level `a` in the first
direction over their degeneracies, a multi-simplicial space in the other directions; restriction
along maps of ordinals is strictly functorial.

## Main definitions

* `Canon.MultiSimplicialSpace.chainSpace`, `chainRestrict`, `chainArrow`.
-/

open CategoryTheory Opposite Simplicial

namespace Canon.MultiSimplicialSpace

/-- The inclusion of the interval of length `d` starting at `i`. -/
def segment {a : ℕ} (i d : ℕ) (h : i + d ≤ a) :
    (⦋d⦌ : SimplexCategory) ⟶ ⦋a⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ ⟨i + j, by
      have := j.is_le; simp only [SimplexCategory.len_mk] at *; omega⟩,
    fun _ _ hj ↦ Nat.add_le_add_left hj i⟩

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)} {a b c : SimplexCategory}

/-- The simplices of the level `a` at `k` whose vertices are the degenerate objects `x i`. -/
def chainSubcomplex (x : Fin (a.len + 1) → X.Object) (k : MultiSimplex n) :
    ((X.slice.obj (op a)).obj (op k)).Subcomplex where
  obj l := {σ | ∀ i, ((X.slice.map (SimplexCategory.const ⦋0⦌ a i).op).app (op k)).app l σ ∈
    (SSet.Subcomplex.ofSimplex (objectSimplex (x i) k)).obj l}
  map {l l'} f σ hσ i := by
    rw [NatTrans.naturality_apply]
    exact (SSet.Subcomplex.ofSimplex _).map f (hσ i)

/-- The chain condition: each vertex is the degeneracy of the given object. -/
theorem mem_chainSubcomplex_iff (x : Fin (a.len + 1) → X.Object) (k : MultiSimplex n)
    {l : SimplexCategoryᵒᵖ} (σ : ((X.slice.obj (op a)).obj (op k)).obj l) :
    σ ∈ (chainSubcomplex x k).obj l ↔ ∀ i,
      ((X.slice.map (SimplexCategory.const ⦋0⦌ a i).op).app (op k)).app l σ =
        ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (objectSimplex (x i) k) := by
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, h.symm⟩⟩
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain rfl : f = SimplexCategory.const l.unop ⦋0⦌ 0 := Subsingleton.elim _ _
  exact hf.symm

/-- A map in the other indices preserves chains. -/
theorem chainSubcomplex_le_preimage (x : Fin (a.len + 1) → X.Object) {k k' : MultiSimplex n}
    (g : k' ⟶ k) :
    chainSubcomplex x k ≤ (chainSubcomplex x k').preimage ((X.slice.obj (op a)).map g.op) := by
  intro l σ hσ
  refine (mem_chainSubcomplex_iff x k' _).2 fun i ↦ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((X.slice.map (SimplexCategory.const ⦋0⦌ a i).op).naturality g.op) l) σ).trans ?_
  refine (congrArg (((X.slice.obj (op ⦋0⦌)).map g.op).app l)
    ((mem_chainSubcomplex_iff x k σ).1 hσ i)).trans ?_
  rw [← objectSimplex_map (x i) g]
  exact NatTrans.naturality_apply ((X.slice.obj (op ⦋0⦌)).map g.op) _ _

/-- The space of chains through the objects `x 0, …, x a`: the strict fibre of the level `a` in
the first direction over their degeneracies. -/
def chainSpace (x : Fin (a.len + 1) → X.Object) : MultiSimplicialSpace.{0} n where
  obj k := chainSubcomplex x k.unop
  map {k k'} g := SSet.Subcomplex.lift
    ((chainSubcomplex x k.unop).ι ≫ (X.slice.obj (op a)).map g)
    (fun _ ↦ by rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact chainSubcomplex_le_preimage x g.unop _ hσ)
  map_id k := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((X.slice.obj (op a)).map_id k) m) σ.1
  map_comp f g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.slice.obj (op a)).map_comp f g) m) σ.1

/-- The inclusion of the chains. -/
def chainι (x : Fin (a.len + 1) → X.Object) : chainSpace x ⟶ X.slice.obj (op a) where
  app k := (chainSubcomplex x k.unop).ι

instance (x : Fin (a.len + 1) → X.Object) : Mono (chainι x) :=
  have : ∀ k, Mono ((chainι x).app k) := fun k ↦
    inferInstanceAs (Mono (chainSubcomplex x k.unop).ι)
  NatTrans.mono_of_mono_app _

/-- Restriction of chains along a map of ordinals. -/
def chainRestrict (θ : b ⟶ a) (x : Fin (a.len + 1) → X.Object) :
    chainSpace x ⟶ chainSpace (x ∘ θ.toOrderHom) where
  app k := SSet.Subcomplex.lift ((chainι x).app k ≫ (X.slice.map θ.op).app k) (by
    rintro l _ ⟨⟨σ, hσ⟩, rfl⟩ i
    change ((X.slice.map θ.op ≫ X.slice.map (SimplexCategory.const ⦋0⦌ b i).op).app k).app l σ ∈ _
    rw [← X.slice.map_comp, ← op_comp, SimplexCategory.const_comp]
    exact hσ _)
  naturality k k' g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((X.slice.map θ.op).naturality g) m) σ.1

@[reassoc (attr := simp)]
theorem chainRestrict_ι (θ : b ⟶ a) (x : Fin (a.len + 1) → X.Object) :
    chainRestrict θ x ≫ chainι (x ∘ θ.toOrderHom) = chainι x ≫ X.slice.map θ.op :=
  rfl

/-- The edge of a chain along a map from `[1]`, as a morphism. -/
def chainArrow (e : ⦋1⦌ ⟶ a) (x : Fin (a.len + 1) → X.Object) :
    chainSpace x ⟶ Hom (x (e.toOrderHom 0)) (x (e.toOrderHom 1)) where
  app k := SSet.Subcomplex.lift ((chainι x).app k ≫ (X.slice.map e.op).app k) (by
    rintro l _ ⟨⟨σ, hσ⟩, rfl⟩
    have key : ∀ (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (i : Fin 2), θ.toOrderHom 0 = i →
        ((X.slice.map θ.op).app k).app l (((X.slice.map e.op).app k).app l σ) ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex (x (e.toOrderHom i)) k.unop)).obj l :=
      fun θ i h ↦ by
        change ((X.slice.map e.op ≫ X.slice.map θ.op).app k).app l σ ∈ _
        rw [← X.slice.map_comp, ← op_comp, show θ ≫ e = SimplexCategory.const ⦋0⦌ a
          (e.toOrderHom i) by rw [← h]; ext j; fin_cases j; rfl]
        exact hσ _
    exact ⟨key (SimplexCategory.δ 1) 0 rfl, key (SimplexCategory.δ 0) 1 rfl⟩)
  naturality k k' g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.slice.map e.op).naturality g) m) σ.1

@[reassoc (attr := simp)]
theorem chainArrow_ι (e : ⦋1⦌ ⟶ a) (x : Fin (a.len + 1) → X.Object) :
    chainArrow e x ≫ homι (x (e.toOrderHom 0)) (x (e.toOrderHom 1)) =
      chainι x ≫ X.slice.map e.op :=
  rfl

/-- The first part of a covering of `[p + r + l]` by two intervals overlapping in one of length
`r`. -/
abbrev frontPart (p r l : ℕ) : (⦋p + r⦌ : SimplexCategory) ⟶ ⦋p + r + l⦌ :=
  segment 0 (p + r) (by omega)

/-- The second part of that covering. -/
abbrev backPart (p r l : ℕ) : (⦋r + l⦌ : SimplexCategory) ⟶ ⦋p + r + l⦌ :=
  segment p (r + l) (by omega)

/-- The overlap in the first part. -/
abbrev frontOverlap (p r : ℕ) : (⦋r⦌ : SimplexCategory) ⟶ ⦋p + r⦌ :=
  segment p r le_rfl

/-- The overlap in the second part. -/
abbrev backOverlap (r l : ℕ) : (⦋r⦌ : SimplexCategory) ⟶ ⦋r + l⦌ :=
  segment 0 r (by omega)

end Canon.MultiSimplicialSpace
