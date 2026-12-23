/-
Gluings of two pieces along a common face, and disjoint unions of gluings.
-/
import Canon.BlobComplex.Manifold

/-!
# Building gluings

* `ChainFactorization.BlobGluing.union`: two pieces that cover a manifold and meet in a common
  face give a gluing of their disjoint union to it.
* `ChainFactorization.BlobGluing.sum`: the disjoint union of two gluings.
-/

open Set Topology

noncomputable section

namespace ChainFactorization.BlobGluing

open BlobComplex

variable {k : ℕ}

/-- Pieces `P` and `Q` of `W` that cover it and meet exactly in the face `S` glue to `W`. -/
def union {P Q W : Manifold (k + 1)} {S : Manifold k} (i : C(P, W)) (j : C(Q, W))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hcover : ∀ w, w ∈ range i ∨ w ∈ range j)
    (a : C(S, P.boundary)) (b : C(S, Q.boundary)) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ p, i (a p).1 = j (b p).1)
    (hmeet : ∀ x y, i x = j y → ∃ p, x = (a p).1 ∧ y = (b p).1) : Gluing (P.sum Q) W where
  seam := S
  fst := (⟨fun x : P.boundary => ⟨Sum.inl x.1, (Manifold.inl_mem_boundarySet x.1).2 x.2⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩ :
      C(P.boundary, (P.sum Q).boundary)).comp a
  snd := (⟨fun y : Q.boundary => ⟨Sum.inr y.1, (Manifold.inr_mem_boundarySet y.1).2 y.2⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩ :
      C(Q.boundary, (P.sum Q).boundary)).comp b
  fst_injective p q h := ha (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  snd_injective p q h := hb (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
  disjoint_range := disjoint_left.2 fun _ hp hq => by
    obtain ⟨_, rfl⟩ := hp
    obtain ⟨_, h⟩ := hq
    exact Sum.inr_ne_inl (congrArg Subtype.val h)
  proj := ⟨Sum.elim i j, continuous_sumElim.2 ⟨i.continuous, j.continuous⟩⟩
  proj_surjective w := (hcover w).elim (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩)
    fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
  proj_eq_iff x y := by
    refine ⟨fun h => ?_, ?_⟩
    · rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (hi h))
      · obtain ⟨p, hx, hy⟩ := hmeet x y h
        exact Or.inr ⟨p, Or.inl ⟨congrArg Sum.inl hx, congrArg Sum.inr hy⟩⟩
      · obtain ⟨p, hy, hx⟩ := hmeet y x h.symm
        exact Or.inr ⟨p, Or.inr ⟨congrArg Sum.inr hx, congrArg Sum.inl hy⟩⟩
      · exact Or.inl (congrArg Sum.inr (hj h))
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, hab p, (hab p).symm]

/-- The disjoint union of two gluings. -/
def sum {X W Y V : Manifold (k + 1)} (g : Gluing X W) (g' : Gluing Y V) :
    Gluing (X.sum Y) (W.sum V) where
  seam := g.seam.sum g'.seam
  fst := (⟨Manifold.boundarySum X Y, (Manifold.boundarySum X Y).continuous⟩ :
      C(X.boundary.sum Y.boundary, (X.sum Y).boundary)).comp
    ⟨Sum.map g.fst g'.fst, g.fst.continuous.sumMap g'.fst.continuous⟩
  snd := (⟨Manifold.boundarySum X Y, (Manifold.boundarySum X Y).continuous⟩ :
      C(X.boundary.sum Y.boundary, (X.sum Y).boundary)).comp
    ⟨Sum.map g.snd g'.snd, g.snd.continuous.sumMap g'.snd.continuous⟩
  fst_injective := (Manifold.boundarySum X Y).injective.comp
    (g.fst_injective.sumMap g'.fst_injective)
  snd_injective := (Manifold.boundarySum X Y).injective.comp
    (g.snd_injective.sumMap g'.snd_injective)
  disjoint_range := disjoint_left.2 fun _ hp hq => by
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, h⟩ := hq
    have h := (Manifold.boundarySum X Y).injective h
    rcases p with p | p <;> rcases q with q | q
    · exact disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, Sum.inl.inj h⟩
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact disjoint_left.1 g'.disjoint_range ⟨p, rfl⟩ ⟨q, Sum.inr.inj h⟩
  proj := ⟨Sum.map g.proj g'.proj, g.proj.continuous.sumMap g'.proj.continuous⟩
  proj_surjective := g.proj_surjective.sumMap g'.proj_surjective
  proj_eq_iff x y := by
    refine ⟨fun h => ?_, ?_⟩
    · rcases x with x | x <;> rcases y with y | y
      · rcases (g.proj_eq_iff x y).1 (Sum.inl.inj h) with h | ⟨p, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact Or.inl (congrArg Sum.inl h)
        · exact Or.inr ⟨Sum.inl p, Or.inl ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂⟩⟩
        · exact Or.inr ⟨Sum.inl p, Or.inr ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂⟩⟩
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · rcases (g'.proj_eq_iff x y).1 (Sum.inr.inj h) with h | ⟨p, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact Or.inl (congrArg Sum.inr h)
        · exact Or.inr ⟨Sum.inr p, Or.inl ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂⟩⟩
        · exact Or.inr ⟨Sum.inr p, Or.inr ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂⟩⟩
    · rintro (rfl | ⟨p | p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact congrArg Sum.inl ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))
      · exact congrArg Sum.inl ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩))
      · exact congrArg Sum.inr ((g'.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))
      · exact congrArg Sum.inr ((g'.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩))

end ChainFactorization.BlobGluing

end
