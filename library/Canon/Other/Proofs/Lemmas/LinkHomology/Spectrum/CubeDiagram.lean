import Canon.Other.Proofs.LinkHomology.Spectrum.DiagramRefinement
import Canon.Other.Proofs.LinkHomology.Spectrum.Refinement
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Order.OrderDual

/-!
# Cube functors as diagrams on the cube category

The cube category is the poset `(CubeVertex n)ᵒᵈ`. A cube functor, recorded on non-identity
morphisms, extends by identity spans to a diagram on this category, and a spatial refinement of
that diagram restricts to one of the cube functor.
-/

namespace Canon

namespace LinkHomology

open CategoryTheory

variable {n : ℕ}

namespace BurnsideCubeFunctor

/-- The span of the morphism from `u` down to `v` in the extension of a cube functor: the
identity span if `v = u` and the recorded one if `v < u`. -/
inductive DiagramHom (F : BurnsideCubeFunctor n) (u v : CubeVertex n) : Type
  | id (h : v = u) (a : F.obj u)
  | step (h : v < u) (a : F.hom u v h)

namespace DiagramHom

variable {F : BurnsideCubeFunctor n} {u v w x : CubeVertex n}

/-- The source leg. -/
def src : DiagramHom F u v → F.obj u
  | .id _ a => a
  | .step _ a => F.src a

/-- The target leg. -/
def tgt : DiagramHom F u v → F.obj v
  | .id h a => h ▸ a
  | .step _ a => F.tgt a

/-- The composite of two labels with matching ends. -/
def compose : (q : DiagramHom F v w) → (p : DiagramHom F u v) → q.src = p.tgt → DiagramHom F u w
  | .id h _, p, _ => h ▸ p
  | .step h b, .id h' _, _ => h' ▸ .step h b
  | .step h b, .step h' a, e => .step (h.trans h') (F.comp h' h ⟨(b, a), e⟩)

theorem src_compose (q : DiagramHom F v w) (p : DiagramHom F u v) (e : q.src = p.tgt) :
    (compose q p e).src = p.src := by
  cases q with
  | id h b => cases h; rfl
  | step h b =>
    cases p with
    | id h' a => cases h'; exact e
    | step h' a => exact F.src_comp h' h ⟨(b, a), e⟩

theorem tgt_compose (q : DiagramHom F v w) (p : DiagramHom F u v) (e : q.src = p.tgt) :
    (compose q p e).tgt = q.tgt := by
  cases q with
  | id h b => cases h; exact e.symm
  | step h b =>
    cases p with
    | id h' a => cases h'; rfl
    | step h' a => exact F.tgt_comp h' h ⟨(b, a), e⟩

theorem compose_assoc (r : DiagramHom F w x) (q : DiagramHom F v w) (p : DiagramHom F u v)
    (hqp : q.src = p.tgt) (hrq : r.src = q.tgt) :
    compose (compose r q hrq) p ((src_compose r q hrq).trans hqp) =
      compose r (compose q p hqp) (hrq.trans (tgt_compose q p hqp).symm) := by
  cases r with
  | id h c => cases h; rfl
  | step h c =>
    cases q with
    | id h' b => cases h'; rfl
    | step h' b =>
      cases p with
      | id h'' a => cases h''; rfl
      | step h'' a => exact congrArg _ (F.comp_assoc h'' h' h a b c hqp hrq)

theorem le (p : DiagramHom F u v) : v ≤ u := by
  cases p with
  | id h a => exact h.le
  | step h a => exact h.le

theorem bijective_compose (hvu : v ≤ u) (hwv : w ≤ v) :
    Function.Bijective fun p : {p : DiagramHom F v w × DiagramHom F u v // p.1.src = p.2.tgt} =>
      compose p.1.1 p.1.2 p.2 := by
  constructor
  · rintro ⟨⟨q, p⟩, e⟩ ⟨⟨q', p'⟩, e'⟩ heq
    cases q with
    | id h b =>
      cases h
      cases q' with
      | id h' b' =>
        dsimp only [compose] at heq
        subst heq
        cases (e.trans e'.symm : b = b')
        rfl
      | step h' _ => exact absurd h' (lt_irrefl _)
    | step h b =>
      cases q' with
      | id h' b' => exact absurd h' h.ne
      | step h' b' =>
        cases p with
        | id h₁ a =>
          cases h₁
          cases p' with
          | id h₂ a' =>
            dsimp only [compose] at heq
            cases heq
            cases (e.symm.trans e' : a = a')
            rfl
          | step h₂ _ => exact absurd h₂ (lt_irrefl _)
        | step h₁ a =>
          cases p' with
          | id h₂ _ => exact absurd h₂ h₁.ne
          | step h₂ a' =>
            simp only [compose, DiagramHom.step.injEq, EmbeddingLike.apply_eq_iff_eq]
              at heq
            obtain ⟨rfl, rfl⟩ := heq
            rfl
  · intro r
    rcases hwv.eq_or_lt with rfl | hwv
    · exact ⟨⟨(.id rfl r.tgt, r), rfl⟩, rfl⟩
    rcases hvu.eq_or_lt with rfl | hvu
    · cases r with
      | id h _ => exact absurd h hwv.ne
      | step h a => exact ⟨⟨(.step h a, .id rfl (F.src a)), rfl⟩, rfl⟩
    cases r with
    | id h _ => exact absurd h (hwv.trans hvu).ne
    | step h a =>
      refine ⟨⟨(.step hwv ((F.comp hvu hwv).symm a).1.1,
        .step hvu ((F.comp hvu hwv).symm a).1.2), ((F.comp hvu hwv).symm a).2⟩, ?_⟩
      exact congrArg (step h) ((F.comp hvu hwv).apply_symm_apply a)

instance instFinite (F : BurnsideCubeFunctor n) (u v : CubeVertex n) :
    Finite (DiagramHom F u v) :=
  have : Finite (PLift (v = u)) := Finite.of_subsingleton
  have : Finite (PLift (v < u)) := Finite.of_subsingleton
  Finite.of_surjective
    (fun s : (PLift (v = u) × F.obj u) ⊕ Σ h : PLift (v < u), F.hom u v h.down =>
      s.elim (fun p => .id p.1.down p.2) fun p => .step p.1.down p.2)
    fun p => by
      cases p with
      | id h a => exact ⟨.inl (⟨h⟩, a), rfl⟩
      | step h a => exact ⟨.inr ⟨⟨h⟩, a⟩, rfl⟩

end DiagramHom

open DiagramHom in
/-- A cube functor as a diagram on the cube category, with identity spans on identities. -/
noncomputable def toBurnsideFunctor (F : BurnsideCubeFunctor n) :
    BurnsideFunctor (CubeVertex n)ᵒᵈ where
  obj v := F.obj (OrderDual.ofDual v)
  hom {x y} _ := DiagramHom F (OrderDual.ofDual x) (OrderDual.ofDual y)
  finite_obj _ := F.finite_obj _
  finite_hom _ := inferInstance
  src := DiagramHom.src
  tgt := DiagramHom.tgt
  idEquiv _ :=
    { toFun := .id rfl
      invFun := DiagramHom.src
      left_inv := fun _ => rfl
      right_inv := fun p => by
        cases p with
        | id h a => rfl
        | step h a => exact absurd h (lt_irrefl _) }
  src_idEquiv _ _ := rfl
  tgt_idEquiv _ _ := rfl
  comp {_ _ _ f g _} _ := Equiv.ofBijective _ (bijective_compose (leOfHom f) (leOfHom g))
  src_comp _ p := src_compose _ _ p.2
  tgt_comp _ p := tgt_compose _ _ p.2
  comp_idEquiv_right a := by
    cases a with
    | id h a => cases h; rfl
    | step h a => rfl
  comp_idEquiv_left a := rfl
  comp_assoc _ _ _ _ a b c hab hbc := compose_assoc c b a hab hbc

end BurnsideCubeFunctor

/-- The morphism of the cube category from `u` down to `v`. -/
def cubeHom {u v : CubeVertex n} (h : v ≤ u) : OrderDual.toDual u ⟶ OrderDual.toDual v :=
  homOfLE h

/-- In the cube category a morphism is an identity only if its endpoints agree. -/
theorem isIdentityMorphism_iff {x y : (CubeVertex n)ᵒᵈ} (f : x ⟶ y) :
    IsIdentityMorphism f ↔ x = y :=
  ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩

/-- Chains of non-identity morphisms in the `n`-cube category have length at most `n`. -/
theorem hasChainsOfLengthAtMost_cube (n : ℕ) :
    HasChainsOfLengthAtMost (CubeVertex n)ᵒᵈ n := by
  classical
  intro l x f hf
  let wt : CubeVertex n → ℕ := fun v => (Finset.univ.filter fun i => v i = true).card
  have hwt : StrictMono wt := by
    intro v v' h
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hle j; rw [hj] at this; exact eq_top_iff.2 this
    · simpa [Bool.lt_iff, and_comm] using hi
  have hle : ∀ v, wt v ≤ n := fun v => (Finset.card_filter_le _ _).trans (by simp)
  have key : ∀ i : Fin (l + 1), wt (OrderDual.ofDual (x i)) + i ≤ n := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using hle _
    | succ i ih =>
      have hlt : OrderDual.ofDual (x i.succ) < OrderDual.ofDual (x i.castSucc) :=
        lt_of_le_of_ne (leOfHom (f i))
          fun h => hf i ((isIdentityMorphism_iff _).2 (congrArg OrderDual.toDual h).symm)
      have := hwt hlt
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      omega
  have := key (Fin.last l)
  simp only [Fin.val_last] at this
  omega

namespace IsChainBetween

/-- A chain of vertices as a chain of non-identity morphisms of the cube category. -/
def toMorphismChain {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w) : MorphismChain (cubeHom hc.1.le) m where
  obj i := OrderDual.toDual (c i)
  above i := cubeHom (hc.2.1 i).le
  below i := cubeHom (hc.2.2.1 i).le
  between {i j} h := cubeHom (hc.2.2.2 i j h).le
  above_below _ := Subsingleton.elim _ _
  above_between _ := Subsingleton.elim _ _
  between_below _ := Subsingleton.elim _ _
  between_between _ _ := Subsingleton.elim _ _
  not_isIdentity h := hc.1.ne' ((isIdentityMorphism_iff _).1 h)
  not_isIdentity_above i h := (hc.2.1 i).ne' ((isIdentityMorphism_iff _).1 h)
  not_isIdentity_below i h := (hc.2.2.1 i).ne' ((isIdentityMorphism_iff _).1 h)
  not_isIdentity_between {i j} hij h :=
    (hc.2.2.2 i j hij).ne' ((isIdentityMorphism_iff _).1 h)

end IsChainBetween

/-- A spatial refinement of the diagram of a cube functor restricts to one of the cube functor. -/
noncomputable def SpatialRefinement.ofDiagram {F : BurnsideCubeFunctor n} {k : ℕ}
    {hC : HasNoIdentityComposites (CubeVertex n)ᵒᵈ}
    (r : F.toBurnsideFunctor.SpatialRefinement hC k) : SpatialRefinement F k where
  boxes {u w m c} hc :=
    { toFun := fun t =>
        ⟨fun a => (r.boxes hc.toMorphismChain t).box (.step hc.1 a),
          fun a => (r.boxes hc.toMorphismChain t).subset_unit _,
          fun a a' hne hs => (r.boxes hc.toMorphismChain t).disjoint _ _
            (fun h => hne (by injection h)) hs⟩
      continuous_toFun := BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun a =>
        show Continuous fun t => (r.boxes hc.toMorphismChain t).box (.step hc.1 a) from
          (BoxSpace.continuous_box _).comp (r.boxes hc.toMorphismChain).continuous }
  boxes_one hc i t ht a := r.boxes_one hc.toMorphismChain i t ht (.step hc.1 a)
  boxes_zero hc i t ht a b hab :=
    r.boxes_zero hc.toMorphismChain i t ht (.step (hc.before i).1 a) (.step (hc.after i).1 b) hab

/-- A label over a morphism that is no identity is a recorded one. -/
def BurnsideCubeFunctor.DiagramHom.unstep {F : BurnsideCubeFunctor n} {u v : CubeVertex n}
    (h : v < u) : DiagramHom F u v → F.hom u v h
  | .id h' _ => absurd h' h.ne
  | .step _ a => a

theorem BurnsideCubeFunctor.DiagramHom.step_unstep {F : BurnsideCubeFunctor n}
    {u v : CubeVertex n} (h : v < u) (a : DiagramHom F u v) : .step h (a.unstep h) = a := by
  cases a with
  | id h' _ => exact absurd h' h.ne
  | step _ _ => rfl

theorem BurnsideCubeFunctor.DiagramHom.src_unstep {F : BurnsideCubeFunctor n}
    {u v : CubeVertex n} (h : v < u) (a : DiagramHom F u v) : F.src (a.unstep h) = a.src := by
  cases a with
  | id h' _ => exact absurd h' h.ne
  | step _ _ => rfl

/-- A chain of morphisms of the cube category as a chain of vertices. -/
theorem MorphismChain.isChainBetween {x y : (CubeVertex n)ᵒᵈ} {f : x ⟶ y} {m : ℕ}
    (c : MorphismChain f m) :
    IsChainBetween (OrderDual.ofDual x) (fun i => OrderDual.ofDual (c.obj i))
      (OrderDual.ofDual y) := by
  have key : ∀ {x y : (CubeVertex n)ᵒᵈ} (f : x ⟶ y), ¬ IsIdentityMorphism f →
      OrderDual.ofDual y < OrderDual.ofDual x := fun f h =>
    lt_of_le_of_ne (leOfHom f) fun e => h ((isIdentityMorphism_iff f).2 e.symm)
  exact ⟨key f c.not_isIdentity, fun i => key _ (c.not_isIdentity_above i),
    fun i => key _ (c.not_isIdentity_below i), fun _ _ h => key _ (c.not_isIdentity_between h)⟩

open BurnsideCubeFunctor.DiagramHom in
/-- A refinement of a cube functor as one of its extension to all morphisms. -/
noncomputable def SpatialRefinement.toDiagram {F : BurnsideCubeFunctor n} {k : ℕ}
    (r : SpatialRefinement F k) (hC : HasNoIdentityComposites (CubeVertex n)ᵒᵈ) :
    F.toBurnsideFunctor.SpatialRefinement hC k where
  boxes {_ _ _ _} c :=
    { toFun := fun t =>
        ⟨fun a => (r.boxes c.isChainBetween t).box (unstep c.isChainBetween.1 a),
          fun _ => (r.boxes c.isChainBetween t).subset_unit _,
          fun a a' hne hs => (r.boxes c.isChainBetween t).disjoint _ _
            (fun h => hne (((step_unstep c.isChainBetween.1 a).symm.trans (congrArg _ h)).trans
              (step_unstep c.isChainBetween.1 a')))
            ((src_unstep c.isChainBetween.1 a).trans
              (hs.trans (src_unstep c.isChainBetween.1 a').symm))⟩
      continuous_toFun := BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun a =>
        show Continuous fun t => (r.boxes c.isChainBetween t).box (unstep c.isChainBetween.1 a) from
          (BoxSpace.continuous_box _).comp (r.boxes c.isChainBetween).continuous }
  boxes_one c i t ht _ := r.boxes_one c.isChainBetween i t ht _
  boxes_zero c i t ht a b hab := by
    cases a with
    | id h _ => exact absurd h (c.isChainBetween.before i).1.ne
    | step ha a =>
      cases b with
      | id h _ => exact absurd h (c.isChainBetween.after i).1.ne
      | step hb b => exact r.boxes_zero c.isChainBetween i t ht a b hab

/-- Going to the extension and back changes nothing. -/
theorem SpatialRefinement.ofDiagram_toDiagram {F : BurnsideCubeFunctor n} {k : ℕ}
    (r : SpatialRefinement F k) (hC : HasNoIdentityComposites (CubeVertex n)ᵒᵈ) :
    SpatialRefinement.ofDiagram (r.toDiagram hC) = r :=
  rfl

end LinkHomology

end Canon
