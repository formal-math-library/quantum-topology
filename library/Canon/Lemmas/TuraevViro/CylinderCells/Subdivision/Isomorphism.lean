/-
Isomorphic cobordisms have the same operator.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Basic
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Operator

/-!
# The operators of isomorphic cobordisms

A subdivision of a combinatorial 3-manifold without a new vertex is an isomorphism.  Isomorphic
cobordisms have the same operators.

## Main results

* `TuraevViro.CombinatorialCobordism.isOperator_iff_of_forall_flip_mem`
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet Function CombinatorialThreeManifold Bundle
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂} {σ : W'.manifold.Cell ≃ W.manifold.Cell}
  {ι : ∀ p, W'.manifold.Dart p → W.manifold.Dart (σ p)}
  (h : W.manifold.IsSubdivision W'.manifold σ ι)
  (hs : ∀ x, (W.side x).1 = Sigma.map σ ι (W'.side x).1)
  (hc : ∀ x, W.manifold.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι))
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
include h hs hc

/-- **Isomorphic cobordisms have the same operators.** -/
theorem isOperator_iff_of_forall_flip_mem
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂} :
    W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  classical
  have key : ∀ {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂},
      W'.IsOperator k r Dg f → W.IsOperator k r Dg f := by
    rintro _ ⟨o', b', hr', rfl⟩
    obtain ⟨o, ho⟩ := h.exists_edgeOrientation o'
    obtain ⟨b, hb⟩ := h.exists_firstSides b'
    have hr := Restricts.of_isSubdivision h hs ho hb hr'
    refine ⟨o, b, hr, Eq.symm ?_⟩
    have he : ∀ x y, W.manifold.toCellGluing.edgeOf (Sigma.map σ ι x) =
        W.manifold.toCellGluing.edgeOf (Sigma.map σ ι y) ↔
          W'.manifold.toCellGluing.edgeOf x = W'.manifold.toCellGluing.edgeOf y := fun x y => by
      rw [h.edgeOf_eq_iff o', and_iff_left fun hx => absurd (hc x) hx]
    let ε : W'.manifold.toCellGluing.MEdge → W.manifold.toCellGluing.MEdge := fun e =>
      W.manifold.toCellGluing.edgeOf (Sigma.map σ ι (surjInv W'.manifold.surjective_edgeOf e))
    have hε : ∀ x, ε (W'.manifold.toCellGluing.edgeOf x) =
        W.manifold.toCellGluing.edgeOf (Sigma.map σ ι x) := fun x =>
      (he _ _).2 (surjInv_eq W'.manifold.surjective_edgeOf _)
    have hε' : Bijective ε := by
      refine ⟨fun e e' h₁ => ?_, fun e => ?_⟩
      · obtain ⟨x, rfl⟩ := W'.manifold.surjective_edgeOf e
        obtain ⟨y, rfl⟩ := W'.manifold.surjective_edgeOf e'
        rwa [hε, hε, he] at h₁
      · obtain ⟨x, rfl⟩ := h.exists_edgeOf_eq e
        exact ⟨_, hε x⟩
    refine operatorOf_congr_of_injective k hr r Dg hr' ?_ hε'.1 (fun a => ?_) (fun a => ?_)
      fun l' ψ' ψ hψ₁ hψ₂ => ?_
    · have h₁ := W.manifold.two_mul_twiceVertexNumber_add
      have h₂ := W'.manifold.two_mul_twiceVertexNumber_add
      have h₃ : Nat.card W.manifold.FreeDart = Nat.card W'.manifold.FreeDart :=
        Nat.card_congr (W.side.symm.trans W'.side)
      have h₄ := Nat.card_congr (h.faceEquiv b')
      have h₅ := Nat.card_congr (Equiv.ofBijective ε hε')
      have h₆ := Nat.card_congr σ
      omega
    · obtain ⟨d, rfl⟩ := N₁.edge_surjective a
      refine (congrArg (fun e => ε e.1) (W'.source.edge_apply d)).trans ((hε _).trans ?_)
      exact (congrArg _ (hs (.inl d)).symm).trans
        (congrArg Subtype.val (W.source.edge_apply d)).symm
    · obtain ⟨d, rfl⟩ := N₂.edge_surjective a
      refine (congrArg (fun e => ε e.1) (W'.target.edge_apply d)).trans ((hε _).trans ?_)
      exact (congrArg _ (hs (.inr d)).symm).trans
        (congrArg Subtype.val (W.target.edge_apply d)).symm
    · have hl : ∀ e, l' ((Equiv.ofBijective ε hε').symm (ε e)) = l' e := fun e =>
        congrArg l' ((Equiv.ofBijective ε hε').symm_apply_apply e)
      let l₀ : {l : W.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = l'} :=
        ⟨l' ∘ (Equiv.ofBijective ε hε').symm, funext hl⟩
      have : IsEmpty {e // e ∉ Set.range ε} := ⟨fun e => e.2 (hε'.2 e.1)⟩
      rw [finsum_eq_single _ l₀ fun l hl => absurd (Subtype.ext (hε'.2.injective_comp_right
        (l.2.trans l₀.2.symm))) hl, finprod_of_isEmpty, one_mul]
      refine (h.dualDistrib_labelledInvariant_of_single hb k
        (β := fun x => single (o'.1 x) (l' (W'.manifold.toCellGluing.edgeOf x)).out) (fun x => ?_)
        (fun x => rfl) (fun x _ => ⟨_, _, rfl⟩) fun t t' ht => ?_).symm
      · rw [IsSubdivision.cutSides_of_mem (hc x)]
        simp only [List.map_cons, List.map_nil, ho, ← hε]
        exact congrArg (fun a => [(o'.1 x, SimpleClass.out a)]) (hl _).symm
      · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t'
        · obtain rfl : W.source.face f = t := Subtype.ext ((h.faceEquiv_face (P := W.source)
            (P' := W'.source) (fun d => hs (.inl d)) b' f).symm.trans ht)
          exact (hψ₁ l₀ f).symm
        · obtain rfl : W.target.face f = t := Subtype.ext ((h.faceEquiv_face (P := W.target)
            (P' := W'.target) (fun d => hs (.inr d)) b' f).symm.trans ht)
          exact (hψ₂ l₀ f).symm
  refine ⟨fun hf => ?_, key⟩
  obtain ⟨g, hg⟩ := W'.exists_isOperator k r Dg o₁ b₁ o₂ b₂
  rwa [hf.unique (key hg)]

end TuraevViro.CombinatorialCobordism
