/-
The chains of surfaces that are joined by families over intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.ModuliParts
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# Chains of points of the moduli space

Oriented surfaces that are joined by families over intervals have homologous chains.  So a part of
the moduli space whose thick surfaces are smoothly isomorphic has only one class of points up to
multiples.

## Main results

* `StatementNotions.OpenModuli.chain_sub_chain_mem_range`: surfaces joined by families.
* `StatementNotions.OpenModuli.ModuliPart.exists_proj_sub_smul_mem_range`: the chains of a part.
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {K : Type u} [CommRing K]
  {d : ℤ}

/-- **Surfaces joined by families over intervals** have homologous chains. -/
theorem chain_sub_chain_mem_range {x y : FlaggedFamily T α.1 β.1 0 Empty}
    (h : (flagSystem T).joined α β (.of Empty) x y) :
    chain K d ((orientedSystem T).cls (α := α) (β := β) (n := 0) ⟨x.surface, x.orientation⟩) -
      chain K d ((orientedSystem T).cls (α := α) (β := β) (n := 0) ⟨y.surface, y.orientation⟩) ∈
        LinearMap.range (boundary K d ((orientedSystem T).hom α β)) := by
  induction h with
  | rel x y h =>
    obtain ⟨z, ⟨φ, hx⟩, ψ, hy⟩ := h
    let S := orientedSystem T
    let z' : S.Family α β ⦋1⦌ := ⟨z.surface, z.orientation⟩
    refine ⟨-chain K d (S.cls z'), ?_⟩
    rw [map_neg, boundary_chain, faceSum, Fin.sum_univ_two]
    have h0 : (S.hom α β).simplices.δ 0 (S.cls z') = S.cls (n := 0) ⟨y.surface, y.orientation⟩ :=
      (S.map_cls _ z').trans (S.cls_eq_cls.2 ((S.iso _ _ _).symm ⟨ψ, hy.1, hy.2.1⟩))
    have h1 : (S.hom α β).simplices.δ 1 (S.cls z') = S.cls (n := 0) ⟨x.surface, x.orientation⟩ :=
      (S.map_cls _ z').trans (S.cls_eq_cls.2 ((S.iso _ _ _).symm ⟨φ, hx.1, hx.2.1⟩))
    rw [h0, h1]
    simp
    abel
  | refl x => exact (sub_self (chain K d _)).symm ▸ zero_mem _
  | symm x y _ h => exact neg_sub (chain K d _) _ ▸ neg_mem h
  | trans x y z _ _ h h' => exact sub_add_sub_cancel (chain K d _) _ _ ▸ add_mem h h'

/-- Surfaces in a part whose thick surfaces are smoothly isomorphic are joined by families over
intervals, up to the orientation. -/
theorem ModuliPart.joined_or_joined_reverse (hT : T.IsSmooth) (P : ModuliPart α.1 β.1)
    (hP : ∀ X Y : SurfaceFamily α.1 β.1 0, P.mem X → P.mem Y → X.IsThick → Y.IsThick →
      ∃ φ, IsSmoothIso X Y φ) {x y : FlaggedFamily T α.1 β.1 0 Empty} (hx : P.mem x.surface)
    (hy : P.mem y.surface) : (flagSystem T).joined α β (.of Empty) x y ∨
      (flagSystem T).joined α β (.of Empty) x y.reverse := by
  obtain ⟨x', hx', hxx⟩ := exists_joined_isThick hT x
  obtain ⟨y', hy', hyy⟩ := exists_joined_isThick hT y
  obtain ⟨φ, hφ⟩ := hP _ _ ((P.flagged T).components.mem_of_iso hxx hx)
    ((P.flagged T).components.mem_of_iso hyy hy) hx' hy'
  obtain ⟨b, hb⟩ := hT.exists_carries hφ x'.orientation
  obtain rfl | rfl := hT.eq_or_eq_neg b y'.orientation
  · exact .inl (((flagSystem T).joined _ _ _).trans hxx (((flagSystem T).joined _ _ _).trans
      (joined_of_isSmoothIso hT hφ hb fun k => k.elim) (((flagSystem T).joined _ _ _).symm hyy)))
  · exact .inr (((flagSystem T).joined _ _ _).trans hxx (((flagSystem T).joined _ _ _).trans
      (joined_of_isSmoothIso (y := y'.reverse) hT hφ hb fun k => k.elim)
        ((flagSystem T).components.reverse_iso (((flagSystem T).joined _ _ _).symm hyy))))

/-- Surfaces joined to a surface up to the orientation. -/
theorem chain_mem_sup_range {x y : FlaggedFamily T α.1 β.1 0 Empty}
    (h : (flagSystem T).joined α β (.of Empty) x y ∨
      (flagSystem T).joined α β (.of Empty) x y.reverse) :
    chain K d ((orientedSystem T).cls (α := α) (β := β) (n := 0) ⟨x.surface, x.orientation⟩) ∈
      K ∙ chain K d ((orientedSystem T).cls (α := α) (β := β) (n := 0)
        ⟨y.surface, y.orientation⟩) ⊔
          LinearMap.range (boundary K d ((orientedSystem T).hom α β)) := by
  have key {V : Type _} [AddCommGroup V] [Module K V] {p q : Submodule K V} {a b : V}
      (ha : a - b ∈ q) (hb : b ∈ p) : a ∈ p ⊔ q := by
    rw [← sub_add_cancel a b, add_comm]
    exact Submodule.add_mem_sup hb ha
  obtain h | h := h
  · exact key (chain_sub_chain_mem_range h) (Submodule.mem_span_singleton_self _)
  · refine key (chain_sub_chain_mem_range h) ?_
    have h1 := (orientedSystem T).reverse_cls (α := α) (β := β) (n := 0) ⟨y.surface, y.orientation⟩
    have h2 := (congrArg (chain K d) h1).symm.trans (chain_reverse _)
    exact h2 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The chains of a part** whose thick surfaces are smoothly isomorphic: in the degree of the
points they are multiples of any of them, up to boundaries. -/
theorem ModuliPart.exists_proj_sub_smul_mem_range (hT : T.IsSmooth) (P : ModuliPart α.1 β.1) {m : ℤ}
    (hm : ∀ {n : ℕ} {X : SurfaceFamily α.1 β.1 n}, P.mem X → T.degree X = m)
    (hP : ∀ X Y : SurfaceFamily α.1 β.1 0, P.mem X → P.mem Y → X.IsThick → Y.IsThick →
      ∃ φ, IsSmoothIso X Y φ) {y : FlaggedFamily T α.1 β.1 0 Empty} (hy : P.mem y.surface)
    {c : ((orientedSystem T).hom α β).Chains K d}
    (hc : c ∈ ((orientedSystem T).hom α β).ofDegree K d (d * m)) :
    ∃ r : K, (P.oriented T).classes.proj K d c - r • chain K d ((orientedSystem T).cls (α := α)
      (β := β) (n := 0) ⟨y.surface, y.orientation⟩) ∈
        LinearMap.range (boundary K d ((orientedSystem T).hom α β)) := by
  have h : (P.oriented T).classes.proj K d c ∈
      K ∙ chain K d ((orientedSystem T).cls (α := α) (β := β) (n := 0)
        ⟨y.surface, y.orientation⟩) ⊔
          LinearMap.range (boundary K d ((orientedSystem T).hom α β)) := by
    refine mem_of_mem_ofDegree _ _ (fun n σ hσ => ?_) hc
    by_cases hσP : (P.oriented T).classes.mem σ
    · rw [Part.proj_chain hσP]
      obtain ⟨⟨X, a⟩, hx, rfl⟩ := hσP
      have h1 := ((orientedSystem T).degree_cls (α := α) (β := β) (n := n) ⟨X, a⟩).trans (hm hx)
      obtain rfl : n = 0 := by exact_mod_cast add_eq_right.1 (h1 ▸ hσ)
      exact chain_mem_sup_range (P.joined_or_joined_reverse hT hP
        (x := FlaggedFamily.ofPair ⟨X, a⟩) hx hy)
    · rw [Part.proj_chain_of_not hσP]
      exact zero_mem _
  obtain ⟨_, h1, b, hb, h2⟩ := Submodule.mem_sup.1 h
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h1
  exact ⟨r, by rwa [← h2, add_sub_cancel_left]⟩

end StatementNotions.OpenModuli
