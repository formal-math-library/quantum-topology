import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientedHomeomorph

/-!
# Products of values over the summands of a disjoint union

A value of connected closed oriented three-manifolds that agrees along orientation-preserving
homeomorphisms determines one product for each manifold: the product over the connected summands
of any decomposition of it as a disjoint union.

## Main results

* `Canon.ClosedOrientedManifold.exists_disjointUnion_connected`: every manifold is a disjoint
  union of connected ones.
* `Canon.ClosedOrientedManifold.prod_eq_of_disjointUnion`: the product of the values is independent
  of the decomposition.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

/-- The disjoint union of a finite family. -/
private abbrev union {n : ℕ} (N : Fin n → ClosedOrientedManifold 3) : ClosedOrientedManifold 3 :=
  (List.ofFn N).foldr ClosedOrientedManifold.disjointUnion (empty 3)

private theorem union_succ {n : ℕ} (N : Fin (n + 1) → ClosedOrientedManifold 3) :
    union N = (N 0).disjointUnion (union fun i => N i.succ) := by
  simp [union, List.ofFn_succ]

private theorem preserving_id (X : ClosedOrientedManifold 3) :
    IsTopologicallyOrientationPreserving X.orientation X.orientation id :=
  isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
    (isOrientationPreserving_id _)

/-- A point of a union lies in a summand that can be moved to the front. -/
private theorem exists_front : ∀ {n : ℕ} (N : Fin (n + 1) → ClosedOrientedManifold 3)
    (q : (union N).carrier), ∃ (j : Fin (n + 1))
      (f : (union N).carrier ≃ₜ (N j).carrier ⊕ (union (N ∘ j.succAbove)).carrier),
      IsTopologicallyOrientationPreserving (union N).orientation
        ((N j).disjointUnion (union (N ∘ j.succAbove))).orientation f ∧
        ∃ c, f q = Sum.inl c := by
  intro n
  induction n with
  | zero =>
    intro N
    rw [union_succ]
    rintro (b | q)
    · exact ⟨0, Homeomorph.refl _, preserving_id ((N 0).disjointUnion (union fun i => N i.succ)),
        b, rfl⟩
    · simp [union] at q
      exact q.elim
  | succ n ih =>
    intro N
    rw [union_succ]
    rintro (b | q)
    · exact ⟨0, Homeomorph.refl _, preserving_id ((N 0).disjointUnion (union fun i => N i.succ)),
        b, rfl⟩
    obtain ⟨j, f, hf, c, hc⟩ := ih (fun i => N i.succ) q
    refine ⟨j.succ, ?_⟩
    have e : union (N ∘ j.succ.succAbove) =
        (N 0).disjointUnion (union ((fun i => N i.succ) ∘ j.succAbove)) := by
      rw [union_succ]
      simp [Function.comp_def, Fin.succ_succAbove_succ]
    rw [e]
    let W := (N j.succ).disjointUnion (union ((fun i => N i.succ) ∘ j.succAbove))
    let V := union ((fun i => N i.succ) ∘ j.succAbove)
    let swap : ((N 0).disjointUnion W).carrier ≃ₜ
        ((N j.succ).disjointUnion ((N 0).disjointUnion V)).carrier :=
      (Homeomorph.sumAssoc _ _ _).symm.trans
        (((Homeomorph.sumComm _ _).sumCongr (Homeomorph.refl _)).trans (Homeomorph.sumAssoc _ _ _))
    let up : ((N 0).disjointUnion (union fun i => N i.succ)).carrier ≃ₜ
        ((N 0).disjointUnion W).carrier := (Homeomorph.refl _).sumCongr f
    refine ⟨up.trans swap, ?_, c, by
      simp [up, swap, W, V, Homeomorph.sumCongr, Homeomorph.sumAssoc, Homeomorph.sumComm, hc]⟩
    have hswap : IsTopologicallyOrientationPreserving ((N 0).disjointUnion W).orientation
        ((N j.succ).disjointUnion ((N 0).disjointUnion V)).orientation swap :=
      isTopologicallyOrientationPreserving_sum_iff.2
        ⟨isTopologicallyOrientationPreserving_inr_comp_iff.2
          (isTopologicallyOrientationPreserving_inl_comp_iff.2 (preserving_id (N 0))),
        isTopologicallyOrientationPreserving_sum_iff.2
          ⟨isTopologicallyOrientationPreserving_inl_comp_iff.2 (preserving_id (N j.succ)),
          isTopologicallyOrientationPreserving_inr_comp_iff.2
            (isTopologicallyOrientationPreserving_inr_comp_iff.2 (preserving_id V))⟩⟩
    have hup : IsTopologicallyOrientationPreserving
        ((N 0).disjointUnion (union fun i => N i.succ)).orientation
        ((N 0).disjointUnion W).orientation up :=
      isTopologicallyOrientationPreserving_sum_iff.2
        ⟨isTopologicallyOrientationPreserving_inl_comp_iff.2 (preserving_id (N 0)),
          isTopologicallyOrientationPreserving_inr_comp_iff.2 hf⟩
    exact hswap.homeomorph_trans hup

private theorem inl_of_preconnected {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace Z] {g : Z → X ⊕ Y} (hg : Continuous g) {z : Z} {x : X}
    (hz : g z = Sum.inl x) (w : Z) : ∃ v, g w = Sum.inl v := by
  obtain ⟨v, hv⟩ : g w ∈ Set.range (Sum.inl : X → X ⊕ Y) :=
    (isPreconnected_range hg).subset_left_of_subset_union isOpen_range_inl isOpen_range_inr
      Set.isCompl_range_inl_range_inr.disjoint
      (by rw [Set.range_inl_union_range_inr]; exact Set.subset_univ _)
      ⟨g z, Set.mem_range_self z, x, hz.symm⟩ (Set.mem_range_self w)
  exact ⟨v, hv.symm⟩

/-- A connected summand can be cancelled. -/
private theorem cancel {A B R S : ClosedOrientedManifold 3} [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (f : A.carrier ⊕ R.carrier ≃ₜ B.carrier ⊕ S.carrier)
    (hf : IsTopologicallyOrientationPreserving (A.disjointUnion R).orientation
      (B.disjointUnion S).orientation f) {a : A.carrier} {b : B.carrier}
    (h : f (Sum.inl a) = Sum.inl b) :
    AreOrientedHomeomorphic A.orientation B.orientation ∧
      AreOrientedHomeomorphic R.orientation S.orientation := by
  choose g hg using inl_of_preconnected (f.continuous.comp continuous_inl) h
  choose g' hg' using inl_of_preconnected (f.symm.continuous.comp continuous_inl)
    (f.symm_apply_eq.2 h.symm)
  simp only [Function.comp_apply] at hg hg'
  have hinr : ∀ r, ∃ s, f (Sum.inr r) = Sum.inr s := fun r => by
    cases e : f (Sum.inr r) with
    | inr s => exact ⟨s, rfl⟩
    | inl b' => exact absurd ((f.symm_apply_eq.2 e.symm).symm.trans (hg' b')) (by simp)
  have hinr' : ∀ s, ∃ r, f.symm (Sum.inr s) = Sum.inr r := fun s => by
    cases e : f.symm (Sum.inr s) with
    | inr r => exact ⟨r, rfl⟩
    | inl a' => exact absurd (((f.symm_apply_eq).1 e).trans (hg a')) (by simp)
  choose k hk using hinr
  choose k' hk' using hinr'
  obtain ⟨h1, h2⟩ := isTopologicallyOrientationPreserving_sum_iff.1 hf
  rw [show f ∘ Sum.inl = Sum.inl ∘ g from funext hg,
    isTopologicallyOrientationPreserving_inl_comp_iff] at h1
  rw [show f ∘ Sum.inr = Sum.inr ∘ k from funext hk,
    isTopologicallyOrientationPreserving_inr_comp_iff] at h2
  refine ⟨⟨⟨⟨g, g', fun x => ?_, fun x => ?_⟩, h1.1,
      (Topology.IsEmbedding.inl (Y := R.carrier)).continuous_iff.2 ?_⟩, h1⟩,
    ⟨⟨⟨k, k', fun x => ?_, fun x => ?_⟩, h2.1,
      (Topology.IsEmbedding.inr (X := A.carrier)).continuous_iff.2 ?_⟩, h2⟩⟩
  · exact Sum.inl_injective ((hg' _).symm.trans (f.symm_apply_eq.2 (hg x).symm))
  · exact Sum.inl_injective ((hg _).symm.trans ((f.symm_apply_eq.1 (hg' x)).symm))
  · exact (funext hg' : f.symm ∘ Sum.inl = Sum.inl ∘ g') ▸ f.symm.continuous.comp continuous_inl
  · exact Sum.inr_injective ((hk' _).symm.trans (f.symm_apply_eq.2 (hk x).symm))
  · exact Sum.inr_injective ((hk _).symm.trans ((f.symm_apply_eq.1 (hk' x)).symm))
  · exact (funext hk' : f.symm ∘ Sum.inr = Sum.inr ∘ k') ▸ f.symm.continuous.comp continuous_inr

/-- Every manifold is a disjoint union of finitely many connected ones. -/
theorem exists_disjointUnion_connected (M : ClosedOrientedManifold 3) :
    ∃ (n : ℕ) (N : Fin n → ClosedOrientedManifold 3),
      AreOrientedHomeomorphic ((List.ofFn N).foldr disjointUnion (empty 3)).orientation
        M.orientation ∧ ∀ i, ConnectedSpace (N i).carrier := by
  refine induction_components (P := fun M => ∃ (n : ℕ) (N : Fin n → ClosedOrientedManifold 3),
    AreOrientedHomeomorphic (union N).orientation M.orientation ∧
      ∀ i, ConnectedSpace (N i).carrier) (fun X hX => ?_) (fun X Y Z hY hZ e he => ?_) M
  · have h0 : IsEmpty (empty 3).carrier := inferInstanceAs (IsEmpty Empty)
    exact ⟨0, Fin.elim0, ⟨Homeomorph.empty (X := (empty 3).carrier),
      ⟨(Homeomorph.empty (X := (empty 3).carrier)).continuous, fun p _ => h0.elim p⟩⟩,
      fun i => i.elim0⟩
  obtain ⟨n, N, hN, hc⟩ := hZ
  let N' : Fin (n + 1) → ClosedOrientedManifold 3 := Fin.cons Y N
  refine ⟨n + 1, N', ?_, Fin.cases hY hc⟩
  have hN' : union N' = Y.disjointUnion (union N) := by simp [N', union, List.ofFn_succ]
  have key : ∀ P : ClosedOrientedManifold 3, P = Y.disjointUnion (union N) →
      AreOrientedHomeomorphic P.orientation X.orientation := by
    rintro _ rfl
    exact ((AreOrientedHomeomorphic.refl Y.orientation).disjointUnion hN).trans
      ⟨e.toHomeomorph,
        isTopologicallyOrientationPreserving_of_mdifferentiable (e.mdifferentiable (by simp)) he⟩
  exact key _ hN'

/-- Disjoint unions of orientation-preservingly homeomorphic manifolds are homeomorphic so. -/
theorem areOrientedHomeomorphic_foldr : ∀ {n : ℕ} {N N' : Fin n → ClosedOrientedManifold 3},
    (∀ i, AreOrientedHomeomorphic (N i).orientation (N' i).orientation) →
      AreOrientedHomeomorphic ((List.ofFn N).foldr disjointUnion (empty 3)).orientation
        ((List.ofFn N').foldr disjointUnion (empty 3)).orientation := by
  intro n
  induction n with
  | zero =>
    intro N N' _
    exact .refl _
  | succ n ih =>
    intro N N' h
    change AreOrientedHomeomorphic (union N).orientation (union N').orientation
    rw [union_succ, union_succ]
    exact (h 0).disjointUnion (ih fun i => h i.succ)

/-- If orientation-preservingly homeomorphic manifolds have equal values and manifolds with values
are connected, then the product of the values does not depend on the decomposition. -/
theorem prod_eq_of_disjointUnion {k : Type*} [CommMonoid k]
    {P : ClosedOrientedManifold 3 → k → Prop}
    (hc : ∀ {N : ClosedOrientedManifold 3} {y : k}, P N y → ConnectedSpace N.carrier)
    (hU : ∀ (N N' : ClosedOrientedManifold 3) (y y' : k),
      AreOrientedHomeomorphic N.orientation N'.orientation → P N y → P N' y' → y = y') :
    ∀ {n n' : ℕ} {N : Fin n → ClosedOrientedManifold 3}
      {N' : Fin n' → ClosedOrientedManifold 3} {y : Fin n → k} {y' : Fin n' → k},
      AreOrientedHomeomorphic ((List.ofFn N).foldr disjointUnion (empty 3)).orientation
        ((List.ofFn N').foldr disjointUnion (empty 3)).orientation →
      (∀ i, P (N i) (y i)) → (∀ i, P (N' i) (y' i)) → ∏ i, y i = ∏ i, y' i := by
  intro n
  induction n with
  | zero =>
    rintro (_ | m) N N' y y' ⟨f, -⟩ - hN'
    · simp
    · obtain ⟨p⟩ := (hc (hN' 0)).toNonempty
      rw [List.ofFn_succ (f := N'), List.foldr_cons] at f
      exact (f.symm (Sum.inl p)).elim
  | succ n ih =>
    intro n' N N' y y' h hN hN'
    change AreOrientedHomeomorphic (union N).orientation (union N').orientation at h
    rw [union_succ] at h
    obtain ⟨f, hf⟩ := h
    obtain ⟨a⟩ := (hc (hN 0)).toNonempty
    rcases n' with _ | m
    · exact ((f (Sum.inl a) : Empty)).elim
    obtain ⟨j, e, he, b, hb⟩ := exists_front N' (f (Sum.inl a))
    have := hc (hN 0)
    have := hc (hN' j)
    obtain ⟨h1, h2⟩ := cancel (f.trans e) (he.homeomorph_trans hf) hb
    rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j, hU _ _ _ _ h1 (hN 0) (hN' j),
      ih h2 (fun i => hN i.succ) fun i => hN' (j.succAbove i)]

end Canon.ClosedOrientedManifold

end
