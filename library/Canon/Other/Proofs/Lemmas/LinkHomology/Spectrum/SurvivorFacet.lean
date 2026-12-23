import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorUnique
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Reindex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.UpperFacet

/-!
# Functors supported on a facet of any codimension

A cube functor that is empty off the facet where a set `E` of the other coordinates is `1` and
the rest are `0` has the realisation of its restriction to that facet, suspended once for each
element of `E`.
-/

noncomputable section

namespace Canon.LinkHomology

/-- Changing both shifts by the same amount keeps stable equivalence. -/
theorem AreStablyEquivalent.addShift {P Q : DesuspendedSpace} (h : AreStablyEquivalent P Q)
    (d : ℤ) :
    AreStablyEquivalent { P with shift := P.shift + d } { Q with shift := Q.shift + d } := by
  obtain ⟨m, N, M, hN, hM, h⟩ := h
  exact ⟨m + d, N, M, by simp only; omega, by simp only; omega, h⟩

/-- The vertex of the larger cube over a vertex of a facet. -/
def survivorVertex {n m : ℕ} (f : Fin n → Fin m) (E : Finset (Fin m)) (v : CubeVertex n) :
    CubeVertex m :=
  vertexOfState ((vertexState v).image f ∪ E)

/-- The state of the vertex over a facet. -/
theorem vertexState_survivorVertex {n m : ℕ} (f : Fin n → Fin m) (E : Finset (Fin m))
    (v : CubeVertex n) :
    vertexState (survivorVertex f E v) = (vertexState v).image f ∪ E :=
  vertexState_vertexOfState _

/-- The coordinates of a vertex over a facet. -/
theorem eq_true_iff_of_vertexState_eq {n m : ℕ} {f : Fin n → Fin m} {E : Finset (Fin m)}
    {v : CubeVertex n} {w : CubeVertex m} (h : vertexState w = (vertexState v).image f ∪ E)
    (x : Fin m) : w x = true ↔ (∃ i, v i = true ∧ f i = x) ∨ x ∈ E := by
  simpa [vertexState] using Finset.ext_iff.1 h x

/-- A map over a facet is strictly monotone. -/
theorem strictMono_of_vertexState_eq {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    {E : Finset (Fin m)} (hE : ∀ i, f i ∉ E) {σ : CubeVertex n → CubeVertex m}
    (hσ : ∀ v, vertexState (σ v) = (vertexState v).image f ∪ E) : StrictMono σ := by
  have key : ∀ v i, σ v (f i) = v i := fun v i => Bool.eq_iff_iff.2 <|
    (eq_true_iff_of_vertexState_eq (hσ v) (f i)).trans
      ⟨fun h => h.elim (fun ⟨j, hj, hji⟩ => hf hji ▸ hj) fun h => absurd h (hE i),
        fun h => .inl ⟨i, h, rfl⟩⟩
  refine Monotone.strictMono_of_injective (fun u v huv x => Bool.le_iff_imp.2 fun hx => ?_)
    fun u v huv => funext fun i => by rw [← key u, ← key v, huv]
  rcases (eq_true_iff_of_vertexState_eq (hσ u) x).1 hx with ⟨i, hi, hix⟩ | hx'
  · exact (eq_true_iff_of_vertexState_eq (hσ v) x).2
      (.inl ⟨i, Bool.le_iff_imp.1 (huv i) hi, hix⟩)
  · exact (eq_true_iff_of_vertexState_eq (hσ v) x).2 (.inr hx')

/-- The vertex over a facet is strictly monotone in the vertex of the facet. -/
theorem strictMono_survivorVertex {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    {E : Finset (Fin m)} (hE : ∀ i, f i ∉ E) : StrictMono (survivorVertex f E) :=
  strictMono_of_vertexState_eq hf hE (vertexState_survivorVertex f E)

namespace SpatialRefinement

/-- A realisation that is a suspension is a desuspension less. -/
theorem areStablyEquivalent_of_based_suspension {n m k : ℕ} {F : BurnsideCubeFunctor n}
    {G : BurnsideCubeFunctor m} {r : SpatialRefinement F k} {r' : SpatialRefinement G k}
    (h : AreBasedHomotopyEquivalent (Realization.basePoint r)
      (IteratedSuspension.base 1 r'.Realization (Realization.basePoint r'))) :
    AreStablyEquivalent r.realization { r'.realization with shift := (k : ℤ) - 1 } :=
  ⟨k + 1, 1, 2, show ((1 : ℕ) : ℤ) = k + 1 - k by omega,
    show ((2 : ℕ) : ℤ) = k + 1 - ((k : ℤ) - 1) by omega,
    (h.suspension 1).trans (AreBasedHomotopyEquivalent.of_homeomorph
      (IteratedSuspension.suspensionSuspension 1 1 (Realization.basePoint r')) rfl)⟩

/-- A functor empty off a facet of codimension one has the realisation of that facet,
suspended once when the facet is the upper one. -/
theorem areStablyEquivalent_facet {n k : ℕ} {G : BurnsideCubeFunctor (n + 1)} (b : Bool)
    (hk : n + 1 < k) (r : SpatialRefinement G k)
    (hG : ∀ w, IsEmpty (G.obj (Fin.cons (!b) w))) :
    AreStablyEquivalent r.realization
      { (r.facet b).realization with shift := (k : ℤ) + -((if b then 1 else 0 : ℕ) : ℤ) } := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false, Nat.cast_zero, neg_zero, add_zero]
    exact .of_based rfl (areBasedHomotopyEquivalent_facet_false r hG)
  | true =>
    simpa [sub_eq_add_neg] using
      areStablyEquivalent_of_based_suspension (areBasedHomotopyEquivalent_facet_true hk r hG)

/-- A functor empty off a facet has the realisation of the facet, suspended once for each
coordinate fixed at `1`. -/
theorem exists_survivor {n m k : ℕ} {G : BurnsideCubeFunctor m} (f : Fin n → Fin m)
    (hf : Function.Injective f) (E : Finset (Fin m)) (hE : ∀ i, f i ∉ E)
    (σ : CubeVertex n → CubeVertex m) (hσ : StrictMono σ)
    (hσs : ∀ v, vertexState (σ v) = (vertexState v).image f ∪ E)
    (hG : ∀ w, w ∉ Set.range σ → IsEmpty (G.obj w)) (hk : m < k) (r : SpatialRefinement G k) :
    ∃ r' : SpatialRefinement (G.pullback σ hσ) k,
      AreStablyEquivalent r.realization { r'.realization with shift := (k : ℤ) - E.card } := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.1 (by simpa using Fintype.card_le_of_injective f hf)
    obtain rfl : E = ∅ := Finset.eq_empty_of_forall_notMem fun x => x.elim0
    obtain rfl : σ = reindexVertex (Equiv.refl (Fin 0)) := funext fun v => funext fun x => x.elim0
    refine ⟨r.reindex (Equiv.refl _), ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact .of_based rfl (areBasedHomotopyEquivalent_reindex r _).symm
  | succ m ih =>
    by_cases hs : Function.Surjective f
    · obtain rfl : E = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨i, rfl⟩ := hs x
        exact hE i hx
      let e : Fin (m + 1) ≃ Fin n := (Equiv.ofBijective f ⟨hf, hs⟩).symm
      obtain rfl : σ = reindexVertex e := funext fun v => funext fun x => by
        obtain ⟨i, rfl⟩ := hs x
        refine Bool.eq_iff_iff.2 ((eq_true_iff_of_vertexState_eq (hσs v) (f i)).trans ?_)
        have : e (f i) = i := (Equiv.ofBijective f ⟨hf, hs⟩).symm_apply_apply i
        show _ ↔ v (e (f i)) = true
        rw [this]
        exact ⟨fun h => h.elim (fun ⟨j, hj, hji⟩ => hf hji ▸ hj) fun h => absurd h (hE i),
          fun h => .inl ⟨i, h, rfl⟩⟩
      refine ⟨r.reindex e, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
      exact .of_based rfl (areBasedHomotopyEquivalent_reindex r e).symm
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, f i ≠ j := by
      simpa [Function.Surjective] using hs
    -- bring the missed coordinate to the front
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 j
    have ee : ∀ x, e (e x) = x := Equiv.swap_apply_self 0 j
    have e0 : e 0 = j := Equiv.swap_apply_left 0 j
    let b : Bool := decide (j ∈ E)
    have hσj : ∀ v, σ v j = b := fun v => Bool.eq_iff_iff.2 <|
      (eq_true_iff_of_vertexState_eq (hσs v) j).trans
        ⟨fun h => h.elim (fun ⟨i, _, hi⟩ => absurd hi (hj i)) fun h => decide_eq_true h,
          fun h => .inr (of_decide_eq_true h)⟩
    have hne : ∀ i, e (f i) ≠ 0 := fun i h => hj i (by rw [← e0, ← h, ee])
    let f' : Fin n → Fin m := fun i => (e (f i)).pred (hne i)
    have hf's : ∀ i, e (f' i).succ = f i := fun i => by simp [f', Fin.succ_pred, ee]
    let E' : Finset (Fin m) := Finset.univ.filter fun x => e x.succ ∈ E
    let σ' : CubeVertex n → CubeVertex m := fun v x => σ v (e x.succ)
    have hσ's : ∀ v, vertexState (σ' v) = (vertexState v).image f' ∪ E' := fun v => by
      ext x
      simp only [vertexState, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, σ', E', eq_true_iff_of_vertexState_eq (hσs v) (e x.succ)]
      refine or_congr (exists_congr fun i => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩) Iff.rfl
      · exact Fin.succ_injective _ (e.injective ((hf's i).trans h))
      · rintro rfl
        exact (hf's i).symm
    have hf' : Function.Injective f' := fun i i' h => hf (by rw [← hf's, h, hf's])
    have hE' : ∀ i, f' i ∉ E' := fun i h => hE i (hf's i ▸ (Finset.mem_filter.1 h).2)
    have hσ' : StrictMono σ' := strictMono_of_vertexState_eq hf' hE' hσ's
    have hσeq : ∀ v, reindexVertex e (Fin.cons b (σ' v)) = σ v := fun v => funext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      show (Fin.cons b (σ' v) : CubeVertex (m + 1)) (e (e y)) = σ v (e y)
      rw [ee]
      refine Fin.cases ?_ (fun z => ?_) y
      · rw [e0, hσj]; rfl
      · rw [Fin.cons_succ]
    have hoff : ∀ w, IsEmpty ((G.reindex e).obj (Fin.cons (!b) w)) :=
      fun w => hG _ fun ⟨v, hv⟩ => by
      have h1 : σ v j = (Fin.cons (!b) w : CubeVertex (m + 1)) (e j) := congrFun hv j
      rw [hσj, show e j = 0 from Equiv.swap_apply_right 0 j, Fin.cons_zero] at h1
      exact Bool.not_ne_self b h1.symm
    obtain ⟨r', hr'⟩ := ih (G := (G.reindex e).facet b) f' hf' E' hE' σ' hσ' hσ's
      (fun w hw => hG _ fun ⟨v, hv⟩ => hw ⟨v, by
        have := hv.symm.trans (hσeq v).symm
        exact ((Fin.cons_right_injective (α := fun _ => Bool) b)
          ((reindexVertex e).injective this)).symm⟩)
      (Nat.lt_of_succ_lt hk) ((r.reindex e).facet b)
    have hcard : E.card = E'.card + (if b then 1 else 0) := by
      have h1 : E.card = (Finset.univ.filter fun x => e x ∈ E).card :=
        (Finset.card_bij' (fun x _ => e x) (fun x _ => e x) (fun x hx => by simp [ee, hx])
          (fun x hx => (Finset.mem_filter.1 hx).2) (fun x _ => ee x) fun x _ => ee x)
      rw [h1, Finset.card_filter, Fin.sum_univ_succ, e0, Finset.card_filter, add_comm]
      simp [b]
    suffices key : ∀ τ (hτ : StrictMono τ), σ = τ → ∀ r₂ : SpatialRefinement (G.pullback τ hτ) k,
        AreStablyEquivalent r.realization { r₂.realization with shift := (k : ℤ) - E.card } →
        ∃ r₁ : SpatialRefinement (G.pullback σ hσ) k,
          AreStablyEquivalent r.realization { r₁.realization with shift := (k : ℤ) - E.card } by
      refine key (fun v => reindexVertex e (Fin.cons b (σ' v)))
        ((reindexVertex e).strictMono.comp ((CubeVertex.strictMono_cons b).comp hσ'))
        (funext fun v => (hσeq v).symm) r' ?_
      have h0 := AreStablyEquivalent.of_based (P := r.realization)
        (Q := (r.reindex e).realization) rfl (areBasedHomotopyEquivalent_reindex r e).symm
      have step := areStablyEquivalent_facet b hk (r.reindex e) hoff
      have h := h0.trans (step.trans (hr'.addShift (-((if b then 1 else 0 : ℕ) : ℤ))))
      rw [hcard]
      simp only [Nat.cast_add, sub_sub, ← sub_eq_add_neg] at h ⊢
      exact h
    rintro τ hτ rfl r₂ h
    exact ⟨r₂, h⟩

end SpatialRefinement

end Canon.LinkHomology

end
