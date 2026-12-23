import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Mathlib.Data.Prod.Lex

/-!
# The diagonal of the cellular maps under a map is final

Two cellular maps `χ, χ'` into `[k]` under a third are refined by chains in the pairs of places
with equal values. Such a chain extends canonically by the pairs comparable to all others, so the
refinements of `χ` and `χ'` form a contractible category: the diagonal of the cellular maps
actively under `d` is final, as is that of the bar index.
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon

namespace MultiSimplex

section CommonRefinement

variable {a b k : ℕ} (χ : Fin (a + 1) →o Fin (k + 1)) (χ' : Fin (b + 1) →o Fin (k + 1))

/-- The pairs of places with equal values comparable to all such pairs. -/
def centralPairs : Set (Fin (a + 1) × Fin (b + 1)) :=
  {p | χ p.1 = χ' p.2 ∧ ∀ q, χ q.1 = χ' q.2 → p ≤ q ∨ q ≤ p}

/-- Every common value is that of a central pair. -/
theorem exists_mem_centralPairs {v : Fin (k + 1)} (h : ∃ x, χ x = v) (h' : ∃ y, χ' y = v) :
    ∃ p ∈ centralPairs χ χ', χ p.1 = v := by
  classical
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  let S := Finset.univ.filter fun x ↦ χ x = v
  let S' := Finset.univ.filter fun y ↦ χ' y = v
  have hS : S.Nonempty := ⟨x, by simpa [S] using hx⟩
  have hS' : S'.Nonempty := ⟨y, by simpa [S'] using hy⟩
  have e : χ (S.max' hS) = v := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have e' : χ' (S'.max' hS') = v := (Finset.mem_filter.1 (S'.max'_mem hS')).2
  refine ⟨(S.max' hS, S'.max' hS'), ⟨e.trans e'.symm, fun q hq ↦ ?_⟩, e⟩
  rcases lt_trichotomy (χ q.1) v with hv | hv | hv
  · exact .inr ⟨le_of_lt (χ.monotone.reflect_lt (hv.trans_eq e.symm)),
      le_of_lt (χ'.monotone.reflect_lt ((hq.symm.trans_lt hv).trans_eq e'.symm))⟩
  · exact .inr ⟨S.le_max' _ (by simpa [S] using hv), S'.le_max' _ (by simpa [S', ← hq] using hv)⟩
  · exact .inl ⟨le_of_lt (χ.monotone.reflect_lt (e.trans_lt hv)),
      le_of_lt (χ'.monotone.reflect_lt (e'.trans_lt (hv.trans_eq hq)))⟩

variable {χ χ'} {m : ℕ} (u : Fin (m + 1) →o Fin (a + 1)) (u' : Fin (m + 1) →o Fin (b + 1))

/-- A chain of pairs with equal values and the central pairs are the places of one chain without
repetition, cellular over `[k]` when both maps are. -/
theorem exists_chain_union (hu : ∀ t, χ (u t) = χ' (u' t))
    (hχ : ∀ t : Fin a, (χ t.succ : ℕ) ≤ χ t.castSucc + 1)
    (hχ' : ∀ t : Fin b, (χ' t.succ : ℕ) ≤ χ' t.castSucc + 1) :
    ∃ (L : ℕ) (w : Fin (L + 1) →o Fin (a + 1)) (w' : Fin (L + 1) →o Fin (b + 1)),
      (∀ t, χ (w t) = χ' (w' t)) ∧
      (∀ t : Fin L, (χ (w t.succ) : ℕ) ≤ χ (w t.castSucc) + 1) ∧
      Function.Injective (fun t ↦ (w t, w' t)) ∧
      Set.range (fun t ↦ (w t, w' t)) =
        Set.range (fun t ↦ (u t, u' t)) ∪ centralPairs χ χ' := by
  classical
  let U := Set.range (fun t ↦ (u t, u' t)) ∪ centralPairs χ χ'
  have hU : ∀ p ∈ U, χ p.1 = χ' p.2 := by
    rintro p (⟨t, rfl⟩ | hp)
    exacts [hu t, hp.1]
  have hc : ∀ p ∈ U, ∀ q ∈ U, p ≤ q ∨ q ≤ p := by
    rintro p (⟨t, rfl⟩ | hp) q hq
    · obtain ⟨t', rfl⟩ | hq := hq
      · exact (le_total t t').imp (fun h ↦ ⟨u.monotone h, u'.monotone h⟩)
          fun h ↦ ⟨u.monotone h, u'.monotone h⟩
      · exact (hq.2 _ (hu t)).symm
    · exact hp.2 q (hU q hq)
  let S : Finset (Fin (a + 1) ×ₗ Fin (b + 1)) := Finset.univ.filter fun p ↦ ofLex p ∈ U
  have hS : ∀ p, p ∈ S ↔ ofLex p ∈ U := fun p ↦ by simp [S]
  obtain ⟨L, hL⟩ : ∃ L, S.card = L + 1 := ⟨S.card - 1, (Nat.succ_pred_eq_of_pos
    (Finset.card_pos.2 ⟨toLex (u 0, u' 0), (hS _).2 (.inl ⟨0, rfl⟩)⟩)).symm⟩
  let e := S.orderIsoOfFin hL
  let p : Fin (L + 1) → Fin (a + 1) × Fin (b + 1) := fun t ↦ ofLex (e t).1
  have hp : ∀ t, p t ∈ U := fun t ↦ (hS _).1 (e t).2
  have hmono : Monotone p := fun t t' h ↦ (hc _ (hp t) _ (hp t')).elim id fun hle ↦
    (congrArg p (le_antisymm h (e.le_iff_le.1 (Prod.Lex.toLex_mono hle)))).le
  refine ⟨L, ⟨fun t ↦ (p t).1, fun _ _ h ↦ (hmono h).1⟩, ⟨fun t ↦ (p t).2,
    fun _ _ h ↦ (hmono h).2⟩, fun t ↦ hU _ (hp t), fun t ↦ ?_, fun t t' h ↦ ?_, ?_⟩
  · by_contra hlt
    replace hlt : (χ (p t.castSucc).1 : ℕ) + 1 < χ (p t.succ).1 := not_le.1 hlt
    let v : Fin (k + 1) :=
      ⟨χ (p t.castSucc).1 + 1, by have := (χ (p t.succ).1).isLt; omega⟩
    have h₀ : χ (p t.castSucc).1 < v := Fin.lt_def.2 (Nat.lt_succ_self _)
    have h₁ : v < χ (p t.succ).1 := Fin.lt_def.2 hlt
    have hle := hmono (Fin.castSucc_le_succ t)
    obtain ⟨x, -, -, hx⟩ := LiftedChain.exists_eq_of_forall_not_skip χ v
      (fun s h ↦ by have := hχ s; have := h.1; have := h.2; simp only [Fin.lt_def] at *; omega)
      hle.1 h₀.le h₁.le
    obtain ⟨y, -, -, hy⟩ := LiftedChain.exists_eq_of_forall_not_skip χ' v
      (fun s h ↦ by have := hχ' s; have := h.1; have := h.2; simp only [Fin.lt_def] at *; omega)
      hle.2 ((hU _ (hp _)).symm.trans_le h₀.le) (h₁.le.trans_eq (hU _ (hp _)))
    obtain ⟨q, hq, hqv⟩ := exists_mem_centralPairs χ χ' ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨s, hs⟩ : ∃ s, p s = q := ⟨e.symm ⟨toLex q, (hS _).2 (.inr hq)⟩, by simp [p]⟩
    rcases le_or_gt s t.castSucc with h | h
    · exact (χ.monotone (hmono h).1).not_gt (by rw [hs, hqv]; exact h₀)
    · exact (χ.monotone (hmono (Fin.castSucc_lt_iff_succ_le.1 h)).1).not_gt
        (by rw [hs, hqv]; exact h₁)
  · exact e.injective (Subtype.ext (ofLex.injective h))
  · ext q
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hp t, fun hq ↦ ⟨e.symm ⟨toLex q, (hS _).2 hq⟩,
      congrArg (fun z : S ↦ ofLex z.1) (e.apply_symm_apply _)⟩⟩

end CommonRefinement

variable {n : ℕ} {k : MultiSimplex n} (d : (Over k)ᵒᵖ)
  {A B : (activeUnder d).FullSubcategory}

/-- The pairs of places of a common refinement in each direction. -/
def refinementPairs (X : StructuredArrow (A, B) (Functor.diag (activeUnder d).FullSubcategory))
    (i : Fin n) :
    Set (Fin ((A.obj.left.unop.obj.left i).len + 1) × Fin ((B.obj.left.unop.obj.left i).len + 1)) :=
  Set.range fun t ↦ ((X.hom.1.hom.left.unop.hom.left i).toOrderHom t,
    (X.hom.2.hom.left.unop.hom.left i).toOrderHom t)

variable {d}
  {X Y : StructuredArrow (A, B) (Functor.diag (activeUnder d).FullSubcategory)}

/-- A map of common refinements shrinks the pairs of places. -/
theorem refinementPairs_subset (f : X ⟶ Y) (i : Fin n) :
    refinementPairs d Y i ⊆ refinementPairs d X i := by
  rintro _ ⟨t, rfl⟩
  refine ⟨(f.right.hom.left.unop.hom.left i).toOrderHom t, Prod.ext ?_ ?_⟩
  · exact congrArg (fun g : A ⟶ Y.right ↦ (g.hom.left.unop.hom.left i).toOrderHom t)
      (congrArg Prod.fst (StructuredArrow.w f))
  · exact congrArg (fun g : B ⟶ Y.right ↦ (g.hom.left.unop.hom.left i).toOrderHom t)
      (congrArg Prod.snd (StructuredArrow.w f))

/-- There is at most one map out of a common refinement without repetition, and there is one
onto every refinement with fewer pairs of places. -/
theorem existsUnique_refinementMap
    (hX : ∀ i, Function.Injective fun t ↦ ((X.hom.1.hom.left.unop.hom.left i).toOrderHom t,
      (X.hom.2.hom.left.unop.hom.left i).toOrderHom t)) :
    Subsingleton (X ⟶ Y) ∧ ((∀ i, refinementPairs d Y i ⊆ refinementPairs d X i) →
      Nonempty (X ⟶ Y)) := by
  refine ⟨⟨fun f g ↦ ?_⟩, fun h ↦ ?_⟩
  · refine StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun i ↦
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ hX i ?_))))))))
    have hw := (StructuredArrow.w f).trans (StructuredArrow.w g).symm
    exact Prod.ext
      (congrArg (fun e : A ⟶ Y.right ↦ (e.hom.left.unop.hom.left i).toOrderHom t)
        (congrArg Prod.fst hw))
      (congrArg (fun e : B ⟶ Y.right ↦ (e.hom.left.unop.hom.left i).toOrderHom t)
        (congrArg Prod.snd hw))
  choose r hr using fun i t ↦ h i ⟨t, rfl⟩
  have hr₁ := fun i t ↦ congrArg Prod.fst (hr i t)
  have hr₂ := fun i t ↦ congrArg Prod.snd (hr i t)
  let u : Y.right.obj.left.unop.obj.left ⟶ X.right.obj.left.unop.obj.left := fun i ↦
    SimplexCategory.Hom.mk ⟨r i, fun t t' htt ↦ by
      by_contra hlt
      refine (not_le.1 hlt).ne' (hX i (le_antisymm ?_ ?_))
      · exact ((hr i t).trans_le (Prod.mk_le_mk.2
          ⟨(Y.hom.1.hom.left.unop.hom.left i).toOrderHom.monotone htt,
            (Y.hom.2.hom.left.unop.hom.left i).toOrderHom.monotone htt⟩)).trans_eq (hr i t').symm
      · exact ⟨(X.hom.1.hom.left.unop.hom.left i).toOrderHom.monotone (not_le.1 hlt).le,
          (X.hom.2.hom.left.unop.hom.left i).toOrderHom.monotone (not_le.1 hlt).le⟩⟩
  have hu₁ : u ≫ X.hom.1.hom.left.unop.hom.left = Y.hom.1.hom.left.unop.hom.left :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hr₁ i)))
  have hu₂ : u ≫ X.hom.2.hom.left.unop.hom.left = Y.hom.2.hom.left.unop.hom.left :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hr₂ i)))
  have hover : u ≫ X.right.obj.left.unop.obj.hom = Y.right.obj.left.unop.obj.hom := by
    exact (congrArg (u ≫ ·) (Over.w X.hom.1.hom.left.unop.hom).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ A.obj.left.unop.obj.hom) hu₁).trans (Over.w Y.hom.1.hom.left.unop.hom)))
  have hmark : Y.right.obj.hom.unop.left ≫ u = X.right.obj.hom.unop.left := by
    refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ hX i ?_))
    refine (hr i _).trans (Prod.ext ?_ ?_)
    · exact congrArg (fun e : d.unop.left ⟶ A.obj.left.unop.obj.left ↦ (e i).toOrderHom q)
        (congrArg (fun g ↦ g.unop.left) ((CostructuredArrow.w Y.hom.1.hom).trans
          (CostructuredArrow.w X.hom.1.hom).symm))
    · exact congrArg (fun e : d.unop.left ⟶ B.obj.left.unop.obj.left ↦ (e i).toOrderHom q)
        (congrArg (fun g ↦ g.unop.left) ((CostructuredArrow.w Y.hom.2.hom).trans
          (CostructuredArrow.w X.hom.2.hom).symm))
  let q : Y.right.obj.left.unop ⟶ X.right.obj.left.unop :=
    ObjectProperty.homMk (Over.homMk u hover)
  refine ⟨StructuredArrow.homMk (ObjectProperty.homMk (CostructuredArrow.homMk q.op
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext hmark)))) (Prod.ext ?_ ?_)⟩
  · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hu₁))))
  · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hu₂))))

/-- Chains with equal values through all marked pairs form a common refinement without
repetition. -/
theorem exists_refinement (m : MultiSimplex n) (u : m ⟶ A.obj.left.unop.obj.left)
    (u' : m ⟶ B.obj.left.unop.obj.left)
    (hu : u ≫ A.obj.left.unop.obj.hom = u' ≫ B.obj.left.unop.obj.hom)
    (hm : ∀ i q, ∃ t, (u i).toOrderHom t = (A.obj.hom.unop.left i).toOrderHom q ∧
      (u' i).toOrderHom t = (B.obj.hom.unop.left i).toOrderHom q) :
    ∃ Z : StructuredArrow (A, B) (Functor.diag (activeUnder d).FullSubcategory),
      (∀ i, Function.Injective fun t ↦ ((Z.hom.1.hom.left.unop.hom.left i).toOrderHom t,
        (Z.hom.2.hom.left.unop.hom.left i).toOrderHom t)) ∧
      ∀ i, refinementPairs d Z i =
        Set.range (fun t ↦ ((u i).toOrderHom t, (u' i).toOrderHom t)) ∪
          centralPairs (A.obj.left.unop.obj.hom i).toOrderHom
            (B.obj.left.unop.obj.hom i).toOrderHom := by
  choose L w w' hw hcell hinj hrange using fun i ↦
    exists_chain_union (u i).toOrderHom (u' i).toOrderHom
      (fun t ↦ congrArg (fun g : m ⟶ k ↦ (g i).toOrderHom t) hu)
      (fun t ↦ A.obj.left.unop.property i t) (fun t ↦ B.obj.left.unop.property i t)
  have hmem : ∀ i q, ∃ r, w i r = (A.obj.hom.unop.left i).toOrderHom q ∧
      w' i r = (B.obj.hom.unop.left i).toOrderHom q := fun i q ↦ by
    obtain ⟨t, ht, ht'⟩ := hm i q
    obtain ⟨r, hr⟩ := (hrange i).ge (.inl ⟨t, rfl⟩)
    exact ⟨r, (congrArg Prod.fst hr).trans ht, (congrArg Prod.snd hr).trans ht'⟩
  choose r hr hr' using hmem
  let M : MultiSimplex n := fun i ↦ ⦋L i⦌
  let W : M ⟶ A.obj.left.unop.obj.left := fun i ↦ SimplexCategory.Hom.mk (w i)
  let W' : M ⟶ B.obj.left.unop.obj.left := fun i ↦ SimplexCategory.Hom.mk (w' i)
  let h : d.unop.left ⟶ M := fun i ↦ SimplexCategory.Hom.mk ⟨r i, fun q q' hq ↦ by
    by_contra hlt
    refine (not_le.1 hlt).ne' (hinj i (le_antisymm ?_ ?_))
    · exact ⟨(hr i q).trans_le (((A.obj.hom.unop.left i).toOrderHom.monotone hq).trans_eq
        (hr i q').symm), (hr' i q).trans_le
          (((B.obj.hom.unop.left i).toOrderHom.monotone hq).trans_eq (hr' i q').symm)⟩
    · exact ⟨(w i).monotone (not_le.1 hlt).le, (w' i).monotone (not_le.1 hlt).le⟩⟩
  have hW : W' ≫ B.obj.left.unop.obj.hom = W ≫ A.obj.left.unop.obj.hom :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ (hw i t).symm))
  have hh : h ≫ W = A.obj.hom.unop.left :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hr i)))
  have hh' : h ≫ W' = B.obj.hom.unop.left :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hr' i)))
  let O : (cellularOver k).FullSubcategory :=
    ⟨Over.mk (W ≫ A.obj.left.unop.obj.hom), fun i t ↦ hcell i t⟩
  have hact : IsActive h := fun i ↦ by
    constructor
    · refine hinj i (le_antisymm ?_
        (Prod.mk_le_mk.2 ⟨(w i).monotone (Fin.zero_le _), (w' i).monotone (Fin.zero_le _)⟩))
      exact ⟨((hr i 0).trans (A.property i).1).trans_le (Fin.zero_le _),
        ((hr' i 0).trans (B.property i).1).trans_le (Fin.zero_le _)⟩
    · refine hinj i (le_antisymm
        (Prod.mk_le_mk.2 ⟨(w i).monotone (Fin.le_last _), (w' i).monotone (Fin.le_last _)⟩) ?_)
      exact ⟨(Fin.le_last _).trans_eq ((hr i _).trans (A.property i).2).symm,
        (Fin.le_last _).trans_eq ((hr' i _).trans (B.property i).2).symm⟩
  let Z₀ : (activeUnder d).FullSubcategory :=
    ⟨CostructuredArrow.mk (Y := op O) (Over.homMk h (by
      show h ≫ W ≫ A.obj.left.unop.obj.hom = _
      rw [← Category.assoc, hh]
      exact Over.w A.obj.hom.unop) : d.unop ⟶ O.obj).op, hact⟩
  let qA : O ⟶ A.obj.left.unop := ObjectProperty.homMk (Over.homMk W rfl)
  let qB : O ⟶ B.obj.left.unop := ObjectProperty.homMk (Over.homMk W' hW)
  exact ⟨StructuredArrow.mk (Y := Z₀)
    (ObjectProperty.homMk (CostructuredArrow.homMk qA.op
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext hh))),
     ObjectProperty.homMk (CostructuredArrow.homMk qB.op
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext hh')))), hinj, hrange⟩

variable (d) in
/-- The diagonal of the cellular maps actively under `d` is final. -/
theorem isWeakEquivalence_nerve_diag_activeUnder
    (l : (activeUnder d).FullSubcategory × (activeUnder d).FullSubcategory) :
    IsWeakEquivalence (terminal.from
      (nerve (StructuredArrow l (Functor.diag (activeUnder d).FullSubcategory)))) := by
  obtain ⟨A, B⟩ := l
  have hAB : A.obj.hom.unop.left ≫ A.obj.left.unop.obj.hom =
      B.obj.hom.unop.left ≫ B.obj.left.unop.obj.hom :=
    (Over.w A.obj.hom.unop).trans (Over.w B.obj.hom.unop).symm
  obtain ⟨T, hTi, hT⟩ := exists_refinement _ _ _ hAB fun i q ↦ ⟨q, rfl, rfl⟩
  have hmark : ∀ (X : StructuredArrow (A, B) (Functor.diag (activeUnder d).FullSubcategory))
      i q, ∃ t, (X.hom.1.hom.left.unop.hom.left i).toOrderHom t =
          (A.obj.hom.unop.left i).toOrderHom q ∧
        (X.hom.2.hom.left.unop.hom.left i).toOrderHom t =
          (B.obj.hom.unop.left i).toOrderHom q := fun X i q ↦
    ⟨(X.right.obj.hom.unop.left i).toOrderHom q,
      congrArg (fun g : op A.obj.left.unop.obj ⟶ d ↦ (g.unop.left i).toOrderHom q)
        (CostructuredArrow.w X.hom.1.hom),
      congrArg (fun g : op B.obj.left.unop.obj ⟶ d ↦ (g.unop.left i).toOrderHom q)
        (CostructuredArrow.w X.hom.2.hom)⟩
  choose G hGi hG using fun X : StructuredArrow (A, B)
      (Functor.diag (activeUnder d).FullSubcategory) ↦
    exists_refinement _ X.hom.1.hom.left.unop.hom.left X.hom.2.hom.left.unop.hom.left
      ((Over.w X.hom.1.hom.left.unop.hom).trans (Over.w X.hom.2.hom.left.unop.hom).symm) (hmark X)
  refine isWeakEquivalence_terminalFrom_nerve_of_subsingleton G T
    (fun X Y ↦ (existsUnique_refinementMap (hGi X)).1)
    (fun X ↦ (existsUnique_refinementMap (hGi X)).2 fun i ↦
      Set.subset_union_left.trans (hG X i).ge)
    (fun X ↦ (existsUnique_refinementMap (hGi X)).2 fun i ↦ ?_)
    fun {X Y} f ↦ (existsUnique_refinementMap (hGi X)).2 fun i ↦ ?_
  · rw [hT, hG]
    refine Set.union_subset_union_left _ ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨t, h, h'⟩ := hmark X i q
    exact ⟨t, Prod.ext h h'⟩
  · rw [hG, hG]
    exact Set.union_subset_union_left _ (refinementPairs_subset f i)

/-- The diagonal of the bar index is final. -/
theorem isWeakEquivalence_nerve_diag_barIndex (φ : one n ⟶ k)
    (l : (BarIndex φ)ᵒᵖ × (BarIndex φ)ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag (BarIndex φ)ᵒᵖ)))) :=
  isWeakEquivalence_nerve_structuredArrow_diag_of_isEquivalence (barUnder φ)
    (isWeakEquivalence_nerve_diag_activeUnder (op (Over.mk φ))) l

end MultiSimplex

end Canon
