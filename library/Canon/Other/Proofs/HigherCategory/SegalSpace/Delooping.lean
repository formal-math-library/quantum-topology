import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Delooping of a symmetric monoidal multi-simplicial space

A diagram of `n`-uple simplicial spaces over finite pointed sets is turned into an
`(n + 1)`-uple simplicial space by restricting along the functor from `Δ^op` to finite pointed
sets which sends `[a]` to `⟨a⟩`.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

namespace SegalGamma

/-- The edge `{i, i + 1}` of `[a]` covers the edge `{j, j + 1}` of `[b]` under `θ`. -/
def Covers {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin a.len) (j : Fin b.len) : Prop :=
  (θ.toOrderHom i.castSucc).val ≤ j.val ∧ j.val < (θ.toOrderHom i.succ).val

instance {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin a.len) (j : Fin b.len) :
    Decidable (Covers θ i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma Covers.unique {a b : SimplexCategory} {θ : a ⟶ b} {i i' : Fin a.len} {j : Fin b.len}
    (h : Covers θ i j) (h' : Covers θ i' j) : i = i' := by
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this h' h (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have : (θ.toOrderHom i.succ).val ≤ (θ.toOrderHom i'.castSucc).val :=
    θ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 hlt)
  exact absurd (lt_of_lt_of_le h.2 (this.trans h'.1)) (lt_irrefl _)

/-- The pointed map `⟨b⟩ ⟶ ⟨a⟩` induced by `θ : [a] ⟶ [b]`: an edge of `[b]` goes to the edge of
`[a]` whose image contains it, and to the base point if there is none. -/
def ofSimplexHom {a b : SimplexCategory} (θ : a ⟶ b) : mk b.len ⟶ mk a.len :=
  ⟨fun j ↦ if h : ∃ i, Covers θ i j then some (Fin.find _ h) else none⟩

lemma ofSimplexHom_eq_some_iff {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin b.len)
    (i : Fin a.len) : (ofSimplexHom θ).toFun j = some i ↔ Covers θ i j := by
  simp only [ofSimplexHom]
  split_ifs with h
  · exact ⟨fun e ↦ Option.some.inj e ▸ Fin.find_spec h,
      fun e ↦ congrArg some ((Fin.find_spec h).unique e)⟩
  · simp only [false_iff]
    exact fun e ↦ h ⟨i, e⟩

lemma exists_covers_of_between {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin b.len) :
    ∀ (d : ℕ) (p q : Fin (a.len + 1)), q.val = p.val + d → (θ.toOrderHom p).val ≤ j.val →
      j.val < (θ.toOrderHom q).val → ∃ i : Fin a.len, p ≤ i.castSucc ∧ i.succ ≤ q ∧ Covers θ i j
  | 0, p, q, hd, hp, hq => by
    rw [show q = p from Fin.ext hd] at hq
    omega
  | d + 1, p, q, hd, hp, hq => by
    have hlt : p.val + d < a.len := by omega
    by_cases hm : (θ.toOrderHom (⟨p.val + d, hlt⟩ : Fin a.len).castSucc).val ≤ j.val
    · exact ⟨⟨p.val + d, hlt⟩, by simp [Fin.le_def], by simp [Fin.le_def, hd]; omega,
        hm, by rwa [show (⟨p.val + d, hlt⟩ : Fin a.len).succ =
          q from Fin.ext (by simp [hd]; omega)]⟩
    · obtain ⟨i, h₁, h₂, h₃⟩ := exists_covers_of_between θ j d p
        (⟨p.val + d, hlt⟩ : Fin a.len).castSucc rfl hp (not_le.1 hm)
      exact ⟨i, h₁, h₂.trans (by simp [Fin.le_def, hd]), h₃⟩

/-- The functor `Δ^op ⥤ Γ` sending `[a]` to `⟨a⟩`. -/
def ofSimplex : SimplexCategoryᵒᵖ ⥤ SegalGamma where
  obj a := mk a.unop.len
  map θ := ofSimplexHom θ.unop
  map_id a := by
    refine Hom.ext (funext fun j ↦ ?_)
    rw [(ofSimplexHom_eq_some_iff _ j j).2 (by simp [Covers])]
    rfl
  map_comp {a b c} θ φ := by
    refine Hom.ext (funext fun j ↦ Option.ext fun i ↦ ?_)
    show _ ↔ ((ofSimplexHom θ.unop).toFun j).bind (ofSimplexHom φ.unop).toFun = some i
    rw [Option.bind_eq_some_iff, ofSimplexHom_eq_some_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨k, k₁, k₂, hk⟩ := exists_covers_of_between θ.unop j
        _ (φ.unop.toOrderHom i.castSucc) (φ.unop.toOrderHom i.succ)
        (Nat.add_sub_cancel' (φ.unop.toOrderHom.monotone (Fin.castSucc_le_succ i))).symm h₁ h₂
      exact ⟨k, (ofSimplexHom_eq_some_iff _ _ _).2 hk, (ofSimplexHom_eq_some_iff _ _ _).2
        ⟨by simpa [Fin.le_def] using k₁, by simpa [Fin.le_def, Nat.succ_le_iff] using k₂⟩⟩
    · rintro ⟨k, hk, hi⟩
      rw [ofSimplexHom_eq_some_iff] at hk hi
      exact ⟨(Fin.le_def.1 (θ.unop.toOrderHom.monotone
          (show φ.unop.toOrderHom i.castSucc ≤ k.castSucc from hi.1))).trans hk.1,
        hk.2.trans_le (Fin.le_def.1 (θ.unop.toOrderHom.monotone
          (show k.succ ≤ φ.unop.toOrderHom i.succ from hi.2)))⟩

end SegalGamma

/-- Split off the first index of an `(n + 1)`-fold multi-simplex. -/
def MultiSimplex.uncons (n : ℕ) : MultiSimplex (n + 1) ⥤ SimplexCategory × MultiSimplex n where
  obj v := (v 0, fun i ↦ v i.succ)
  map f := (f 0, fun i ↦ f i.succ)

namespace GammaSpace

/-- The delooping of a diagram of `n`-uple simplicial spaces over finite pointed sets: the
`(n + 1)`-uple simplicial space whose value at `[a]` in the first index is the diagram at `⟨a⟩`.



-/
def deloop {n : ℕ} (A : GammaSpace n) : MultiSimplicialSpace (n + 1) :=
  (MultiSimplex.uncons n).op ⋙
    (prodOpEquiv SimplexCategory (D := MultiSimplex n)).functor ⋙
      Functor.prod SegalGamma.ofSimplex (𝟭 _) ⋙ A

end GammaSpace

end Canon
