import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Tangle.Higher.Glue
import Canon.Tangle.Higher.Tang
import Canon.HigherCat.NUple

/-!
# The strict Segal condition for framed tangles, in every direction

Two families of framed tangles whose last and first intervals in a direction `i` agree, together
with the tangles and framings over them and with all intervals of the other directions, glue in
exactly one way to a family with the intervals of both.

## Main results

* `HigherTangle.TangSimplex.existsUnique_glue_direction`: the statement for simplices.
* `HigherTangle.Tang.existsUnique_slice_glue`: the statement for the slices of the space of
  framed tangles.
-/

open CategoryTheory Opposite Simplicial

namespace HigherTangle

open HigherBord

variable {r e n l : ℕ} {k k₀ k₁ k₂ : Fin (e + n) → ℕ}

/-- Two selected intervals with the same index have the same end points. -/
theorem intSimplex_congr_index {p : ℕ} (I : IntSimplex p l) {x y : Fin (p + 1)}
    (h : (x : ℕ) = y) : I.a x = I.a y ∧ I.b x = I.b y := by
  rw [Fin.ext h]
  exact ⟨rfl, rfl⟩

/-- Gluing in the direction `i`.  Let `g₁` and `g₂` select, among `k i + 1` intervals, the first
`k₁ i + 1` and the last `k₂ i + 1`, and all intervals in the other directions.  Two families of
framed tangles that agree over the interval they share are the parts of exactly one family. -/
theorem TangSimplex.existsUnique_glue_direction (i : Fin (e + n)) (hk : k i = k₁ i + k₂ i)
    (hk₀ : k₀ i = 0) (hne : ∀ j, j ≠ i → k₁ j = k j ∧ k₂ j = k j ∧ k₀ j = k j)
    (g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)) (g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1))
    (c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)) (c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1))
    (hg₁ : ∀ j x, (g₁ j x : ℕ) = x)
    (hg₂ : ∀ j x, (g₂ j x : ℕ) = if j = i then (x : ℕ) + k₁ j else x)
    (hc₁ : ∀ j x, (c₁ j x : ℕ) = if j = i then k₁ j else x) (hc₂ : ∀ j x, (c₂ j x : ℕ) = x)
    (σ₁ : TangSimplex r e n k₁ l) (σ₂ : TangSimplex r e n k₂ l)
    (h : σ₁.reindex c₁ = σ₂.reindex c₂) :
    ∃! σ : TangSimplex r e n k l, σ.reindex g₁ = σ₁ ∧ σ.reindex g₂ = σ₂ := by
  have hover : ∀ j x, ((σ₁.I j).a (c₁ j x) = (σ₂.I j).a (c₂ j x)) ∧
      (σ₁.I j).b (c₁ j x) = (σ₂.I j).b (c₂ j x) := fun j x =>
    ⟨congrArg (fun τ : TangSimplex r e n k₀ l => (τ.I j).a x) h,
      congrArg (fun τ : TangSimplex r e n k₀ l => (τ.I j).b x) h⟩
  have hi₁ : ∀ x, c₁ i x = Fin.last (k₁ i) := fun x => Fin.ext ((hc₁ i x).trans (if_pos rfl))
  have hi₂ : c₂ i 0 = 0 := Fin.ext (hc₂ i 0)
  have ha : (σ₁.I i).a (Fin.last (k₁ i)) = (σ₂.I i).a 0 := by
    rw [← hi₁ 0, ← hi₂]
    exact (hover i 0).1
  have hb : (σ₁.I i).b (Fin.last (k₁ i)) = (σ₂.I i).b 0 := by
    rw [← hi₁ 0, ← hi₂]
    exact (hover i 0).2
  -- the intervals of the glued family
  let I : ∀ j, IntSimplex (k j) l := fun j =>
    if hj : j = i then
      ((σ₁.I i).concat (σ₂.I i) ha hb).reindex
        (Fin.castOrderIso (by rw [hj, hk] : k j + 1 = k₁ i + k₂ i + 1)).toOrderEmbedding.toOrderHom
    else
      (σ₁.I j).reindex
        (Fin.castOrderIso (by rw [(hne j hj).1] : k j + 1 = k₁ j + 1)).toOrderEmbedding.toOrderHom
  have hI₁ : ∀ j, (I j).reindex (g₁ j) = σ₁.I j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [I, dif_pos]
      rw [← IntSimplex.reindex_comp]
      exact IntSimplex.reindex_concat_front _ _ ha hb _ fun x => by simp [hg₁]
    · simp only [I, dif_neg hj]
      rw [← IntSimplex.reindex_comp]
      refine IntSimplex.ext (funext fun x => (intSimplex_congr_index (σ₁.I j) ?_).1)
        (funext fun x => (intSimplex_congr_index (σ₁.I j) ?_).2) <;>
        exact hg₁ j x
  have hI₂ : ∀ j, (I j).reindex (g₂ j) = σ₂.I j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [I, dif_pos]
      rw [← IntSimplex.reindex_comp]
      exact IntSimplex.reindex_concat_back _ _ ha hb _ fun x => by simp [hg₂]
    · simp only [I, dif_neg hj]
      rw [← IntSimplex.reindex_comp]
      obtain ⟨h1, h2, h0⟩ := hne j hj
      refine IntSimplex.ext (funext fun x => ?_) (funext fun x => ?_)
      · exact ((intSimplex_congr_index _ (y := c₁ j (x.cast (by rw [h2, h0])))
          (by simp [hg₂, hc₁, hj])).1.trans (hover j _).1).trans
          (intSimplex_congr_index _ (by simp [hc₂])).1
      · exact ((intSimplex_congr_index _ (y := c₁ j (x.cast (by rw [h2, h0])))
          (by simp [hg₂, hc₁, hj])).2.trans (hover j _).2).trans
          (intSimplex_congr_index _ (by simp [hc₂])).2
  have h₁ : boxFamily σ₁.I ⊆ boxFamily I := by
    rw [← funext hI₁]
    exact boxFamily_reindex_subset I g₁
  have h₂ : boxFamily σ₂.I ⊆ boxFamily I := by
    rw [← funext hI₂]
    exact boxFamily_reindex_subset I g₂
  -- end points
  have hlast : ∀ j, j ≠ i → g₁ j (Fin.last _) = Fin.last _ ∧ g₂ j (Fin.last _) = Fin.last _ :=
    fun j hj => ⟨Fin.ext (by simp [hg₁, (hne j hj).1]),
      Fin.ext (by simp [hg₂, hj, (hne j hj).2.1])⟩
  have hzero : ∀ j, g₁ j 0 = 0 := fun j => Fin.ext (by simp [hg₁])
  have hlast₂ : g₂ i (Fin.last _) = Fin.last _ := Fin.ext (by simp [hg₂, hk, add_comm])
  have hshared : g₂ i 0 = g₁ i (Fin.last _) := Fin.ext (by simp [hg₁, hg₂])
  have hcover : boxFamily I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I := by
    intro q hq
    rw [← funext hI₁, ← funext hI₂]
    by_cases hlt : q.1 i < (I i).b (g₁ i (Fin.last _)) q.2
    · refine Or.inl fun j => ⟨?_, ?_⟩
      · change (I j).a (g₁ j 0) q.2 < q.1 j
        rw [hzero]
        exact (hq j).1
      · by_cases hj : j = i
        · subst hj
          exact hlt
        · change q.1 j < (I j).b (g₁ j (Fin.last _)) q.2
          rw [(hlast j hj).1]
          exact (hq j).2
    · refine Or.inr fun j => ⟨?_, ?_⟩
      · change (I j).a (g₂ j 0) q.2 < q.1 j
        by_cases hj : j = i
        · subst hj
          rw [hshared]
          exact lt_of_lt_of_le ((I j).lt _ _) (not_lt.1 hlt)
        · rw [show g₂ j 0 = 0 from Fin.ext (by simp [hg₂, hj])]
          exact (hq j).1
      · change q.1 j < (I j).b (g₂ j (Fin.last _)) q.2
        by_cases hj : j = i
        · subst hj
          rw [hlast₂]
          exact (hq j).2
        · rw [(hlast j hj).2]
          exact (hq j).2
  have hoverlap : ∀ q, q ∈ boxFamily σ₁.I → q ∈ boxFamily σ₂.I →
      q ∈ boxFamily (fun j => (σ₁.I j).reindex (c₁ j)) := by
    intro q hq₁ hq₂ j
    by_cases hj : j = i
    · subst hj
      constructor
      · change (σ₁.I j).a (c₁ j 0) q.2 < q.1 j
        rw [hi₁, ha]
        exact (hq₂ j).1
      · change q.1 j < (σ₁.I j).b (c₁ j (Fin.last _)) q.2
        rw [hi₁]
        exact (hq₁ j).2
    · constructor
      · change (σ₁.I j).a (c₁ j 0) q.2 < q.1 j
        rw [show c₁ j 0 = 0 from Fin.ext (by simp [hc₁, hj])]
        exact (hq₁ j).1
      · change q.1 j < (σ₁.I j).b (c₁ j (Fin.last _)) q.2
        rw [show c₁ j (Fin.last _) = Fin.last _ from
          Fin.ext (by simp [hc₁, hj, (hne j hj).1, (hne j hj).2.2])]
        exact (hq₁ j).2
  have hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    have hc : σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₁.I j).reindex (c₁ j)) =
        σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₂.I j).reindex (c₂ j)) :=
      congrArg (fun τ : TangSimplex r e n k₀ l => τ.M) h
    have hsub₂ : boxFamily (fun j => (σ₂.I j).reindex (c₂ j)) ⊆ boxFamily σ₂.I :=
      boxFamily_reindex_subset σ₂.I c₂
    have hII : (fun j => (σ₁.I j).reindex (c₁ j)) = fun j => (σ₂.I j).reindex (c₂ j) :=
      congrArg (fun τ : TangSimplex r e n k₀ l => τ.I) h
    ext x
    constructor
    · rintro ⟨hx, hx₂⟩
      exact ⟨(hc.subset ⟨hx, hoverlap _ (σ₁.subset_box x hx) hx₂⟩).1, σ₁.subset_box x hx⟩
    · rintro ⟨hx, hx₁⟩
      refine ⟨(hc.symm.subset ⟨hx, ?_⟩).1, σ₂.subset_box x hx⟩
      change x.2 ∈ boxFamily (fun j => (σ₂.I j).reindex (c₂ j))
      rw [← hII]
      exact hoverlap _ hx₁ (σ₂.subset_box x hx)
  have hcut : ∀ (j : Fin (e + n)) (t : Fin (k j + 1)) (x : Total r (e + n) l),
      x ∈ σ₁.M ∪ σ₂.M → (I j).a t x.2.2 ≤ x.2.1 j → x.2.1 j ≤ (I j).b t x.2.2 →
        (x ∈ σ₁.M ∧ ∃ u, (σ₁.I j).a u x.2.2 ≤ x.2.1 j ∧ x.2.1 j ≤ (σ₁.I j).b u x.2.2) ∨
        (x ∈ σ₂.M ∧ ∃ u, (σ₂.I j).a u x.2.2 ≤ x.2.1 j ∧ x.2.1 j ≤ (σ₂.I j).b u x.2.2) := by
    intro j t x hx h1 h2
    rw [← hI₁ j, ← hI₂ j]
    by_cases hj : j = i
    · subst hj
      by_cases ht : (t : ℕ) ≤ k₁ j
      · have htu : g₁ j ⟨t, Nat.lt_succ_of_le ht⟩ = t := Fin.ext (hg₁ _ _)
        rcases hx with hx | hx
        · refine Or.inl ⟨hx, ⟨t, Nat.lt_succ_of_le ht⟩, ?_, ?_⟩ <;>
            simp only [IntSimplex.reindex_a, IntSimplex.reindex_b, htu] <;> assumption
        · refine Or.inr ⟨hx, 0, ?_, ?_⟩
          · have := (σ₂.subset_box x hx j).1.le
            rwa [← hI₂ j] at this
          · refine h2.trans ((I j).b_mono _ _ ?_ _)
            rw [hshared, Fin.le_def, hg₁]
            exact ht
      · have hlt : (t : ℕ) - k₁ j < k₂ j + 1 := by omega
        have htu : g₂ j ⟨t - k₁ j, hlt⟩ = t := Fin.ext (by simp [hg₂]; omega)
        rcases hx with hx | hx
        · refine Or.inl ⟨hx, Fin.last _, ?_, ?_⟩
          · refine ((I j).a_mono _ _ ?_ _).trans h1
            rw [Fin.le_def, hg₁, Fin.val_last]
            omega
          · have := (σ₁.subset_box x hx j).2.le
            rwa [← hI₁ j] at this
        · refine Or.inr ⟨hx, ⟨t - k₁ j, hlt⟩, ?_, ?_⟩ <;>
            simp only [IntSimplex.reindex_a, IntSimplex.reindex_b, htu] <;> assumption
    · obtain ⟨e1, e2, -⟩ := hne j hj
      rcases hx with hx | hx
      · refine Or.inl ⟨hx, t.cast (by rw [e1]), ?_, ?_⟩ <;>
          simp only [IntSimplex.reindex_a, IntSimplex.reindex_b,
            show g₁ j (t.cast (by rw [e1])) = t from Fin.ext (by simp [hg₁])] <;> assumption
      · refine Or.inr ⟨hx, t.cast (by rw [e2]), ?_, ?_⟩ <;>
          simp only [IntSimplex.reindex_a, IntSimplex.reindex_b,
            show g₂ j (t.cast (by rw [e2])) = t from Fin.ext (by simp [hg₂, hj])] <;> assumption
  obtain ⟨σ₀, hσI, hσM⟩ :=
    PBordSimplex.exists_glue I σ₁.toPBordSimplex σ₂.toPBordSimplex h₁ h₂ hcover hM hcut
  have hM₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    rw [hσM]
    exact Set.Subset.antisymm (fun x hx => ⟨Or.inl hx, σ₁.subset_box x hx⟩)
      fun x hx => hx.1.elim id fun hx₂ => (hM.symm.subset ⟨hx₂, hx.2⟩).1
  have hM₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I := by
    rw [hσM]
    exact Set.Subset.antisymm (fun x hx => ⟨Or.inr hx, σ₂.subset_box x hx⟩)
      fun x hx => hx.1.elim (fun hx₁ => (hM.subset ⟨hx₁, hx.2⟩).1) id
  have hagree : ∀ s v (hv₁ : v ∈ fibre σ₁.M s) (hv₂ : v ∈ fibre σ₂.M s) t,
      (σ₁.framing s).toFun ⟨v, hv₁⟩ t = (σ₂.framing s).toFun ⟨v, hv₂⟩ t := by
    intro s v hv₁ hv₂ t
    have hc : v ∈ fibre (σ₁.reindex c₁).M s :=
      ⟨hv₁, hoverlap _ (σ₁.subset_box _ hv₁) (σ₂.subset_box _ hv₂)⟩
    exact TangSimplex.framing_congr_simplex h s v hc (h ▸ hc) t
  have hcov₀ : boxFamily σ₀.I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I := hσI ▸ hcover
  let σ := TangSimplex.glue σ₀ σ₁ σ₂ hM₁ hM₂ hcov₀ hagree
  have hbox₁ : (fun j => (σ₀.I j).reindex (g₁ j)) = σ₁.I := hσI ▸ funext hI₁
  have hbox₂ : (fun j => (σ₀.I j).reindex (g₂ j)) = σ₂.I := hσI ▸ funext hI₂
  have hp₁ : σ.reindex g₁ = σ₁ := by
    refine TangSimplex.ext_framing (PBordSimplex.ext hbox₁ ?_) fun s v hv hv' t => ?_
    · change σ₀.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₀.I j).reindex (g₁ j)) = _
      rw [hbox₁, ← hM₁]
    · exact TangSimplex.glue_toFun_left σ₀ σ₁ σ₂ hM₁ hM₂ hcov₀ hagree s v hv' hv.1 t
  have hp₂ : σ.reindex g₂ = σ₂ := by
    refine TangSimplex.ext_framing (PBordSimplex.ext hbox₂ ?_) fun s v hv hv' t => ?_
    · change σ₀.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₀.I j).reindex (g₂ j)) = _
      rw [hbox₂, ← hM₂]
    · exact TangSimplex.glue_toFun_right σ₀ σ₁ σ₂ hM₁ hM₂ hcov₀ hagree s v hv' hv.1 t
  refine ⟨σ, ⟨hp₁, hp₂⟩, ?_⟩
  rintro τ ⟨ht₁, ht₂⟩
  have hτI : τ.I = I := by
    funext j
    have e1 : (τ.I j).reindex (g₁ j) = (I j).reindex (g₁ j) :=
      (congrArg (fun ρ : TangSimplex r e n k₁ l => ρ.I j) ht₁).trans (hI₁ j).symm
    have e2 : (τ.I j).reindex (g₂ j) = (I j).reindex (g₂ j) :=
      (congrArg (fun ρ : TangSimplex r e n k₂ l => ρ.I j) ht₂).trans (hI₂ j).symm
    refine IntSimplex.ext (funext fun t => ?_) (funext fun t => ?_) <;>
    · by_cases ht : (t : ℕ) ≤ k₁ j
      · rw [show t = g₁ j ⟨t, Nat.lt_succ_of_le ht⟩ from
          Fin.ext (hg₁ j ⟨t, Nat.lt_succ_of_le ht⟩).symm]
        first
          | exact congrFun (congrArg IntSimplex.a e1) _
          | exact congrFun (congrArg IntSimplex.b e1) _
      · obtain rfl : j = i := by
          by_contra hj
          have := (hne j hj).1
          omega
        have hlt : (t : ℕ) - k₁ j < k₂ j + 1 := by omega
        rw [show t = g₂ j ⟨t - k₁ j, hlt⟩ from Fin.ext (by simp [hg₂]; omega)]
        first
          | exact congrFun (congrArg IntSimplex.a e2) _
          | exact congrFun (congrArg IntSimplex.b e2) _
  have hτM₁ : τ.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I = σ₁.M := by
    have := congrArg (fun ρ : TangSimplex r e n k₁ l => ρ.M) ht₁
    change τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₁ j)) = σ₁.M at this
    rwa [hτI, funext hI₁] at this
  have hτM₂ : τ.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M := by
    have := congrArg (fun ρ : TangSimplex r e n k₂ l => ρ.M) ht₂
    change τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₂ j)) = σ₂.M at this
    rwa [hτI, funext hI₂] at this
  have hτ : τ.toPBordSimplex = σ₀ := by
    refine PBordSimplex.ext (hτI.trans hσI.symm) ?_
    rw [hσM]
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · exact (hcover (hτI ▸ τ.subset_box x hx)).imp (fun hb => hτM₁.subset ⟨hx, hb⟩)
        fun hb => hτM₂.subset ⟨hx, hb⟩
    · exact Set.union_subset (fun x hx => (hτM₁.symm.subset hx).1)
        fun x hx => (hτM₂.symm.subset hx).1
  refine TangSimplex.ext_framing hτ fun s v hv hv' t => ?_
  rcases hcov₀ (σ₀.subset_box _ hv') with hb | hb
  · have hv₁ : v ∈ fibre σ₁.M s := hM₁.symm.subset ⟨hv', hb⟩
    exact (TangSimplex.framing_congr_simplex ht₁ s v (ht₁ ▸ hv₁) hv₁ t).trans
      (TangSimplex.glue_toFun_left σ₀ σ₁ σ₂ hM₁ hM₂ hcov₀ hagree s v hv₁ hv' t).symm
  · have hv₂ : v ∈ fibre σ₂.M s := hM₂.symm.subset ⟨hv', hb⟩
    exact (TangSimplex.framing_congr_simplex ht₂ s v (ht₂ ▸ hv₂) hv₂ t).trans
      (TangSimplex.glue_toFun_right σ₀ σ₁ σ₂ hM₁ hM₂ hcov₀ hagree s v hv₂ hv' t).symm

/-- The value at an index of a morphism conjugated by equalities of objects is the value of the
morphism at the same index. -/
theorem toOrderHom_conj_val {a b a' b' : SimplexCategory} (h : a' = a) (h' : b = b') (g : a ⟶ b)
    (x : Fin (a'.len + 1)) :
    ((eqToHom h ≫ g ≫ eqToHom h').toOrderHom x : ℕ) =
      g.toOrderHom (x.cast (by rw [h])) := by
  subst h h'
  simp

/-- A slice functor keeps the indices in the directions that it fixes, and acts by the given map
in its own direction. -/
theorem sliceFunctor_map_val {d : ℕ} (i : Fin d) (k : Fin d → SimplexCategory)
    {a b : SimplexCategory} (g : a ⟶ b) (j : Fin d)
    (x : Fin (((HigherCat.sliceFunctor i k).obj a j).len + 1)) (f : ℕ → ℕ)
    (hf : ∀ y, (g.toOrderHom y : ℕ) = f y) :
    (((HigherCat.sliceFunctor i k).map g j).toOrderHom x : ℕ) =
      if j = i then f x else (x : ℕ) := by
  by_cases hj : j = i
  · have h := Functor.congr_hom (if_pos hj : (if j = i then 𝟭 SimplexCategory else
      (Functor.const SimplexCategory).obj (k j)) = _) g
    simp only [HigherCat.sliceFunctor, Functor.pi'_map, if_pos hj]
    rw [h]
    refine (toOrderHom_conj_val _ _ g x).trans ?_
    exact hf _
  · have h := Functor.congr_hom (if_neg hj : (if j = i then 𝟭 SimplexCategory else
      (Functor.const SimplexCategory).obj (k j)) = _) g
    simp only [HigherCat.sliceFunctor, Functor.pi'_map, if_neg hj]
    rw [h]
    exact (toOrderHom_conj_val _ _ (𝟙 (k j)) x).trans rfl

/-- The strict Segal condition of the space of framed tangles in every direction: in the slice in
the direction `i` through any multi-index, two simplices of the levels `p` and `q` with the same
last and first vertex are the two parts of exactly one simplex of the level `p + q`. -/
theorem Tang.existsUnique_slice_glue (r e n : ℕ) (i : Fin (e + n))
    (k : Fin (e + n) → SimplexCategory) (p q : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋p⦌)).obj L)
    (σ₂ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋q⦌)).obj L)
    (h : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L σ₁ =
      ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L σ₂) :
    ∃! σ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋p + q⦌)).obj L,
      ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
          (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋p + q⦌).op).app L σ = σ₁ ∧
        ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
          (SimplexCategory.subinterval p q le_rfl : ⦋q⦌ ⟶ ⦋p + q⦌).op).app L σ = σ₂ := by
  have hobj : ∀ (a : SimplexCategory) (j : Fin (e + n)),
      ((HigherCat.sliceFunctor i k).obj a j).len = if j = i then a.len else (k j).len := by
    intro a j
    by_cases hj : j = i <;> simp [HigherCat.sliceFunctor, hj]
  refine TangSimplex.existsUnique_glue_direction i ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ ?_ σ₁ σ₂ h
  · simp [hobj]
  · simp [hobj]
  · intro j hj
    simp [hobj, hj]
  · intro j x
    refine (sliceFunctor_map_val i k _ j x id fun y => ?_).trans (by simp)
    simp [SimplexCategory.subinterval]
  · intro j x
    refine (sliceFunctor_map_val i k _ j x (· + p) fun y => ?_).trans ?_
    · rfl
    · split_ifs with hj <;> simp [hobj, hj]
  · intro j x
    refine (sliceFunctor_map_val i k _ j x (fun _ => p) fun y => ?_).trans ?_
    · rfl
    · split_ifs with hj <;> simp [hobj, hj]
  · intro j x
    refine (sliceFunctor_map_val i k _ j x (fun _ => 0) fun y => ?_).trans ?_
    · rfl
    · split_ifs with hj
      · have h1 : ((HigherCat.sliceFunctor i k).obj ⦋0⦌ j).len = 0 := by
          simp [hobj, hj]
        have h0 : (x : ℕ) < ((HigherCat.sliceFunctor i k).obj ⦋0⦌ j).len + 1 := x.2
        exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (h0.trans_eq (by rw [h1])))).symm
      · rfl

end HigherTangle
