import Canon.Lemmas.Tangle.Higher.Juxtapose

/-!
# Gluing framed tangles

Two families of framed tangles whose boxes overlap, and which agree, with their framings, over
the overlap of their boxes, glue to one family as soon as their families of bordisms do.  For
framed curves, with a single box direction, this gives the strict Segal condition: a family with
`p + q + 1` intervals is the same thing as a family with `p + 1` intervals and a family with
`q + 1` intervals that agree over the interval they share.

## Main results

* `HigherTangle.TangSimplex.glue`: the glued family of framed tangles.
* `HigherTangle.TangSimplex.existsUnique_glue`: the strict Segal condition for framed curves.
-/

namespace HigherTangle

open HigherBord

section Cover

/-- A map that agrees with a continuous map on each of two open sets covering the space is
continuous. -/
theorem continuous_of_isOpen_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAB : ∀ x, x ∈ A ∨ x ∈ B) {f : X → Y}
    {g₁ : A → Y} {g₂ : B → Y} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h₁ : ∀ x : A, f x = g₁ x) (h₂ : ∀ x : B, f x = g₂ x) : Continuous f := by
  have hfA : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (funext h₁ : A.domRestrict f = g₁) ▸ hg₁
  have hfB : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (funext h₂ : B.domRestrict f = g₂) ▸ hg₂
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases hAB x with hx | hx
  · exact hfA.continuousAt (hA.mem_nhds hx)
  · exact hfB.continuousAt (hB.mem_nhds hx)

end Cover

section Glue

variable {r e n l : ℕ} {k k₁ k₂ : Fin (e + n) → ℕ}

open Classical in
/-- Gluing of two families of framed tangles.  Let `σ₀` be a family of bordisms whose boxes are
covered by the boxes of two families `σ₁` and `σ₂` of framed tangles, such that the manifold of
each `σᵢ` is the part of the manifold of `σ₀` over the boxes of `σᵢ`, and such that the framings
of `σ₁` and `σ₂` agree where both are defined.  Then `σ₀` is framed by the framing of `σ₁` on the
part over the boxes of `σ₁` and by the framing of `σ₂` on the rest. -/
noncomputable def TangSimplex.glue (σ₀ : PBordSimplex r n (e + n) k l)
    (σ₁ : TangSimplex r e n k₁ l) (σ₂ : TangSimplex r e n k₂ l)
    (h₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (h₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I)
    (hcov : boxFamily σ₀.I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I)
    (hagree : ∀ s v (hv₁ : v ∈ fibre σ₁.M s) (hv₂ : v ∈ fibre σ₂.M s) t,
      (σ₁.framing s).toFun ⟨v, hv₁⟩ t = (σ₂.framing s).toFun ⟨v, hv₂⟩ t) :
    TangSimplex r e n k l :=
  have hmem : ∀ s v, v ∈ fibre σ₀.M s → v ∉ fibre σ₁.M s → v ∈ fibre σ₂.M s := fun s v hv hn => by
    rcases hcov (σ₀.subset_box _ hv) with hb | hb
    · exact absurd (h₁.symm.subset ⟨hv, hb⟩) hn
    · exact h₂.symm.subset ⟨hv, hb⟩
  have hm₁ : ∀ s v, v ∈ fibre σ₀.M s → (fun j => v (Sum.inr j), s) ∈ boxFamily σ₁.I →
      v ∈ fibre σ₁.M s := fun s v hv hb => h₁.symm.subset ⟨hv, hb⟩
  have hm₂ : ∀ s v, v ∈ fibre σ₀.M s → (fun j => v (Sum.inr j), s) ∈ boxFamily σ₂.I →
      v ∈ fibre σ₂.M s := fun s v hv hb => h₂.symm.subset ⟨hv, hb⟩
  have hf₁ : ∀ s, fibre σ₁.M s = fibre σ₀.M s ∩ {v | (fun j => v (Sum.inr j), s) ∈
      boxFamily σ₁.I} := fun s => by
    rw [h₁]
    rfl
  have hf₂ : ∀ s, fibre σ₂.M s = fibre σ₀.M s ∩ {v | (fun j => v (Sum.inr j), s) ∈
      boxFamily σ₂.I} := fun s => by
    rw [h₂]
    rfl
  { toPBordSimplex := σ₀
    framing := fun s =>
      Framing.ofEuclidean
        (isSubmanifold := fun x hx => by
          by_cases h : x ∈ fibre σ₁.M s
          · obtain ⟨G, hG⟩ := (σ₁.framing s).exists_isLocalEquation x h
            refine ⟨G, hG.congr_inter (isOpen_setOf_mem_boxFamily r σ₁.I s)
              (σ₁.subset_box _ h) ?_⟩
            rw [hf₁ s, Set.inter_assoc, Set.inter_self]
          · have h' := hmem s x hx h
            obtain ⟨G, hG⟩ := (σ₂.framing s).exists_isLocalEquation x h'
            refine ⟨G, hG.congr_inter (isOpen_setOf_mem_boxFamily r σ₂.I s)
              (σ₂.subset_box _ h') ?_⟩
            rw [hf₂ s, Set.inter_assoc, Set.inter_self])
        (toFun := fun x t =>
          if h : (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ₁.M s then
            (σ₁.framing s).toFun ⟨x, h⟩ t
          else (σ₂.framing s).toFun ⟨x, hmem s x x.2 h⟩ t)
        (continuous_toFun := by
          refine continuous_of_isOpen_cover
            (A := {p : fibre σ₀.M s × unitInterval |
              (fun j => (p.1 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (Sum.inr j), s) ∈
                boxFamily σ₁.I})
            (B := {p : fibre σ₀.M s × unitInterval |
              (fun j => (p.1 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (Sum.inr j), s) ∈
                boxFamily σ₂.I})
            ((isOpen_setOf_mem_boxFamily r σ₁.I s).preimage
              (continuous_subtype_val.comp continuous_fst))
            ((isOpen_setOf_mem_boxFamily r σ₂.I s).preimage
              (continuous_subtype_val.comp continuous_fst))
            (fun p => hcov (σ₀.subset_box _ p.1.2))
            (g₁ := fun p => (σ₁.framing s).toFun ⟨p.1.1, hm₁ s _ p.1.1.2 p.2⟩ p.1.2)
            (g₂ := fun p => (σ₂.framing s).toFun ⟨p.1.1, hm₂ s _ p.1.1.2 p.2⟩ p.1.2)
            ((σ₁.framing s).continuous_toFun.comp
              (((continuous_subtype_val.comp (continuous_fst.comp
                continuous_subtype_val)).subtype_mk fun p => hm₁ s _ p.1.1.2 p.2).prodMk
                  (continuous_snd.comp continuous_subtype_val)))
            ((σ₂.framing s).continuous_toFun.comp
              (((continuous_subtype_val.comp (continuous_fst.comp
                continuous_subtype_val)).subtype_mk fun p => hm₂ s _ p.1.1.2 p.2).prodMk
                  (continuous_snd.comp continuous_subtype_val)))
            (fun p => dif_pos (hm₁ s _ p.1.1.2 p.2)) fun p => ?_
          have hp₂ : (p.1.1 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ₂.M s :=
            hm₂ s _ p.1.1.2 p.2
          by_cases h : (p.1.1 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ₁.M s
          · exact (dif_pos h).trans (hagree s _ h hp₂ _)
          · exact dif_neg h)
        (map_zero := fun x => by
          by_cases h : (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ₁.M s
          · rw [dif_pos h]
            refine ((σ₁.framing s).map_zero_eq ⟨x, h⟩).trans (congrArg Submodule.orthogonal ?_)
            change tangentSpace (fibre σ₁.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = _
            rw [hf₁ s]
            exact tangentSpace_inter_of_isOpen (isOpen_setOf_mem_boxFamily r σ₁.I s)
              (σ₁.subset_box _ h)
          · have h' := hmem s x x.2 h
            rw [dif_neg h]
            refine ((σ₂.framing s).map_zero_eq ⟨x, h'⟩).trans (congrArg Submodule.orthogonal ?_)
            change tangentSpace (fibre σ₂.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = _
            rw [hf₂ s]
            exact tangentSpace_inter_of_isOpen (isOpen_setOf_mem_boxFamily r σ₂.I s)
              (σ₂.subset_box _ h'))
        (map_one := fun x => by
          by_cases h : (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ₁.M s
          · rw [dif_pos h]
            exact (σ₁.framing s).map_one ⟨x, h⟩
          · rw [dif_neg h]
            exact (σ₂.framing s).map_one ⟨x, hmem s x x.2 h⟩)
    continuous_framing := by
      have hj := (continuous_fibrePoint r (e + n) l).comp
        (continuous_subtype_val.comp (continuous_fst :
          Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
            q.1 ∈ fibre σ₀.M q.2} × unitInterval => p.1))
      refine continuous_of_isOpen_cover
        (A := {p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
            q.1 ∈ fibre σ₀.M q.2} × unitInterval |
          (fun j => p.1.1.1 (Sum.inr j), p.1.1.2) ∈ boxFamily σ₁.I})
        (B := {p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
            q.1 ∈ fibre σ₀.M q.2} × unitInterval |
          (fun j => p.1.1.1 (Sum.inr j), p.1.1.2) ∈ boxFamily σ₂.I})
        ((isOpen_preimage_boxFamily r σ₁.I).preimage hj)
        ((isOpen_preimage_boxFamily r σ₂.I).preimage hj)
        (fun p => hcov (σ₀.subset_box _ p.1.2))
        (g₁ := fun p => (σ₁.framing p.1.1.1.2).toFun
          ⟨p.1.1.1.1, hm₁ _ _ p.1.1.2 p.2⟩ p.1.2)
        (g₂ := fun p => (σ₂.framing p.1.1.1.2).toFun
          ⟨p.1.1.1.1, hm₂ _ _ p.1.1.2 p.2⟩ p.1.2)
        ?_ ?_ (fun p => dif_pos (hm₁ _ _ p.1.1.2 p.2)) fun p => ?_
      · exact σ₁.continuous_framing.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun p => hm₁ p.1.1.1.2 p.1.1.1.1 p.1.1.2 p.2).prodMk
              (continuous_snd.comp continuous_subtype_val))
      · exact σ₂.continuous_framing.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun p => hm₂ p.1.1.1.2 p.1.1.1.1 p.1.1.2 p.2).prodMk
              (continuous_snd.comp continuous_subtype_val))
      · have hp₂ : p.1.1.1.1 ∈ fibre σ₂.M p.1.1.1.2 := hm₂ _ _ p.1.1.2 p.2
        by_cases h : p.1.1.1.1 ∈ fibre σ₁.M p.1.1.1.2
        · exact (dif_pos h).trans (hagree _ _ h hp₂ _)
        · exact dif_neg h }

namespace TangSimplex

/-- Over the boxes of the first family, the glued family is framed as the first family. -/
theorem glue_toFun_left (σ₀ : PBordSimplex r n (e + n) k l) (σ₁ : TangSimplex r e n k₁ l)
    (σ₂ : TangSimplex r e n k₂ l) (h₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (h₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I)
    (hcov : boxFamily σ₀.I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I)
    (hagree : ∀ s v (hv₁ : v ∈ fibre σ₁.M s) (hv₂ : v ∈ fibre σ₂.M s) t,
      (σ₁.framing s).toFun ⟨v, hv₁⟩ t = (σ₂.framing s).toFun ⟨v, hv₂⟩ t)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ₁.M s)
    (hv' : v ∈ fibre (glue σ₀ σ₁ σ₂ h₁ h₂ hcov hagree).M s) (t : unitInterval) :
    ((glue σ₀ σ₁ σ₂ h₁ h₂ hcov hagree).framing s).toFun ⟨v, hv'⟩ t =
      (σ₁.framing s).toFun ⟨v, hv⟩ t :=
  dif_pos hv

/-- Over the boxes of the second family, the glued family is framed as the second family. -/
theorem glue_toFun_right (σ₀ : PBordSimplex r n (e + n) k l) (σ₁ : TangSimplex r e n k₁ l)
    (σ₂ : TangSimplex r e n k₂ l) (h₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (h₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I)
    (hcov : boxFamily σ₀.I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I)
    (hagree : ∀ s v (hv₁ : v ∈ fibre σ₁.M s) (hv₂ : v ∈ fibre σ₂.M s) t,
      (σ₁.framing s).toFun ⟨v, hv₁⟩ t = (σ₂.framing s).toFun ⟨v, hv₂⟩ t)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ₂.M s)
    (hv' : v ∈ fibre (glue σ₀ σ₁ σ₂ h₁ h₂ hcov hagree).M s) (t : unitInterval) :
    ((glue σ₀ σ₁ σ₂ h₁ h₂ hcov hagree).framing s).toFun ⟨v, hv'⟩ t =
      (σ₂.framing s).toFun ⟨v, hv⟩ t := by
  by_cases h : v ∈ fibre σ₁.M s
  · exact (dif_pos h).trans (hagree s v h hv t)
  · exact dif_neg h

end TangSimplex

end Glue

section Curves

variable {r p q l : ℕ}

/-- The strict Segal condition for framed curves.  Let `σ₁` and `σ₂` be families of framed
curves in `ℝ^r × ℝ` with `p + 1` and `q + 1` intervals such that the part of `σ₁` over its last
interval is the part of `σ₂` over its first interval, as a family of framed curves.  Then there
is exactly one family with `p + q + 1` intervals whose part over the first `p + 1` intervals is
`σ₁` and whose part over the last `q + 1` intervals is `σ₂`. -/
theorem TangSimplex.existsUnique_glue
    (c₁ : Fin (0 + 1) →o Fin (p + 1)) (c₂ : Fin (0 + 1) →o Fin (q + 1))
    (g₁ : Fin (p + 1) →o Fin (p + q + 1)) (g₂ : Fin (q + 1) →o Fin (p + q + 1))
    (hc₁ : c₁ 0 = Fin.last p) (hc₂ : c₂ 0 = 0)
    (hg₁ : ∀ j, (g₁ j : ℕ) = j) (hg₂ : ∀ j, (g₂ j : ℕ) = j + p)
    (σ₁ : TangSimplex r 0 1 (fun _ => p) l) (σ₂ : TangSimplex r 0 1 (fun _ => q) l)
    (h : σ₁.reindex (fun _ => c₁) = σ₂.reindex (fun _ => c₂)) :
    ∃! σ : TangSimplex r 0 1 (fun _ => p + q) l,
      σ.reindex (fun _ => g₁) = σ₁ ∧ σ.reindex (fun _ => g₂) = σ₂ := by
  have hI : (fun i => (σ₁.I i).reindex c₁) = fun i => (σ₂.I i).reindex c₂ :=
    congrArg (fun τ : TangSimplex r 0 1 (fun _ => 0) l => τ.I) h
  have hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₁.I i).reindex c₁) =
      σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₂.I i).reindex c₂) :=
    congrArg (fun τ : TangSimplex r 0 1 (fun _ => 0) l => τ.M) h
  obtain ⟨σ₀, ⟨⟨hf, hfM⟩, ⟨hb, hbM⟩⟩, huniq⟩ := PBordSimplex.existsUnique_glue c₁ c₂ g₁ g₂
    hc₁ hc₂ hg₁ hg₂ σ₁.toPBordSimplex σ₂.toPBordSimplex hI hM
  have h₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    rw [← hfM, hf]
  have h₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I := by
    rw [← hbM, hb]
  have hcov : boxFamily σ₀.I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I := by
    have := boxFamily_subset_union_reindex σ₀.I g₁ g₂ hg₁ hg₂
    rwa [hf, hb] at this
  have hagree : ∀ s v (hv₁ : v ∈ fibre σ₁.M s) (hv₂ : v ∈ fibre σ₂.M s) t,
      (σ₁.framing s).toFun ⟨v, hv₁⟩ t = (σ₂.framing s).toFun ⟨v, hv₂⟩ t := by
    intro s v hv₁ hv₂ t
    have hbox : ((fun j => v (Sum.inr j), s) : (Fin (0 + 1) → ℝ) × ExtSimplex l) ∈
        boxFamily (fun i => (σ₁.I i).reindex c₁) := fun i => by
      constructor
      · have ha := congrArg (fun J : IntSimplex 0 l => J.a 0 s) (congrFun hI i)
        change (σ₁.I i).a (c₁ 0) s < v (Sum.inr i)
        change (σ₁.I i).a (c₁ 0) s = (σ₂.I i).a (c₂ 0) s at ha
        rw [ha, hc₂]
        exact (σ₂.subset_box _ hv₂ i).1
      · change v (Sum.inr i) < (σ₁.I i).b (c₁ (Fin.last 0)) s
        rw [show c₁ (Fin.last 0) = Fin.last p from hc₁]
        exact (σ₁.subset_box _ hv₁ i).2
    have hc : v ∈ fibre (σ₁.reindex fun _ => c₁).M s := ⟨hv₁, hbox⟩
    have hc' : v ∈ fibre (σ₂.reindex fun _ => c₂).M s := by
      rw [← h]
      exact hc
    exact TangSimplex.framing_congr_simplex h s v hc hc' t
  refine ⟨TangSimplex.glue σ₀ σ₁ σ₂ h₁ h₂ hcov hagree, ⟨?_, ?_⟩, ?_⟩
  · refine TangSimplex.ext_framing (PBordSimplex.ext hf hfM) fun s v hv hv' t => ?_
    exact TangSimplex.glue_toFun_left σ₀ σ₁ σ₂ h₁ h₂ hcov hagree s v hv' hv.1 t
  · refine TangSimplex.ext_framing (PBordSimplex.ext hb hbM) fun s v hv hv' t => ?_
    exact TangSimplex.glue_toFun_right σ₀ σ₁ σ₂ h₁ h₂ hcov hagree s v hv' hv.1 t
  · rintro τ ⟨ht₁, ht₂⟩
    have hτ : τ.toPBordSimplex = σ₀ := huniq τ.toPBordSimplex
      ⟨⟨congrArg (fun ρ : TangSimplex r 0 1 (fun _ => p) l => ρ.I) ht₁,
        congrArg (fun ρ : TangSimplex r 0 1 (fun _ => p) l => ρ.M) ht₁⟩,
        ⟨congrArg (fun ρ : TangSimplex r 0 1 (fun _ => q) l => ρ.I) ht₂,
          congrArg (fun ρ : TangSimplex r 0 1 (fun _ => q) l => ρ.M) ht₂⟩⟩
    refine TangSimplex.ext_framing hτ fun s v hv hv' t => ?_
    by_cases hv₁ : v ∈ fibre σ₁.M s
    · rw [TangSimplex.glue_toFun_left σ₀ σ₁ σ₂ h₁ h₂ hcov hagree s v hv₁ hv' t]
      have hr : v ∈ fibre (τ.reindex fun _ => g₁).M s := by
        rw [ht₁]
        exact hv₁
      exact TangSimplex.framing_congr_simplex ht₁ s v hr hv₁ t
    · have hv₂ : v ∈ fibre σ₂.M s := by
        rcases hcov (σ₀.subset_box _ hv') with hb' | hb'
        · exact absurd (h₁.symm.subset ⟨hv', hb'⟩) hv₁
        · exact h₂.symm.subset ⟨hv', hb'⟩
      rw [TangSimplex.glue_toFun_right σ₀ σ₁ σ₂ h₁ h₂ hcov hagree s v hv₂ hv' t]
      have hr : v ∈ fibre (τ.reindex fun _ => g₂).M s := by
        rw [ht₂]
        exact hv₂
      exact TangSimplex.framing_congr_simplex ht₂ s v hr hv₂ t

end Curves

end HigherTangle
