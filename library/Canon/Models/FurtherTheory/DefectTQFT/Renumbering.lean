import Canon.DefectTQFT.Orbifold.Sum.Sanity
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.Realization

/-!
# Renumbered triangulations of disjoint unions

A triangulation made of triangulations of two closed manifolds is their disjoint union up to the
numbering of the vertices.  The vertices of a triangulated cylinder over it can be renumbered, in
the same order on every simplex, so that those over the first manifold come first.

## Main definitions

* `DefectTQFT.OrderedTriangulation.renumber`: the triangulation with other numbers.
* `DefectTQFT.BordismTriangulation.renumber`: the same for a triangulated bordism.

## Main results

* `FurtherTheory.Renumbering.exists_renumber_of_isSum`: triangulations made of two.
* `FurtherTheory.Renumbering.exists_perm_cylinder`: triangulated cylinders over disjoint unions.
-/

open BordismB CategoryTheory MonoidalCategory TriangulationB DefectTQFT Set

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {F : ClosedOrientedManifold m} (τ : OrderedTriangulation F)
  (π : Equiv.Perm (Fin τ.toTriangulation.numVertices))
  (hπ : ∀ u v, u < v → {u, v} ∈ τ.toTriangulation.faces → π u < π v)

/-- The ordered triangulation with its vertices renumbered in a way that keeps the order on every
edge. -/
def OrderedTriangulation.renumber : OrderedTriangulation F where
  toTriangulation := τ.toTriangulation.reindex π
  isOfClass := τ.isOfClass.reindex π
  sign s := τ.sign (reindexSimplexEquiv π m s)
  isFundamentalCycle := (congrArg _ (signedChain_reindex hπ τ.sign)).mpr τ.isFundamentalCycle

variable {τ π hπ} {X : ClosedOrientedManifold m} {W : BordismB X F} {τ₀ : OrderedTriangulation X}
  (t : BordismTriangulation W τ₀ (τ.renumber π hπ))
  (κ : Equiv.Perm (Fin t.toTriangulation.numVertices))
  (hκ : ∀ u v, u < v → {u, v} ∈ t.toTriangulation.faces → κ u < κ v)
  (h₀ : StrictMono fun v => κ (t.inVertex v)) (h₁ : StrictMono fun v => κ (t.outVertex (π v)))

/-- A triangulated bordism renumbered so that its target has the old numbers. -/
def BordismTriangulation.renumber : BordismTriangulation W τ₀ τ where
  toTriangulation := t.toTriangulation.reindex κ
  isOfClass := t.isOfClass.reindex κ
  sign s := t.sign (reindexSimplexEquiv κ (m + 1) s)
  isFundamentalCycle := (congrArg _ (signedChain_reindex hκ t.sign)).mpr t.isFundamentalCycle
  inVertex v := κ (t.inVertex v)
  outVertex v := κ (t.outVertex (π v))
  strictMono_inVertex := h₀
  strictMono_outVertex := h₁
  inVertex_mem s hs := by
    have h := (image_mem_reindex_faces_iff (σ := κ) _).2 (t.inVertex_mem s hs)
    rwa [Finset.image_image] at h
  outVertex_mem s hs := by
    have h := (image_mem_reindex_faces_iff (σ := κ) _).2
      (t.outVertex_mem _ ((image_mem_reindex_faces_iff (σ := π) s).2 hs))
    have e := Finset.image_image (s := s) (f := π) (g := t.outVertex)
    exact (congrArg (· ∈ _) ((congrArg (Finset.image κ) e).trans Finset.image_image)).mp h
  inVertex_apply y y' r hr h :=
    t.inVertex_apply y (reindexHomeomorph t.toTriangulation.faces κ y') r hr h
  outVertex_apply y y' r hr h :=
    (t.outVertex_apply ((reindexHomeomorph τ.toTriangulation.faces π).symm y)
      (reindexHomeomorph t.toTriangulation.faces κ y') r hr fun v =>
        (congrArg (fun v => y'.1 (κ (t.outVertex v))) (π.apply_symm_apply v)).symm.trans
          (h (π.symm v))).trans
      (congrArg (fun y => W.outCollar (r, τ.toTriangulation.toHomeomorph y))
        (Homeomorph.apply_symm_apply _ y))

end DefectTQFT

namespace FurtherTheory.Renumbering

/-- A complex whose points lie in another is part of it. -/
theorem faces_subset_of_stdRealization_subset {N : ℕ} {F G : AbstractSimplicialComplex (Fin N)}
    (h : F.stdRealization ⊆ G.stdRealization) : F.faces ⊆ G.faces := fun s hs => by
  have hs' : s.Nonempty := (F.isRelLowerSet_faces hs).1
  have h0 : (0 : ℝ) < s.card := Nat.cast_pos.2 hs'.card_pos
  obtain ⟨t, ht, hw⟩ := Set.mem_iUnion₂.1 <| h <| Set.mem_iUnion₂.2
    ⟨s, hs, (⟨fun i => by positivity, by simp [h0.ne']⟩ :
      (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ stdSimplex ℝ (Fin N)), fun i hi => if_neg hi⟩
  refine (G.isRelLowerSet_faces ht).2 (fun i hi => ?_) hs'
  by_contra hn
  exact (inv_pos.2 h0).ne' ((if_pos hi).symm.trans (hw.2 i hn))

/-- Two triangulations with the same faces and the same points are equal. -/
theorem triangulation_eq {Z : Type*} [TopologicalSpace Z] {N : ℕ} {F F' : Set (Finset (Fin N))}
    {h0 h1 h2 e h0' h1' h2' e'} (hF : F = F') (h : ∀ y y', y.1 = y'.1 → e y = e' y') :
    (⟨N, F, h0, h1, h2, e⟩ : TriangulationB Z) = ⟨N, F', h0', h1', h2', e'⟩ := by
  subst hF
  congr
  ext1 y
  exact h y y rfl

/-- A triangulation whose coordinates are those of another at some of its vertices is a renumbering
of it. -/
theorem exists_eq_reindex {Z : Type} [TopologicalSpace Z] {T T' : TriangulationB Z}
    (g : Fin T.numVertices → Fin T'.numVertices)
    (h : ∀ y : T.complex.stdRealization, ∃ y' : T'.complex.stdRealization,
      (∀ v, y'.1 (g v) = y.1 v) ∧ T'.toHomeomorph y' = T.toHomeomorph y) :
    ∃ π : Equiv.Perm (Fin T.numVertices), (∀ u v, π u < π v ↔ g u < g v) ∧ T' = T.reindex π := by
  have h' : ∀ y' : T'.complex.stdRealization, ∃ y : T.complex.stdRealization,
      (∀ v, y'.1 (g v) = y.1 v) ∧ T'.toHomeomorph y' = T.toHomeomorph y := fun y' => by
    obtain ⟨y, hy⟩ := T.toHomeomorph.surjective (T'.toHomeomorph y')
    obtain ⟨z, hz, hz'⟩ := h y
    obtain rfl := T'.toHomeomorph.injective (hz'.trans hy)
    exact ⟨y, hz, hz'⟩
  have hg : Function.Bijective g := by
    refine ⟨fun u v e => ?_, fun v => ?_⟩
    · obtain ⟨y, hy, -⟩ := h (SumSanity.corner T u)
      by_contra hn
      have h1 := (hy v).trans (Pi.single_eq_of_ne (Ne.symm hn) 1)
      exact zero_ne_one (h1.symm.trans ((congrArg y.1 e.symm).trans
        ((hy u).trans (Pi.single_eq_same u 1))))
    · obtain ⟨y, hy, -⟩ := h' (SumSanity.corner T' v)
      by_contra hv
      obtain ⟨s, -, hs⟩ := Set.mem_iUnion₂.1 y.2
      exact zero_ne_one ((Finset.sum_eq_zero fun i _ => (hy i).symm.trans
        (Pi.single_eq_of_ne (fun e => hv ⟨i, e⟩) 1)).symm.trans hs.1.2)
  let γ := Equiv.ofBijective g hg
  obtain ⟨N, F, h0, h1, h2, e⟩ := T'
  obtain rfl : T.numVertices = N := by simpa using Fintype.card_congr γ
  refine ⟨γ, fun u v => Iff.rfl, ?_⟩
  have hF : F = (T.reindex γ).faces := by
    let K : AbstractSimplicialComplex (Fin T.numVertices) :=
      TriangulationB.complex ⟨_, F, h0, h1, h2, e⟩
    refine Set.Subset.antisymm
      (faces_subset_of_stdRealization_subset (F := K) (G := (T.reindex γ).complex) fun w hw => ?_)
      (faces_subset_of_stdRealization_subset (F := (T.reindex γ).complex) (G := K) fun w hw => ?_)
    · obtain ⟨y, hy, -⟩ := h' ⟨w, hw⟩
      have e' : w = y.1 ∘ γ.symm := (γ.eq_comp_symm w y.1).2 (funext hy)
      exact e' ▸ ((reindexHomeomorph T.faces γ).symm y).2
    · obtain ⟨y', hy, -⟩ := h (reindexHomeomorph T.faces γ ⟨w, hw⟩)
      have e' : y'.1 = w := hg.2.injective_comp_right (funext hy)
      exact e' ▸ y'.2
  refine triangulation_eq hF fun y y' hy => ?_
  obtain ⟨z, hz, hz'⟩ := h' y
  exact hz'.trans (congrArg T.toHomeomorph (Subtype.ext
    ((funext hz).symm.trans (congrArg (· ∘ g) hy))))

/-- A point with the coordinates of another at some vertices has no further ones. -/
theorem eq_zero_of_forall_ne {n N : ℕ} {p : Fin N → ℝ} {q : Fin n → ℝ} {f : Fin n → Fin N}
    (hp : p ∈ stdSimplex ℝ (Fin N)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hf : Function.Injective f)
    (h : ∀ v, p (f v) = q v) {w : Fin N} (hw : ∀ v, f v ≠ w) : p w = 0 := by
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := insert w (Finset.univ.image f)) hp.1
  rw [Finset.sum_insert (by simpa using hw), Finset.sum_image hf.injOn,
    Finset.sum_congr rfl fun v _ => h v, hp.2, hq.2] at h1
  exact le_antisymm (by linarith) (hp.1 w)

/-- A triangulation made of two is their disjoint union up to the numbering of the vertices. -/
theorem exists_renumber_of_isSum {m : ℕ} {X Y : ClosedOrientedManifold (m + 1)}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {σ : OrderedTriangulation (X ⊗ Y)}
    {a : Fin τ₁.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    {b : Fin τ₂.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    (h : σ.IsSum τ₁ τ₂ a b) :
    ∃ π hπ, σ = (SumModel.sum τ₁ τ₂).renumber π hπ ∧
      StrictMono (fun v => π (Fin.castAdd τ₂.toTriangulation.numVertices v)) ∧
      StrictMono fun v => π (Fin.natAdd τ₁.toTriangulation.numVertices v) := by
  have hρ := SumModel.isSum τ₁ τ₂
  have mem : ∀ {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
      (y : T.complex.stdRealization), y.1 ∈ stdSimplex ℝ (Fin T.numVertices) := fun y =>
    (Set.mem_iUnion₂.1 y.2).choose_spec.choose_spec.1
  obtain ⟨π, hlt, hσ⟩ := exists_eq_reindex (T := (SumModel.sum τ₁ τ₂).toTriangulation)
    (T' := σ.toTriangulation) (Fin.append a b) fun y => by
      cases hx : (SumModel.sum τ₁ τ₂).toTriangulation.toHomeomorph y with
      | inl x =>
        obtain ⟨y₁, rfl⟩ := τ₁.toTriangulation.toHomeomorph.surjective x
        obtain ⟨z, hz, hz'⟩ := hρ.exists_left y₁
        obtain rfl : z = y := Homeomorph.injective _ (hz'.trans hx.symm)
        obtain ⟨y', hy, hy'⟩ := h.exists_left y₁
        refine ⟨y', fun v => ?_, hy'⟩
        induction v using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          exact (hy i).trans (hz i).symm
        | right j =>
          rw [Fin.append_right]
          exact (eq_zero_of_forall_ne (mem y') (mem y₁) h.1.injective hy
            fun i => SumSanity.ne_of_isSum h i j).trans (eq_zero_of_forall_ne (mem z) (mem y₁)
              hρ.1.injective hz fun i => SumSanity.ne_of_isSum hρ i j).symm
      | inr x =>
        obtain ⟨y₂, rfl⟩ := τ₂.toTriangulation.toHomeomorph.surjective x
        obtain ⟨z, hz, hz'⟩ := hρ.exists_right y₂
        obtain rfl : z = y := Homeomorph.injective _ (hz'.trans hx.symm)
        obtain ⟨y', hy, hy'⟩ := h.exists_right y₂
        refine ⟨y', fun v => ?_, hy'⟩
        induction v using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          exact (eq_zero_of_forall_ne (mem y') (mem y₂) h.2.1.injective hy
            fun j => (SumSanity.ne_of_isSum h i j).symm).trans (eq_zero_of_forall_ne (mem z)
              (mem y₂) hρ.2.1.injective hz fun j => (SumSanity.ne_of_isSum hρ i j).symm).symm
        | right j =>
          rw [Fin.append_right]
          exact (hy j).trans (hz j).symm
  have ha : StrictMono fun v => π (Fin.castAdd τ₂.toTriangulation.numVertices v) := fun u v huv =>
    (hlt _ _).2 (by rw [Fin.append_left, Fin.append_left]; exact h.1 huv)
  have hb : StrictMono fun v => π (Fin.natAdd τ₁.toTriangulation.numVertices v) := fun u v huv =>
    (hlt _ _).2 (by rw [Fin.append_right, Fin.append_right]; exact h.2.1 huv)
  have hπ : ∀ u v, u < v → {u, v} ∈ (SumModel.sum τ₁ τ₂).toTriangulation.faces → π u < π v := by
    intro u v huv he
    have hu := Finset.mem_insert_self u {v}
    have hv := Finset.mem_insert_of_mem (a := v) (b := u) (Finset.mem_singleton_self v)
    rcases (τ₁.toTriangulation.mem_sum_faces τ₂.toTriangulation).1 he with
      ⟨t, -, e⟩ | ⟨t, -, e⟩ <;> rw [← e] at hu hv <;>
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu <;>
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    · exact ha ((Fin.strictMono_castAdd _).lt_iff_lt.1 huv)
    · exact hb ((Fin.strictMono_natAdd _).lt_iff_lt.1 huv)
  refine ⟨π, hπ, ?_, ha, hb⟩
  clear hlt ha hb
  obtain ⟨T, hT, s, hs⟩ := σ
  obtain rfl : T = _ := hσ
  obtain rfl := hT.signs_unique hs ((SumModel.sum τ₁ τ₂).renumber π hπ).isFundamentalCycle
  rfl

variable {X Y : ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y}
  {π : Equiv.Perm (Fin (SumModel.sum τ₁ τ₂).toTriangulation.numVertices)}
  {hπ : ∀ u v, u < v → {u, v} ∈ (SumModel.sum τ₁ τ₂).toTriangulation.faces → π u < π v}

/-- The vertices of a triangulated cylinder over a disjoint union can be renumbered so that those
over the first part come first. -/
theorem exists_perm_cylinder
    (ha : StrictMono fun v => π (Fin.castAdd τ₂.toTriangulation.numVertices v))
    (hb : StrictMono fun v => π (Fin.natAdd τ₁.toTriangulation.numVertices v))
    (t : BordismTriangulation (BordismB.cylinder (X ⊗ Y)) (SumModel.sum τ₁ τ₂)
      ((SumModel.sum τ₁ τ₂).renumber π hπ)) :
    ∃ κ : Equiv.Perm (Fin t.toTriangulation.numVertices),
      (∀ u v, u < v → {u, v} ∈ t.toTriangulation.faces → κ u < κ v) ∧
      StrictMono (fun v => κ (t.inVertex v)) ∧ StrictMono fun v => κ (t.outVertex (π v)) := by
  let c : (BordismB.cylinder (X ⊗ Y)).carrier → Bool := fun x =>
    Sum.isRight (α := X.carrier) (β := Y.carrier) (Prod.snd (α := Icc (0 : ℝ) 1) x)
  have hc : Continuous c := by
    have h : Continuous (Sum.isRight : X.carrier ⊕ Y.carrier → Bool) :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    exact h.comp (continuous_snd (X := Icc (0 : ℝ) 1) (Y := X.carrier ⊕ Y.carrier))
  let P := fun v => t.toTriangulation.toHomeomorph (SumSanity.corner _ v)
  have same : ∀ u v, {u, v} ∈ t.toTriangulation.faces → c (P u) = c (P v) := fun u v h => by
    have hA : _root_.IsPreconnected (Subtype.val ⁻¹' AbstractSimplicialComplex.closedFace {u, v} :
        Set t.toTriangulation.complex.stdRealization) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2
        (AbstractSimplicialComplex.closedFace_subset_realization _ h)]
      exact (AbstractSimplicialComplex.convex_closedFace _).isPreconnected
    exact hA.constant (hc.comp t.toTriangulation.toHomeomorph.continuous).continuousOn
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
  obtain ⟨κ, hκ⟩ : ∃ κ : Equiv.Perm (Fin t.toTriangulation.numVertices),
      ∀ u v, c (P u) < c (P v) ∨ c (P u) = c (P v) ∧ u < v → κ u < κ v := by
    obtain ⟨h, h'⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun v => c (P v)) = _)
    refine ⟨(Tuple.sort fun v => c (P v)).symm, fun u v huv => ?_⟩
    by_contra hn
    rcases huv with huv | ⟨huv, hlt⟩
    · have := h (not_lt.1 hn)
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      exact this.not_gt huv
    · rcases (not_lt.1 hn).eq_or_lt with e | e
      · exact hlt.ne' (Equiv.injective _ e)
      · have := h' _ _ e (by simp only [Equiv.apply_symm_apply, huv])
        simp only [Equiv.apply_symm_apply] at this
        exact this.not_gt hlt
  have corner : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {T : TriangulationB A}
      {T' : TriangulationB B} {f : Fin T.numVertices → Fin T'.numVertices},
      Function.Injective f → ∀ i v, (SumSanity.corner T' (f i)).1 (f v) =
        (SumSanity.corner T i).1 v := fun hf i v => by
    simp [SumSanity.corner, Pi.single_apply, hf.eq_iff]
  let side := fun v => Sum.isRight (α := X.carrier) (β := Y.carrier)
    ((SumModel.sum τ₁ τ₂).toTriangulation.toHomeomorph (SumSanity.corner _ v))
  have hs₁ : ∀ i, side (Fin.castAdd τ₂.toTriangulation.numVertices i) = false := fun i =>
    congrArg Sum.isRight (TriangulationB.sum_toHomeomorph_of_castAdd τ₁.toTriangulation
      τ₂.toTriangulation (SumSanity.corner _ i) _ (corner (Fin.castAdd_injective _ _) i))
  have hs₂ : ∀ i, side (Fin.natAdd τ₁.toTriangulation.numVertices i) = true := fun i =>
    congrArg Sum.isRight (TriangulationB.sum_toHomeomorph_of_natAdd τ₁.toTriangulation
      τ₂.toTriangulation (SumSanity.corner _ i) _ (corner (Fin.natAdd_injective _ _) i))
  have mono : ∀ f : Fin (τ₁.toTriangulation.numVertices + τ₂.toTriangulation.numVertices) →
      Fin t.toTriangulation.numVertices, (∀ v, c (P (f v)) = side v) →
      (StrictMono fun i => f (Fin.castAdd _ i)) → (StrictMono fun i => f (Fin.natAdd _ i)) →
      StrictMono fun v => κ (f v) := fun f hf hf₁ hf₂ u v huv => by
    refine hκ _ _ ?_
    rw [hf, hf]
    induction u using Fin.addCases with
    | left i =>
      induction v using Fin.addCases with
      | left j =>
        exact Or.inr ⟨(hs₁ i).trans (hs₁ j).symm, hf₁ ((Fin.strictMono_castAdd _).lt_iff_lt.1 huv)⟩
      | right j =>
        rw [hs₁, hs₂]
        exact Or.inl rfl
    | right i =>
      induction v using Fin.addCases with
      | left j =>
        have h := Fin.lt_def.1 huv
        rw [Fin.val_natAdd, Fin.val_castAdd] at h
        omega
      | right j =>
        exact Or.inr ⟨(hs₂ i).trans (hs₂ j).symm, hf₂ ((Fin.strictMono_natAdd _).lt_iff_lt.1 huv)⟩
  have inj := t.strictMono_outVertex.injective
  refine ⟨κ, fun u v huv h => hκ _ _ (Or.inr ⟨same u v h, huv⟩), mono _ (fun v => ?_)
    (t.strictMono_inVertex.comp (Fin.strictMono_castAdd _))
    (t.strictMono_inVertex.comp (Fin.strictMono_natAdd _)), mono _ (fun v => ?_)
    (t.strictMono_outVertex.comp ha) (t.strictMono_outVertex.comp hb)⟩
  · exact congrArg c (t.inVertex_apply (SumSanity.corner _ v) _ ⟨0, le_rfl⟩ rfl
      (corner t.strictMono_inVertex.injective v))
  · exact (congrArg c (t.outVertex_apply (SumSanity.corner _ (π v)) _ ⟨0, le_rfl⟩ rfl
      (corner inj (π v)))).trans (congrArg Sum.isRight
        (reindex_apply (T := (SumModel.sum τ₁ τ₂).toTriangulation) (σ := π)
          (SumSanity.corner _ v) _ (corner π.injective v)))

end FurtherTheory.Renumbering

end
