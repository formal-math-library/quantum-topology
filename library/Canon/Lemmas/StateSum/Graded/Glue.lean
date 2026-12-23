/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.StateSum.Graded.Positional

/-!
# Gluing positional state sums

If an ordered complex is the union of the images of two complexes that meet exactly in the
images of a complex `L` of dimension at most two, its positional state sum is the sum over the
colourings of `L` of the products of the sums of the two parts in which this colouring is frozen
(`StateSum.positionalSum_eq_sum_mul`).  For an empty `L` it is the product of the two sums
(`StateSum.positionalSum_eq_mul`).

The sums are finite sums as soon as the labels of every edge lie in a finite set and the states
of every triangle are bounded (`StateSum.finite_support_positionalTerm`).
-/

open PreAbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [LT V] [LT W] [DecidableEq V] [DecidableEq W]

/-- A map of the vertices that embeds one complex with ordered simplices in another. -/
structure IsOrdEmbedding (f : V → W) (K : PreAbstractSimplicialComplex V)
    (M : PreAbstractSimplicialComplex W) : Prop where
  injective : Function.Injective f
  lt : ∀ x y, x < y → {x, y} ∈ K.faces → f x < f y
  mem : ∀ s ∈ K.faces, s.image f ∈ M.faces

variable {f : V → W} {K : PreAbstractSimplicialComplex V} {M : PreAbstractSimplicialComplex W}

/-- The image of an ordered edge under an embedding. -/
def OrdEdge.push (hf : IsOrdEmbedding f K M) (e : K.OrdEdge) : M.OrdEdge :=
  ⟨(f e.1.1, f e.1.2), hf.lt _ _ e.2.1 e.2.2, by simpa using hf.mem _ e.2.2⟩

/-- The image of an ordered triangle under an embedding. -/
def OrdTriangle.push (hf : IsOrdEmbedding f K M) (t : K.OrdTriangle) : M.OrdTriangle :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf.lt _ _ t.2.1 t.edge2.2.2,
    hf.lt _ _ t.2.2.1 t.edge0.2.2, by simpa using hf.mem _ t.2.2.2⟩

/-- The image of an ordered tetrahedron under an embedding. -/
def OrdTetrahedron.push (hf : IsOrdEmbedding f K M) (σ : K.OrdTetrahedron) :
    M.OrdTetrahedron :=
  ⟨(f σ.1.1, f σ.1.2.1, f σ.1.2.2.1, f σ.1.2.2.2),
    hf.lt _ _ σ.2.1 σ.face3.edge2.2.2, hf.lt _ _ σ.2.2.1 σ.face3.edge0.2.2,
    hf.lt _ _ σ.2.2.2.1 σ.face0.edge0.2.2, by simpa using hf.mem _ σ.2.2.2.2⟩

theorem OrdEdge.push_injective (hf : IsOrdEmbedding f K M) :
    Function.Injective (OrdEdge.push hf) := fun _ _ h =>
  Subtype.ext (hf.injective.prodMap hf.injective (congrArg Subtype.val h))

theorem OrdTriangle.push_injective (hf : IsOrdEmbedding f K M) :
    Function.Injective (OrdTriangle.push hf) := fun _ _ h =>
  Subtype.ext (hf.injective.prodMap (hf.injective.prodMap hf.injective)
    (congrArg Subtype.val h))

theorem OrdTetrahedron.push_injective (hf : IsOrdEmbedding f K M) :
    Function.Injective (OrdTetrahedron.push hf) := fun _ _ h =>
  Subtype.ext (hf.injective.prodMap (hf.injective.prodMap (hf.injective.prodMap hf.injective))
    (congrArg Subtype.val h))

theorem OrdTetrahedron.toFun_push (hf : IsOrdEmbedding f K M) (σ : K.OrdTetrahedron) :
    (σ.push hf).toFun = f ∘ σ.toFun :=
  funext fun i => by fin_cases i <;> rfl

namespace IsOrdEmbedding

theorem trans {U : Type*} [LT U] [DecidableEq U] {g : W → U}
    {N : PreAbstractSimplicialComplex U} (hf : IsOrdEmbedding f K M)
    (hg : IsOrdEmbedding g M N) : IsOrdEmbedding (g ∘ f) K N where
  injective := hg.injective.comp hf.injective
  lt x y h hm := hg.lt _ _ (hf.lt x y h hm) (by simpa using hf.mem _ hm)
  mem s hs := by simpa [Finset.image_image] using hg.mem _ (hf.mem s hs)

variable [K.IsOrdered] [M.IsOrdered]

theorem lt_of_map_lt (hf : IsOrdEmbedding f K M) {s : Finset V} (hs : s ∈ K.faces) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (h : f x < f y) : x < y := by
  have hm := hf.mem s hs
  rcases IsOrdered.lt_or_gt_of_ne hs hx hy (fun e => IsOrdered.ne_of_lt hm
    (Finset.mem_image_of_mem f hx) h (e ▸ rfl)) with h' | h'
  · exact h'
  · refine absurd (hf.lt y x h' (mem_faces_of_subset hs ?_ ⟨y, by simp⟩))
      (IsOrdered.not_lt_of_lt hm (Finset.mem_image_of_mem f hx)
        (Finset.mem_image_of_mem f hy) h)
    intro z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> assumption

theorem exists_push_edge (hf : IsOrdEmbedding f K M) (e : M.OrdEdge) {s : Finset V}
    (hs : s ∈ K.faces) (h : s.image f = {e.1.1, e.1.2}) :
    ∃ e' : K.OrdEdge, e'.push hf = e := by
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 (h ▸ Finset.mem_insert_self _ _ : e.1.1 ∈ s.image f)
  obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 (h ▸ by simp : e.1.2 ∈ s.image f)
  refine ⟨⟨(x, y), hf.lt_of_map_lt hs hx hy (hfx.symm ▸ hfy.symm ▸ e.2.1),
    mem_faces_of_subset hs (by simp [Finset.insert_subset_iff, hx, hy]) ⟨x, by simp⟩⟩, ?_⟩
  exact Subtype.ext (Prod.ext hfx hfy)

theorem exists_push_triangle (hf : IsOrdEmbedding f K M) (t : M.OrdTriangle) {s : Finset V}
    (hs : s ∈ K.faces) (h : s.image f = {t.1.1, t.1.2.1, t.1.2.2}) :
    ∃ t' : K.OrdTriangle, t'.push hf = t := by
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 (h ▸ by simp : t.1.1 ∈ s.image f)
  obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 (h ▸ by simp : t.1.2.1 ∈ s.image f)
  obtain ⟨z, hz, hfz⟩ := Finset.mem_image.1 (h ▸ by simp : t.1.2.2 ∈ s.image f)
  refine ⟨⟨(x, y, z), hf.lt_of_map_lt hs hx hy (hfx.symm ▸ hfy.symm ▸ t.2.1),
    hf.lt_of_map_lt hs hy hz (hfy.symm ▸ hfz.symm ▸ t.2.2.1),
    mem_faces_of_subset hs (by simp [Finset.insert_subset_iff, hx, hy, hz]) ⟨x, by simp⟩⟩, ?_⟩
  exact Subtype.ext (Prod.ext hfx (Prod.ext hfy hfz))

theorem exists_push_tetrahedron (hf : IsOrdEmbedding f K M) (σ : M.OrdTetrahedron)
    {s : Finset V} (hs : s ∈ K.faces)
    (h : s.image f = {σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2}) :
    ∃ σ' : K.OrdTetrahedron, σ'.push hf = σ := by
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 (h ▸ by simp : σ.1.1 ∈ s.image f)
  obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 (h ▸ by simp : σ.1.2.1 ∈ s.image f)
  obtain ⟨z, hz, hfz⟩ := Finset.mem_image.1 (h ▸ by simp : σ.1.2.2.1 ∈ s.image f)
  obtain ⟨w, hw, hfw⟩ := Finset.mem_image.1 (h ▸ by simp : σ.1.2.2.2 ∈ s.image f)
  refine ⟨⟨(x, y, z, w), hf.lt_of_map_lt hs hx hy (hfx.symm ▸ hfy.symm ▸ σ.2.1),
    hf.lt_of_map_lt hs hy hz (hfy.symm ▸ hfz.symm ▸ σ.2.2.1),
    hf.lt_of_map_lt hs hz hw (hfz.symm ▸ hfw.symm ▸ σ.2.2.2.1),
    mem_faces_of_subset hs (by simp [Finset.insert_subset_iff, hx, hy, hz, hw])
      ⟨x, by simp⟩⟩, ?_⟩
  exact Subtype.ext (Prod.ext hfx (Prod.ext hfy (Prod.ext hfz hfw)))

end IsOrdEmbedding

/-- The complex `M` is glued from `K₁` and `K₂` along `L`: it is the union of their images, the
images meet exactly in that of `L`, and `L` has no tetrahedra. -/
structure IsGluing {V₁ V₂ U : Type*} [LT V₁] [LT V₂] [LT U] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq U] (L : PreAbstractSimplicialComplex U) (K₁ : PreAbstractSimplicialComplex V₁)
    (K₂ : PreAbstractSimplicialComplex V₂) (M : PreAbstractSimplicialComplex W)
    (i₁ : U → V₁) (i₂ : U → V₂) (f₁ : V₁ → W) (f₂ : V₂ → W) : Prop where
  left₀ : IsOrdEmbedding i₁ L K₁
  right₀ : IsOrdEmbedding i₂ L K₂
  left : IsOrdEmbedding f₁ K₁ M
  right : IsOrdEmbedding f₂ K₂ M
  comm : ∀ u, f₁ (i₁ u) = f₂ (i₂ u)
  exists_mem : ∀ s ∈ M.faces,
    (∃ t ∈ K₁.faces, t.image f₁ = s) ∨ ∃ t ∈ K₂.faces, t.image f₂ = s
  inter : ∀ t₁ ∈ K₁.faces, ∀ t₂ ∈ K₂.faces, t₁.image f₁ = t₂.image f₂ →
    ∃ s ∈ L.faces, s.image i₁ = t₁
  card_le : ∀ s ∈ L.faces, s.card ≤ 3

end PreAbstractSimplicialComplex

namespace StateSum

section Abstract

variable {A A₁ A₂ A₀ : Type*}

/-- A pushout of sets: `A` is the union of the images of `A₁` and `A₂`, which meet exactly in
that of `A₀`. -/
structure IsUnion (i₁ : A₀ → A₁) (i₂ : A₀ → A₂) (j₁ : A₁ → A) (j₂ : A₂ → A) : Prop where
  injective₁ : Function.Injective j₁
  injective₂ : Function.Injective j₂
  comm : ∀ a, j₁ (i₁ a) = j₂ (i₂ a)
  cover : ∀ a, (∃ b, j₁ b = a) ∨ ∃ b, j₂ b = a
  inter : ∀ a b, j₁ a = j₂ b → ∃ c, i₁ c = a

variable {i₁ : A₀ → A₁} {i₂ : A₀ → A₂} {j₁ : A₁ → A} {j₂ : A₂ → A}

theorem IsUnion.exists_glue (h : IsUnion i₁ i₂ j₁ j₂) {X : Type*} (g₁ : A₁ → X) (g₂ : A₂ → X)
    (hg : ∀ c, g₁ (i₁ c) = g₂ (i₂ c)) : ∃ g : A → X, g ∘ j₁ = g₁ ∧ g ∘ j₂ = g₂ := by
  have key : ∀ a, ∃ x, (∀ b, j₁ b = a → x = g₁ b) ∧ ∀ b, j₂ b = a → x = g₂ b := fun a => by
    by_cases h₁ : ∃ b, j₁ b = a
    · obtain ⟨b, rfl⟩ := h₁
      refine ⟨g₁ b, fun b' hb' => by rw [h.injective₁ hb'], fun b' hb' => ?_⟩
      obtain ⟨c, rfl⟩ := h.inter b b' hb'.symm
      rw [hg, h.injective₂ (hb'.trans (h.comm c))]
    · obtain ⟨b, rfl⟩ := (h.cover a).resolve_left h₁
      exact ⟨g₂ b, fun b' hb' => absurd ⟨b', hb'⟩ h₁,
        fun b' hb' => by rw [h.injective₂ hb']⟩
  choose g hg₁ hg₂ using key
  exact ⟨g, funext fun b => hg₁ _ b rfl, funext fun b => hg₂ _ b rfl⟩

theorem IsUnion.finprod_eq_mul [Finite A] {N : Type*} [CommMonoid N] (h : IsUnion i₁ i₂ j₁ j₂)
    (g : A → N) (a : A₁ → N) (b : A₂ → N) (ha : ∀ x ∉ Set.range i₁, a x = g (j₁ x))
    (hb : ∀ x ∉ Set.range i₂, b x = g (j₂ x)) (hc : ∀ c, a (i₁ c) * b (i₂ c) = g (j₁ (i₁ c))) :
    ∏ᶠ x, g x = (∏ᶠ x, a x) * ∏ᶠ x, b x := by
  have := Finite.of_injective j₁ h.injective₁
  have := Finite.of_injective j₂ h.injective₂
  let := Fintype.ofFinite A
  let := Fintype.ofFinite A₁
  let := Fintype.ofFinite A₂
  simp only [finprod_eq_prod_of_fintype]
  rw [Fintype.prod_of_injective j₁ h.injective₁ a (Function.extend j₁ a 1)
      (fun x hx => Function.extend_apply' _ _ _ (by simpa using hx))
      (fun x => (h.injective₁.extend_apply _ _ x).symm),
    Fintype.prod_of_injective j₂ h.injective₂ b (Function.extend j₂ b 1)
      (fun x hx => Function.extend_apply' _ _ _ (by simpa using hx))
      (fun x => (h.injective₂.extend_apply _ _ x).symm), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx₁ : ∃ y, j₁ y = x
  · obtain ⟨y, rfl⟩ := hx₁
    rw [h.injective₁.extend_apply]
    by_cases hy : y ∈ Set.range i₁
    · obtain ⟨c, rfl⟩ := hy
      rw [h.comm, h.injective₂.extend_apply, hc, h.comm]
    · rw [ha y hy, Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (h.inter y z hz.symm),
        Pi.one_apply, mul_one]
  · obtain ⟨y, rfl⟩ := (h.cover x).resolve_left hx₁
    rw [h.injective₂.extend_apply, Function.extend_apply' _ _ _ hx₁, Pi.one_apply, one_mul]
    exact (hb y fun ⟨c, hc'⟩ => hx₁ ⟨i₁ c, by rw [h.comm, hc']⟩).symm

end Abstract

variable {k : Type*} [Field k] {J I₀ : Type*}

section Term

variable {V : Type*} [LT V] [DecidableEq V]

open Classical in
/-- The term of a positional state sum at a labelling and a state. -/
noncomputable def positionalTerm (gp gn : TetWeights k J I₀) (Q : Set V) (de : V → V → J → k)
    (wt : V → V → V → I₀ → k) (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) (p : (K.OrdEdge → J) × (K.OrdTriangle → I₀)) : k :=
  ((∏ᶠ σ : K.OrdTetrahedron,
      if ∃ i, σ.toFun i ∈ Q then 1 else tetScalar gp gn P p.1 p.2 σ) *
    ∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (p.2 t)) *
    ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 (p.1 e)

variable {gp gn : TetWeights k J I₀} {Q : Set V} {de : V → V → J → k}
  {wt : V → V → V → I₀ → k} {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

theorem positionalSum_eq_finsum
    (hfin : (Function.support (positionalTerm gp gn Q de wt K P)).Finite) :
    positionalSum gp gn Q de wt K P = ∑ᶠ p, positionalTerm gp gn Q de wt K P p := by
  rw [finsum_curry _ hfin, positionalSum]
  exact finsum_congr fun ℓ => finsum_mul _ _

theorem apply_ne_zero_of_positionalTerm (hfin : K.faces.Finite)
    {p : (K.OrdEdge → J) × (K.OrdTriangle → I₀)}
    (hp : positionalTerm gp gn Q de wt K P p ≠ 0) :
    (∀ σ : K.OrdTetrahedron, (∀ i, σ.toFun i ∉ Q) → tetScalar gp gn P p.1 p.2 σ ≠ 0) ∧
      (∀ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (p.2 t) ≠ 0) ∧
      ∀ e : K.OrdEdge, de e.1.1 e.1.2 (p.1 e) ≠ 0 := by
  classical
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have := finite_ordTetrahedron hfin
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  let := Fintype.ofFinite K.OrdTetrahedron
  simp only [positionalTerm, finprod_eq_prod_of_fintype, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hp
  exact ⟨fun σ hσ => by simpa [not_exists.2 hσ] using hp.1.1 σ, hp.1.2, hp.2⟩

/-- The terms of a positional sum have finite support if the labels of every edge lie in a
finite set and, for such labels, the states of every triangle are bounded either by its weight
or by that of a tetrahedron on it. -/
theorem finite_support_positionalTerm (hfin : K.faces.Finite) {FJ : Set J} (hJ : FJ.Finite) {FI : Set I₀}
    (hI : FI.Finite) (hde : ∀ (e : K.OrdEdge) (j : J), de e.1.1 e.1.2 j ≠ 0 → j ∈ FJ)
    (hg : ∀ a b c d e f, a ∈ FJ → b ∈ FJ → c ∈ FJ → d ∈ FJ → e ∈ FJ → f ∈ FJ →
      ∀ i₀ i₁ i₂ i₃, (gp a b c d e f i₀ i₁ i₂ i₃ ≠ 0 ∨ gn a b c d e f i₀ i₁ i₂ i₃ ≠ 0) →
        i₀ ∈ FI ∧ i₁ ∈ FI ∧ i₂ ∈ FI ∧ i₃ ∈ FI)
    (hwt : ∀ t : K.OrdTriangle, (∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i ≠ 0 → i ∈ FI) ∨
      ∃ σ : K.OrdTetrahedron, (∀ i, σ.toFun i ∉ Q) ∧
        (t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)) :
    (Function.support (positionalTerm gp gn Q de wt K P)).Finite := by
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  refine ((Set.Finite.pi fun _ => hJ).prod (Set.Finite.pi fun _ => hI)).subset fun p hp => ?_
  obtain ⟨hσ, ht, he⟩ := apply_ne_zero_of_positionalTerm hfin hp
  have hℓ : ∀ e, p.1 e ∈ FJ := fun e => hde e _ (he e)
  refine ⟨fun e _ => hℓ e, fun t _ => ?_⟩
  rcases hwt t with h | ⟨σ, hQ, h⟩
  · exact h _ (ht t)
  · have hb := hg _ _ _ _ _ _ (hℓ σ.face3.edge2) (hℓ σ.face3.edge1) (hℓ σ.face3.edge0)
      (hℓ σ.face0.edge0) (hℓ σ.face0.edge1) (hℓ σ.face1.edge1) (p.2 σ.face0) (p.2 σ.face1)
      (p.2 σ.face2) (p.2 σ.face3) (by
        have := hσ σ hQ
        unfold tetScalar at this
        split_ifs at this
        exacts [Or.inl this, Or.inr this])
    rcases h with rfl | rfl | rfl | rfl
    exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

omit [Field k] in
theorem tetScalar_push {W : Type*} [LT W] [DecidableEq W] {M : PreAbstractSimplicialComplex W}
    [M.IsOrdered] {f : V → W} (hf : IsOrdEmbedding f K M) {P' : Set (Fin 4 → W)}
    {σ : K.OrdTetrahedron} (hP : f ∘ σ.toFun ∈ P' ↔ σ.toFun ∈ P)
    (ℓ : M.OrdEdge → J) (s : M.OrdTriangle → I₀) :
    tetScalar gp gn P' ℓ s (σ.push hf) =
      tetScalar gp gn P (ℓ ∘ OrdEdge.push hf) (s ∘ OrdTriangle.push hf) σ := by
  rw [← OrdTetrahedron.toFun_push hf] at hP
  by_cases h : σ.toFun ∈ P
  · rw [tetScalar, tetScalar, if_pos h, if_pos (hP.2 h)]
    rfl
  · rw [tetScalar, tetScalar, if_neg h, if_neg (mt hP.1 h)]
    rfl

end Term

section Glue

variable {V V₁ V₂ U : Type*} [LT V] [LT V₁] [LT V₂] [LT U] [DecidableEq V] [DecidableEq V₁]
  [DecidableEq V₂] [DecidableEq U] {L : PreAbstractSimplicialComplex U}
  {K₁ : PreAbstractSimplicialComplex V₁} {K₂ : PreAbstractSimplicialComplex V₂}
  {M : PreAbstractSimplicialComplex V} [L.IsOrdered] [K₁.IsOrdered] [K₂.IsOrdered] [M.IsOrdered]
  {i₁ : U → V₁} {i₂ : U → V₂} {f₁ : V₁ → V} {f₂ : V₂ → V}
  (h : IsGluing L K₁ K₂ M i₁ i₂ f₁ f₂)

include h

theorem isUnion_edge : IsUnion (OrdEdge.push h.left₀) (OrdEdge.push h.right₀)
    (OrdEdge.push h.left) (OrdEdge.push h.right) where
  injective₁ := OrdEdge.push_injective _
  injective₂ := OrdEdge.push_injective _
  comm a := Subtype.ext (Prod.ext (h.comm _) (h.comm _))
  cover e := (h.exists_mem _ e.2.2).imp (fun ⟨_, hs, hs'⟩ => h.left.exists_push_edge e hs hs')
    fun ⟨_, hs, hs'⟩ => h.right.exists_push_edge e hs hs'
  inter a b hab := by
    have hv := congrArg (fun e : M.OrdEdge => ({e.1.1, e.1.2} : Finset V)) hab
    obtain ⟨s, hs, hs'⟩ := h.inter _ a.2.2 _ b.2.2 (by simpa [OrdEdge.push] using hv)
    exact h.left₀.exists_push_edge a hs hs'

theorem isUnion_triangle : IsUnion (OrdTriangle.push h.left₀) (OrdTriangle.push h.right₀)
    (OrdTriangle.push h.left) (OrdTriangle.push h.right) where
  injective₁ := OrdTriangle.push_injective _
  injective₂ := OrdTriangle.push_injective _
  comm a := Subtype.ext (Prod.ext (h.comm _) (Prod.ext (h.comm _) (h.comm _)))
  cover t := (h.exists_mem _ t.2.2.2).imp
    (fun ⟨_, hs, hs'⟩ => h.left.exists_push_triangle t hs hs')
    fun ⟨_, hs, hs'⟩ => h.right.exists_push_triangle t hs hs'
  inter a b hab := by
    have hv := congrArg (fun t : M.OrdTriangle => ({t.1.1, t.1.2.1, t.1.2.2} : Finset V)) hab
    obtain ⟨s, hs, hs'⟩ := h.inter _ a.2.2.2 _ b.2.2.2 (by simpa [OrdTriangle.push] using hv)
    exact h.left₀.exists_push_triangle a hs hs'

omit [K₁.IsOrdered] [K₂.IsOrdered] [M.IsOrdered] in
theorem isEmpty_ordTetrahedron : IsEmpty L.OrdTetrahedron := ⟨fun σ => by
  have hm := σ.2.2.2.2
  have h01 := IsOrdered.lt_trans_of_mem hm (x := σ.1.1) (y := σ.1.2.1) (z := σ.1.2.2.1)
    (by simp) (by simp) (by simp) σ.2.1 σ.2.2.1
  have h12 := IsOrdered.lt_trans_of_mem hm (x := σ.1.2.1) (y := σ.1.2.2.1) (z := σ.1.2.2.2)
    (by simp) (by simp) (by simp) σ.2.2.1 σ.2.2.2.1
  have h03 := IsOrdered.lt_trans_of_mem hm (x := σ.1.1) (y := σ.1.2.2.1) (z := σ.1.2.2.2)
    (by simp) (by simp) (by simp) h01 σ.2.2.2.1
  have hn : ∀ {x y}, x ∈ ({σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2} : Finset U) → x < y → x ≠ y :=
    fun hx hxy => IsOrdered.ne_of_lt hm hx hxy
  have := h.card_le _ hm
  rw [Finset.card_insert_of_notMem (by simp [hn (by simp) σ.2.1, hn (by simp) h01,
      hn (by simp) h03]),
    Finset.card_insert_of_notMem (by simp [hn (by simp) σ.2.2.1, hn (by simp) h12]),
    Finset.card_pair (hn (by simp) σ.2.2.2.1)] at this
  omega⟩

theorem isUnion_tetrahedron : IsUnion (OrdTetrahedron.push h.left₀)
    (OrdTetrahedron.push h.right₀) (OrdTetrahedron.push h.left) (OrdTetrahedron.push h.right) where
  injective₁ := OrdTetrahedron.push_injective _
  injective₂ := OrdTetrahedron.push_injective _
  comm a := ((isEmpty_ordTetrahedron h).false a).elim
  cover t := (h.exists_mem _ t.2.2.2.2).imp
    (fun ⟨_, hs, hs'⟩ => h.left.exists_push_tetrahedron t hs hs')
    fun ⟨_, hs, hs'⟩ => h.right.exists_push_tetrahedron t hs hs'
  inter a b hab := by
    have hv := congrArg (fun t : M.OrdTetrahedron =>
      ({t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2} : Finset V)) hab
    obtain ⟨s, hs, hs'⟩ := h.inter _ a.2.2.2.2 _ b.2.2.2.2
      (by simpa [OrdTetrahedron.push] using hv)
    exact h.left₀.exists_push_tetrahedron a hs hs'

/-- **Gluing.**  The positional sum of a glued complex is the sum over a finite set of
colourings `(lab c, st c)` of the shared complex of the products of the sums of the two parts in
which the colouring is frozen.  Off the shared complex the weights of the parts are those of the
whole; on it each of them vanishes away from the colour, where their product is that of the
whole; and every nonzero term of the whole has one of the colourings on the shared complex. -/
theorem positionalSum_eq_sum_mul [Finite V] [Finite V₁] [Finite V₂]
    {κ : Type*} [Fintype κ] (lab : κ → L.OrdEdge → J) (st : κ → L.OrdTriangle → I₀)
    (hinj : Function.Injective fun c => (lab c, st c))
    {gp gn : TetWeights k J I₀} {Q : Set V} {Q₁ : Set V₁} {Q₂ : Set V₂}
    {P : Set (Fin 4 → V)} {P₁ : Set (Fin 4 → V₁)} {P₂ : Set (Fin 4 → V₂)}
    {de : V → V → J → k} {de₁ : κ → V₁ → V₁ → J → k} {de₂ : κ → V₂ → V₂ → J → k}
    {wt : V → V → V → I₀ → k} {wt₁ : κ → V₁ → V₁ → V₁ → I₀ → k}
    {wt₂ : κ → V₂ → V₂ → V₂ → I₀ → k}
    (hQ₁ : ∀ x, f₁ x ∈ Q ↔ x ∈ Q₁) (hQ₂ : ∀ x, f₂ x ∈ Q ↔ x ∈ Q₂)
    (hP₁ : ∀ σ : K₁.OrdTetrahedron, f₁ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₁)
    (hP₂ : ∀ σ : K₂.OrdTetrahedron, f₂ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₂)
    (he₁ : ∀ c, ∀ e : K₁.OrdEdge, e ∉ Set.range (OrdEdge.push h.left₀) →
      de₁ c e.1.1 e.1.2 = de (f₁ e.1.1) (f₁ e.1.2))
    (he₂ : ∀ c, ∀ e : K₂.OrdEdge, e ∉ Set.range (OrdEdge.push h.right₀) →
      de₂ c e.1.1 e.1.2 = de (f₂ e.1.1) (f₂ e.1.2))
    (he₀₁ : ∀ c (e : L.OrdEdge) j, de₁ c (i₁ e.1.1) (i₁ e.1.2) j ≠ 0 → j = lab c e)
    (he₀₂ : ∀ c (e : L.OrdEdge) j, de₂ c (i₂ e.1.1) (i₂ e.1.2) j ≠ 0 → j = lab c e)
    (he₀ : ∀ c (e : L.OrdEdge),
      de₁ c (i₁ e.1.1) (i₁ e.1.2) (lab c e) * de₂ c (i₂ e.1.1) (i₂ e.1.2) (lab c e) =
        de (f₁ (i₁ e.1.1)) (f₁ (i₁ e.1.2)) (lab c e))
    (ht₁ : ∀ c, ∀ t : K₁.OrdTriangle, t ∉ Set.range (OrdTriangle.push h.left₀) →
      wt₁ c t.1.1 t.1.2.1 t.1.2.2 = wt (f₁ t.1.1) (f₁ t.1.2.1) (f₁ t.1.2.2))
    (ht₂ : ∀ c, ∀ t : K₂.OrdTriangle, t ∉ Set.range (OrdTriangle.push h.right₀) →
      wt₂ c t.1.1 t.1.2.1 t.1.2.2 = wt (f₂ t.1.1) (f₂ t.1.2.1) (f₂ t.1.2.2))
    (ht₀₁ : ∀ c (t : L.OrdTriangle) i,
      wt₁ c (i₁ t.1.1) (i₁ t.1.2.1) (i₁ t.1.2.2) i ≠ 0 → i = st c t)
    (ht₀₂ : ∀ c (t : L.OrdTriangle) i,
      wt₂ c (i₂ t.1.1) (i₂ t.1.2.1) (i₂ t.1.2.2) i ≠ 0 → i = st c t)
    (ht₀ : ∀ c (t : L.OrdTriangle),
      wt₁ c (i₁ t.1.1) (i₁ t.1.2.1) (i₁ t.1.2.2) (st c t) *
          wt₂ c (i₂ t.1.1) (i₂ t.1.2.1) (i₂ t.1.2.2) (st c t) =
        wt (f₁ (i₁ t.1.1)) (f₁ (i₁ t.1.2.1)) (f₁ (i₁ t.1.2.2)) (st c t))
    (hcol : ∀ p, positionalTerm gp gn Q de wt M P p ≠ 0 →
      ∃ c, lab c = p.1 ∘ OrdEdge.push (h.left₀.trans h.left) ∧
        st c = p.2 ∘ OrdTriangle.push (h.left₀.trans h.left))
    (hfin₁ : ∀ c, (Function.support (positionalTerm gp gn Q₁ (de₁ c) (wt₁ c) K₁ P₁)).Finite)
    (hfin₂ : ∀ c, (Function.support (positionalTerm gp gn Q₂ (de₂ c) (wt₂ c) K₂ P₂)).Finite) :
    positionalSum gp gn Q de wt M P = ∑ c,
      positionalSum gp gn Q₁ (de₁ c) (wt₁ c) K₁ P₁ *
        positionalSum gp gn Q₂ (de₂ c) (wt₂ c) K₂ P₂ := by
  classical
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  have : Finite M.OrdTetrahedron := Subtype.finite
  have hE := isUnion_edge h
  have hT := isUnion_triangle h
  have hS := isUnion_tetrahedron h
  let T₁ := fun c => positionalTerm gp gn Q₁ (de₁ c) (wt₁ c) K₁ P₁
  let T₂ := fun c => positionalTerm gp gn Q₂ (de₂ c) (wt₂ c) K₂ P₂
  let g := fun c (x : ((K₁.OrdEdge → J) × (K₁.OrdTriangle → I₀)) ×
    ((K₂.OrdEdge → J) × (K₂.OrdTriangle → I₀))) => T₁ c x.1 * T₂ c x.2
  let res := fun p : (M.OrdEdge → J) × (M.OrdTriangle → I₀) =>
    ((p.1 ∘ OrdEdge.push h.left, p.2 ∘ OrdTriangle.push h.left),
      (p.1 ∘ OrdEdge.push h.right, p.2 ∘ OrdTriangle.push h.right))
  have hres : Function.Injective res := fun p q hpq => by
    simp only [res, Prod.mk.injEq] at hpq
    refine Prod.ext (funext fun e => ?_) (funext fun t => ?_)
    · rcases hE.cover e with ⟨b, rfl⟩ | ⟨b, rfl⟩
      exacts [congrFun hpq.1.1 b, congrFun hpq.2.1 b]
    · rcases hT.cover t with ⟨b, rfl⟩ | ⟨b, rfl⟩
      exacts [congrFun hpq.1.2 b, congrFun hpq.2.2 b]
  have hmatch : ∀ c x, g c x ≠ 0 →
      (∀ e, x.1.1 (OrdEdge.push h.left₀ e) = lab c e ∧
        x.2.1 (OrdEdge.push h.right₀ e) = lab c e) ∧
      ∀ t, x.1.2 (OrdTriangle.push h.left₀ t) = st c t ∧
        x.2.2 (OrdTriangle.push h.right₀ t) = st c t := fun c x hx => by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    let := Fintype.ofFinite V₁
    let := Fintype.ofFinite V₂
    obtain ⟨-, ht₁', he₁'⟩ := apply_ne_zero_of_positionalTerm (Set.toFinite _) h₁
    obtain ⟨-, ht₂', he₂'⟩ := apply_ne_zero_of_positionalTerm (Set.toFinite _) h₂
    exact ⟨fun e => ⟨he₀₁ c e _ (he₁' (e.push h.left₀)), he₀₂ c e _ (he₂' (e.push h.right₀))⟩,
      fun t => ⟨ht₀₁ c t _ (ht₁' (t.push h.left₀)), ht₀₂ c t _ (ht₂' (t.push h.right₀))⟩⟩
  have hrange : ∀ c, Function.support (g c) ⊆ Set.range res := fun c x hx => by
    obtain ⟨hxe, hxt⟩ := hmatch c x hx
    obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := hE.exists_glue x.1.1 x.2.1 fun e => (hxe e).1.trans (hxe e).2.symm
    obtain ⟨s, hs₁, hs₂⟩ := hT.exists_glue x.1.2 x.2.2 fun t => (hxt t).1.trans (hxt t).2.symm
    exact ⟨(ℓ, s), Prod.ext (Prod.ext hℓ₁ hs₁) (Prod.ext hℓ₂ hs₂)⟩
  have hgfin : ∀ c, (Function.support (g c)).Finite := fun c =>
    ((hfin₁ c).prod (hfin₂ c)).subset fun _ hx => mul_ne_zero_iff.1 hx
  have hterm : ∀ c p, lab c = p.1 ∘ OrdEdge.push (h.left₀.trans h.left) →
      st c = p.2 ∘ OrdTriangle.push (h.left₀.trans h.left) →
      g c (res p) = positionalTerm gp gn Q de wt M P p := fun c p hl hs => by
    have hσ := hS.finprod_eq_mul
      (fun σ => if ∃ i, σ.toFun i ∈ Q then 1 else tetScalar gp gn P p.1 p.2 σ)
      (fun σ => if ∃ i, σ.toFun i ∈ Q₁ then 1 else
        tetScalar gp gn P₁ (res p).1.1 (res p).1.2 σ)
      (fun σ => if ∃ i, σ.toFun i ∈ Q₂ then 1 else
        tetScalar gp gn P₂ (res p).2.1 (res p).2.2 σ)
      (fun σ _ => by
        simp only [res, OrdTetrahedron.toFun_push, Function.comp_apply, hQ₁,
          tetScalar_push h.left (hP₁ σ)])
      (fun σ _ => by
        simp only [res, OrdTetrahedron.toFun_push, Function.comp_apply, hQ₂,
          tetScalar_push h.right (hP₂ σ)])
      (fun σ => ((isEmpty_ordTetrahedron h).false σ).elim)
    have ht := hT.finprod_eq_mul (fun t => wt t.1.1 t.1.2.1 t.1.2.2 (p.2 t))
      (fun t => wt₁ c t.1.1 t.1.2.1 t.1.2.2 ((res p).1.2 t))
      (fun t => wt₂ c t.1.1 t.1.2.1 t.1.2.2 ((res p).2.2 t))
      (fun t ht => congrFun (ht₁ c t ht) _) (fun t ht => congrFun (ht₂ c t ht) _)
      (fun t => by
        have e₁ : (res p).1.2 (t.push h.left₀) = st c t := (congrFun hs t).symm
        have e₂ : (res p).2.2 (t.push h.right₀) = st c t :=
          (congrArg p.2 (hT.comm t)).symm.trans e₁
        have e₀ : p.2 ((t.push h.left₀).push h.left) = st c t := e₁
        simp only [e₁, e₂, e₀]
        exact ht₀ c t)
    have he := hE.finprod_eq_mul (fun e => de e.1.1 e.1.2 (p.1 e))
      (fun e => de₁ c e.1.1 e.1.2 ((res p).1.1 e))
      (fun e => de₂ c e.1.1 e.1.2 ((res p).2.1 e))
      (fun e he => congrFun (he₁ c e he) _) (fun e he => congrFun (he₂ c e he) _)
      (fun e => by
        have e₁ : (res p).1.1 (e.push h.left₀) = lab c e := (congrFun hl e).symm
        have e₂ : (res p).2.1 (e.push h.right₀) = lab c e :=
          (congrArg p.1 (hE.comm e)).symm.trans e₁
        have e₀ : p.1 ((e.push h.left₀).push h.left) = lab c e := e₁
        simp only [e₁, e₂, e₀]
        exact he₀ c e)
    simp only [g, T₁, T₂, positionalTerm, hσ, ht, he]
    ring
  have hsum : ∀ p, ∑ c, g c (res p) = positionalTerm gp gn Q de wt M P p := fun p => by
    by_cases hp : ∃ c, lab c = p.1 ∘ OrdEdge.push (h.left₀.trans h.left) ∧
        st c = p.2 ∘ OrdTriangle.push (h.left₀.trans h.left)
    · obtain ⟨c, hl, hs⟩ := hp
      rw [Finset.sum_eq_single c _ (fun hc => absurd (Finset.mem_univ c) hc), hterm c p hl hs]
      intro c' _ hne
      by_contra hz
      obtain ⟨hxe, hxt⟩ := hmatch c' _ hz
      exact hne (hinj (Prod.ext (funext fun e => ((hxe e).1.symm.trans (congrFun hl e).symm :))
        (funext fun t => ((hxt t).1.symm.trans (congrFun hs t).symm :))))
    · have h0 : positionalTerm gp gn Q de wt M P p = 0 := by
        by_contra hz
        exact hp (hcol p hz)
      rw [h0]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_contra hz
      obtain ⟨hxe, hxt⟩ := hmatch c _ hz
      exact hp ⟨c, funext fun e => (hxe e).1.symm, funext fun t => (hxt t).1.symm⟩
  have hfin : ∀ c, (Function.support fun p => g c (res p)).Finite := fun c =>
    (hgfin c).preimage hres.injOn
  rw [positionalSum_eq_finsum, ← finsum_congr hsum, finsum_sum_comm _ _ fun c _ => hfin c]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [positionalSum_eq_finsum (hfin₁ c), positionalSum_eq_finsum (hfin₂ c),
      finsum_mul, finsum_congr fun p₁ => mul_finsum _ _, ← finsum_curry (g c) (hgfin c)]
    rw [← finsum_mem_range hres]
    rw [finsum_mem_def, Set.indicator_eq_self.2 (hrange c)]
  · refine (Set.finite_iUnion fun c : κ => hfin c).subset fun p hp => ?_
    by_contra hz
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hz
    exact hp ((hsum p).symm.trans (Finset.sum_eq_zero fun c _ => hz c))

/-- **Disjoint union.**  If the shared complex is empty, the positional sum is the product of
those of the two parts. -/
theorem positionalSum_eq_mul [Finite V] [Finite V₁] [Finite V₂] (hL : L.faces = ∅)
    {gp gn : TetWeights k J I₀} {Q : Set V} {Q₁ : Set V₁} {Q₂ : Set V₂}
    {P : Set (Fin 4 → V)} {P₁ : Set (Fin 4 → V₁)} {P₂ : Set (Fin 4 → V₂)}
    {de : V → V → J → k} {de₁ : V₁ → V₁ → J → k} {de₂ : V₂ → V₂ → J → k}
    {wt : V → V → V → I₀ → k} {wt₁ : V₁ → V₁ → V₁ → I₀ → k} {wt₂ : V₂ → V₂ → V₂ → I₀ → k}
    (hQ₁ : ∀ x, f₁ x ∈ Q ↔ x ∈ Q₁) (hQ₂ : ∀ x, f₂ x ∈ Q ↔ x ∈ Q₂)
    (hP₁ : ∀ σ : K₁.OrdTetrahedron, f₁ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₁)
    (hP₂ : ∀ σ : K₂.OrdTetrahedron, f₂ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₂)
    (he₁ : ∀ e : K₁.OrdEdge, de₁ e.1.1 e.1.2 = de (f₁ e.1.1) (f₁ e.1.2))
    (he₂ : ∀ e : K₂.OrdEdge, de₂ e.1.1 e.1.2 = de (f₂ e.1.1) (f₂ e.1.2))
    (ht₁ : ∀ t : K₁.OrdTriangle,
      wt₁ t.1.1 t.1.2.1 t.1.2.2 = wt (f₁ t.1.1) (f₁ t.1.2.1) (f₁ t.1.2.2))
    (ht₂ : ∀ t : K₂.OrdTriangle,
      wt₂ t.1.1 t.1.2.1 t.1.2.2 = wt (f₂ t.1.1) (f₂ t.1.2.1) (f₂ t.1.2.2))
    (hfin₁ : (Function.support (positionalTerm gp gn Q₁ de₁ wt₁ K₁ P₁)).Finite)
    (hfin₂ : (Function.support (positionalTerm gp gn Q₂ de₂ wt₂ K₂ P₂)).Finite) :
    positionalSum gp gn Q de wt M P =
      positionalSum gp gn Q₁ de₁ wt₁ K₁ P₁ * positionalSum gp gn Q₂ de₂ wt₂ K₂ P₂ := by
  have : IsEmpty L.OrdEdge := ⟨fun e => by simpa [hL] using e.2.2⟩
  have : IsEmpty L.OrdTriangle := ⟨fun t => by simpa [hL] using t.2.2.2⟩
  rw [positionalSum_eq_sum_mul h (κ := Unit) (fun _ => isEmptyElim) (fun _ => isEmptyElim)
    (fun _ _ _ => rfl) (de₁ := fun _ => de₁) (de₂ := fun _ => de₂) (wt₁ := fun _ => wt₁)
    (wt₂ := fun _ => wt₂) hQ₁ hQ₂ hP₁ hP₂ (fun _ e _ => he₁ e) (fun _ e _ => he₂ e)
    (fun _ => isEmptyElim) (fun _ => isEmptyElim) (fun _ => isEmptyElim)
    (fun _ t _ => ht₁ t) (fun _ t _ => ht₂ t)
    (fun _ => isEmptyElim) (fun _ => isEmptyElim) (fun _ => isEmptyElim)
    (fun _ _ => ⟨(), funext isEmptyElim, funext isEmptyElim⟩) (fun _ => hfin₁) (fun _ => hfin₂)]
  simp

end Glue

end StateSum
