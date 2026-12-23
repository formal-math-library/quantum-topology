/-
The sides of disjoint separating sets and the ends of a deck transformation.
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Real.Basic

/-!
# The order of sides

A complete leaf of a foliated plane cuts it into two connected sides.  Here such a set is any
`L` with a pair of sides `U`, `V` in the sense of `IsSidePair`, and an end of a deck
transformation `γ` lies on a side when the forward orbit of a point stays in it from some time on.
The lemmas say how the sides of disjoint leaves are nested and what this forces on the ends.

* `Surface.IsSidePair`, `Surface.EndsIn`: the two notions.
* `Surface.IsSidePair.subset_of_subset`: disjoint leaves have nested sides.
* `Surface.IsSidePair.outer_cases`, `Surface.IsSidePair.disjoint_image_outer`: outer sides.
* `Surface.not_endsIn_squeeze`: no end lies between the leaves of a sequence and their limit.
-/

open Filter Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {L L' U U' V V' : Set X}

/-- The two connected sides `U` and `V` of a separating set `L`. -/
structure IsSidePair (L U V : Set X) : Prop where
  nonempty : L.Nonempty
  isPreconnected : IsPreconnected L
  isOpen_left : IsOpen U
  isOpen_right : IsOpen V
  isPreconnected_left : IsPreconnected U
  isPreconnected_right : IsPreconnected V
  disjoint : Disjoint U V
  union_eq : U ∪ V = Lᶜ
  subset_closure_left : L ⊆ closure U
  subset_closure_right : L ⊆ closure V

namespace IsSidePair

/-- A pair of sides may be taken in the other order. -/
theorem symm (h : IsSidePair L U V) : IsSidePair L V U :=
  ⟨h.nonempty, h.isPreconnected, h.isOpen_right, h.isOpen_left, h.isPreconnected_right,
    h.isPreconnected_left, h.disjoint.symm, by rw [union_comm, h.union_eq],
    h.subset_closure_right, h.subset_closure_left⟩

/-- A point of a side is not on the leaf. -/
theorem notMem_of_mem_left (h : IsSidePair L U V) {x : X} (hx : x ∈ U) : x ∉ L := by
  have : x ∈ U ∪ V := Or.inl hx
  rwa [h.union_eq] at this

/-- A connected set off `L` lies on one side. -/
theorem subset_or_subset (h : IsSidePair L U V) {C : Set X} (hC : IsPreconnected C)
    (hd : Disjoint C L) : C ⊆ U ∨ C ⊆ V := by
  refine (isPreconnected_iff_subset_of_disjoint.1 hC) U V h.isOpen_left h.isOpen_right ?_ ?_
  · rw [h.union_eq]
    exact fun x hx => disjoint_left.1 hd hx
  · rw [h.disjoint.inter_eq, inter_empty]

/-- A connected set off `L` that meets a side lies on it. -/
theorem subset_of_mem (h : IsSidePair L U V) {C : Set X} (hC : IsPreconnected C)
    (hd : Disjoint C L) {x : X} (hxC : x ∈ C) (hx : x ∈ U) : C ⊆ U :=
  (h.subset_or_subset hC hd).resolve_right fun hV => disjoint_left.1 h.disjoint hx (hV hxC)

/-- The sides are the components of the complement. -/
theorem connectedComponentIn_eq (h : IsSidePair L U V) {x : X} (hx : x ∈ U) :
    connectedComponentIn Lᶜ x = U := by
  have hxL : x ∈ Lᶜ := h.notMem_of_mem_left hx
  refine Subset.antisymm (h.subset_of_mem isPreconnected_connectedComponentIn
    (disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy)
    (mem_connectedComponentIn hxL) hx) ?_
  exact h.isPreconnected_left.subset_connectedComponentIn hx fun y hy => h.notMem_of_mem_left hy

/-- A side together with the leaf is preconnected. -/
theorem isPreconnected_union (h : IsSidePair L U V) : IsPreconnected (U ∪ L) :=
  h.isPreconnected_left.subset_closure subset_union_left
    (union_subset subset_closure h.subset_closure_left)

/-- If `L'` lies on the side `U` of `L` and `L` on the side `U'` of `L'`, then the far sides lie
in the near ones. -/
theorem subset_of_subset (h : IsSidePair L U V) (h' : IsSidePair L' U' V') (hL' : L' ⊆ U)
    (hL : L ⊆ U') : V ∪ L ⊆ U' ∧ V' ∪ L' ⊆ U := by
  have key : ∀ {L L' U U' V V' : Set X}, IsSidePair L U V → IsSidePair L' U' V' → L' ⊆ U →
      L ⊆ U' → V ∪ L ⊆ U' := by
    intro L L' U U' V V' h h' hL' hL
    obtain ⟨x, hx⟩ := h.nonempty
    refine h'.subset_of_mem h.symm.isPreconnected_union ?_ (Or.inr hx) (hL hx)
    refine disjoint_left.2 fun y hy hy' => ?_
    rcases hy with hy | hy
    · exact disjoint_left.1 h.disjoint (hL' hy') hy
    · exact h.notMem_of_mem_left (hL' hy') hy
  exact ⟨key h h' hL' hL, key h' h hL hL'⟩

/-- Images under a homeomorphism of the space. -/
theorem image (h : IsSidePair L U V) (e : X ≃ₜ X) : IsSidePair (e '' L) (e '' U) (e '' V) where
  nonempty := h.nonempty.image _
  isPreconnected := h.isPreconnected.image _ e.continuous.continuousOn
  isOpen_left := e.isOpenMap _ h.isOpen_left
  isOpen_right := e.isOpenMap _ h.isOpen_right
  isPreconnected_left := h.isPreconnected_left.image _ e.continuous.continuousOn
  isPreconnected_right := h.isPreconnected_right.image _ e.continuous.continuousOn
  disjoint := (disjoint_image_iff e.injective).2 h.disjoint
  union_eq := by rw [← image_union, h.union_eq, image_compl_eq e.bijective]
  subset_closure_left := by rw [← e.image_closure]; exact image_mono h.subset_closure_left
  subset_closure_right := by rw [← e.image_closure]; exact image_mono h.subset_closure_right

end IsSidePair

variable {G : Type*} [Group G] [MulAction G X] {γ : G} {x y : X}

/-- The forward orbit of `y` under `γ` ends in `U`. -/
def EndsIn (γ : G) (y : X) (U : Set X) : Prop :=
  ∀ᶠ k : ℕ in atTop, γ ^ k • y ∈ U

omit [TopologicalSpace X] in
/-- An end in a set is in every larger set. -/
theorem EndsIn.mono {U W : Set X} (h : EndsIn γ y U) (hUW : U ⊆ W) : EndsIn γ y W :=
  Filter.Eventually.mono h fun _ hk => hUW hk

omit [TopologicalSpace X] in
/-- An end in two sets is in their intersection. -/
theorem EndsIn.inter {U W : Set X} (h : EndsIn γ y U) (h' : EndsIn γ y W) :
    EndsIn γ y (U ∩ W) :=
  Filter.Eventually.and h h'

omit [TopologicalSpace X] in
/-- A set containing an end is non-empty. -/
theorem EndsIn.nonempty {U : Set X} (h : EndsIn γ y U) : U.Nonempty :=
  let ⟨_, hk⟩ := Filter.Eventually.exists h
  ⟨_, hk⟩

omit [TopologicalSpace X] in
/-- Two sets containing one end meet. -/
theorem EndsIn.not_disjoint {U W : Set X} (h : EndsIn γ y U) (h' : EndsIn γ y W) :
    ¬ Disjoint U W :=
  not_disjoint_iff_nonempty_inter.2 (h.inter h').nonempty

omit [TopologicalSpace X] in
/-- An end is fixed by the deck transformation. -/
theorem EndsIn.image {U : Set X} (h : EndsIn γ y U) :
    EndsIn γ y ((γ • ·) '' U) ∧ EndsIn γ y ((γ⁻¹ • ·) '' U) := by
  rw [EndsIn, eventually_atTop] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨eventually_atTop.2 ⟨n + 1, fun k hk => ⟨_, hn (k - 1) (by omega), ?_⟩⟩,
    eventually_atTop.2 ⟨n, fun k hk => ⟨_, hn (k + 1) (by omega), ?_⟩⟩⟩
  · show γ • γ ^ (k - 1) • y = _
    rw [smul_smul, ← pow_succ', show k - 1 + 1 = k by omega]
  · show γ⁻¹ • γ ^ (k + 1) • y = _
    rw [smul_smul, pow_succ', inv_mul_cancel_left]

namespace IsSidePair

variable {I I' O O' : Set X}

/-- **Nesting of outer sides.**  Two disjoint sets with an end on their inner sides `I`, `I'`
have nested or disjoint outer sides, which do not cover the space. -/
theorem outer_cases (h : IsSidePair L I O) (h' : IsSidePair L' I' O') (hd : Disjoint L L')
    (e : EndsIn γ y I) (e' : EndsIn γ y I') :
    (O ⊆ O' ∨ O' ⊆ O ∨ Disjoint O O') ∧ O ∪ O' ≠ univ := by
  refine ⟨?_, fun hu => ?_⟩
  · rcases h.subset_or_subset h'.isPreconnected hd.symm with hL' | hL' <;>
      rcases h'.subset_or_subset h.isPreconnected hd with hL | hL
    · have := (h.subset_of_subset h' hL' hL).1
      exact Or.inr (Or.inr (h'.disjoint.mono_left (subset_union_left.trans this)))
    · exact Or.inl (subset_union_left.trans (h.subset_of_subset h'.symm hL' hL).1)
    · exact Or.inr (Or.inl (subset_union_left.trans (h.symm.subset_of_subset h' hL' hL).2))
    · refine absurd ?_ (e.not_disjoint e')
      exact h'.disjoint.symm.mono_left
        (subset_union_left.trans (h.symm.subset_of_subset h'.symm hL' hL).1)
  · obtain ⟨z, hz, hz'⟩ := (e.inter e').nonempty
    rcases (hu.symm ▸ mem_univ z : z ∈ O ∪ O') with g | g
    exacts [disjoint_left.1 h.disjoint hz g, disjoint_left.1 h'.disjoint hz' g]

/-- The outer side is nested with none of its translates by the transformation. -/
theorem disjoint_image_outer [ContinuousConstSMul G X] (h : IsSidePair L I O)
    (hd : Disjoint ((γ • ·) '' L) L) (e : ∀ z, EndsIn γ z I) (e' : ∀ z, EndsIn γ⁻¹ z I) :
    ¬ (γ • ·) '' O ⊆ O ∧ ¬ O ⊆ (γ • ·) '' O ∧ Disjoint ((γ • ·) '' O) O := by
  obtain ⟨z, hz⟩ : O.Nonempty := closure_nonempty_iff.1 (h.nonempty.mono h.subset_closure_right)
  have key : ∀ g : G, (∀ w, EndsIn g w I) → ¬ (g • ·) '' O ⊆ O := fun g hg hsub => by
    have hk : ∀ k : ℕ, g ^ k • z ∈ O := fun k => by
      induction k with
      | zero => simpa using hz
      | succ k ih => rw [pow_succ', mul_smul]; exact hsub (mem_image_of_mem _ ih)
    obtain ⟨k, hkI⟩ := (hg z).exists
    exact disjoint_left.1 h.disjoint hkI (hk k)
  have h1 := key γ e
  have h2 : ¬ O ⊆ (γ • ·) '' O := fun hsub => key γ⁻¹ e' <| image_subset_iff.2 fun w hw => by
    obtain ⟨v, hv, rfl⟩ := hsub hw
    simpa using hv
  refine ⟨h1, h2, ?_⟩
  rcases ((h.image (Homeomorph.smul γ)).outer_cases h (by simpa using hd) (e z).image.1
    (e z)).1 with g | g | g
  exacts [absurd (by simpa using g) h1, absurd (by simpa using g) h2, by simpa using g]

end IsSidePair

/-- **Squeeze.**  Let the leaves `L i` increase to the leaf `Lw`: their lower sides `V i` cover
every leaf in the lower side `Vw`.  If `γ` does not fix `Lw`, the forward end of `γ` does not lie
between all of them and `Lw`. -/
theorem not_endsIn_squeeze [ContinuousConstSMul G X] {ι : Type*} [LinearOrder ι] [NoMaxOrder ι]
    [Nonempty ι]
    {𝓛 : Set (Set X)} (h𝓛 : 𝓛.PairwiseDisjoint id)
    (hsmul : ∀ g : G, ∀ M ∈ 𝓛, (g • ·) '' M ∈ 𝓛) {L U V : ι → Set X} {Lw Uw Vw : Set X}
    (hL : ∀ i, L i ∈ 𝓛 ∧ IsSidePair (L i) (U i) (V i)) (hw : Lw ∈ 𝓛 ∧ IsSidePair Lw Uw Vw)
    (hlt : ∀ i j, i < j → L i ⊆ V j ∧ L j ⊆ U i) (hbelow : ∀ i, L i ⊆ Vw ∧ Lw ⊆ U i)
    (hsup : ∀ M ∈ 𝓛, M ∩ Vw ⊆ ⋃ i, V i) (hne : (γ • ·) '' Lw ≠ Lw) :
    ¬ ∀ i, EndsIn γ y (U i ∩ Vw) := by
  intro he
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- a leaf in the lower side lies below all late leaves
  have hlate : ∀ M ∈ 𝓛, M.Nonempty → IsPreconnected M → M ⊆ Vw →
      ∀ i, ∃ j, i < j ∧ M ⊆ V j := by
    rintro M hM ⟨p, hp⟩ hMc hMw i
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsup M hM ⟨hp, hMw hp⟩)
    obtain ⟨j₁, hj₁⟩ := exists_gt (max i k)
    obtain ⟨j₂, hj₂⟩ := exists_gt j₁
    have hmono : ∀ {j j'}, j < j' → V j ⊆ V j' := fun {j j'} hjj =>
      subset_union_left.trans
        ((hL j).2.subset_of_subset (hL j').2.symm (hlt _ _ hjj).2 (hlt _ _ hjj).1).1
    have hfin : ∀ j, k < j → M ≠ L j → M ⊆ V j := fun j hj hne' =>
      (hL j).2.symm.subset_of_mem hMc (h𝓛 hM (hL j).1 hne') hp (hmono hj hk)
    by_cases hMj : M = L j₁
    · refine ⟨j₂, lt_of_le_of_lt (le_max_left i k) (hj₁.trans hj₂), hfin _
        (lt_of_le_of_lt (le_max_right i k) (hj₁.trans hj₂)) fun e => ?_⟩
      have h1 := (hlt j₁ j₂ hj₂).2
      rw [← e, hMj] at h1
      exact (hL j₁).2.notMem_of_mem_left (h1 (hMj ▸ hp)) (hMj ▸ hp)
    · exact ⟨j₁, lt_of_le_of_lt (le_max_left i k) hj₁, hfin _
        (lt_of_le_of_lt (le_max_right i k) hj₁) hMj⟩
  -- the argument for a transformation carrying the limit leaf below itself
  suffices key : ∀ g : G, (∀ W, EndsIn γ y W → EndsIn γ y ((g • ·) '' W)) →
      (g • ·) '' Lw ⊆ Vw → False by
    have hne' : Disjoint ((γ • ·) '' Lw) Lw := h𝓛 (hsmul γ _ hw.1) hw.1 hne
    rcases hw.2.subset_or_subset ((hw.2.image (Homeomorph.smul γ)).isPreconnected)
      hne' with hside | hside
    · -- then the inverse carries it below itself
      refine key γ⁻¹ (fun W hW => hW.image.2) ?_
      have hg := hw.2.image (Homeomorph.smul γ)
      rcases hg.subset_or_subset hw.2.isPreconnected hne'.symm with g | g
      · exfalso
        refine ((he i₀).mono inter_subset_right).not_disjoint
          (((he i₀).mono inter_subset_right).image.1) (hg.disjoint.mono_left ?_)
        exact subset_union_left.trans (hw.2.subset_of_subset hg hside g).1
      · refine image_subset_iff.2 fun p hp => ?_
        obtain ⟨v, hv, rfl⟩ := g hp
        show γ⁻¹ • γ • v ∈ Vw
        rwa [inv_smul_smul]
    · exact key γ (fun W hW => hW.image.1) hside
  intro g hg hside
  have hgw := hw.2.image (Homeomorph.smul g)
  have hgVw : EndsIn γ y ((g • ·) '' Vw) := hg _ ((he i₀).mono inter_subset_right)
  -- a late lower side contains the translate of the limit leaf
  obtain ⟨i, -, hi⟩ := hlate _ (hsmul g _ hw.1) hgw.nonempty hgw.isPreconnected hside i₀
  have hUi : U i ⊆ (g • ·) '' Vw := by
    refine (hgw.subset_or_subset (hL i).2.isPreconnected_left ?_).resolve_left fun h1 =>
      hgVw.not_disjoint (((he i).mono inter_subset_left).mono h1) hgw.disjoint.symm
    exact (hL i).2.disjoint.mono_right hi
  have hwg : Lw ⊆ (g • ·) '' Vw := (hbelow i).2.trans hUi
  -- and a translated late lower side contains the limit leaf
  obtain ⟨j, -, hj⟩ := hlate _ (hsmul g⁻¹ _ hw.1)
    ((hw.2.image (Homeomorph.smul g⁻¹)).nonempty)
    ((hw.2.image (Homeomorph.smul g⁻¹)).isPreconnected)
    (image_subset_iff.2 fun p hp => by
      obtain ⟨v, hv, rfl⟩ := hwg hp
      show g⁻¹ • g • v ∈ Vw
      rwa [inv_smul_smul]) i₀
  have hjw : Lw ⊆ (g • ·) '' V j := fun p hp =>
    ⟨g⁻¹ • p, hj (mem_image_of_mem _ hp), smul_inv_smul g p⟩
  have hgj := (hL j).2.image (Homeomorph.smul g)
  have hendj : EndsIn γ y ((g • ·) '' U j) := hg _ ((he j).mono inter_subset_left)
  have hgUw : (g • ·) '' U j ⊆ Vw := by
    refine (hw.2.subset_or_subset hgj.isPreconnected_left ?_).resolve_left fun h1 =>
      ((he i).mono inter_subset_right).not_disjoint (hendj.mono h1) hw.2.disjoint.symm
    exact hgj.disjoint.mono_right hjw
  have hgLj : (g • ·) '' L j ⊆ Vw := by
    intro p hp
    have hc : p ∈ closure Vw := closure_mono hgUw (hgj.subset_closure_left hp)
    by_contra hpV
    have hpL : p ∈ Lw := by
      by_contra hpL
      have : p ∈ Uw := (hw.2.union_eq.symm ▸ hpL : p ∈ Uw ∪ Vw).resolve_right hpV
      exact disjoint_left.1 (hw.2.disjoint.symm.closure_left hw.2.isOpen_left) hc this
    exact hgj.symm.notMem_of_mem_left (hjw hpL) hp
  obtain ⟨l, -, hl⟩ := hlate _ (hsmul g _ (hL j).1) hgj.nonempty hgj.isPreconnected hgLj i₀
  have hUl : U l ⊆ (g • ·) '' V j := by
    obtain ⟨p, hp⟩ := hw.2.nonempty
    exact hgj.symm.subset_of_mem (hL l).2.isPreconnected_left
      ((hL l).2.disjoint.mono_right hl) ((hbelow l).2 hp) (hjw hp)
  exact hendj.not_disjoint (((he l).mono inter_subset_left).mono hUl) hgj.disjoint

end Surface
