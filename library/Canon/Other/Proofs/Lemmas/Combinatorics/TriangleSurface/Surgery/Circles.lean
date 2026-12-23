import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Components

/-!
# Removing a closed curve of crossings

A closed double curve bounds discs in the folded disc. Flipping them removes the crossing and
leaves the rim as it was.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {g : α → γ} {σ : α → α}
  {G : Type*} [Monoid G] {ℓ : γ → γ → G} {T₀ T C : Finset (Finset α)}

/-- A folded disc with fewer crossings, made of the same triangles below, whose rim still has
non-trivial product. -/
def Improves (g : α → γ) (σ : α → α) (ℓ : γ → γ → G) (T₀ T C : Finset (Finset α)) : Prop :=
  ∃ T' C', IsFolded T' g σ ∧ IsCrossingSet g σ T₀ T' C' ∧ C'.card < C.card ∧
    T'.image (Finset.image g) ⊆ T.image (Finset.image g) ∧ vertices T' ⊆ vertices T ∧
    (∀ e ∈ boundary T', ∃ f ∈ boundary T, f.image g = e.image g) ∧
    ∃ l, IsRim T' l ∧ rimProd ℓ (l.map g) ≠ 1

/-- A move whose result is a disc with non-trivial rim product improves the folded disc. -/
theorem improves_of_isMove (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {Z₀ P₀ P₁ : Finset (Finset α)} (hM : IsMove σ T Z₀ P₀ P₁)
    (hZC : Z₀ ⊆ C) (hZne : Z₀.Nonempty) (hdisc : IsDisc (reglue σ Z₀ P₀ P₁))
    (hbd : ∀ e ∈ boundary (reglue σ Z₀ P₀ P₁), ∃ f ∈ boundary T, f.image g = e.image g)
    (hbdv : ∀ v ∈ vertices (boundary T), v ∈ vertices (reglue σ Z₀ P₀ P₁) →
      v ∈ vertices (boundary (reglue σ Z₀ P₀ P₁)))
    (hrim : ∃ l, IsRim (reglue σ Z₀ P₀ P₁) l ∧ rimProd ℓ (l.map g) ≠ 1) :
    Improves g σ ℓ T₀ T C := by
  obtain ⟨hF', hC', himg⟩ := hM.isFolded_reglue hF hC hF₀ hZC hdisc hbd hbdv
  refine ⟨_, _, hF', hC', card_lt_card ⟨fun e he => (mem_sdiff.1 (mem_inter.1 he).1).1, ?_⟩,
    himg, hM.vertices_reglue_subset, hbd, hrim⟩
  obtain ⟨z, hz⟩ := hZne
  exact fun h => (mem_sdiff.1 (mem_inter.1 (h (hZC hz))).1).2 hz

/-- Flipping along closed curves: when the parts have the rims expected, the disc improves. -/
theorem improves_of_circle_move (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {c c' P₀ P₁ D₁ : Finset (Finset α)} (hD : IsDoubleCurve σ T c c')
    (hcC : c ∪ c' ⊆ C) (hdis : Disjoint (vertices c) (vertices (boundary T)))
    (hM : IsMove σ T (c ∪ c') P₀ P₁) (h₀ : IsSurface P₀) (h₁ : IsSurface P₁)
    (hb₀ : boundary P₀ = boundary T ∪ D₁.image (Finset.image σ)) (hb₁ : boundary P₁ = D₁)
    (hD₁ : D₁ ⊆ c ∪ c') (hconn : IsConnected (reglue σ (c ∪ c') P₀ P₁))
    (hχ : eulerChar P₀ + eulerChar P₁ = 1)
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  set D₀ := D₁.image (Finset.image σ) with hD₀
  have hint : ∀ e ∈ c ∪ c', e ∉ boundary T := fun e he =>
    hF.partners_interior e (hD.subset_partners he)
  have hD₀Z : D₀ ⊆ c ∪ c' := fun e he => by
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact hD.image_mem f (hD₁ hf)
  have hZ : (c ∪ c').filter (fun e => e ∈ edges P₀ ∧ e.image σ ∈ edges P₁) = D₀ := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, he₀, -⟩
      have : e ∈ boundary P₀ :=
        mem_boundary.2 ⟨he₀, le_antisymm (hM.degree_left e he) (one_le_degree he₀)⟩
      rw [hb₀, mem_union] at this
      exact this.resolve_left (hint e he)
    · intro he
      refine ⟨hD₀Z he, boundary_subset_edges (hb₀.symm ▸ mem_union_right _ he),
        boundary_subset_edges (hb₁.symm ▸ ?_)⟩
      obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      rwa [image_image, hF.involutive.comp_self, image_id]
  obtain ⟨hS, -, hB, hE⟩ := hM.isSurface_reglue hF h₀ h₁
  rw [hZ] at hB hE
  have hbT : boundary (reglue σ (c ∪ c') P₀ P₁) = boundary T := by
    rw [hB, hb₀, hb₁, show D₁.image (Finset.image (swapAt σ (c ∪ c'))) = D₀ from
      image_congr fun f hf => IsMove.image_swapAt_of_mem (hD₁ hf), union_assoc, union_self,
      union_sdiff_right, sdiff_eq_self_of_disjoint]
    exact disjoint_left.2 fun e he he' => hint e (hD₀Z he') he
  have hcard : (vertices D₀).card = D₀.card := by
    have hdis' : Disjoint (vertices (c ∪ c')) (vertices (boundary T)) := by
      rw [vertices_union, disjoint_union_left]
      exact ⟨hdis, hD.disjoint_boundary_iff.2 hdis⟩
    have h2 : ∀ v ∈ vertices D₀, (D₀.filter (v ∈ ·)).card = 2 := by
      intro v hv
      have hv' := vertices_mono hD₀Z hv
      have hvp := vertices_mono hD.subset_partners hv'
      have h := hF.card_at v hvp
      rw [if_neg (disjoint_left.1 hdis' hv')] at h
      rw [← h]
      congr 1
      ext f
      simp only [mem_filter]
      refine ⟨fun hf => ⟨hD.subset_partners (hD₀Z hf.1), hf.2⟩, fun hf => ⟨?_, hf.2⟩⟩
      obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
      rw [← hZ] at he ⊢
      obtain ⟨heZ, he₀, he₁⟩ := mem_filter.1 he
      have hfZ := hD.closed e heZ f hf.1 ⟨v, mem_inter.2 ⟨hve, hf.2⟩⟩
      exact mem_filter.2 ⟨hfZ, hM.full_left f hfZ v hf.2 (edge_subset_vertices he₀ hve),
        hM.full_right _ (hD.image_mem f hfZ) _ (mem_image_of_mem σ hf.2)
          (edge_subset_vertices he₁ (mem_image_of_mem σ hve))⟩
    have := sum_card_at (F := D₀)
      (fun e he => (mem_edges.1 (mem_filter.1 (hD.subset_partners (hD₀Z he))).1).1)
    rw [sum_congr rfl h2, sum_const, smul_eq_mul] at this
    omega
  obtain ⟨l, hl, hne⟩ := hl
  refine improves_of_isMove hC hF₀ hF hM hcC (hD.curve.nonempty.mono subset_union_left)
    ⟨hS, hconn, hbT ▸ hF.boundary_nonempty, ?_⟩
    (fun e he => ⟨e, hbT ▸ he, rfl⟩) (fun v hv _ => hbT.symm ▸ hv)
    ⟨l, ⟨hl.nodup, hl.three_le, hbT.symm ▸ hl.toFinset_eq⟩, hne⟩
  rw [hE, hχ, hcard]
  simp

/-- A crossing curve glued to itself: its inner disc is flipped. -/
theorem improves_self (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {c : Finset (Finset α)} (hD : IsDoubleCurve σ T c c)
    (hcC : c ∪ c ⊆ C) (hdis : Disjoint (vertices c) (vertices (boundary T)))
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  obtain ⟨A, B, hs, hA, hbA, hbB, hχB, -⟩ := hF.toIsDisc.exists_split_circle hD.curve hdis
  have hcσ : c.image (Finset.image σ) = c := hD.image_eq
  have hM : IsMove σ T (c ∪ c) B A :=
    { subset_partners := hD.subset_partners
      image_mem := hD.image_mem
      closed := hD.closed
      left_subset := by rw [← hs.union_eq]; exact subset_union_right
      right_subset := by rw [← hs.union_eq]; exact subset_union_left
      disjoint := hs.disjoint.symm
      vertices_inter := by rw [inter_comm, hs.vertices_inter, union_self]
      edges_inter := by rw [inter_comm, hs.edges_inter, union_self]
      vertices_out := fun _ _ _ t ht _ => by rw [union_comm, hs.union_eq]; exact ht
      degree_left := fun e he => hs.symm.degree_le_one (by simpa using he)
      degree_right := fun e he => hs.degree_le_one (by simpa using he)
      full_left := fun e he _ _ _ => hs.symm.mem_edges_left (by simpa using he)
      full_right := fun e he _ _ _ => hs.mem_edges_left (by simpa using he) }
  refine improves_of_circle_move hC hF₀ hF hD hcC hdis hM hs.surface_right hs.surface_left
    (by rw [hbB, hcσ]) hbA (by simp) ?_ (by rw [hχB, hA.eulerChar_eq]; norm_num) hl
  refine hs.connected_right.union (hA.connected.image (hM.swapAt_injective hF).injOn) ?_
  obtain ⟨-, hE, -⟩ := hM.isSurface_reglue hF hs.surface_right hs.surface_left
  rw [hE]
  obtain ⟨e, he⟩ := hD.curve.nonempty
  exact ⟨e, mem_filter.2 ⟨mem_union_left _ he, hs.symm.mem_edges_left he,
    hs.mem_edges_left (hcσ ▸ mem_image_of_mem _ he)⟩⟩

/-- Nested crossing circles: the outer disc is replaced by the inner one. -/
theorem improves_nested (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {c c' A₁ B₁ A₂ B₂ : Finset (Finset α)} (hD : IsDoubleCurve σ T c c')
    (hcC : c ∪ c' ⊆ C) (hdis : Disjoint (vertices c) (vertices (boundary T)))
    (hcc : Disjoint (vertices c) (vertices c'))
    (hs₁ : IsSplit T c A₁ B₁) (hs₂ : IsSplit T c' A₂ B₂)
    (hA₂ : IsDisc A₂) (hb₂ : boundary A₂ = c') (hb₁ : boundary B₁ = boundary T ∪ c)
    (hχ₁ : eulerChar B₁ = 0)
    (hdis₂ : Disjoint (boundary T) (edges A₂))
    (hin : Disjoint (vertices c') (vertices B₁))
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  have hB₁T : B₁ ⊆ T := by rw [← hs₁.union_eq]; exact subset_union_right
  have hA₂T : A₂ ⊆ T := by rw [← hs₂.union_eq]; exact subset_union_left
  have hnot : ∀ e ∈ c', e ∉ edges B₁ := fun e he h => by
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by rw [(mem_edges.1 h).1]; norm_num)
    exact disjoint_left.1 hin (mem_vertices.2 ⟨e, he, hv⟩) (edge_subset_vertices h hv)
  have hBB : B₁ ⊆ B₂ := by
    refine (hs₂.subset_or hB₁T hs₁.connected_right fun e he => ?_).resolve_left fun h => ?_
    · rw [degree_eq_zero (mem_edges.1 (mem_filter.1
        (hD.subset_partners (mem_union_right _ he))).1).1 (hnot e he)]
      omega
    · obtain ⟨e, he⟩ := hF.boundary_nonempty
      have heB : e ∈ edges B₁ := boundary_subset_edges (hb₁.symm ▸ mem_union_left _ he)
      exact disjoint_left.1 hdis₂ he (edges_mono h heB)
  have hAA : A₂ ⊆ A₁ := fun t ht =>
    (mem_union.1 (hs₁.union_eq.symm ▸ hA₂T ht)).resolve_right fun h =>
      disjoint_left.1 hs₂.disjoint ht (hBB h)
  have hM : IsMove σ T (c ∪ c') B₁ A₂ :=
    { subset_partners := hD.subset_partners
      image_mem := hD.image_mem
      closed := hD.closed
      left_subset := hB₁T
      right_subset := hA₂T
      disjoint := disjoint_left.2 fun t ht h => disjoint_left.1 hs₁.disjoint (hAA h) ht
      vertices_inter := fun v hv => vertices_mono subset_union_left (hs₁.vertices_inter ▸
        mem_inter.2 ⟨vertices_mono hAA (mem_inter.1 hv).2, (mem_inter.1 hv).1⟩)
      edges_inter := fun e he => mem_union_left _ (hs₁.edges_inter ▸
        mem_inter.2 ⟨edges_mono hAA (mem_inter.1 he).2, (mem_inter.1 he).1⟩)
      vertices_out := fun v hv hvZ t ht hvt => by
        rw [vertices_union, mem_union, not_or] at hvZ
        rcases mem_union.1 hv with h | h
        · exact mem_union_left _ (hs₁.symm.mem_left_of_mem h hvZ.1 ht hvt)
        · exact mem_union_right _ (hs₂.mem_left_of_mem h hvZ.2 ht hvt)
      degree_left := fun e he => by
        rcases mem_union.1 he with h | h
        · exact hs₁.symm.degree_le_one h
        · rw [degree_eq_zero (mem_edges.1 (mem_filter.1 (hD.subset_partners he)).1).1 (hnot e h)]
          omega
      degree_right := fun e he => by
        rcases mem_union.1 he with h | h
        · exact (card_le_card (filter_subset_filter _ hAA)).trans (hs₁.degree_le_one h)
        · exact hs₂.degree_le_one h
      full_left := fun e he v hve hv => by
        rcases mem_union.1 he with h | h
        · exact hs₁.symm.mem_edges_left h
        · exact absurd hv (disjoint_left.1 hin (mem_vertices.2 ⟨e, h, hve⟩))
      full_right := fun e he v hve hv => by
        rcases mem_union.1 he with h | h
        · have hvc : v ∈ vertices c := mem_vertices.2 ⟨e, h, hve⟩
          have hvB : v ∈ vertices B₂ := vertices_mono hBB
            (edge_subset_vertices (hs₁.symm.mem_edges_left h) hve)
          exact absurd (hs₂.vertices_inter ▸ mem_inter.2 ⟨hv, hvB⟩)
            (disjoint_left.1 hcc hvc)
        · exact hs₂.mem_edges_left h }
  have hc'c : c'.image (Finset.image σ) = c := by
    rw [← hD.image_eq, image_image]
    conv_rhs => rw [← image_id (s := c)]
    exact image_congr fun e _ => by
      simp [Function.comp, image_image, hF.involutive.comp_self]
  refine improves_of_circle_move hC hF₀ hF hD hcC hdis hM hs₁.surface_right hA₂.toIsSurface
    (by rw [hb₁, hc'c]) hb₂ subset_union_right ?_
    (by rw [hχ₁, hA₂.eulerChar_eq]; norm_num) hl
  refine hs₁.connected_right.union (hA₂.connected.image (hM.swapAt_injective hF).injOn) ?_
  obtain ⟨-, hE, -⟩ := hM.isSurface_reglue hF hs₁.surface_right hA₂.toIsSurface
  rw [hE]
  obtain ⟨e, he⟩ := hD.curve.nonempty
  exact ⟨e, mem_filter.2 ⟨mem_union_left _ he, hs₁.symm.mem_edges_left he,
    hs₂.mem_edges_left (hD.image_eq ▸ mem_image_of_mem _ he)⟩⟩

/-- Crossing circles side by side: both inner discs are flipped. -/
theorem improves_side_by_side (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {c c' A₁ B₁ A₂ B₂ : Finset (Finset α)} (hD : IsDoubleCurve σ T c c')
    (hcC : c ∪ c' ⊆ C) (hdis : Disjoint (vertices c) (vertices (boundary T)))
    (hs₁ : IsSplit T c A₁ B₁) (hs₂ : IsSplit T c' A₂ B₂) (hA₁ : IsDisc A₁) (hA₂ : IsDisc A₂)
    (hb₁ : boundary A₁ = c) (hb₂ : boundary A₂ = c') (hbB₁ : boundary B₁ = boundary T ∪ c)
    (hχ₁ : eulerChar B₁ = 0) (hout₁ : Disjoint (vertices c') (vertices A₁))
    (hout₂ : Disjoint (vertices c) (vertices A₂))
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  have hA₁T : A₁ ⊆ T := by rw [← hs₁.union_eq]; exact subset_union_left
  have hA₂T : A₂ ⊆ T := by rw [← hs₂.union_eq]; exact subset_union_left
  have hB₁T : B₁ ⊆ T := by rw [← hs₁.union_eq]; exact subset_union_right
  have hec : ∀ e ∈ c ∪ c', e.card = 2 := fun e he =>
    (mem_edges.1 (mem_filter.1 (hD.subset_partners he)).1).1
  have hnot : ∀ {P c : Finset (Finset α)}, Disjoint (vertices c) (vertices P) →
      (∀ e ∈ c, e.card = 2) → ∀ e ∈ c, e ∉ edges P := fun {P c} h hc e he hP => by
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by rw [hc e he]; norm_num)
    exact disjoint_left.1 h (mem_vertices.2 ⟨e, he, hv⟩) (edge_subset_vertices hP hv)
  have hnot₁ := hnot hout₁ fun e he => hec e (mem_union_right _ he)
  have hnot₂ := hnot hout₂ fun e he => hec e (mem_union_left _ he)
  have hA₁B₂ : A₁ ⊆ B₂ := by
    refine (hs₂.subset_or hA₁T hA₁.connected fun e he => ?_).resolve_left fun h => ?_
    · rw [degree_eq_zero (hec e (mem_union_right _ he)) (hnot₁ e he)]; omega
    · obtain ⟨e, he⟩ := hD.curve.nonempty
      exact hnot₂ e he (edges_mono h (hs₁.mem_edges_left he))
  have hA₂B₁ : A₂ ⊆ B₁ := fun t ht =>
    (mem_union.1 (hs₁.union_eq.symm ▸ hA₂T ht)).resolve_left fun h =>
      disjoint_left.1 hs₂.disjoint ht (hA₁B₂ h)
  set Q := B₁ \ A₂ with hQ
  have hQB₁ : Q ⊆ B₁ := sdiff_subset
  have hQB₂ : Q ⊆ B₂ := fun t ht => (mem_union.1 (hs₂.union_eq.symm ▸ hB₁T (hQB₁ ht))).resolve_left
    (mem_sdiff.1 ht).2
  have hQA : Disjoint Q A₂ := sdiff_disjoint
  have hQU : Q ∪ A₂ = B₁ := sdiff_union_of_subset hA₂B₁
  have hV12 : Disjoint (vertices A₁) (vertices A₂) := disjoint_left.2 fun v h1 h2 => by
    have hv1 : v ∈ vertices c := hs₁.vertices_inter ▸ mem_inter.2 ⟨h1, vertices_mono hA₂B₁ h2⟩
    exact disjoint_left.1 hout₂ hv1 h2
  have hall : ∀ t ∈ T, t ∈ Q ∨ t ∈ A₁ ∨ t ∈ A₂ := fun t ht => by
    rcases mem_union.1 (hs₁.union_eq.symm ▸ ht) with h | h
    · exact .inr (.inl h)
    · by_cases h2 : t ∈ A₂
      · exact .inr (.inr h2)
      · exact .inl (mem_sdiff.2 ⟨h, h2⟩)
  have hQc : ∀ e ∈ c ∪ c', e ∈ edges Q := by
    intro e he
    rcases mem_union.1 he with h | h
    · obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (hs₁.symm.mem_edges_left h)
      exact mem_edges.2 ⟨hc, t, mem_sdiff.2 ⟨ht, fun htA => hnot₂ e h
        (mem_edges.2 ⟨hc, t, htA, het⟩)⟩, het⟩
    · obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (hs₂.symm.mem_edges_left h)
      refine mem_edges.2 ⟨hc, t, mem_sdiff.2
        ⟨?_, fun htA => disjoint_left.1 hs₂.disjoint htA ht⟩, het⟩
      have htT : t ∈ T := hs₂.union_eq ▸ mem_union_right _ ht
      exact (mem_union.1 (hs₁.union_eq.symm ▸ htT)).resolve_left fun h1 =>
        hnot₁ e h (mem_edges.2 ⟨hc, t, h1, het⟩)
  have hQsurf : IsSurface Q := by
    refine ⟨fun t ht => hF.card_eq t (hB₁T (hQB₁ ht)),
      fun e he => (card_le_card (filter_subset_filter _ hQB₁)).trans
        (hs₁.surface_right.degree_le e (edges_mono hQB₁ he)), ?_⟩
    intro v s hs hvs t ht hvt
    have lift : ∀ {P : Finset (Finset α)}, (∀ u ∈ P, v ∈ u → u ∈ Q) →
        Relation.ReflTransGen (Adj P (v ∈ ·)) s t →
        Relation.ReflTransGen (Adj Q (v ∈ ·)) s t := fun {P} hP h =>
      Relation.ReflTransGen.mono (fun a b ⟨ha, hb, e, he, hve, hea, heb⟩ =>
        ⟨hP a ha (hea hve), hP b hb (heb hve), e,
          mem_edges.2 ⟨(mem_edges.1 he).1, a, hP a ha (hea hve), hea⟩, hve, hea, heb⟩) _ _ h
    by_cases hv2 : v ∈ vertices A₂
    · refine lift (fun u hu hvu => mem_sdiff.2 ⟨?_, fun h => disjoint_left.1 hs₂.disjoint h hu⟩)
        (hs₂.surface_right.star_connected v s (hQB₂ hs) hvs t (hQB₂ ht) hvt)
      exact (mem_union.1 (hs₁.union_eq.symm ▸
        (show u ∈ T by rw [← hs₂.union_eq]; exact mem_union_right _ hu))).resolve_left
        fun h => disjoint_left.1 hV12 (mem_vertices.2 ⟨u, h, hvu⟩) hv2
    · exact lift (fun u hu hvu =>
          mem_sdiff.2 ⟨hu, fun h => hv2 (mem_vertices.2 ⟨u, h, hvu⟩)⟩)
        (hs₁.surface_right.star_connected v s (hQB₁ hs) hvs t (hQB₁ ht) hvt)
  have hEQA : edges Q ∩ edges A₂ = c' := by
    ext e
    refine ⟨fun he => hs₂.edges_inter ▸ mem_inter.2
      ⟨(mem_inter.1 he).2, edges_mono hQB₂ (mem_inter.1 he).1⟩,
      fun he => mem_inter.2 ⟨hQc e (mem_union_right _ he), hs₂.mem_edges_left he⟩⟩
  have hVQA : vertices Q ∩ vertices A₂ = vertices c' := by
    ext v
    refine ⟨fun hv => hs₂.vertices_inter ▸ mem_inter.2
      ⟨(mem_inter.1 hv).2, vertices_mono hQB₂ (mem_inter.1 hv).1⟩, fun hv => ?_⟩
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact mem_inter.2 ⟨edge_subset_vertices (hQc e (mem_union_right _ he)) hve,
      edge_subset_vertices (hs₂.mem_edges_left he) hve⟩
  have hbQ : boundary Q = boundary T ∪ (c ∪ c') := by
    ext e
    constructor
    · intro he
      obtain ⟨heQ, h1⟩ := mem_boundary.1 he
      by_cases h2 : e ∈ edges A₂
      · exact mem_union_right _ (mem_union_right _ (hEQA ▸ mem_inter.2 ⟨heQ, h2⟩))
      · have hd := degree_union hQA e
        rw [hQU, degree_eq_zero (mem_edges.1 heQ).1 h2, h1] at hd
        have : e ∈ boundary B₁ := mem_boundary.2 ⟨edges_mono hQB₁ heQ, hd⟩
        rw [hbB₁, mem_union] at this
        exact mem_union.2 (this.imp id (mem_union_left _))
    · intro he
      rw [mem_union, mem_union, ← or_assoc] at he
      rcases he with he | he
      · have heB : e ∈ boundary B₁ := hbB₁.symm ▸ mem_union.2 he
        obtain ⟨heB, h1⟩ := mem_boundary.1 heB
        have h2 : e ∉ edges A₂ := by
          rcases he with he | he
          · intro h
            have hb : e ∈ boundary A₂ := mem_boundary.2 ⟨h, le_antisymm
              ((card_le_card (filter_subset_filter _ hA₂T)).trans (mem_boundary.1 he).2.le)
              (one_le_degree h)⟩
            exact hF.partners_interior e (hD.subset_partners (mem_union_right _ (hb₂ ▸ hb))) he
          · exact hnot₂ e he
        have hd := degree_union hQA e
        rw [hQU, degree_eq_zero (mem_edges.1 heB).1 h2, h1] at hd
        obtain ⟨t, ht⟩ := card_pos.1 (show 0 < degree Q e by omega)
        exact mem_boundary.2 ⟨mem_edges.2 ⟨(mem_edges.1 heB).1, t, (mem_filter.1 ht).1,
          (mem_filter.1 ht).2⟩, by omega⟩
      · refine mem_boundary.2 ⟨hQc e (mem_union_right _ he), le_antisymm ?_
          (one_le_degree (hQc e (mem_union_right _ he)))⟩
        exact (card_le_card (filter_subset_filter _ hQB₂)).trans (hs₂.symm.degree_le_one he)
  have hQconn : IsConnected Q := by
    obtain ⟨e₀, he₀⟩ := hD.curve.nonempty
    obtain ⟨-, q₀, hq₀, heq₀⟩ := mem_edges.1 (hQc e₀ (mem_union_left _ he₀))
    let Reach := fun x y => Relation.ReflTransGen (Adj Q fun _ => True) x y
    have near : ∀ {c : Finset (Finset α)}, IsCurve T c → c ⊆ edges Q →
        ∀ e ∈ c, ∀ f ∈ c, ∀ s ∈ Q, e ⊆ s → ∀ t ∈ Q, f ⊆ t → Reach s t := by
      intro c hc hcQ e he f hf
      have step : ∀ e f : Finset α, (e ∩ f).Nonempty → ∀ s ∈ Q, e ⊆ s → ∀ t ∈ Q, f ⊆ t →
          Reach s t := fun e f ⟨v, hv⟩ s hs hes t ht hft =>
        Relation.ReflTransGen.mono (fun _ _ ⟨h1, h2, e, he, _, h⟩ =>
          ⟨h1, h2, e, he, trivial, h⟩) _ _
          (hQsurf.star_connected v s hs (hes (mem_inter.1 hv).1) t ht (hft (mem_inter.1 hv).2))
      induction hc.connected e he f hf with
      | refl =>
        intro s hs hes t ht het
        obtain ⟨v, hv⟩ := card_pos.1
          (show 0 < e.card by rw [(mem_edges.1 (hcQ he)).1]; norm_num)
        exact step e e ⟨v, mem_inter.2 ⟨hv, hv⟩⟩ s hs hes t ht het
      | @tail x y _ hxy ih =>
        intro s hs hes t ht hyt
        obtain ⟨-, u, hu, hxu⟩ := mem_edges.1 (hcQ hxy.1)
        exact (ih hxy.1 s hs hes u hu hxu).trans (step x y hxy.2.2 u hu hxu t ht hyt)
    refine ⟨⟨q₀, hq₀⟩, fun s hs t ht => ?_⟩
    have key : ∀ u, Relation.ReflTransGen (Adj T fun _ => True) s u →
        (u ∈ Q → Reach s u) ∧
        (u ∈ A₁ → ∀ e ∈ c, ∀ q ∈ Q, e ⊆ q → Reach s q) ∧
        (u ∈ A₂ → ∀ e ∈ c', ∀ q ∈ Q, e ⊆ q → Reach s q) := by
      intro u hu
      induction hu with
      | refl => exact ⟨fun _ => .refl,
          fun h => absurd (hQB₁ hs) (disjoint_left.1 hs₁.disjoint h),
          fun h => absurd h (mem_sdiff.1 hs).2⟩
      | @tail a b _ hab ih =>
        obtain ⟨ha, hb, e, he, -, hea, heb⟩ := hab
        have hcard := (mem_edges.1 he).1
        have inE : ∀ {P : Finset (Finset α)} {x : Finset α}, x ∈ P → e ⊆ x → e ∈ edges P :=
          fun hx hex => mem_edges.2 ⟨hcard, _, hx, hex⟩
        refine ⟨fun hbQ => ?_, fun hb1 f hf q hq hfq => ?_, fun hb2 f hf q hq hfq => ?_⟩
        · rcases hall a ha with h | h | h
          · exact (ih.1 h).tail ⟨h, hbQ, e, inE h hea, trivial, hea, heb⟩
          · have hec : e ∈ c :=
              hs₁.edges_inter ▸ mem_inter.2 ⟨inE h hea, inE (hQB₁ hbQ) heb⟩
            exact ih.2.1 h e hec b hbQ heb
          · have hec : e ∈ c' := hEQA ▸ mem_inter.2 ⟨inE hbQ heb, inE h hea⟩
            exact ih.2.2 h e hec b hbQ heb
        · rcases hall a ha with h | h | h
          · have hec : e ∈ c := hs₁.edges_inter ▸ mem_inter.2 ⟨inE hb1 heb, inE (hQB₁ h) hea⟩
            exact (ih.1 h).trans (near hD.curve (fun e he => hQc e (mem_union_left _ he))
              e hec f hf a h hea q hq hfq)
          · exact ih.2.1 h f hf q hq hfq
          · obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by omega)
            exact absurd (mem_vertices.2 ⟨a, h, hea hv⟩)
              (disjoint_left.1 hV12 (mem_vertices.2 ⟨b, hb1, heb hv⟩))
        · rcases hall a ha with h | h | h
          · have hec : e ∈ c' := hEQA ▸ mem_inter.2 ⟨inE h hea, inE hb2 heb⟩
            exact (ih.1 h).trans (near hD.curve' (fun e he => hQc e (mem_union_right _ he))
              e hec f hf a h hea q hq hfq)
          · obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by omega)
            exact absurd (mem_vertices.2 ⟨b, hb2, heb hv⟩)
              (disjoint_left.1 hV12 (mem_vertices.2 ⟨a, h, hea hv⟩))
          · exact ih.2.2 h f hf q hq hfq
    exact (key t (hF.connected.2 s (hB₁T (hQB₁ hs)) t (hB₁T (hQB₁ ht)))).1 ht
  have hA : IsSurface (A₁ ∪ A₂) ∧ boundary (A₁ ∪ A₂) = c ∪ c' ∧ eulerChar (A₁ ∪ A₂) = 2 := by
    have hd : Disjoint A₁ A₂ :=
      disjoint_left.2 fun t h1 h2 => disjoint_left.1 hs₁.disjoint h1 (hA₂B₁ h2)
    have hv0 : vertices A₁ ∩ vertices A₂ = ∅ := disjoint_iff_inter_eq_empty.1 hV12
    have he0 : edges A₁ ∩ edges A₂ = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨v, hv⟩ := card_pos.1
        (show 0 < e.card by rw [(mem_edges.1 (mem_inter.1 he).1).1]; norm_num)
      exact disjoint_left.1 hV12 (edge_subset_vertices (mem_inter.1 he).1 hv)
        (edge_subset_vertices (mem_inter.1 he).2 hv)
    obtain ⟨hs, hb⟩ := hA₁.toIsSurface.union hA₂.toIsSurface hd (by simp [he0]) (by simp [he0])
      (by simp [hv0])
    have hχ := eulerChar_union hd
    rw [hv0, he0, hA₁.eulerChar_eq, hA₂.eulerChar_eq] at hχ
    refine ⟨hs, by rw [hb, he0, sdiff_empty, hb₁, hb₂], by simp at hχ; omega⟩
  have hM : IsMove σ T (c ∪ c') Q (A₁ ∪ A₂) :=
    { subset_partners := hD.subset_partners
      image_mem := hD.image_mem
      closed := hD.closed
      left_subset := hQB₁.trans hB₁T
      right_subset := union_subset hA₁T hA₂T
      disjoint := disjoint_union_right.2
        ⟨disjoint_left.2 fun t h h1 => disjoint_left.1 hs₁.disjoint h1 (hQB₁ h), hQA⟩
      vertices_inter := fun v hv => by
        rw [mem_inter, vertices_union, mem_union] at hv
        rw [vertices_union, mem_union]
        exact hv.2.imp
          (fun h => hs₁.vertices_inter ▸ mem_inter.2 ⟨h, vertices_mono hQB₁ hv.1⟩)
          (fun h => hVQA ▸ mem_inter.2 ⟨hv.1, h⟩)
      edges_inter := fun e he => by
        rw [mem_inter, edges_union, mem_union] at he
        exact mem_union.2 (he.2.imp
          (fun h => hs₁.edges_inter ▸ mem_inter.2 ⟨h, edges_mono hQB₁ he.1⟩)
          (fun h => hEQA ▸ mem_inter.2 ⟨he.1, h⟩))
      vertices_out := fun _ _ _ t ht _ =>
        (hall t ht).elim (fun h => mem_union_left _ h) fun h => mem_union_right _ (mem_union.2 h)
      degree_left := fun e he => ((mem_boundary.1 (hbQ.symm ▸ mem_union_right _ he)).2).le
      degree_right := fun e he => ((mem_boundary.1 (hA.2.1.symm ▸ he)).2).le
      full_left := fun e he _ _ _ => hQc e he
      full_right := fun e he _ _ _ => boundary_subset_edges (hA.2.1.symm ▸ he) }
  have hσZ : (c ∪ c').image (Finset.image σ) = c ∪ c' := by
    refine subset_antisymm (fun e he => ?_) fun e he => ?_
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      exact hD.image_mem f hf
    · exact mem_image.2 ⟨_, hD.image_mem e he,
        by rw [image_image, hF.involutive.comp_self, image_id]⟩
  have hχQ : eulerChar Q = -1 := by
    have h := eulerChar_union hQA
    rw [hQU, hVQA, hEQA, hχ₁, hA₂.eulerChar_eq] at h
    have hsum := sum_card_at (F := c') fun e he => hec e (mem_union_right _ he)
    rw [sum_congr rfl fun v hv => (hD.curve'.card_at v hv).trans
      (if_neg (disjoint_left.1 (hD.disjoint_boundary_iff.2 hdis) hv)), sum_const,
      smul_eq_mul] at hsum
    omega
  refine improves_of_circle_move hC hF₀ hF hD hcC hdis hM hQsurf hA.1
    (by rw [hbQ, hσZ]) hA.2.1 subset_rfl ?_ (by rw [hχQ, hA.2.2]; norm_num) hl
  have hinj : ∀ P : Finset (Finset α), Set.InjOn (swapAt σ (c ∪ c')) (vertices P) :=
    fun P => (hM.swapAt_injective hF).injOn
  have shared : ∀ {P : Finset (Finset α)} {e : Finset α}, e ∈ c ∪ c' → e.image σ ∈ edges P →
      e ∈ edges (P.image (Finset.image (swapAt σ (c ∪ c')))) := fun {P e} he h => by
    rw [edges_image (hinj P)]
    exact mem_image.2 ⟨_, h, by rw [IsMove.image_swapAt_of_mem (hD.image_mem e he), image_image,
      hF.involutive.comp_self, image_id]⟩
  rw [reglue, image_union, ← union_assoc]
  obtain ⟨e, he⟩ := hD.curve.nonempty
  have heσ : e.image σ ∈ c' := hD.image_eq ▸ mem_image_of_mem _ he
  refine (hQconn.union (hA₁.connected.image (hinj A₁)) ⟨e.image σ, mem_inter.2
    ⟨hQc _ (mem_union_right _ heσ), shared (mem_union_right _ heσ) ?_⟩⟩).union
    (hA₂.connected.image (hinj A₂)) ⟨e, mem_inter.2 ⟨edges_mono subset_union_left
      (hQc e (mem_union_left _ he)), shared (mem_union_left _ he) (hs₂.mem_edges_left heσ)⟩⟩
  rw [image_image, hF.involutive.comp_self, image_id]
  exact hs₁.mem_edges_left he

/-- A closed double curve where sheets cross can be removed. -/
theorem improves_circle (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) {c c' : Finset (Finset α)} (hD : IsDoubleCurve σ T c c')
    (hcC : c ∪ c' ⊆ C) (hdis : Disjoint (vertices c) (vertices (boundary T)))
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  rcases hD.eq_or_disjoint with rfl | hcc
  · exact improves_self hC hF₀ hF hD hcC hdis hl
  have hdis' := hD.disjoint_boundary_iff.2 hdis
  obtain ⟨A₁, B₁, hs₁, hA₁, hbA₁, hbB₁, hχ₁, -⟩ :=
    hF.toIsDisc.exists_split_circle hD.curve hdis
  obtain ⟨A₂, B₂, hs₂, hA₂, hbA₂, hbB₂, hχ₂, -⟩ :=
    hF.toIsDisc.exists_split_circle hD.curve' hdis'
  have hmem : ∀ {c}, IsCurve T c → c ⊆ edges T := fun h e he => (mem_sdiff.1 (h.subset he)).1
  have hDsymm : IsDoubleCurve σ T c' c :=
    { curve := hD.curve'
      curve' := hD.curve
      image_eq := by
        rw [← hD.image_eq, image_image]
        conv_rhs => rw [← image_id (s := c)]
        exact image_congr fun e _ => by
          simp [Function.comp, image_image, hF.involutive.comp_self]
      eq_or_disjoint := .inr hcc.symm
      subset_partners := by rw [union_comm]; exact hD.subset_partners
      closed := by rw [union_comm]; exact hD.closed
      image_mem := by rw [union_comm]; exact hD.image_mem
      disjoint_boundary_iff := hD.disjoint_boundary_iff.symm }
  have houter : ∀ {c A B : Finset (Finset α)}, IsSplit T c A B → boundary A = c →
      (∀ e ∈ c, e ∉ boundary T) → Disjoint (boundary T) (edges A) := fun {c A B} h hbA hc =>
    disjoint_left.2 fun e he heA => hc e (hbA ▸ mem_boundary.2 ⟨heA, le_antisymm
      ((card_le_card (filter_subset_filter _ (by rw [← h.union_eq]; exact subset_union_left))).trans
        (mem_boundary.1 he).2.le) (one_le_degree heA)⟩) he
  have hint : ∀ e ∈ c ∪ c', e ∉ boundary T := fun e he =>
    hF.partners_interior e (hD.subset_partners he)
  rcases hs₁.edges_subset_or (hmem hD.curve') hD.curve'.connected hcc.symm with
    ⟨-, h1⟩ | ⟨-, h1⟩
  · have ho' := houter hs₂ hbA₂ fun e he => hint e (mem_union_right _ he)
    exact improves_nested hC hF₀ hF hD hcC hdis hcc hs₁ hs₂ hA₂ hbA₂ hbB₁ hχ₁ ho' h1 hl
  · rcases hs₂.edges_subset_or (hmem hD.curve) hD.curve.connected hcc with ⟨-, h2⟩ | ⟨-, h2⟩
    · have ho' := houter hs₁ hbA₁ fun e he => hint e (mem_union_left _ he)
      exact improves_nested hC hF₀ hF hDsymm (by rw [union_comm]; exact hcC) hdis' hcc.symm
        hs₂ hs₁ hA₁ hbA₁ hbB₂ hχ₂ ho' h2 hl
    · exact improves_side_by_side hC hF₀ hF hD hcC hdis hs₁ hs₂ hA₁ hA₂ hbA₁ hbA₂ hbB₁ hχ₁
        h1 h2 hl

end Canon.TriangleSurface
