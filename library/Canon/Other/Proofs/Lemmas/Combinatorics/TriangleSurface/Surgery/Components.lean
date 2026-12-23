import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Move
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim

/-!
# The double curve through a crossing edge

The component of the crossing edges through one of them is a properly embedded curve, and so is
its partner. Facts about the sides of a curve which the moves use.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {g : α → γ} {σ : α → α}
  {T₀ T C Z A B : Finset (Finset α)}

omit [DecidableEq γ] in
/-- Summing over the vertices the number of edges of a family at each gives twice their number. -/
theorem sum_card_at {F : Finset (Finset α)} (h : ∀ e ∈ F, e.card = 2) :
    ∑ v ∈ vertices F, (F.filter (v ∈ ·)).card = 2 * F.card := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  rw [sum_boole, ← h e he]
  have : (vertices F).filter (· ∈ e) = e := by
    ext w
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
  simp [this]

omit [DecidableEq γ] in
/-- A set moved into itself by an involution without fixed points has even cardinality. -/
theorem even_card_of_involution {ι : Type*} {s : Finset ι} (f : ι → ι)
    (hf : ∀ a ∈ s, f a ∈ s) (hne : ∀ a ∈ s, f a ≠ a) (hff : ∀ a ∈ s, f (f a) = a) :
    Even s.card := by
  have h : ∑ _a ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => f a) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun a ha _ => hne a ha) (fun a ha => hf a ha) (fun a ha => hff a ha)
  rw [sum_const, nsmul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

/-- The component of an edge among the edges `C`. -/
noncomputable def componentAt (C : Finset (Finset α)) (e : Finset α) : Finset (Finset α) := by
  classical
  exact C.filter
    (Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ (a ∩ b).Nonempty) e)

omit [DecidableEq γ] in
/-- Membership in a component. -/
theorem mem_componentAt {e f : Finset α} : f ∈ componentAt C e ↔
    f ∈ C ∧ Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ (a ∩ b).Nonempty) e f := by
  classical
  rw [componentAt, mem_filter]

/-- A double curve where sheets cross, with its partner. -/
structure IsDoubleCurve (σ : α → α) (T c c' : Finset (Finset α)) : Prop where
  curve : IsCurve T c
  curve' : IsCurve T c'
  image_eq : c.image (Finset.image σ) = c'
  eq_or_disjoint : c = c' ∨ Disjoint (vertices c) (vertices c')
  subset_partners : c ∪ c' ⊆ partners σ T
  closed : ∀ e ∈ c ∪ c', ∀ f ∈ partners σ T, (e ∩ f).Nonempty → f ∈ c ∪ c'
  image_mem : ∀ e ∈ c ∪ c', e.image σ ∈ c ∪ c'
  disjoint_boundary_iff :
    Disjoint (vertices c') (vertices (boundary T)) ↔ Disjoint (vertices c) (vertices (boundary T))

/-- A component of the crossing edges is a curve. -/
theorem IsCrossingSet.isCurve_componentAt (hC : IsCrossingSet g σ T₀ T C) (hF : IsFolded T g σ)
    {e : Finset α} (he : e ∈ C) : IsCurve T (componentAt C e) := by
  classical
  set c := componentAt C e
  have hsub : c ⊆ partners σ T := fun f hf => hC.subset (mem_componentAt.1 hf).1
  refine ⟨fun f hf => mem_sdiff.2 ⟨(mem_filter.1 (hsub hf)).1, hF.partners_interior f (hsub hf)⟩,
    ⟨e, mem_componentAt.2 ⟨he, .refl⟩⟩, ?_, fun v hv => ?_⟩
  · have key : ∀ f, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ (a ∩ b).Nonempty) e f →
        Relation.ReflTransGen (fun a b => a ∈ c ∧ b ∈ c ∧ (a ∩ b).Nonempty) e f ∧
        Relation.ReflTransGen (fun a b => a ∈ c ∧ b ∈ c ∧ (a ∩ b).Nonempty) f e := by
      intro f hf
      induction hf with
      | refl => exact ⟨.refl, .refl⟩
      | @tail a b hea hab ih =>
        have ha : a ∈ c := mem_componentAt.2 ⟨hab.1, hea⟩
        have hb : b ∈ c := mem_componentAt.2 ⟨hab.2.1, hea.tail hab⟩
        exact ⟨ih.1.tail ⟨ha, hb, hab.2.2⟩, ih.2.head ⟨hb, ha, inter_comm a b ▸ hab.2.2⟩⟩
    exact fun a ha b hb =>
      (key a (mem_componentAt.1 ha).2).2.trans (key b (mem_componentAt.1 hb).2).1
  · obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
    have heq : c.filter (v ∈ ·) = (partners σ T).filter (v ∈ ·) := by
      ext x
      simp only [mem_filter]
      refine ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      obtain ⟨hfC, hef⟩ := mem_componentAt.1 hf
      have hne : (f ∩ x).Nonempty := ⟨v, mem_inter.2 ⟨hvf, h.2⟩⟩
      have hx := hC.closed f hfC x h.1 hne
      exact mem_componentAt.2 ⟨hx, hef.tail ⟨hfC, hx, hne⟩⟩
    rw [heq, hF.card_at v (vertices_mono hsub hv)]

/-- Through every crossing edge runs a double curve where the sheets cross. -/
theorem IsCrossingSet.exists_isDoubleCurve (hC : IsCrossingSet g σ T₀ T C) (hF : IsFolded T g σ)
    {e : Finset α} (he : e ∈ C) : ∃ c c', IsDoubleCurve σ T c c' ∧ c ∪ c' ⊆ C ∧ e ∈ c := by
  classical
  have hσσ : ∀ s : Finset α, (s.image σ).image σ = s := fun s => by
    rw [image_image, hF.involutive.comp_self, image_id]
  have hsymm : ∀ {a b : Finset α}, b ∈ componentAt C a → a ∈ C → a ∈ componentAt C b := by
    intro a b h ha
    refine mem_componentAt.2 ⟨ha, ?_⟩
    have h' := (mem_componentAt.1 h).2
    clear h
    induction h' with
    | refl => exact .refl
    | @tail x y _ hxy ih => exact ih.head ⟨hxy.2.1, hxy.1, inter_comm x y ▸ hxy.2.2⟩
  have htrans : ∀ {a b x : Finset α}, b ∈ componentAt C a → x ∈ componentAt C b →
      x ∈ componentAt C a := fun h h' => mem_componentAt.2
    ⟨(mem_componentAt.1 h').1, (mem_componentAt.1 h).2.trans (mem_componentAt.1 h').2⟩
  have hmap : ∀ {a b : Finset α}, b ∈ componentAt C a →
      b.image σ ∈ componentAt C (a.image σ) := by
    intro a b h
    refine mem_componentAt.2 ⟨hC.image_mem b (mem_componentAt.1 h).1, ?_⟩
    refine Relation.ReflTransGen.lift (Finset.image σ) ?_ _ _ (mem_componentAt.1 h).2
    rintro x y ⟨hx, hy, v, hv⟩
    exact ⟨hC.image_mem x hx, hC.image_mem y hy, σ v, mem_inter.2
      ⟨mem_image_of_mem σ (mem_inter.1 hv).1, mem_image_of_mem σ (mem_inter.1 hv).2⟩⟩
  set c := componentAt C e
  set c' := componentAt C (e.image σ)
  have himg : c.image (Finset.image σ) = c' := by
    ext x
    rw [mem_image]
    refine ⟨fun ⟨y, hy, h⟩ => h ▸ hmap hy, fun hx => ⟨x.image σ, ?_, hσσ x⟩⟩
    simpa [c, hσσ] using hmap hx
  have hcC : c ∪ c' ⊆ C := fun f hf =>
    (mem_union.1 hf).elim (fun h => (mem_componentAt.1 h).1) (fun h => (mem_componentAt.1 h).1)
  have hcl : ∀ a, ∀ x ∈ componentAt C a, ∀ y ∈ partners σ T, (x ∩ y).Nonempty →
      y ∈ componentAt C a := fun a x hx y hy hne =>
    have hyC := hC.closed x (mem_componentAt.1 hx).1 y hy hne
    mem_componentAt.2 ⟨hyC, (mem_componentAt.1 hx).2.tail ⟨(mem_componentAt.1 hx).1, hyC, hne⟩⟩
  refine ⟨c, c', ⟨hC.isCurve_componentAt hF he, hC.isCurve_componentAt hF (hC.image_mem e he),
    himg, ?_, hcC.trans hC.subset, ?_, ?_, ?_⟩, hcC, mem_componentAt.2 ⟨he, .refl⟩⟩
  · by_cases h : Disjoint (vertices c) (vertices c')
    · exact .inr h
    · obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 h
      obtain ⟨x, hx, hvx⟩ := mem_vertices.1 hv
      obtain ⟨y, hy, hvy⟩ := mem_vertices.1 hv'
      have hy' : y ∈ c :=
        hcl e x hx y (hC.subset (hcC (mem_union_right _ hy))) ⟨v, mem_inter.2 ⟨hvx, hvy⟩⟩
      have he' : e.image σ ∈ c := htrans hy' (hsymm hy (hC.image_mem e he))
      left
      ext z
      exact ⟨fun hz => htrans (hsymm he' he) hz, fun hz => htrans he' hz⟩
  · intro x hx y hy hne
    rw [mem_union] at hx ⊢
    exact hx.imp (hcl e x · y hy hne) (hcl _ x · y hy hne)
  · intro x hx
    rw [← himg] at hx ⊢
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [hσσ]
      exact mem_union_left _ hy
  · rw [← himg, vertices_image, disjoint_left, disjoint_left]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun v hv => not_congr (hF.mem_boundary_iff ?_)
    exact vertices_mono (fun f hf => hC.subset (mem_componentAt.1 hf).1) hv

omit [DecidableEq γ] in
/-- An edge of a split lies in at most one triangle of each side. -/
theorem IsSplit.degree_le_one (h : IsSplit T Z A B) {e : Finset α} (he : e ∈ Z) :
    degree A e ≤ 1 :=
  ((mem_boundary.1 (h.boundary_left.symm ▸ mem_union_right _ he)).2).le

omit [DecidableEq γ] in
/-- An edge of the split is an edge of each side. -/
theorem IsSplit.mem_edges_left (h : IsSplit T Z A B) {e : Finset α} (he : e ∈ Z) :
    e ∈ edges A :=
  (mem_inter.1 (h.edges_inter.symm ▸ he : e ∈ edges A ∩ edges B)).1

omit [DecidableEq γ] in
/-- Away from the cut a vertex sees one side. -/
theorem IsSplit.mem_left_of_mem (h : IsSplit T Z A B) {v : α} (hv : v ∈ vertices A)
    (hZ : v ∉ vertices Z) {t : Finset α} (ht : t ∈ T) (hvt : v ∈ t) : t ∈ A :=
  (mem_union.1 (h.union_eq.symm ▸ ht : t ∈ A ∪ B)).resolve_right fun htB =>
    hZ (h.vertices_inter ▸ mem_inter.2 ⟨hv, mem_vertices.2 ⟨t, htB, hvt⟩⟩)

omit [DecidableEq γ] in
/-- A connected family of edges apart from the cut lies on one side. -/
theorem IsSplit.edges_subset_or (h : IsSplit T Z A B) {F : Finset (Finset α)}
    (hF : F ⊆ edges T)
    (hconn : ∀ e ∈ F, ∀ f ∈ F,
      Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ (a ∩ b).Nonempty) e f)
    (hdis : Disjoint (vertices F) (vertices Z)) :
    F ⊆ edges A ∧ Disjoint (vertices F) (vertices B) ∨
      F ⊆ edges B ∧ Disjoint (vertices F) (vertices A) := by
  have hside : ∀ e ∈ F, e ∈ edges A ∨ e ∈ edges B := fun e he => by
    have := hF he
    rw [← h.union_eq, edges_union, mem_union] at this
    exact this
  have hone : ∀ v ∈ vertices F, v ∈ vertices A → v ∉ vertices B := fun v hv hA hB =>
    disjoint_left.1 hdis hv (h.vertices_inter ▸ mem_inter.2 ⟨hA, hB⟩)
  have key : ∀ {A B : Finset (Finset α)}, (∀ e ∈ F, e ∈ edges A ∨ e ∈ edges B) →
      (∀ v ∈ vertices F, v ∈ vertices A → v ∉ vertices B) → ∀ e ∈ F, e ∈ edges A →
      F ⊆ edges A ∧ Disjoint (vertices F) (vertices B) := by
    intro A B hside hone e he heA
    have hall : ∀ f, Relation.ReflTransGen
        (fun a b => a ∈ F ∧ b ∈ F ∧ (a ∩ b).Nonempty) e f → f ∈ edges A := by
      intro f hf
      induction hf with
      | refl => exact heA
      | @tail a b _ hab ih =>
        obtain ⟨v, hv⟩ := hab.2.2
        refine (hside b hab.2.1).resolve_right fun hB => ?_
        exact hone v (mem_vertices.2 ⟨b, hab.2.1, (mem_inter.1 hv).2⟩)
          (edge_subset_vertices ih (mem_inter.1 hv).1) (edge_subset_vertices hB (mem_inter.1 hv).2)
    refine ⟨fun f hf => hall f (hconn e he f hf), disjoint_left.2 fun v hv => ?_⟩
    obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
    exact hone v hv (edge_subset_vertices (hall f (hconn e he f hf)) hvf)
  by_cases hex : ∃ e ∈ F, e ∈ edges A
  · obtain ⟨e, he, heA⟩ := hex
    exact .inl (key hside hone e he heA)
  · push Not at hex
    refine .inr ⟨fun e he => (hside e he).resolve_left (hex e he), disjoint_left.2 fun v hv => ?_⟩
    obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
    exact fun hA => hone v hv hA
      (edge_subset_vertices ((hside f hf).resolve_left (hex f hf)) hvf)

omit [DecidableEq γ] in
/-- Connected triangles which do not straddle the cut lie on one side. -/
theorem IsSplit.subset_or (h : IsSplit T Z A B) {S : Finset (Finset α)} (hS : S ⊆ T)
    (hconn : IsConnected S) (hd : ∀ e ∈ Z, degree S e ≤ 1) : S ⊆ A ∨ S ⊆ B := by
  have hside : ∀ t ∈ S, t ∈ A ∨ t ∈ B := fun t ht => mem_union.1 (h.union_eq.symm ▸ hS ht)
  obtain ⟨s, hs⟩ := hconn.1
  have key : ∀ {A B : Finset (Finset α)}, (∀ t ∈ S, t ∈ A ∨ t ∈ B) → edges A ∩ edges B = Z →
      Disjoint A B → s ∈ A → S ⊆ A := by
    intro A B hside hE hdis hsA t ht
    have hst := hconn.2 s hs t ht
    clear ht
    induction hst with
    | refl => exact hsA
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, e, he, -, hea, heb⟩ := hab
      refine (hside b hb).resolve_right fun hbB => ?_
      have heZ : e ∈ Z := hE ▸ mem_inter.2 ⟨mem_edges.2 ⟨(mem_edges.1 he).1, a, ih, hea⟩,
        mem_edges.2 ⟨(mem_edges.1 he).1, b, hbB, heb⟩⟩
      rcases eq_or_ne a b with rfl | hne
      · exact disjoint_left.1 hdis ih hbB
      · have := card_le_card (show ({a, b} : Finset (Finset α)) ⊆ S.filter (e ⊆ ·) by
          simp [insert_subset_iff, ha, hb, hea, heb])
        rw [card_pair hne] at this
        have := hd e heZ
        rw [degree] at this
        omega
  rcases hside s hs with hsA | hsB
  · exact .inl (key hside h.edges_inter h.disjoint hsA)
  · exact .inr (key (fun t ht => (hside t ht).symm) (by rw [inter_comm]; exact h.edges_inter)
      h.disjoint.symm hsB)

omit [DecidableEq γ] in
/-- A boundary vertex of a disc on a side of a cut disc is the end of a boundary edge there. -/
theorem IsSplit.exists_boundary_edge (h : IsSplit T Z A B) (hA : IsDisc A) (hZ : IsCurve T Z)
    {v : α} (hv : v ∈ vertices (boundary T)) (hvA : v ∈ vertices A) :
    ∃ e ∈ edges A ∩ boundary T, v ∈ e := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  by_cases hvZ : v ∈ vertices Z
  · have hvb : v ∈ vertices (boundary A) := by
      rw [h.boundary_left]; exact vertices_mono subset_union_right hvZ
    have h2 := hA.card_boundary_at v
    rw [if_pos hvb, h.boundary_left] at h2
    have h1 := hZ.card_at v hvZ
    rw [if_pos hv] at h1
    by_contra hno
    push Not at hno
    have : ((edges A ∩ boundary T) ∪ Z).filter (v ∈ ·) = Z.filter (v ∈ ·) := by
      rw [filter_union, filter_eq_empty_iff.2 hno, empty_union]
    rw [this] at h2
    omega
  · obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    exact ⟨e, mem_inter.2 ⟨mem_edges.2 ⟨hc, t, h.mem_left_of_mem hvA hvZ ht (het hve), het⟩, he⟩,
      hve⟩

end Canon.TriangleSurface
