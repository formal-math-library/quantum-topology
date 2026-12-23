/-
From germs to open and compact sets for bounded below complexes of flasque sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.CompactShrink
import Canon.Lemmas.MicrolocalSheaf.Sections

/-!
# Acyclicity from germs

For a bounded below complex of flasque sheaves, relative cocycles that are coboundaries near each
point of an open set are coboundaries on the open set; those that are coboundaries near each point
of a compact set of a Hausdorff space are coboundaries near the compact set.

## Main results

* `TopCat.SheafComplex.isRelCoboundary_of_forall_relAcyclicAt`: open sets.
* `TopCat.SheafComplex.exists_isRelCoboundary_of_isCompact`: compact sets.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {n₀ k : ℤ} {U U' W : Opens X}

/-- If, on two open sets inside a set, relative primitives of one cocycle differ by the
differential of a relative section, they can be made to agree after a correction on one side. -/
theorem exists_glued_primitive (hfl : ∀ i, (F.X i).IsFlasque) {W₁ W₂ W₃ : Opens X}
    (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (h₃ : W₁ ⊓ W₂ ≤ W₃) {c : sec F k W}
    {b₁ : sec F (k - 1) W₁} (hb₁ : IsRel U b₁) (hdb₁ : diff F (k - 1) k W₁ b₁ = res F h₁ c)
    {b₂ : sec F (k - 1) W₂} (hb₂ : IsRel U b₂) (hdb₂ : diff F (k - 1) k W₂ b₂ = res F h₂ c)
    {f : sec F (k - 1 - 1) W₃} (hf : IsRel U f)
    (hdf : res F h₃ (diff F (k - 1 - 1) (k - 1) W₃ f) =
      res F inf_le_left b₁ - res F inf_le_right b₂) :
    ∃ b : sec F (k - 1) (W₁ ⊔ W₂), IsRel U b ∧
      diff F (k - 1) k _ b = res F (sup_le h₁ h₂) c ∧
      res F le_sup_left b = b₁ := by
  have := hfl (k - 1 - 1)
  obtain ⟨g, hg, hgf⟩ := (hf.res h₃).exists_extend (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  obtain ⟨b, hbl, hbr⟩ := exists_glue₂ b₁ (b₂ + diff F (k - 1 - 1) (k - 1) W₂ g) (by
    rw [map_add, res_diff _ g, hgf, ← res_diff, hdf]
    abel)
  refine ⟨b, ?_, ?_, hbl⟩
  · refine eq_of_cover₂ (V₁ := W₁ ⊓ U) (V₂ := W₂ ⊓ U) (inf_le_inf_right U le_sup_left)
      (inf_le_inf_right U le_sup_right) (le_of_eq (inf_sup_right W₁ W₂ U)) ?_ ?_
    · rw [map_zero, res_res, ← res_res inf_le_left le_sup_left, hbl]
      exact hb₁
    · rw [map_zero, res_res, ← res_res inf_le_left le_sup_right, hbr]
      exact hb₂.add hg.diff
  · refine eq_of_cover₂ le_sup_left le_sup_right le_rfl ?_ ?_
    · rw [res_diff, hbl, hdb₁, res_res]
    · rw [res_diff, hbr, map_add, diff_diff, add_zero, hdb₂, res_res]

/-- **From germs to an open set.** A relative cocycle of a bounded below complex of flasque
sheaves on an open set, at each point of which the relative complex is acyclic, is a relative
coboundary on it. -/
theorem isRelCoboundary_of_forall_relAcyclicAt (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) :
    ∀ (k : ℤ) (W : Opens X), W ≤ U' → (∀ x ∈ W, RelAcyclicAt F U U' x) →
      ∀ c : sec F k W, IsRelCocycle U c → IsRelCoboundary U c := by
  refine forall_of_lt_of_step n₀ (fun k hk W _ _ c _ => ?_) fun k ih W hWU hW c hc => ?_
  · rw [eq_zero_of_isZero (hb k hk) c]
    exact isRelCoboundary_zero
  let T := {p : Σ W' : Opens X, sec F (k - 1) W' //
    ∃ h : p.1 ≤ W, IsRel U p.2 ∧ diff F (k - 1) k p.1 p.2 = res F h c}
  let r : T → T → Prop := fun p q => ∃ h : p.1.1 ≤ q.1.1, res F h q.1.2 = p.1.2
  have htrans : ∀ {p q s : T}, r p q → r q s → r p s := by
    rintro p q s ⟨h, e⟩ ⟨h', e'⟩
    exact ⟨h.trans h', by rw [← res_res h h', e', e]⟩
  have hub : ∀ C : Set T, IsChain r C → ∃ m, ∀ p ∈ C, r p m := by
    intro C hC
    have hle : ⨆ a : C, a.1.1.1 ≤ W := iSup_le fun a => a.1.2.choose
    have hcomp : ∀ a b : C, res F (inf_le_left : a.1.1.1 ⊓ b.1.1.1 ≤ a.1.1.1) a.1.1.2 =
        res F (inf_le_right : a.1.1.1 ⊓ b.1.1.1 ≤ b.1.1.1) b.1.1.2 := by
      intro a b
      rcases eq_or_ne a.1 b.1 with h | h
      · obtain rfl := Subtype.ext h
        rfl
      rcases hC a.2 b.2 h with ⟨hab, e⟩ | ⟨hba, e⟩
      · rw [← e, res_res]
      · rw [← e, res_res]
    obtain ⟨t, ht⟩ := exists_glue (F := F) (fun a : C => le_iSup (fun a : C => a.1.1.1) a) le_rfl
      (fun a : C => a.1.1.2) hcomp
    refine ⟨⟨⟨⨆ a : C, a.1.1.1, t⟩, hle, ?_, ?_⟩,
      fun p hp => ⟨le_iSup (fun a : C => a.1.1.1) ⟨p, hp⟩, ht ⟨p, hp⟩⟩⟩
    · refine eq_of_cover (Vs := fun a : C => a.1.1.1 ⊓ U)
        (fun a => inf_le_inf_right U (le_iSup (fun a : C => a.1.1.1) a))
        (le_of_eq (iSup_inf_eq _ _)) fun a => ?_
      obtain ⟨_, ha, -⟩ := a.1.2
      rw [res_res, ← res_res inf_le_left (le_iSup (fun a : C => a.1.1.1) a), ht a, map_zero]
      exact ha
    · refine eq_of_cover (fun a : C => le_iSup (fun a : C => a.1.1.1) a) le_rfl fun a => ?_
      obtain ⟨_, -, hd⟩ := a.1.2
      rw [res_diff, ht a, hd, res_res]
  obtain ⟨⟨⟨W₁, b₁⟩, h₁, hb₁, hdb₁⟩, hmax⟩ := exists_maximal_of_chains_bounded hub htrans
  suffices W ≤ W₁ by
    refine ⟨res F this b₁, hb₁.res this, ?_⟩
    rw [← res_diff, hdb₁, res_res, res_self]
  intro x hx
  obtain ⟨W₂, h₂, hxW₂, b₂, hb₂, hdb₂⟩ := (hW x hx).exists_primitive hWU hx hc
  have hW₃ : W₁ ⊓ W₂ ≤ W := inf_le_left.trans h₁
  obtain ⟨f, hf, hdf⟩ := ih (W₁ ⊓ W₂) (hW₃.trans hWU) (fun y hy => hW y (hW₃ hy))
    (res F inf_le_left b₁ - res F inf_le_right b₂) (isRelCocycle_sub (hb₁.res _) (hb₂.res _) (by
      rw [← res_diff, ← res_diff, hdb₁, hdb₂, res_res, res_res]))
  obtain ⟨b, hbU, hdb, hbl⟩ := exists_glued_primitive hfl h₁ h₂ le_rfl hb₁ hdb₁ hb₂ hdb₂ hf
    (by rw [res_self]; exact hdf)
  exact (hmax ⟨⟨W₁ ⊔ W₂, b⟩, sup_le h₁ h₂, hbU, hdb⟩ ⟨le_sup_left, hbl⟩).1 (Or.inr hxW₂)

/-- The union of two compact sets near which a relative cocycle is a relative coboundary is one
more, provided cocycles one degree lower are coboundaries near compact sets in their union. -/
theorem exists_isRelCoboundary_union [T2Space X] (hfl : ∀ i, (F.X i).IsFlasque) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {c : sec F k (W ⊓ U')}
    (ih : ∀ (V : Opens X), K₁ ∩ K₂ ⊆ V → ∀ e : sec F (k - 1) (V ⊓ U'), IsRelCocycle U e →
      ∃ (V' : Opens X) (h : V' ≤ V), K₁ ∩ K₂ ⊆ V' ∧
        IsRelCoboundary U (res F (inf_le_inf_right U' h) e))
    {W₁ W₂ : Opens X} (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (hK₁W : K₁ ⊆ W₁) (hK₂W : K₂ ⊆ W₂)
    (hc₁ : IsRelCoboundary U (res F (inf_le_inf_right U' h₁) c))
    (hc₂ : IsRelCoboundary U (res F (inf_le_inf_right U' h₂) c)) :
    ∃ (W' : Opens X) (h : W' ≤ W), K₁ ∪ K₂ ⊆ W' ∧
      IsRelCoboundary U (res F (inf_le_inf_right U' h) c) := by
  obtain ⟨b₁, hb₁, hdb₁⟩ := hc₁
  obtain ⟨b₂, hb₂, hdb₂⟩ := hc₂
  obtain ⟨W₃, h₃, hKW₃, f, hf, hdf⟩ := ih (W₁ ⊓ W₂)
    (fun x hx => ⟨hK₁W hx.1, hK₂W hx.2⟩)
    (res F (inf_le_inf_right U' inf_le_left) b₁ - res F (inf_le_inf_right U' inf_le_right) b₂)
    (isRelCocycle_sub (hb₁.res _) (hb₂.res _) (by
      rw [← res_diff, ← res_diff, hdb₁, hdb₂, res_res, res_res]))
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hV⟩ :=
    Opens.exists_le_inf_le_of_isCompact hK₁ hK₂ hK₁W hK₂W hKW₃
  obtain ⟨b, hbU, hdb, -⟩ := exists_glued_primitive hfl
    (inf_le_inf_right U' (hV₁.trans h₁) : V₁ ⊓ U' ≤ W ⊓ U')
    (inf_le_inf_right U' (hV₂.trans h₂) : V₂ ⊓ U' ≤ W ⊓ U')
    (le_inf ((inf_le_inf inf_le_left inf_le_left).trans hV) (inf_le_left.trans inf_le_right)
      : V₁ ⊓ U' ⊓ (V₂ ⊓ U') ≤ W₃ ⊓ U')
    (hb₁.res (inf_le_inf_right U' hV₁))
    (by rw [← res_diff, hdb₁, res_res]) (hb₂.res (inf_le_inf_right U' hV₂))
    (by rw [← res_diff, hdb₂, res_res]) hf (by rw [hdf, res_res, map_sub]; simp only [res_res])
  refine ⟨V₁ ⊔ V₂, sup_le (hV₁.trans h₁) (hV₂.trans h₂), ?_, ?_⟩
  · exact Set.union_subset (hKV₁.trans Set.subset_union_left) (hKV₂.trans Set.subset_union_right)
  · have hcoe : (V₁ ⊔ V₂) ⊓ U' ≤ V₁ ⊓ U' ⊔ V₂ ⊓ U' := le_of_eq (inf_sup_right V₁ V₂ U')
    refine ⟨res F hcoe b, hbU.res hcoe, ?_⟩
    rw [← res_diff, hdb, res_res]

/-- **From germs to a compact set.** In a Hausdorff space, a relative cocycle of a bounded below
complex of flasque sheaves near a compact set, at each point of which the relative complex is
acyclic, is a relative coboundary near the compact set. -/
theorem exists_isRelCoboundary_of_isCompact [T2Space X] (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) :
    ∀ (k : ℤ) (K : Set X), IsCompact K → (∀ x ∈ K, RelAcyclicAt F U U' x) →
      ∀ W : Opens X, K ⊆ W → ∀ c : sec F k (W ⊓ U'), IsRelCocycle U c →
        ∃ (W' : Opens X) (h : W' ≤ W), K ⊆ W' ∧
          IsRelCoboundary U (res F (inf_le_inf_right U' h) c) := by
  refine forall_of_lt_of_step n₀ (fun k hk K _ _ W hKW c _ => ⟨W, le_rfl, hKW, ?_⟩)
    fun k ih K hK hKx W hKW c hc => ?_
  · rw [eq_zero_of_isZero (hb k hk) (res F _ c)]
    exact isRelCoboundary_zero
  choose V hV hxV hcV using fun x : K => hKx x x.2 k W (hKW x.2) c hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => (V x : Set X)) (fun x => (V x).isOpen)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨L, hL, hLV, hKL⟩ := hK.finite_compact_cover t _ (fun x _ => (V x).isOpen) ht
  clear ht
  suffices ∀ s ⊆ t, ∃ (W' : Opens X) (h : W' ≤ W), ⋃ x ∈ s, L x ⊆ W' ∧
      IsRelCoboundary U (res F (inf_le_inf_right U' h) c) by
    obtain ⟨W', h, hW', hcW'⟩ := this t subset_rfl
    exact ⟨W', h, hKL.subset.trans hW', hcW'⟩
  intro s hst
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⊥, bot_le, by simp, res F inf_le_left (0 : sec F (k - 1) ⊥), by simp [IsRel], ?_⟩
    exact eq_of_cover (Vs := fun a : Empty => (a.elim : Opens X)) (fun a => a.elim)
      (inf_le_left.trans bot_le) fun a => a.elim
  | insert a s _ ihs =>
    rw [Finset.insert_subset_iff] at hst
    obtain ⟨W₂, h₂, hsW₂, hc₂⟩ := ihs hst.2
    simp only [Finset.set_biUnion_insert]
    have hsK : IsCompact (⋃ x ∈ s, L x) := s.isCompact_biUnion fun i _ => hL i
    refine exists_isRelCoboundary_union hfl (hL a) hsK (fun V' hV' e he => ?_) (hV a) h₂
      (hLV a) hsW₂ (hcV a) hc₂
    exact ih _ ((hL a).inter_right hsK.isClosed)
      (fun x hx => hKx x (hKL.symm.subset (Set.mem_biUnion hst.1 hx.1))) V' hV' e he

/-- On an open set where the complex has exact germs, the sections vanishing on any open set also
have exact germs. -/
theorem relAcyclicAt_of_forall_relAcyclicAt_bot (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) {O : Opens X} (hO : ∀ y ∈ O, RelAcyclicAt F ⊥ ⊤ y)
    (V : Opens X) {x : X} (hx : x ∈ O) : RelAcyclicAt F V ⊤ x := by
  intro k A hxA c hc
  refine ⟨A ⊓ O, inf_le_left, ⟨hxA, hx⟩, ?_⟩
  have hBO : A ⊓ O ⊓ ⊤ ≤ O := inf_le_left.trans inf_le_right
  have hc' : IsRelCocycle ⊥ (res F (inf_le_inf_right ⊤ inf_le_left : A ⊓ O ⊓ ⊤ ≤ A ⊓ ⊤) c) :=
    ⟨(hc.res _).1, (hc.res _).2.mono bot_le⟩
  obtain ⟨b, -, hdb⟩ := isRelCoboundary_of_forall_relAcyclicAt hfl hb k _ le_top
    (fun y hy => hO y (hBO hy)) _ hc'
  have hz : IsRelCocycle ⊥ (res F (inf_le_left : A ⊓ O ⊓ ⊤ ⊓ V ≤ A ⊓ O ⊓ ⊤) b) := by
    refine ⟨fun j => ?_, isRel_bot _⟩
    by_cases hj : k - 1 + 1 = j
    · obtain rfl : k = j := by omega
      rw [← res_diff, hdb, res_res]
      exact hc.2.res_eq_zero _ inf_le_right
    · exact diff_of_ne hj _
  obtain ⟨e, -, hde⟩ := isRelCoboundary_of_forall_relAcyclicAt hfl hb (k - 1) _ le_top
    (fun y (hy : y ∈ A ⊓ O ⊓ ⊤ ⊓ V) => hO y (hBO hy.1)) _ hz
  have := hfl (k - 1 - 1)
  obtain ⟨e', he'⟩ := res_surjective (i := k - 1 - 1) (F := F)
    (inf_le_left : A ⊓ O ⊓ ⊤ ⊓ V ≤ A ⊓ O ⊓ ⊤) e
  refine ⟨b - diff F (k - 1 - 1) (k - 1) _ e', ?_, by rw [map_sub, diff_diff, sub_zero, hdb]⟩
  rw [IsRel, map_sub, res_diff, he', hde, sub_self]

end TopCat.SheafComplex
