import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLeaves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLinks
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Trees

/-!
# The step at a cut level

The indices of the two patterns of a cut level add up to no more than that of the uncut one. The
raw totals do not grow; clean curves are left out, link circles join the new faces in trees, and
pushing past the free chords saves what the trivial curves and the faces without free curves cost.

## Main results

* `Canon.Sutured.IsCutLevel.index_add_index_le`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] {p : Pattern N} {q : Bool → Pattern N}
  {L : Set N}

/-- The step at a cut level: the indices of the two patterns add up to no more than that of the
uncut one. -/
theorem IsCutLevel.index_add_index_le (h : IsCutLevel p q L) :
    (q false).index L + (q true).index L ≤ p.index L := by
  classical
  let F := {g : Bool × Set N // g.2 ∈ (q g.1).faces L}
  let C := {c : Bool × Set N // c.2 ∈ (q c.1).curves L ∧ ¬ p.IsClean L c.2}
  have hFf : {g : Bool × Set N | g.2 ∈ (q g.1).faces L}.Finite :=
    (finite_univ.prod ((h.finite_curves false).2.union (h.finite_curves true).2)).subset fun g hg =>
      ⟨mem_univ _, by cases hb : g.1 <;> simp_all⟩
  have hCf : {c : Bool × Set N | c.2 ∈ (q c.1).curves L ∧ ¬ p.IsClean L c.2}.Finite :=
    (finite_univ.prod ((h.finite_curves false).1.union (h.finite_curves true).1)).subset fun g hg =>
      ⟨mem_univ _, by cases hb : g.1 <;> simp_all⟩
  have : Fintype F := hFf.fintype
  have : Fintype C := hCf.fintype
  have hLf : (linkCircles p q L).Finite := h.sheet_components.subset fun _ hγ => hγ.1
  have hHf : (freeChords p q L).Finite := h.sheet_components.subset fun _ hγ => hγ.1
  have : Fintype (linkCircles p q L) := hLf.fintype
  have : Fintype (freeChords p q L) := hHf.fintype
  have hes : ∀ b, (q b).edge ⊆ (q b).side := fun b => by
    rw [h.edge_eq]
    rintro x (hx | hx)
    exacts [hx.2, by cases b; exacts [hx.1, hx.2]]
  choose face hface hcface using fun c : C => Pattern.exists_face_superset L (hes c.1.1) c.2.1
  let fc : C → F := fun c => ⟨(c.1.1, face c), hface c⟩
  choose cur hcur using fun (γ : sheetCurves q L) (b : Bool) =>
    (h.exists_curve_superset γ.2 b).exists
  let curve : (sheetCurves q L) → Bool → C := fun γ b =>
    ⟨(b, cur γ b), (hcur γ b).1, (hcur γ b).2.2.1⟩
  let e : linkCircles p q L × Bool → C := fun l => curve ⟨l.1.1, l.1.2.1⟩ l.2
  have he2 : ∀ l, (e l).1.2 = l.1.1 := fun l => (hcur _ _).2.2.2 l.1.2.2.1
  have he : Injective e := fun l l' hll => by
    have h1 : (e l).1.1 = (e l').1.1 := by rw [hll]
    have h2 : (e l).1.2 = (e l').1.2 := by rw [hll]
    rw [he2, he2] at h2
    exact Prod.ext (Subtype.ext h2) h1
  let T : Finset C := Finset.univ.filter fun c => (q c.1.1).IsTrivial c.1.2
  have heT : ∀ l, e l ∈ T := fun l => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, he2]
    exact l.1.2.2.2 _
  let adj : F → F → Prop := fun f g => ∃ l, fc (e (l, false)) = f ∧ fc (e (l, true)) = g
  let comp : F → Quot adj := Quot.mk adj
  let O : Finset (Quot adj) := (Finset.univ.image comp).filter fun k =>
    (∀ c, comp (fc c) = k → c ∈ T) ∧ ∀ c ∈ T \ Finset.univ.image e, comp (fc c) ≠ k
  let raw : C → ℕ := fun c => (c.1.2 ∩ (q c.1.1).sutures).ncard
  let k : C → ℕ := fun c => (carriedChords p q L c.1.1 c.1.2).ncard
  let y : C → ℕ := fun c => (q c.1.1).minCrossing c.1.2
  let side : freeChords p q L × Bool → C := fun γ => curve ⟨γ.1.1, γ.1.2.1⟩ γ.2
  have hside : ∀ γ (c : C), γ.1 ⊆ c.1.2 → side (γ, c.1.1) = c := fun γ c hsub => by
    refine Subtype.ext (Prod.ext rfl ?_)
    refine (h.exists_curve_superset γ.2.1 c.1.1).unique (hcur _ _) ⟨c.2.1, hsub, c.2.2,
      fun hd => ?_⟩
    obtain ⟨f, -, -, hup, hlo⟩ := γ.2.2
    exact absurd (hlo ⟨by simp, by simp⟩ : f 1 ∈ seam p q \ _).1.1
      (disjoint_left.1 hd (hup.subset ⟨1, ⟨by simp, by simp⟩, rfl⟩))
  -- each free chord is carried once
  have hksum : ∑ c, k c = Fintype.card (freeChords p q L) := by
    choose car hcar hcar' using fun γ : freeChords p q L => h.existsUnique_carrier γ.2
    have hk : ∀ c, k c = (Finset.univ.filter fun γ => side (γ, car γ) = c).card := fun c => by
      rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
      refine congrArg ncard (ext fun γ => ⟨fun ⟨hγ, hsub, hne⟩ => ⟨⟨γ, hγ⟩, ?_, rfl⟩, ?_⟩)
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        rw [← hcar' ⟨γ, hγ⟩ _ hne]
        exact hside _ c hsub
      · rintro ⟨γ, hγ, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hγ
        subst hγ
        exact ⟨γ.2, (hcur ⟨γ.1, γ.2.1⟩ (car γ)).2.1, hcar γ⟩
    simp only [hk]
    exact (Finset.card_eq_sum_card_fiberwise fun γ _ => Finset.mem_univ _).symm
  have hk2 : ∀ c : C, 2 * k c ≤ raw c := fun c => (h.minCrossing_add_le c.2.1).1
  let x : C → ℕ := fun c => raw c - 2 * k c
  have hx : ∀ c, x c + 2 * k c = raw c := fun c => Nat.sub_add_cancel (hk2 c)
  have hne : ∀ c ∈ T, x c ≠ 1 := fun c _ h1 => by
    obtain ⟨m, hm⟩ := h.even_crossing _ _ c.2.1
    have := hx c
    simp only [raw] at this
    omega
  have hsave : (∑ c, x c) + 2 * Fintype.card (freeChords p q L) ≤ ∑ c, raw c := by
    rw [← hksum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun c _ => hx c)
  have hmin : ∀ c ∉ T, y c ≤ x c := fun c hc => by
    have := (h.minCrossing_add_le c.2.1).2 (fun ht => hc (by simp [T, ht]))
    have := hx c
    simp only [y, k, raw] at *
    omega
  have hleaf : ∀ c ∈ T \ Finset.univ.image e, x c = 0 →
      2 ≤ (Finset.univ.filter fun γ => side γ = c).card := fun c hc hx0 => by
    obtain ⟨hcT, hce⟩ := Finset.mem_sdiff.1 hc
    refine (h.two_le_freeChords c.2.1 (Finset.mem_filter.1 hcT).2 c.2.2 (fun hl => hce ?_)
      (by have := hx c; simp only [raw, k] at *; omega)).trans ?_
    · refine Finset.mem_image.2 ⟨(⟨c.1.2, hl⟩, c.1.1), Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl ?_)⟩
      exact he2 _
    · rw [← ncard_coe_finset]
      refine (ncard_le_ncard (t := (fun γ : freeChords p q L × Bool => (γ.1 : Set N)) ''
        (↑(Finset.univ.filter fun γ => side γ = c) : Set (freeChords p q L × Bool)))
        (fun γ hγ => ⟨(⟨γ, hγ.1⟩, c.1.1), ?_, rfl⟩) ((Finset.finite_toSet _).image _)).trans
          (ncard_image_le (Finset.finite_toSet _))
      simpa using hside ⟨γ, hγ.1⟩ c hγ.2
  have htree : ∀ k, (Finset.univ.filter fun f => comp f = k).card ≤
      (Finset.univ.filter fun l => comp (fc (e (l, true))) = k).card + 1 :=
    fun k => card_filter_quot_le (fun l => fc (e (l, false))) (fun l => fc (e (l, true))) k
  have hfree : ∀ f, comp f ∉ O → (∀ c, comp (fc c) = comp f → c ∈ T) →
      ∃ c ∈ T \ Finset.univ.image e, comp (fc c) = comp f := fun f hf hall => by
    by_contra! hno
    exact hf (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f), hall, hno⟩)
  -- the components without free curves are omitted faces
  have hO : O.card ≤ (p.faces L \ p.kept L).ncard := by
    let A : Quot adj → Set (Bool × Set N) := fun k => Subtype.val '' {f : F | comp f = k}
    have hA : ∀ k ∈ O, ∃ G ∈ p.faces L \ p.kept L, (∃ f₀ : F, comp f₀ = k ∧ f₀.1.2 ⊆ G) ∧
        ∀ g : Bool × Set N, g.2 ∈ (q g.1).faces L → g.2 ⊆ G → g ∈ A k := fun k hk => by
      obtain ⟨hk1, hk2, hk3⟩ := Finset.mem_filter.1 hk
      obtain ⟨f₀, -, hf₀⟩ := Finset.mem_image.1 hk1
      suffices hsuff : ∃ G ∈ p.faces L \ p.kept L, f₀.1.2 ⊆ G ∧
          ∀ g : Bool × Set N, g.2 ∈ (q g.1).faces L → g.2 ⊆ G → g ∈ A k by
        obtain ⟨G, hG, hsub, hall⟩ := hsuff
        exact ⟨G, hG, ⟨f₀, hf₀, hsub⟩, hall⟩
      refine h.omitted_of_links ?_ ?_ ?_ ⟨f₀, hf₀, rfl⟩
      · rintro _ ⟨f, -, rfl⟩
        exact f.2
      · rintro _ ⟨⟨⟨b₀, G₀⟩, hf₀'⟩, hf, rfl⟩ γ hγ hsub G hG hGsub
        have key : ∀ (b : Bool) (g : F), g.1.1 = b → γ ⊆ g.1.2 → fc (e (⟨γ, hγ⟩, b)) = g := by
          intro b g hb hsub
          obtain ⟨x₀, hx₀, hγe⟩ := hγ.1
          have hxγ : x₀ ∈ γ := hγe ▸ mem_connectedComponentIn hx₀
          have hmem : x₀ ∈ face (e (⟨γ, hγ⟩, b)) :=
            hcface (e (⟨γ, hγ⟩, b)) ((he2 (⟨γ, hγ⟩, b)).symm ▸ hxγ)
          refine Subtype.ext (Prod.ext hb.symm ?_)
          exact Pattern.eq_of_mem_faces L (hface _) (hb ▸ g.2) hmem (hsub hxγ)
        refine ⟨⟨(!b₀, G), hG⟩, ?_, rfl⟩
        have hadj : adj (fc (e (⟨γ, hγ⟩, false))) (fc (e (⟨γ, hγ⟩, true))) := ⟨⟨γ, hγ⟩, rfl, rfl⟩
        have heq := Quot.sound hadj
        cases b₀
        · rw [key false ⟨(false, G₀), hf₀'⟩ rfl hsub, key true ⟨(!false, G), hG⟩ rfl hGsub] at heq
          exact heq.symm.trans hf
        · rw [key true ⟨(true, G₀), hf₀'⟩ rfl hsub, key false ⟨(!true, G), hG⟩ rfl hGsub] at heq
          exact heq.trans hf
      · rintro _ ⟨f, hf, rfl⟩ c hc hsub
        by_cases hcl : p.IsClean L c
        · exact Or.inl hcl
        right
        let c' : C := ⟨(f.1.1, c), hc, hcl⟩
        have hfcc : fc c' = f := by
          obtain ⟨z, hz, hze⟩ := hc
          have hzc : z ∈ c := hze ▸ mem_connectedComponentIn hz
          exact Subtype.ext (Prod.ext rfl
            (Pattern.eq_of_mem_faces L (hface c') f.2 (hcface c' hzc) (hsub hzc)))
        have hcT : c' ∈ T := hk2 c' (by rw [hfcc]; exact hf)
        by_contra hl
        refine hk3 c' (Finset.mem_sdiff.2 ⟨hcT, fun hi => ?_⟩) (by rw [hfcc]; exact hf)
        obtain ⟨l, -, hl'⟩ := Finset.mem_image.1 hi
        refine hl ?_
        rw [show c = (e l).1.2 from (congrArg (fun c : C => c.1.2) hl').symm, he2]
        exact l.1.2
    rw [← ncard_coe_finset]
    choose! G hG hG₀ hGall using hA
    refine ncard_le_ncard_of_injOn G hG (fun k hk k' hk' hkk => ?_)
      (h.finite_curves_pattern.2.subset sdiff_subset)
    obtain ⟨f₀, hf₀, hsub⟩ := hG₀ k hk
    obtain ⟨f, hf, hf'⟩ : f₀.1 ∈ A k' := hGall k' hk' _ f₀.2 (hkk ▸ hsub)
    exact hf₀.symm.trans ((congrArg comp (Subtype.ext hf')).symm.trans hf)
  have key :=
    keptIndex_le_of_chords fc comp raw x y T e he heT htree O hfree hne side hleaf hsave hmin
  -- back to the patterns
  have hsigma : ∀ (b : Bool) (S : Set (Set N)) (w : Bool → Set N → ℤ) (X : Finset C),
      (∀ c : C, c.1.1 = b → (c ∈ X ↔ c.1.2 ∈ S)) → (∀ s ∈ S, s ∈ (q b).curves L ∧ ¬ p.IsClean L s) →
      ∑ᶠ s ∈ S, w b s = ∑ c ∈ X.filter (fun c => c.1.1 = b), w c.1.1 c.1.2 :=
        fun b S w X hX hS => by
    have hSf : S.Finite := (h.finite_curves b).1.subset fun s hs => (hS s hs).1
    rw [finsum_mem_eq_finite_toFinset_sum _ hSf]
    symm
    refine Finset.sum_nbij (fun c : C => c.1.2) (fun c hc => ?_) (fun c hc c' hc' hcc => ?_)
      (fun s hs => ?_) (fun c hc => by rw [(Finset.mem_filter.1 hc).2])
    · exact hSf.mem_toFinset.2 ((hX c (Finset.mem_filter.1 hc).2).1 (Finset.mem_filter.1 hc).1)
    · exact Subtype.ext
        (Prod.ext ((Finset.mem_filter.1 hc).2.trans (Finset.mem_filter.1 hc').2.symm) hcc)
    · obtain hs' := hS s (hSf.mem_toFinset.1 hs)
      exact ⟨⟨(b, s), hs'⟩, Finset.mem_filter.2 ⟨(hX _ rfl).2 (hSf.mem_toFinset.1 hs), rfl⟩, rfl⟩
  have hmaps : ∀ X : Finset C, ∀ w : C → ℤ,
      ∑ c ∈ X, w c = ∑ b, ∑ c ∈ X.filter (fun c => c.1.1 = b), w c :=
    fun X w => (Finset.sum_fiberwise X (fun c => c.1.1) w).symm
  have hclean : ∀ b s, s ∈ (q b).essential L → ¬ p.IsClean L s := fun b s hs hcl =>
    hs.2 ((h.clean_curve hcl).2 b hs.1).1
  have hidx : keptIndex fc y T = (q false).index L + (q true).index L := by
    have hkept : ∀ f : F, f ∈ keptPieces fc T ↔ f.1.2 ∈ (q f.1.1).kept L := fun f => by
      simp only [keptPieces, Finset.mem_image, Finset.mem_compl, T, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨hF, s, hs, hsub⟩ => ⟨⟨(f.1.1, s), hs.1, hclean _ _ hs⟩, hs.2, ?_⟩⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨hface c, c.1.2, ⟨c.2.1, hc⟩, hcface c⟩
      · obtain ⟨u, hu, hue⟩ := hs.1
        have hus : u ∈ s := hue ▸ mem_connectedComponentIn hu
        exact Subtype.ext (Prod.ext rfl (Pattern.eq_of_mem_faces L (hface _) f.2
          (hcface ⟨(f.1.1, s), hs.1, hclean _ _ hs⟩ hus) (hsub hus)))
    have hk : ∀ b, ((q b).kept L).ncard =
        ((keptPieces fc T).filter fun f => f.1.1 = b).card := fun b => by
      rw [← ncard_coe_finset]
      symm
      refine ncard_congr (fun f _ => f.1.2) (fun f hf => ?_) (fun f f' hf hf' hff => ?_)
        fun G hG => ?_
      · obtain ⟨hf', rfl⟩ := Finset.mem_filter.1 hf
        exact (hkept f).1 hf'
      · exact Subtype.ext
          (Prod.ext ((Finset.mem_filter.1 hf).2.trans (Finset.mem_filter.1 hf').2.symm) hff)
      · exact ⟨⟨(b, G), hG.1⟩, Finset.mem_filter.2 ⟨(hkept _).2 hG, rfl⟩, rfl⟩
    rw [keptIndex]
    simp only [pieceIndex, Finset.sum_sub_distrib]
    have hmem : ∀ c ∈ Tᶜ, fc c ∈ keptPieces fc T := fun c hc => Finset.mem_image_of_mem _ hc
    rw [Finset.sum_fiberwise_of_maps_to hmem,
      hmaps Tᶜ, Finset.sum_const, nsmul_eq_mul,
      Finset.card_eq_sum_card_fiberwise (f := fun f : F => f.1.1) (t := Finset.univ)
        fun f _ => Finset.mem_univ _]
    simp only [Fintype.univ_bool, Finset.sum_insert (by simp : true ∉ ({false} : Finset Bool)),
      Finset.sum_singleton, ← hk, Pattern.index]
    rw [hsigma false ((q false).essential L) (fun b s => ((q b).minCrossing s : ℤ) + 2) Tᶜ
        (fun c hb => by rw [← hb]; simp [T, Pattern.essential, c.2.1]) fun s hs =>
          ⟨hs.1, hclean _ _ hs⟩,
      hsigma true ((q true).essential L) (fun b s => ((q b).minCrossing s : ℤ) + 2) Tᶜ
        (fun c hb => by rw [← hb]; simp [T, Pattern.essential, c.2.1]) fun s hs =>
          ⟨hs.1, hclean _ _ hs⟩]
    simp only [y]
    push_cast
    ring
  have hraw : ∑ f, pieceIndex fc raw Finset.univ f =
      ∑ b, ((∑ᶠ c ∈ (q b).curves L, (((c ∩ (q b).sutures).ncard : ℤ) + 2)) -
        4 * ((q b).faces L).ncard) - 2 * {c | p.IsClean L c}.ncard := by
    have hsplit : ∀ b, ∑ᶠ s ∈ (q b).curves L, (((s ∩ (q b).sutures).ncard : ℤ) + 2) =
        (∑ c ∈ Finset.univ.filter (fun c : C => c.1.1 = b),
          (((c.1.2 ∩ (q c.1.1).sutures).ncard : ℤ) + 2)) +
          2 * {s | p.IsClean L s ∧ s ∈ (q b).curves L}.ncard := fun b => by
      have hcf : {s | p.IsClean L s ∧ s ∈ (q b).curves L}.Finite :=
        (h.finite_curves b).1.subset fun s hs => hs.2
      rw [← hsigma b {s | s ∈ (q b).curves L ∧ ¬ p.IsClean L s}
        (fun b s => ((s ∩ (q b).sutures).ncard : ℤ) + 2) Finset.univ
        (fun c hb => by rw [← hb]; simp [c.2.1, c.2.2]) fun s hs => hs]
      have hu : (q b).curves L = {s | s ∈ (q b).curves L ∧ ¬ p.IsClean L s} ∪
          {s | p.IsClean L s ∧ s ∈ (q b).curves L} := by
        ext s
        simp only [mem_union, mem_ofPred_eq]
        tauto
      conv_lhs => rw [hu]
      rw [finsum_mem_union (disjoint_left.2 fun s h1 h2 => h1.2 h2.1)
          ((h.finite_curves b).1.subset fun s hs => hs.1) hcf]
      congr 1
      rw [finsum_mem_congr rfl (g := fun _ => (2 : ℤ)) fun s hs => by
        rw [((h.clean_curve hs.1).2 b hs.2).2]; simp, finsum_mem_eq_finite_toFinset_sum _ hcf,
        Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ hcf]
      ring
    have hcount : {c | p.IsClean L c}.ncard = {s | p.IsClean L s ∧ s ∈ (q false).curves L}.ncard +
        {s | p.IsClean L s ∧ s ∈ (q true).curves L}.ncard := by
      rw [← ncard_union_eq (disjoint_left.2 fun s h1 h2 =>
          Bool.false_ne_true ((h.clean_curve h1.1).1.unique h1.2 h2.2))
        ((h.finite_curves false).1.subset fun s hs => hs.2)
        ((h.finite_curves true).1.subset fun s hs => hs.2)]
      congr 1
      ext s
      refine ⟨fun hs => ?_, fun hs => hs.elim And.left And.left⟩
      obtain ⟨b, hb, -⟩ := (h.clean_curve hs).1
      cases b
      exacts [Or.inl ⟨hs, hb⟩, Or.inr ⟨hs, hb⟩]
    have hfaces : ∀ b, ((q b).faces L).ncard =
        ((Finset.univ : Finset F).filter fun f => f.1.1 = b).card := fun b => by
      rw [← ncard_coe_finset]
      symm
      refine ncard_congr (fun f _ => f.1.2) (fun f hf => ?_) (fun f f' hf hf' hff => ?_)
        fun G hG => ?_
      · exact (Finset.mem_filter.1 hf).2 ▸ f.2
      · exact Subtype.ext
          (Prod.ext ((Finset.mem_filter.1 hf).2.trans (Finset.mem_filter.1 hf').2.symm) hff)
      · exact ⟨⟨(b, G), hG⟩, by simp, rfl⟩
    rw [sum_pieceIndex, hmaps Finset.univ, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun f : F => f.1.1) (t := Finset.univ)
        fun f _ => Finset.mem_univ _]
    simp only [Fintype.univ_bool, Finset.sum_insert (by simp : true ∉ ({false} : Finset Bool)),
      Finset.sum_singleton, ← hfaces, hsplit, hcount, raw]
    push_cast
    ring
  have := h.sum_crossings_le
  have := h.index_eq
  have hO' : (O.card : ℤ) ≤ (p.faces L \ p.kept L).ncard := by exact_mod_cast hO
  linarith [hidx ▸ key, hraw]

end Canon.Sutured

end
