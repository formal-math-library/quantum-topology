/-
The chart of the fan of an orbit of flags.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitBlocks

/-!
# The chart of an orbit of flags

The paths of the flags around an apex, joined in the order of the orbit, are the list of a fan with
items.  So the triangles of the apex on them are charted, and the sides of the chart are the paths
without their inner joints, the chords over these, and the two radii at the ends of an open orbit.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FanData.exists_chart`: the chart, its members and its sides.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V Φ : Type*}

namespace FanData

variable {D : FanData V Φ} {O : Set Φ}

/-- **The chart of the orbit.** -/
theorem exists_chart [Fintype V] [DecidableEq V] {fs : List Φ} (h : D.IsValidOn O)
    (hfs : IsOrbitList D.a D.b fs) (hO : ∀ φ, φ ∈ O ↔ φ ∈ pairFlags D.a fs) :
    ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ cyclicSides l = D.sides O ∧
      (∀ u, u ∈ l ↔ u ∈ D.points O) ∧
      IsPolygonChart (⋃ φ ∈ O, D.flagTriangles φ) l (D.middles O) := by
  classical
  obtain ⟨f₀, L, hL⟩ := List.exists_cons_of_ne_nil hfs.ne_nil
  subst hL
  set fs := f₀ :: L with hfsdef
  have hmemO : ∀ {f}, f ∈ fs → f ∈ O ∧ D.a f ∈ O := fun {f} hf =>
    ⟨(hO f).2 (mem_pairFlags.2 ⟨f, hf, .inl rfl⟩), (hO _).2 (mem_pairFlags.2 ⟨f, hf, .inr rfl⟩)⟩
  have hsplit : ∀ φ ∈ O, ∃ f ∈ fs, φ = f ∨ φ = D.a f := fun φ hφ => mem_pairFlags.1 ((hO φ).1 hφ)
  obtain ⟨hpairs₁, hpairs₂⟩ := List.nodup_flatMap.1 hfs.nodup
  have hfnd : fs.Nodup := hpairs₂.imp fun {f g} hd e =>
    hd (show f ∈ [f, D.a f] from List.mem_cons_self) (by rw [e]; exact List.mem_cons_self)
  have hcross : ∀ f ∈ fs, ∀ g ∈ fs, f ≠ D.a g := fun f hf g hg e => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hd := List.pairwise_iff_getElem.1 hpairs₂
    rcases lt_trichotomy i k with hik | hik | hik
    · exact hd i k hi hk hik List.mem_cons_self (by rw [e]; simp)
    · subst hik; exact h.a_ne _ e.symm
    · exact hd k i hk hi hik (by rw [e]; simp) List.mem_cons_self
  -- the successor at a joint
  have hnext : ∀ (i : ℕ) (hi : i + 1 < fs.length), D.b (fs[i + 1]) = D.a fs[i] := fun i hi => by
    rw [← hfs.next i hi, h.b_invol]
  set last := fs.getLast hfs.ne_nil with hlast
  have hlastmem : last ∈ fs := List.getLast_mem _
  have hends : D.b f₀ = D.a last ∨ (D.b f₀ = f₀ ∧ D.b (D.a last) = D.a last) := by
    rcases hfs.ends with e | e
    · exact .inl (by rw [show f₀ = D.b (D.a last) from e.symm, h.b_invol])
    · exact .inr e
  have hpre : ∀ f ∈ fs, (f = f₀ ∧ D.b f = f ∧ D.b (D.a last) = D.a last) ∨
      ∃ g ∈ fs, D.b f = D.a g := fun f hf => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    rcases i with _ | i
    · rcases hends with e | e
      · exact .inr ⟨last, hlastmem, e⟩
      · exact .inl ⟨rfl, e⟩
    · exact .inr ⟨_, List.getElem_mem _, hnext i hi⟩
  have hpost : ∀ f ∈ fs, ∀ g ∈ fs, D.b (D.a f) = D.a g → f = g := fun f hf g hg e => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    by_cases hi' : i + 1 < fs.length
    · exact absurd ((hfs.next i hi').symm.trans e) (hcross _ (List.getElem_mem hi') g hg)
    · have hil : fs[i] = last := by
        rw [hlast, List.getLast_eq_getElem]; congr 1; omega
      rw [hil] at e ⊢
      rcases hends with e' | ⟨-, e'⟩
      · exact absurd (by rw [← e, ← e', h.b_invol]) (hcross f₀ List.mem_cons_self g hg)
      · exact h.a_invol.injective (e'.symm.trans e)
  -- full lists
  have hblock : ∀ f ∈ fs, fullList (D.items f) = D.block f := fun f hf =>
    fullList_items h (hmemO hf).2
  have hfull : fullList (fs.flatMap D.items) = fs.flatMap D.block := by
    simp only [fullList, List.flatMap_assoc]
    exact List.flatMap_congr hblock
  have hbnd : ∀ f ∈ fs, (D.block f).Nodup := fun f hf => by
    obtain ⟨h₁, h₂⟩ := hmemO hf
    have g1 := h.c_ne_j f h₁ _ h₂
    have g2 := h.c_ne_q f h₁ f h₁
    have g3 := h.c_ne_q f h₁ _ h₂
    have g4 := h.j_ne_q _ h₂ f h₁
    have g5 := h.j_ne_q _ h₂ _ h₂
    unfold block
    rcases e₁ : D.q f with _ | u <;> rcases e₂ : D.q (D.a f) with _ | w <;>
      simp only [Option.toList_none, Option.toList_some, List.nil_append, List.cons_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true, e₁, e₂, ne_eq, Option.some.injEq] at g2 g3 g4 g5 ⊢
    · exact g1
    · exact ⟨⟨Ne.symm g3, g1⟩, g5⟩
    · exact ⟨⟨g2, g4⟩, g1⟩
    · exact ⟨⟨g2, fun e => h.a_ne f (h.q_inj f h₁ _ h₂ u e₁ (by rw [e₂, e])).symm, g4⟩,
        ⟨Ne.symm g3, g1⟩, g5⟩
  have hFLnd : (fs.flatMap D.block).Nodup := by
    refine List.nodup_flatMap.2 ⟨hbnd, hfnd.pairwise_of_forall_ne fun f hf g hg hne u hu hu' => ?_⟩
    obtain ⟨a1, a2⟩ := hmemO hf
    obtain ⟨b1, b2⟩ := hmemO hg
    rw [D.mem_block] at hu hu'
    rcases hu with e | rfl | e | rfl <;> rcases hu' with e' | e' | e' | e'
    · exact hne (h.q_inj f a1 g b1 u e e')
    · exact h.c_ne_q g b1 f a1 (e' ▸ e)
    · exact hcross f hf g hg (h.q_inj f a1 _ b2 u e e')
    · exact h.j_ne_q _ b2 f a1 (e' ▸ e)
    · exact h.c_ne_q f a1 g b1 e'
    · rcases h.c_inj f a1 g b1 e' with e'' | e''
      exacts [hne e''.symm, hcross g hg f hf e'']
    · exact h.c_ne_q f a1 _ b2 e'
    · exact h.c_ne_j f a1 _ b2 e'
    · exact hcross g hg f hf (h.q_inj g b1 _ a2 u e' e)
    · exact h.c_ne_q g b1 _ a2 (e' ▸ e)
    · exact hne (h.a_invol.injective (h.q_inj _ a2 _ b2 u e e'))
    · exact h.j_ne_q _ b2 _ a2 (e' ▸ e)
    · exact h.j_ne_q _ a2 g b1 e'
    · exact h.c_ne_j g b1 _ a2 e'.symm
    · exact h.j_ne_q _ a2 _ b2 e'
    · rcases h.j_inj _ a2 _ b2 e' with e'' | e''
      · exact hne (h.a_invol.injective e''.symm)
      · exact hne (hpost f hf g hg e''.symm)
  have hapex : D.apex ∉ fs.flatMap D.block := fun hm => by
    obtain ⟨f, hf, hu⟩ := List.mem_flatMap.1 hm
    rw [D.mem_block] at hu
    rcases hu with e | e | e | e
    exacts [(h.apex_ne f (hmemO hf).1).2.2 e, (h.apex_ne f (hmemO hf).1).1 e.symm,
      (h.apex_ne _ (hmemO hf).2).2.2 e, (h.apex_ne _ (hmemO hf).2).2.1 e.symm]
  -- the sides of the full list and of the corners
  have hblast : ∀ f, D.block f =
      ((D.q f).toList ++ D.c f :: (D.q (D.a f)).toList) ++ [D.j (D.a f)] := fun f => by
    simp [block]
  have hfullSides : sidesFrom (D.j f₀ :: fs.flatMap D.block) =
      fs.flatMap fun f => sidesFrom (D.j f :: D.block f) := by
    refine sidesFrom_flatMap D.j D.block L f₀
      (fun f _ => ⟨(D.q f).toList ++ D.c f :: (D.q (D.a f)).toList, by
        rw [hblast, getLastD_concat], by simp [block]⟩) fun i hi => ?_
    show (D.block fs[i]).getLastD _ = D.j fs[i + 1]
    rw [hblast, getLastD_concat, ← hfs.next i hi, h.j_b]
  have hcornSides : sidesFrom (D.lastPoint (D.b f₀) :: (fs.flatMap D.items).map Prod.fst) =
      fs.flatMap fun f => sidesFrom (D.lastPoint (D.b f) :: (D.items f).map Prod.fst) := by
    rw [List.map_flatMap]
    refine sidesFrom_flatMap (fun f => D.lastPoint (D.b f)) (fun f => (D.items f).map Prod.fst)
      L f₀ (fun f hf => ?_) fun i hi => ?_
    · have hne : (D.items f).map Prod.fst ≠ [] := by simp [items]
      refine ⟨((D.items f).map Prod.fst).dropLast, ?_, hne⟩
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]
    · show ((D.items fs[i]).map Prod.fst).getLastD _ = D.lastPoint (D.b fs[i + 1])
      rw [getLastD_items h (hmemO (List.getElem_mem _)).2, hnext i hi]
  -- the full sides give the triangles
  have hK : fanTriangles D.apex (fs.flatMap fun f => sidesFrom (D.j f :: D.block f)) =
      ⋃ φ ∈ O, D.flagTriangles φ := by
    ext σ
    simp only [fanTriangles, List.mem_flatMap, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨e, ⟨f, hf, he⟩, rfl⟩
      rcases (D.mem_sidesFrom_block f e).1 he with (⟨hq, rfl⟩ | ⟨u, hq, rfl | rfl⟩) |
        (⟨hq, rfl⟩ | ⟨u, hq, rfl | rfl⟩)
      · exact ⟨f, (hmemO hf).1, by simp [flagTriangles, hq]⟩
      · exact ⟨f, (hmemO hf).1, by simp [flagTriangles, hq]⟩
      · exact ⟨f, (hmemO hf).1, by simp [flagTriangles, hq]⟩
      · exact ⟨D.a f, (hmemO hf).2, by simp [flagTriangles, hq, h.c_a, Finset.pair_comm]⟩
      · exact ⟨D.a f, (hmemO hf).2, by simp [flagTriangles, hq, h.c_a, Finset.pair_comm]⟩
      · exact ⟨D.a f, (hmemO hf).2, by simp [flagTriangles, hq, h.c_a, Finset.pair_comm]⟩
    · rintro ⟨φ, hφ, hσ⟩
      obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
      · rcases e₁ : D.q φ with _ | u <;> simp only [flagTriangles, e₁, mem_singleton_iff,
          mem_insert_iff] at hσ
        · exact ⟨(D.j φ, D.c φ), ⟨φ, hf, (D.mem_sidesFrom_block φ _).2 (.inl (.inl ⟨e₁, rfl⟩))⟩, hσ⟩
        · rcases hσ with hσ | hσ
          · exact ⟨(D.j φ, u), ⟨φ, hf, (D.mem_sidesFrom_block φ _).2 (.inl (.inr ⟨u, e₁, .inl
            rfl⟩))⟩, hσ⟩
          · exact ⟨(u, D.c φ), ⟨φ, hf, (D.mem_sidesFrom_block φ _).2 (.inl (.inr ⟨u, e₁, .inr
            rfl⟩))⟩, hσ⟩
      · rcases e₂ : D.q (D.a f) with _ | u <;> simp only [flagTriangles, e₂, mem_singleton_iff,
          mem_insert_iff, h.c_a] at hσ
        · exact ⟨(D.c f, D.j (D.a f)), ⟨f, hf, (D.mem_sidesFrom_block f _).2 (.inr (.inl ⟨e₂,
          rfl⟩))⟩,
            by rw [hσ, Finset.pair_comm]⟩
        · rcases hσ with hσ | hσ
          · exact ⟨(u, D.j (D.a f)), ⟨f, hf, (D.mem_sidesFrom_block f _).2 (.inr (.inr ⟨u, e₂, .inr
            rfl⟩))⟩,
              by rw [hσ, Finset.pair_comm]⟩
          · exact ⟨(D.c f, u), ⟨f, hf, (D.mem_sidesFrom_block f _).2 (.inr (.inr ⟨u, e₂, .inl
            rfl⟩))⟩,
              by rw [hσ, Finset.pair_comm]⟩
  -- the sides of the corners
  have hinner : ∀ φ, D.inner (D.b φ) ↔ D.inner φ := fun φ =>
    ⟨fun hi => by simpa [h.b_invol φ] using h.inner_b _ hi, h.inner_b φ⟩
  have hpartner : ∀ f ∈ fs, D.inner (D.a f) → D.b (D.a f) ∈ fs := fun f hf hi => by
    have hb : D.b (D.a f) ∈ O := by
      refine (hO _).2 ((hfs.mem_iff h.a_invol h.b_invol ((hO _).1 (hmemO hf).2)).2 ?_)
      exact .rel _ _ (.inr rfl)
    obtain ⟨g, hg, e | e⟩ := hsplit _ hb
    · exact e ▸ hg
    · obtain rfl := hpost f hf g hg e
      exact absurd e (h.inner_q _ (hmemO hf).2 hi).1
  set cs : List (V × V) :=
    fs.flatMap fun f => sidesFrom (D.lastPoint (D.b f) :: (D.items f).map Prod.fst) with hcs
  have hcpath : ∀ f ∈ fs, ∀ e : V × V,
      e ∈ sidesFrom (D.lastPoint (D.b f) :: (D.items f).map Prod.fst) ↔
      ((D.q f = none ∧ e = (D.j f, D.c f)) ∨ ∃ u, D.q f = some u ∧ (e = (u, D.c f) ∨
          (¬D.inner f ∧ e = (D.j f, u)) ∨
          (D.inner f ∧ ∃ w, D.q (D.b f) = some w ∧ e = (w, u)))) ∨
        ((D.q (D.a f) = none ∧ e = (D.c f, D.j (D.a f))) ∨
          ∃ w, D.q (D.a f) = some w ∧ (e = (D.c f, w) ∨
            (¬D.inner (D.a f) ∧ e = (w, D.j (D.a f))))) := by
    intro f hf e
    obtain ⟨hf₁, hf₂⟩ := hmemO hf
    have hstart : (D.inner f → ∃ u w, D.q f = some u ∧ D.q (D.b f) = some w ∧
        D.lastPoint (D.b f) = w) ∧ (¬D.inner f → D.lastPoint (D.b f) = D.j f) := by
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h.inner_q f hf₁ hi).2
        have hb : D.b f ∈ O := (hO _).2 ((hfs.mem_iff h.a_invol h.b_invol ((hO f).1 hf₁)).2
          (.rel _ _ (.inr rfl)))
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h.inner_q _ hb (h.inner_b f hi)).2
        exact ⟨u, w, hu, hw, by simp [lastPoint, h.inner_b f hi, hw]⟩
      · simp [lastPoint, (hinner f).not.2 hi, h.j_b]
    have hend : D.inner (D.a f) → ∃ w, D.q (D.a f) = some w := fun hi =>
      Option.isSome_iff_exists.1 (h.inner_q _ hf₂ hi).2
    by_cases hi : D.inner f <;> by_cases hi' : D.inner (D.a f)
    · obtain ⟨u, w, hu, hw, hst⟩ := hstart.1 hi
      obtain ⟨w', hw'⟩ := hend hi'
      simp [items, hu, hw, hw', hst, hi, hi', sidesFrom, or_assoc, or_comm]
    · obtain ⟨u, w, hu, hw, hst⟩ := hstart.1 hi
      rcases hq : D.q (D.a f) with _ | w' <;>
        simp [items, hu, hw, hq, hst, hi, hi', sidesFrom, or_assoc, or_comm]
    · obtain ⟨w', hw'⟩ := hend hi'
      rcases hq : D.q f with _ | u <;>
        simp [items, hw', hq, hstart.2 hi, hi, hi', sidesFrom, or_assoc, or_comm, or_left_comm]
    · rcases hq : D.q f with _ | u <;> rcases hq' : D.q (D.a f) with _ | w' <;>
        simp [items, hq, hq', hstart.2 hi, hi, hi', sidesFrom, or_assoc, or_comm, or_left_comm]
  have hcsides : ∀ z : Sym2 V, z ∈ D.sides O ↔
      (∃ e ∈ cs, z = s(e.1, e.2)) ∨ ∃ φ ∈ O, D.b φ = φ ∧ z = s(D.apex, D.j φ) := by
    intro z
    constructor
    · rintro ⟨φ, hφ, hc⟩
      obtain ⟨f, hf, hfφ⟩ := hsplit φ hφ
      have put : ∀ {f e}, f ∈ fs → e ∈ sidesFrom (D.lastPoint (D.b f) :: (D.items f).map Prod.fst) →
          ∀ {z : Sym2 V}, z = s(e.1, e.2) → (∃ e ∈ cs, z = s(e.1, e.2)) ∨
            ∃ φ ∈ O, D.b φ = φ ∧ z = s(D.apex, D.j φ) := fun hf he _ hz =>
        .inl ⟨_, List.mem_flatMap.2 ⟨_, hf, he⟩, hz⟩
      rcases hfφ with rfl | rfl
      · rcases hc with ⟨hq, rfl⟩ | ⟨u, hq, rfl | ⟨hi, rfl⟩ | ⟨hi, w, hw, rfl⟩⟩ | ⟨hb, rfl⟩
        · exact put hf ((hcpath φ hf _).2 (.inl (.inl ⟨hq, rfl⟩))) rfl
        · exact put hf ((hcpath φ hf _).2 (.inl (.inr ⟨u, hq, .inl rfl⟩))) rfl
        · exact put hf ((hcpath φ hf _).2 (.inl (.inr ⟨u, hq, .inr (.inl ⟨hi, rfl⟩)⟩))) rfl
        · exact put hf ((hcpath φ hf (w, u)).2 (.inl (.inr ⟨u, hq, .inr (.inr ⟨hi, w, hw, rfl⟩)⟩)))
            Sym2.eq_swap
        · exact .inr ⟨φ, hφ, hb, rfl⟩
      · rcases hc with ⟨hq, rfl⟩ | ⟨u, hq, rfl | ⟨hi, rfl⟩ | ⟨hi, w, hw, rfl⟩⟩ | ⟨hb, rfl⟩
        · exact put hf ((hcpath f hf _).2 (.inr (.inl ⟨hq, rfl⟩))) (by rw [h.c_a, Sym2.eq_swap])
        · exact put hf ((hcpath f hf _).2 (.inr (.inr ⟨u, hq, .inl rfl⟩)))
            (by rw [h.c_a, Sym2.eq_swap])
        · exact put hf ((hcpath f hf _).2 (.inr (.inr ⟨u, hq, .inr ⟨hi, rfl⟩⟩))) Sym2.eq_swap
        · refine put (hpartner f hf hi) ((hcpath _ (hpartner f hf hi) (u, w)).2 (.inl (.inr
            ⟨w, hw, .inr (.inr ⟨h.inner_b _ hi, u, by rwa [h.b_invol], rfl⟩)⟩))) rfl
        · exact .inr ⟨_, hφ, hb, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨φ, hφ, hb, rfl⟩)
      · obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
        obtain ⟨hf₁, hf₂⟩ := hmemO hf
        rcases (hcpath f hf e).1 he with
          (⟨hq, rfl⟩ | ⟨u, hq, rfl | ⟨hi, rfl⟩ | ⟨hi, w, hw, rfl⟩⟩) |
          (⟨hq, rfl⟩ | ⟨u, hq, rfl | ⟨hi, rfl⟩⟩)
        · exact ⟨f, hf₁, .inl ⟨hq, rfl⟩⟩
        · exact ⟨f, hf₁, .inr (.inl ⟨u, hq, .inl rfl⟩)⟩
        · exact ⟨f, hf₁, .inr (.inl ⟨u, hq, .inr (.inl ⟨hi, rfl⟩)⟩)⟩
        · exact ⟨f, hf₁, .inr (.inl ⟨u, hq, .inr (.inr ⟨hi, w, hw, Sym2.eq_swap⟩)⟩)⟩
        · exact ⟨_, hf₂, .inl ⟨hq, by rw [h.c_a, Sym2.eq_swap]⟩⟩
        · exact ⟨_, hf₂, .inr (.inl ⟨u, hq, .inl (by rw [h.c_a, Sym2.eq_swap])⟩)⟩
        · exact ⟨_, hf₂, .inr (.inl ⟨u, hq, .inr (.inl ⟨hi, Sym2.eq_swap⟩)⟩)⟩
      · exact ⟨φ, hφ, .inr (.inr ⟨hb, rfl⟩)⟩
  -- the members among the corners
  set its := fs.flatMap D.items with hits
  set l₀ := its.map Prod.fst with hl₀
  have hl₀mem : ∀ u, u ∈ l₀ ↔ ∃ φ ∈ O, u = D.c φ ∨ D.q φ = some u ∨
      (¬D.inner φ ∧ u = D.j φ ∧ ∃ f ∈ fs, φ = D.a f) := fun u => by
    constructor
    · intro hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
      rcases (D.mem_items f p).1 hp with ⟨e, -⟩ | rfl | ⟨-, e, -⟩ | ⟨hi, ⟨e, -⟩ | rfl⟩
      · exact ⟨f, (hmemO hf).1, .inr (.inl e)⟩
      · exact ⟨f, (hmemO hf).1, .inl rfl⟩
      · exact ⟨_, (hmemO hf).2, .inr (.inl e)⟩
      · exact ⟨_, (hmemO hf).2, .inr (.inl e)⟩
      · exact ⟨_, (hmemO hf).2, .inr (.inr ⟨hi, rfl, f, hf, rfl⟩)⟩
    · rintro ⟨φ, hφ, hu⟩
      obtain ⟨f, hf, hfφ⟩ := hsplit φ hφ
      have put : ∀ p, p ∈ D.items f → p.1 = u → u ∈ l₀ := fun p hp e =>
        e ▸ List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨f, hf, hp⟩, rfl⟩
      rcases hfφ with rfl | rfl
      · rcases hu with rfl | hu | ⟨-, -, g, hg, e⟩
        · exact put _ ((D.mem_items _ _).2 (.inr (.inl rfl))) rfl
        · exact put (u, none) ((D.mem_items _ _).2 (.inl ⟨hu, rfl⟩)) rfl
        · exact absurd e (hcross _ hf g hg)
      · rcases hu with rfl | hu | ⟨hi, rfl, -⟩
        · exact put _ ((D.mem_items _ _).2 (.inr (.inl rfl))) (h.c_a f).symm
        · by_cases hi : D.inner (D.a f)
          · exact put (u, some _) ((D.mem_items _ _).2 (.inr (.inr (.inl ⟨hi, hu, rfl⟩)))) rfl
          · exact put (u, none) ((D.mem_items _ _).2 (.inr (.inr (.inr ⟨hi, .inl ⟨hu, rfl⟩⟩)))) rfl
        · exact put _ ((D.mem_items _ _).2 (.inr (.inr (.inr ⟨hi, .inr rfl⟩)))) rfl
  have hmid : ∀ φ ∈ O, D.inner φ → ∀ u w, D.q φ = some u → D.q (D.b φ) = some w →
      (u, some (D.j φ)) ∈ its ∧ (u, w) ∈ cs ∨ (w, some (D.j φ)) ∈ its ∧ (w, u) ∈ cs := by
    intro φ hφ hi u w hu hw
    obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
    · refine .inr ⟨?_, List.mem_flatMap.2 ⟨φ, hf,
        (hcpath φ hf _).2 (.inl (.inr ⟨u, hu, .inr (.inr ⟨hi, w, hw, rfl⟩)⟩))⟩⟩
      rcases hpre φ hf with ⟨-, e, -⟩ | ⟨g, hg, e⟩
      · exact absurd e (h.inner_q φ hφ hi).1
      · refine List.mem_flatMap.2 ⟨g, hg, (D.mem_items g _).2 (.inr (.inr (.inl
          ⟨e ▸ h.inner_b φ hi, e ▸ hw, ?_⟩)))⟩
        rw [← e, h.j_b]
    · refine .inl ⟨List.mem_flatMap.2 ⟨f, hf, (D.mem_items f _).2 (.inr (.inr (.inl ⟨hi, hu,
      rfl⟩)))⟩,
        List.mem_flatMap.2 ⟨_, hpartner f hf hi, (hcpath _ (hpartner f hf hi) _).2 (.inl (.inr
          ⟨w, hw, .inr (.inr ⟨h.inner_b _ hi, u, by rwa [h.b_invol], rfl⟩)⟩))⟩⟩
  have hitlast : ∃ t p, its = t ++ [p] ∧ p.1 = D.lastPoint (D.a last) ∧
      (¬D.inner (D.a last) → p = (D.j (D.a last), none)) := by
    obtain ⟨fs', hfs'⟩ : ∃ fs', fs = fs' ++ [last] :=
      ⟨_, (List.dropLast_append_getLast hfs.ne_nil).symm⟩
    have h2 := (hmemO hlastmem).2
    by_cases hi : D.inner (D.a last)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h.inner_q _ h2 hi).2
      refine ⟨fs'.flatMap D.items ++ ((D.q last).toList.map (·, none) ++ [(D.c last, none)]),
        (w, some (D.j (D.a last))), ?_, by simp [lastPoint, hi, hw], fun hn => absurd hi hn⟩
      rw [hits, hfs', List.flatMap_append]
      simp [items, hi, hw]
    · refine ⟨fs'.flatMap D.items ++ ((D.q last).toList.map (·, none) ++ (D.c last, none) ::
          (D.q (D.a last)).toList.map (·, none)), _, ?_, by simp [lastPoint, hi], fun _ => rfl⟩
      rw [hits, hfs', List.flatMap_append]
      simp [items, hi]
  obtain ⟨t, p, hits', hp1, hp⟩ := hitlast
  have hl₀last : ∃ t', l₀ = t' ++ [D.lastPoint (D.a last)] :=
    ⟨t.map Prod.fst, by rw [hl₀, hits', List.map_append, ← hp1]; rfl⟩
  have hl₀nd : l₀.Nodup ∧ ∀ u ∈ l₀, u ∈ fs.flatMap D.block := by
    refine ⟨?_, fun u hu => ?_⟩
    · have hnd' : (fullList its).Nodup := by rw [hits, hfull]; exact hFLnd
      refine List.pairwise_map.2 ((List.nodup_flatMap.1 hnd').2.imp fun {x y} hd e => ?_)
      exact hd (show x.1 ∈ _ from List.mem_cons_self) (by rw [e]; exact List.mem_cons_self)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
      rw [← hfull]
      exact mem_fullList.2 ⟨q, hq, .inl rfl⟩
  by_cases hclosed : D.b f₀ = D.a last
  · -- a closed orbit
    have hno : ∀ φ ∈ O, D.b φ ≠ φ := fun φ hφ e => by
      obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
      · rcases hpre φ hf with ⟨rfl, e', -⟩ | ⟨g, hg, e'⟩
        · exact hcross _ hf _ hlastmem (e'.symm.trans hclosed)
        · exact hcross φ hf g hg (e.symm.trans e')
      · have : D.b (D.a last) = f₀ := by rw [← hclosed, h.b_invol]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        by_cases hi' : i + 1 < fs.length
        · exact hcross _ (List.getElem_mem hi') _ hf ((hfs.next i hi').symm.trans e)
        · have hil : fs[i] = last := by rw [hlast, List.getLast_eq_getElem]; congr 1; omega
          rw [hil, this] at e
          exact hcross _ List.mem_cons_self _ hlastmem e
    have hL : L ≠ [] := fun hL => by
      subst hL
      exact h.b_ne_a f₀ (hmemO List.mem_cons_self).1 hclosed
    have hlen2 : ∀ f ∈ fs, 2 ≤ (D.items f).length := fun f hf => by
      by_cases hi : D.inner (D.a f)
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h.inner_q _ (hmemO hf).2 hi).2
        simp [items, hi, hw]
      · simp [items, hi]; omega
    have hlen : 3 ≤ its.length := by
      obtain ⟨f₁, L', rfl⟩ := List.exists_cons_of_ne_nil hL
      have := hlen2 f₀ List.mem_cons_self
      have := hlen2 f₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [hits, hfsdef, List.flatMap_cons, List.length_append]
      omega
    have hchart := (exists_itemsFan (items := its) (v := D.apex) (by rw [hits, hfull]; exact hFLnd)
      (by rw [hits, hfull]; exact hapex)).1 hlen
    rw [← hl₀, hits, hfull] at hchart
    have hblocklast : ∃ t', fs.flatMap D.block = t' ++ [D.j (D.a last)] := by
      obtain ⟨fs', hfs'⟩ : ∃ fs', fs = fs' ++ [last] :=
        ⟨_, (List.dropLast_append_getLast hfs.ne_nil).symm⟩
      exact ⟨fs'.flatMap D.block ++ ((D.q last).toList ++ D.c last :: (D.q (D.a last)).toList),
        by rw [hfs', List.flatMap_append]; simp [block]⟩
    have hKeq : fanTriangles D.apex (sidesFrom (fs.flatMap D.block ++
        (fs.flatMap D.block).take 1)) = ⋃ φ ∈ O, D.flagTriangles φ := by
      have hj : D.j (D.a last) = D.j f₀ := by rw [← hclosed, h.j_b]
      rw [← hK, ← hfullSides, ← hj]
      ext σ
      simp only [fanTriangles, mem_ofPred_eq, mem_sidesFrom_closed hblocklast]
    have hcyc : ∀ e, e ∈ sidesFrom (l₀ ++ l₀.take 1) ↔ e ∈ cs := fun e => by
      rw [mem_sidesFrom_closed hl₀last, ← hclosed, hcornSides]
    rw [hKeq] at hchart
    refine ⟨l₀, hl₀nd.1, by simpa [hl₀] using hlen, ?_, fun u => ?_, ?_⟩
    · ext z
      rw [hcsides]
      refine ⟨fun ⟨e, he, hz⟩ => .inl ⟨e, (hcyc e).1 he, hz⟩, fun hz => ?_⟩
      rcases hz with ⟨e, he, hz⟩ | ⟨φ, hφ, hb, -⟩
      · exact ⟨e, (hcyc e).2 he, hz⟩
      · exact absurd hb (hno φ hφ)
    · rw [hl₀mem]
      constructor
      · rintro ⟨φ, hφ, e | e | ⟨hi, e, -⟩⟩
        exacts [⟨φ, hφ, .inl e⟩, ⟨φ, hφ, .inr (.inl e)⟩, ⟨φ, hφ, .inr (.inr (.inl ⟨hi, e⟩))⟩]
      · rintro ⟨φ, hφ, e | e | ⟨hi, e⟩ | ⟨hb, -⟩⟩
        · exact ⟨φ, hφ, .inl e⟩
        · exact ⟨φ, hφ, .inr (.inl e)⟩
        · obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
          · rcases hpre φ hf with ⟨-, e', -⟩ | ⟨g, hg, e'⟩
            · exact absurd e' (hno φ hφ)
            · exact ⟨_, (hmemO hg).2, .inr (.inr ⟨fun hi' => hi ((hinner φ).1 (e' ▸ hi')),
                by rw [← e', h.j_b, e], g, hg, rfl⟩)⟩
          · exact ⟨_, hφ, .inr (.inr ⟨hi, e, f, hf, rfl⟩)⟩
        · exact absurd hb (hno φ hφ)
    · refine hchart.swap.mono fun m ⟨φ, hφ, hi, hu, hj, hw⟩ => ?_
      rcases hmid φ hφ hi _ _ hu hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨(hcyc _).2 h2, hj ▸ h1⟩
      · exact .inr ⟨(hcyc _).2 h2, hj ▸ h1⟩
  · -- an open orbit
    obtain ⟨hfix₀, hfix₁⟩ := hends.resolve_left hclosed
    have hni₁ : ¬D.inner (D.a last) := fun hi =>
      (h.inner_q _ (hmemO hlastmem).2 hi).1 hfix₁
    have hni₀ : ¬D.inner f₀ := fun hi =>
      (h.inner_q _ (hmemO List.mem_cons_self).1 hi).1 hfix₀
    obtain rfl := hp hni₁
    set z := D.j (D.a last) with hz
    have hfullt : fullList t ++ [z] = fs.flatMap D.block := by
      rw [← hfull, hits']
      simp [fullList]
    set it' := (D.j f₀, (none : Option V)) :: t with hit'
    have hfull' : fullList it' ++ [z] = D.j f₀ :: fs.flatMap D.block := by
      rw [← hfullt]
      simp [hit', fullList]
    have hj₀ : D.j f₀ ∉ fs.flatMap D.block := fun hm => by
      obtain ⟨f, hf, hu⟩ := List.mem_flatMap.1 hm
      obtain ⟨a1, a2⟩ := hmemO hf
      have b1 := (hmemO (List.mem_cons_self : f₀ ∈ fs)).1
      rcases (D.mem_block f _).1 hu with e | e | e | e
      · exact h.j_ne_q _ b1 f a1 e
      · exact h.c_ne_j f a1 _ b1 e.symm
      · exact h.j_ne_q _ b1 _ a2 e
      · rcases h.j_inj _ b1 _ a2 e with e' | e'
        · exact hcross f₀ List.mem_cons_self f hf e'.symm
        · exact hcross f₀ List.mem_cons_self f hf (hfix₀.symm.trans e'.symm)
    have hnd1 : (fullList it' ++ [z]).Nodup := by
      rw [hfull']; exact List.nodup_cons.2 ⟨hj₀, hFLnd⟩
    obtain ⟨hnd2, -, hnd3⟩ := List.nodup_append.1 hnd1
    have hzv : z ≠ D.apex := (h.apex_ne _ (hmemO hlastmem).2).2.1
    have hv' : D.apex ∉ fullList it' := fun hm => by
      have : D.apex ∈ D.j f₀ :: fs.flatMap D.block := hfull' ▸ List.mem_append_left _ hm
      rcases List.mem_cons.1 this with e | e
      exacts [(h.apex_ne f₀ (hmemO List.mem_cons_self).1).2.1 e.symm, hapex e]
    have hchart := (exists_itemsFan (items := it') (v := D.apex) hnd2 hv').2 z
      (by simp [hit']) (fun hm => hnd3 z hm z List.mem_cons_self rfl) hzv
    rw [hfull', hfullSides, hK] at hchart
    have hcl : it'.map Prod.fst ++ [z] = D.j f₀ :: l₀ := by
      simp [hit', hl₀, hits', List.map_append]
    rw [hcl] at hchart
    have hlp : D.lastPoint (D.b f₀) = D.j f₀ := by simp [lastPoint, hfix₀, hni₀]
    have hcs' : sidesFrom (D.j f₀ :: l₀) = cs := by rw [← hlp, hcornSides]
    have hnd₀ : (D.j f₀ :: l₀).Nodup :=
      List.nodup_cons.2 ⟨fun hm => hj₀ (hl₀nd.2 _ hm), hl₀nd.1⟩
    have hl3 : 1 ≤ l₀.length := by simp [hl₀, hits']
    refine ⟨D.apex :: D.j f₀ :: l₀, List.nodup_cons.2 ⟨fun hm => ?_, hnd₀⟩,
      by simp; omega, ?_, fun u => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with e | e
      exacts [(h.apex_ne f₀ (hmemO List.mem_cons_self).1).2.1 e.symm, hapex (hl₀nd.2 _ e)]
    · ext w
      obtain ⟨t', ht'⟩ := hl₀last
      have hlp' : D.lastPoint (D.a last) = z := by simp [lastPoint, hni₁, hz]
      have hS : sidesFrom ((D.apex :: D.j f₀ :: l₀) ++ (D.apex :: D.j f₀ :: l₀).take 1) =
          (D.apex, D.j f₀) :: (cs ++ [(z, D.apex)]) := by
        rw [show (D.apex :: D.j f₀ :: l₀) ++ (D.apex :: D.j f₀ :: l₀).take 1 =
          (D.apex :: D.j f₀ :: t') ++ z :: [D.apex] by simp [ht', hlp'], sidesFrom_append_cons,
          List.cons_append, List.cons_append, sidesFrom_cons, ← hcs']
        simp [ht', hlp', sidesFrom]
      rw [hcsides]
      simp only [cyclicSides, mem_ofPred_eq, hS, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨e, rfl | he | rfl, rfl⟩
        · exact .inr ⟨f₀, (hmemO List.mem_cons_self).1, hfix₀, rfl⟩
        · exact .inl ⟨e, he, rfl⟩
        · exact .inr ⟨_, (hmemO hlastmem).2, hfix₁, Sym2.eq_swap⟩
      · rintro (⟨e, he, rfl⟩ | ⟨φ, hφ, hb, rfl⟩)
        · exact ⟨e, .inr (.inl he), rfl⟩
        · obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
          · rcases hpre φ hf with ⟨rfl, -, -⟩ | ⟨g, hg, e'⟩
            · exact ⟨_, .inl rfl, rfl⟩
            · exact absurd (hb.symm.trans e') (hcross φ hf g hg)
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
            by_cases hi' : i + 1 < fs.length
            · exact absurd ((hfs.next i hi').symm.trans hb) (hcross _ (List.getElem_mem hi') _ hf)
            · have hil : fs[i] = last := by rw [hlast, List.getLast_eq_getElem]; congr 1; omega
              refine ⟨_, .inr (.inr rfl), ?_⟩
              rw [hil, Sym2.eq_swap]
    · simp only [List.mem_cons, hl₀mem, FanData.points, mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl | ⟨φ, hφ, e | e | ⟨hi, e, -⟩⟩)
        · exact ⟨f₀, (hmemO List.mem_cons_self).1, .inr (.inr (.inr ⟨hfix₀, rfl⟩))⟩
        · exact ⟨f₀, (hmemO List.mem_cons_self).1, .inr (.inr (.inl ⟨hni₀, rfl⟩))⟩
        exacts [⟨φ, hφ, .inl e⟩, ⟨φ, hφ, .inr (.inl e)⟩, ⟨φ, hφ, .inr (.inr (.inl ⟨hi, e⟩))⟩]
      · rintro ⟨φ, hφ, e | e | ⟨hi, rfl⟩ | ⟨-, rfl⟩⟩
        · exact .inr (.inr ⟨φ, hφ, .inl e⟩)
        · exact .inr (.inr ⟨φ, hφ, .inr (.inl e)⟩)
        · obtain ⟨f, hf, rfl | rfl⟩ := hsplit φ hφ
          · rcases hpre φ hf with ⟨rfl, -, -⟩ | ⟨g, hg, e'⟩
            · exact .inr (.inl rfl)
            · exact .inr (.inr ⟨_, (hmemO hg).2, .inr (.inr ⟨fun hi' => hi ((hinner φ).1 (e' ▸
              hi')),
                by rw [← e', h.j_b], g, hg, rfl⟩)⟩)
          · exact .inr (.inr ⟨_, hφ, .inr (.inr ⟨hi, rfl, f, hf, rfl⟩)⟩)
        · exact .inl rfl
    · refine hchart.swap.mono fun m ⟨φ, hφ, hi, hu, hj, hw⟩ => ?_
      rcases hmid φ hφ hi _ _ hu hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals rw [hits', List.mem_append, List.mem_singleton] at h1
      · exact .inl ⟨hcs' ▸ h2, hj ▸ List.mem_cons_of_mem _ (h1.resolve_right (by simp))⟩
      · exact .inr ⟨hcs' ▸ h2, hj ▸ List.mem_cons_of_mem _ (h1.resolve_right (by simp))⟩

end FanData

end LowDimensionalTopology.Tower.Bundle
