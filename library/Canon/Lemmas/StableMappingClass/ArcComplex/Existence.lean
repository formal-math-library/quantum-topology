/-
A surface of positive genus has loops at every point.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.Band
import Canon.Lemmas.StableMappingClass.Chord.Genus

/-!
# Loops on surfaces of positive genus

A disc and an annulus with a single point on one circle have genus zero: the boundary chords cut
out the one polygon of the disc, and those with one chord across the annulus cut out one polygon of
the annulus.  So on a surface of positive genus each point has an essential simple loop.

## Main results

* `IsAnnulus.genus_eq_zero`, `exists_loop_of_genus_pos`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)} {x : P}

/-- The faces of a system are finite in number, and there is one at each corner. -/
theorem one_le_faceCount (hA : IsActing H Q) (hE : IsSystem H Q E) {c : P × P}
    (hc : IsCorner Q E c) : 1 ≤ faceCount H Q E := by
  have := finite_cornerOrbit hA hE
  have : Finite (Quot (FaceStep H Q E)) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot (FaceStep H Q E)) := ⟨Quot.mk _ (Quot.mk _ ⟨c, hc⟩)⟩
  exact Nat.card_pos

/-- A disc with three marked points has genus zero. -/
theorem genus_eq_zero_of_eq_bot (hQ : IsSurface H Q) (hH : H = ⊥)
    (h3 : ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, a ≠ b ∧ b ≠ c ∧ a ≠ c) : genus H Q = 0 := by
  have hA := hQ.toIsActing
  obtain ⟨F, hF⟩ := hQ.finite_orbits
  have hfin : Q.Finite := F.finite_toSet.subset fun y hy => by
    obtain ⟨g, hg, w, hw, rfl⟩ := hF y hy
    obtain rfl : g = 1 := by simpa [hH] using hg
    simpa using hw
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  have hS := hE₀.isSystem_boundaryChords hA
  have hB := hE₀.hasBoundary_boundaryChords
  have hP : IsPolygonal H Q (boundaryChords Q) :=
    { hS with
      exists_next := hB.exists_next
      exists_prev := hB.exists_prev
      finite_crosses := fun _ ha _ hb => hS.finite_setOf_crosses hQ ha hb
      finite_face := fun _ _ _ => hfin.subset fun _ hz => hz.1 }
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := h3
  obtain ⟨a', ha', hmem⟩ := hB.exists_next a ha b hb hab.symm
  have hF1 : 1 ≤ faceCount H Q (boundaryChords Q) := by
    refine one_le_faceCount hA hS (c := (a', a)) ⟨Sym2.eq_swap ▸ hmem, fun hn => ?_⟩
    have key : ∀ w ∈ Q, w = a ∨ w = a' := fun w hw => by
      have := ha'.2.2.2 w hw
      have := hn.2.2.2 w hw
      have := ha'.2.2.1
      grind [Between]
    grind
  have h := hP.two_mul_genus hQ
  simp only [eulerChar, arcCount_boundaryChords, boundaryCount] at h
  omega

namespace IsAnnulus

variable {f : ℕ → P} {k : ℕ} {δ : π}

/-- The period belongs to the group. -/
theorem mem (h : IsAnnulus H Q x f k δ) : δ ∈ H := by simpa using H.inv_mem h.cycle.mem

/-- The point before the chosen one is its translate. -/
theorem prev_x (hA : IsActing H Q) (h : IsAnnulus H Q x f k δ) : IsNext Q (δ⁻¹ • x) x := by
  simpa using h.next_x.smul hA (H.inv_mem h.mem)

/-- The circle of the other end avoids the orbit of the point. -/
theorem avoid (hA : IsActing H Q) (h : IsAnnulus H Q x f k δ) :
    ∀ i, ∀ g ∈ H, f i ≠ g • x := by
  intro i
  induction i with
  | zero => exact h.ne
  | succ i ih =>
    intro g hg e
    refine ih (g * δ⁻¹) (H.mul_mem hg (H.inv_mem h.mem)) ((h.cycle.isNext i).left_unique ?_)
    simpa [mul_smul, e] using (h.prev_x hA).smul hA hg

/-- The boundary chords at the point. -/
theorem eq_of_boundary_x (hA : IsActing H Q) (h : IsAnnulus H Q x f k δ) {t : P}
    (ht : s(x, t) ∈ boundaryChords Q) : t = δ • x ∨ t = δ⁻¹ • x := by
  obtain ⟨u, v, e, hn⟩ := ht
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inl (hn.right_unique h.next_x), .inr (hn.left_unique (h.prev_x hA))]

open Classical in
/-- The two circles of the annulus are two boundary circles. -/
theorem two_le_boundaryCount (hQ : IsSurface H Q) (h : IsAnnulus H Q x f k δ) :
    2 ≤ boundaryCount H Q := by
  have hA := hQ.toIsActing
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  have hS := hE₀.isSystem_boundaryChords hA
  have hxQ := h.next_x.1
  have hzQ := (h.cycle.isNext 0).1
  -- being in the orbit of the point is invariant along boundary chords
  have step : ∀ u v, s(u, v) ∈ boundaryChords Q → (∃ g ∈ H, u = g • x) → ∃ g ∈ H, v = g • x := by
    rintro _ v huv ⟨g, hg, rfl⟩
    have hmem := hS.translate_mem g⁻¹ (H.inv_mem hg) _ huv
    rw [translate_mk, inv_smul_smul] at hmem
    rcases h.eq_of_boundary_x hA hmem with e | e
    · exact ⟨g * δ, H.mul_mem hg h.mem, by rw [mul_smul, ← e, smul_inv_smul]⟩
    · exact ⟨g * δ⁻¹, H.mul_mem hg (H.inv_mem h.mem), by rw [mul_smul, ← e, smul_inv_smul]⟩
  let G : CornerOrbit H Q (boundaryChords Q) → Prop :=
    Quot.lift (fun c => ∃ g ∈ H, c.1.1 = g • x) (by
      rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ ⟨g, hg, e⟩
      obtain ⟨rfl, -⟩ := Prod.mk.injEq .. ▸ e
      refine propext ⟨?_, ?_⟩
      · rintro ⟨m, hm, he⟩
        exact ⟨g * m, H.mul_mem hg hm, by rw [mul_smul]; exact congrArg (g • ·) he⟩
      · rintro ⟨m, hm, he⟩
        exact ⟨g⁻¹ * m, H.mul_mem (H.inv_mem hg) hm, by
          rw [mul_smul]; exact eq_inv_smul_iff.mpr he⟩)
  let Φ : Quot (FaceStep H Q (boundaryChords Q)) → Prop := Quot.lift G (by
    rintro _ _ ⟨c, d, rfl, rfl, -, hcd, -⟩
    exact propext ⟨step _ _ hcd, step _ _ (Sym2.eq_swap ▸ hcd)⟩)
  have hprev := h.prev_x hA
  have hx1 : IsCorner Q (boundaryChords Q) (x, δ⁻¹ • x) := by
    refine ⟨⟨δ⁻¹ • x, x, Sym2.eq_swap, hprev⟩, fun hn => ?_⟩
    have := hprev.2.2.2 _ hzQ
    have := hn.2.2.2 _ hzQ
    have := h.avoid hA 0 1 H.one_mem
    have := h.avoid hA 0 δ⁻¹ (H.inv_mem h.mem)
    have := hn.2.2.1
    simp only [one_smul] at *
    grind [Between]
  have hz1 : IsCorner Q (boundaryChords Q) (f 1, f 0) := by
    refine ⟨⟨f 0, f 1, Sym2.eq_swap, h.cycle.isNext 0⟩, fun hn => ?_⟩
    have := (h.cycle.isNext 0).2.2.2 x hxQ
    have := hn.2.2.2 x hxQ
    have := h.avoid hA 0 1 H.one_mem
    have := h.avoid hA 1 1 H.one_mem
    have := hn.2.2.1
    simp only [one_smul] at *
    grind [Between]
  have := finite_cornerOrbit hA hS
  have : Finite (Quot (FaceStep H Q (boundaryChords Q))) :=
    Finite.of_surjective _ Quot.mk_surjective
  have : Nontrivial (Quot (FaceStep H Q (boundaryChords Q))) := by
    refine ⟨Quot.mk _ (Quot.mk _ ⟨_, hx1⟩), Quot.mk _ (Quot.mk _ ⟨_, hz1⟩), fun e => ?_⟩
    obtain ⟨g, hg, e1⟩ : ∃ g ∈ H, f 1 = g • x :=
      (congrArg Φ e).mp ⟨1, H.one_mem, (one_smul π x).symm⟩
    exact h.avoid hA 1 g hg e1
  exact Finite.one_lt_card

/-- An annulus with a single point on one of its circles has genus zero. -/
theorem genus_eq_zero (hQ : IsSurface H Q) (h : IsAnnulus H Q x f k δ) : genus H Q = 0 := by
  have hA := hQ.toIsActing
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  have hS := hE₀.isSystem_boundaryChords hA
  have hδ := h.mem
  have hxQ := h.next_x.1
  have hprev := h.prev_x hA
  have hzQ := (h.cycle.isNext 0).1
  have hf0 := h.cycle.isNext 0
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := h.cycle.pos; omega⟩
  have hz : δ • f (l + 1) = f 0 := by rw [h.cycle.return_eq, smul_inv_smul]
  have hp0 : IsNext Q (δ • f l) (f 0) := hz ▸ (h.cycle.isNext l).smul hA hδ
  have hzx : ∀ g ∈ H, g • f 0 ≠ x := fun g hg e =>
    h.ne g⁻¹ (H.inv_mem hg) (eq_inv_smul_iff.mpr e)
  -- the boundary and the chord between the circles form a system
  have hO : IsSystem H Q {c | ∃ g ∈ H, translate g s(x, f 0) = c} :=
    { mem := fun u v ⟨g, hg, e⟩ => by
        rcases Sym2.eq_iff.mp e with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [hA.smul_mem g hg x hxQ, hA.smul_mem g hg _ hzQ]
      ne := fun u v ⟨g, hg, e⟩ huv => by
        subst huv
        rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          exact hzx 1 H.one_mem ((one_smul π (f 0)).trans
            ((smul_left_cancel_iff g).mp (e2.trans e1.symm)))
      not_crosses := by
        rintro _ ⟨g, hg, rfl⟩ _ ⟨m, hm, rfl⟩ hc
        rw [← mul_inv_cancel_left g m, translate_mul, translate_mk (g⁻¹ * m)] at hc
        have hm' := H.mul_mem (H.inv_mem hg) hm
        rw [hA.crosses_translate_iff hg hxQ hzQ (hA.smul_mem _ hm' x hxQ)
          (hA.smul_mem _ hm' _ hzQ)] at hc
        exact h.simple _ hm' (crosses_mk.mp hc)
      translate_mem := by
        rintro g hg _ ⟨m, hm, rfl⟩
        exact ⟨g * m, H.mul_mem hg hm, translate_mul g m _⟩
      finite_orbits := ⟨{s(x, f 0)}, fun c ⟨g, hg, e⟩ =>
        ⟨g, hg, _, Finset.mem_singleton_self _, e⟩⟩ }
  have hE : IsSystem H Q (insertChord H (boundaryChords Q) s(x, f 0)) := hS.union hO (by
    rintro _ ⟨a, b, rfl, hab⟩ _ ⟨g, hg, rfl⟩
    exact hab.not_crosses (hA.smul_mem g hg x hxQ) (hA.smul_mem g hg _ hzQ))
  set E := insertChord H (boundaryChords Q) s(x, f 0) with hEdef
  have hB : HasBoundary Q E := hE₀.hasBoundary_boundaryChords.mono (subset_insertChord _)
  have hbd : ∀ {u v}, IsNext Q u v → s(u, v) ∈ E := fun hn => Or.inl ⟨_, _, rfl, hn⟩
  have hbd' : ∀ {u v}, IsNext Q u v → s(v, u) ∈ E := fun hn =>
    Or.inl ⟨_, _, Sym2.eq_swap, hn⟩
  have hxz : s(x, f 0) ∈ E := mem_insertChord_self _
  have hzx' : s(f 0, x) ∈ E := Sym2.eq_swap ▸ hxz
  -- the neighbours
  have nx : ∀ t, s(x, t) ∈ E → t = δ • x ∨ t = δ⁻¹ • x ∨ t = f 0 := by
    rintro t (ht | ⟨g, hg, e⟩)
    · exact (h.eq_of_boundary_x hA ht).imp_right Or.inl
    · rcases Sym2.eq_iff.mp e with ⟨e1, rfl⟩ | ⟨-, e2⟩
      · obtain rfl := hA.eq_one_of_smul_eq g hg x hxQ e1
        exact .inr (.inr (one_smul π _))
      · exact absurd e2 (hzx g hg)
  have nz : ∀ t, s(f 0, t) ∈ E → t = f 1 ∨ t = δ • f l ∨ t = x := by
    rintro t (⟨u, v, e, hn⟩ | ⟨g, hg, e⟩)
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (hn.right_unique hf0), .inr (.inl (hn.left_unique hp0))]
    · rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨rfl, e2⟩
      · exact absurd e1 (h.ne g hg).symm
      · obtain rfl := hA.eq_one_of_smul_eq g hg _ hzQ e2
        exact .inr (.inr (one_smul π x))
  have nf : ∀ i < l, ∀ t, s(f (i + 1), t) ∈ E → t = f (i + 2) ∨ t = f i := by
    rintro i hi t (⟨u, v, e, hn⟩ | ⟨g, hg, e⟩)
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (hn.right_unique (h.cycle.isNext _)),
        .inr (hn.left_unique (h.cycle.isNext _))]
    · rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact absurd e1.symm (h.avoid hA _ g hg)
      · exact absurd e2.symm (h.cycle.minimal _ i.succ_pos (by omega) g hg)
  -- the turns
  have a0 : f 0 ≠ x := fun e => hzx 1 H.one_mem ((one_smul π _).trans e)
  have a1 : f 1 ≠ x := fun e => h.avoid hA 1 1 H.one_mem (e.trans (one_smul π x).symm)
  have a2 : δ • f l ≠ x := fun e =>
    h.avoid hA l δ⁻¹ (H.inv_mem hδ) (eq_inv_smul_iff.mpr e)
  have a3 : f 0 ≠ δ • x := h.ne δ hδ
  have a4 : f 0 ≠ δ⁻¹ • x := h.ne _ (H.inv_mem hδ)
  have n1 := h.next_x.2.2.1
  have n2 := hprev.2.2.1
  have n3 := hf0.2.2.1
  have n4 := hp0.2.2.1
  have t1 : Turn E (x, f 0) (δ • x, x) := by
    refine ⟨rfl, hbd h.next_x, hxz, ?_, fun t ht => ?_⟩
    · have := h.next_x.2.2.2 _ hzQ
      grind [Between]
    · have := h.next_x.2.2.2 _ hzQ
      have := hprev.2.2.2 _ hzQ
      have := hprev.2.2.2 _ h.next_x.2.1
      rcases nx t ht with rfl | rfl | rfl <;> grind [Between]
  have t2 : Turn E (x, δ⁻¹ • x) (f 0, x) := by
    refine ⟨rfl, hxz, hbd' hprev, ?_, fun t ht => ?_⟩
    · have := hprev.2.2.2 _ hzQ
      grind [Between]
    · have := h.next_x.2.2.2 _ hzQ
      have := hprev.2.2.2 _ hzQ
      have := h.next_x.2.2.2 _ hprev.1
      rcases nx t ht with rfl | rfl | rfl <;> grind [Between]
  have t3 : Turn E (f 0, x) (f 1, f 0) := by
    refine ⟨rfl, hbd hf0, hzx', ?_, fun t ht => ?_⟩
    · have := hf0.2.2.2 _ hxQ
      grind [Between]
    · have := hf0.2.2.2 _ hxQ
      have := hp0.2.2.2 _ hxQ
      have := hp0.2.2.2 _ hf0.2.1
      rcases nz t ht with rfl | rfl | rfl <;> grind [Between]
  have t4 : ∀ i < l, Turn E (f (i + 1), f i) (f (i + 2), f (i + 1)) := by
    intro i hi
    refine ⟨rfl, hbd (h.cycle.isNext _), hbd' (h.cycle.isNext _), ?_, fun t ht => ?_⟩
    · have := (h.cycle.isNext i).2.2.2 x hxQ
      have := (h.cycle.isNext (i + 1)).2.2.2 x hxQ
      have := (h.cycle.isNext i).2.2.2 _ (h.cycle.isNext (i + 1)).2.1
      have := (h.cycle.isNext i).2.2.1
      have := (h.cycle.isNext (i + 1)).2.2.1
      have h0 := h.avoid hA i 1 H.one_mem
      have h1 := h.avoid hA (i + 1) 1 H.one_mem
      have h2 := h.avoid hA (i + 2) 1 H.one_mem
      simp only [one_smul] at h0 h1 h2
      grind [Between]
    · rcases nf i hi t ht with rfl | rfl <;> grind [Between]
  have t5 : Turn E (f 0, δ • f l) (x, f 0) := by
    refine ⟨rfl, hzx', hbd' hp0, ?_, fun t ht => ?_⟩
    · have := hp0.2.2.2 _ hxQ
      grind [Between]
    · have := hf0.2.2.2 _ hxQ
      have := hp0.2.2.2 _ hxQ
      have := hf0.2.2.2 _ hp0.1
      rcases nz t ht with rfl | rfl | rfl <;> grind [Between]
  -- they close up, and reach all corners
  let S : Set (P × P) := {(x, f 0), (δ • x, x), (δ • f 0, δ • x)} ∪
    ((fun i => (δ • f (i + 1), δ • f i)) '' Set.Iic l)
  have hSfin : S.Finite :=
    ((Set.toFinite _)).union ((Set.finite_Iic l).image _)
  have hclosed : ∀ e ∈ S, ∃ e' ∈ S, Turn E e e' := by
    rintro e ((rfl | rfl | rfl) | ⟨i, hi, rfl⟩)
    · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), t1⟩
    · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), by simpa using t2.smul hA hE hδ⟩
    · exact ⟨_, Or.inr ⟨0, Nat.zero_le l, rfl⟩, t3.smul hA hE hδ⟩
    · rcases (Set.mem_Iic.mp hi).lt_or_eq with hlt | rfl
      · exact ⟨_, Or.inr ⟨i + 1, hlt, rfl⟩, (t4 i hlt).smul hA hE hδ⟩
      · exact ⟨_, Or.inl (Or.inl rfl), by simpa only [hz] using t5⟩
  have hrep : ∀ c, IsCorner Q E c → ∃ g ∈ H, ∃ e ∈ S, c = (g • e.1, g • e.2) := by
    rintro ⟨a, b⟩ ⟨hc, hn⟩
    have haQ := hE.mem a b hc
    rcases hc with ⟨u, v, e, huv⟩ | ⟨g, hg, e⟩
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd huv hn
      rcases h.cover a haQ with ⟨g, hg, rfl⟩ | ⟨g, hg, i, hi, rfl⟩
      · obtain rfl : b = g • δ⁻¹ • x := huv.left_unique (hprev.smul hA hg)
        refine ⟨g * δ⁻¹, H.mul_mem hg (H.inv_mem hδ), _, Or.inl (Or.inr (Or.inl rfl)), ?_⟩
        simp [mul_smul]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · obtain rfl : b = g • δ • f l := huv.left_unique (hp0.smul hA hg)
          exact ⟨g, hg, _, Or.inr ⟨l, Set.mem_Iic.mpr le_rfl, rfl⟩, by simp only [hz]⟩
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          obtain rfl : b = g • f j := huv.left_unique ((h.cycle.isNext j).smul hA hg)
          refine ⟨g * δ⁻¹, H.mul_mem hg (H.inv_mem hδ), _,
            Or.inr ⟨j, Set.mem_Iic.mpr (by omega), rfl⟩, ?_⟩
          simp [mul_smul]
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨g, hg, _, Or.inl (Or.inl rfl), rfl⟩
      · exact ⟨g * δ⁻¹, H.mul_mem hg (H.inv_mem hδ), _, Or.inl (Or.inr (Or.inr rfl)),
          by simp [mul_smul]⟩
  have hcycle : ∀ c, IsCorner Q E c → {d | Relation.ReflTransGen (Turn E) c d}.Finite := by
    intro c hc
    obtain ⟨g, hg, e, he, rfl⟩ := hrep c hc
    refine (hSfin.image fun p => (g • p.1, g • p.2)).subset fun d hd => ?_
    induction hd with
    | refl => exact ⟨e, he, rfl⟩
    | tail _ ht ih =>
      obtain ⟨e₁, he₁, rfl⟩ := ih
      obtain ⟨e₂, he₂, ht₂⟩ := hclosed e₁ he₁
      exact ⟨e₂, he₂, (ht₂.smul hA hE hg).right_unique ht⟩
  have hP : IsPolygonal H Q E :=
    { hE with
      exists_next := hB.exists_next
      exists_prev := hB.exists_prev
      finite_crosses := fun _ ha _ hb => hE.finite_setOf_crosses hQ ha hb
      finite_face := fun _ _ => finite_face_of_finite_cycle hA hE hB hcycle }
  -- one arc, a face, two circles
  have hk : arcCount H Q E ≤ 1 := by
    have := finite_arcOrbit hA hE
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun o o' => ?_⟩
    have key : ∀ c : {c : Sym2 P // c ∈ E ∧ IsEssential Q c},
        (Quot.mk _ c : ArcOrbit H Q E) = Quot.mk _ ⟨s(x, f 0), hxz, h.arc⟩ := by
      rintro ⟨c, hc | ⟨g, hg, rfl⟩, hes⟩
      · exact absurd hes (not_isEssential_of_mem_boundaryChords hc)
      · exact (Quot.sound ⟨g, hg, rfl⟩).symm
    induction o using Quot.ind with
    | mk c => induction o' using Quot.ind with
      | mk d => rw [key c, key d]
  have hF := one_le_faceCount hA hE (t1.isCorner_left hE)
  have hr := h.two_le_boundaryCount hQ
  have hg := hP.two_mul_genus hQ
  simp only [eulerChar] at hg
  omega

end IsAnnulus

/-- **Loops exist in positive genus.**  On a surface with three points and positive genus every
point has an essential simple loop. -/
theorem exists_loop_of_genus_pos (hQ : IsSurface H Q)
    (h3 : ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hg : 1 ≤ genus H Q) (hx : x ∈ Q) :
    ∃ g ∈ H, g • x ≠ x ∧ IsEssential Q s(x, g • x) ∧
      ∀ h ∈ H, ¬Linked x (g • x) (h • x) (h • g • x) := by
  have hH : H ≠ ⊥ := fun e => by
    have := genus_eq_zero_of_eq_bot hQ e h3
    omega
  refine (exists_loop_or_isAnnulus hQ hH hx).resolve_right ?_
  rintro ⟨f, k, δ, h⟩
  have := h.genus_eq_zero hQ
  omega

end StableMappingClass.Chord
