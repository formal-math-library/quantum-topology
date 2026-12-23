/-
The genus of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.Connected
import Canon.Lemmas.StableMappingClass.Chord.Extension

/-!
# The genus of a chord surface

The boundary circles are the cycles of the boundary system.  For a polygonal system with `F` faces
and `k` arcs the genus `g` is given by `2 g = 2 - (F - k) - r`, a natural number that does not
depend on the system.  A system has at most as many arcs as a polygonal one can have, which is
bounded by the boundary corners and the Euler characteristic.

## Main definitions

* `boundaryCount`, `genus`.

## Main results

* `IsPolygonal.two_mul_genus`, `IsSurface.exists_arcCount_bound`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E S : Set (Sym2 P)}

/-- The number of boundary circles: the faces of the boundary chords. -/
noncomputable def boundaryCount (H : Subgroup π) (Q : Set P) : ℕ :=
  faceCount H Q (boundaryChords Q)

open Classical in
/-- The genus: `2 g = 2 - χ - r`. -/
noncomputable def genus (H : Subgroup π) (Q : Set P) : ℕ :=
  if h : ∃ E, IsPolygonal H Q E then ((2 - eulerChar H Q h.choose - boundaryCount H Q) / 2).toNat
  else 0

/-- A polygonal system contains the boundary chords. -/
theorem IsPolygonal.boundaryChords_subset (hE : IsPolygonal H Q E) : boundaryChords Q ⊆ E := by
  rintro _ ⟨x, y, rfl, h⟩
  obtain ⟨y', hy', hm⟩ := hE.exists_next x h.1 y h.2.1 h.2.2.1.symm
  exact h.right_unique hy' ▸ hm

/-- The boundary chords form a system. -/
theorem IsPolygonal.isSystem_boundaryChords (hA : IsActing H Q) (hE : IsPolygonal H Q E) :
    IsSystem H Q (boundaryChords Q) := by
  refine hE.toIsSystem.of_subset hE.boundaryChords_subset ?_
  rintro g hg _ ⟨x, y, rfl, h⟩
  refine ⟨g • x, g • y, translate_mk g x y, hA.smul_mem g hg x h.1, hA.smul_mem g hg y h.2.1,
    fun e => h.2.2.1 (smul_left_cancel g e), fun z hz k => ?_⟩
  rw [← smul_inv_smul g z] at k
  have hz' := hA.smul_mem _ (H.inv_mem hg) z hz
  exact h.2.2.2 _ hz' ((hA.between_smul_iff hg h.1 hz' h.2.1).mp k)

/-- The boundary chords contain the boundary. -/
theorem IsPolygonal.hasBoundary_boundaryChords (hE : IsPolygonal H Q E) :
    HasBoundary Q (boundaryChords Q) := by
  refine ⟨fun x hx z hz hne => ?_, fun x hx z hz hne => ?_⟩
  · obtain ⟨y, hy, -⟩ := hE.exists_next x hx z hz hne
    exact ⟨y, hy, x, y, rfl, hy⟩
  · obtain ⟨y, hy, -⟩ := hE.exists_prev x hx z hz hne
    exact ⟨y, hy, y, x, rfl, hy⟩

/-- A boundary chord is no arc. -/
theorem not_isEssential_of_mem_boundaryChords {c : Sym2 P} (h : c ∈ boundaryChords Q) :
    ¬IsEssential Q c := by
  rintro he
  obtain ⟨x, y, rfl, hxy⟩ := h
  obtain ⟨z, hz, hb⟩ := he x y rfl
  exact hxy.2.2.2 z hz hb

/-- The boundary system has no arcs. -/
theorem arcCount_boundaryChords : arcCount H Q (boundaryChords Q) = 0 := by
  have : IsEmpty (ArcOrbit H Q (boundaryChords Q)) :=
    ⟨fun o => Quot.inductionOn o fun c => not_isEssential_of_mem_boundaryChords c.2.1 c.2.2⟩
  exact Nat.card_of_isEmpty

/-- The boundary does not cut the surface. -/
theorem eq_of_isRegion_boundaryChords {R : Set P} (h : IsRegion Q (boundaryChords Q) R) :
    R = Q := by
  refine Set.Subset.antisymm h.prop.1 (h.2 ⟨subset_rfl, ?_⟩ h.prop.1)
  rintro a ha b hb _ ⟨x, y, rfl, hxy⟩
  exact hxy.not_crosses ha hb

/-- Faces, arcs and boundary circles: `F + r` has the parity of `k` and is at most `k + 2`. -/
theorem IsPolygonal.faceCount_add_boundaryCount (hQ : IsSurface H Q) (hE : IsPolygonal H Q E) :
    faceCount H Q E + boundaryCount H Q ≤ arcCount H Q E + 2 ∧
      Even (faceCount H Q E + arcCount H Q E + boundaryCount H Q) := by
  have hA := hQ.toIsActing
  have hS := hE.isSystem_boundaryChords hA
  have hB := hE.hasBoundary_boundaryChords
  have hsub := hE.boundaryChords_subset
  have h1 := faceCount_add_le hA hS hE.toIsSystem hB hsub fun r h₁ h₂ h₃ =>
    rel_of_singleOrbit hQ hS hE hsub r h₁ h₃ h₂ fun R R' hR hR' =>
      ⟨1, H.one_mem, by
        simp [eq_of_isRegion_boundaryChords hR, eq_of_isRegion_boundaryChords hR']⟩
  have h2 := faceCount_parity hA hS hE.toIsSystem hB hsub
  rw [arcCount_boundaryChords, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **The genus formula** for any polygonal system. -/
theorem IsPolygonal.two_mul_genus (hQ : IsSurface H Q) (hE : IsPolygonal H Q E) :
    2 * (genus H Q : ℤ) = 2 - eulerChar H Q E - boundaryCount H Q := by
  have h : ∃ E, IsPolygonal H Q E := ⟨E, hE⟩
  obtain ⟨h1, h2⟩ := hE.faceCount_add_boundaryCount hQ
  rw [genus, dif_pos h, h.choose_spec.eulerChar_eq hQ hE]
  obtain ⟨m, hm⟩ := h2
  simp only [eulerChar]
  omega

/-- A turn, a second and a third reach three different corners of different orbits. -/
theorem IsPolygonal.three_mul_faceCount_le (hA : IsActing H Q) (hE : IsPolygonal H Q E) :
    3 * faceCount H Q E ≤ Nat.card (CornerOrbit H Q E) := by
  classical
  have := finite_cornerOrbit hA hE.toIsSystem
  obtain ⟨τ, hτ⟩ := exists_turnPerm hA hE.toIsSystem hE.hasBoundary
  rw [faceCount_eq_cycleCount hA hE.toIsSystem hE.hasBoundary hτ, cycleCount]
  have := Fintype.ofFinite (CornerOrbit H Q E)
  have := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid τ))
  have hsmul : ∀ {c d : P × P} {g : π}, g ∈ H → Relation.ReflTransGen (Turn E) c d →
      Relation.ReflTransGen (Turn E) (g • c.1, g • c.2) (g • d.1, g • d.2) := fun hg h => by
    induction h with
    | refl => exact .refl
    | tail _ ht ih => exact ih.tail (ht.smul hA hE.toIsSystem hg)
  have key : ∀ p : CornerOrbit H Q E, τ p ≠ p ∧ τ (τ p) ≠ p := by
    intro p
    obtain ⟨c, d, hc, hd, htd⟩ := hτ p
    subst hc
    obtain ⟨e, hte⟩ := exists_turn hA hE.toIsSystem hE.hasBoundary d.2
    have hec : IsCorner Q E e := hte.isCorner hE.toIsSystem
    have he : τ (τ (Quot.mk _ c)) = Quot.mk _ ⟨e, hec⟩ :=
      (existsUnique_turnOrbit hA hE.toIsSystem hE.hasBoundary _).unique (hτ _)
        ⟨d, ⟨e, hec⟩, hd, rfl, hte⟩
    have htriv : ∀ g ∈ H, ∀ f, Relation.ReflTransGen (Turn E) c.1 f →
        (g • c.1.1, g • c.1.2) = f → g = 1 := by
      intro g hg f hf hgf
      refine hA.eq_one_of_mapsTo ((hE.finite_cycle c.2).image Prod.fst) hg ⟨c.1, .refl, rfl⟩
        (hE.mem _ _ c.2.1) ?_
      rintro _ ⟨d', hd', rfl⟩
      exact ⟨_, (hgf.symm ▸ hf).trans (hsmul hg hd'), rfl⟩
    constructor
    · intro h
      rw [← hd, cornerOrbit_mk_eq_iff] at h
      obtain ⟨g, hg, hge⟩ := h
      have := htriv g⁻¹ (H.inv_mem hg) d.1 (.single htd) (by simp [← hge])
      simp only [inv_eq_one] at this
      subst this
      simp only [one_smul] at hge
      exact htd.2.2.2.1.ne_left (congrArg Prod.fst hge).symm
    · intro h
      rw [he, cornerOrbit_mk_eq_iff] at h
      obtain ⟨g, hg, hge⟩ := h
      have := htriv g⁻¹ (H.inv_mem hg) e (.trans (.single htd) (.single hte))
        (by simp [← hge])
      simp only [inv_eq_one] at this
      subst this
      simp only [one_smul] at hge
      refine hte.2.2.2.1.ne_right ?_
      rw [htd.1]
      exact (congrArg Prod.fst hge.symm).symm
  have h3 : ∀ q, 3 ≤ (Finset.univ.filter fun p =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p = q).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
      have hs : ({p, τ p, τ (τ p)} : Finset _) ⊆ Finset.univ.filter fun p' =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p' =
            Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
        change Equiv.Perm.SameCycle τ x p
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have h1 : Equiv.Perm.SameCycle τ (τ p) p :=
          Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl τ p)
        rcases hx with rfl | rfl | rfl
        exacts [Equiv.Perm.SameCycle.refl τ _, h1, Equiv.Perm.sameCycle_apply_left.mpr h1]
      refine le_trans ?_ (Finset.card_le_card hs)
      rw [Finset.card_insert_of_notMem (by simp [(key p).1.symm, (key p).2.symm]),
        Finset.card_pair (key (τ p)).1.symm]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc 3 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid τ))
      = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid τ), 3 := by
        simp [mul_comm]
    _ ≤ ∑ q, (Finset.univ.filter fun p =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p = q).card :=
      Finset.sum_le_sum fun q _ => h3 q
    _ = Fintype.card (CornerOrbit H Q E) := (Finset.card_eq_sum_card_fiberwise (by simp)).symm

/-- A corner is a boundary corner or an end of an arc. -/
theorem IsPolygonal.card_cornerOrbit_le (hA : IsActing H Q) (hE : IsPolygonal H Q E) :
    Nat.card (CornerOrbit H Q E) ≤
      Nat.card (CornerOrbit H Q (boundaryChords Q)) + 2 * arcCount H Q E := by
  classical
  have := finite_cornerOrbit hA (hE.isSystem_boundaryChords hA)
  have := finite_cornerOrbit hA hE.toIsSystem
  have := finite_arcOrbit hA hE.toIsSystem
  have := Fintype.ofFinite (ArcOrbit H Q E)
  have hcor : ∀ c : {c : Sym2 P // c ∈ E ∧ IsEssential Q c}, ∀ u v, c.1 = s(u, v) →
      IsCorner Q E (u, v) := fun c u v e => ⟨e ▸ c.2.1, fun h => by
    obtain ⟨z, hz, hb⟩ := c.2.2 u v e
    exact h.2.2.2 z hz hb⟩
  let G : CornerOrbit H Q (boundaryChords Q) ⊕ ArcOrbit H Q E × Bool → CornerOrbit H Q E :=
    Sum.elim (Quot.map (fun c => ⟨c.1, (coarsens_self hE.boundaryChords_subset c.2).1⟩)
      fun _ _ h => h) fun p =>
      Quot.mk _ (if p.2 then ⟨p.1.out.1.out, hcor _ _ _ (Quot.out_eq _).symm⟩
        else ⟨(p.1.out.1.out.2, p.1.out.1.out.1),
          hcor p.1.out _ _ ((Quot.out_eq _).symm.trans Sym2.eq_swap)⟩)
  refine (Nat.card_le_card_of_surjective G ?_).trans (le_of_eq ?_)
  · rintro ⟨⟨⟨u, v⟩, huv, hn⟩⟩
    by_cases hbd : s(u, v) ∈ boundaryChords Q
    · exact ⟨Sum.inl (Quot.mk _ ⟨(u, v), hbd, hn⟩), rfl⟩
    have hes := isEssential_of_notMem hE.toIsSystem hE.hasBoundary_boundaryChords huv hbd
    obtain ⟨g, hg, hgc⟩ := arcOrbit_mk_eq_iff.mp
      (Quot.out_eq (Quot.mk (ChordRel H Q E) ⟨s(u, v), huv, hes⟩))
    set o : ArcOrbit H Q E := Quot.mk (ChordRel H Q E) ⟨s(u, v), huv, hes⟩
    have hgc' : translate g s(o.out.1.out.1, o.out.1.out.2) = s(u, v) := by
      rw [show s(o.out.1.out.1, o.out.1.out.2) = o.out.1 from Quot.out_eq _]
      exact hgc
    rw [translate_mk, Sym2.eq_iff] at hgc'
    rcases hgc' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨Sum.inr (o, true), Quot.sound ⟨g, hg, Prod.ext e1 e2⟩⟩
    · exact ⟨Sum.inr (o, false), Quot.sound ⟨g, hg, Prod.ext e2 e1⟩⟩
  · rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm 2, arcCount]

/-- **The arcs of all systems are bounded in number.** -/
theorem IsSurface.exists_arcCount_bound (hQ : IsSurface H Q) :
    ∃ B, ∀ S, IsSystem H Q S → arcCount H Q S ≤ B := by
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  refine ⟨(Nat.card (CornerOrbit H Q (boundaryChords Q)) - 3 * eulerChar H Q E : ℤ).toNat,
    fun S hS => ?_⟩
  obtain ⟨E', hE', hsub, he⟩ := hS.exists_polygonal hQ hE
  have h1 := arcCount_mono hQ.toIsActing hE'.toIsSystem hsub
  have h2 := hE'.three_mul_faceCount_le hQ.toIsActing
  have h3 := hE'.card_cornerOrbit_le hQ.toIsActing
  simp only [eulerChar] at he ⊢
  omega

end StableMappingClass.Chord
