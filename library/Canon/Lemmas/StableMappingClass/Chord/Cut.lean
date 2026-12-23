/-
The genera of the pieces of a cut chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.Additive
import Canon.Lemmas.StableMappingClass.Chord.Genus

/-!
# Cutting and genus

For a system `S` with `k` arcs and pieces `R i`, `i < m`, twice the sum of the genera of the pieces
is `2m + 2g - 2 + r - k - r'`, where `r'` counts the boundary circles of all pieces.  One arc
changes the number of circles by at most one, so a piece that is cut without falling apart loses
at most one handle and two pieces share all of them.  Translated regions have the same genus.

## Main results

* `IsRegionReps.sum_two_mul_genus`, `genus_image`, `genus_cut_region`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S T : Set (Sym2 P)} {R A B : Set P} {x y : P}

/-- The boundary chords separate nothing, so adding them leaves the regions. -/
theorem isRegion_union_boundaryChords :
    IsRegion Q (S ∪ boundaryChords Q) R ↔ IsRegion Q S R := by
  have : (fun R => R ⊆ Q ∧ ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ S ∪ boundaryChords Q, ¬Crosses c s(a, b)) =
      fun R => R ⊆ Q ∧ ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ S, ¬Crosses c s(a, b) := by
    funext R
    refine propext (and_congr_right fun hR => ⟨fun h a ha b hb c hc => h a ha b hb c (Or.inl hc),
      fun h a ha b hb c hc => hc.elim (h a ha b hb c) ?_⟩)
    rintro ⟨u, v, rfl, huv⟩
    exact huv.not_crosses (hR ha) (hR hb)
  rw [IsRegion, this]
  rfl

/-- A system with the boundary chords is a system. -/
theorem IsSystem.union_boundaryChords (hQ : IsSurface H Q) (hS : IsSystem H Q S) :
    IsSystem H Q (S ∪ boundaryChords Q) ∧ HasBoundary Q (S ∪ boundaryChords Q) ∧
      arcCount H Q (S ∪ boundaryChords Q) = arcCount H Q S := by
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  have hbd := hE.isSystem_boundaryChords hQ.toIsActing
  have hU := hS.union hbd fun c hc d hd hcr => by
    obtain ⟨u, v, rfl, huv⟩ := hd
    induction c using Sym2.ind with
    | h p q => exact huv.not_crosses (hS.mem p q hc) (hS.mem_right hc) (crosses_comm.mp hcr)
  refine ⟨hU, hE.hasBoundary_boundaryChords.mono Set.subset_union_right,
    le_antisymm ?_ (arcCount_mono hQ.toIsActing hU Set.subset_union_left)⟩
  have := finite_arcOrbit hQ.toIsActing hS
  refine Nat.card_le_card_of_surjective
    (Quot.map (fun c : {c : Sym2 P // c ∈ S ∧ IsEssential Q c} =>
      (⟨c.1, Or.inl c.2.1, c.2.2⟩ : {c : Sym2 P // c ∈ S ∪ boundaryChords Q ∧ IsEssential Q c}))
      fun _ _ h => h) ?_
  rintro ⟨⟨c, hc | hc, hce⟩⟩
  · exact ⟨Quot.mk _ ⟨c, hc, hce⟩, rfl⟩
  · exact absurd hce (not_isEssential_of_mem_boundaryChords hc)

/-- Representatives of the regions remain so with the boundary chords added. -/
theorem IsRegionReps.union_boundaryChords {ι : Type*} {R : ι → Set P}
    (hR : IsRegionReps H Q S R) : IsRegionReps H Q (S ∪ boundaryChords Q) R :=
  ⟨fun i => isRegion_union_boundaryChords.mpr (hR.isRegion i),
    fun T hT => hR.exists_eq T (isRegion_union_boundaryChords.mp hT), hR.injective⟩

/-- The pieces of a polygonal system in a region. -/
theorem IsRegion.two_mul_genus (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R)
    {E : Set (Sym2 P)} (hE : IsPolygonal H Q E) (hSE : S ⊆ E) :
    2 * (genus (regionGroup H R) R : ℤ) =
      2 - eulerChar (regionGroup H R) R {e ∈ E | ∀ z ∈ e, z ∈ R} -
        faceCount (regionGroup H R) R (boundaryChords R) :=
  (hR.isPolygonal_inter hQ hS hE hSE).two_mul_genus (hR.isSurface hQ hS hE hSE)

/-- **The genera of the pieces**: twice their sum is `2m + 2g - 2 + r - k - r'`. -/
theorem IsRegionReps.sum_two_mul_genus (hQ : IsSurface H Q) (hS : IsSystem H Q S) {ι : Type*}
    [Fintype ι] {R : ι → Set P} (hR : IsRegionReps H Q S R) :
    2 * ∑ i, (genus (regionGroup H (R i)) (R i) : ℤ) =
      2 * (Fintype.card ι : ℤ) + 2 * genus H Q - 2 + boundaryCount H Q - arcCount H Q S -
        faceCount H Q (S ∪ boundaryChords Q) := by
  obtain ⟨hU, hB, hk⟩ := hS.union_boundaryChords hQ
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  obtain ⟨E, hE, hsub, -⟩ := hU.exists_polygonal hQ hE₀
  have hR' := hR.union_boundaryChords
  have h1 := sum_faceCount hQ hU hE.toIsSystem hE.hasBoundary hsub hR'
  have h2 := sum_arcCount hQ hU hE.toIsSystem hsub hR'
  have h3 := sum_faceCount_boundaryChords hQ hU hB hR'
  have hg := hE.two_mul_genus hQ
  simp only [eulerChar] at hg
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ =>
    (hR'.isRegion i).two_mul_genus hQ hU hE hsub]
  simp only [eulerChar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.cast_sum]
  omega

/-- Translated regions have the same genus. -/
theorem genus_image (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R) {g : π}
    (hg : g ∈ H) :
    genus (regionGroup H ((g • ·) '' R)) ((g • ·) '' R) = genus (regionGroup H R) R := by
  classical
  obtain ⟨m, T, hT⟩ := exists_isRegionReps hQ hS
  obtain ⟨i, k, hk, hki⟩ := hT.exists_eq R hR
  have key : ∀ {h : π}, h ∈ H →
      genus (regionGroup H ((h • ·) '' T i)) ((h • ·) '' T i) =
        genus (regionGroup H (T i)) (T i) := by
    intro h hh
    have hT' : IsRegionReps H Q S (Function.update T i ((h • ·) '' T i)) := by
      have hmove : ∀ j, ∃ a ∈ H, (a • ·) '' T j = Function.update T i ((h • ·) '' T i) j := by
        intro j
        by_cases e : j = i
        · subst e
          exact ⟨h, hh, by simp⟩
        · exact ⟨1, H.one_mem, by simp [Function.update_of_ne e]⟩
      refine ⟨fun j => ?_, fun U hU => ?_, fun j l a ha e => ?_⟩
      · obtain ⟨b, hb, e⟩ := hmove j
        exact e ▸ (hT.isRegion j).smul hQ.toIsActing hS hb
      · obtain ⟨j, a, ha, rfl⟩ := hT.exists_eq U hU
        obtain ⟨b, hb, e⟩ := hmove j
        refine ⟨j, a * b⁻¹, H.mul_mem ha (H.inv_mem hb), ?_⟩
        rw [← e, Set.image_image]
        simp [mul_smul]
      · obtain ⟨b, hb, e₁⟩ := hmove j
        obtain ⟨c, hc, e₂⟩ := hmove l
        refine hT.injective j l (c⁻¹ * a * b)
          (H.mul_mem (H.mul_mem (H.inv_mem hc) ha) hb) ?_
        have : (c⁻¹ • ·) '' ((a • ·) '' ((b • ·) '' T j)) = T l := by
          rw [e₁, e, ← e₂, Set.image_image]
          simp
        rw [← this]
        simp [Set.image_image, mul_smul]
    have h1 := hT.sum_two_mul_genus hQ hS
    have h2 := hT'.sum_two_mul_genus hQ hS
    rw [← h2, mul_left_cancel_iff_of_pos two_pos,
      Finset.sum_eq_sum_iff_single (i := i) (Finset.mem_univ i)
        (fun j _ hj => by rw [Function.update_of_ne hj]), Function.update_self] at h1
    exact_mod_cast h1.symm
  have hkg : (g • ·) '' R = ((g * k) • ·) '' T i := by
    rw [← hki, Set.image_image]
    simp [mul_smul]
  rw [hkg, key (H.mul_mem hg hk), ← hki, key hk]

/-- Cutting a surface along one arc: two pieces share the genus, one loses at most one handle. -/
theorem IsRegionReps.genus_le (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hk : arcCount H Q S = 1) {m : ℕ} {R : Fin m → Set P} (hR : IsRegionReps H Q S R) :
    (genus H Q : ℤ) + m ≤ (∑ i, (genus (regionGroup H (R i)) (R i) : ℤ)) + 2 := by
  obtain ⟨hU, -, hkU⟩ := hS.union_boundaryChords hQ
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  have h1 := faceCount_le_add hQ.toIsActing (hE₀.isSystem_boundaryChords hQ.toIsActing) hU
    hE₀.hasBoundary_boundaryChords Set.subset_union_right
  rw [arcCount_boundaryChords, hkU, hk] at h1
  have h2 := hR.sum_two_mul_genus hQ hS
  rw [hk, Fintype.card_fin] at h2
  simp only [boundaryCount] at h2
  omega

/-- **Cutting a region along one orbit of chords.**  If the two sides are translates the genus
drops by at most one; otherwise they share it. -/
theorem genus_cut_region (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    (hST : S ⊆ T) (hne : x ≠ y) (hxy : s(x, y) ∉ S) (hxyT : s(x, y) ∈ T)
    (hess : IsEssential Q s(x, y))
    (horb : ∀ c ∈ T, c ∈ S ∨ ∃ g ∈ H, translate g s(x, y) = c)
    (hR : IsRegion Q S R) (hA : IsRegion Q T A) (hB : IsRegion Q T B) (hAR : A ⊆ R) (hBR : B ⊆ R)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B)
    (hsideB : ∀ z ∈ B, ¬Between x y z) (hsideA : ∀ z ∈ A, ¬Between y x z) :
    ((∃ g ∈ H, (g • ·) '' B = A) →
      genus (regionGroup H R) R ≤ genus (regionGroup H B) B + 1) ∧
    ((∀ g ∈ H, (g • ·) '' B ≠ A) →
      genus (regionGroup H R) R ≤
        genus (regionGroup H B) B + genus (regionGroup H A) A) := by
  have hact := hQ.toIsActing
  obtain ⟨E₀, hE₀⟩ := hQ.exists_polygonal
  obtain ⟨E, hE, hSE, -⟩ := hS.exists_polygonal hQ hE₀
  have hQR := hR.isSurface hQ hS hE hSE
  let T' := {c ∈ T | ∀ z ∈ c, z ∈ R}
  have hT' : IsSystem (regionGroup H R) R T' := hR.isSystem_inter hQ hS hT
  have hxR := hAR hxA
  have hyR := hAR hyA
  have hmem : s(x, y) ∈ T' := ⟨hxyT, fun z hz => by
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [hxR, hyR]⟩
  have horb' : ∀ c ∈ T, c ∉ S → ∃ g ∈ H, translate g s(x, y) = c := fun c hc hcS =>
    (horb c hc).resolve_left hcS
  -- the arcs of the piece
  have hk : arcCount (regionGroup H R) R T' = 1 := by
    have hessR : IsEssential R s(x, y) := by
      intro u v e
      obtain ⟨w, hw, hb⟩ := hess u v e
      refine hR.exists_between hQ hS (e ▸ hxy) ?_ ?_ hw hb
      · rcases Sym2.eq_iff.mp e with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> assumption
      · rcases Sym2.eq_iff.mp e with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> assumption
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun o o' => ?_⟩, ⟨Quot.mk _ ⟨_, hmem, hessR⟩⟩⟩
    suffices h : ∀ o : ArcOrbit (regionGroup H R) R T', o = Quot.mk _ ⟨_, hmem, hessR⟩ by
      rw [h o, h o']
    rintro ⟨⟨c, ⟨hcT, hcR⟩, hce⟩⟩
    by_cases hcS : c ∈ S
    · induction c using Sym2.ind with
      | h u v =>
        obtain ⟨z, hz, hb⟩ := hce u v rfl
        obtain ⟨z', hz', hb'⟩ := hce v u Sym2.eq_swap
        exact absurd (crosses_mk.mpr (Or.inl ⟨hb, hb'⟩)) (hR.unseparated hz hz' _ hcS)
    · obtain ⟨g, hg, rfl⟩ := horb' c hcT hcS
      exact (Quot.sound ⟨g, hR.mem_regionGroup_of_notMem hact hS hg hne hxy hxR hyR
        (hcR _ (Sym2.mem_mk_left _ _)) (hcR _ (Sym2.mem_mk_right _ _)), rfl⟩).symm
  -- the regions of the piece
  have hA' := hR.isRegion_inter hQ hS hT hST hA hAR
  have hB' := hR.isRegion_inter hQ hS hT hST hB hBR
  have hcov : ∀ U, IsRegion R T' U →
      ∃ g ∈ regionGroup H R, (g • ·) '' A = U ∨ (g • ·) '' B = U := by
    intro U hU
    have hUQ := hR.isRegion_of_inter hQ hS hT hST hU
    obtain ⟨g, hg, hgx, hgy⟩ :=
      hR.exists_smul_mem hQ hS hT horb' hxyT hxy hess hxR hyR hUQ hU.subset
    have hV := hUQ.smul hact hT (H.inv_mem hg.1)
    have hxV : x ∈ (g⁻¹ • ·) '' U := ⟨_, hgx, inv_smul_smul g x⟩
    have hyV : y ∈ (g⁻¹ • ·) '' U := ⟨_, hgy, inv_smul_smul g y⟩
    have himg : (g • ·) '' ((g⁻¹ • ·) '' U) = U := by simp [Set.image_image]
    refine ⟨g, hg, ?_⟩
    by_cases h : ∀ z ∈ (g⁻¹ • ·) '' U, ¬Between x y z
    · right
      rw [hB.eq_of_side hV hne hxB hyB hxV hyV hsideB h, himg]
    · left
      push Not at h
      obtain ⟨w, hw, hwb⟩ := h
      have h' : ∀ z ∈ (g⁻¹ • ·) '' U, ¬Between y x z := fun z hz hzb =>
        hV.unseparated hz hw _ hxyT (crosses_mk.mpr (by grind [Linked, Between]))
      rw [hA.eq_of_side hV hne.symm hyA hxA hyV hxV hsideA h', himg]
  constructor
  · rintro ⟨g, hg, hgBA⟩
    have hgR : g ∈ regionGroup H R :=
      IsRegion.mem_regionGroup_of_image_eq hg (hA.eq_of_superset hQ hT (hR.smul hact hS hg) hR
        (hgBA ▸ Set.image_mono hBR) hAR)
    have hreps : IsRegionReps (regionGroup H R) R T' (fun _ : Fin 1 => B) := by
      refine ⟨fun _ => hB', fun U hU => ?_, fun i j _ _ _ => Subsingleton.elim i j⟩
      obtain ⟨k, hk, h | h⟩ := hcov U hU
      · refine ⟨0, k * g, mul_mem hk hgR, ?_⟩
        rw [← h, ← hgBA, Set.image_image]
        simp [mul_smul]
      · exact ⟨0, k, hk, h⟩
    have := hreps.genus_le hQR hT' hk
    simp only [Finset.univ_unique, Finset.sum_singleton,
      IsRegion.regionGroup_regionGroup hQ hS hT hR hB hBR] at this
    push_cast at this
    omega
  · intro hno
    have hreps : IsRegionReps (regionGroup H R) R T' ![B, A] := by
      refine ⟨Fin.forall_fin_two.mpr ⟨hB', hA'⟩, fun U hU => ?_, fun i j g hg e => ?_⟩
      · obtain ⟨k, hk, h | h⟩ := hcov U hU
        · exact ⟨1, k, hk, by simpa using h⟩
        · exact ⟨0, k, hk, by simpa using h⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd e (hno g hg.1)
        · refine absurd ?_ (hno g⁻¹ (H.inv_mem hg.1))
          simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one] at e
          rw [← e, Set.image_image]
          simp
        · rfl
    have := hreps.genus_le hQR hT' hk
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      IsRegion.regionGroup_regionGroup hQ hS hT hR hB hBR,
      IsRegion.regionGroup_regionGroup hQ hS hT hR hA hAR] at this
    push_cast at this
    omega

end StableMappingClass.Chord
