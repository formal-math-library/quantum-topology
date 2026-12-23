/-
The complex of arcs joining two gaps of one region as a complex of chords of that region.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Chains
import Canon.Lemmas.StableMappingClass.ArcComplex.Loops
import Canon.Lemmas.StableMappingClass.Chord.RegionCorner
import Canon.Lemmas.StableMappingClass.Connectivity.Nonseparating

/-!
# Systems of arcs at two gaps of a region

For a system `ρ` and two gaps of a region `R` the arcs outside `ρ` that join the gaps correspond to
the orbits, under the group of `R`, of the simple essential chords outside `ρ` between points of
`R` over the gaps, and crossing is the same.  Acyclicity of the complex of chord orbits passes to
the complex of systems of arcs.

## Main definitions

* `regionFamily`: the chords of a region between points over two gaps.

## Main results

* `acyclic_allSystems_of_loopFaces`: the transfer of acyclicity.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}

/-- The simple chords of the region, essential on the surface and outside the system, from a
point over `c₀` to a point over `c₁`. -/
def regionFamily (ρ : Finset (arcData hS).Arc) (R : Set P) (c₀ c₁ : (arcData hS).Gap) :
    Set (Sym2 P) :=
  {c | ∃ x y, c = s(x, y) ∧ IsOver ρ R c₀ x ∧ IsOver ρ R c₁ y ∧ x ≠ y ∧
    IsSimple (regionGroup H R) c ∧ IsEssential Q c ∧ c ∉ chordsOf ρ}

variable {ρ : Finset (arcData hS).Arc} {R : Set P} {c₀ c₁ : (arcData hS).Gap} {c : Sym2 P}

/-- The chords of the family are chords of arcs. -/
theorem isArcChord_of_mem_regionFamily (hρ : (arcData hS).IsSystem ρ)
    (hR : IsRegion Q (chordsOf ρ) R) (hc : c ∈ regionFamily ρ R c₀ c₁) : IsArcChord H Q c := by
  obtain ⟨x, y, rfl, hx, hy, hne, hsim, hess, -⟩ := hc
  refine ⟨hess, fun z hz => hR.subset ?_, by simpa using hne, fun h hh hcr => ?_⟩
  · rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [hx.mem, hy.mem]
  refine hsim h (IsRegion.mem_regionGroup_of_image_eq hh ?_) (crosses_comm.mp hcr)
  exact (hR.smul hS.toIsActing (isSystem_chordsOf hS hρ) hh).eq_of_linked hR ⟨_, hx.mem, rfl⟩
    ⟨_, hy.mem, rfl⟩ hx.mem hy.mem (crosses_mk.1 hcr)

/-- An arc through a chord of the family contains the chord orbits of the region that it meets. -/
theorem chordOrbit_subset_arc {v : (arcData hS).Arc} (hc : c ∈ v.1) :
    chordOrbit (regionGroup H R) c ⊆ v.1 := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨d, hd⟩ := v.2
  rw [← hd] at hc ⊢
  obtain ⟨g, hg, rfl⟩ := hc
  exact ⟨k * g, H.mul_mem hk.1 hg, translate_mul k g _⟩

/-- The vertices of the two complexes correspond: an arc contains one orbit of the family at
most. -/
theorem chordOrbit_eq_of_mem_arc (hρ : (arcData hS).IsSystem ρ)
    (hR : IsRegion Q (chordsOf ρ) R) {v : (arcData hS).Arc} {e : Sym2 P}
    (hc : c ∈ regionFamily ρ R c₀ c₁) (he : e ∈ regionFamily ρ R c₀ c₁) (hcv : c ∈ v.1)
    (hev : e ∈ v.1) : chordOrbit (regionGroup H R) c = chordOrbit (regionGroup H R) e := by
  obtain ⟨g, hg, hge⟩ := exists_translate_of_mem_arc hcv hev
  obtain ⟨x, y, rfl, hx, hy, hne, -, -, hnot⟩ := hc
  obtain ⟨x', y', rfl, hx', hy', -⟩ := he
  refine (chordOrbit_eq_of_mem ⟨g, ?_, hge⟩).symm
  rcases Sym2.eq_iff.mp hge with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2
  · exact IsRegion.mem_regionGroup_of_notMem hS.toIsActing (isSystem_chordsOf hS hρ) hR hg hne
      hnot hx.mem hy.mem (e1 ▸ hx'.mem) (e2 ▸ hy'.mem)
  · exact IsRegion.mem_regionGroup_of_notMem hS.toIsActing (isSystem_chordsOf hS hρ) hR hg hne
      hnot hx.mem hy.mem (e1 ▸ hy'.mem) (e2 ▸ hx'.mem)

open Classical in
/-- **Transfer.**  If the complex of systems of the region family is acyclic, so is the complex
of systems of arcs at the two gaps. -/
theorem acyclic_allSystems_of_loopFaces {gen : Set P → ℕ} {hgen : IsRegionGenus H Q gen}
    {hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B} (hρ : (arcData hS).IsSystem ρ)
    (hR : IsRegion Q (chordsOf ρ) R) (h₀ : (arcData hS).IsGap ρ c₀)
    (h₁ : (arcData hS).IsGap ρ c₁) (hreg : setOrbit H (gapSet ρ c₀) = setOrbit H R) {m : ℕ}
    (h : StableMappingClass.Acyclic (loopFaces (regionGroup H R) (regionFamily ρ R c₀ c₁)) m) :
    StableMappingClass.Acyclic ((arcModel hS hgen hbound).allSystems ρ {c₀} {c₁}) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact StableMappingClass.Acyclic.acyclic_zero _
  set K := regionGroup H R
  set Ok := regionFamily ρ R c₀ c₁
  -- the arc of a chord of the family
  have key : ∀ c ∈ Ok, ∃ v : (arcData hS).Arc, c ∈ v.1 ∧ v ∉ ρ ∧
      (arcData hS).IsSystem (insert v ρ) ∧ ∃ d, (arcData hS).arc d = v ∧
        (arcData hS).gapOf ρ d = c₀ ∧ (arcData hS).gapOf ρ ((arcData hS).rev d) = c₁ := by
    intro c hc
    have harc := isArcChord_of_mem_regionFamily hρ hR hc
    obtain ⟨x, y, rfl, hx, hy, -, -, -, hnot⟩ := hc
    exact exists_arc_of_chord hρ hR h₀ h₁ hx hy harc hnot
  obtain ⟨A, hA⟩ := StableMappingClass.Acyclic.exists_vertex h hm ⟨by simp, by simp⟩
  obtain ⟨cA, hcA, -⟩ := hA.1 A (Finset.mem_singleton_self A)
  have : Nonempty (arcData hS).Arc := ⟨(key cA hcA).choose⟩
  let φ : Set (Sym2 P) → (arcData hS).Arc := fun A =>
    Classical.epsilon fun v => A ⊆ v.1 ∧ A.Nonempty
  have hφ : ∀ c ∈ Ok, ∀ v : (arcData hS).Arc, c ∈ v.1 → φ (chordOrbit K c) = v := by
    intro c hc v hv
    have hex : ∃ w : (arcData hS).Arc, chordOrbit K c ⊆ w.1 ∧ (chordOrbit K c).Nonempty :=
      ⟨v, chordOrbit_subset_arc hv, c, self_mem_chordOrbit c⟩
    exact arc_eq_of_mem ((Classical.epsilon_spec hex).1 (self_mem_chordOrbit c)) hv
  -- an arc at the gaps has a chord in the family
  have back : ∀ v : (arcData hS).Arc, v ∉ ρ → (arcData hS).IsSystem (insert v ρ) →
      (∃ d, (arcData hS).arc d = v ∧ (arcData hS).gapOf ρ d = c₀ ∧
        (arcData hS).gapOf ρ ((arcData hS).rev d) = c₁) → ∃ c ∈ Ok, c ∈ v.1 := by
    intro v hv hs hj
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_chord_of_joins hρ hR hreg hv hs hj
    have harc := isArcChord_of_mem_arc hxy
    refine ⟨_, ⟨x, y, rfl, hx, hy, by simpa using harc.2.2.1,
      fun g hg hcr => harc.2.2.2 g hg.1 (crosses_comm.mp hcr), harc.1, ?_⟩, hxy⟩
    rintro ⟨w, hw, hxw⟩
    exact hv (arc_eq_of_mem hxy hxw ▸ hw)
  -- crossing is the same
  have compat : ∀ c ∈ Ok, ∀ e ∈ Ok, ∀ v w : (arcData hS).Arc, c ∈ v.1 → e ∈ w.1 →
      ((arcData hS).Compat v w ↔
        ∀ p ∈ chordOrbit K c, ∀ q ∈ chordOrbit K e, ¬Crosses p q) := by
    intro c hc e he v w hv hw
    obtain ⟨x, y, rfl, hx, hy, -⟩ := hc
    obtain ⟨x', y', rfl, hx', hy', -⟩ := he
    rw [compat_iff_of_mem hρ hR hx.mem hy.mem hx'.mem hy'.mem hv hw]
    constructor
    · rintro hall _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩ hcr
      have hk' := K.mul_mem (K.inv_mem hg) hk
      have hA : IsActing K R := hR.isActing hS.toIsActing
      rw [← mul_inv_cancel_left g k, translate_mul, translate_mk (g⁻¹ * k),
        hA.crosses_translate_iff hg hx.mem hy.mem (hA.smul_mem _ hk' x' hx'.mem)
          (hA.smul_mem _ hk' y' hy'.mem)] at hcr
      exact hall _ hk' (crosses_mk.1 hcr)
    · exact fun hall k hk hl =>
        hall _ (self_mem_chordOrbit _) _ ⟨k, hk, rfl⟩ (crosses_mk.2 hl)
  have himage : (arcModel hS hgen hbound).allSystems ρ {c₀} {c₁} =
      Finset.image φ '' loopFaces K Ok := by
    refine Set.ext fun (τ : Finset (arcData hS).Arc) => ⟨?_, ?_⟩
    · rintro ⟨hdisj, hsys, hjoin⟩
      have hv : ∀ v ∈ τ, ∃ c ∈ Ok, c ∈ v.1 := fun v hv => back v
        (fun hvρ => Finset.disjoint_left.1 hdisj hv hvρ)
        (fun a ha b hb => hsys a ((Finset.mem_insert.1 ha).elim
            (fun e => e ▸ Finset.mem_union_right _ hv) (fun h => Finset.mem_union_left _ h)) b
            ((Finset.mem_insert.1 hb).elim
              (fun e => e ▸ Finset.mem_union_right _ hv) (fun h => Finset.mem_union_left _ h)))
        (by
          obtain ⟨d, hd, h0, h1⟩ := hjoin v hv
          exact ⟨d, hd, Finset.mem_singleton.1 h0, Finset.mem_singleton.1 h1⟩)
      choose r hrOk hr using hv
      refine ⟨τ.attach.image fun v => chordOrbit K (r v.1 v.2), ⟨fun B hB => ?_, ?_⟩, ?_⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hB
        exact ⟨_, hrOk _ _, rfl⟩
      · intro B hB B' hB'
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hB
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hB'
        rcases eq_or_ne v w with rfl | hne
        · rintro p ⟨g, hg, rfl⟩ q ⟨k, hk, rfl⟩
          obtain ⟨x, y, e, hx, hy, -, hsim, -⟩ := hrOk v.1 v.2
          rw [e] at hsim ⊢
          have hk' := K.mul_mem (K.inv_mem hg) hk
          have hA : IsActing K R := hR.isActing hS.toIsActing
          rw [← mul_inv_cancel_left g k, translate_mul, translate_mk (g⁻¹ * k),
            hA.crosses_translate_iff hg hx.mem hy.mem (hA.smul_mem _ hk' x hx.mem)
              (hA.smul_mem _ hk' y hy.mem)]
          exact hsim _ hk'
        · exact (compat _ (hrOk _ _) _ (hrOk _ _) _ _ (hr _ _) (hr _ _)).1
            (hsys _ (Finset.mem_union_right _ v.2) _ (Finset.mem_union_right _ w.2)
              fun e => hne (Subtype.ext e))
      · ext v
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          rw [hφ _ (hrOk w hw) w (hr w hw)]
          exact hw
        · intro hv
          exact ⟨_, ⟨v, hv, rfl⟩, hφ _ (hrOk v hv) v (hr v hv)⟩
    · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
      have hv : ∀ B ∈ s, ∃ c ∈ Ok, B = chordOrbit K c ∧ c ∈ (φ B).1 ∧ φ B ∉ ρ ∧
          (arcData hS).IsSystem (insert (φ B) ρ) ∧
          (arcModel hS hgen hbound).Joins ρ {c₀} {c₁} (φ B) := by
        intro B hB
        obtain ⟨c, hc, rfl⟩ := hs₁ B hB
        obtain ⟨v, hcv, hvn, hvs, d, hd, hd0, hd1⟩ := key c hc
        rw [hφ c hc v hcv]
        exact ⟨c, hc, rfl, hcv, hvn, hvs, d, hd, Finset.mem_singleton.2 hd0,
          Finset.mem_singleton.2 hd1⟩
      refine ⟨Finset.disjoint_left.2 fun v hv' => ?_, fun a ha b hb hab => ?_, fun v hv' => ?_⟩
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hv'
        exact (hv B hB).choose_spec.2.2.2.1
      · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hρ a ha b hb hab
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hb
          exact (hv B hB).choose_spec.2.2.2.2.1 a (Finset.mem_insert_of_mem ha) _
            (Finset.mem_insert_self _ _) hab
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
          exact (hv B hB).choose_spec.2.2.2.2.1 _ (Finset.mem_insert_self _ _) b
            (Finset.mem_insert_of_mem hb) hab
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hb
          obtain ⟨c, hc, rfl, hcv, -⟩ := hv B hB
          obtain ⟨e, he, rfl, hev, -⟩ := hv B' hB'
          exact (compat c hc e he _ _ hcv hev).2 (hs₂ _ hB _ hB')
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hv'
        exact (hv B hB).choose_spec.2.2.2.2.2
  have hinj : Set.InjOn φ {B | ∃ s ∈ loopFaces K Ok, B ∈ s} := by
    rintro B ⟨s, hs, hB⟩ B' ⟨s', hs', hB'⟩ heq
    obtain ⟨c, hc, rfl⟩ := hs.1 B hB
    obtain ⟨e, he, rfl⟩ := hs'.1 B' hB'
    obtain ⟨v, hcv, -⟩ := key c hc
    obtain ⟨w, hew, -⟩ := key e he
    rw [hφ c hc v hcv, hφ e he w hew] at heq
    exact chordOrbit_eq_of_mem_arc hρ hR hc he hcv (heq ▸ hew)
  rw [himage]
  exact StableMappingClass.Acyclic.image h hinj

end StableMappingClass.Chord
