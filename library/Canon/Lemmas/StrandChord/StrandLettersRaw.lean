/-
The letters of the strands of a glued diagram and of a raw chord set.
-/
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.GlueRules

/-!
# The letters of the strands of a glued diagram

* `StrandChord.Diagram.strandLetters_ofRaw`: the letters of a strand of the diagram of a raw
  chord set are read off the end points of the chord set on the strand, listed from the top.
* `StrandChord.Diagram.strandLetters_glue`: the letters of a glued strand are those of its
  pieces, from the top piece to the bottom one, reversed on the pieces turned upside down.
-/

namespace StrandChord

open ChordDiagram

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The letters of a strand of the diagram of a raw chord set, for a list of the end points on
the strand from the top to the bottom. -/
theorem strandLetters_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (x : ι)
    (l : List (ι × ℕ)) (hmem : ∀ z, z ∈ l ↔ z ∈ Raw.points T ∧ z.1 = x)
    (hsort : l.Pairwise fun z w => w.2 < z.2) :
    (ofRaw T).strandLetters x =
      l.map fun z => (chordsAt T z).image (Sym2.map (Raw.rank (Raw.points T))) := by
  set ρ := Raw.rank (Raw.points T) with hρ
  set D := ofRaw T with hD
  have hD' : D.chords = T.image (Sym2.map ρ) := by
    rw [hD, chords_ofRaw_of_isValid hT, Raw.normalize]
  have h1 : (l.map fun z => (ρ z).2).Pairwise fun a b => b < a := by
    rw [List.pairwise_map]
    refine hsort.imp_of_mem ?_
    intro z w hz hw h
    exact Raw.rank_lt_rank ((hmem w).1 hw).1
      (((hmem w).1 hw).2.trans ((hmem z).1 hz).2.symm) h
  have h2 : (List.range (D.count x)).reverse.Pairwise fun a b => b < a := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hset : ∀ h, h ∈ l.map (fun z => (ρ z).2) ↔ h ∈ (List.range (D.count x)).reverse := by
    intro h
    rw [List.mem_reverse, List.mem_range, ← D.mem_points_iff x h, hD', Raw.points_image,
      Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ((hmem z).1 hz).1, Prod.ext ((hmem z).1 hz).2 rfl⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, (hmem z).2 ⟨hz, congrArg Prod.fst hzx⟩, congrArg Prod.snd hzx⟩
  have heq : l.map (fun z => (ρ z).2) = (List.range (D.count x)).reverse := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm) h1 h2 ?_
    exact (List.perm_ext_iff_of_nodup (h1.imp fun h => h.ne') (h2.imp fun h => h.ne')).2 hset
  rw [strandLetters, ← heq, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have hz' : z ∈ chordPoints T := ((hmem z).1 hz).1
  rw [Function.comp_apply, hD']
  refine Eq.trans ?_ (chordsAt_image (φ := ρ) (Raw.rank_injOn (Raw.points T)) hz')
  exact congrArg _ (Prod.ext ((hmem z).1 hz).2.symm rfl)

/-- An end point of a valid raw chord set lies on exactly one chord. -/
theorem exists_chordsAt_eq_of_isValid {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {z : ι × ℕ} (hz : z ∈ Raw.points T) : ∃ c ∈ T, z ∈ c ∧ chordsAt T z = {c} := by
  obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 hz
  refine ⟨c, hc, hzc, Finset.ext fun c' => ?_⟩
  simp only [chordsAt, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => hT.eq_of_mem h.1 hc h.2 hzc, fun h => h ▸ ⟨hc, hzc⟩⟩

/-- A member of the letters of a strand is the singleton of a chord. -/
theorem exists_eq_singleton_of_mem_strandLetters (D : Diagram ι) {x : ι}
    {L : Finset (Sym2 (ι × ℕ))} (hL : L ∈ D.strandLetters x) : ∃ c ∈ D.chords, L = {c} := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hL
  rw [List.mem_reverse, List.mem_range] at hh
  obtain ⟨c, hc, -, e⟩ :=
    exists_chordsAt_eq_of_isValid D.isValid_chords ((D.mem_points_iff x h).2 hh)
  exact ⟨c, hc, e⟩

/-- The letters of a glued strand: those of its pieces from the top piece to the bottom one,
reversed on turned pieces, and renamed by a map that is injective on letters. -/
theorem strandLetters_glue {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (D : Diagram ι) :
    ∃ F : Finset (Sym2 (ι × ℕ)) → Finset (Sym2 (κ × ℕ)),
      (∀ x y L L', L ∈ D.strandLetters x → L' ∈ D.strandLetters y → F L = F L' → L = L') ∧
        ∀ (c : κ) (g : List ι), (∀ a, a ∈ g ↔ (p a).1 = c) →
          (g.Pairwise fun a b => (p b).2 < (p a).2) →
            (D.glue p r).strandLetters c = (g.flatMap fun a =>
              if r a then (D.strandLetters a).reverse else D.strandLetters a).map F := by
  set M := 2 * D.degree with hM
  set φ := gluePt p r M with hφ
  set T := D.chords.image (Sym2.map φ) with hT
  have hTv : Raw.IsValid T := isValid_image_gluePt hp r D
  set ρ := Raw.rank (Raw.points T) with hρ
  have hinj : Set.InjOn φ (Raw.points D.chords : Set (ι × ℕ)) := fun a ha b hb h =>
    gluePt_injOn hp r (D.snd_lt_two_mul_degree ha) (D.snd_lt_two_mul_degree hb) h
  have hψ : Set.InjOn (ρ ∘ φ) (Raw.points D.chords : Set (ι × ℕ)) :=
    (Raw.rank_injOn _).comp hinj fun a ha => by
      rw [Finset.mem_coe, hT, Raw.points_image]
      exact Finset.mem_image_of_mem _ (Finset.mem_coe.1 ha)
  refine ⟨fun L => L.image (Sym2.map (ρ ∘ φ)), ?_, fun c g hg hdec => ?_⟩
  · intro x y L L' hL hL' h
    obtain ⟨d, hd, rfl⟩ := exists_eq_singleton_of_mem_strandLetters D hL
    obtain ⟨d', hd', rfl⟩ := exists_eq_singleton_of_mem_strandLetters D hL'
    simp only [Finset.image_singleton, Finset.singleton_inj] at h ⊢
    exact Raw.map_injOn hψ hd hd' h
  have hbound : ∀ a h, h < D.count a → h < M := fun a h hh =>
    D.snd_lt_two_mul_degree (x := (a, h)) ((D.mem_points_iff a h).2 hh)
  set pts : ι → List (ι × ℕ) := fun a =>
    (if r a then List.range (D.count a) else (List.range (D.count a)).reverse).map
      fun h => (a, h) with hpts
  have hmpts : ∀ a z, z ∈ pts a ↔ z ∈ Raw.points D.chords ∧ z.1 = a := by
    rintro a ⟨b, h⟩
    rw [D.mem_points_iff b h]
    simp only [hpts, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨h', hh', rfl, rfl⟩
      refine ⟨?_, rfl⟩
      split_ifs at hh' <;> simpa using hh'
    · rintro ⟨hh, rfl⟩
      refine ⟨h, ?_, rfl, rfl⟩
      split_ifs <;> simpa using hh
  have hmem : ∀ z, z ∈ (g.flatMap pts).map φ ↔ z ∈ Raw.points T ∧ z.1 = c := by
    intro z
    rw [hT, Raw.points_image, Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, hwa⟩ := List.mem_flatMap.1 hw
      obtain ⟨hw', rfl⟩ := (hmpts a w).1 hwa
      exact ⟨⟨w, hw', rfl⟩, (hg _).1 ha⟩
    · rintro ⟨⟨w, hw, rfl⟩, hc⟩
      exact ⟨w, List.mem_flatMap.2 ⟨w.1, (hg _).2 hc, (hmpts _ _).2 ⟨hw, rfl⟩⟩, rfl⟩
  have hord : ((g.flatMap pts).map φ).Pairwise fun z w => w.2 < z.2 := by
    rw [List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun a ha => ?_, hdec.imp_of_mem ?_⟩
    · have key : ∀ h h', h < D.count a → h' < D.count a → (if r a then h < h' else h' < h) →
          (φ (a, h')).2 < (φ (a, h)).2 := fun h h' hh hh' hlt =>
        (gluePt_lt_iff hp r (x := (a, h')) (y := (a, h)) (hbound a h' hh') (hbound a h hh)
          rfl).2 (Or.inr ⟨rfl, hlt⟩)
      simp only [hpts, List.pairwise_map]
      by_cases hr : r a = true
      · rw [if_pos hr]
        exact (List.pairwise_lt_range (n := D.count a)).imp_of_mem fun {h h'} hh hh' hlt =>
          key h h' (List.mem_range.1 hh) (List.mem_range.1 hh') (by rwa [if_pos hr])
      · rw [if_neg hr, List.pairwise_reverse]
        exact (List.pairwise_lt_range (n := D.count a)).imp_of_mem fun {h h'} hh hh' hlt =>
          key h' h (List.mem_range.1 hh') (List.mem_range.1 hh) (by rwa [if_neg hr])
    · intro a b ha hb hlt z hz w hw
      obtain ⟨hz', rfl⟩ := (hmpts a z).1 hz
      obtain ⟨hw', rfl⟩ := (hmpts b w).1 hw
      exact (gluePt_lt_iff hp r (D.snd_lt_two_mul_degree hw') (D.snd_lt_two_mul_degree hz')
        (((hg _).1 hb).trans ((hg _).1 ha).symm)).2 (Or.inl hlt)
  rw [glue, strandLetters_ofRaw hTv c _ hmem hord]
  simp only [List.map_map, List.map_flatMap]
  refine List.flatMap_congr fun a ha => ?_
  have hlet : ((if r a then (D.strandLetters a).reverse else D.strandLetters a)) =
      (pts a).map (chordsAt D.chords) := by
    simp only [hpts, List.map_map, strandLetters]
    split_ifs
    · rw [← List.map_reverse, List.reverse_reverse]
      rfl
    · rfl
  rw [hlet]
  simp only [hpts, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have hz' : (a, z) ∈ pts a := List.mem_map_of_mem hz
  simp only [Function.comp_apply]
  rw [hT, chordsAt_image hinj ((hmpts a _).1 hz').1, Finset.image_image, ← Sym2.map_comp]

end Diagram

end StrandChord
