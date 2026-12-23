/-
Removing and adding bad simplices.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Join
import Mathlib.Data.Finset.Max

/-!
# Bad simplices

Let `Bad` be a family of nonempty finite vertex sets such that the union of two bad faces in a
simplex of `K` is bad. The good subcomplex of `K` consists of the faces with no bad face inside.
For a bad face `σ`, its good link consists of the `τ` disjoint from `σ` with `σ ∪ τ` a face all of
whose bad faces lie in `σ`.

* `Acyclic.good`: if `K` is `d`-acyclic and the good link of every bad `p`-simplex is
  `(d - p)`-acyclic, the good subcomplex is `d`-acyclic.
* `Acyclic.of_good`: if the good subcomplex is `d`-acyclic and the good link of every bad
  `p`-simplex is `(d - p - 1)`-acyclic, then `K` is `d`-acyclic.

In lengths, with `c = p + 1` vertices and `m = d + 2`, the bounds read `m + 1 - c` and `m - c`.
-/

namespace StableMappingClass.Acyclic

variable {V : Type*} [DecidableEq V]

/-- The link of a face `σ` in a family `K`. -/
def link (K : Set (Finset V)) (σ : Finset V) : Set (Finset V) :=
  {τ | Disjoint σ τ ∧ σ ∪ τ ∈ K}

/-- The good subcomplex: the faces that contain no bad face. -/
def goodFaces (K Bad : Set (Finset V)) : Set (Finset V) :=
  {s ∈ K | ∀ b ∈ Bad, ¬ b ⊆ s}

/-- The good link of a bad face: the link faces that create no further bad face. -/
def goodLink (K Bad : Set (Finset V)) (σ : Finset V) : Set (Finset V) :=
  {τ | τ ∈ link K σ ∧ ∀ b ∈ Bad, b ⊆ σ ∪ τ → b ⊆ σ}

/-- The faces all of whose bad faces belong to `S`. -/
def badWithin (K Bad : Set (Finset V)) (S : Finset (Finset V)) : Set (Finset V) :=
  {s ∈ K | ∀ b ∈ Bad, b ⊆ s → b ∈ S}

/-- The link of a face in a complex is a complex. -/
theorem isLowerSet_link {K : Set (Finset V)} (hK : IsLowerSet K) (σ : Finset V) :
    IsLowerSet (link K σ) := fun _ _ hts hs =>
  ⟨hs.1.mono_right hts, hK (Finset.union_subset_union_right hts) hs.2⟩

/-- The good link is a complex. -/
theorem isLowerSet_goodLink {K : Set (Finset V)} (hK : IsLowerSet K) (Bad : Set (Finset V))
    (σ : Finset V) : IsLowerSet (goodLink K Bad σ) := fun _ _ hts hs =>
  ⟨isLowerSet_link hK σ hts hs.1,
    fun b hb hbt => hs.2 b hb (hbt.trans (Finset.union_subset_union_right hts))⟩

omit [DecidableEq V] in
/-- The faces with bad faces within a given set form a complex. -/
theorem isLowerSet_badWithin {K : Set (Finset V)} (hK : IsLowerSet K) (Bad : Set (Finset V))
    (S : Finset (Finset V)) : IsLowerSet (badWithin K Bad S) := fun _ _ hts hs =>
  ⟨hK hts hs.1, fun b hb hbt => hs.2 b hb (hbt.trans hts)⟩

omit [DecidableEq V] in
/-- With no bad face allowed, one gets the good subcomplex. -/
theorem badWithin_empty (K Bad : Set (Finset V)) : badWithin K Bad ∅ = goodFaces K Bad := by
  ext s; simp [badWithin, goodFaces]

section Step

variable {K Bad : Set (Finset V)} {S : Finset (Finset V)} {σ : Finset V}

/-- The closed star of a bad face in the good link. -/
def badStar (K Bad : Set (Finset V)) (σ : Finset V) : Set (Finset V) :=
  joinFaces (· ∈ σ) {s | s ⊆ σ} (goodLink K Bad σ)

/-- The closed star of a bad face is a complex. -/
theorem isLowerSet_badStar (hK : IsLowerSet K) : IsLowerSet (badStar K Bad σ) :=
  isLowerSet_joinFaces _ (fun _ _ hts hs => hts.trans hs) (isLowerSet_goodLink hK Bad σ)

/-- Adding a maximal bad face adds its closed star. -/
theorem badWithin_insert (hK : IsLowerSet K)
    (hunion : ∀ a ∈ Bad, ∀ b ∈ Bad, a ∪ b ∈ K → a ∪ b ∈ Bad)
    (hdown : ∀ b ∈ Bad, b ⊂ σ → b ∈ S) (hmax : ∀ b ∈ S, ¬ σ ⊂ b) (hσ : σ ∈ Bad) :
    badWithin K Bad (insert σ S) = badWithin K Bad S ∪ badStar K Bad σ := by
  ext s
  have hsplit : σ ∪ s.filter (fun v => v ∉ σ) = σ ∪ s := by ext v; simp; tauto
  constructor
  · rintro ⟨hs, hb⟩
    by_cases hσs : σ ⊆ s
    · refine Or.inr ⟨fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
      refine ⟨⟨Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_filter.1 hv').2 hv, ?_⟩, ?_⟩
      · rwa [hsplit, Finset.union_eq_right.2 hσs]
      · intro b hbB hbs
        rw [hsplit, Finset.union_eq_right.2 hσs] at hbs
        have hu := hunion σ hσ b hbB (hK (Finset.union_subset hσs hbs) hs)
        rcases Finset.mem_insert.1 (hb _ hu (Finset.union_subset hσs hbs)) with h | h
        · exact Finset.union_eq_left.1 h
        · by_contra hne
          refine hmax _ h (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun e => ?_⟩)
          exact hne (Finset.union_eq_left.1 e.symm)
    · refine Or.inl ⟨hs, fun b hbB hbs => ?_⟩
      rcases Finset.mem_insert.1 (hb b hbB hbs) with rfl | h
      · exact absurd hbs hσs
      · exact h
  · rintro (⟨hs, hb⟩ | ⟨-, ⟨-, hs⟩, hb⟩)
    · exact ⟨hs, fun b hbB hbs => Finset.mem_insert_of_mem (hb b hbB hbs)⟩
    · rw [hsplit] at hs hb
      refine ⟨hK Finset.subset_union_right hs, fun b hbB hbs => ?_⟩
      have hbσ := hb b hbB (hbs.trans Finset.subset_union_right)
      rcases eq_or_ne b σ with rfl | hne
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (hdown b hbB (Finset.ssubset_iff_subset_ne.2 ⟨hbσ, hne⟩))

/-- The closed star of a bad face meets the previous faces in the join of its boundary with its
good link. -/
theorem badWithin_inter (hK : IsLowerSet K) (hdown : ∀ b ∈ Bad, b ⊂ σ → b ∈ S)
    (hσS : σ ∉ S) (hσ : σ ∈ Bad) :
    badWithin K Bad S ∩ badStar K Bad σ =
      joinFaces (· ∈ σ) {s | s ⊂ σ} (goodLink K Bad σ) := by
  ext s
  have hsplit : σ ∪ s.filter (fun v => v ∉ σ) = σ ∪ s := by ext v; simp; tauto
  constructor
  · rintro ⟨⟨-, hb⟩, hsub, hlink⟩
    refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hσS (hb σ hσ ?_)⟩, hlink⟩
    rw [← e]
    exact Finset.filter_subset _ _
  · rintro ⟨hsub, hlink⟩
    refine ⟨⟨?_, fun b hbB hbs => ?_⟩, Finset.Subset.trans hsub.1 (Finset.Subset.refl σ), hlink⟩
    · exact hK Finset.subset_union_right (hsplit ▸ hlink.1.2)
    · have hbσ : b ⊆ σ := hlink.2 b hbB (by rw [hsplit]; exact hbs.trans Finset.subset_union_right)
      refine hdown b hbB (Finset.ssubset_iff_subset_ne.2 ⟨hbσ, fun e => ?_⟩)
      refine (hsub : _ ⊂ σ).ne (Finset.Subset.antisymm (fun v hv => hsub.1 hv) fun v hv => ?_)
      exact Finset.mem_filter.2 ⟨hbs (e ▸ hv), hv⟩

/-- The boundary of a bad face joined with its good link. -/
theorem acyclic_boundary_join (hK : IsLowerSet K) {r : ℕ}
    (h : Acyclic (goodLink K Bad σ) r) :
    Acyclic (joinFaces (· ∈ σ) {s | s ⊂ σ} (goodLink K Bad σ)) (σ.card - 1 + r) :=
  join _ (fun _ _ hts hs => lt_of_le_of_lt hts hs) (isLowerSet_goodLink hK Bad σ)
    (fun _ hs _ hv => hs.1 hv)
    (fun _ hs _ hv hvσ => Finset.disjoint_left.1 hs.1.1 hvσ hv)
    (acyclic_simplexBoundary σ) h

end Step

/-- A finite set of bad faces lies in one that is closed under bad subfaces. -/
theorem exists_closed_bad (Bad : Set (Finset V)) (F : Finset (Finset V)) :
    ∃ S : Finset (Finset V), (↑S : Set (Finset V)) ⊆ Bad ∧
      (∀ a ∈ S, ∀ b ∈ Bad, b ⊆ a → b ∈ S) ∧ ∀ a ∈ F, ∀ b ∈ Bad, b ⊆ a → b ∈ S := by
  classical
  refine ⟨(F.biUnion Finset.powerset).filter (· ∈ Bad),
    fun b hb => (Finset.mem_filter.1 hb).2, fun a ha b hb hba => ?_, fun a ha b hb hba => ?_⟩
  · obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 ha).1
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
      ⟨c, hc, Finset.mem_powerset.2 (hba.trans (Finset.mem_powerset.1 hac))⟩, hb⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_powerset.2 hba⟩, hb⟩

/-- **Removing bad simplices.** If `K` is acyclic to length `m` and the good link of every bad
face with `c` vertices is acyclic to length `m + 1 - c`, the good subcomplex is acyclic to
length `m`. -/
theorem good {K Bad : Set (Finset V)} {m : ℕ} (hK : IsLowerSet K)
    (hne : ∀ b ∈ Bad, b.Nonempty)
    (hunion : ∀ a ∈ Bad, ∀ b ∈ Bad, a ∪ b ∈ K → a ∪ b ∈ Bad) (hKm : Acyclic K m)
    (hlink : ∀ σ ∈ Bad, σ ∈ K → Acyclic (goodLink K Bad σ) (m + 1 - σ.card)) :
    Acyclic (goodFaces K Bad) m := by
  classical
  intro k hk z hz hbd
  obtain ⟨y, hy, hyz⟩ := hKm k hk z (chainsOn_mono (fun _ hs => hs.1) _ hz) hbd
  obtain ⟨S, hS, hdown, hyS⟩ := exists_closed_bad Bad (y.support.image List.toFinset)
  have hy' : y ∈ chainsOn (badWithin K Bad S) (k + 1) := mem_chainsOn.2 fun l hl =>
    ⟨(of_mem_support hy hl).1, (of_mem_support hy hl).2,
      fun b hb hbs => hyS _ (Finset.mem_image_of_mem _ hl) b hb hbs⟩
  clear hy hyS
  induction S using Finset.strongInduction generalizing y with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨y, by rwa [badWithin_empty] at hy', hyz⟩
    obtain ⟨σ, hσS, hmax⟩ := S.exists_maximal hne'
    have hσ : σ ∈ Bad := hS hσS
    have hdownσ : ∀ b ∈ Bad, b ⊂ σ → b ∈ S.erase σ := fun b hb hbσ =>
      Finset.mem_erase.2 ⟨hbσ.ne, hdown σ hσS b hb hbσ.subset⟩
    have hmaxσ : ∀ b ∈ S.erase σ, ¬ σ ⊂ b := fun b hb hσb =>
      hσb.2 (hmax (Finset.mem_of_mem_erase hb) hσb.subset)
    have hins := badWithin_insert hK hunion hdownσ hmaxσ hσ
    rw [Finset.insert_erase hσS] at hins
    have hcard := (hne σ hσ).card_pos
    have hI : Acyclic (badWithin K Bad (S.erase σ) ∩ badStar K Bad σ) m := by
      rw [badWithin_inter hK hdownσ (Finset.notMem_erase σ S) hσ]
      by_cases hσK : σ ∈ K
      · exact (acyclic_boundary_join hK (hlink σ hσ hσK)).mono (by omega)
      · intro j _ u hu _
        refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero]
        refine (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun l hl => ?_)).symm
        exact hσK (hK Finset.subset_union_left (of_mem_support hu hl).2.2.1.2)
    rw [hins] at hy'
    have hsub : goodFaces K Bad ⊆ badWithin K Bad (S.erase σ) := fun s hs =>
      ⟨hs.1, fun b hb hbs => absurd hbs (hs.2 b hb)⟩
    obtain ⟨x, hx, hxz⟩ := exists_bd_of_union (isLowerSet_badWithin hK Bad _)
      (isLowerSet_badStar hK) hI hk (chainsOn_mono hsub _ hz) hy' hyz
    exact ih (S.erase σ) (Finset.erase_ssubset hσS) x hxz
      (fun b hb => hS (Finset.mem_of_mem_erase hb))
      (fun a ha b hb hba => Finset.mem_erase.2 ⟨by
          rintro rfl
          have ha' := Finset.mem_erase.1 ha
          exact hmaxσ a ha (Finset.ssubset_iff_subset_ne.2 ⟨hba, ha'.1.symm⟩),
        hdown a (Finset.mem_of_mem_erase ha) b hb hba⟩) hx

/-- **Adding bad simplices.** If the good subcomplex is acyclic to length `m` and the good link
of every bad face with `c` vertices is acyclic to length `m - c`, the whole complex is acyclic to
length `m`. -/
theorem of_good {K Bad : Set (Finset V)} {m : ℕ} (hK : IsLowerSet K)
    (hne : ∀ b ∈ Bad, b.Nonempty)
    (hunion : ∀ a ∈ Bad, ∀ b ∈ Bad, a ∪ b ∈ K → a ∪ b ∈ Bad)
    (hgood : Acyclic (goodFaces K Bad) m)
    (hlink : ∀ σ ∈ Bad, σ ∈ K → Acyclic (goodLink K Bad σ) (m - σ.card)) :
    Acyclic K m := by
  classical
  intro k hk z hz hbd
  obtain ⟨S, hS, hdown, hzS⟩ := exists_closed_bad Bad (z.support.image List.toFinset)
  obtain ⟨S', hS', hdown', hsub⟩ : ∃ S' : Finset (Finset V), (∀ b ∈ S', b ∈ Bad ∧ b ∈ K) ∧
      (∀ a ∈ S', ∀ b ∈ Bad, b ⊆ a → b ∈ S') ∧ ∀ b ∈ S, b ∈ K → b ∈ S' :=
    ⟨S.filter (· ∈ K), fun b hb => ⟨hS (Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩,
      fun a ha b hb hba => Finset.mem_filter.2
        ⟨hdown a (Finset.mem_filter.1 ha).1 b hb hba, hK hba (Finset.mem_filter.1 ha).2⟩,
      fun b hb hbK => Finset.mem_filter.2 ⟨hb, hbK⟩⟩
  have hz' : z ∈ chainsOn (badWithin K Bad S') k := mem_chainsOn.2 fun l hl =>
    ⟨(of_mem_support hz hl).1, (of_mem_support hz hl).2, fun b hb hbs =>
      hsub b (hzS _ (Finset.mem_image_of_mem _ hl) b hb hbs) (hK hbs (of_mem_support hz hl).2)⟩
  suffices hS'm : Acyclic (badWithin K Bad S') m by
    obtain ⟨y, hy, hyz⟩ := hS'm k hk z hz' hbd
    exact ⟨y, chainsOn_mono (fun _ hs => hs.1) _ hy, hyz⟩
  clear hz' hsub
  induction S' using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · rwa [badWithin_empty]
    obtain ⟨σ, hσS, hmax⟩ := S.exists_maximal hne'
    obtain ⟨hσ, hσK⟩ := hS' σ hσS
    have hdownσ : ∀ b ∈ Bad, b ⊂ σ → b ∈ S.erase σ := fun b hb hbσ =>
      Finset.mem_erase.2 ⟨hbσ.ne, hdown' σ hσS b hb hbσ.subset⟩
    have hmaxσ : ∀ b ∈ S.erase σ, ¬ σ ⊂ b := fun b hb hσb =>
      hσb.2 (hmax (Finset.mem_of_mem_erase hb) hσb.subset)
    have hins := badWithin_insert hK hunion hdownσ hmaxσ hσ
    rw [Finset.insert_erase hσS] at hins
    rw [hins]
    obtain ⟨a, ha⟩ := hne σ hσ
    refine union (isLowerSet_badWithin hK Bad _) (isLowerSet_badStar hK)
      (ih (S.erase σ) (Finset.erase_ssubset hσS)
        (fun b hb => hS' b (Finset.mem_of_mem_erase hb))
        (fun c hc b hb hbc => Finset.mem_erase.2 ⟨by
            rintro rfl
            exact hmaxσ c hc (Finset.ssubset_iff_subset_ne.2
              ⟨hbc, (Finset.mem_erase.1 hc).1.symm⟩),
          hdown' c (Finset.mem_of_mem_erase hc) b hb hbc⟩)) ?_ ?_
    · refine of_cone (a := a) (fun s hs => ?_) m
      refine ⟨fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
      rw [Finset.filter_insert, if_neg (by simpa using ha)]
      exact hs.2
    · rw [badWithin_inter hK hdownσ (Finset.notMem_erase σ S) hσ]
      have hcard := (hne σ hσ).card_pos
      exact (acyclic_boundary_join hK (hlink σ hσ hσK)).mono (by omega)

end StableMappingClass.Acyclic
