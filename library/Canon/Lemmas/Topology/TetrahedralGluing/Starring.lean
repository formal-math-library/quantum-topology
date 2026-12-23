/-
Starring simplices of regions by the four moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Region

/-!
# Starring in regions

Starring one of several tetrahedra of a region is a 1–4 move, starring a triangle between two tetrahedra a
1–4 and a 2–3 move.  An edge whose tetrahedra form one cycle is starred by a 1–4 move, a 2–3 move
for each further tetrahedron but the last, and one 3–2 move.
-/

open Equiv Finset

namespace TetrahedralGluing

variable {U B : Type} [DecidableEq U] [Fintype B]

/-- The tetrahedra after the simplex `σ` is starred at `m`. -/
def starFacets (F : Finset (Finset U)) (σ : Finset U) (m : U) : Finset (Finset U) :=
  F.filter (¬σ ⊆ ·) ∪
    (F.filter (σ ⊆ ·)).biUnion fun s => σ.image fun u => insert m (s.erase u)

variable {F G : Finset (Finset U)} {w : B → Fin 4 → U} {μ : U → Prop}

/-- A triangle in no tetrahedron of a region is at no port either. -/
theorem IsRegion.triangleDegree_eq_zero (h : IsRegion F w) {t : Finset U} (ht : t.card = 3)
    (hnone : ∀ s ∈ F, ¬t ⊆ s) : triangleDegree F w t = 0 := by
  classical
  refine (h.degree t ht).resolve_right fun hd => ?_
  rw [triangleDegree, filter_false_of_mem hnone, card_empty, zero_add] at hd
  obtain ⟨b, b', hne, hbb⟩ := card_eq_two.1 hd
  have key : ∀ c ∈ ({b, b'} : Set B), portTriangle w c = t := fun c hc => by
    have : c ∈ univ.filter fun b => portTriangle w b = t := by
      rw [hbb]
      simpa using hc
    exact (mem_filter.1 this).2
  exact hne (h.port_injective _ _ ((key b (.inl rfl)).trans (key b' (.inr rfl)).symm))

/-- An exchange is undone by the opposite one. -/
theorem exchangeFacets_exchangeFacets {ν : Fin 5 → U} {A A' : Finset (Finset (Fin 5))}
    (hA : A.image (·.image ν) ⊆ F) (hA' : ∀ s ∈ A', s.image ν ∉ F) :
    exchangeFacets (exchangeFacets F ν A A') ν A' A = F := by
  ext s
  simp only [exchangeFacets, mem_union, mem_sdiff]
  constructor
  · rintro (⟨⟨h, -⟩ | h, h'⟩ | h)
    exacts [h, absurd h h', hA h]
  · intro h
    by_cases hs : s ∈ A.image (·.image ν)
    · exact .inr hs
    · refine .inl ⟨.inl ⟨h, hs⟩, fun h' => ?_⟩
      obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 h'
      exact hA' s₀ hs₀ h

/-- A 3–2 move of regions: the new triangle is absent before it. -/
theorem RegionEquivalent.threeTwo {ν : Fin 5 → U} (hF : IsRegion F w) (hν : Function.Injective ν)
    (hsub : threeFacets.image (·.image ν) ⊆ F)
    (habsent : ∀ s ∈ F, ¬({0, 1, 2} : Finset (Fin 5)).image ν ⊆ s)
    (haxis : ∀ s ∈ F, ν 3 ∈ s → ν 4 ∈ s → s ∈ threeFacets.image (·.image ν)) :
    RegionEquivalent w μ F (exchangeFacets F ν threeFacets twoFacets) := by
  have hcard : ∀ s ∈ twoFacets, s.card = 4 ∧ ({0, 1, 2} : Finset (Fin 5)) ⊆ s := by
    decide +kernel
  have hnew : ∀ s ∈ twoFacets, s.image ν ∉ F := fun s hs h =>
    habsent _ h (image_subset_image (hcard s hs).2)
  have htwo : IsRegion (exchangeFacets F ν threeFacets twoFacets) w := by
    refine hF.exchange hν hsub (fun s hs => ⟨(hcard s hs).1, hnew s hs⟩) fun t ht => ?_
    have key : ∀ t ∈ (univ : Finset (Fin 5)).powersetCard 3,
        (twoFacets.filter (t ⊆ ·)).card = (threeFacets.filter (t ⊆ ·)).card ∨
        (twoFacets.filter (t ⊆ ·)).card = 0 ∧ (threeFacets.filter (t ⊆ ·)).card = 2 ∨
        (twoFacets.filter (t ⊆ ·)).card = 2 ∧ (threeFacets.filter (t ⊆ ·)).card = 0 ∧
          t = {0, 1, 2} := by
      decide +kernel
    rcases key t (by simp [mem_powersetCard, ht]) with e | e | ⟨e, e', rfl⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨e, e', hF.triangleDegree_eq_zero
        (by rw [card_image_of_injective _ hν]; exact ht) habsent⟩)
  refine Relation.EqvGen.symm _ _ ?_
  have h := RegionStep.twoThree (μ := μ) ν htwo hν subset_union_right fun s hs h3 h4 => ?_
  · rw [exchangeFacets_exchangeFacets hsub hnew] at h
    exact Relation.EqvGen.rel _ _ h
  rcases mem_union.1 hs with hs | hs
  · obtain ⟨hs, hs'⟩ := mem_sdiff.1 hs
    exact hs' (haxis s hs h3 h4)
  · obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
    rw [mem_image] at h3 h4
    obtain ⟨i, hi, hi'⟩ := h3
    obtain ⟨j, hj, hj'⟩ := h4
    obtain rfl := hν hi'
    obtain rfl := hν hj'
    have key : ∀ s₀ ∈ twoFacets, 3 ∈ s₀ → 4 ∉ s₀ := by decide +kernel
    exact key s₀ hs₀ hi hj

omit [DecidableEq U] in
/-- Five different names. -/
theorem injective_five {a b c p q : U} (h : [a, b, c, p, q].Nodup) :
    Function.Injective ![a, b, c, p, q] := by
  simpa [List.ofFn_succ] using List.nodup_ofFn.1 (show (List.ofFn ![a, b, c, p, q]).Nodup by
    simpa [List.ofFn_succ] using h)

/-- The named tetrahedra of the two sides of a 2–3 move. -/
theorem image_twoFacets (a b c p q : U) :
    twoFacets.image (·.image ![a, b, c, p, q]) = {{a, b, c, p}, {a, b, c, q}} := by
  rw [show twoFacets = {{0, 1, 2, 3}, {0, 1, 2, 4}} by decide +kernel]
  simp [image_insert]

/-- The named tetrahedra around the axis of a 2–3 move. -/
theorem image_threeFacets (a b c p q : U) :
    threeFacets.image (·.image ![a, b, c, p, q]) =
      {{b, c, p, q}, {a, c, p, q}, {a, b, p, q}} := by
  rw [show threeFacets = {{1, 2, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 4}} by decide +kernel]
  simp [image_insert]

/-- A tetrahedron may be starred. -/
theorem RegionEquivalent.starTetrahedron (hF : IsRegion F w) (hne : F.Nontrivial) {s : Finset U}
    (hs : s ∈ F) {m : U}
    (hm : ∀ x ∈ F, m ∉ x) (hμ : ¬μ m) : RegionEquivalent w μ F (starFacets F s m) := by
  obtain ⟨f, hf, rfl⟩ := IsRegion.exists_enumeration (hF.card_four s hs)
  let ν : Fin 5 → U := Fin.snoc f m
  have hlast : ν 4 = m := Fin.snoc_last (α := fun _ => U) m f
  have hfour : ν ∘ Fin.castSucc = f :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => U) m f i
  have hν : Function.Injective ν := by
    intro i j
    refine Fin.lastCases (Fin.lastCases (fun _ => rfl) (fun j e => ?_) j)
      (fun i => Fin.lastCases (fun e => ?_) (fun j e => ?_) j) i
    · simp only [ν, Fin.snoc_last, Fin.snoc_castSucc] at e
      exact absurd (e ▸ mem_image_of_mem f (mem_univ j)) (hm _ hs)
    · simp only [ν, Fin.snoc_last, Fin.snoc_castSucc] at e
      exact absurd (e.symm ▸ mem_image_of_mem f (mem_univ i)) (hm _ hs)
    · simp only [ν, Fin.snoc_castSucc] at e
      rw [hf e]
  have h1 : oneFacet.image (·.image ν) = {univ.image f} := by
    rw [show oneFacet = {univ.image Fin.castSucc} by decide +kernel, image_singleton, image_image]
    rw [hfour]
  have h4 : fourFacets.image (·.image ν) =
      (univ.image f).image fun u => insert m ((univ.image f).erase u) := by
    rw [show fourFacets = univ.image fun i => insert 4 ((univ.erase i).image Fin.castSucc) by
      decide +kernel, image_image, image_image]
    refine image_congr fun i _ => ?_
    simp only [Function.comp_apply, image_insert, image_image, ← image_erase hf, hlast, hfour]
  have h := Relation.EqvGen.rel _ _ (RegionStep.oneFour ν hF hν (h1 ▸ singleton_subset_iff.2 hs)
    (fun x hx => by rw [hlast]; exact hm x hx) (by rw [hlast]; exact hμ) (by
      obtain ⟨x, hx, hxs⟩ := hne.exists_ne (univ.image f)
      exact ⟨x, mem_sdiff.2 ⟨hx, by rwa [h1, mem_singleton]⟩⟩))
  have heq : exchangeFacets F ν oneFacet fourFacets = starFacets F (univ.image f) m := by
    have huniq : ∀ x ∈ F, univ.image f ⊆ x → x = univ.image f := fun x hx h =>
      (eq_of_subset_of_card_le h (by rw [hF.card_four x hx, hF.card_four _ hs])).symm
    have hin : F.filter (univ.image f ⊆ ·) = {univ.image f} := by
      ext x
      simp only [mem_filter, mem_singleton]
      exact ⟨fun hx => huniq x hx.1 hx.2, fun hx => by subst hx; exact ⟨hs, Subset.rfl⟩⟩
    rw [exchangeFacets, starFacets, h1, h4, hin, singleton_biUnion, filter_not, hin]
  exact heq ▸ h

/-- A triangle between two tetrahedra may be starred. -/
theorem RegionEquivalent.starTriangle (hF : IsRegion F w) {σ : Finset U} (hσ : σ.card = 3)
    (htwo : (F.filter (σ ⊆ ·)).card = 2) {m : U} (hm : ∀ x ∈ F, m ∉ x) (hμ : ¬μ m) :
    RegionEquivalent w μ F (starFacets F σ m) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hσ
  obtain ⟨f, g, hfg, hfilter⟩ := card_eq_two.1 htwo
  have hmem : ∀ x, x = f ∨ x = g → x ∈ F ∧ ({a, b, c} : Finset U) ⊆ x := fun x hx => by
    have : x ∈ F.filter (({a, b, c} : Finset U) ⊆ ·) := by
      rw [hfilter]
      simpa using hx
    exact mem_filter.1 this
  have hapex : ∀ x, x = f ∨ x = g → ∃ p, p ∉ ({a, b, c} : Finset U) ∧ x = {a, b, c, p} := by
    intro x hx
    obtain ⟨p, hp, he⟩ := exists_eq_insert_iff.2 ⟨(hmem x hx).2, by
      rw [hσ, hF.card_four x (hmem x hx).1]⟩
    exact ⟨p, hp, by rw [← he]; ext u; simp; tauto⟩
  obtain ⟨p, hp, rfl⟩ := hapex f (.inl rfl)
  obtain ⟨q, hq, rfl⟩ := hapex g (.inr rfl)
  simp only [mem_insert, mem_singleton, not_or] at hp hq
  have hpq : p ≠ q := fun e => hfg (by rw [e])
  have hmf := hm _ (hmem _ (.inl rfl)).1
  have hmg := hm _ (hmem _ (.inr rfl)).1
  simp only [mem_insert, mem_singleton, not_or] at hmf hmg
  have step1 := RegionEquivalent.starTetrahedron (μ := μ) hF
    ⟨_, (hmem _ (.inl rfl)).1, _, (hmem _ (.inr rfl)).1, hfg⟩ (hmem _ (.inl rfl)).1 hm hμ
  set G := starFacets F {a, b, c, p} m with hG
  have hGeq : G = F \ {{a, b, c, p}} ∪
      {{m, b, c, p}, {m, a, c, p}, {m, a, b, p}, {m, a, b, c}} := by
    have huniq : F.filter (({a, b, c, p} : Finset U) ⊆ ·) = {{a, b, c, p}} := by
      ext x
      simp only [mem_filter, mem_singleton]
      refine ⟨fun hx => (eq_of_subset_of_card_le hx.2 ?_).symm,
        fun hx => by subst hx; exact ⟨(hmem _ (.inl rfl)).1, Subset.rfl⟩⟩
      rw [hF.card_four x hx.1, hF.card_four _ (hmem _ (.inl rfl)).1]
    rw [hG, starFacets, filter_not, huniq, singleton_biUnion]
    simp only [image_insert, image_singleton]
    congr 1
    simp [erase_insert_of_ne, hab, hac, hbc, Ne.symm hp.1, Ne.symm hp.2.1, Ne.symm hp.2.2]
  have hν : Function.Injective ![a, b, c, m, q] := injective_five (by
    simp [hab, hac, hbc, Ne.symm hmf.1, Ne.symm hmf.2.1, Ne.symm hmf.2.2.1, hmg.2.2.2,
      Ne.symm hq.1, Ne.symm hq.2.1, Ne.symm hq.2.2])
  have hsub : twoFacets.image (·.image ![a, b, c, m, q]) ⊆ G := by
    rw [image_twoFacets, hGeq]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine mem_union_right _ ?_
      simp only [mem_insert, mem_singleton]
      exact .inr (.inr (.inr (by ext u; simp; tauto)))
    · exact mem_union_left _ (mem_sdiff.2 ⟨(hmem _ (.inr rfl)).1,
        fun h => hfg (mem_singleton.1 h).symm⟩)
  have hreg : IsRegion G w := (RegionEquivalent.isRegion_iff step1).1 hF
  have step2 : RegionEquivalent w μ G
      (exchangeFacets G ![a, b, c, m, q] twoFacets threeFacets) := by
    refine Relation.EqvGen.rel _ _ (RegionStep.twoThree _ hreg hν hsub fun x hx h3 h4 => ?_)
    replace h3 : m ∈ x := h3
    replace h4 : q ∈ x := h4
    rw [hGeq, mem_union, mem_sdiff] at hx
    rcases hx with hx | hx
    · exact hm x hx.1 h3
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [hpq.symm, hq.1, hq.2.1, hq.2.2, Ne.symm hmg.2.2.2] at h4
  suffices heq : exchangeFacets G ![a, b, c, m, q] twoFacets threeFacets = starFacets F {a, b, c} m from
    heq ▸ Relation.EqvGen.trans _ _ _ step1 step2
  rw [exchangeFacets, image_twoFacets, image_threeFacets, hGeq, starFacets, filter_not, hfilter]
  have hbi : ({{a, b, c, p}, {a, b, c, q}} : Finset (Finset U)).biUnion
      (fun s => ({a, b, c} : Finset U).image fun u => insert m (s.erase u)) =
      {{m, b, c, p}, {m, a, c, p}, {m, a, b, p}, {m, b, c, q}, {m, a, c, q}, {m, a, b, q}} := by
    simp [biUnion_insert, image_insert, erase_insert_of_ne, hab, hac, hbc, Ne.symm hp.1,
      Ne.symm hp.2.1, Ne.symm hp.2.2, Ne.symm hq.1, Ne.symm hq.2.1, Ne.symm hq.2.2]
    ext x
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])
  rw [hbi]
  have e1 : ({b, c, m, q} : Finset U) = {m, b, c, q} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have e2 : ({a, c, m, q} : Finset U) = {m, a, c, q} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have e3 : ({a, b, m, q} : Finset U) = {m, a, b, q} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have e4 : ({a, b, c, m} : Finset U) = {m, a, b, c} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  rw [e1, e2, e3, e4]
  have hcone : ∀ x ∈ ({{m, b, c, p}, {m, a, c, p}, {m, a, b, p}} : Finset (Finset U)),
      x ≠ {m, a, b, c} ∧ x ≠ {a, b, c, q} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    constructor <;> intro e
    · have : p ∈ x := by rcases hx with rfl | rfl | rfl <;> simp
      rw [e] at this
      simp [hp.1, hp.2.1, hp.2.2, Ne.symm hmf.2.2.2] at this
    · have : m ∈ x := by rcases hx with rfl | rfl | rfl <;> simp
      rw [e] at this
      simp [hmg.1, hmg.2.1, hmg.2.2.1, hmg.2.2.2] at this
  ext x
  have hxF : x ∈ F → x ≠ {m, a, b, c} := fun hx e => hm x hx (e ▸ mem_insert_self _ _)
  have hx3 := hcone x
  simp only [mem_union, mem_sdiff, mem_insert, mem_singleton] at hx3 ⊢
  constructor
  · rintro (⟨⟨h1, h2⟩ | h | h | h | h, h3⟩ | h | h | h)
    · exact .inl ⟨h1, by rintro (e | e); exacts [h2 e, h3 (.inr e)]⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact absurd (.inl h) h3
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  · rintro (⟨h1, h2⟩ | h | h | h | h | h | h)
    · exact .inl ⟨.inl ⟨h1, fun e => h2 (.inl e)⟩, by
        rintro (e | e); exacts [hxF h1 e, h2 (.inr e)]⟩
    · exact .inl ⟨.inr (.inl h), not_or.2 (hx3 (.inl h))⟩
    · exact .inl ⟨.inr (.inr (.inl h)), not_or.2 (hx3 (.inr (.inl h)))⟩
    · exact .inl ⟨.inr (.inr (.inr (.inl h))), not_or.2 (hx3 (.inr (.inr h)))⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

section Edge

variable {x y m s t : U} {A : Finset (Finset U)}

/-- The cones from `m` on the two sides of the tetrahedra `A` around the edge `{x, y}`. -/
def edgeCones (x y m : U) (A : Finset (Finset U)) : Finset (Finset U) :=
  A.biUnion fun f => {insert m (f.erase x), insert m (f.erase y)}

/-- The tetrahedra when the starring of the edge `{x, y}` at `m` has come round the tetrahedra
`A`, a chain from `s` to `t`. -/
def sweepFacets (F : Finset (Finset U)) (x y m : U) (A : Finset (Finset U)) (s t : U) :
    Finset (Finset U) :=
  F \ A ∪ edgeCones x y m A ∪ {{x, y, m, s}, {x, y, m, t}}

/-- The tetrahedra `A` around the edge `{x, y}` form a chain from `s` to `t`. -/
structure IsEdgeChain (F : Finset (Finset U)) (x y : U) (A : Finset (Finset U)) (s t : U) :
    Prop where
  /-- They are around the edge. -/
  subset : A ⊆ F.filter (({x, y} : Finset U) ⊆ ·)
  /-- The ends are different. -/
  ends_ne : s ≠ t
  /-- The first end is off the edge. -/
  first_notMem : s ∉ ({x, y} : Finset U)
  /-- The last end is off the edge. -/
  last_notMem : t ∉ ({x, y} : Finset U)
  /-- One of them is at the first end. -/
  card_first : (A.filter (s ∈ ·)).card = 1
  /-- One of them is at the last end. -/
  card_last : (A.filter (t ∈ ·)).card = 1
  /-- None or two of them are at any other vertex off the edge. -/
  card_other : ∀ u, u ∉ ({x, y} : Finset U) → u ≠ s → u ≠ t → (A.filter (u ∈ ·)).card ≠ 1

/-- A tetrahedron around an edge is the edge and two further names. -/
theorem IsRegion.exists_link (hF : IsRegion F w) {f : Finset U} (hxy : x ≠ y)
    (hf : f ∈ F.filter (({x, y} : Finset U) ⊆ ·)) {u : U} (hu : u ∈ f)
    (hu' : u ∉ ({x, y} : Finset U)) :
    ∃ v, v ∈ f ∧ v ∉ ({x, y} : Finset U) ∧ v ≠ u ∧ f = {x, y, u, v} := by
  obtain ⟨hfF, hsub⟩ := mem_filter.1 hf
  simp only [mem_insert, mem_singleton, not_or] at hu'
  have h3 : ({x, y, u} : Finset U).card = 3 :=
    card_eq_three.2 ⟨x, y, u, hxy, Ne.symm hu'.1, Ne.symm hu'.2, rfl⟩
  obtain ⟨v, hv, he⟩ := exists_eq_insert_iff.2 ⟨show ({x, y, u} : Finset U) ⊆ f by
    simp only [insert_subset_iff, singleton_subset_iff] at hsub ⊢
    exact ⟨hsub.1, hsub.2, hu⟩, by rw [h3, hF.card_four f hfF]⟩
  simp only [mem_insert, mem_singleton, not_or] at hv
  refine ⟨v, he ▸ mem_insert_self _ _, by simp [hv.1, hv.2.1], hv.2.2, ?_⟩
  rw [← he]
  ext
  simp only [mem_insert, mem_singleton]
  constructor <;> (rintro (h | h | h | h) <;> simp [h])

/-- The two cones on a tetrahedron around an edge. -/
theorem cones_eq (hxy : x ≠ y) (hs : s ∉ ({x, y} : Finset U)) (ht : t ∉ ({x, y} : Finset U)) :
    insert m (({x, y, s, t} : Finset U).erase x) = {y, s, m, t} ∧
      insert m (({x, y, s, t} : Finset U).erase y) = {x, s, m, t} := by
  simp only [mem_insert, mem_singleton, not_or] at hs ht
  refine ⟨?_, ?_⟩ <;>
  · simp [erase_insert_of_ne, hxy, Ne.symm hs.1, Ne.symm hs.2, Ne.symm ht.1, Ne.symm ht.2]
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])

/-- The cones after one more tetrahedron. -/
theorem edgeCones_insert {g : Finset U} {z : U} (hxy : x ≠ y) (ht : t ∉ ({x, y} : Finset U))
    (hz : z ∉ ({x, y} : Finset U)) (hgeq : g = {x, y, t, z}) :
    edgeCones x y m (insert g A) = {{y, t, m, z}, {x, t, m, z}} ∪ edgeCones x y m A := by
  obtain ⟨c1, c2⟩ := cones_eq (m := m) hxy ht hz
  rw [edgeCones, biUnion_insert, hgeq, c1, c2, edgeCones]

/-- The last tetrahedron of a cycle is absorbed by a 3–2 move. -/
theorem RegionEquivalent.sweep_close {g : Finset U} {z : U} (hF : IsRegion F w) (hxy : x ≠ y)
    (hm : ∀ f ∈ F, m ∉ f) (hc : IsEdgeChain F x y A z t) (hgF : g ∈ F) (hgA : g ∉ A)
    (hgeq : g = {x, y, t, z}) (hclosed : insert g A = F.filter (({x, y} : Finset U) ⊆ ·))
    (hreach : RegionEquivalent w μ F (sweepFacets F x y m A z t)) :
    RegionEquivalent w μ F (F \ insert g A ∪ edgeCones x y m (insert g A)) := by
  have hreg : IsRegion (sweepFacets F x y m A z t) w :=
    (RegionEquivalent.isRegion_iff hreach).1 hF
  have hmg : m ∉ ({x, y, t, z} : Finset U) := hgeq ▸ hm g hgF
  simp only [mem_insert, mem_singleton, not_or] at hmg
  have hzt : z ≠ t := hc.ends_ne
  have hcone := edgeCones_insert (A := A) (m := m) hxy hc.last_notMem hc.first_notMem hgeq
  have hmem : ∀ u, u ∈ g ↔ u = x ∨ u = y ∨ u = t ∨ u = z := fun u => by
    rw [hgeq]
    simp
  have hs := hc.first_notMem
  have ht := hc.last_notMem
  simp only [mem_insert, mem_singleton, not_or] at hs ht
  have hν : Function.Injective ![m, z, t, x, y] := injective_five (by
    simp [hxy, hzt, hmg.1, hmg.2.1, hmg.2.2.1, hmg.2.2.2, hs.1, hs.2, ht.1, ht.2])
  have e1 : ({z, t, x, y} : Finset U) = g := by
    rw [hgeq]
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have e2 : ({m, t, x, y} : Finset U) = {x, y, m, t} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have e3 : ({m, z, x, y} : Finset U) = {x, y, m, z} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have hsub : threeFacets.image (·.image ![m, z, t, x, y]) ⊆ sweepFacets F x y m A z t := by
    rw [image_threeFacets, e1, e2, e3]
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hgF, hgA⟩))
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  have habsent : ∀ u ∈ sweepFacets F x y m A z t,
      ¬({0, 1, 2} : Finset (Fin 5)).image ![m, z, t, x, y] ⊆ u := by
    intro u hu h
    simp [insert_subset_iff, image_insert] at h
    obtain ⟨hmu, hzu, htu⟩ := h
    simp only [sweepFacets, edgeCones, mem_union, mem_sdiff, mem_biUnion, mem_insert,
      mem_singleton] at hu
    rcases hu with (hu | ⟨f', hf', hu⟩) | hu
    · exact hm u hu.1 hmu
    · have hz' : z ∈ f' ∧ t ∈ f' := by
        rcases hu with rfl | rfl <;>
          simp [Ne.symm hmg.2.2.1, Ne.symm hmg.2.2.2] at hzu htu <;>
          exact ⟨hzu.2, htu.2⟩
      obtain ⟨v, -, -, -, hf'eq⟩ :=
        hF.exists_link hxy (hc.subset hf') hz'.2 hc.last_notMem
      have hv : v = z := by
        have := hz'.1
        rw [hf'eq] at this
        simp [hs.1, hs.2, hzt] at this
        exact this.symm
      exact hgA (by rw [hgeq, ← hv, ← hf'eq]; exact hf')
    · rcases hu with rfl | rfl
      · simp [ht.1, ht.2, Ne.symm hmg.2.2.1, Ne.symm hzt] at htu
      · simp [hs.1, hs.2, Ne.symm hmg.2.2.2, hzt] at hzu
  have haxis : ∀ u ∈ sweepFacets F x y m A z t, x ∈ u → y ∈ u →
      u ∈ threeFacets.image (·.image ![m, z, t, x, y]) := by
    intro u hu hxu hyu
    rw [image_threeFacets, e1, e2, e3]
    simp only [sweepFacets, edgeCones, mem_union, mem_sdiff, mem_biUnion, mem_insert,
      mem_singleton] at hu ⊢
    rcases hu with (hu | ⟨f', -, hu⟩) | hu
    · refine .inl ?_
      have : u ∈ insert g A := by
        rw [hclosed]
        exact mem_filter.2 ⟨hu.1, by simp [insert_subset_iff, hxu, hyu]⟩
      exact (mem_insert.1 this).resolve_right hu.2
    · rcases hu with rfl | rfl
      · simp [Ne.symm hmg.1] at hxu
      · simp [Ne.symm hmg.2.1] at hyu
    · rcases hu with rfl | rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
  have step := RegionEquivalent.threeTwo (μ := μ) hreg hν hsub habsent haxis
  suffices heq : exchangeFacets (sweepFacets F x y m A z t) ![m, z, t, x, y] threeFacets
      twoFacets = F \ insert g A ∪ edgeCones x y m (insert g A) from
    heq ▸ Relation.EqvGen.trans _ _ _ hreach step
  have d1 : ({m, z, t, x} : Finset U) = {x, t, m, z} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have d2 : ({m, z, t, y} : Finset U) = {y, t, m, z} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  rw [exchangeFacets, image_threeFacets, image_twoFacets, e1, e2, e3, d1, d2,
    hcone, sweepFacets]
  ext u
  have hcu : u ∈ edgeCones x y m A → u ≠ g ∧ u ≠ {x, y, m, t} ∧ u ≠ {x, y, m, z} := by
    intro hu
    have hno : ¬(x ∈ u ∧ y ∈ u) := by
      rintro ⟨hxu, hyu⟩
      simp only [edgeCones, mem_biUnion, mem_insert, mem_singleton] at hu
      obtain ⟨f', -, rfl | rfl⟩ := hu
      · simp [Ne.symm hmg.1] at hxu
      · simp [Ne.symm hmg.2.1] at hyu
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hno (by simp [hmem])
  have hFu : u ∈ F → u ≠ {x, y, m, t} ∧ u ≠ {x, y, m, z} := fun hu =>
    ⟨fun e => hm u hu (by simp [e]), fun e => hm u hu (by simp [e])⟩
  simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro (⟨(⟨h1, h2⟩ | h) | h, h3⟩ | h | h)
    · exact .inl ⟨h1, by rintro (e | e); exacts [h3 (.inl e), h2 e]⟩
    · exact .inr (.inr h)
    · exact (h3 (.inr (Or.symm h))).elim
    · exact .inr (.inl (.inr h))
    · exact .inr (.inl (.inl h))
  · rintro (⟨h1, h2⟩ | (h | h) | h)
    · exact .inl ⟨.inl (.inl ⟨h1, fun e => h2 (.inr e)⟩), by
        rintro (e | e | e)
        exacts [h2 (.inl e), (hFu h1).1 e, (hFu h1).2 e]⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl ⟨.inl (.inr h), by
        rintro (e | e | e)
        exacts [(hcu h).1 e, (hcu h).2.1 e, (hcu h).2.2 e]⟩

/-- A further tetrahedron is absorbed by a 2–3 move. -/
theorem RegionEquivalent.sweep_step {g : Finset U} {z : U} (hF : IsRegion F w) (hxy : x ≠ y)
    (hm : ∀ f ∈ F, m ∉ f) (hc : IsEdgeChain F x y A s t) (hgF : g ∈ F) (hgA : g ∉ A)
    (hgeq : g = {x, y, t, z}) (hz' : z ∉ ({x, y} : Finset U)) (hzt : z ≠ t) (hzs : z ≠ s)
    (hz0 : A.filter (z ∈ ·) = ∅)
    (hreach : RegionEquivalent w μ F (sweepFacets F x y m A s t)) :
    RegionEquivalent w μ F (sweepFacets F x y m (insert g A) s z) := by
  have hreg : IsRegion (sweepFacets F x y m A s t) w :=
    (RegionEquivalent.isRegion_iff hreach).1 hF
  have hmg : m ∉ ({x, y, t, z} : Finset U) := hgeq ▸ hm g hgF
  simp only [mem_insert, mem_singleton, not_or] at hmg
  have hcone := edgeCones_insert (A := A) (m := m) hxy hc.last_notMem hz' hgeq
  have hmem : ∀ u, u ∈ g ↔ u = x ∨ u = y ∨ u = t ∨ u = z := fun u => by
    rw [hgeq]
    simp
  have hs := hc.first_notMem
  have ht := hc.last_notMem
  have hz := hz'
  simp only [mem_insert, mem_singleton, not_or] at hs ht hz
  have hν : Function.Injective ![x, y, t, m, z] := injective_five (by
    simp [hxy, Ne.symm hzt, Ne.symm hmg.1, Ne.symm hmg.2.1, Ne.symm hmg.2.2.1, hmg.2.2.2,
      Ne.symm hz.1, Ne.symm hz.2, Ne.symm ht.1, Ne.symm ht.2])
  have e1 : ({x, y, t, m} : Finset U) = {x, y, m, t} := by
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have hsub : twoFacets.image (·.image ![x, y, t, m, z]) ⊆ sweepFacets F x y m A s t := by
    rw [image_twoFacets, e1, ← hgeq]
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_union_right _ (by simp)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hgF, hgA⟩))
  have step : RegionEquivalent w μ (sweepFacets F x y m A s t)
      (exchangeFacets (sweepFacets F x y m A s t) ![x, y, t, m, z] twoFacets threeFacets) := by
    refine Relation.EqvGen.rel _ _ (RegionStep.twoThree _ hreg hν hsub fun u hu h3 h4 => ?_)
    replace h3 : m ∈ u := h3
    replace h4 : z ∈ u := h4
    simp only [sweepFacets, edgeCones, mem_union, mem_sdiff, mem_biUnion, mem_insert,
      mem_singleton] at hu
    rcases hu with (hu | ⟨f', hf', hu⟩) | hu
    · exact hm u hu.1 h3
    · have : f' ∈ A.filter (z ∈ ·) := by
        rcases hu with rfl | rfl <;>
          simp [Ne.symm hmg.2.2.2] at h4 <;> exact mem_filter.2 ⟨hf', h4.2⟩
      rw [hz0] at this
      simp at this
    · rcases hu with rfl | rfl <;> simp [hz.1, hz.2, hzs, hzt, Ne.symm hmg.2.2.2] at h4
  have heq : exchangeFacets (sweepFacets F x y m A s t) ![x, y, t, m, z] twoFacets
      threeFacets = sweepFacets F x y m (insert g A) s z := by
    rw [exchangeFacets, image_twoFacets, image_threeFacets, e1, ← hgeq, sweepFacets,
      sweepFacets, hcone]
    ext u
    have hcu : u ∈ edgeCones x y m A → u ≠ g ∧ u ≠ {x, y, m, t} := by
      intro hu
      have hno : ¬(x ∈ u ∧ y ∈ u) := by
        rintro ⟨hxu, hyu⟩
        simp only [edgeCones, mem_biUnion, mem_insert, mem_singleton] at hu
        obtain ⟨f', -, rfl | rfl⟩ := hu
        · simp [Ne.symm hmg.1] at hxu
        · simp [Ne.symm hmg.2.1] at hyu
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact hno (by simp [hmem])
    have hFu : u ∈ F → u ≠ {x, y, m, t} := fun hu e => hm u hu (by simp [e])
    have hsu : u = {x, y, m, s} → u ≠ g ∧ u ≠ {x, y, m, t} := by
      rintro rfl
      refine ⟨fun e => ?_, fun e => ?_⟩
      · exact hm g hgF (by rw [← e]; simp)
      · have hst : s ∈ ({x, y, m, t} : Finset U) := by rw [← e]; simp
        simp [hs.1, hs.2, hc.ends_ne] at hst
        obtain ⟨f', hf'⟩ := card_pos.1 (show 0 < (A.filter (s ∈ ·)).card by
          rw [hc.card_first]; omega)
        obtain ⟨hf'A, hsf⟩ := mem_filter.1 hf'
        exact hm f' (mem_filter.1 (hc.subset hf'A)).1 (hst ▸ hsf)
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨(⟨h1, h2⟩ | h) | h | h, h3⟩ | h | h | h)
      · exact .inl (.inl ⟨h1, by rintro (e | e); exacts [h3 (.inr e), h2 e]⟩)
      · exact .inl (.inr (.inr h))
      · exact .inr (.inl h)
      · exact absurd (.inl h) h3
      · exact .inl (.inr (.inl (.inl h)))
      · exact .inl (.inr (.inl (.inr h)))
      · exact .inr (.inr h)
    · rintro ((⟨h1, h2⟩ | (h | h) | h) | h | h)
      · exact .inl ⟨.inl (.inl ⟨h1, fun e => h2 (.inr e)⟩), by
          rintro (e | e)
          exacts [hFu h1 e, h2 (.inl e)]⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl ⟨.inl (.inr h), by rintro (e | e); exacts [(hcu h).2 e, (hcu h).1 e]⟩
      · exact .inl ⟨.inr (.inl h), by rintro (e | e); exacts [(hsu h).2 e, (hsu h).1 e]⟩
      · exact .inr (.inr (.inr h))
  exact heq ▸ Relation.EqvGen.trans _ _ _ hreach step

/-- An edge without ports whose tetrahedra form one cycle may be starred. -/
theorem RegionEquivalent.starEdge (hF : IsRegion F w) (hxy : x ≠ y)
    (hne : (F.filter (({x, y} : Finset U) ⊆ ·)).Nonempty)
    (hport : ∀ b, ¬({x, y} : Finset U) ⊆ portTriangle w b)
    (hconn : ∀ A ⊆ F.filter (({x, y} : Finset U) ⊆ ·), A.Nonempty →
      (∀ f ∈ A, ∀ g ∈ F.filter (({x, y} : Finset U) ⊆ ·), ∀ u, u ∉ ({x, y} : Finset U) →
        u ∈ f → u ∈ g → g ∈ A) →
      A = F.filter (({x, y} : Finset U) ⊆ ·))
    (hm : ∀ f ∈ F, m ∉ f) (hμ : ¬μ m) : RegionEquivalent w μ F (starFacets F {x, y} m) := by
  set A₀ := F.filter (({x, y} : Finset U) ⊆ ·) with hA₀
  have hgoal : starFacets F {x, y} m = F \ A₀ ∪ edgeCones x y m A₀ := by
    rw [starFacets, filter_not, edgeCones, ← hA₀]
    congr 1
    refine biUnion_congr rfl fun f _ => ?_
    simp [image_insert]
  -- every vertex of the link is in two tetrahedra around the edge
  have htwo : ∀ f ∈ A₀, ∀ u, u ∉ ({x, y} : Finset U) → u ∈ f →
      (A₀.filter (u ∈ ·)).card = 2 := by
    intro f hf u hu huf
    simp only [mem_insert, mem_singleton, not_or] at hu
    have h3 : ({x, y, u} : Finset U).card = 3 :=
      card_eq_three.2 ⟨x, y, u, hxy, Ne.symm hu.1, Ne.symm hu.2, rfl⟩
    have heq : A₀.filter (u ∈ ·) = F.filter (({x, y, u} : Finset U) ⊆ ·) := by
      rw [hA₀, filter_filter]
      refine filter_congr fun g _ => ?_
      simp [insert_subset_iff, and_assoc]
    have hports : univ.filter (fun b => portTriangle w b = ({x, y, u} : Finset U)) = ∅ := by
      refine filter_false_of_mem fun b _ h => hport b ?_
      rw [h]
      simp [insert_subset_iff]
    have hpos : 0 < (A₀.filter (u ∈ ·)).card := card_pos.2 ⟨f, mem_filter.2 ⟨hf, huf⟩⟩
    rcases hF.degree _ h3 with hd | hd <;>
      rw [triangleDegree, hports, card_empty, add_zero, ← heq] at hd <;> omega
  have sweep : ∀ (n : ℕ) (A : Finset (Finset U)) (s t : U), (A₀ \ A).card = n →
      IsEdgeChain F x y A s t → RegionEquivalent w μ F (sweepFacets F x y m A s t) →
        RegionEquivalent w μ F (starFacets F {x, y} m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A s t hn hc hreach
    have hAt : ∃ f ∈ A, t ∈ f := by
      obtain ⟨f, hf⟩ := card_pos.1 (show 0 < (A.filter (t ∈ ·)).card by rw [hc.card_last]; omega)
      exact ⟨f, (mem_filter.1 hf).1, (mem_filter.1 hf).2⟩
    obtain ⟨f, hfA, htf⟩ := hAt
    obtain ⟨g, hg⟩ : ((A₀.filter (t ∈ ·)) \ A.filter (t ∈ ·)).Nonempty := by
      have h2 := htwo f (hc.subset hfA) t hc.last_notMem htf
      have h1 := hc.card_last
      rw [← card_pos]
      have := le_card_sdiff (A.filter (t ∈ ·)) (A₀.filter (t ∈ ·))
      omega
    obtain ⟨hg₀, hgA'⟩ := mem_sdiff.1 hg
    obtain ⟨hgA₀, htg⟩ := mem_filter.1 hg₀
    have hgA : g ∉ A := fun h => hgA' (mem_filter.2 ⟨h, htg⟩)
    obtain ⟨z, hzg, hz, hzt, hgeq⟩ := hF.exists_link hxy hgA₀ htg hc.last_notMem
    have hgF : g ∈ F := (mem_filter.1 hgA₀).1
    have hzA : z ≠ s → A.filter (z ∈ ·) = ∅ := by
      intro hzs
      by_contra hne'
      obtain ⟨f', hf'⟩ := nonempty_iff_ne_empty.2 hne'
      have hle : (A.filter (z ∈ ·)).card ≤ (A₀.filter (z ∈ ·)).card :=
        card_le_card (filter_subset_filter _ hc.subset)
      have h1 := hc.card_other z hz hzs hzt
      have hpos : 0 < (A.filter (z ∈ ·)).card := card_pos.2 ⟨f', hf'⟩
      have h2 := htwo g hgA₀ z hz hzg
      have : A.filter (z ∈ ·) = A₀.filter (z ∈ ·) :=
        eq_of_subset_of_card_le (filter_subset_filter _ hc.subset) (by omega)
      exact hgA (mem_filter.1 (this.ge (mem_filter.2 ⟨hgA₀, hzg⟩))).1
    have hcount : ∀ u, ((insert g A).filter (u ∈ ·)).card =
        (A.filter (u ∈ ·)).card + if u ∈ g then 1 else 0 := by
      intro u
      rw [filter_insert]
      split_ifs with hu
      · rw [card_insert_of_notMem fun h => hgA (mem_filter.1 h).1]
      · rfl
    have hmem : ∀ u, u ∈ g ↔ u = x ∨ u = y ∨ u = t ∨ u = z := fun u => by
      rw [hgeq]
      simp
    simp only [mem_insert, mem_singleton, not_or] at hz
    have hs := hc.first_notMem
    have ht := hc.last_notMem
    simp only [mem_insert, mem_singleton, not_or] at hs ht
    by_cases hzs : z = s
    · -- the last tetrahedron closes the cycle
      subst hzs
      have hclosed : insert g A = A₀ := by
        refine hconn _ (insert_subset_iff.2 ⟨hgA₀, hc.subset⟩) ⟨g, mem_insert_self _ _⟩
          fun f' hf' g' hg' u hu huf hug => ?_
        have hf₀ : f' ∈ A₀ := insert_subset_iff.2 ⟨hgA₀, hc.subset⟩ hf'
        have hpos : 0 < ((insert g A).filter (u ∈ ·)).card :=
          card_pos.2 ⟨f', mem_filter.2 ⟨hf', huf⟩⟩
        have h2 : ((insert g A).filter (u ∈ ·)).card ≠ 1 := by
          rw [hcount]
          by_cases hut : u = t
          · subst hut
            rw [if_pos htg, hc.card_last]
            omega
          by_cases hus : u = z
          · subst hus
            rw [if_pos hzg, hc.card_first]
            omega
          have hug' : u ∉ g := by
            rw [hmem]
            simp only [mem_insert, mem_singleton, not_or] at hu
            simp [hut, hus, hu]
          rw [if_neg hug', add_zero]
          exact hc.card_other u hu hus hut
        have hle : ((insert g A).filter (u ∈ ·)).card ≤ (A₀.filter (u ∈ ·)).card :=
          card_le_card (filter_subset_filter _ (insert_subset_iff.2 ⟨hgA₀, hc.subset⟩))
        have h3 := htwo f' hf₀ u hu huf
        have : (insert g A).filter (u ∈ ·) = A₀.filter (u ∈ ·) :=
          eq_of_subset_of_card_le (filter_subset_filter _
            (insert_subset_iff.2 ⟨hgA₀, hc.subset⟩)) (by omega)
        exact (mem_filter.1 (this.ge (mem_filter.2 ⟨hg', hug⟩))).1
      rw [hgoal, ← hclosed]
      exact RegionEquivalent.sweep_close hF hxy hm hc hgF hgA hgeq hclosed hreach
    · -- a further tetrahedron
      have hz0 := hzA hzs
      have hchain : IsEdgeChain F x y (insert g A) s z := by
        refine ⟨insert_subset_iff.2 ⟨hgA₀, hc.subset⟩, Ne.symm hzs, hc.first_notMem,
          by simp [hz], ?_, ?_, fun u hu hus huz => ?_⟩
        · rw [hcount, hc.card_first, if_neg]
          rw [hmem]
          simp [hs.1, hs.2, hc.ends_ne, Ne.symm hzs]
        · rw [hcount, hz0, if_pos hzg]
          rfl
        · rw [hcount]
          by_cases hut : u = t
          · subst hut
            rw [if_pos htg, hc.card_last]
            omega
          · have hug : u ∉ g := by
              rw [hmem]
              simp only [mem_insert, mem_singleton, not_or] at hu
              simp [hu, hut, huz]
            rw [if_neg hug, add_zero]
            exact hc.card_other u hu hus hut
      refine ih _ ?_ (insert g A) s z rfl hchain (RegionEquivalent.sweep_step hF hxy hm hc hgF hgA
        hgeq (by simp [hz]) hzt hzs hz0 hreach)
      rw [← hn]
      refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
      · simp only [mem_sdiff, mem_insert, not_or] at hu ⊢
        exact ⟨hu.1, hu.2.2⟩
      · exact (mem_sdiff.1 (h (mem_sdiff.2 ⟨hgA₀, hgA⟩))).2 (mem_insert_self _ _)
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hfF, hfsub⟩ := mem_filter.1 hf
  obtain ⟨s, hsf, hs⟩ : ∃ s ∈ f, s ∉ ({x, y} : Finset U) :=
    not_subset.1 fun h => by
      have := card_le_card h
      rw [hF.card_four f hfF, card_pair hxy] at this
      omega
  obtain ⟨t, htf, ht, hts, rfl⟩ := hF.exists_link hxy hf hsf hs
  refine sweep _ {{x, y, s, t}} s t rfl ⟨singleton_subset_iff.2 hf, Ne.symm hts, hs, ht, ?_, ?_,
    fun u hu hus hut => ?_⟩ ?_
  · rw [filter_singleton, if_pos hsf, card_singleton]
  · rw [filter_singleton, if_pos htf, card_singleton]
  · simp only [mem_insert, mem_singleton, not_or] at hu
    rw [filter_singleton, if_neg (by simp [hu, hus, hut]), card_empty]
    omega
  have hnt : F.Nontrivial := by
    have h2 := htwo _ hf s hs hsf
    exact one_lt_card_iff_nontrivial.1 (lt_of_lt_of_le
      (show 1 < (A₀.filter (s ∈ ·)).card by omega)
      (card_le_card ((filter_subset _ _).trans (filter_subset _ _))))
  have h := RegionEquivalent.starTetrahedron (μ := μ) hF hnt hfF hm hμ
  suffices heq : sweepFacets F x y m {{x, y, s, t}} s t = starFacets F {x, y, s, t} m from
    heq ▸ h
  have huniq : F.filter (({x, y, s, t} : Finset U) ⊆ ·) = {{x, y, s, t}} := by
    ext u
    simp only [mem_filter, mem_singleton]
    refine ⟨fun hu => (eq_of_subset_of_card_le hu.2 ?_).symm,
      fun hu => by subst hu; exact ⟨hfF, Subset.rfl⟩⟩
    rw [hF.card_four u hu.1, hF.card_four _ hfF]
  obtain ⟨c1, c2⟩ := cones_eq (m := m) hxy hs ht
  simp only [mem_insert, mem_singleton, not_or] at hs ht
  rw [sweepFacets, edgeCones, starFacets, filter_not, huniq, singleton_biUnion, singleton_biUnion,
    union_assoc]
  congr 1
  have c3 : insert m (({x, y, s, t} : Finset U).erase s) = {x, y, m, t} := by
    simp [erase_insert_of_ne, erase_eq_of_notMem, Ne.symm hs.1, Ne.symm hs.2, Ne.symm hts]
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have c4 : insert m (({x, y, s, t} : Finset U).erase t) = {x, y, m, s} := by
    simp [erase_insert_of_ne, Ne.symm ht.1, Ne.symm ht.2, Ne.symm hts]
    ext
    simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (h | h | h | h) <;> simp [h])
  simp only [image_insert, image_singleton, c1, c2, c3, c4]
  ext u
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h) | h | h) <;> simp [h]
  · rintro (h | h | h | h) <;> simp [h]

end Edge

end TetrahedralGluing
