/-
Stellar moves of closed regions.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EdgesConnected
import Canon.Lemmas.Topology.TetrahedralGluing.Starring

/-!
# Stellar moves of regions without ports

When every triangle of a set of named tetrahedra is in two or none and every edge has a connected
link, starring an edge, a triangle or a tetrahedron is a sequence of the four moves.  Both
properties hold before a starring exactly when they hold after it.
-/

open Finset

namespace TetrahedralGluing

variable {U : Type} [DecidableEq U] {F : Finset (Finset U)} {σ : Finset U} {m : U}

/-- The tetrahedron before a starring that a tetrahedron after it lies in. -/
def starParent (σ : Finset U) (m : U) (c : Finset U) : Finset U :=
  if m ∈ c then c.erase m ∪ σ else c

/-- The tetrahedra after a starring. -/
theorem mem_starFacets {c : Finset U} : c ∈ starFacets F σ m ↔
    c ∈ F ∧ ¬σ ⊆ c ∨ ∃ s ∈ F, σ ⊆ s ∧ ∃ w ∈ σ, c = insert m (s.erase w) := by
  simp only [starFacets, mem_union, mem_filter, mem_biUnion, mem_image, and_assoc, eq_comm]

/-- The tetrahedron before the starring of a tetrahedron after it. -/
theorem starParent_insert (hm : ∀ s ∈ F, m ∉ s) {s : Finset U} (hs : s ∈ F) (hσ : σ ⊆ s) {w : U}
    (hw : w ∈ σ) : starParent σ m (insert m (s.erase w)) = s := by
  have hms : m ∉ s.erase w := fun h => hm s hs (mem_of_mem_erase h)
  rw [starParent, if_pos (mem_insert_self _ _), erase_insert hms]
  refine Subset.antisymm (union_subset (erase_subset _ _) hσ) fun u hu => ?_
  by_cases h : u = w
  · exact mem_union_right _ (h ▸ hw)
  · exact mem_union_left _ (mem_erase.2 ⟨h, hu⟩)

/-- A tetrahedron after a starring lies in one before it, with the same other vertices. -/
theorem starParent_mem (hm : ∀ s ∈ F, m ∉ s) {c : Finset U} (hc : c ∈ starFacets F σ m) :
    starParent σ m c ∈ F ∧ ∀ u ∈ c, u ≠ m → u ∈ starParent σ m c := by
  rcases mem_starFacets.1 hc with ⟨hcF, -⟩ | ⟨s, hs, hσ, w, hw, rfl⟩
  · rw [starParent, if_neg (hm c hcF)]
    exact ⟨hcF, fun u hu _ => hu⟩
  · rw [starParent_insert hm hs hσ hw]
    exact ⟨hs, fun u hu hum => mem_of_mem_erase ((mem_insert.1 hu).resolve_left hum)⟩

/-- The tetrahedron after a starring with the same vertices but one of the starred simplex. -/
theorem insert_mem_starFacets {s : Finset U} (hs : s ∈ F) (hσ : σ ⊆ s) {w : U} (hw : w ∈ σ) :
    insert m (s.erase w) ∈ starFacets F σ m :=
  mem_starFacets.2 (.inr ⟨s, hs, hσ, w, hw, rfl⟩)

omit [DecidableEq U] in
/-- Sharing around an edge does not depend on its orientation. -/
theorem SharesAround.swap {x y : U} {s s' : Finset U} (h : SharesAround x y s s') :
    SharesAround y x s s' :=
  let ⟨u, hx, hy, hu, hu'⟩ := h
  ⟨u, hy, hx, hu, hu'⟩

variable (h4 : ∀ s ∈ F, s.card = 4) (hσ2 : 2 ≤ σ.card) (hm : ∀ s ∈ F, m ∉ s)
include hσ2 hm

omit hσ2 in
/-- A tetrahedron before a starring around an edge other than the starred one becomes one after it
that keeps a further given vertex, if that is not forced out. -/
theorem exists_starChild {s : Finset U} (hs : s ∈ F) {A : Finset U} (hA : A ⊆ s)
    (hσA : σ ⊆ s → ¬σ ⊆ A) :
    ∃ c ∈ starFacets F σ m, A ⊆ c ∧ starParent σ m c = s ∧ (σ ⊆ s → m ∈ c) := by
  by_cases hσs : σ ⊆ s
  · obtain ⟨w, hw, hwA⟩ := not_subset.1 (hσA hσs)
    refine ⟨_, insert_mem_starFacets hs hσs hw, fun u hu => mem_insert_of_mem ?_,
      starParent_insert hm hs hσs hw, fun _ => mem_insert_self _ _⟩
    exact mem_erase.2 ⟨fun e => hwA (e ▸ hu), hA hu⟩
  · exact ⟨s, mem_starFacets.2 (.inl ⟨hs, hσs⟩), hA, by rw [starParent, if_neg (hm s hs)],
      fun h => absurd h hσs⟩

include h4

omit h4 in
/-- Connected links after a starring come from connected links before it. -/
theorem EdgesConnected.of_starFacets (h : EdgesConnected (starFacets F σ m)) :
    EdgesConnected F := by
  intro x y hxy p hp s hs s' hs' hxs hys hxs' hys'
  have hxm : x ≠ m := fun e => hm s hs (e ▸ hxs)
  have hym : y ≠ m := fun e => hm s hs (e ▸ hys)
  by_cases hσxy : σ ⊆ {x, y}
  · -- the starred edge: look around the edge from `x` to the new vertex
    have hσ : σ = {x, y} := eq_of_subset_of_card_le hσxy ((card_le_two).trans hσ2)
    subst hσ
    have child : ∀ t ∈ F, x ∈ t → y ∈ t → ∃ c ∈ starFacets F {x, y} m,
        x ∈ c ∧ m ∈ c ∧ starParent {x, y} m c = t := fun t ht hx hy =>
      ⟨_, insert_mem_starFacets ht (by simp [insert_subset_iff, hx, hy]) (w := y) (by simp),
        by simp [hxy, hx], mem_insert_self _ _,
        starParent_insert hm ht (by simp [insert_subset_iff, hx, hy]) (by simp)⟩
    obtain ⟨c, hc, hxc, hmc, rfl⟩ := child s hs hxs hys
    obtain ⟨c', hc', hxc', hmc', rfl⟩ := child s' hs' hxs' hys'
    refine h x m hxm (fun c => p (starParent {x, y} m c)) ?_ c hc c' hc' hxc hmc hxc' hmc'
    intro d hd d' hd' hxd hmd hxd' hmd' ⟨u, hux, hum, hud, hud'⟩
    have pmem : ∀ d, m ∈ d → y ∈ starParent {x, y} m d := fun d hd => by
      simp [starParent, hd]
    have hyd : ∀ d ∈ starFacets F {x, y} m, m ∈ d → x ∈ d → y ∉ d := by
      intro d hd hmd hxd hyd
      rcases mem_starFacets.1 hd with ⟨hdF, -⟩ | ⟨t, -, -, w, hw, rfl⟩
      · exact hm d hdF hmd
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp [hxm] at hxd
        · simp [hym] at hyd
    exact hp _ (starParent_mem hm hd).1 _ (starParent_mem hm hd').1
      ((starParent_mem hm hd).2 x hxd hxm) (pmem d hmd)
      ((starParent_mem hm hd').2 x hxd' hxm) (pmem d' hmd')
      ⟨u, hux, fun e => hyd d hd hmd hxd (e ▸ hud), (starParent_mem hm hd).2 u hud hum,
        (starParent_mem hm hd').2 u hud' hum⟩
  · have child : ∀ t ∈ F, x ∈ t → y ∈ t →
        ∃ c ∈ starFacets F σ m, x ∈ c ∧ y ∈ c ∧ starParent σ m c = t := fun t ht hx hy => by
      obtain ⟨c, hc, hA, hpc, -⟩ := exists_starChild hm ht (A := {x, y})
        (by simp [insert_subset_iff, hx, hy]) fun _ => hσxy
      exact ⟨c, hc, hA (by simp), hA (by simp), hpc⟩
    obtain ⟨c, hc, hxc, hyc, rfl⟩ := child s hs hxs hys
    obtain ⟨c', hc', hxc', hyc', rfl⟩ := child s' hs' hxs' hys'
    refine h x y hxy (fun c => p (starParent σ m c)) ?_ c hc c' hc' hxc hyc hxc' hyc'
    intro d hd d' hd' hxd hyd hxd' hyd' ⟨u, hux, huy, hud, hud'⟩
    have memp := fun d hd => (starParent_mem (σ := σ) hm (c := d) hd).2
    refine hp _ (starParent_mem hm hd).1 _ (starParent_mem hm hd').1 (memp d hd x hxd hxm)
      (memp d hd y hyd hym) (memp d' hd' x hxd' hxm) (memp d' hd' y hyd' hym) ?_
    by_cases hum : u = m
    · obtain ⟨z, hz, hzA⟩ := not_subset.1 hσxy
      simp only [mem_insert, mem_singleton, not_or] at hzA
      subst hum
      exact ⟨z, hzA.1, hzA.2, by simp [starParent, hud, hz], by simp [starParent, hud', hz]⟩
    · exact ⟨u, hux, huy, memp d hd u hud hum, memp d' hd' u hud' hum⟩

/-- Connected links before a starring give connected links after it. -/
theorem EdgesConnected.starFacets (h : EdgesConnected F) :
    EdgesConnected (starFacets F σ m) := by
  have old : ∀ x y, x ≠ y → x ≠ m → y ≠ m → ∀ p : Finset U → Prop,
      (∀ s ∈ TetrahedralGluing.starFacets F σ m, ∀ s' ∈ TetrahedralGluing.starFacets F σ m,
        x ∈ s → y ∈ s → x ∈ s' → y ∈ s' → SharesAround x y s s' → p s → p s') →
      ∀ s ∈ TetrahedralGluing.starFacets F σ m, ∀ s' ∈ TetrahedralGluing.starFacets F σ m,
        x ∈ s → y ∈ s → x ∈ s' → y ∈ s' → p s → p s' := by
    intro x y hxy hxm hym p hp s hs s' hs' hxs hys hxs' hys' hps
    have memp := fun d hd => (starParent_mem (σ := σ) hm (c := d) hd).2
    have hσxy : ¬σ ⊆ {x, y} := by
      intro hle
      obtain rfl : σ = {x, y} := eq_of_subset_of_card_le hle (card_le_two.trans hσ2)
      rcases mem_starFacets.1 hs with ⟨-, hn⟩ | ⟨t, -, -, w, hw, rfl⟩
      · exact hn (by simp [insert_subset_iff, hxs, hys])
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp [hxm] at hxs
        · simp [hym] at hys
    -- tetrahedra in one old one share the new vertex
    have same : ∀ c ∈ TetrahedralGluing.starFacets F σ m,
        ∀ c' ∈ TetrahedralGluing.starFacets F σ m, x ∈ c → y ∈ c → x ∈ c' → y ∈ c' →
        starParent σ m c = starParent σ m c' → p c → p c' := by
      intro c hc c' hc' hxc hyc hxc' hyc' e hpc
      have hmem : ∀ {d}, d ∈ TetrahedralGluing.starFacets F σ m →
          (σ ⊆ starParent σ m d ↔ m ∈ d) := fun {d} hd => by
        refine ⟨fun hσd => ?_, fun hmd => by simp [starParent, hmd]⟩
        by_contra hmd
        rw [starParent, if_neg hmd] at hσd
        rcases mem_starFacets.1 hd with ⟨-, hn⟩ | ⟨t, -, -, w, -, rfl⟩
        exacts [hn hσd, hmd (mem_insert_self _ _)]
      by_cases hmc : m ∈ c
      · exact hp c hc c' hc' hxc hyc hxc' hyc'
          ⟨m, hxm.symm, hym.symm, hmc, (hmem hc').1 (e ▸ (hmem hc).2 hmc)⟩ hpc
      · have hmc' : m ∉ c' := fun h' => hmc ((hmem hc).1 (e ▸ (hmem hc').2 h'))
        rw [starParent, if_neg hmc, starParent, if_neg hmc'] at e
        exact e ▸ hpc
    let q : Finset U → Prop := fun t => ∀ c ∈ TetrahedralGluing.starFacets F σ m,
      x ∈ c → y ∈ c → starParent σ m c = t → p c
    have hq : q (starParent σ m s) := fun c hc hxc hyc e =>
      same s hs c hc hxs hys hxc hyc e.symm hps
    refine h x y hxy q ?_ _ (starParent_mem hm hs).1 _ (starParent_mem hm hs').1
      (memp s hs x hxs hxm) (memp s hs y hys hym) (memp s' hs' x hxs' hxm)
      (memp s' hs' y hys' hym) hq s' hs' hxs' hys' rfl
    intro t ht t' ht' hxt hyt hxt' hyt' ⟨u, hux, huy, hut, hut'⟩ hqt d hd hxd hyd hpd
    -- children that share `u` or the new vertex
    obtain ⟨A, hA, hA', hAσ, hAσ', hu⟩ : ∃ A : Finset U, A ⊆ t ∧ A ⊆ t' ∧ (σ ⊆ t → ¬σ ⊆ A) ∧
        (σ ⊆ t' → ¬σ ⊆ A) ∧ x ∈ A ∧ y ∈ A ∧ (σ ⊆ t ∧ σ ⊆ t' ∨ u ∈ A) := by
      by_cases hboth : σ ⊆ t ∧ σ ⊆ t'
      · exact ⟨{x, y}, by simp [insert_subset_iff, hxt, hyt],
          by simp [insert_subset_iff, hxt', hyt'], fun _ => hσxy, fun _ => hσxy, by simp, by simp,
          .inl hboth⟩
      · refine ⟨{x, y, u}, by simp [insert_subset_iff, hxt, hyt, hut],
          by simp [insert_subset_iff, hxt', hyt', hut'], fun h1 h2 => hboth ⟨h1, h2.trans ?_⟩,
          fun h1 h2 => hboth ⟨h2.trans ?_, h1⟩, by simp, by simp, .inr (by simp)⟩
        · simp [insert_subset_iff, hxt', hyt', hut']
        · simp [insert_subset_iff, hxt, hyt, hut]
    obtain ⟨c, hc, hAc, hpc, hmc⟩ := exists_starChild hm ht hA hAσ
    obtain ⟨c', hc', hAc', hpc', hmc'⟩ := exists_starChild hm ht' hA' hAσ'
    refine same c' hc' d hd (hAc' hu.1) (hAc' hu.2.1) hxd hyd (hpc'.trans hpd.symm) ?_
    refine hp c hc c' hc' (hAc hu.1) (hAc hu.2.1) (hAc' hu.1) (hAc' hu.2.1) ?_
      (hqt c hc (hAc hu.1) (hAc hu.2.1) hpc)
    rcases hu.2.2 with ⟨h1, h2⟩ | hu'
    · exact ⟨m, hxm.symm, hym.symm, hmc h1, hmc' h2⟩
    · exact ⟨u, hux, huy, hAc hu', hAc' hu'⟩
  have new : ∀ x, x ≠ m → ∀ p : Finset U → Prop,
      (∀ s ∈ TetrahedralGluing.starFacets F σ m, ∀ s' ∈ TetrahedralGluing.starFacets F σ m,
        x ∈ s → m ∈ s → x ∈ s' → m ∈ s' → SharesAround x m s s' → p s → p s') →
      ∀ s ∈ TetrahedralGluing.starFacets F σ m, ∀ s' ∈ TetrahedralGluing.starFacets F σ m,
        x ∈ s → m ∈ s → x ∈ s' → m ∈ s' → p s → p s' := by
    intro x hxm p hp c hc c' hc' hxc hmc hxc' hmc' hpc
    have split : ∀ d ∈ TetrahedralGluing.starFacets F σ m, x ∈ d → m ∈ d → ∃ t ∈ F, σ ⊆ t ∧
        x ∈ t ∧ ∃ w ∈ σ.erase x, d = insert m (t.erase w) := by
      intro d hd hxd hmd
      rcases mem_starFacets.1 hd with ⟨hdF, -⟩ | ⟨t, ht, hσt, w, hw, rfl⟩
      · exact absurd hmd (hm d hdF)
      · obtain ⟨hwx, hxt⟩ := mem_erase.1 ((mem_insert.1 hxd).resolve_left hxm)
        exact ⟨t, ht, hσt, hxt, w, mem_erase.2 ⟨Ne.symm hwx, hw⟩, rfl⟩
    obtain ⟨t, ht, hσt, hxt, w, hw, rfl⟩ := split c hc hxc hmc
    obtain ⟨t', ht', hσt', hxt', w', hw', rfl⟩ := split c' hc' hxc' hmc'
    -- any two such tetrahedra with a further common vertex
    have step : ∀ t ∈ F, σ ⊆ t → x ∈ t → ∀ t' ∈ F, σ ⊆ t' → x ∈ t' → ∀ w ∈ σ.erase x,
        ∀ w' ∈ σ.erase x, ∀ u, u ≠ x → u ≠ w → u ≠ w' → u ∈ t → u ∈ t' →
        p (insert m (t.erase w)) → p (insert m (t'.erase w')) := by
      intro t ht hσt hxt t' ht' hσt' hxt' w hw w' hw' u hux huw huw' hut hut'
      refine hp _ (insert_mem_starFacets ht hσt (mem_of_mem_erase hw)) _
        (insert_mem_starFacets ht' hσt' (mem_of_mem_erase hw')) ?_ (mem_insert_self _ _) ?_
        (mem_insert_self _ _) ⟨u, hux, fun e => hm t ht (e ▸ hut), ?_, ?_⟩
      · exact mem_insert_of_mem (mem_erase.2 ⟨(mem_erase.1 hw).1.symm, hxt⟩)
      · exact mem_insert_of_mem (mem_erase.2 ⟨(mem_erase.1 hw').1.symm, hxt'⟩)
      · exact mem_insert_of_mem (mem_erase.2 ⟨huw, hut⟩)
      · exact mem_insert_of_mem (mem_erase.2 ⟨huw', hut'⟩)
    have same : ∀ t ∈ F, σ ⊆ t → x ∈ t → ∀ w ∈ σ.erase x, ∀ w' ∈ σ.erase x,
        p (insert m (t.erase w)) → p (insert m (t.erase w')) := by
      intro t ht hσt hxt w hw w' hw'
      obtain ⟨u, hu⟩ : (t \ {x, w, w'}).Nonempty := by
        rw [← card_pos]
        have := le_card_sdiff ({x, w, w'} : Finset U) t
        have h3 : ({x, w, w'} : Finset U).card ≤ 3 := card_le_three
        rw [h4 t ht] at this
        omega
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hu
      exact step t ht hσt hxt t ht hσt hxt w hw w' hw' u hu.2.1 hu.2.2.1 hu.2.2.2 hu.1 hu.1
    by_cases h2 : 2 ≤ (σ.erase x).card
    · obtain ⟨u, hu, w₁, hw₁, hne⟩ := one_lt_card.1 h2
      exact same t' ht' hσt' hxt' w₁ hw₁ w' hw' (step t ht hσt hxt t' ht' hσt' hxt' w₁ hw₁ w₁ hw₁
        u (mem_erase.1 hu).1 hne hne (hσt (mem_of_mem_erase hu)) (hσt' (mem_of_mem_erase hu))
        (same t ht hσt hxt w hw w₁ hw₁ hpc))
    · obtain ⟨z, hz⟩ : ∃ z, σ.erase x = {z} := card_eq_one.1 (by
        have := pred_card_le_card_erase (s := σ) (a := x)
        omega)
      have hxσ : x ∈ σ := by
        by_contra hx
        rw [erase_eq_of_notMem hx] at hz
        simp [hz] at hσ2
      have hσeq : σ = {x, z} := by rw [← hz, insert_erase hxσ]
      rw [hz, mem_singleton] at hw hw'
      rw [hw] at hpc
      rw [hw']
      have hxz : x ≠ z := fun e => by simp [hσeq, e] at hσ2
      refine h x z hxz (fun t => p (insert m (t.erase z))) ?_ t ht t' ht' hxt
        (hσt (by simp [hσeq])) hxt' (hσt' (by simp [hσeq])) hpc
      intro t ht t' ht' hxt hwt hxt' hwt' ⟨u, hux, huw, hut, hut'⟩
      have hsub : ∀ {t : Finset U}, x ∈ t → z ∈ t → σ ⊆ t := fun hx hw => by
        simp [hσeq, insert_subset_iff, hx, hw]
      exact step t ht (hsub hxt hwt) hxt t' ht' (hsub hxt' hwt') hxt' z (hz ▸ mem_singleton_self z)
        z (hz ▸ mem_singleton_self z) u hux huw huw hut hut'
  intro x y hxy p hp s hs s' hs' hxs hys hxs' hys'
  rcases eq_or_ne y m with rfl | hym
  · exact new x hxy p hp s hs s' hs' hxs hys hxs' hys'
  rcases eq_or_ne x m with rfl | hxm
  · exact new y hxy.symm p (fun a ha b hb h1 h2 h3 h4 h5 => hp a ha b hb h2 h1 h4 h3 h5.swap)
      s hs s' hs' hys hxs hys' hxs'
  exact old x y hxy hxm hym p hp s hs s' hs' hxs hys hxs' hys'

/-- A starring has a region before it if it has one after it. -/
theorem IsRegion.of_starFacets {w₀ : Empty → Fin 4 → U}
    (h : IsRegion (TetrahedralGluing.starFacets F σ m) w₀) : IsRegion F w₀ := by
  refine ⟨h4, fun b => b.elim, fun b => b.elim, fun t ht => ?_⟩
  have hdeg : ∀ (G : Finset (Finset U)) t, triangleDegree G w₀ t = (G.filter (t ⊆ ·)).card :=
    fun G t => by simp [triangleDegree]
  rw [hdeg]
  set G := TetrahedralGluing.starFacets F σ m with hG
  by_cases hmt : m ∈ t
  · exact .inl (card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs hts => hm s hs (hts hmt)))
  obtain ⟨t', ht', f, hf⟩ : ∃ t' : Finset U, t'.card = 3 ∧ ∃ f : Finset U → Finset U,
      ∀ s ∈ F, t ⊆ s → f s ∈ G ∧ t' ⊆ f s ∧ starParent σ m (f s) = s ∧
      (∀ c ∈ G, t' ⊆ c → starParent σ m c = s → c = f s) ∧
      ∀ c ∈ G, t' ⊆ c → t ⊆ starParent σ m c := by
    by_cases hσt : σ ⊆ t
    · obtain ⟨u, hu⟩ := card_pos.1 (show 0 < σ.card by omega)
      refine ⟨insert m (t.erase u), ?_, fun s => insert m (s.erase u), fun s hs hts => ?_⟩
      · rw [card_insert_of_notMem (fun h => hmt (mem_of_mem_erase h)),
          card_erase_of_mem (hσt hu), ht]
      have hkey : ∀ c ∈ G, insert m (t.erase u) ⊆ c → ∀ t₀ ∈ F, σ ⊆ t₀ → ∀ w ∈ σ,
          c = insert m (t₀.erase w) → w = u := by
        intro c _ hsub t₀ _ _ w hw hcw
        by_contra hne
        have := hsub (mem_insert_of_mem (mem_erase.2 ⟨hne, hσt hw⟩))
        rw [hcw, mem_insert] at this
        rcases this with e | e
        · exact hmt (e ▸ hσt hw)
        · exact (mem_erase.1 e).1 rfl
      refine ⟨insert_mem_starFacets hs (hσt.trans hts) hu, insert_subset_insert _
        (erase_subset_erase _ hts), starParent_insert hm hs (hσt.trans hts) hu, ?_, ?_⟩
      · intro c hc hsub hpar
        rcases mem_starFacets.1 hc with ⟨hcF, -⟩ | ⟨t₀, ht₀, hσ₀, w, hw, rfl⟩
        · exact absurd (hsub (mem_insert_self _ _)) (hm c hcF)
        · rw [starParent_insert hm ht₀ hσ₀ hw] at hpar
          rw [hkey _ hc hsub t₀ ht₀ hσ₀ w hw rfl, hpar]
      · intro c hc hsub v hv
        rcases mem_starFacets.1 hc with ⟨hcF, -⟩ | ⟨t₀, ht₀, hσ₀, w, hw, rfl⟩
        · exact absurd (hsub (mem_insert_self _ _)) (hm c hcF)
        · rw [starParent_insert hm ht₀ hσ₀ hw]
          by_cases hvu : v = u
          · exact hvu ▸ hσ₀ hu
          · rcases mem_insert.1 (hsub (mem_insert_of_mem (mem_erase.2 ⟨hvu, hv⟩))) with e | e
            · exact absurd (e ▸ hv) hmt
            · exact mem_of_mem_erase e
    · obtain ⟨z, hzσ, hzt⟩ := not_subset.1 hσt
      refine ⟨t, ht, fun s => if σ ⊆ s then insert m (s.erase z) else s, fun s hs hts => ?_⟩
      have hins : ∀ {s}, s ∈ F → t ⊆ s → σ ⊆ s → s = insert z t := fun {s} hs hts hσs =>
        (eq_of_subset_of_card_le (insert_subset (hσs hzσ) hts) (by
          rw [card_insert_of_notMem hzt, ht, h4 s hs])).symm
      have hall : ∀ c ∈ G, t ⊆ c → t ⊆ starParent σ m c := fun c hc hsub v hv =>
        (starParent_mem hm hc).2 v (hsub hv) fun e => hmt (e ▸ hv)
      by_cases hσs : σ ⊆ s
      · simp only [if_pos hσs]
        refine ⟨insert_mem_starFacets hs hσs hzσ, fun v hv => mem_insert_of_mem (mem_erase.2
          ⟨fun e => hzt (e ▸ hv), hts hv⟩), starParent_insert hm hs hσs hzσ, ?_, hall⟩
        intro c hc hsub hpar
        rcases mem_starFacets.1 hc with ⟨hcF, hn⟩ | ⟨t₀, ht₀, hσ₀, w, hw, rfl⟩
        · rw [starParent, if_neg (hm c hcF)] at hpar
          exact absurd (hpar ▸ hσs) hn
        · rw [starParent_insert hm ht₀ hσ₀ hw] at hpar
          subst hpar
          rcases mem_insert.1 ((hins ht₀ hts hσ₀).le (hσ₀ hw)) with rfl | hwt
          · rfl
          · rcases mem_insert.1 (hsub hwt) with e | e
            · exact absurd (e ▸ hwt) hmt
            · exact absurd rfl (mem_erase.1 e).1
      · simp only [if_neg hσs]
        refine ⟨mem_starFacets.2 (.inl ⟨hs, hσs⟩), hts, by rw [starParent, if_neg (hm s hs)], ?_,
          hall⟩
        intro c hc hsub hpar
        rcases mem_starFacets.1 hc with ⟨hcF, -⟩ | ⟨t₀, ht₀, hσ₀, w, hw, rfl⟩
        · rwa [starParent, if_neg (hm c hcF)] at hpar
        · rw [starParent_insert hm ht₀ hσ₀ hw] at hpar
          exact absurd (hpar ▸ hσ₀) hσs
  by_cases hnone : ∀ s ∈ F, ¬t ⊆ s
  · exact .inl (card_eq_zero.2 (filter_eq_empty_iff.2 hnone))
  push Not at hnone
  obtain ⟨s₀, hs₀, hts₀⟩ := hnone
  have hcard : (F.filter (t ⊆ ·)).card = (G.filter (t' ⊆ ·)).card := by
    refine card_bij (fun s _ => f s) (fun s hs => ?_) (fun s hs s' hs' e => ?_) fun c hc => ?_
    · obtain ⟨h1, h2, -⟩ := hf s (mem_filter.1 hs).1 (mem_filter.1 hs).2
      exact mem_filter.2 ⟨h1, h2⟩
    · rw [← (hf s (mem_filter.1 hs).1 (mem_filter.1 hs).2).2.2.1, e,
        (hf s' (mem_filter.1 hs').1 (mem_filter.1 hs').2).2.2.1]
    · obtain ⟨hcG, hct⟩ := mem_filter.1 hc
      have hp := (starParent_mem hm hcG).1
      have ht'' := (hf s₀ hs₀ hts₀).2.2.2.2 c hcG hct
      exact ⟨_, mem_filter.2 ⟨hp, ht''⟩, ((hf _ hp ht'').2.2.2.1 c hcG hct rfl).symm⟩
  rw [hcard, ← hdeg]
  exact h.degree t' ht'

omit h4 in
/-- Starring a simplex of at least two vertices is a sequence of moves of regions. -/
theorem RegionEquivalent.star {w₀ : Empty → Fin 4 → U} {μ : U → Prop} (hF : IsRegion F w₀)
    (hC : EdgesConnected F) {s : Finset U} (hs : s ∈ F) (hσs : σ ⊆ s) (hμ : ¬μ m) :
    RegionEquivalent w₀ μ F (TetrahedralGluing.starFacets F σ m) := by
  have hdeg : ∀ t, triangleDegree F w₀ t = (F.filter (t ⊆ ·)).card := fun t => by
    simp [triangleDegree]
  have hle : σ.card ≤ 4 := (card_le_card hσs).trans_eq (hF.card_four s hs)
  have two : ∀ t : Finset U, t.card = 3 → t ⊆ s → (F.filter (t ⊆ ·)).card = 2 := fun t ht hts => by
    have hpos : 0 < (F.filter (t ⊆ ·)).card := card_pos.2 ⟨s, mem_filter.2 ⟨hs, hts⟩⟩
    rcases hF.degree t ht with h | h <;> rw [hdeg] at h <;> omega
  obtain h | h | h : σ.card = 2 ∨ σ.card = 3 ∨ σ.card = 4 := by omega
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
    exact RegionEquivalent.starEdge hF hxy ⟨s, mem_filter.2 ⟨hs, hσs⟩⟩ (fun b => b.elim)
      (fun A hA hne hcl => hC.eq_filter hxy hA hne hcl) hm hμ
  · exact RegionEquivalent.starTriangle hF h (two σ h hσs) hm hμ
  · obtain rfl : σ = s := eq_of_subset_of_card_le hσs (by rw [h, hF.card_four s hs])
    obtain ⟨t, hts, htcard⟩ := exists_subset_card_eq (s := σ) (show 3 ≤ σ.card by omega)
    have hnt : F.Nontrivial := one_lt_card_iff_nontrivial.1
      (lt_of_lt_of_le (by rw [two t htcard hts]; omega) (card_le_card (filter_subset (t ⊆ ·) F)))
    exact RegionEquivalent.starTetrahedron hF hnt hs hm hμ

end TetrahedralGluing
