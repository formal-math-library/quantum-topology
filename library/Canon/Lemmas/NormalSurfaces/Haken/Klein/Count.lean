/-
A closed complex of tetrahedra has no cover with the Klein four group.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Klein.Classes
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# The count of cells of a Klein cover

In a closed complex of tetrahedra with as many edges as vertices and tetrahedra together, whose
cover by the sheets is connected, the coboundary of triangles has corank at most one. With the
bounds on the first two cohomologies of a cover with the Klein four group the counts of cells
contradict each other.

## Main results

* `NormalSurfaces.Haken.Klein.card_mul_le_finrank_range`: the corank at the top.
* `NormalSurfaces.Haken.Klein.false_of_cover`: the contradiction.

This file contains lemmas and auxiliary definitions only.
-/

open Finset Module

namespace NormalSurfaces.Haken.Klein

variable {ι : Type} [LinearOrder ι] {P : Type} [Group P] {S : Type} [MulAction P S]
  {tets : Finset (Finset ι)} {ℓ : ι → ι → P}

/-- Two vertices on sheets are joined inside a tetrahedron. -/
def SheetStep (tets : Finset (Finset ι)) (ℓ : ι → ι → P) (p q : ι × S) : Prop :=
  ∃ t ∈ tets, p.1 ∈ t ∧ q.1 ∈ t ∧ p.2 = ℓ p.1 q.1 • q.2

/-- Two tetrahedra at a vertex share a triangle. -/
def StarStep (tets : Finset (Finset ι)) (u : ι) (a b : Finset ι) : Prop :=
  a ∈ tets ∧ b ∈ tets ∧ u ∈ a ∧ u ∈ b ∧ (a ∩ b).card = 3

/-- The cells of dimension three are the tetrahedra. -/
theorem cells_three (hcard : ∀ t ∈ tets, t.card = 4) : cells tets 3 = tets := by
  ext σ
  rw [mem_cells]
  exact ⟨fun ⟨t, ht, hσ, hc⟩ => eq_of_subset_of_card_le hσ (by rw [hcard t ht, hc]) ▸ ht,
    fun h => ⟨σ, h, subset_rfl, hcard σ h⟩⟩

/-- A map whose dual kills at most one line has corank at most one. -/
theorem finrank_le_finrank_range_add_one {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] {δ : V →ₗ[ZMod 2] W}
    {e : Dual (ZMod 2) W} (h : LinearMap.ker δ.dualMap ≤ Submodule.span (ZMod 2) {e}) :
    finrank (ZMod 2) W ≤ finrank (ZMod 2) (LinearMap.range δ) + 1 := by
  classical
  have h₁ := (Submodule.finrank_mono h).trans (finrank_span_le_card _)
  have h₂ := LinearMap.finrank_range_add_finrank_ker δ.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h₂
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h₁
  omega

open Classical in
/-- The coboundary of the cochain of one triangle on one sheet. -/
theorem coboundary_single (F : {σ // σ ∈ cells tets 2}) (s₀ : S)
    (σ : {σ // σ ∈ cells tets 3}) (s : S) :
    coboundary tets ℓ 2 (Pi.single (F, s₀) 1) (σ, s) =
      if F.1 ⊆ σ.1 ∧ sheetShift ℓ F.1 σ.1 • s = s₀ then 1 else 0 := by
  obtain ⟨t, -, hFt, hF⟩ := mem_cells.1 F.2
  obtain ⟨-, -, -, hσ⟩ := mem_cells.1 σ.2
  rw [coboundary_apply]
  have hread : ∀ v ∈ σ.1,
      Cochain.read (tets := tets) (k := 2) (Pi.single (F, s₀) 1) (σ.1.erase v)
          (sheetShift ℓ (σ.1.erase v) σ.1 • s) =
        if σ.1.erase v = F.1 ∧ sheetShift ℓ F.1 σ.1 • s = s₀ then 1 else 0 := fun v hv => by
    rw [Cochain.read, dif_pos (erase_mem_cells σ.2 hv), Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff, Subtype.ext_iff]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [← h]⟩, fun ⟨h, h'⟩ => ⟨h, by dsimp only; rwa [h]⟩⟩
  rw [sum_congr rfl hread]
  by_cases hsub : F.1 ⊆ σ.1
  · obtain ⟨v, hv⟩ : ∃ v, σ.1 \ F.1 = {v} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hsub, hσ, hF])
    have hvm : v ∈ σ.1 \ F.1 := hv ▸ mem_singleton_self v
    have he : σ.1.erase v = F.1 := by
      rw [erase_eq, ← hv, Finset.sdiff_sdiff_eq_self hsub]
    rw [sum_eq_single v]
    · simp [he, hsub]
    · intro w hw hwv
      rw [if_neg]
      rintro ⟨h, -⟩
      refine hwv ?_
      rw [← mem_singleton, ← hv, mem_sdiff, ← h]
      exact ⟨hw, fun hm => (mem_erase.1 hm).1 rfl⟩
    · exact fun h => absurd (mem_sdiff.1 hvm).1 h
  · rw [if_neg fun h => hsub h.1]
    refine sum_eq_zero fun v _ => ?_
    rw [if_neg]
    exact fun h => hsub (h.1 ▸ erase_subset v _)

variable [Fintype S]

/-- **The corank at the top is at most one** when the dual graph of the cover is connected. -/
theorem card_mul_le_finrank_range (hℓ : IsLabel tets ℓ) (hcard : ∀ t ∈ tets, t.card = 4)
    (htwo : ∀ F ∈ cells tets 2, (tets.filter (F ⊆ ·)).card = 2)
    (hverts : ∀ u : ι, ∃ t ∈ tets, u ∈ t)
    (hconn : ∀ p q : ι × S, Relation.ReflTransGen (SheetStep tets ℓ) p q)
    (hstar : ∀ u : ι, ∀ t ∈ tets, ∀ t' ∈ tets, u ∈ t → u ∈ t' →
      Relation.ReflTransGen (StarStep tets u) t t') :
    tets.card * Fintype.card S ≤
      finrank (ZMod 2) (LinearMap.range (coboundary (S := S) tets ℓ 2)) + 1 := by
  classical
  set δ := coboundary (S := S) tets ℓ 2
  let total : Dual (ZMod 2) (Cochain tets 3 S) := ∑ q, LinearMap.proj q
  suffices hker : LinearMap.ker δ.dualMap ≤ Submodule.span (ZMod 2) {total} by
    have h := finrank_le_finrank_range_add_one hker
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      show (cells tets (2 + 1)).card = tets.card from congrArg Finset.card (cells_three hcard)]
      at h
  intro φ hφ
  let η : Finset ι → S → ZMod 2 := fun t s =>
    if h : t ∈ cells tets 3 then φ (Pi.single (⟨t, h⟩, s) 1) else 0
  have hbal : ∀ {F : Finset ι}, F ∈ cells tets 2 → ∀ {a b : Finset ι}, a ∈ tets → b ∈ tets →
      a ≠ b → F ⊆ a → F ⊆ b → ∀ {s s' : S},
        sheetShift ℓ F a • s = sheetShift ℓ F b • s' → η a s = η b s' := by
    intro F hF a b ha hb hab hFa hFb s s' hss
    have ha3 : a ∈ cells tets 3 := by rwa [cells_three hcard]
    have hb3 : b ∈ cells tets 3 := by rwa [cells_three hcard]
    have hpair : tets.filter (F ⊆ ·) = {a, b} :=
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb, hFa, hFb])
        (by rw [htwo F hF, card_pair hab])).symm
    have h : δ (Pi.single (⟨F, hF⟩, sheetShift ℓ F a • s) 1) =
        Pi.single (⟨a, ha3⟩, s) 1 + Pi.single (⟨b, hb3⟩, s') 1 := by
      ext ⟨⟨t, ht⟩, r⟩
      rw [coboundary_single, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      simp only [Prod.ext_iff, Subtype.ext_iff]
      rcases eq_or_ne t a with rfl | hta
      · simp [hFa, hab]
      rcases eq_or_ne t b with rfl | htb
      · simp [hFb, hta, hss]
      · rw [if_neg, if_neg (fun h => hta h.1), if_neg (fun h => htb h.1), add_zero]
        rintro ⟨hFt, -⟩
        have := (Finset.ext_iff.1 hpair t).1
          (mem_filter.2 ⟨by rwa [cells_three hcard] at ht, hFt⟩)
        simp [hta, htb] at this
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 hφ)
      (Pi.single (⟨F, hF⟩, sheetShift ℓ F a • s) 1)
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply, h, map_add, CharTwo.add_eq_zero] at h0
    simp only [η, dif_pos ha3, dif_pos hb3, h0]
  have hne : ∀ {t}, t ∈ tets → t.Nonempty := fun ht => card_pos.1 (by rw [hcard _ ht]; norm_num)
  let atVertex : Finset ι → ι → S → ZMod 2 := fun t u x =>
    if h : t.Nonempty then η t (ℓ (t.max' h) u • x) else 0
  have hat : ∀ {u : ι} {a b : Finset ι}, Relation.ReflTransGen (StarStep tets u) a b →
      ∀ x, atVertex a u x = atVertex b u x := by
    intro u a b hab x
    induction hab with
    | refl => rfl
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hd, huc, hud, hcap⟩ := hcd
      refine ih.trans ?_
      simp only [atVertex, dif_pos (hne hc), dif_pos (hne hd)]
      have hcd : c ≠ d := fun e => by
        rw [e, inter_self, hcard d hd] at hcap
        omega
      have hF : c ∩ d ∈ cells tets 2 := mem_cells.2 ⟨c, hc, inter_subset_left, hcap⟩
      refine hbal hF hc hd hcd inter_subset_left inter_subset_right ?_
      have hFne : (c ∩ d).Nonempty := card_pos.1 (by omega)
      simp only [sheetShift, dif_pos (And.intro hFne (hne hc)),
        dif_pos (And.intro hFne (hne hd)), smul_smul]
      rw [hℓ c hc _ (inter_subset_left (max'_mem _ hFne)) _ (max'_mem _ (hne hc)) u huc,
        hℓ d hd _ (inter_subset_right (max'_mem _ hFne)) _ (max'_mem _ (hne hd)) u hud]
  choose tu htu hutu using hverts
  let f : ι × S → ZMod 2 := fun p => atVertex (tu p.1) p.1 p.2
  have hstep : ∀ {p q : ι × S}, Relation.ReflTransGen (SheetStep tets ℓ) p q → f p = f q := by
    intro p q h
    induction h with
    | refl => rfl
    | @tail c d _ hcd ih =>
      obtain ⟨t, ht, hc, hd, e⟩ := hcd
      rw [ih]
      simp only [f, hat (hstar c.1 _ (htu c.1) t ht (hutu c.1) hc) c.2,
        hat (hstar d.1 _ (htu d.1) t ht (hutu d.1) hd) d.2]
      simp only [atVertex, dif_pos (hne ht)]
      rw [e, smul_smul, hℓ t ht _ (max'_mem _ (hne ht)) _ hc _ hd]
  have hval : ∀ q : {σ // σ ∈ cells tets 3} × S, ∃ u, φ (Pi.single q 1) = f (u, q.2) := by
    rintro ⟨⟨t, ht⟩, s⟩
    have ht' : t ∈ tets := by rwa [cells_three hcard] at ht
    refine ⟨t.max' (hne ht'), ?_⟩
    have hm := max'_mem _ (hne ht')
    simp only [f]
    rw [hat (hstar _ _ (htu _) t ht' (hutu _) hm) s]
    simp [atVertex, dif_pos (hne ht'), η, dif_pos ht, hℓ.self ht' hm]
  rw [Submodule.mem_span_singleton]
  rcases isEmpty_or_nonempty ({σ // σ ∈ cells tets 3} × S) with hE | ⟨⟨q₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨u₀, hu₀⟩ := hval q₀
  refine ⟨f (u₀, q₀.2), (Pi.basisFun (ZMod 2) _).ext fun q => ?_⟩
  obtain ⟨u, hu⟩ := hval q
  have : ∑ p, (Pi.single q (1 : ZMod 2) : Cochain tets 3 S) p = 1 := by simp
  simp [total, LinearMap.sum_apply, hu, this, hstep (hconn (u₀, q₀.2) (u, q.2))]

/-- **No cover of a closed complex has the Klein four group.** -/
theorem false_of_cover (hℓ : IsLabel tets ℓ) (hu : HasUniversalLabels tets ℓ)
    (hcard : ∀ t ∈ tets, t.card = 4) (hne : tets.Nonempty)
    (htwo : ∀ F ∈ cells tets 2, (tets.filter (F ⊆ ·)).card = 2)
    (hedges : (cells tets 1).card = (cells tets 0).card + tets.card)
    (htriangles : (cells tets 2).card = 2 * tets.card)
    (hverts : ∀ u : ι, ∃ t ∈ tets, u ∈ t)
    (hconn : ∀ p q : ι × S, Relation.ReflTransGen (SheetStep tets ℓ) p q)
    (hstar : ∀ u : ι, ∀ t ∈ tets, ∀ t' ∈ tets, u ∈ t → u ∈ t' →
      Relation.ReflTransGen (StarStep tets u) t t')
    (y₀ : S) (htrans : ∀ y : S, ∃ p : P, p • y₀ = y) {j : ZMod 2 × ZMod 2 → P}
    (hj : ∀ x x', j (x + x') = j x * j x') (hinj : Function.Injective j)
    (hstab : ∀ f : P, f • y₀ = y₀ ↔ ∃ x, j x = f) : False := by
  have h1 := finrank_ker_coboundary_one_le hℓ hu y₀ htrans (a := j (1, 0)) (b := j (0, 1))
    ((hstab _).2 ⟨_, rfl⟩) fun f hf => by
      obtain ⟨x, rfl⟩ := (hstab f).1 hf
      have h0 : j 0 = 1 := mul_eq_left.1 ((hj 0 0).symm.trans (congrArg j (add_zero 0)))
      have hall : ∀ x : ZMod 2 × ZMod 2,
          x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 0) + (0, 1) := by decide
      rcases hall x with rfl | rfl | rfl | rfl
      exacts [.inl h0, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr (hj _ _)))]
  have h2 := finrank_range_add_three_le hℓ hu y₀ htrans hj hinj hstab
  have h3 := card_mul_le_finrank_range hℓ hcard htwo hverts hconn hstar
  have hconst : coboundary tets ℓ 0 (fun _ => (1 : ZMod 2) : Cochain tets 0 S) = 0 := by
    ext ⟨⟨σ, hσ⟩, y⟩
    obtain ⟨-, -, -, hσc⟩ := mem_cells.1 hσ
    rw [coboundary_apply, sum_congr rfl fun v hv => by
      rw [Cochain.read, dif_pos (erase_mem_cells hσ hv)], sum_const, hσc, Pi.zero_apply]
    rfl
  obtain ⟨t, ht⟩ := hne
  obtain ⟨v, hv⟩ : t.Nonempty := card_pos.1 (by rw [hcard t ht]; norm_num)
  have hk : 1 ≤ finrank (ZMod 2) (LinearMap.ker (coboundary (S := S) tets ℓ 0)) := by
    rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    refine ⟨_, LinearMap.mem_ker.2 hconst, fun e => one_ne_zero (α := ZMod 2) ?_⟩
    exact congrFun e (⟨{v}, mem_cells.2 ⟨t, ht, by simpa using hv, rfl⟩⟩, y₀)
  have r0 := LinearMap.finrank_range_add_finrank_ker (coboundary (S := S) tets ℓ 0)
  have r1 := LinearMap.finrank_range_add_finrank_ker (coboundary (S := S) tets ℓ 1)
  have r2 := LinearMap.finrank_range_add_finrank_ker (coboundary (S := S) tets ℓ 2)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Nat.reduceAdd] at r0 r1 r2
  rw [hedges, Nat.add_mul] at r1
  rw [htriangles, Nat.mul_assoc] at r2
  have key : ∀ {R₀ K₀ R₁ K₁ R₂ K₂ V T : ℕ}, R₀ + K₀ = V → R₁ + K₁ = V + T → R₂ + K₂ = 2 * T →
      1 ≤ K₀ → K₁ ≤ R₀ + 2 → R₁ + 3 ≤ K₂ → T ≤ R₂ + 1 → False := by omega
  exact key r0 r1 r2 hk h1 h2 h3

end NormalSurfaces.Haken.Klein
