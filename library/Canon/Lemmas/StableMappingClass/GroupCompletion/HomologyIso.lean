import Canon.Lemmas.StableMappingClass.GroupCompletion.Homotopy

/-!
# Isomorphisms in homology

A map of simplicial sets is an isomorphism in homology when cycles of the target are images of
cycles up to boundaries and only boundaries map to boundaries. These maps have two out of three; an
injective map is one exactly when the inclusion of its range is trivial in homology.

## Main definitions

* `StableMappingClass.IsHomologyIso`: isomorphisms in homology.

## Main results

* `StableMappingClass.isHomologyIso_iff_range`: injective maps.
* `StableMappingClass.IsHomologyIso.of_retraction`: homotopy retractions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace StableMappingClass

variable {k : Type u} [CommRing k] {X Y Z : SSet.{u}}

/-- A cycle: a chain with boundary zero. -/
abbrev IsCycle {n : ℕ} (c : Chains k X n) : Prop := IsRelCycle (⊥ : X.Subcomplex) c

/-- A cycle of positive degree has boundary zero. -/
theorem isCycle_succ_iff {n : ℕ} {c : Chains k X (n + 1)} :
    IsCycle c ↔ chainBoundary n c = 0 := by
  simp [IsRelCycle, supp]

/-- Cycles map to cycles. -/
theorem isCycle_chainMap (f : X ⟶ Y) {n : ℕ} {c : Chains k X n} (hc : IsCycle c) :
    IsCycle (chainMap f n c) := by
  cases n with
  | zero => trivial
  | succ n => rw [isCycle_succ_iff] at hc ⊢; rw [← chainMap_chainBoundary, hc, map_zero]

/-- The map of chains of a composite. -/
theorem chainMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (c : Chains k X n) :
    chainMap (f ≫ g) n c = chainMap g n (chainMap f n c) := by
  simp only [chainMap, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

/-- The map of chains of the identity. -/
theorem chainMap_id (n : ℕ) (c : Chains k X n) : chainMap (𝟙 X) n c = c :=
  Finsupp.mapDomain_id

/-- A map induces isomorphisms in homology. -/
def IsHomologyIso (k : Type u) [CommRing k] (f : X ⟶ Y) : Prop :=
  (∀ n (c : Chains k Y n), IsCycle c → ∃ z, IsCycle z ∧ ∃ e,
    c - chainMap f n z = chainBoundary n e) ∧
  ∀ n (z : Chains k X n), IsCycle z → ∀ e, chainMap f n z = chainBoundary n e →
    ∃ e', z = chainBoundary n e'

namespace IsHomologyIso

/-- The identity is an isomorphism in homology. -/
theorem id (X : SSet.{u}) : IsHomologyIso k (𝟙 X) :=
  ⟨fun _ c hc => ⟨c, hc, 0, by rw [chainMap_id, sub_self, map_zero]⟩,
    fun _ z _ e he => ⟨e, (chainMap_id _ z).symm.trans he⟩⟩

/-- Composites of isomorphisms in homology are ones. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsHomologyIso k f) (hg : IsHomologyIso k g) :
    IsHomologyIso k (f ≫ g) := by
  refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
  · obtain ⟨y, hy, e, he⟩ := hg.1 n c hc
    obtain ⟨x, hx, e', he'⟩ := hf.1 n y hy
    refine ⟨x, hx, e + chainMap g _ e', ?_⟩
    rw [chainMap_comp, map_add, ← chainMap_chainBoundary, ← he', map_sub, ← he]
    abel
  · rw [chainMap_comp] at he
    obtain ⟨e', he'⟩ := hg.2 n _ (isCycle_chainMap f hz) e he
    exact hf.2 n z hz e' he'

/-- Two out of three: the second of two maps. -/
theorem of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsHomologyIso k f)
    (hfg : IsHomologyIso k (f ≫ g)) : IsHomologyIso k g := by
  refine ⟨fun n c hc => ?_, fun n y hy e he => ?_⟩
  · obtain ⟨x, hx, e, he⟩ := hfg.1 n c hc
    exact ⟨chainMap f n x, isCycle_chainMap f hx, e, by rw [← chainMap_comp]; exact he⟩
  · obtain ⟨x, hx, e₁, he₁⟩ := hf.1 n y hy
    obtain ⟨e₂, he₂⟩ := hfg.2 n x hx (e - chainMap g _ e₁) (by
      rw [chainMap_comp, map_sub, ← chainMap_chainBoundary, ← he₁, map_sub, ← he]
      abel)
    refine ⟨e₁ + chainMap f _ e₂, ?_⟩
    rw [map_add, ← chainMap_chainBoundary, ← he₂, ← he₁]
    abel

/-- Two out of three: the first of two maps. -/
theorem of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsHomologyIso k g)
    (hfg : IsHomologyIso k (f ≫ g)) : IsHomologyIso k f := by
  refine ⟨fun n c hc => ?_, fun n x hx e he => ?_⟩
  · obtain ⟨x, hx, e, he⟩ := hfg.1 n _ (isCycle_chainMap g hc)
    rw [chainMap_comp, ← map_sub] at he
    have hcyc : IsCycle (c - chainMap f n x) := hc.sub (isCycle_chainMap f hx)
    obtain ⟨e', he'⟩ := hg.2 n _ hcyc e he
    exact ⟨x, hx, e', he'⟩
  · refine hfg.2 n x hx (chainMap g _ e) ?_
    rw [chainMap_comp, he, chainMap_chainBoundary]

/-- A map with a two-sided inverse up to homotopy is an isomorphism in homology. -/
theorem of_homotopyInverse {f : X ⟶ Y} (g : Y ⟶ X)
    (H : SSet.Homotopy (f ≫ g) (𝟙 X)) (H' : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    IsHomologyIso k f := by
  refine ⟨fun n c hc => ⟨chainMap g n c, isCycle_chainMap g hc, ?_⟩, fun n z hz e he => ?_⟩
  · obtain ⟨e, he⟩ := exists_chainBoundary_eq_sub H' c hc
    refine ⟨-e, ?_⟩
    rw [map_neg, he, chainMap_id, chainMap_comp]
    abel
  · obtain ⟨e', he'⟩ := exists_chainBoundary_eq_sub H z hz
    rw [chainMap_id, chainMap_comp, he, chainMap_chainBoundary] at he'
    refine ⟨chainMap g _ e - e', ?_⟩
    rw [map_sub, he']
    abel

/-- A map with a homotopy inverse that is a retraction of it is an isomorphism in homology. -/
theorem of_retraction {i : X ⟶ Y} (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    (H : SSet.Homotopy (r ≫ i) (𝟙 Y)) : IsHomologyIso k i ∧ IsHomologyIso k r := by
  have hi : IsHomologyIso k i := by
    refine ⟨fun n c hc => ⟨chainMap r n c, isCycle_chainMap r hc, ?_⟩, fun n z hz e he => ?_⟩
    · obtain ⟨e, he⟩ := exists_chainBoundary_eq_sub H c hc
      refine ⟨-e, ?_⟩
      rw [map_neg, he, chainMap_id, chainMap_comp]
      abel
    · refine ⟨chainMap r _ e, ?_⟩
      rw [← chainMap_chainBoundary, ← he, ← chainMap_comp, hir, chainMap_id]
  exact ⟨hi, hi.of_comp_left (hir ▸ IsHomologyIso.id X)⟩

/-- A bijective map is an isomorphism in homology. -/
theorem of_bijective {f : X ⟶ Y} (hf : ∀ l, Function.Bijective (f.app l)) :
    IsHomologyIso k f := by
  refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z, chainMap f n z = c :=
      Finsupp.mapDomain_surjective (hf _).2 c
    refine ⟨z, ?_, 0, by simp⟩
    cases n with
    | zero => trivial
    | succ n =>
      rw [isCycle_succ_iff] at hc ⊢
      exact Finsupp.mapDomain_injective (hf _).1
        ((chainMap_chainBoundary f n z).trans (hc.trans (map_zero (chainMap f n)).symm))
  · obtain ⟨e', rfl⟩ : ∃ e', chainMap f (n + 1) e' = e :=
      Finsupp.mapDomain_surjective (hf _).2 e
    exact ⟨e', Finsupp.mapDomain_injective (hf _).1
      (he.trans (chainMap_chainBoundary f n e').symm)⟩

end IsHomologyIso

/-- An injective map is an isomorphism in homology exactly when the inclusion of its range is
trivial in homology. -/
theorem isHomologyIso_iff_range {f : X ⟶ Y} (hf : ∀ l, Function.Injective (f.app l)) :
    IsHomologyIso k f ↔ IsHomologyTrivial k (SSet.Subcomplex.range f) ⊤ := by
  have surj : ∀ {n} (c : Chains k Y n), c ∈ supp (SSet.Subcomplex.range f) n →
      ∃ z, chainMap f n z = c := fun {n} c hc => by
    obtain ⟨z, -, hz⟩ := exists_chainMap_eq f ⊤ (by rwa [SSet.Subcomplex.image_top])
    exact ⟨z, hz⟩
  have mem : ∀ {n} (z : Chains k X n), chainMap f n z ∈ supp (SSet.Subcomplex.range f) n :=
    fun {n} z => by
      rw [← SSet.Subcomplex.image_top]
      exact chainMap_mem_image f fun _ _ => trivial
  have inj : ∀ n, Function.Injective (chainMap (k := k) f n) := fun n =>
    Finsupp.mapDomain_injective (hf _)
  constructor
  · intro h
    refine ⟨le_top, fun n c _ hd => ?_⟩
    cases n with
    | zero =>
      obtain ⟨z, -, e, he⟩ := h.1 0 c trivial
      exact ⟨e, fun _ _ => trivial, by rw [← he, sub_sub_cancel]; exact mem z⟩
    | succ n =>
      obtain ⟨b, hb⟩ := surj _ hd
      have hbc : IsCycle b := by
        cases n with
        | zero => trivial
        | succ n =>
          rw [isCycle_succ_iff]
          exact inj _ (by rw [chainMap_chainBoundary, hb, chainBoundary_chainBoundary, map_zero])
      obtain ⟨g, hg⟩ := h.2 n b hbc c hb
      obtain ⟨z, -, e, he⟩ := h.1 (n + 1) (c - chainMap f _ g)
        (isCycle_succ_iff.2 (by rw [map_sub, ← chainMap_chainBoundary, ← hg, hb, sub_self]))
      refine ⟨e, fun _ _ => trivial, ?_⟩
      have e' : c - chainBoundary (n + 1) e = chainMap f (n + 1) (g + z) := by
        rw [map_add, ← he]
        abel
      rw [e']
      exact mem _
  · intro h
    refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
    · obtain ⟨e, -, he⟩ := h.2 n c (fun _ _ => trivial) (hc.mono bot_le)
      obtain ⟨z, hz⟩ := surj _ he
      refine ⟨z, ?_, e, by rw [hz, sub_sub_cancel]⟩
      cases n with
      | zero => trivial
      | succ n =>
        rw [isCycle_succ_iff] at hc ⊢
        exact inj _ (by
          rw [chainMap_chainBoundary, hz, map_sub, hc, chainBoundary_chainBoundary, sub_zero,
            map_zero])
    · obtain ⟨g, -, hg⟩ := h.2 (n + 1) e (fun _ _ => trivial) (by
        change chainBoundary n e ∈ supp (SSet.Subcomplex.range f) n
        rw [← he]
        exact mem z)
      obtain ⟨e', he'⟩ := surj _ hg
      refine ⟨e', inj _ ?_⟩
      rw [he, chainMap_chainBoundary, he', map_sub, chainBoundary_chainBoundary, sub_zero]

end StableMappingClass
