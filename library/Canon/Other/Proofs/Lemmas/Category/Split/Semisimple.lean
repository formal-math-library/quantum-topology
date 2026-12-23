import Canon.Other.Proofs.Category.SplittingFamily
import Canon.Other.Proofs.Lemmas.Category.HomModule
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear categories split by a family of absolutely simple objects

A family `s` in a linear category over a field splits the category if the objects of the family
have only scalar endomorphisms, have no nonzero maps between distinct members, and the identity
of every object is a linear combination of maps factoring through members of the family.
Then every object is a finite biproduct of members, the members are exactly the simple objects
up to isomorphism, and endomorphism rings are semisimple.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Module

namespace Canon

universe v u w

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {ι : Type w}

namespace IsSplittingFamily

variable {k} {s : ι → C}

/-- The identity of an object is a finite sum of composites through the family. -/
theorem exists_sum_eq_id (h : IsSplittingFamily k s) (X : C) :
    ∃ (n : ℕ) (idx : Fin n → ι) (u : ∀ a, X ⟶ s (idx a)) (v : ∀ a, s (idx a) ⟶ X),
      ∑ a, u a ≫ v a = 𝟙 X := by
  suffices ∀ f ∈ Submodule.span k {f | ∃ i, ∃ u : X ⟶ s i, ∃ v : s i ⟶ X, u ≫ v = f},
      ∃ (J : Type) (_ : Fintype J) (idx : J → ι) (u : ∀ a, X ⟶ s (idx a))
        (v : ∀ a, s (idx a) ⟶ X), ∑ a, u a ≫ v a = f by
    obtain ⟨J, _, idx, u, v, huv⟩ := this _ (h.id_mem_span X)
    exact ⟨_, _, fun a => u ((Fintype.equivFin J).symm a),
      fun a => v ((Fintype.equivFin J).symm a),
      ((Fintype.equivFin J).symm.sum_comp fun a => u a ≫ v a).trans huv⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, u, v, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => i, fun _ => u, fun _ => v, by simp⟩
  | zero => exact ⟨Empty, inferInstance, Empty.elim, fun a => a.elim, fun a => a.elim, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨J, _, idx, u, v, rfl⟩ := hf
    obtain ⟨J', _, idx', u', v', rfl⟩ := hg
    exact ⟨J ⊕ J', inferInstance, Sum.elim idx idx', Sum.rec u u', Sum.rec v v',
      Fintype.sum_sum_type _⟩
  | smul c f _ hf =>
    obtain ⟨J, _, idx, u, v, rfl⟩ := hf
    exact ⟨J, inferInstance, idx, fun a => c • u a, v, by simp [Finset.smul_sum]⟩

theorem finite_hom (h : IsSplittingFamily k s) (i : ι) (X : C) :
    Module.Finite k (s i ⟶ X) := by
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
  let g : {a : Fin n // i = idx a} → (s i ⟶ X) := fun a => eqToHom (congrArg s a.2) ≫ v a.1
  have hspan : (⊤ : Submodule k (s i ⟶ X)) ≤ Submodule.span k (Set.range g) := by
    intro w _
    rw [← Category.comp_id w, ← huv, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← Category.assoc]
    by_cases ha : i = idx a
    · obtain ⟨c, hc⟩ := h.exists_smul i (w ≫ u a ≫ eqToHom (congrArg s ha.symm))
      have hwu : w ≫ u a = c • eqToHom (congrArg s ha) := by
        have := congrArg (· ≫ eqToHom (congrArg s ha)) hc
        simpa using this
      rw [hwu, Linear.smul_comp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · have hz := h.eq_zero i (idx a) ha (w ≫ u a)
      rw [hz, zero_comp]
      exact Submodule.zero_mem _
  refine Module.Finite.of_fg_top ?_
  rw [← top_le_iff.1 hspan]
  exact Submodule.fg_span (Set.finite_range g)

/-- Only finitely many members of the family map non-trivially to a given object. -/
theorem exists_finset (h : IsSplittingFamily k s) (X : C) :
    ∃ T : Finset ι, ∀ i ∉ T, ∀ f : s i ⟶ X, f = 0 := by
  classical
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
  refine ⟨Finset.univ.image idx, fun i hi w => ?_⟩
  rw [← Category.comp_id w, ← huv, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Category.assoc, h.eq_zero i (idx a) (fun e => hi (by simp [e])) (w ≫ u a), zero_comp]

/-- A map into `X` that kills all maps to the family vanishes. -/
theorem eq_zero_of_forall_comp_eq_zero (h : IsSplittingFamily k s) {Y X : C} (f : Y ⟶ X)
    (hf : ∀ i (u : X ⟶ s i), f ≫ u = 0) : f = 0 := by
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
  rw [← Category.comp_id f, ← huv, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [← Category.assoc, hf, zero_comp]

/-- If the index set `T` contains every member mapping non-trivially to `X`, then bases of the
hom spaces from these members are the injections of a biproduct decomposition of `X`. -/
theorem exists_total (h : IsSplittingFamily k s) (X : C) (T : Finset ι)
    (hT : ∀ i ∉ T, ∀ f : s i ⟶ X, f = 0) :
    ∃ (π : ∀ p : Σ i : T, Fin (finrank k (s i ⟶ X)), X ⟶ s p.1)
      (ι' : ∀ p : Σ i : T, Fin (finrank k (s i ⟶ X)), s p.1 ⟶ X),
      (∑ p, π p ≫ ι' p = 𝟙 X) ∧
        ∀ i b c, ι' ⟨i, b⟩ ≫ π ⟨i, c⟩ = (if b = c then (1 : k) else 0) • 𝟙 (s i) := by
  classical
  have := fun i => h.finite_hom i X
  let e : ∀ i : ι, Basis (Fin (finrank k (s i ⟶ X))) k (s i ⟶ X) := fun i => finBasis k _
  let L : (∀ p : Σ i : T, Fin (finrank k (s i ⟶ X)), X ⟶ s p.1) →ₗ[k] (X ⟶ X) :=
    { toFun := fun π => ∑ p, π p ≫ e p.1 p.2
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum] }
  have hmem : 𝟙 X ∈ LinearMap.range L := by
    refine Submodule.span_le.2 ?_ (h.id_mem_span X)
    rintro f ⟨i, u, v, rfl⟩
    by_cases hi : i ∈ T
    · rw [← (e i).sum_repr v, Preadditive.comp_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      refine ⟨Pi.single (⟨⟨i, hi⟩, b⟩ : Σ i : T, Fin (finrank k (s i ⟶ X)))
        ((e i).repr v b • u), ?_⟩
      change ∑ p, _ = _
      rw [Finset.sum_eq_single ⟨⟨i, hi⟩, b⟩]
      · simp
      · intro p _ hp
        rw [Pi.single_eq_of_ne hp, zero_comp]
      · simp
    · rw [hT i hi v, comp_zero]
      exact zero_mem _
  obtain ⟨π, hπ⟩ := hmem
  refine ⟨π, fun p => e p.1 p.2, hπ, fun i b c => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (finrank k (s i ⟶ X)) → k,
      ∀ c, e i b ≫ π ⟨i, c⟩ = d c • 𝟙 (s i) :=
    ⟨_, fun c => (h.exists_smul i (e i b ≫ π ⟨i, c⟩)).choose_spec⟩
  have key : ∑ c, d c • e i c = e i b := by
    conv_rhs => rw [← Category.comp_id (e i b), ← hπ]
    change _ = e i b ≫ ∑ p, π p ≫ e p.1 p.2
    rw [Preadditive.comp_sum, Fintype.sum_sigma, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun c _ => by rw [← Category.assoc, hd]; simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun c _ => by
        rw [← Category.assoc,
          h.eq_zero _ _ (fun e => hj (Subtype.ext e.symm)) (e i b ≫ π ⟨j, c⟩), zero_comp]
    · simp
  rw [hd]
  congr 1
  have := congrArg (fun w => (e i).repr w c) key
  simpa [Finsupp.single_apply] using this

/-- Every object is a finite biproduct of members, each occurring as often as the dimension of
the space of maps from it. -/
theorem exists_bicone (h : IsSplittingFamily k s) (X : C) (T : Finset ι)
    (hT : ∀ i ∉ T, ∀ f : s i ⟶ X, f = 0) :
    ∃ b : Bicone fun p : Σ i : T, Fin (finrank k (s i ⟶ X)) => s p.1,
      Nonempty b.IsBilimit ∧ b.pt = X := by
  classical
  obtain ⟨π, ι', htot, hdual⟩ := h.exists_total X T hT
  refine ⟨⟨X, π, ι', ?_⟩, ⟨isBilimitOfTotal _ htot⟩, rfl⟩
  rintro ⟨i, b⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    rw [hdual]
    by_cases hbc : b = c
    · subst hbc
      simp
    · rw [dif_neg (by simpa using hbc), if_neg hbc, zero_smul]
  · rw [dif_neg (by simp [hij]),
      h.eq_zero _ _ (fun e => hij (Subtype.ext e)) (ι' ⟨i, b⟩ ≫ π ⟨j, c⟩)]

/-- If each member in `S` has exactly one map to `X` up to scalars and the others have none,
then `X` is the biproduct of the members in `S`. -/
theorem exists_bicone_of_finrank_eq_one (h : IsSplittingFamily k s) (X : C) (S : Finset ι)
    (h₁ : ∀ i ∈ S, finrank k (s i ⟶ X) = 1) (h₀ : ∀ i ∉ S, finrank k (s i ⟶ X) = 0) :
    ∃ b : Bicone fun i : S => s i, Nonempty b.IsBilimit ∧ b.pt = X := by
  obtain ⟨b, ⟨hb⟩, hpt⟩ := h.exists_bicone X S fun i hi f => by
    have := h.finite_hom i X
    exact (Module.finrank_zero_iff.1 (h₀ i hi)).elim f 0
  have : ∀ i : S, Unique (Fin (finrank k (s i ⟶ X))) := fun i =>
    Equiv.unique (finCongr (h₁ i i.2))
  refine ⟨b.whisker (Equiv.sigmaUnique S fun i : S => Fin (finrank k (s i ⟶ X))).symm,
    ⟨(b.whiskerIsBilimitIff _).2 hb⟩, hpt⟩

/-- Every object is a finite biproduct of members of the family. -/
theorem exists_fin_bicone (h : IsSplittingFamily k s) (X : C) :
    ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => s (idx a)),
      Nonempty b.IsBilimit ∧ b.pt = X := by
  classical
  obtain ⟨T, hT⟩ := h.exists_finset X
  obtain ⟨b, ⟨hb⟩, hpt⟩ := h.exists_bicone X T hT
  exact ⟨_, _, b.whisker (Fintype.equivFin _).symm, ⟨(b.whiskerIsBilimitIff _).2 hb⟩, hpt⟩

theorem finrank_end_eq_one (h : IsSplittingFamily k s) (i : ι) : finrank k (s i ⟶ s i) = 1 :=
  finrank_eq_one _ (h.id_ne_zero i) fun f => (h.exists_smul i f).imp fun _ hc => hc.symm

theorem isEmpty_iso (h : IsSplittingFamily k s) {i j : ι} (hij : i ≠ j) :
    IsEmpty (s i ≅ s j) :=
  ⟨fun e => h.id_ne_zero i (by rw [← e.hom_inv_id, h.eq_zero i j hij e.hom, zero_comp])⟩

/-- Members of the family are simple objects. -/
theorem simple (h : IsSplittingFamily k s) (i : ι) : Simple (s i) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun hf e => h.id_ne_zero i ?_, fun hf => ?_⟩
    · rw [← IsIso.inv_hom_id f]
      subst e
      rw [comp_zero]
    · obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id Y
      obtain ⟨a, ha⟩ : ∃ a, v a ≫ f ≠ 0 := by
        by_contra hall
        refine hf ?_
        rw [← Category.id_comp f, ← huv, Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun a _ => by
          rw [Category.assoc, not_not.1 fun hh => hall ⟨a, hh⟩, comp_zero]
      have hai : idx a = i := by_contra fun hne => ha (h.eq_zero _ _ hne _)
      obtain ⟨c, hc⟩ := h.exists_smul i (eqToHom (congrArg s hai.symm) ≫ v a ≫ f)
      have hc0 : c ≠ 0 := by
        rintro rfl
        refine ha ?_
        have := congrArg (eqToHom (congrArg s hai) ≫ ·) hc
        simpa using this
      let g := c⁻¹ • (eqToHom (congrArg s hai.symm) ≫ v a)
      have hgf : g ≫ f = 𝟙 (s i) := by
        simp [g, hc, hc0, smul_smul]
      exact ⟨g, by rw [← cancel_mono f]; simp [Category.assoc, hgf], hgf⟩

/-- Every simple object is isomorphic to a member of the family. -/
theorem exists_iso_of_simple (h : IsSplittingFamily k s) (X : C) [Simple X] :
    ∃ i, Nonempty (X ≅ s i) := by
  obtain ⟨n, idx, b, ⟨hb⟩, hpt⟩ := h.exists_fin_bicone X
  subst hpt
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine absurd ?_ (id_nonzero b.pt)
    rw [← IsBilimit.total hb]
    simp
  · have : Mono (b.ι ⟨0, hn⟩) := mono_of_mono_fac (bicone_ι_π_self b ⟨0, hn⟩)
    have : IsIso (b.ι ⟨0, hn⟩) := isIso_of_mono_of_nonzero fun e =>
      h.id_ne_zero (idx ⟨0, hn⟩) (by rw [← bicone_ι_π_self b ⟨0, hn⟩, e, zero_comp])
    exact ⟨_, ⟨(asIso (b.ι ⟨0, hn⟩)).symm⟩⟩

/-- Endomorphism rings are semisimple. -/
theorem isSemisimpleRing_end (h : IsSplittingFamily k s) (X : C) : IsSemisimpleRing (End X) :=
  IsSplitFamily.isSemisimpleRing (k := k) (c := s) (p := fun i => 𝟙 (s i))
    { idem := fun i => Category.id_comp _
      orth := fun i j hij f => by simp [h.eq_zero i j hij f]
      scalar := fun i f => (h.exists_smul i f).imp fun c hc => by simpa using hc
      complete := Submodule.span_mono (by rintro f ⟨i, u, v, rfl⟩; exact ⟨i, u, v, by simp⟩)
        (h.id_mem_span X) }

end IsSplittingFamily

section Transfer

variable {k} {D : Type*} [Category* D] [Preadditive D] [Linear k D]

/-- If an identity decomposes through the family up to maps killed by a linear functor, its image
decomposes through the image of the family. -/
theorem id_mem_span_map (F : C ⥤ D) [F.Additive] [F.Linear k] (t : ι → C) {X : C}
    (N : Submodule k (X ⟶ X)) (hN : ∀ f ∈ N, F.map f = 0)
    (h : 𝟙 X ∈ Submodule.span k {f | ∃ a, ∃ u : X ⟶ t a, ∃ v : t a ⟶ X, u ≫ v = f} ⊔ N) :
    𝟙 (F.obj X) ∈ Submodule.span k
      {f | ∃ a, ∃ u : F.obj X ⟶ F.obj (t a), ∃ v : F.obj (t a) ⟶ F.obj X, u ≫ v = f} := by
  have := Submodule.mem_map_of_mem (f := F.mapLinearMap k) h
  rw [Submodule.map_sup, Submodule.map_span,
    show F.mapLinearMap k (𝟙 X) = 𝟙 (F.obj X) from F.map_id X] at this
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 this
  rw [← hxy]
  refine add_mem (Submodule.span_le.2 ?_ hx) ?_
  · rintro _ ⟨f, ⟨a, u, v, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a, F.map u, F.map v, (F.map_comp u v).symm⟩
  · obtain ⟨f, hf, rfl⟩ := hy
    simp [hN f hf]

end Transfer

section Retract

variable {k} {s : ι → C}

/-- The splitting condition passes to retracts. -/
theorem id_mem_span_of_retract {X P : C} (i : P ⟶ X) (r : X ⟶ P) (hir : i ≫ r = 𝟙 P)
    (hX : 𝟙 X ∈ Submodule.span k {f | ∃ a, ∃ u : X ⟶ s a, ∃ v : s a ⟶ X, u ≫ v = f}) :
    𝟙 P ∈ Submodule.span k {f | ∃ a, ∃ u : P ⟶ s a, ∃ v : s a ⟶ P, u ≫ v = f} := by
  let L : (X ⟶ X) →ₗ[k] (P ⟶ P) :=
    { toFun := fun f => i ≫ f ≫ r
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have := Submodule.mem_map_of_mem (f := L) hX
  rw [Submodule.map_span] at this
  have hid : L (𝟙 X) = 𝟙 P := by simpa [L] using hir
  rw [hid] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨f, ⟨a, u, v, rfl⟩, rfl⟩
  exact ⟨a, i ≫ u, v ≫ r, by simp [L]⟩

end Retract

end Canon
