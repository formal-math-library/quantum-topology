/-
The diagram on the cuts of an interval if gluing is invertible.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutCocone
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim

/-!
# Invertible gluing maps

If there is one label and the gluing maps at one end are isomorphisms, then the homotopy colimit
over the cuts is quasi-isomorphic to the value at one cut.

## Main results

* `PLBlob.CutDiagram.quasiIso_cutCocone`.
-/

open CategoryTheory Limits MonoidalCategory
open FurtherProofs.BlobGluing FieldTheoryResults.BlobGluing

universe w v u

noncomputable section

namespace PLBlob.CutDiagram

theorem isIso_upperMap {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V]
    [MonoidalCategory V] {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E : C × Obj → V}
    (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
      H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
    {e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u} (he : ∀ u v h, IsIso (e u v h)) :
    ∀ (u : C × Obj) (l : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1)),
      IsIso (upperMap c e u l [] h (List.nil_sublist l))
  | u, [], h => by
    rw [upperMap_refl]
    infer_instance
  | u, v :: l, h => by
    have := isIso_upperMap c he v l (List.pairwise_cons.1 h).2
    rw [upperMap_drop c e u v l [] h (List.nil_sublist l)]
    exact IsIso.comp_isIso' (MonoidalCategory.whiskerLeft_isIso _ _)
      (he u v ((List.pairwise_cons.1 h).1 v List.mem_cons_self))

variable {K : Type w} [CommRing K] {C Obj : Type} [LinearOrder C] [Unique Obj]
  {H : ∀ u v : C × Obj, u.1 < v.1 → ChainComplex (ModuleCat.{w} K) ℕ}
  {E S : C × Obj → ChainComplex (ModuleCat.{w} K) ℕ}
  {c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h')}
  {e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u}
  {s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v}
  {T : ChainComplex (ModuleCat.{w} K) ℕ} {t : ∀ u : C × Obj, S u ⊗ E u ⟶ T}

/-- The homotopy colimit over the cuts if the gluing maps at the second end are isomorphisms. -/
theorem quasiIso_cutCocone [Nonempty C] (hc he hs ht) (he' : ∀ u v h, IsIso (e u v h))
    (ht' : ∀ u, IsIso (t u)) : QuasiIso (hocolimDesc (cutCocone c e s t hc he hs ht)) := by
  have h1 (x) : IsIso ((cutCocone c e s t hc he hs ht).ι.app x) := by
    have h2 : IsIso (Sigma.ι (summand H E S x.ofDual.1) default) := by
      rw [← coproductUniqueIso_inv]
      infer_instance
    have h3 (l h hl) : IsIso (total c e t l h hl) := by
      cases l with
      | nil => exact absurd rfl hl
      | cons u l =>
        have := isIso_upperMap c he' u l h
        exact IsIso.comp_isIso' (MonoidalCategory.whiskerLeft_isIso _ _) (ht' u)
    have h4 : IsIso (Sigma.ι (summand H E S x.ofDual.1) default ≫
        totalSum c e t x.ofDual.1 x.ofDual.2) := by
      rw [ι_totalSum]
      exact h3 ..
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (Sigma.ι (summand H E S x.ofDual.1) default) _ _ h4
  have h5 (x q) : Function.Bijective (((cutCocone c e s t hc he hs ht).ι.app x).f q) :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨r⟩ := ‹Nonempty C›
  refine quasiIso_hocolimDesc _ (fun x q => (h5 x q).1) fun q =>
    ⟨PUnit, fun _ => .id, fun _ => .toDual ⟨{r}, Finset.singleton_nonempty r⟩,
      fun _ x => .toDual ⟨insert r x.ofDual.1, Finset.insert_nonempty r _⟩,
      fun b => ⟨Finset.univ, by simp, by simp⟩, fun _ x y h => Finset.insert_subset_insert r h,
      fun _ x => Finset.subset_insert r _,
      fun _ x => Finset.singleton_subset_iff.2 (Finset.mem_insert_self r _),
      fun _ b => (h5 _ q).2 b, fun _ x b _ => (h5 _ q).2 b⟩

end PLBlob.CutDiagram

end
