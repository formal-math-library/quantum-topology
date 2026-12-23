/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Additive
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.PolRecognition
import Canon.Lemmas.RefinedNotions.Satellite.SplitAlike
import Canon.Lemmas.RefinedNotions.Satellite.SymmetrizerPieces
import Mathlib.CategoryTheory.GradedObject

/-!
# Functors of coloured links on the surfaces without dots

A functor of tuples of powers of a strand that is linear in each place is determined, on all
surfaces without dots, by the dimensions of its values: these surfaces decompose every power into
symmetric powers, between which there are no maps but scalars.

## Main definitions

* `RefinedNotions.dotFree`: the powers of a strand with the surfaces without dots.

## Main results

* `RefinedNotions.nonempty_dotFree_iso`: **equal dimensions give an isomorphism of functors** on the
  surfaces without dots.
-/

noncomputable section

namespace RefinedNotions

open CategoryTheory FoamCat Module

/-- The tuples of the powers `q^(t i) cⁿ` of a strand, with all morphisms of degree zero between
them. A dot has degree two and a cup or a cap degree zero, so these are the combinations of the
surfaces without dots. -/
abbrev dotFree (k : Type) [CommRing k] {r : ℕ} (t : Fin r → ℤ) :
    (∀ i, InducedCategory (ShiftedDottedTL k) (ShiftedDottedTL.obj k (t i))) ⥤
      (Fin r → ShiftedDottedTL k) :=
  Functor.pi fun _ => inducedFunctor _

section Multilinear

variable {k : Type} [CommRing k] {r : ℕ} {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {Φ : (Fin r → ShiftedDottedTL k) ⥤ C}

/-- A functor linear in each place takes scalars out of each place. -/
theorem map_update_smul (h : LinearInEach Φ) {A B : Fin r → ShiftedDottedTL k} (f : A ⟶ B)
    (i : Fin r) (c : k) (g : A i ⟶ B i) :
    Φ.map (Function.update f i (c • g)) = c • Φ.map (Function.update f i g) := by
  let Y : {j : Fin r // j ≠ i} → ShiftedDottedTL k := fun j => A j
  have := (h i Y).2
  let line (x : A i ⟶ A i) : (colourInsert i).obj (Y, A i) ⟶ (colourInsert i).obj (Y, A i) :=
    (Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i).map x
  let s : A ⟶ A := Function.update (𝟙 A) i (c • 𝟙 (A i))
  have hs : Φ.map s = c • 𝟙 _ := by
    have h₁ : line (c • 𝟙 (A i)) ≫ (colourInsertRestrictIso i A).hom =
        (colourInsertRestrictIso i A).hom ≫ s := by
      refine Eq.trans ?_ (colourInsertRestrictIso_naturality i s)
      refine congrArg (fun f => (colourInsert i).map f ≫ _) (Prod.ext (funext fun j => ?_) ?_)
      · change 𝟙 _ = s j
        exact (Function.update_of_ne j.2 (c • 𝟙 (A i)) (𝟙 A)).symm
      · change c • 𝟙 _ = s i
        exact (Function.update_self i (c • 𝟙 (A i)) (𝟙 A)).symm
    have h₂ : Φ.map (line (c • 𝟙 (A i))) = c • 𝟙 _ :=
      ((Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).map_smul c (𝟙 (A i))).trans
        (congrArg (c • ·) ((Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).map_id (A i)))
    rw [← cancel_epi (Φ.map (colourInsertRestrictIso i A).hom), ← Φ.map_comp, ← h₁, Φ.map_comp, h₂,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hc : (Function.update f i (c • g) : A ⟶ B) = s ≫ Function.update f i g := by
    funext j
    change _ = s j ≫ _
    rcases eq_or_ne j i with rfl | hj
    · simp only [s, Function.update_self]
      rw [Linear.smul_comp, Category.id_comp]
    · simp only [s, Function.update_of_ne hj]
      exact (Category.id_comp _).symm
  rw [hc, Φ.map_comp, hs, Linear.smul_comp, Category.id_comp]

/-- A functor linear in each place as a multilinear map of the maps between two tuples. -/
def multilinear (h : LinearInEach Φ) (A B : Fin r → ShiftedDottedTL k) :
    MultilinearMap k (fun i => A i ⟶ B i) (Φ.obj A ⟶ Φ.obj B) where
  toFun f := Φ.map f
  map_update_add' {_} f i g g' := by
    convert additiveInEach_of_lines (fun i Y => (h i Y).1) f i g g'
  map_update_smul' {_} f i c g := by convert map_update_smul h f i c g

end Multilinear

section Split

variable {k : Type} [Field k] [CharZero k] {r : ℕ} (t : Fin r → ℤ)

variable (k) in
/-- The symmetriser as a morphism. -/
abbrev cut (t : ℤ) (n : ℕ) : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t n :=
  dottedSymmetrizer k t n

variable (k) in
/-- The tuple of the symmetrisers. -/
abbrev tupleCut (t : Fin r → ℤ) (n : Fin r → ℕ) : powerTuple k t n ⟶ powerTuple k t n :=
  fun i => cut k (t i) (n i)

/-- The rest of a power of a strand as a finite sum over smaller symmetric powers. -/
theorem exists_smaller (t : ℤ) (n : ℕ) : ∃ (N : ℕ) (l : Fin N → ℕ)
    (a : ∀ x, ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t (l x))
    (b : ∀ x, ShiftedDottedTL.obj k t (l x) ⟶ ShiftedDottedTL.obj k t n), (∀ x, l x < n) ∧
      (∀ x, a x ≫ cut k t (l x) = a x) ∧ (∀ x, cut k t (l x) ≫ b x = b x) ∧
        cut k t n + ∑ x, a x ≫ b x = 𝟙 _ := by
  obtain ⟨N, c, g, h⟩ := Submodule.mem_span_set'.1 (one_sub_symmetrizer_mem (k := k) t n)
  choose l hl a b hab using fun x => (g x).2
  have hid : ∀ m, cut k t m ≫ cut k t m = cut k t m := isIdempotentElem_dottedSymmetrizer k t
  refine ⟨N, l, fun x => c x • (a x ≫ cut k t (l x)), fun x => cut k t (l x) ≫ b x, hl, fun x => ?_,
    fun x => ?_, ?_⟩
  · rw [Linear.smul_comp, Category.assoc, hid]
  · rw [← Category.assoc, hid]
  · have h₁ : ∑ x, (c x • (a x ≫ cut k t (l x))) ≫ cut k t (l x) ≫ b x = 𝟙 _ - cut k t n := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
      rw [← hab, Linear.smul_comp, Category.assoc, ← Category.assoc (cut k t _), hid]
    rw [h₁, add_sub_cancel]

/-- Functors that are linear in each place split the powers of a strand alike. -/
theorem splitAlike {F G : (Fin r → ShiftedDottedTL k) ⥤ ModuleCat.{0} k} (hF : LinearInEach F)
    (hG : LinearInEach G) : SplitAlike (powerTuple k t) (tupleCut k t) F G where
  idem n := funext fun i => isIdempotentElem_dottedSymmetrizer k (t i) (n i)
  hom_ne n m f hnm := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hnm
    have h : (tupleCut k t n ≫ f ≫ tupleCut k t m) i = 0 := symmetrizer_comp_ne (t i) (f i) hi
    exact ⟨(multilinear hF _ _).map_coord_zero i h, (multilinear hG _ _).map_coord_zero i h⟩
  hom_eq n f := by
    choose c hc using fun i => exists_symmetrizer_comp (t i) (f i)
    have h : tupleCut k t n ≫ f ≫ tupleCut k t n = fun i => c i • tupleCut k t n i := funext hc
    rw [h]
    exact ⟨∏ i, c i, (multilinear hF _ _).map_smul_univ c _,
      (multilinear hG _ _).map_smul_univ c _⟩
  exists_sum n := by
    choose N l a b hl ha hb hs using fun i => exists_smaller (k := k) (t i) (n i)
    let l' (i : Fin r) (x : Option (Fin (N i))) : ℕ := x.elim (n i) (l i)
    let a' (i : Fin r) : ∀ x : Option (Fin (N i)),
        ShiftedDottedTL.obj k (t i) (n i) ⟶ ShiftedDottedTL.obj k (t i) (l' i x)
      | none => cut k (t i) (n i)
      | some x => a i x
    let b' (i : Fin r) : ∀ x : Option (Fin (N i)),
        ShiftedDottedTL.obj k (t i) (l' i x) ⟶ ShiftedDottedTL.obj k (t i) (n i)
      | none => cut k (t i) (n i)
      | some x => b i x
    have hid : ∀ i, cut k (t i) (n i) ≫ cut k (t i) (n i) = cut k (t i) (n i) := fun i =>
      isIdempotentElem_dottedSymmetrizer k (t i) (n i)
    have ha' : ∀ i x, a' i x ≫ cut k (t i) (l' i x) = a' i x := fun i x => by
      cases x
      exacts [hid i, ha i _]
    have hb' : ∀ i x, cut k (t i) (l' i x) ≫ b' i x = b' i x := fun i x => by
      cases x
      exacts [hid i, hb i _]
    have hs' : ∀ i, ∑ x, a' i x ≫ b' i x = 𝟙 _ := fun i => by
      rw [Fintype.sum_option, ← hs i]
      exact congrArg (· + _) (hid i)
    have key : ∀ {H : (Fin r → ShiftedDottedTL k) ⥤ ModuleCat.{0} k}, LinearInEach H →
        H.map (tupleCut k t n) + ∑ s : {s : ∀ i, Option (Fin (N i)) // s ≠ fun _ => none},
          H.map ((fun i => a' i (s.1 i) : powerTuple k t n ⟶ powerTuple k t fun i => l' i (s.1 i)) ≫
            (fun i => b' i (s.1 i))) = 𝟙 _ := by
      intro H hH
      have h := (multilinear hH (powerTuple k t n) (powerTuple k t n)).map_sum
        fun i x => a' i x ≫ b' i x
      rw [Fintype.sum_eq_add_sum_subtype_ne _ fun _ => none] at h
      have h₁ : (fun i => ∑ x, a' i x ≫ b' i x) = 𝟙 (powerTuple k t n) := funext hs'
      have h₂ : (fun i => a' i none ≫ b' i none) = tupleCut k t n := funext hid
      exact (congrArg (· + _) (congrArg H.map h₂)).symm.trans
        (h.symm.trans ((congrArg H.map h₁).trans (H.map_id _)))
    refine ⟨{s : ∀ i, Option (Fin (N i)) // s ≠ fun _ => none}, inferInstance,
      fun s i => l' i (s.1 i), fun s i => a' i (s.1 i), fun s i => b' i (s.1 i), fun s => ?_,
      fun s => funext fun i => ha' i _, fun s => funext fun i => hb' i _, key hF, key hG⟩
    have hle : ∀ i x, l' i x ≤ n i := fun i x => by
      cases x
      exacts [le_rfl, (hl i _).le]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 s.2
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hi
    refine Pi.lt_def.2 ⟨fun i => hle i _, i, ?_⟩
    change l' i (s.1 i) < n i
    rw [hx]
    exact hl i x

/-- **Equal dimensions give an isomorphism of functors on the surfaces without dots.** The
isomorphism need not carry dots to dots. -/
theorem nonempty_dotFree_iso {F G : (Fin r → ShiftedDottedTL k) ⥤
      GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hF : ∀ p, LinearInEach (F ⋙ GradedObject.eval p))
    (hG : ∀ p, LinearInEach (G ⋙ GradedObject.eval p))
    (fF : ∀ m p, FiniteDimensional k (F.obj (powerTuple k t m) p))
    (fG : ∀ m p, FiniteDimensional k (G.obj (powerTuple k t m) p))
    (h : ∀ m p, finrank k (F.obj (powerTuple k t m) p) = finrank k (G.obj (powerTuple k t m) p)) :
    Nonempty (dotFree k t ⋙ F ≅ dotFree k t ⋙ G) := by
  have key : ∀ p, ∃ θ : ∀ m, F.obj (powerTuple k t m) p ≅ G.obj (powerTuple k t m) p,
      ∀ m n (f : powerTuple k t m ⟶ powerTuple k t n),
        F.map f p ≫ (θ n).hom = (θ m).hom ≫ G.map f p := fun p => by
    have : ∀ m, FiniteDimensional k ((F ⋙ GradedObject.eval p).obj (powerTuple k t m)) := (fF · p)
    have : ∀ m, FiniteDimensional k ((G ⋙ GradedObject.eval p).obj (powerTuple k t m)) := (fG · p)
    exact (splitAlike t (hF p) (hG p)).exists_natural (h · p)
  choose θ hθ using key
  exact ⟨NatIso.ofComponents (fun m => GradedObject.isoMk _ _ fun p => θ p m) fun {m n} f =>
    funext fun p => hθ p m n fun i => (f i).hom⟩

/-- **Equal dimensions identify the homology of a functor of tangle complexes with a multilinear
functor**, on the surfaces without dots. -/
theorem nonempty_dotFree_homology_iso {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
    (hΦ : LinearInEach Φ) (F : KirbyColour.MultilinearFunctor k r)
    (fΦ : ∀ m p, FiniteDimensional k
      ((Φ ⋙ tautologicalHomology k).obj (powerTuple k t m) p))
    (fF : ∀ m p, FiniteDimensional k (F.toFunctor.obj (powerTuple k t m) p))
    (h : ∀ m p, finrank k ((Φ ⋙ tautologicalHomology k).obj (powerTuple k t m) p) =
      finrank k (F.toFunctor.obj (powerTuple k t m) p)) :
    Nonempty (dotFree k t ⋙ Φ ⋙ tautologicalHomology k ≅ dotFree k t ⋙ F.toFunctor) :=
  nonempty_dotFree_iso t (fun _ => hΦ.comp ((linearCoyoneda k _).obj _)) F.linearInEach_eval fΦ fF h

end Split

end RefinedNotions
