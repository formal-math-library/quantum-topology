/-
A part of a surface given by a small oriented model.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# Parts of a surface given by a model

A few oriented triangles on a few places, whose combinatorics are checked once, give a coherently
oriented part of every surface complex in which these triangles are positive and the other sets of
places are no simplices.

## Main definitions

* `IsPartModel`: the conditions on the model.
* `modelComplex`: the model with its places renumbered.

## Main results

* `IsPartModel.part`: the part is coherent and its free darts are those of the model.
-/

open PreAbstractSimplicialComplex TuraevViro.Surfaces Function

namespace ShortProofs.TuraevViroExtended

/-- The simplices `F` and the oriented triangles `L` of a small coherently oriented complex, in
which two triangles at a vertex are equal or share an edge there. -/
structure IsPartModel {m : ℕ} (F : Finset (Finset (Fin m))) (L : List (Fin m × Fin m × Fin m)) :
    Prop where
  nonempty : ∀ u ∈ F, u.Nonempty
  down_closed : ∀ u ∈ F, ∀ w ∈ u.powerset, w.Nonempty → w ∈ F
  cover : ∀ u ∈ F, ∃ p ∈ L, u ⊆ {p.1, p.2.1, p.2.2}
  positive : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → {i, j, k} ∈ F →
    (i, j, k) ∈ L ∨ (i, k, j) ∈ L
  unique : ∀ i j k k' : Fin m, (i, j, k) ∈ L → (i, j, k') ∈ L → k = k'
  oneSided : ∀ i j : Fin m, i ≠ j → {i, j} ∈ F →
    (∀ k, (i, j, k) ∉ L) → ¬∀ k, (j, i, k) ∉ L
  twoFree : ∀ i j j' : Fin m, i ≠ j → i ≠ j' → {i, j} ∈ F → {i, j'} ∈ F →
    (∀ k, (i, j, k) ∉ L) → (∀ k, (i, j', k) ∉ L) → j = j'
  card_le_three : ∀ u ∈ F, u.card ≤ 3
  dart_at : ∀ i : Fin m, ∃ j, i ≠ j ∧ {i, j} ∈ F
  meet : ∀ s ∈ F, ∀ t ∈ F, s.card = 3 → t.card = 3 → ∀ w ∈ s, w ∈ t →
    s = t ∨ ∃ u ∈ s, u ≠ w ∧ u ∈ t

variable {m n : ℕ} {F : Finset (Finset (Fin m))} {L : List (Fin m × Fin m × Fin m)}

/-- The model with its places renumbered by `σ`. -/
def modelComplex (hM : IsPartModel F L) (σ : Equiv.Perm (Fin m)) :
    PreAbstractSimplicialComplex (Fin m) where
  faces := {u | u.image σ.symm ∈ F}
  isRelLowerSet_faces := fun _ hu =>
    ⟨Finset.image_nonempty.1 (hM.nonempty _ hu), fun _ hw hne => hM.down_closed _ hu _
      (Finset.mem_powerset.2 (Finset.image_subset_image hw)) (hne.image _)⟩

/-- Three entries after a map. -/
theorem comp_vecThree {α β : Type*} (f : α → β) (x y z : α) :
    f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

/-- **The part.**  Where the triangles of the model are positive and its other sets of places are
no simplices, its simplices are simplices, it is coherently oriented and the model gives its free
darts. -/
theorem IsPartModel.part (hM : IsPartModel F L) {σ : Equiv.Perm (Fin m)} {ε : Fin m → Fin n}
    (hε : Injective ε) {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    (hP : IsTriangleOrder K P)
    (hpos : ∀ p ∈ L, ![ε (σ p.1), ε (σ p.2.1), ε (σ p.2.2)] ∈ P)
    (hout : ∀ w, w.Nonempty → w ∉ F → w.image (ε ∘ σ) ∉ K.faces) :
    (∀ u ∈ (modelComplex hM σ).faces, u.image ε ∈ K.faces) ∧
      (∀ u : Finset (Fin m), u.image ε ∈ K.faces → u ∈ (modelComplex hM σ).faces) ∧
      IsCoherent (modelComplex hM σ) {t | ε ∘ t ∈ P} ∧
      ∀ d : (modelComplex hM σ).Dart, IsFree {t | ε ∘ t ∈ P} d ↔
        ∀ k, (σ.symm d.1.1, σ.symm d.1.2, k) ∉ L := by
  have hin : ∀ {u : Finset (Fin m)}, u.image σ.symm ∈ F → u.image ε ∈ K.faces := by
    intro u hu
    obtain ⟨p, hp, hsub⟩ := hM.cover _ hu
    obtain ⟨-, -, -, hf⟩ := hP.triangle _ _ _ (hpos p hp)
    refine (K.isRelLowerSet_faces hf).2 (fun z hz => ?_)
      ((Finset.image_nonempty.1 (hM.nonempty _ hu)).image ε)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have := hsub (Finset.mem_image_of_mem σ.symm hi)
    simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq] at this ⊢
    rcases this with rfl | rfl | rfl <;> simp
  have hback : ∀ u : Finset (Fin m), u.image ε ∈ K.faces → u.image σ.symm ∈ F := fun u hu =>
    by_contra fun h => hout _ ((Finset.image_nonempty.1 (K.isRelLowerSet_faces hu).1).image _) h
      (by rwa [Finset.image_image, show (ε ∘ σ) ∘ σ.symm = ε from funext fun i => by simp])
  have hmem : ∀ i j k, ![σ i, σ j, σ k] ∈ {t | ε ∘ t ∈ P} ↔ (i, j, k) ∈ L := by
    intro i j k
    rw [Set.mem_ofPred_eq, comp_vecThree]
    refine ⟨fun h => ?_, fun h => hpos _ h⟩
    obtain ⟨h12, h13, h23, hf⟩ := hP.triangle _ _ _ h
    refine (hM.positive i j k (ne_of_apply_ne (ε ∘ σ) h12) (ne_of_apply_ne (ε ∘ σ) h13)
      (ne_of_apply_ne (ε ∘ σ) h23) ?_).resolve_right fun h' => hP.asymm _ _ _ h (hpos _ h')
    have := hback {σ i, σ j, σ k} (by simpa using hf)
    simpa using this
  have hfree : ∀ d : (modelComplex hM σ).Dart, IsFree {t | ε ∘ t ∈ P} d ↔
      ∀ k, (σ.symm d.1.1, σ.symm d.1.2, k) ∉ L := fun d =>
    σ.forall_congr_right.symm.trans (forall_congr' fun k => not_congr (by
      rw [← hmem, σ.apply_symm_apply, σ.apply_symm_apply]))
  refine ⟨fun u hu => hin hu, hback, ?_, hfree⟩
  have hne : ∀ d : (modelComplex hM σ).Dart,
      σ.symm d.1.1 ≠ σ.symm d.1.2 ∧ ({σ.symm d.1.1, σ.symm d.1.2} : Finset (Fin m)) ∈ F :=
    fun d => ⟨σ.symm.injective.ne d.2.1, by
      have : ({d.1.1, d.1.2} : Finset (Fin m)).image σ.symm ∈ F := d.2.2
      simpa using this⟩
  have hcard : ∀ u : Finset (Fin m), (u.image σ.symm).card = u.card := fun u =>
    Finset.card_image_of_injective _ σ.symm.injective
  constructor
  case rotate =>
    intro a b c h
    rw [Set.mem_ofPred_eq, comp_vecThree] at h ⊢
    exact hP.rotate _ _ _ h
  case triangle =>
    intro a b c h
    rw [Set.mem_ofPred_eq, comp_vecThree] at h
    obtain ⟨h12, h13, h23, hf⟩ := hP.triangle _ _ _ h
    exact ⟨ne_of_apply_ne ε h12, ne_of_apply_ne ε h13, ne_of_apply_ne ε h23,
      hback _ (by simpa using hf)⟩
  case positive =>
    intro a b c hab hac hbc hf
    simp only [Set.mem_ofPred_eq, comp_vecThree]
    exact hP.positive _ _ _ (hε.ne hab) (hε.ne hac) (hε.ne hbc) (by simpa using hin hf)
  case asymm =>
    intro a b c h h'
    rw [Set.mem_ofPred_eq, comp_vecThree] at h h'
    exact hP.asymm _ _ _ h h'
  case unique =>
    intro a b c c' h h'
    rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, ← σ.apply_symm_apply c, hmem] at h
    rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, ← σ.apply_symm_apply c', hmem] at h'
    exact σ.symm.injective (hM.unique _ _ _ _ h h')
  case oneSided =>
    intro d hd hd'
    exact hM.oneSided _ _ (hne d).1 (hne d).2 ((hfree d).1 hd) ((hfree d.swap).1 hd')
  case twoFree =>
    intro d d' e hd hd' _ h _
    have hd'' := (hfree d').1 hd'
    obtain ⟨h1, h2⟩ := hne d'
    rw [← h] at hd'' h1 h2
    exact Subtype.ext (Prod.ext h (σ.symm.injective
      (hM.twoFree _ _ _ (hne d).1 h1 (hne d).2 h2 ((hfree d).1 hd) hd'')))
  case card_le_three =>
    intro u hu
    exact hcard u ▸ hM.card_le_three _ hu
  case dart_at =>
    intro x
    obtain ⟨j, hj, hjF⟩ := hM.dart_at (σ.symm x)
    refine ⟨⟨(x, σ j), fun e : x = σ j => hj (by rw [e, σ.symm_apply_apply]), ?_⟩, rfl⟩
    show ({x, σ j} : Finset (Fin m)).image σ.symm ∈ F
    simpa using hjF
  case joined =>
    intro w G hG s t hs ht hs3 ht3 hws hwt hGs
    rcases hM.meet _ hs _ ht (by rw [hcard, hs3]) (by rw [hcard, ht3]) (σ.symm w)
      (Finset.mem_image_of_mem _ hws) (Finset.mem_image_of_mem _ hwt) with e | ⟨u, hus, huw, hut⟩
    · exact Finset.image_injective σ.symm.injective e ▸ hGs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hus
    obtain ⟨u', hu', he⟩ := Finset.mem_image.1 hut
    rw [σ.symm.injective he] at hu'
    have huw' : u ≠ w := fun e => huw (congrArg σ.symm e)
    have third : ∀ r : Finset (Fin m), r.card = 3 → u ∈ r → w ∈ r →
        ∃ A, A ≠ u ∧ A ≠ w ∧ r = {A, u, w} := fun r h3 hur hwr => by
      obtain ⟨A, hA⟩ := Finset.card_eq_one.1 (show ((r.erase u).erase w).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huw'.symm, hwr⟩),
          Finset.card_erase_of_mem hur, h3])
      have hAr : A ∈ (r.erase u).erase w := hA ▸ Finset.mem_singleton_self A
      simp only [Finset.mem_erase] at hAr
      refine ⟨A, hAr.2.1, hAr.1, ?_⟩
      rw [← Finset.insert_erase hur, ← Finset.insert_erase
        (Finset.mem_erase.2 ⟨huw'.symm, hwr⟩), hA]
      ext
      simp
      tauto
    obtain ⟨A, hA₁, hA₂, rfl⟩ := third s hs3 hu hws
    obtain ⟨B, hB₁, hB₂, rfl⟩ := third t ht3 hu' hwt
    exact (hG u A B huw' hA₁ hA₂ hB₁ hB₂ hs ht).1 hGs

end ShortProofs.TuraevViroExtended
