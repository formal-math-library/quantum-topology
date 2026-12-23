import Canon.Lemmas.Links3.Proofs.StableMappingClass.ListComplex
import Canon.Lemmas.StableMappingClass.Stability.General
import Canon.Published3.HomologicalStability.Tower

/-!
# Towers of groups with homological stability

The hypotheses of Quillen's argument for homological stability, on complexes of lists and on
complexes of ordered simplices.

## Main results

* `Published3.Links.StabilityTower.exists_standardFaces_iff`: standard faces are standard simplices,
  with names for their stabilisers.
* `Published3.Links.StabilityTower.exists_stabilityTower_iff`: the hypotheses on a tower agree.
-/

open MulAction StableMappingClass.GroupStability

namespace Published3.Links.StabilityTower

open ListComplexes

variable {G V : Type} [Group G] [MulAction G V] {C : ListComplex G V}

/-- The group takes a simplex to another one exactly when it does so for the lists. -/
theorem smul_eq_iff {k : ℕ} (g : G) (σ τ : (orderedEquiv C).simplices k) :
    g • σ.1 = τ.1 ↔ g • faceEquiv C k σ = faceEquiv C k τ := by
  rw [← faceEquiv_smul, (faceEquiv C k).injective.eq_iff, Subtype.ext_iff]

/-- **Standard faces.** The homomorphisms `f k` and the tuples `σ k` with `k ≤ m` entries, written
as lists, are part of the data `StandardFaces` exactly when the tuples are standard simplices and
`f k` identifies `L k` with the stabiliser of `σ k`. -/
theorem exists_standardFaces_iff {L : ℕ → Type} [∀ k, Group (L k)] {m : ℕ} (f : ∀ k, L k →* G)
    (σ : ∀ k ≤ m, Fin k → V) :
    (∃ D : StandardFaces C L m, D.incl = f ∧ ∀ k hk, (D.base k hk).list = List.ofFn (σ k hk)) ↔
      IsStandardFamily (orderedEquiv C) m σ ∧ ∀ k (hk : k ≤ m), Function.Injective (f k) ∧
        stabilizer G (σ k hk) = (f k).range := by
  constructor
  · rintro ⟨D, rfl, h⟩
    have hmem {k} (hk : k ≤ m) : σ k hk ∈ (orderedEquiv C).simplices k := by
      change List.ofFn (σ k hk) ∈ C.faces k
      exact h k hk ▸ (D.base k hk).2
    have hb {k} (hk : k ≤ m) : D.base k hk = faceEquiv C k ⟨σ k hk, hmem hk⟩ :=
      Subtype.ext (h k hk)
    have hst (k) (hk : k ≤ m) : stabilizer G (σ k hk) = (D.incl k).range := by
      ext g
      rw [mem_stabilizer_iff, smul_eq_iff g ⟨_, hmem hk⟩ ⟨_, hmem hk⟩, ← hb]
      refine ⟨D.mem_range k hk g, ?_⟩
      rintro ⟨l, rfl⟩
      exact D.smul_base k hk l
    refine ⟨⟨fun {k} hk => hmem hk, fun {k} hk τ hτ => ?_, fun {k} hk i => ?_⟩,
      fun k hk => ⟨D.incl_injective k hk, hst k hk⟩⟩
    · obtain ⟨g, hg⟩ := D.transitive k hk (faceEquiv C k ⟨τ, hτ⟩)
      exact ⟨g, (smul_eq_iff g ⟨_, hmem hk⟩ ⟨_, hτ⟩).2 (hb hk ▸ hg)⟩
    · obtain ⟨c, hc, he⟩ := D.face_eq k hk i
      refine ⟨c, (smul_eq_iff c ⟨_, hmem hk.le⟩ ((orderedEquiv C).face i ⟨_, hmem hk⟩)).2 ?_, ?_⟩
      · rw [← hb, he, hb, faceEquiv_face]
      · rw [hst]
        rintro _ ⟨l, rfl⟩
        exact hc l
  · rintro ⟨hσ, h⟩
    have hle {k} (hk : k < m) (l : L (k + 1)) : f (k + 1) l ∈ (f k).range := by
      have hl : f (k + 1) l ∈ stabilizer G (σ (k + 1) hk) := (h _ hk).2 ▸ ⟨l, rfl⟩
      obtain ⟨c, hc, hcomm⟩ := hσ.exists_smul_eq_face hk 0
      rw [← (h k hk.le).2, mem_stabilizer_iff, ← smul_left_cancel_iff c, smul_smul, hcomm _ hl,
        mul_smul, hc]
      exact congrArg (Fin.removeNth 0) (mem_stabilizer_iff.1 hl)
    refine ⟨{
      incl := f
      down := fun k => if hk : k < m then
        (MonoidHom.ofInjective (h k hk.le).1).symm.toMonoidHom.comp
          ((f (k + 1)).codRestrict _ (hle hk)) else 1
      base := fun k hk => faceEquiv C k ⟨σ k hk, hσ.mem hk⟩
      incl_comp_down := fun k hk => ?_
      incl_injective := fun k hk => (h k hk).1
      smul_base := fun k hk l => ?_
      mem_range := fun k hk g hg => ?_
      transitive := fun k hk w => ?_
      face_eq := fun k hk i => ?_ }, rfl, fun _ _ => rfl⟩
    · ext l
      simp [hk]
    · rw [← smul_eq_iff]
      exact mem_stabilizer_iff.1 ((h k hk).2 ▸ ⟨l, rfl⟩)
    · rw [← (h k hk).2, mem_stabilizer_iff]
      exact (smul_eq_iff ..).2 hg
    · obtain ⟨τ, rfl⟩ := (faceEquiv C k).surjective w
      obtain ⟨g, hg⟩ := hσ.exists_smul_eq hk τ.2
      exact ⟨g, (smul_eq_iff g ⟨_, hσ.mem hk⟩ τ).1 hg⟩
    · obtain ⟨c, hc, hcomm⟩ := hσ.exists_smul_eq_face hk i
      refine ⟨c, fun l => hcomm _ ((h _ hk).2 ▸ ⟨l, rfl⟩), ?_⟩
      rw [← faceEquiv_face]
      exact (smul_eq_iff c ⟨_, hσ.mem _⟩ ((orderedEquiv C).face i ⟨_, hσ.mem hk⟩)).1 hc

/-- **Towers with homological stability.** The hypotheses of `StabilityTower` on the homomorphisms
`f` and the complexes of lists `C` hold exactly when `f` and the corresponding complexes of ordered
simplices satisfy those of Quillen's argument. -/
theorem exists_stabilityTower_iff {G V : ℕ → Type} [∀ n, Group (G n)] [∀ n, MulAction (G n) (V n)]
    (f : ∀ ⦃m n : ℕ⦄, m ≤ n → G m →* G n) (C : ∀ n, ListComplex (G n) (V n)) :
    (∃ T : StabilityTower G V, (∀ m n (h : m ≤ n), T.incl h = f h) ∧ T.complex = C) ↔
      IsStabilityTower f fun n => orderedEquiv (C n) := by
  constructor
  · rintro ⟨T, hf, rfl⟩
    have hf' : f = fun _ _ h => T.incl h := funext fun m => funext fun n => funext fun h =>
      (hf m n h).symm
    subst hf'
    have hcomp {a b c} (hab : a ≤ b) (hbc : b ≤ c) (x : G a) :
        T.incl hbc (T.incl hab x) = T.incl (hab.trans hbc) x :=
      DFunLike.congr_fun (T.incl_trans hab hbc) x
    refine ⟨⟨fun n x => T.incl_injective le_rfl (hcomp le_rfl le_rfl x),
      fun _ _ _ hab hbc x => hcomp hab hbc x⟩, T.incl_injective, fun n => ?_⟩
    obtain ⟨hσ, h⟩ := (exists_standardFaces_iff (C := T.complex n)
      (fun k => T.incl (Nat.sub_le n k))
      fun k hk => ((faceEquiv (T.complex n) k).symm (T.base n k hk)).1).1
        ⟨T.standardFaces n n le_rfl, rfl, fun k hk => (congrArg Subtype.val
          ((faceEquiv (T.complex n) k).apply_symm_apply (T.base n k hk))).symm⟩
    exact ⟨_, hσ, fun k hk => (h k hk).2⟩
  · intro h
    choose σ hσ hst using h.exists_isStandardFamily
    choose D hD hb using fun n => (exists_standardFaces_iff (C := C n)
      (fun k => f (n.sub_le k)) (σ n)).2 ⟨hσ n, fun k hk => ⟨h.injective _, hst n k hk⟩⟩
    have hD' (n k) (l : G (n - k)) : (D n).incl k l = f (n.sub_le k) l :=
      DFunLike.congr_fun (congrFun (hD n) k) l
    refine ⟨{
      incl := fun {a b} hab => f hab
      incl_trans := fun hab hbc => MonoidHom.ext fun x => h.directedSystem.map_map hab hbc x
      incl_injective := fun hab => h.injective hab
      complex := C
      base := fun n k hk => (D n).base k hk
      transitive := fun n k hk => (D n).transitive k hk
      smul_base := fun n k hk l => hD' n k l ▸ (D n).smul_base k hk l
      mem_range := fun n k hk g hg => by
        rw [← congrFun (hD n) k]
        exact (D n).mem_range k hk g hg
      face_eq := fun n k hk i => by
        rw [← congrFun (hD n) (k + 1)]
        exact (D n).face_eq k hk i }, fun _ _ _ => rfl, rfl⟩

end Published3.Links.StabilityTower
