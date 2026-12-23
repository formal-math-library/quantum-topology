/-
The corners after a bistellar flip.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation

/-!
# Quasi-regularity after a flip

A triangulation without ideal vertices is quasi-regular exactly when each of its tetrahedra has
four different corners. After a flip the corner of a new tetrahedron with a given name is the old
corner with that name, except at a flip of a single tetrahedron, where the remaining name is that
of a new vertex inside it. So the flip keeps quasi-regularity as soon as, at a flip of two
tetrahedra, their apexes are different points.

## Main results

* `SpineCalculus.isQuasiRegular_of_corner_injective`: four different corners suffice.
* `SpineCalculus.Flip.Patch.corner_flipped_inr`: the corners of the new tetrahedra.
* `SpineCalculus.Flip.Patch.isQuasiRegular_flipped`: quasi-regularity after a flip.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- Glued corners are one point. -/
theorem corner_perm {T : GluedTetrahedra M} (hI : ∀ t a, ¬ T.ideal t a) (f : T.Face) {b : Fin 4}
    (hb : b ≠ (T.side (f, false)).2) :
    corner T hI (T.side (f, true)).1 (T.perm f b) = corner T hI (T.side (f, false)).1 b := by
  refine congrArg T.homeo (Quot.sound ?_).symm
  refine ⟨f, rfl, Pi.single_eq_of_ne hb.symm _, rfl, funext fun c => ?_⟩
  show (Pi.single (T.perm f b) 1 : Fin 4 → ℝ) c = (Pi.single b 1 : Fin 4 → ℝ) ((T.perm f).symm c)
  simp [Pi.single_apply, Equiv.symm_apply_eq]

open Classical in
/-- A triangulation without ideal vertices in which each tetrahedron has four different corners is
quasi-regular: the weight that a point gives to each vertex does not depend on its coordinates. -/
theorem isQuasiRegular_of_corner_injective {T : GluedTetrahedra M} (hI : ∀ t a, ¬ T.ideal t a)
    (h : ∀ t, Function.Injective (corner T hI t)) : T.IsQuasiRegular := by
  refine ⟨hI, fun t x y hxy => Subtype.ext (funext fun b => ?_)⟩
  let F : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → ℝ := fun p =>
    ∑ a, if corner T hI p.1 a = corner T hI t b then (p.2 : Fin 4 → ℝ) a else 0
  have hF : ∀ p q, GlueStep T.side T.perm T.ideal p q → F p = F q := by
    rintro ⟨u, z⟩ ⟨u', z'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    refine Eq.trans ?_ (Equiv.sum_comp (T.perm f) _)
    refine sum_congr rfl fun c _ => ?_
    have hz : (z' : Fin 4 → ℝ) (T.perm f c) = (z : Fin 4 → ℝ) c := by simp [h4]
    obtain rfl | hc := eq_or_ne c (T.side (f, false)).2
    · simp [hz, h2]
    · simp only [corner_perm hI f hc, hz]
  have hFt : ∀ z, F ⟨t, z⟩ = (z : Fin 4 → ℝ) b := fun z => by
    simp [F, (h t).eq_iff]
  have := QuotInvariant.apply_eq_of_mk_eq hF (a := ⟨t, x⟩) (b := ⟨t, y⟩) (T.homeo.injective hxy)
  rwa [hFt, hFt] at this

namespace Flip

/-- The weights of a vertex are one at its name. -/
theorem weight_single (p : Fin 5) (π : Perm (Fin 4)) (a : Fin 4) :
    weight p π ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = Pi.single (name p π a) 1 := by
  funext w
  obtain rfl | hw := eq_or_ne w p
  · rw [weight_self, Pi.single_eq_of_ne (name_ne _ _ _).symm]
  · rw [← name_place π hw, weight_name]
    show (Pi.single a 1 : Fin 4 → ℝ) _ = _
    rw [Pi.single_apply, Pi.single_apply]
    simp only [(name_injective p π).eq_iff]

namespace Patch

variable [T2Space M] {T : GluedTetrahedra M} {P : Finset (Fin 5)} (X : Patch T P)
  (ord : ↥Pᶜ → Perm (Fin 4)) (hI : ∀ t a, ¬ T.ideal t a) (hP : P.Nonempty) (hQ : Pᶜ.Nonempty)

/-- A corner of a new tetrahedron is the corner with its name of any old tetrahedron that has this
name. -/
theorem corner_flipped_inr (q : ↥Pᶜ) (a : Fin 4) (p : ↥P) (h : (p : Fin 5) ≠ name q (ord q) a) :
    corner (X.flipped ord hI hP hQ) (X.not_ideal_flipped ord hI hP hQ) (.inr q) a =
      corner T hI (X.tet p) (place p (X.order p) (name q (ord q) a)) := by
  refine landing_weight (X.agree_point hI) _ p _ ?_
  show shift (P := Pᶜ) _ (weight q (ord q) _) = _
  rw [weight_single, weight_single, name_place _ h.symm]
  refine shift_eq_self _ (fun i => ?_) (q := (p : Fin 5)) (by simp)
    (Pi.single_eq_of_ne h _)
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- At a flip of one tetrahedron the remaining name is that of a new vertex at its barycentre. -/
theorem corner_flipped_centre (q : ↥Pᶜ) (a : Fin 4) (p : ↥P) (hp : P = {(p : Fin 5)})
    (ha : name q (ord q) a = p) :
    corner (X.flipped ord hI hP hQ) (X.not_ideal_flipped ord hI hP hQ) (.inr q) a =
      point T hI (X.tet p) stdSimplex.barycenter := by
  have hc : Pᶜ.card = 4 := by rw [hp, card_compl, card_singleton]; rfl
  have hle : least (P := Pᶜ) (by rwa [compl_compl]) (Pi.single (p : Fin 5) (1 : ℝ)) = 1 :=
    le_antisymm ((Finset.inf'_le _ (by simp)).trans (Pi.single_eq_same _ _).le)
      (Finset.le_inf' _ _ fun i hi => by
        rw [compl_compl, hp, mem_singleton] at hi
        rw [hi, Pi.single_eq_same])
  refine landing_weight (X.agree_point hI) _ p _ (funext fun v => ?_)
  show shift (P := Pᶜ) _ (weight q (ord q) _) v = _
  rw [weight_single, ha]
  obtain rfl | hv := eq_or_ne v (p : Fin 5)
  · rw [weight_self, shift, if_neg (by simp), hle, Pi.single_eq_same, sub_self]
  · have hvP : v ∈ Pᶜ := by rw [mem_compl, hp, mem_singleton]; exact hv
    rw [shift, if_pos hvP, hle, Pi.single_eq_of_ne hv, compl_compl, hc,
      show P.card = 1 by rw [hp, card_singleton],
      ← name_place (X.order p) hv, weight_name]
    show _ = ((Fintype.card (Fin 4) : ℝ))⁻¹
    norm_num

/-- A flip keeps quasi-regularity, if at a flip of two tetrahedra their apexes differ. -/
theorem isQuasiRegular_flipped (hT : T.IsQuasiRegular)
    (hapex : P.card = 2 → ∀ p p' : ↥P, p ≠ p' →
      corner T hT.1 (X.tet p) (place p (X.order p) p') ≠
        corner T hT.1 (X.tet p') (place p' (X.order p') p)) :
    (X.flipped ord hT.1 hP hQ).IsQuasiRegular := by
  refine isQuasiRegular_of_corner_injective (X.not_ideal_flipped ord hT.1 hP hQ) ?_
  rintro (t | q) a b hab
  · exact cornerPoint_injective hT t.1 hab
  by_contra hne
  have hvw := (name_injective (q : Fin 5) (ord q)).ne hne
  by_cases h : ∃ p : ↥P, (p : Fin 5) ≠ name q (ord q) a ∧ (p : Fin 5) ≠ name q (ord q) b
  · obtain ⟨p, ha, hb⟩ := h
    rw [X.corner_flipped_inr ord hT.1 hP hQ q a p ha,
      X.corner_flipped_inr ord hT.1 hP hQ q b p hb] at hab
    have := cornerPoint_injective hT (X.tet p) hab
    exact hvw (by rw [← name_place (X.order p) ha.symm, this, name_place _ hb.symm])
  have hne' : ∀ (c : Fin 4) (p : ↥P), P = {(p : Fin 5)} → name q (ord q) c = p → ∀ t d,
      corner (X.flipped ord hT.1 hP hQ) (X.not_ideal_flipped ord hT.1 hP hQ) (.inr q) c ≠
        corner T hT.1 t d := fun c p hp hc t d he => by
    obtain ⟨i, hi⟩ := exists_eq_single_of_tetrahedronMap_eq hT (u := X.tet p)
      (y := simplexPoint hT _ stdSimplex.barycenter)
      ((X.corner_flipped_centre ord hT.1 hP hQ q c p hp hc).symm.trans he)
    obtain ⟨j, hj⟩ := exists_ne i
    have h0 := (congrFun hi j).trans (Pi.single_eq_of_ne hj _)
    exact (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) h0
  push Not at h
  have hsub : P ⊆ {name q (ord q) a, name q (ord q) b} := fun v hv => by
    rcases eq_or_ne v (name q (ord q) a) with rfl | hva
    · simp
    · exact mem_insert_of_mem (mem_singleton.2 (h ⟨v, hv⟩ hva))
  by_cases haP : name q (ord q) a ∈ P <;> by_cases hbP : name q (ord q) b ∈ P
  · have hP2 : P.card = 2 := by
      rw [← card_pair hvw]
      exact congrArg card (hsub.antisymm (by simp [insert_subset_iff, haP, hbP]))
    rw [X.corner_flipped_inr ord hT.1 hP hQ q a ⟨_, hbP⟩ hvw.symm,
      X.corner_flipped_inr ord hT.1 hP hQ q b ⟨_, haP⟩ hvw] at hab
    exact hapex hP2 ⟨_, hbP⟩ ⟨_, haP⟩ (fun h' => hvw.symm (congrArg Subtype.val h')) hab
  · have hP1 : P = {name q (ord q) a} := subset_antisymm
      (fun v hv => mem_singleton.2 (by_contra fun hva => hbP (h ⟨v, hv⟩ hva ▸ hv)))
      (singleton_subset_iff.2 haP)
    exact hne' a ⟨_, haP⟩ hP1 rfl _ _
      (hab.trans (X.corner_flipped_inr ord hT.1 hP hQ q b ⟨_, haP⟩ hvw))
  · have hP1 : P = {name q (ord q) b} := subset_antisymm
      (fun v hv => mem_singleton.2 (by
        rcases mem_insert.1 (hsub hv) with rfl | h'
        exacts [absurd hv haP, mem_singleton.1 h']))
      (singleton_subset_iff.2 hbP)
    exact hne' b ⟨_, hbP⟩ hP1 rfl _ _
      (hab.symm.trans (X.corner_flipped_inr ord hT.1 hP hQ q a ⟨_, hbP⟩ hvw.symm))
  · obtain ⟨p, hp⟩ := hP
    rcases mem_insert.1 (hsub hp) with rfl | h'
    exacts [haP hp, hbP (mem_singleton.1 h' ▸ hp)]

end Patch

end Flip

end SpineCalculus

end
