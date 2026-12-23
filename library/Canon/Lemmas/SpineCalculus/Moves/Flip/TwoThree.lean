/-
A flip of two tetrahedra as a 2–3 H-move.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked

/-!
# A flip of two tetrahedra is a 2–3 H-move

A 2–3 move names the poles `0`, `4` and the equator `1`, `2`, `3`. A permutation `σ` of the five
names that takes the poles to the two missed names of a site reads the site with these names. When
the orders of the vertices so obtained have the signs asked of a 2–3 move, the flip of a linked
triangulation without free vertices is a 2–3 H-move.

## Main definitions

* `SpineCalculus.Flip.stdOrder`: an order of vertices read with other names.
* `SpineCalculus.LinkedTriangulation.FlipSite.twoThreeHMove`: the flip as a 2–3 H-move.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus.Flip

/-- The order of vertices among the names other than `m`, when the name `v` stands for `σ v`. -/
def stdOrder (m : Fin 5) (σ : Perm (Fin 5)) (π : Perm (Fin 4)) : Perm (Fin 4) :=
  Equiv.ofBijective (fun a => placeBeside m (σ.symm (name (σ m) π a))) (by
    refine Finite.injective_iff_bijective.1 fun a b h => name_injective (σ m) π
      (σ.symm.injective ?_)
    have hne : ∀ c, σ.symm (name (σ m) π c) ≠ m := fun c h =>
      name_ne (σ m) π c ((σ.symm_apply_eq).1 h)
    rw [← succAbove_placeBeside m _ (hne a), ← succAbove_placeBeside m _ (hne b)]
    exact congrArg _ h)

/-- The names in the order read with other names. -/
theorem succAbove_stdOrder (m : Fin 5) (σ : Perm (Fin 5)) (π : Perm (Fin 4)) (a : Fin 4) :
    m.succAbove (stdOrder m σ π a) = σ.symm (name (σ m) π a) :=
  succAbove_placeBeside m _ fun h => name_ne (σ m) π a ((σ.symm_apply_eq).1 h)

/-- Renumbering the vertices commutes with reading other names. -/
theorem stdOrder_mul (m : Fin 5) (σ : Perm (Fin 5)) (π ρ : Perm (Fin 4)) :
    stdOrder m σ (π * ρ) = stdOrder m σ π * ρ :=
  Equiv.ext fun _ => rfl

namespace Patch

variable {M : Type*} [TopologicalSpace M] [T2Space M] {T : GluedTetrahedra M}
  {P : Finset (Fin 5)} (X : Patch T P) (ord : ↥Pᶜ → Perm (Fin 4)) (hI : ∀ t a, ¬ T.ideal t a)
  (hP : P.Nonempty) (hQ : Pᶜ.Nonempty)

/-- An edge on an outer side keeps its points at the place of that side. -/
theorem edgeSet_corresp {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) {a b : Fin 4} (hab : a ≠ b) (ha : a ≠ x.2) (hb : b ≠ x.2) :
    (X.flipped ord hI hP hQ).edgeSet (edgeOf (X.flipped ord hI hP hQ) y.1 (φ a) (φ b)) =
      T.edgeSet (edgeOf T x.1 a b) := by
  cases h with
  | keep t c => exact X.edgeSet_flipped_inl ord hI hP hQ t hab
  | flip p q =>
    have key : ∀ c, c ≠ place p (X.order p) q → name p (X.order p) c ≠ (q : Fin 5) ∧
        corr p q (X.order p) (ord q) c = place q (ord q) (name p (X.order p) c) := fun c hc => by
      have hcq : name p (X.order p) c ≠ (q : Fin 5) := fun h => hc (by rw [← h, place_name])
      refine ⟨hcq, name_injective q (ord q) ?_⟩
      rw [name_corr, name_place _ hcq, Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) hcq]
    rw [(key a ha).2, (key b hb).2, X.edgeSet_flipped_inr ord hI hP hQ p q
      ((name_injective _ _).ne hab) (name_ne _ _ _) (name_ne _ _ _) (key a ha).1 (key b hb).1,
      place_name, place_name]

end Patch

end SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.FlipSite

open Flip

variable {M : Type*} [TopologicalSpace M] [T2Space M] {X : LinkedTriangulation M}
  {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4)) (σ : Perm (Fin 5))
  (hσ : ∀ v, σ v ∈ P ↔ IsPole v)

/-- The name of a tetrahedron before the move. -/
def oldName (j : Fin 2) : ↥P :=
  ⟨σ (missedOld j), (hσ _).2 (isPole_missedOld j)⟩

/-- The name of a tetrahedron after the move. -/
def newName (k : Fin 3) : ↥Pᶜ :=
  ⟨σ (missedNew k), mem_compl.2 fun h => missedNew_not_isPole k ((hσ _).1 h)⟩

omit [T2Space M] in
/-- The tetrahedra before the move are those of the patch. -/
theorem range_oldName : Set.range (fun j => s.tet (oldName σ hσ j)) = Set.range s.tet := by
  refine Set.Subset.antisymm (Set.range_comp_subset_range _ _) ?_
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨v, rfl⟩ := σ.surjective p
  rcases (hσ v).1 hp with rfl | rfl
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

omit [T2Space M] in
/-- The tetrahedra after the move are the new ones. -/
theorem range_newName :
    Set.range (fun k => (Sum.inr (newName σ hσ k) : s.toPatch.NewTet)) = Set.range Sum.inr := by
  refine Set.Subset.antisymm (Set.range_comp_subset_range _ _) ?_
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨v, rfl⟩ := σ.surjective q
  obtain h | ⟨k, rfl⟩ := isPole_or_eq_missedNew v
  · exact absurd ((hσ v).2 h) (mem_compl.1 hq)
  · exact ⟨k, rfl⟩

/-- The tetrahedra outside the move. -/
def keepEquiv : {t : X.tri.Tet // t ∉ Set.range fun j => s.tet (oldName σ hσ j)} ≃
    {t : s.toPatch.NewTet // t ∉ Set.range fun k => (Sum.inr (newName σ hσ k) :
      s.toPatch.NewTet)} where
  toFun t := ⟨.inl ⟨t.1, by rw [← s.range_oldName σ hσ]; exact t.2⟩,
    by rw [s.range_newName σ hσ]; simp⟩
  invFun t := match t with
    | ⟨.inl u, _⟩ => ⟨u.1, by rw [s.range_oldName σ hσ]; exact u.2⟩
    | ⟨.inr q, h⟩ => absurd (by rw [s.range_newName σ hσ]; exact ⟨q, rfl⟩) h
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨u | q, h⟩ := t
    · rfl
    · exact absurd (by rw [s.range_newName σ hσ]; exact ⟨q, rfl⟩) h

/-- Corresponding sides of the move are corresponding sides of the flip. -/
theorem corresp_of_sidesCorrespond {x : X.tri.Tet × Fin 4} {x' : s.toPatch.NewTet × Fin 4}
    {φ : Perm (Fin 4)}
    (h : SidesCorrespond (T' := s.flipTri ord) (fun j => s.tet (oldName σ hσ j))
      (fun k => Sum.inr (newName σ hσ k)) (s.keepEquiv σ hσ)
      (fun j => stdOrder (missedOld j) σ (s.order (oldName σ hσ j)))
      (fun k => stdOrder (missedNew k) σ (ord (newName σ hσ k))) x x' φ) :
    s.toPatch.Corresp ord x x' φ := by
  obtain ⟨t, a⟩ := x
  obtain ⟨t', a'⟩ := x'
  rcases h with ⟨h, hx', rfl⟩ | ⟨j, k, hx, ha, hx', ha', hφ, hv⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx'
    dsimp only at h h1 h2
    subst h1 h2
    exact .keep ⟨t, by rw [← s.range_oldName σ hσ]; exact h⟩ a'
  dsimp only at hx hx' ha ha' hφ hv
  subst hx hx'
  have hpn := Patch.coe_ne (oldName σ hσ j) (newName σ hσ k)
  rw [succAbove_stdOrder, Equiv.symm_apply_eq] at ha ha'
  obtain rfl : a = place _ (s.order (oldName σ hσ j)) (σ (missedNew k)) := by
    rw [← ha]
    exact (place_name _ _ _).symm
  obtain rfl : a' = place _ (ord (newName σ hσ k)) (σ (missedOld j)) := by
    rw [← ha']
    exact (place_name _ _ _).symm
  have hcorr : φ = corr (oldName σ hσ j : Fin 5) (newName σ hσ k) (s.order (oldName σ hσ j))
      (ord (newName σ hσ k)) := by
    refine Equiv.ext fun v => name_injective (newName σ hσ k : Fin 5) (ord (newName σ hσ k)) ?_
    rw [name_corr]
    by_cases hva : v = place (σ (missedOld j)) (s.order (oldName σ hσ j)) (σ (missedNew k))
    · subst hva
      rw [hφ]
      show name (σ (missedNew k)) _ (place (σ (missedNew k)) _ _) =
        Equiv.swap (σ (missedOld j)) (σ (missedNew k)) (name (σ (missedOld j)) _ _)
      rw [ha, ha', Equiv.swap_apply_right]
    · have h' := hv v hva
      rw [succAbove_stdOrder, succAbove_stdOrder, σ.symm.injective.eq_iff] at h'
      refine h'.trans (Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) fun h => hva ?_).symm
      exact (place_name _ _ v).symm.trans (congrArg (place _ _) h)
  subst hcorr
  exact Patch.Corresp.flip (oldName σ hσ j) (newName σ hσ k)

/-- The flip of two tetrahedra of a linked triangulation without free vertices is a 2–3 H-move,
when the orders of the vertices read with the names of the move have the signs asked of it. -/
def twoThreeHMove (hX : X.level = 0) (hY : (s.flip ord).level = 0)
    (hold : ∀ j, Perm.sign (stdOrder (missedOld j) σ (s.order (oldName σ hσ j))) = 1)
    (hnew : ∀ k, Perm.sign (stdOrder (missedNew k) σ (ord (newName σ hσ k))) =
      if k = 1 then -1 else 1) :
    TwoThreeHMove (X.toHTriangulation hX) ((s.flip ord).toHTriangulation hY) where
  oldTet j := s.tet (oldName σ hσ j)
  oldTet_injective := s.tet_injective.comp fun i j h =>
    (show Function.Injective missedOld by decide) (σ.injective (congrArg Subtype.val h))
  newTet k := Sum.inr (newName σ hσ k)
  newTet_injective := Sum.inr_injective.comp fun i j h =>
    missedNew_injective (σ.injective (congrArg Subtype.val h))
  keep := s.keepEquiv σ hσ
  oldOrder j := stdOrder (missedOld j) σ (s.order (oldName σ hσ j))
  sign_oldOrder := hold
  newOrder k := stdOrder (missedNew k) σ (ord (newName σ hσ k))
  sign_newOrder := hnew
  glue_old a ha := by
    rw [succAbove_stdOrder, Equiv.symm_apply_eq] at ha
    have hne : oldName σ hσ 0 ≠ oldName σ hσ 1 := fun h =>
      absurd (σ.injective (congrArg Subtype.val h)) (by decide)
    obtain ⟨h1, h2⟩ := s.glue _ _ hne
    have hap : a = place (oldName σ hσ 0 : Fin 5) (s.order _) (oldName σ hσ 1 : Fin 5) :=
      (place_name _ _ a).symm.trans (congrArg (place _ _) ha)
    subst hap
    refine ⟨congrArg Prod.fst h1, fun v hv => ?_⟩
    show (missedOld 1).succAbove (stdOrder _ _ _
      (X.tri.gluingPerm (s.tet (oldName σ hσ 0)) _ v)) = _
    rw [h2, succAbove_stdOrder, succAbove_stdOrder]
    refine congrArg σ.symm ((name_corr _ _ _ _ v).trans
      (Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) fun h => hv ?_))
    exact (place_name _ _ v).symm.trans (congrArg (place _ _) h)
  glue_new k l hkl a ha := by
    rw [succAbove_stdOrder, Equiv.symm_apply_eq] at ha
    have hne : newName σ hσ k ≠ newName σ hσ l := fun h =>
      hkl (missedNew_injective (σ.injective (congrArg Subtype.val h)))
    obtain ⟨h1, h2⟩ := s.toPatch.glue_flipped ord X.quasiRegular.1 s.nonempty s.nonempty_compl
      (.inner _ _ hne)
    have hap : a = place (newName σ hσ k : Fin 5) (ord _) (newName σ hσ l : Fin 5) :=
      (place_name _ _ a).symm.trans (congrArg (place _ _) ha)
    subst hap
    refine ⟨congrArg Prod.fst h1, fun v hv => ?_⟩
    show (missedNew l).succAbove (stdOrder _ _ _
      ((s.flipTri ord).gluingPerm (Sum.inr (newName σ hσ k)) _ v)) = _
    rw [h2, succAbove_stdOrder, succAbove_stdOrder]
    refine congrArg σ.symm ((name_corr _ _ _ _ v).trans
      (Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) fun h => hv ?_))
    exact (place_name _ _ v).symm.trans (congrArg (place _ _) h)
  glue_outer x x' φ h y' ψ h' :=
    s.toPatch.glue_flipped ord X.quasiRegular.1 s.nonempty s.nonempty_compl
      (.outer (s.corresp_of_sidesCorrespond ord σ hσ h) (s.corresp_of_sidesCorrespond ord σ hσ h'))
  ideal_keep t a := iff_of_false ((s.flip ord).quasiRegular.1 _ a) (X.quasiRegular.1 _ a)
  ideal_bipyramid j a k a' _ :=
    iff_of_false ((s.flip ord).quasiRegular.1 _ a') (X.quasiRegular.1 _ a)
  map_keep t p p' hp :=
    congrArg (X.tri.tetrahedronMap t.1) (Subtype.ext hp)
  map_outer x x' φ h p p' hx hp := by
    have hc := s.corresp_of_sidesCorrespond ord σ hσ h
    have he : (⟨p'.1, p'.2.1⟩ : stdSimplex ℝ (Fin 4)) = renamePoint φ ⟨p.1, p.2.1⟩ :=
      eq_renamePoint hp
    show s.toPatch.flipMap ord X.quasiRegular.1 s.nonempty x'.1 ⟨p'.1, p'.2.1⟩ = _
    rw [he]
    exact Patch.flipMap_corresp X.quasiRegular.1 s.nonempty hc ⟨p.1, p.2.1⟩ hx
  link_iff x x' φ h e e' hx he' := by
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 e.2
    have hc := s.corresp_of_sidesCorrespond ord σ hσ h
    have h1 : edgeOf X.tri x.1 a b = X.tri.edge x.1 e := by
      exact (edgeOf_eq hab).trans (congrArg (X.tri.edge x.1) (Subtype.ext he.symm))
    have h2 : edgeOf (s.flipTri ord) x'.1 (φ a) (φ b) = (s.flipTri ord).edge x'.1 e' := by
      exact (edgeOf_eq (φ.injective.ne hab)).trans (congrArg ((s.flipTri ord).edge x'.1)
        (Subtype.ext (by simp [he', he, Finset.image_insert])))
    show (s.flipTri ord).edge x'.1 e' ∈ (s.flip ord).linkEdges ↔ X.tri.edge x.1 e ∈ X.linkEdges
    rw [← h1, ← h2]
    exact s.mem_linkEdges_flip_iff ord (s.toPatch.edgeSet_corresp ord _ _ _ hc hab
      (fun h => hx (by simp [he, h])) fun h => hx (by simp [he, h]))
  axis_notMem k a b hab ha hb := by
    rw [succAbove_stdOrder] at ha hb
    set q := newName σ hσ k
    have hvw : name (q : Fin 5) (ord q) a ≠ name (q : Fin 5) (ord q) b :=
      (name_injective _ _).ne hab
    have hsub : P ⊆ {name (q : Fin 5) (ord q) a, name (q : Fin 5) (ord q) b} := by
      refine (eq_of_subset_of_card_le ?_ ?_).superset
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · simpa [q, newName] using (hσ _).2 ha
        · rw [mem_singleton.1 hz]
          simpa [q, newName] using (hσ _).2 hb
      · rw [card_pair hvw, ← card_map σ.symm.toEmbedding]
        refine (card_le_card fun v hv => ?_).trans (card_pair (show (0 : Fin 5) ≠ 4 by decide)).le
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv
        have := (hσ (σ.symm z)).1 (by simpa using hz)
        simpa [IsPole] using this
    have h := s.edgeOf_notMem_linkEdges_flip ord q hvw (name_ne _ _ _) (name_ne _ _ _) hsub
    rwa [place_name, place_name, edgeOf_eq hab] at h

end SpineCalculus.LinkedTriangulation.FlipSite

end
