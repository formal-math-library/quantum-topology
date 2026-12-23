/-
When two disoriented surfaces are related by fringe moves.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MarkInduction
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Spherical
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamClasses

/-!
# The criterion for fringe moves

The seams of a disoriented surface define an integral cocycle, and fringe moves change it by
coboundaries that vanish on the boundary.  Conversely the class of the difference decides whether
two sets of seams on one surface are related by fringe moves, as Clark, Morrison and Walker state in
the proof of their Lemma 2.1.

Here surfaces are taken up to homeomorphism relative to the boundary, so classes are compared up to
such a homeomorphism.  On a connected surface a class is then given by the functions on the regions
that have it as coboundary, the heights, with values in cyclic groups, read along the boundary.  The
ends may have marks, if as many fringes point one way round each of their circles as the other, as
on the smoothings of a link diagram.

## Main results

* `FurtherTheory.Fringe.related_iff`: the criterion.
* `FurtherTheory.Fringe.related_iff_of_isEmpty`: when fringe moves remove all seams.
* `FurtherTheory.Fringe.Related.exists_zpow`: the moves cost powers of `ω`.
-/

noncomputable section

open CategoryTheory Sum Function Relation ClarkMorrisonWalker LocalPicture DisorientedSurface
  PairCancel SeamTurn

namespace FurtherTheory.Fringe

variable {S T : DisorientedSmoothing}

section pair

variable (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

/-- The seams over two neighbouring marks whose fringes both point into the interval between them,
or both out of it, are reconnected by a fringe move. -/
theorem related_turn : Related (DisorientedCobordism.mk (DisorientedSurface.product S))
    (DisorientedCobordism.mk (turn x hx)) := by
  rcases hb : x.2
  · have h₁ := cut_comp_product x hx turnedSeam false (by decide) ⟨true, rfl, rfl⟩
      turned_ends (fun _ => rfl) hb.symm fun u => by
        rw [hb]; cases u <;> rfl
    have h₂ := cut_comp_turn x hx uprightSeam true (by decide) ⟨true, rfl, rfl⟩
      upright_ends (fun _ => rfl) (by rw [hb]; rfl) fun u => by
        rw [hb]; cases u <;> rfl
    exact .symm _ _ (Pair.turn.related h₂ h₁)
  · have h₁ := cut_comp_product x hx uprightSeam true (by decide) ⟨true, rfl, rfl⟩
      upright_ends (fun _ => rfl) hb.symm fun u => by
        rw [hb]; cases u <;> rfl
    have h₂ := cut_comp_turn x hx turnedSeam false (by decide) ⟨true, rfl, rfl⟩
      turned_ends (fun _ => rfl) (by rw [hb]; rfl) fun u => by
        rw [hb]; cases u <;> rfl
    exact Pair.turn.related h₁ h₂

/-- So the cup is inverse to the cap of two such marks, up to fringe moves. -/
theorem related_cap_cup : Related (DisorientedCobordism.mk (DisorientedSurface.product S))
    (DisorientedCobordism.mk ((cap x hx).comp (cup x hx))) := by
  rw [show DisorientedCobordism.mk ((cap x hx).comp (cup x hx)) =
    DisorientedCobordism.mk (turn x hx) from Quotient.sound (cap_comp_cup x hx)]
  exact related_turn x hx

end pair

/-- A surface with an inverse up to fringe moves can be taken off the upper end. -/
theorem Related.of_comp_right {U : DisorientedSmoothing} {Y Y' : DisorientedSurface S T}
    {a : DisorientedSurface T U} {b : DisorientedSurface U T}
    (h : Related (DisorientedCobordism.mk (Y.comp a)) (DisorientedCobordism.mk (Y'.comp a)))
    (hab : Related (DisorientedCobordism.mk (DisorientedSurface.product T))
      (DisorientedCobordism.mk (a.comp b))) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') := by
  have h₁ : ∀ f : DisorientedCobordism S T, Related f
      ((f.comp (DisorientedCobordism.mk a)).comp (DisorientedCobordism.mk b)) := fun f => by
    have := hab.comp_left f
    rwa [show f.comp (DisorientedCobordism.mk (DisorientedSurface.product T)) = f from
      DisorientedCobordism.category.comp_id f, show DisorientedCobordism.mk (a.comp b) =
        (DisorientedCobordism.mk a).comp (DisorientedCobordism.mk b) from rfl,
      ← cobordism_comp_assoc] at this
  exact .trans _ _ _ (h₁ _) (.trans _ _ _ (h.comp_right _) (.symm _ _ (h₁ _)))

/-- A surface with an inverse up to fringe moves can be taken off the lower end. -/
theorem Related.of_comp_left {U : DisorientedSmoothing} {Y Y' : DisorientedSurface S T}
    {a : DisorientedSurface U S} {b : DisorientedSurface S U}
    (h : Related (DisorientedCobordism.mk (a.comp Y)) (DisorientedCobordism.mk (a.comp Y')))
    (hba : Related (DisorientedCobordism.mk (DisorientedSurface.product S))
      (DisorientedCobordism.mk (b.comp a))) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') := by
  have h₁ : ∀ f : DisorientedCobordism S T, Related f
      ((DisorientedCobordism.mk b).comp ((DisorientedCobordism.mk a).comp f)) := fun f => by
    have := hba.comp_right f
    rwa [show (DisorientedCobordism.mk (DisorientedSurface.product S)).comp f = f from
      DisorientedCobordism.category.id_comp f, show DisorientedCobordism.mk (b.comp a) =
        (DisorientedCobordism.mk b).comp (DisorientedCobordism.mk a) from rfl,
      cobordism_comp_assoc] at this
  exact .trans _ _ _ (h₁ _) (.trans _ _ _ (h.comp_left _) (.symm _ _ (h₁ _)))

/-- **Surfaces with the same heights are related by fringe moves**, if they are connected, without
dots and of the same Euler characteristic. -/
theorem related_of_hasHeight (hS : HasPotential S) (hT : HasPotential T)
    {Y Y' : DisorientedSurface S T} (hY : Nat.card Y.Component = 1)
    (hY' : Nat.card Y'.Component = 1) (hd : ∀ r, Y.dots r = 0) (hd' : ∀ r, Y'.dots r = 0)
    (hχ : Y.eulerChar = Y'.eulerChar)
    (h : ∀ (n : ℕ) a b, HasHeight (A := ZMod n) Y a b ↔ HasHeight Y' a b) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') := by
  revert Y' hY hd
  refine induction_marks (P := fun {S T} Y => ∀ {Y' : DisorientedSurface S T},
    Nat.card Y.Component = 1 → Nat.card Y'.Component = 1 → (∀ r, Y.dots r = 0) →
      (∀ r, Y'.dots r = 0) → Y.eulerChar = Y'.eulerChar →
        (∀ (n : ℕ) a b, HasHeight (A := ZMod n) Y a b ↔ HasHeight Y' a b) →
          Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y'))
    ?_ ?_ ?_ hS hT Y
  · intro S T _ _ _ _ Y Y' hY hY' hd hd' hχ h
    have := (Nat.card_eq_one_iff_unique.1 hY).1
    have := (Nat.card_eq_one_iff_unique.1 hY).2
    have := (Nat.card_eq_one_iff_unique.1 hY').1
    have := (Nat.card_eq_one_iff_unique.1 hY').2
    exact (related_iff_circles hd hd').2 ⟨hχ, h⟩
  · intro S T Y x hx ih Y' hY hY' hd hd' hχ h
    have hc := connects_cap x hx
    have hχc := eulerChar_cap x hx
    exact (ih (Y' := Y'.comp (cap x hx)) ((Nat.card_congr (hc.componentEquivAbove Y hχc)).trans hY)
      ((Nat.card_congr (hc.componentEquivAbove Y' hχc)).trans hY') (dots_comp hd fun _ => rfl)
      (dots_comp hd' fun _ => rfl) (by rw [eulerChar_comp, eulerChar_comp, hχ]) fun n a b => by
        simp only [hasHeight_comp_iff, h]).of_comp_right (related_cap_cup x hx)
  · intro S T Y x hx ih Y' hY hY' hd hd' hχ h
    have hc := connects_cup x hx
    have hχc := eulerChar_cup x hx
    exact (ih (Y' := (cup x hx).comp Y') ((Nat.card_congr (hc.componentEquiv Y hχc)).trans hY)
      ((Nat.card_congr (hc.componentEquiv Y' hχc)).trans hY') (dots_comp (fun _ => rfl) hd)
      (dots_comp (fun _ => rfl) hd') (by rw [eulerChar_comp, eulerChar_comp, hχ]) fun n a b => by
        simp only [hasHeight_comp_iff, h]).of_comp_left (related_cap_cup x hx)

/-- A height on the product over a smoothing is a potential of its marks: as many fringes point one
way round each circle as the other. -/
theorem hasPotential_of_isHeight {h : (product S).Region → ℤ} (hh : IsHeight (product S) h) :
    HasPotential S :=
  ⟨fun x => h ((product S).regionOf (inr (inr x))), fun m =>
    (congrArg Int.cast (hh m)).trans ((Int.cast_add _ _).trans (congrArg _ Int.cast_one)), fun y =>
      congrArg (fun r => (h r : ℚ)) ((product S).regionOf_step _ _ (.inl ⟨y, rfl, rfl⟩))⟩

/-- Conversely a potential, rounded down, is a height on the product. -/
theorem exists_isHeight (hS : HasPotential S) :
    ∃ h : (product S).Region → ℤ, IsHeight (product S) h := by
  obtain ⟨v, hv, hi⟩ := hS
  refine ⟨Sum.elim (fun _ => 0) fun x => ⌊v (inl x.1, x.2)⌋, ?_⟩
  have h : ∀ x, Sum.elim (fun _ => (0 : ℤ)) (fun x => ⌊v (inl x.1, x.2)⌋)
      ((product S).regionOf (inr (inr x))) = ⌊v x⌋ := by
    rintro ⟨s | t, i⟩
    · rfl
    · exact congrArg Int.floor ((hi (S.interval.symm (t, i))).trans
        (congrArg (fun y => v (inr y.1, y.2)) (S.interval.apply_symm_apply (t, i))))
  intro m
  exact (h _).trans ((congrArg Int.floor (hv m)).trans ((Int.floor_add_one _).trans
    (congrArg (· + 1) (h _).symm)))

/-- **The criterion for fringe moves** in the proof of Lemma 2.1: two connected surfaces with seams
are related exactly if they have the same Euler characteristic and, in every cyclic group, heights
with the same values along the ends.  So they are disorientations of one surface, whose cocycles are
cohomologous relative to the boundary, after a homeomorphism that fixes it. -/
theorem related_iff {k : (product S).Region → ℤ} (hk : IsHeight (product S) k)
    {l : (product T).Region → ℤ} (hl : IsHeight (product T) l) {Y Y' : DisorientedSurface S T}
    (hY : Nat.card Y.Component = 1) (hY' : Nat.card Y'.Component = 1) (hd : ∀ r, Y.dots r = 0)
    (hd' : ∀ r, Y'.dots r = 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') ↔
      Y.eulerChar = Y'.eulerChar ∧
        ∀ (n : ℕ) a b, HasHeight (A := ZMod n) Y a b ↔ HasHeight Y' a b :=
  ⟨fun h => ⟨cobordismEuler_eq h, fun _ _ _ => cobordismHasHeight_iff h⟩,
    fun h => related_of_hasHeight (hasPotential_of_isHeight hk) (hasPotential_of_isHeight hl) hY hY'
      hd hd' h.1 h.2⟩

/-- **Seams removed by fringe moves**: a connected surface is related to the surface without seams
exactly if it has an integral height that is zero at the ends, so that the cocycle of its seams is a
coboundary relative to the boundary. -/
theorem related_iff_of_isEmpty {Y Y' : DisorientedSurface S T} [IsEmpty Y'.Seam]
    (hY : Nat.card Y.Component = 1) (hY' : Nat.card Y'.Component = 1) (hd : ∀ r, Y.dots r = 0)
    (hd' : ∀ r, Y'.dots r = 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') ↔
      Y.eulerChar = Y'.eulerChar ∧ HasHeight (A := ℤ) Y (fun _ => 0) fun _ => 0 := by
  have hm : IsEmpty (EndMark S T) := ⟨fun m => isEmptyElim (Y'.seamOf m)⟩
  have hS : IsHeight (product S) fun _ => (0 : ℤ) := fun m =>
    isEmptyElim (α := EndMark S T) (inl m)
  have hT : IsHeight (product T) fun _ => (0 : ℤ) := fun m =>
    isEmptyElim (α := EndMark S T) (inr m)
  have := (Nat.card_eq_one_iff_unique.1 hY).1
  have := (Nat.card_eq_one_iff_unique.1 hY').1
  refine (related_iff hS hT hY hY' hd hd').trans (and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
  · exact (h 0 (fun _ => 0) fun _ => 0).2 ⟨fun _ => 0, fun z => isEmptyElim z,
      ⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  rintro ⟨h, hh, ⟨h₁, -⟩, h₂, -⟩ n a b
  have hh' : IsHeight Y fun r => (h r : ZMod n) := fun z =>
    (congrArg Int.cast (hh z)).trans (by rw [Int.cast_add, Int.cast_one])
  obtain ⟨⟨r₀⟩⟩ := (Nat.card_eq_one_iff_unique.1 hY).2
  obtain ⟨⟨r₀'⟩⟩ := (Nat.card_eq_one_iff_unique.1 hY').2
  constructor
  · rintro ⟨k, hk, ⟨k₁, -⟩, k₂, -⟩
    have := sub_eq_sub hk hh'
    refine ⟨fun _ => k r₀ - h r₀, fun z => isEmptyElim z, ⟨fun c => ?_, fun m => ?_⟩, fun c => ?_,
      fun m => ?_⟩
    · rw [← k₁ c, this r₀ (Y.regionOf (inl c)), h₁ c, Int.cast_zero, sub_zero]
    · exact isEmptyElim (α := EndMark S T) (inl m)
    · rw [← k₂ c, this r₀ (Y.regionOf (inr (inl c))), h₂ c, Int.cast_zero, sub_zero]
    · exact isEmptyElim (α := EndMark S T) (inr m)
  · rintro ⟨k, hk, ⟨k₁, -⟩, k₂, -⟩
    have := sub_eq_sub hk (h' := fun _ => 0) fun z => isEmptyElim z
    simp only [sub_zero] at this
    refine ⟨fun r => k r₀' + h r, fun z => ?_, ⟨fun c => ?_, fun m => ?_⟩, fun c => ?_, fun m => ?_⟩
    · exact (congrArg (k r₀' + ·) (hh' z)).trans (add_assoc _ _ _).symm
    · beta_reduce
      rw [h₁ c, Int.cast_zero, add_zero, this r₀', k₁ c]
    · exact isEmptyElim (α := EndMark S T) (inl m)
    · beta_reduce
      rw [h₂ c, Int.cast_zero, add_zero, this r₀', k₂ c]
    · exact isEmptyElim (α := EndMark S T) (inr m)

/-- The pictures of a fringe move agree up to a power of `ω`, beside further curves. -/
theorem Pair.exists_zpow {R : Type} [CommRing R] {ω : Rˣ} {M : DisorientedSmoothing}
    {P Q : DisorientedSurface M DisorientedSmoothing.empty} (h : Pair P Q)
    (U : DisorientedSmoothing) :
    ∃ k : ℤ, (DisCob.ofCobordism (DisorientedCobordism.mk (P.insertPicture U)) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of U) =
      ((ω ^ k : Rˣ) : R) • DisCob.ofCobordism (DisorientedCobordism.mk (Q.insertPicture U)) := by
  cases h with
  | seamDisc inward =>
    cases inward
    · refine ⟨-1, ?_⟩
      rw [zpow_neg_one]
      exact SplitSlide.ofSurface_insertPicture_eq (by simp [localRelations]) U
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      exact SplitSlide.ofSurface_insertPicture_eq (by simp [localRelations]) U
  | turn =>
    refine ⟨-1, ?_⟩
    rw [zpow_neg_one]
    exact SplitSlide.ofSurface_insertPicture_eq (by simp [localRelations]) U

/-- **Fringe moves cost powers of `ω`**: related cobordisms agree up to such a power modulo the
local relations. -/
theorem Related.exists_zpow {R : Type} [CommRing R] {ω : Rˣ} {f g : DisorientedCobordism S T}
    (h : Related f g) :
    ∃ k : ℤ, (DisCob.ofCobordism f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω ^ k : Rˣ) : R) • DisCob.ofCobordism g := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | symm _ _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨-k, by rw [hk, smul_smul, ← Units.val_mul, ← zpow_add]; simp⟩
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    exact ⟨k + l, by rw [hk, hl, smul_smul, ← Units.val_mul, ← zpow_add]⟩
  | rel f g h =>
    obtain ⟨U, M, P, Q, x, y, hPQ, rfl, rfl⟩ := h
    obtain ⟨k, hk⟩ := hPQ.exists_zpow (R := R) (ω := ω) U
    refine ⟨k, ?_⟩
    simp only [← DisCob.ofCobordism_comp]
    rw [hk, Linear.smul_comp, Linear.comp_smul]

end FurtherTheory.Fringe
