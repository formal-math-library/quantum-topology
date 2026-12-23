/-
An order on the chambers.
-/
import Canon.Lemmas.GroupTheory.CoxeterSystem.DescentOrder
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Descents
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Root

/-!
# An order on the chambers

The chambers are numbered so that the number drops at every descent and tells the orbits of the
deck group apart.  The points off the rest all of whose chambers have number at most a given one
make an open set, and these sets exhaust the points off the rest.

## Main definitions

* `Manifold3.ColourPattern.IsLevel`: such a numbering;
* `Manifold3.ColourPattern.levelSet`: the open sets.

## Main results

* `Manifold3.ColourPattern.exists_isLevel`;
* `Manifold3.ColourPattern.isOpen_levelSet`, `Manifold3.ColourPattern.iUnion_levelSet`;
* `Manifold3.ColourPattern.mem_levelSet_zero_iff`: the first set is the first chamber;
* `Manifold3.ColourPattern.mirrors_subset_descents`: where the next set leaves the last one.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}

/-- A deck transformation does not lengthen. -/
theorem length_autHom_le (δ : Port.deckTransformations p)
    (d : (P.faceGraph p).coxeterMatrix.Group) :
    (P.faceGraph p).cox.length (autHom (P.isInvariant_faceGraph p) δ d) ≤ (P.faceGraph p).cox.length d := by
  obtain ⟨ω, hω, rfl⟩ := (P.faceGraph p).cox.exists_isReduced d
  have h : autHom (P.isInvariant_faceGraph p) δ ((P.faceGraph p).cox.wordProd ω) =
      (P.faceGraph p).cox.wordProd (ω.map (δ • ·)) := by
    simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def]
  rw [h]
  exact ((P.faceGraph p).cox.length_wordProd_le _).trans (by rw [List.length_map]; exact hω.ge)

/-- Deck transformations keep lengths. -/
theorem length_autHom (δ : Port.deckTransformations p)
    (d : (P.faceGraph p).coxeterMatrix.Group) :
    (P.faceGraph p).cox.length (autHom (P.isInvariant_faceGraph p) δ d) = (P.faceGraph p).cox.length d := by
  refine (length_autHom_le δ d).antisymm ?_
  have := length_autHom_le δ⁻¹ (autHom (P.isInvariant_faceGraph p) δ d)
  rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this

/-- Deck transformations carry descents to descents. -/
theorem isRightDescent_autHom {δ : Port.deckTransformations p}
    {d : (P.faceGraph p).coxeterMatrix.Group} {u : P.LiftedFace p} (h : (P.faceGraph p).cox.IsRightDescent d u) :
    (P.faceGraph p).cox.IsRightDescent (autHom (P.isInvariant_faceGraph p) δ d) (δ • u) := by
  unfold CoxeterSystem.IsRightDescent at *
  rwa [show (P.faceGraph p).cox.simple (δ • u) = autHom (P.isInvariant_faceGraph p) δ ((P.faceGraph p).cox.simple u) by simp,
    ← map_mul, length_autHom, length_autHom]

/-- An element has one descent of each colour at most. -/
theorem eq_of_isRightDescent {d : (P.faceGraph p).coxeterMatrix.Group} {u v : P.LiftedFace p}
    (hu : (P.faceGraph p).cox.IsRightDescent d u) (hv : (P.faceGraph p).cox.IsRightDescent d v)
    (h : LiftedFace.colour P u = LiftedFace.colour P v) : u = v := by
  by_contra hne
  exact ((P.faceGraph p).adj_of_isRightDescent hne hu hv).1 h

/-- A deck transformation that keeps a non-trivial element is trivial. -/
theorem eq_one_of_autHom_eq [PreconnectedSpace W] (hp : IsCoveringMap p)
    {δ : Port.deckTransformations p} {d : (P.faceGraph p).coxeterMatrix.Group} (hd : d ≠ 1)
    (h : autHom (P.isInvariant_faceGraph p) δ d = d) : δ = 1 := by
  obtain ⟨u, hu⟩ := (P.faceGraph p).cox.exists_rightDescent_of_ne_one hd
  refine LiftedFace.eq_one_of_smul_eq hp (u := u)
    (eq_of_isRightDescent (h ▸ isRightDescent_autHom hu) hu rfl)

/-- The Coxeter group is countable when the space is second countable. -/
theorem countable_coxeterGroup [T2Space N] [SecondCountableTopology W] [LocallyCompactSpace W] (hp : IsCoveringMap p) :
    Countable (P.faceGraph p).coxeterMatrix.Group := by
  have : Countable (P.LiftedFace p) :=
    countable_univ_iff.1 ((P.locallyFinite_liftedFace hp).countable_univ
      fun u => u.isConnected.nonempty)
  exact (P.faceGraph p).cox.wordProd_surjective.countable

/-- A numbering of the chambers: it drops at descents and tells the orbits of the deck group
apart. -/
structure IsLevel (f : (P.faceGraph p).coxeterMatrix.Group → ℕ) : Prop where
  /-- It drops at descents. -/
  lt : ∀ d u, (P.faceGraph p).cox.IsRightDescent d u → f (d * (P.faceGraph p).cox.simple u) < f d
  /-- Its fibres are the orbits. -/
  eq_iff : ∀ d e, f d = f e ↔ ∃ δ, autHom (P.isInvariant_faceGraph p) δ d = e

/-- Numberings exist. -/
theorem exists_isLevel [T2Space N] [SecondCountableTopology W] [LocallyCompactSpace W] (hp : IsCoveringMap p) :
    ∃ f : (P.faceGraph p).coxeterMatrix.Group → ℕ, IsLevel f := by
  have := countable_coxeterGroup (P := P) hp
  let R : Setoid (P.faceGraph p).coxeterMatrix.Group :=
    { r := fun d e => ∃ δ, autHom (P.isInvariant_faceGraph p) δ d = e
      iseqv :=
        { refl := fun d => ⟨1, by simp⟩
          symm := fun {d e} ⟨δ, h⟩ => ⟨δ⁻¹, by
            rw [← h, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]⟩
          trans := fun {d e k} ⟨δ, h⟩ ⟨ε, h'⟩ => ⟨ε * δ, by rw [map_mul, MulAut.mul_apply, h, h']⟩ } }
  obtain ⟨f, hlt, heq⟩ := CoxeterSystem.exists_descent_numbering (P.faceGraph p).cox R
    (P.faceGraph p).finite_setOf_isRightDescent
    (fun d e ⟨δ, h⟩ => by rw [← h, length_autHom]) fun d e ⟨δ, h⟩ u hu =>
      ⟨δ • u, h ▸ isRightDescent_autHom hu, δ, by simp [h]⟩
  exact ⟨f, hlt, heq⟩

variable {f : (P.faceGraph p).coxeterMatrix.Group → ℕ}

/-- The neutral element comes first. -/
theorem IsLevel.one_le (hf : IsLevel f) (d : (P.faceGraph p).coxeterMatrix.Group) : f 1 ≤ f d := by
  induction hl : (P.faceGraph p).cox.length d using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rcases eq_or_ne d 1 with rfl | hd
    · exact le_rfl
    · obtain ⟨u, hu⟩ := (P.faceGraph p).cox.exists_rightDescent_of_ne_one hd
      exact (ih _ (hl ▸ hu) _ rfl).trans (hf.lt d u hu).le

/-- The numbering is constant on orbits. -/
theorem IsLevel.autHom_eq (hf : IsLevel f) (δ : Port.deckTransformations p)
    (d : (P.faceGraph p).coxeterMatrix.Group) :
    f (autHom (P.isInvariant_faceGraph p) δ d) = f d :=
  ((hf.eq_iff _ _).2 ⟨δ, rfl⟩).symm

/-- Only the neutral element has its number. -/
theorem IsLevel.eq_one (hf : IsLevel f) {d : (P.faceGraph p).coxeterMatrix.Group}
    (h : f d = f 1) : d = 1 := by
  obtain ⟨δ, hδ⟩ := (hf.eq_iff 1 d).1 h.symm
  rw [← hδ, map_one]

/-- A non-trivial element of the group of mirrors that are descents lowers the number. -/
theorem IsLevel.mul_lt (hf : IsLevel f) {d : (P.faceGraph p).coxeterMatrix.Group}
    {X : Set (P.LiftedFace p)} (hX : ∀ u ∈ X, (P.faceGraph p).cox.IsRightDescent d u)
    {k : (P.faceGraph p).coxeterMatrix.Group} (hk : k ∈ setGroup (P.faceGraph p) X) (h1 : k ≠ 1) :
    f (d * k) < f d ∧ (P.faceGraph p).cox.length (d * k) < (P.faceGraph p).cox.length d := by
  have key : k = 1 ∨ (∃ u ∈ X, k = (P.faceGraph p).cox.simple u) ∨
      ∃ u ∈ X, ∃ v ∈ X, (P.faceGraph p).Adj u v ∧ k = (P.faceGraph p).cox.simple u * (P.faceGraph p).cox.simple v := by
    clear h1
    -- the three forms are kept by one more generator
    have hstep : ∀ k : (P.faceGraph p).coxeterMatrix.Group, ∀ v ∈ X,
        (k = 1 ∨ (∃ u ∈ X, k = (P.faceGraph p).cox.simple u) ∨
          ∃ u ∈ X, ∃ w ∈ X, (P.faceGraph p).Adj u w ∧
            k = (P.faceGraph p).cox.simple u * (P.faceGraph p).cox.simple w) →
        k * (P.faceGraph p).cox.simple v = 1 ∨
          (∃ u ∈ X, k * (P.faceGraph p).cox.simple v = (P.faceGraph p).cox.simple u) ∨
          ∃ u ∈ X, ∃ w ∈ X, (P.faceGraph p).Adj u w ∧ k * (P.faceGraph p).cox.simple v =
            (P.faceGraph p).cox.simple u * (P.faceGraph p).cox.simple w := by
      intro k v hv h
      rcases h with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, rfl⟩
      · exact Or.inr (Or.inl ⟨v, hv, one_mul _⟩)
      · rcases eq_or_ne u v with rfl | hne
        · exact Or.inl ((P.faceGraph p).cox.simple_mul_simple_self u)
        · exact Or.inr (Or.inr ⟨u, hu, v, hv,
            (P.faceGraph p).adj_of_isRightDescent hne (hX u hu) (hX v hv), rfl⟩)
      · -- two colours only, so `v` is one of the two
        have hvuw : v = u ∨ v = w := by
          rcases Bool.eq_or_eq_not (LiftedFace.colour P v) (LiftedFace.colour P u) with h | h
          · exact Or.inl (eq_of_isRightDescent (hX v hv) (hX u hu) h)
          · exact Or.inr (eq_of_isRightDescent (hX v hv) (hX w hw)
              (h.trans (Bool.eq_not.2 huw.1.symm).symm))
        rcases hvuw with rfl | rfl
        · exact Or.inr (Or.inl ⟨w, hw, by
            rw [((P.faceGraph p).commute_simple huw).eq, mul_assoc,
              CoxeterSystem.simple_mul_simple_self, mul_one]⟩)
        · exact Or.inr (Or.inl ⟨u, hu, by
            rw [mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one]⟩)
    induction hk using Subgroup.closure_induction_right with
    | one => exact Or.inl rfl
    | mul_right k hk s hs ih =>
      obtain ⟨v, hv, rfl⟩ := hs
      exact hstep k v hv ih
    | mul_inv_cancel k hk s hs ih =>
      obtain ⟨v, hv, rfl⟩ := hs
      rw [CoxeterSystem.inv_simple]
      exact hstep k v hv ih
  rcases key with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩
  · exact absurd rfl h1
  · exact ⟨hf.lt d u (hX u hu), hX u hu⟩
  · have hv' := ((P.faceGraph p).isRightDescent_mul_simple_iff_of_adj (d := d) huv).2 (hX v hv)
    rw [← mul_assoc]
    exact ⟨(hf.lt _ v hv').trans (hf.lt d u (hX u hu)), hv'.trans (hX u hu)⟩

variable (P p f)

/-- The points off the rest whose chambers all have number at most the given one above the
first. -/
def levelSet (n : ℕ) : Set (P.Chambers p) :=
  {a | p (MirrorSpace.point a) ∉ P.rest ∧ ∀ d w, P.chamber p d w = a → f d ≤ f 1 + n}

variable {P p f}

/-- The sets grow. -/
theorem monotone_levelSet : Monotone (P.levelSet p f) := fun _ _ h _ ha =>
  ⟨ha.1, fun d w hd => (ha.2 d w hd).trans (by omega)⟩

/-- Membership of a point of a chamber. -/
theorem chamber_mem_levelSet_iff {n : ℕ} {d : (P.faceGraph p).coxeterMatrix.Group} {w : W} :
    P.chamber p d w ∈ P.levelSet p f n ↔ p w ∉ P.rest ∧
      ∀ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w), f (d * k) ≤ f 1 + n := by
  refine ⟨fun h => ⟨h.1, fun k hk => h.2 _ w
    (Development.cell_eq_cell.2 ⟨rfl, by simpa [mul_inv_rev, mul_assoc] using inv_mem hk⟩)⟩, fun h => ⟨h.1, fun e y he => ?_⟩⟩
  obtain ⟨rfl, hk⟩ := Development.cell_eq_cell.1 he
  have := h.2 _ (inv_mem hk)
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this

/-- The sets are invariant under the deck group. -/
theorem IsLevel.incl_smul_mem_levelSet_iff (hf : IsLevel f) {n : ℕ} (δ : Port.deckTransformations p)
    (a : P.Chambers p) :
    incl (P.isInvariant_faceGraph p) δ • a ∈ P.levelSet p f n ↔ a ∈ P.levelSet p f n := by
  suffices h : ∀ δ a, a ∈ P.levelSet p f n →
      incl (P.isInvariant_faceGraph p) δ • a ∈ P.levelSet p f n by
    refine ⟨fun ha => ?_, h δ a⟩
    have := h δ⁻¹ _ ha
    rwa [map_inv, inv_smul_smul] at this
  intro δ a ha
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  rw [incl_smul_chamber]
  refine chamber_mem_levelSet_iff.2 ⟨(δ.2 w).symm ▸ ha.1, fun k hk => ?_⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w),
      autHom (P.isInvariant_faceGraph p) δ j = k := by
    refine ⟨autHom (P.isInvariant_faceGraph p) δ⁻¹ k, ?_, by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]⟩
    have := autHom_mem_setGroup (S := mirrorsAt (P.mirrors p)) (P.isInvariant_faceGraph p)
      smul_mem_mirrorsAt δ⁻¹ hk
    rwa [inv_smul_smul] at this
  rw [← map_mul, hf.autHom_eq]
  exact (chamber_mem_levelSet_iff.1 ha).2 j hj

/-- The sets are open. -/
theorem isOpen_levelSet [T2Space N] [T2Space W] [PreconnectedSpace W] (hp : IsCoveringMap p)
    (n : ℕ) : IsOpen (P.levelSet p f n) := by
  refine MirrorSpace.isOpen_iff.2 fun d => isOpen_iff_mem_nhds.2 fun w hw => ?_
  obtain ⟨O, hO, hwO, -, hOA, -⟩ := exists_small_nhd (P := P) hp w
  obtain ⟨hr, hk⟩ := chamber_mem_levelSet_iff.1 hw
  filter_upwards [(hO.inter (isClosed_closure.isOpen_compl.preimage hp.continuous)).mem_nhds
    ⟨hwO, hr⟩] with x hx
  exact chamber_mem_levelSet_iff.2 ⟨hx.2, fun k hkx => hk k (setGroup_mono _ (hOA x hx.1) hkx)⟩

/-- **The sets exhaust the points off the rest.** -/
theorem iUnion_levelSet :
    ⋃ n, P.levelSet p f n = {a | p (MirrorSpace.point a) ∉ P.rest} := by
  refine Subset.antisymm (iUnion_subset fun n a ha => ha.1) fun a ha => ?_
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  have hfin : (setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w) :
      Set (P.faceGraph p).coxeterMatrix.Group).Finite := by
    refine Finite.of_finite_image (f := fun k b => (P.faceGraph p).colourSign (LiftedFace.colour P)
      b k) (toFinite _) fun k hk j hj h => inv_mul_eq_one.1 ?_
    exact MirrorSpace.eq_one_of_mem_setGroup_of_even adj_of_mem colour_ne_of_adj
      (mul_mem (inv_mem hk) hj) fun b => by
        rw [map_mul, map_inv, show (P.faceGraph p).colourSign (LiftedFace.colour P) b k =
          (P.faceGraph p).colourSign (LiftedFace.colour P) b j from congrFun h b, inv_mul_cancel]
  refine mem_iUnion.2 ⟨(hfin.toFinset.sup fun k => f (d * k)), chamber_mem_levelSet_iff.2
    ⟨ha, fun k hk => ?_⟩⟩
  exact le_add_left (Finset.le_sup (f := fun k => f (d * k)) (hfin.mem_toFinset.2 hk))

/-- A number reached inside a set is reached by the whole group only if the mirrors are descents
there. -/
theorem IsLevel.mirrors_subset_descents (hf : IsLevel f) {n : ℕ}
    {d : (P.faceGraph p).coxeterMatrix.Group} {w : W} (hd : f d = f 1 + n)
    (h : P.chamber p d w ∈ P.levelSet p f n) :
    ∀ u ∈ mirrorsAt (P.mirrors p) w, (P.faceGraph p).cox.IsRightDescent d u := by
  intro u hu
  by_contra hdes
  have hu' : (P.faceGraph p).cox.IsRightDescent (d * (P.faceGraph p).cox.simple u) u := by
    unfold CoxeterSystem.IsRightDescent at hdes ⊢
    rw [CoxeterSystem.simple_mul_simple_cancel_right]
    have := (P.faceGraph p).cox.length_mul_simple d u
    omega
  have h2 := hf.lt _ u hu'
  rw [CoxeterSystem.simple_mul_simple_cancel_right] at h2
  have h3 := (chamber_mem_levelSet_iff.1 h).2 _ (simple_mem_setGroup _ hu)
  change f (d * (P.faceGraph p).cox.simple u) ≤ _ at h3
  omega

/-- **The first set is the first chamber.** -/
theorem IsLevel.mem_levelSet_zero_iff (hf : IsLevel f) {a : P.Chambers p} :
    a ∈ P.levelSet p f 0 ↔
      ∃ w, p w ∉ P.rest ∧ mirrorsAt (P.mirrors p) w = ∅ ∧ P.chamber p 1 w = a := by
  constructor
  · intro ha
    obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
    obtain rfl : d = 1 := hf.eq_one (le_antisymm (by simpa using ha.2 d w rfl) (hf.one_le d))
    refine ⟨w, ha.1, eq_empty_of_forall_notMem fun u hu => ?_, rfl⟩
    exact (P.faceGraph p).cox.not_isRightDescent_one u (hf.mirrors_subset_descents (by simp) ha u hu)
  · rintro ⟨w, hw, hA, rfl⟩
    refine chamber_mem_levelSet_iff.2 ⟨hw, fun k hk => ?_⟩
    rw [hA, setGroup, image_empty, Subgroup.closure_empty] at hk
    simp [Subgroup.mem_bot.1 hk]

end Manifold3.ColourPattern

end
