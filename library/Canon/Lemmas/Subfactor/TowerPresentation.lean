import Canon.Lemmas.Subfactor.TowerValue
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# The presentation of the relative commutants of a Jones tower

The values of lists of slices in a Jones tower (`Subfactor.Tower.value`) are the values on
tangles of a presentation of the filtered algebra of the relative commutants `(T 0)' ∩ T k`, on
the labels `(T 0)' ∩ T k` themselves: the value is multiplicative, invariant under isotopy,
compatible with adding a string on the right, and an annular tangle acts on values by a linear
map, the element of a list of slices being local.

## Main definitions

* `Subfactor.Tower.incl h k`: the inclusion of `(T 0)' ∩ T k` into `(T 0)' ∩ T (k + 1)`.
* `Subfactor.Tower.tangleValue`: the value of a tangle, a monoid homomorphism.
* `Subfactor.Tower.IsTowerPresentation T e tr δ Φ`: the presentation `Φ` takes the tangle of a
  list of slices to its value in the tower.

## Main results

* `Subfactor.Tower.value_context_map_shift`: the value of a list of slices that contains a
  sublist with equally many end points on both sides is the value of the list with that sublist
  replaced by a box labelled by its value.
* `Subfactor.Tower.exists_isTowerPresentation`: there is such a presentation.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-- The inclusion of `(T 0)' ∩ T k` into `(T 0)' ∩ T (k + 1)`. -/
noncomputable def incl (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    Label T k →ₐ[ℂ] Label T (k + 1) :=
  (StarSubalgebra.inclusion (show relativeCommutant (T 0) (T k) ≤
    relativeCommutant (T 0) (T (k + 1)) from inf_le_inf_left _ (h.mono k))).toAlgHom

/-- The inclusion of the relative commutants does not change the element. -/
theorem coe_incl (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (x : Label T k) :
    (incl h k x : B) = x := rfl

/-- The inclusions of the relative commutants are injective. -/
theorem incl_injective (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    Function.Injective (incl h k) := by
  intro x y hxy
  have hB : (incl h k x : B) = incl h k y := congrArg Subtype.val hxy
  rw [coe_incl, coe_incl] at hB
  exact Subtype.ext hB

/-- The presentation `Φ` of the relative commutants takes the tangle of every list of slices to
the value of the list in the tower. -/
def IsTowerPresentation (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (δ : ℝ)
    {incl : ∀ k, Label T k →ₐ[ℂ] Label T (k + 1)}
    (Φ : Presentation ℂ (Label T) (Label T) incl) : Prop :=
  ∀ (k : ℕ) (w : List (Slice (Label T))) (hw : Valid false k w k),
    (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord w hw)) : B) = value T e tr δ k w

/-- The value of a tangle with `k` end points on each edge in `(T 0)' ∩ T k`: the value of any
of its lists of slices. -/
noncomputable def tangleValue (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) (k : ℕ) : TangleB (Label T) false k k →* Label T k where
  toFun := Quot.lift (fun w => ⟨value T e tr δ k w.1, value_mem T e tr δ k w.1⟩)
    fun w w' hs => Subtype.ext (value_eq_of_step h hδ hτ w.2 w'.2 hs)
  map_one' := Subtype.ext (value_nil h k)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact Subtype.ext (value_append h x.2 y.2)

/-! ### A box inside a list of slices -/

/-- A box on a row of strings, the region on its left being unshaded, is a valid list of
slices. -/
theorem valid_box {c j p : ℕ} (hp : p + j ≤ c) (hs : shade false p = false) (X : Label T j) :
    Valid false c [Slice.box p X] c :=
  ⟨⟨hp, hs⟩, by show c - j + j = c; omega⟩

/-- The element of a list of slices that contains a box is the product of the elements of the
slices above it, the shift of its label, and the element of the slices below it. -/
theorem eval_context_box (h : IsAlgebraicJonesTower T e tr) {N k b c j p : ℕ}
    {u v : List (Slice (Label T))} (hu : Valid false k u c) (hv : Valid false c v b)
    (hp : p + j ≤ c) (hs : shade false p = false) (X : Label T j) (hN : Even (N + k))
    (hN' : k + 2 * (u.length + 1 + v.length) ≤ N) :
    eval T e tr δ N k (u ++ [Slice.box p X] ++ v) =
      eval T e tr δ N k u * shiftBy T e tr p (X : B) * eval T e tr δ N c v := by
  have hbox := valid_box hp hs X
  have hc := valid_le_add_length hu
  have hNc : Even (N + c) := by
    have := valid_even_add hu
    rw [Nat.even_add] at this hN ⊢
    exact hN.trans this
  have hl₁ : (u ++ [Slice.box p X] ++ v).length = u.length + 1 + v.length := by
    simp only [List.length_append, List.length_singleton]
  have hl₂ : (u ++ [Slice.box p X]).length = u.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  rw [eval_append h (hu.append hbox) hv hN (by rw [hl₁]; exact hN'),
    eval_append h hu hbox hN (by rw [hl₂]; omega), eval_box h X hp, mul_assoc, mul_assoc,
    padTo_mul_eval h hv (by omega), mul_assoc]

/-- The value of a list of slices that contains a box is additive in the label of the box. -/
theorem value_context_box_add (h : IsAlgebraicJonesTower T e tr) {k c j p : ℕ}
    {u v : List (Slice (Label T))} (hu : Valid false k u c) (hv : Valid false c v k)
    (hp : p + j ≤ c) (hs : shade false p = false) (X Y : Label T j) :
    value T e tr δ k (u ++ [Slice.box p (X + Y)] ++ v) =
      value T e tr δ k (u ++ [Slice.box p X] ++ v) +
        value T e tr δ k (u ++ [Slice.box p Y] ++ v) := by
  have hbox : ∀ Z : Label T j, Valid false k (u ++ [Slice.box p Z] ++ v) k := fun Z =>
    (hu.append (valid_box hp hs Z)).append hv
  have hlen : ∀ Z : Label T j, (u ++ [Slice.box p Z] ++ v).length = u.length + 1 + v.length :=
    fun Z => by simp only [List.length_append, List.length_singleton]
  have hN : Even (k + 2 * (u.length + 1 + v.length) + k) :=
    ⟨k + (u.length + 1 + v.length), by ring⟩
  have hle : relativeCommutant (T 0) (T k) ≤ T k := inf_le_right
  refine value_eq h (hbox _) hN (by rw [hlen]) (add_mem (hle (value_mem T e tr δ k _))
    (hle (value_mem T e tr δ k _))) ?_
  rw [add_mul, value_mul_padTo h (hbox X) hN (by rw [hlen]),
    value_mul_padTo h (hbox Y) hN (by rw [hlen]), eval_context_box h hu hv hp hs _ hN le_rfl,
    eval_context_box h hu hv hp hs _ hN le_rfl, eval_context_box h hu hv hp hs _ hN le_rfl]
  show _ * shiftBy T e tr p ((X : B) + Y) * _ = _
  rw [shiftBy_add_eq h p X.2 Y.2, mul_add, add_mul]

/-- The value of a list of slices that contains a box is homogeneous in the label of the
box. -/
theorem value_context_box_smul (h : IsAlgebraicJonesTower T e tr) {k c j p : ℕ}
    {u v : List (Slice (Label T))} (hu : Valid false k u c) (hv : Valid false c v k)
    (hp : p + j ≤ c) (hs : shade false p = false) (a : ℂ) (X : Label T j) :
    value T e tr δ k (u ++ [Slice.box p (a • X)] ++ v) =
      a • value T e tr δ k (u ++ [Slice.box p X] ++ v) := by
  have hbox : ∀ Z : Label T j, Valid false k (u ++ [Slice.box p Z] ++ v) k := fun Z =>
    (hu.append (valid_box hp hs Z)).append hv
  have hlen : ∀ Z : Label T j, (u ++ [Slice.box p Z] ++ v).length = u.length + 1 + v.length :=
    fun Z => by simp only [List.length_append, List.length_singleton]
  have hN : Even (k + 2 * (u.length + 1 + v.length) + k) :=
    ⟨k + (u.length + 1 + v.length), by ring⟩
  have hle : relativeCommutant (T 0) (T k) ≤ T k := inf_le_right
  refine value_eq h (hbox _) hN (by rw [hlen])
    ((T k).smul_mem (hle (value_mem T e tr δ k _)) a) ?_
  rw [smul_mul_assoc, value_mul_padTo h (hbox X) hN (by rw [hlen]),
    eval_context_box h hu hv hp hs _ hN le_rfl, eval_context_box h hu hv hp hs _ hN le_rfl]
  show _ * shiftBy T e tr p (a • (X : B)) * _ = _
  rw [shiftBy_smul h p a X.2, mul_smul_comm, smul_mul_assoc]

/-- **Locality of the value.** The value of a list of slices that contains a list with equally
many end points on both sides, moved to the right of `p` strings, is the value of the list with
that sublist replaced by a box labelled by its value. -/
theorem value_context_map_shift (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k c j p : ℕ} {u v t : List (Slice (Label T))}
    (hu : Valid false k u c) (hv : Valid false c v k) (hp : p + j ≤ c)
    (hs : shade false p = false) (ht : Valid false j t j) :
    value T e tr δ k (u ++ t.map (Slice.shift p) ++ v) =
      value T e tr δ k
        (u ++ [Slice.box p (⟨value T e tr δ j t, value_mem T e tr δ j t⟩ : Label T j)] ++ v) := by
  obtain ⟨X, hX⟩ : ∃ X : Label T j, X = ⟨value T e tr δ j t, value_mem T e tr δ j t⟩ := ⟨_, rfl⟩
  rw [← hX]
  have hbox := valid_box hp hs X
  have hmap : Valid false c (t.map (Slice.shift p)) c := valid_map_shift hs hp ht
  have hw₁ : Valid false k (u ++ t.map (Slice.shift p) ++ v) k := (hu.append hmap).append hv
  have hw₂ : Valid false k (u ++ [Slice.box p X] ++ v) k := (hu.append hbox).append hv
  have hl₁ : (u ++ t.map (Slice.shift p) ++ v).length = u.length + t.length + v.length := by
    simp only [List.length_append, List.length_map]
  have hl₂ : (u ++ [Slice.box p X] ++ v).length = u.length + 1 + v.length := by
    simp only [List.length_append, List.length_singleton]
  have hc := valid_le_add_length hu
  obtain ⟨N, hNdef⟩ : ∃ N, N = k + 2 * (u.length + t.length + 1 + v.length) := ⟨_, rfl⟩
  have hN : Even (N + k) := ⟨k + (u.length + t.length + 1 + v.length), by rw [hNdef]; ring⟩
  have hNc : Even (N + c) := by
    have := valid_even_add hu
    rw [Nat.even_add] at this hN ⊢
    exact hN.trans this
  have hle : relativeCommutant (T 0) (T k) ≤ T k := inf_le_right
  refine value_eq h hw₁ hN (by rw [hl₁]; omega) (hle (value_mem T e tr δ k _)) ?_
  rw [value_mul_padTo h hw₂ hN (by rw [hl₂]; omega)]
  refine eval_congr_context h hu hmap hbox hv hN (by rw [hl₁]; omega) (by rw [hl₂]; omega) ?_
  rw [eval_map_shift_eq_value h hδ hτ ((shade_false_eq_false_iff p).1 hs) ht hp hNc (by omega),
    eval_box h X hp, hX]

/-! ### The presentation -/

/-- The values of lists of slices in a Jones tower are the values on tangles of a presentation
of the relative commutants. -/
theorem exists_isTowerPresentation (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) :
    ∃ Φ : Presentation ℂ (Label T) (Label T) (incl h), IsTowerPresentation T e tr δ Φ := by
  have hsurj : ∀ k, Function.Surjective
      (MonoidAlgebra.lift ℂ (Label T k) (TangleB (Label T) false k k) (tangleValue h hδ hτ k)) := by
    intro k x
    refine ⟨MonoidAlgebra.of ℂ _ (TangleB.box x), ?_⟩
    rw [MonoidAlgebra.lift_of]
    exact Subtype.ext (value_box h x)
  have hadd : ∀ (k : ℕ) (S : TangleB (Label T) false k k),
      tangleValue h hδ hτ (k + 1) S.addStrand = incl h k (tangleValue h hδ hτ k S) := by
    rintro k ⟨w, hw⟩
    exact Subtype.ext (value_succ h hδ hτ hw)
  have hann : ∀ (j k : ℕ) (A : AnnularTangle (Label T) j k), ∃ F : Label T j →ₗ[ℂ] Label T k,
      ∀ S : TangleB (Label T) false j j,
        tangleValue h hδ hτ k (A.act S) = F (tangleValue h hδ hτ j S) := by
    intro j k A
    obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
    refine ⟨{ toFun := fun X => ⟨value T e tr δ k (u ++ [Slice.box p X] ++ v),
                value_mem T e tr δ k _⟩
              map_add' := fun X Y => Subtype.ext (value_context_box_add h hu hv hp hs X Y)
              map_smul' := fun a X => Subtype.ext (value_context_box_smul h hu hv hp hs a X) },
      ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨h', hA'⟩ := hA t ht
    refine Subtype.ext ?_
    show (tangleValue h hδ hτ k (A.act (TangleB.ofWord t ht)) : B) = _
    rw [hA']
    exact value_context_map_shift h hδ hτ hu hv hp hs ht
  obtain ⟨Φ, hΦ⟩ := Presentation.exists_of_monoidHom (K := ℂ) (incl := incl h)
    (tangleValue h hδ hτ) hsurj (incl_injective h) hadd hann
  exact ⟨Φ, fun k w hw => by rw [hΦ]; rfl⟩

end Tower

end Subfactor
