/-
Potentials round polygons and along chains.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# Potentials of closed cochains

A closed cochain changes along each side by values kept across the edges at the corners of every
polygon. Along chains of two involutions, values kept by the second can have any change under
the first.

## Main results

* `exists_chainPotential`: values along chains with given changes.
* `PatternedComplex.Pattern.IsClosedCochain.exists_polygonPotential`: values round the polygons.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- Values kept by `b` that change by given values under `a`, when every class with a change is
a chain, ending at a point fixed by `b`. -/
theorem exists_chainPotential {X : Type*} [Finite X] {a b : Perm X} (ha : ∀ x, a (a x) = x)
    (haf : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (f : X → ZMod 2) (hf : ∀ x, f (a x) = f x)
    (hend : ∀ x, f x ≠ 0 → ∃ e, circleSetoid a b x e ∧ b e = e) :
    ∃ c : X → ZMod 2, (∀ x, c (b x) = c x) ∧ ∀ x, c x + c (a x) = f x := by
  classical
  have := Fintype.ofFinite X
  let τ : Perm X := a * b
  have hcomm : ∀ x y, circleSetoid b a x y ↔ circleSetoid a b x y := fun x y =>
    ⟨fun h => circleSetoid_le (r := circleSetoid a b) (circleSetoid_right a b)
      (circleSetoid_left a b) h,
    fun h => circleSetoid_le (r := circleSetoid b a) (circleSetoid_right b a)
      (circleSetoid_left b a) h⟩
  -- with an end the class is one cycle
  have hone : ∀ {x e}, circleSetoid a b x e → b e = e → ∀ y, circleSetoid a b x y →
      τ.SameCycle e y := by
    intro x e hxe he y hxy
    have hey : circleSetoid b a e y := by
      rw [hcomm]
      exact Setoid.trans' _ (Setoid.symm' _ hxe) hxy
    rcases (circleSetoid_iff_sameCycle hb ha e y).1 hey with h | h
    · exact h
    · rwa [he] at h
  have hcls : ∀ x y, τ.SameCycle x y → circleSetoid a b x y := fun x y h => by
    rw [← hcomm]
    exact (circleSetoid_iff_sameCycle hb ha x y).2 (Or.inl h)
  have hsum : ∀ z, ∑ x with τ.SameCycle z x, f (b x) = 0 := by
    intro z
    by_cases hz : ∀ x, τ.SameCycle z x → f (b x) = 0
    · exact Finset.sum_eq_zero fun x hx => hz x (Finset.mem_filter.1 hx).2
    push Not at hz
    obtain ⟨x₀, hx₀, hne⟩ := hz
    obtain ⟨e, hxe, he⟩ := hend _ hne
    have hze : circleSetoid a b z e :=
      Setoid.trans' _ (Setoid.trans' _ (hcls _ _ hx₀) (circleSetoid_right a b x₀)) hxe
    refine Finset.sum_involution (fun x _ => b (a (b x))) (fun x _ => ?_) (fun x _ _ h => ?_)
      (fun x hx => ?_) (fun x _ => by simp [ha, hb])
    · rw [hb, hf, CharTwo.add_self_eq_zero]
    · exact haf (b x) (b.injective (h.trans (hb x).symm))
    · have hx' : circleSetoid a b z x := hcls _ _ (Finset.mem_filter.1 hx).2
      have : circleSetoid a b z (b (a (b x))) :=
        Setoid.trans' _ (Setoid.trans' _ (Setoid.trans' _ hx' (circleSetoid_right a b x))
          (circleSetoid_left a b _)) (circleSetoid_right a b _)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hone hze he z (Setoid.refl' _ z)).symm.trans (hone hze he _ this)⟩
  obtain ⟨c, hc⟩ := exists_sub_apply_eq τ (fun x => f (b x)) hsum
  have hc' : ∀ x, c x + c (a (b x)) = f (b x) := fun x => by
    have := hc x
    rwa [sub_eq_add_neg, CharTwo.neg_eq] at this
  let P : X → Prop := fun x => ∃ e, circleSetoid a b x e ∧ b e = e
  have hPb : ∀ {x}, P x ↔ P (b x) := fun {x} => exists_congr fun e => and_congr_left fun _ =>
    ⟨fun h => Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right a b x)) h,
      fun h => Setoid.trans' _ (circleSetoid_right a b x) h⟩
  have hPa : ∀ {x}, P x ↔ P (a x) := fun {x} => exists_congr fun e => and_congr_left fun _ =>
    ⟨fun h => Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left a b x)) h,
      fun h => Setoid.trans' _ (circleSetoid_left a b x) h⟩
  -- the values agree from both ends of a chain
  have hsym : ∀ x, P x → c (b x) = c x := by
    rintro x ⟨e, hxe, he⟩
    have hstep : ∀ y, c (τ y) + c (b (τ y)) = c y + c (b y) := fun y => by
      have h₁ := hc' y
      have h₂ := hc' (b (a (b y)))
      rw [hb, ha, hf] at h₂
      change c (a (b y)) + c (b (a (b y))) = _
      revert h₁ h₂
      generalize c (a (b y)) = u, c (b (a (b y))) = v, c y = w, c (b y) = t, f (b y) = r
      revert u v w t r
      decide
    obtain ⟨n, hn⟩ := (hone hxe he x (Setoid.refl' _ x)).exists_nat_pow_eq
    have : c x + c (b x) = c e + c (b e) := by
      rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, hstep, ih]
    rw [he, CharTwo.add_self_eq_zero] at this
    exact (CharTwo.add_eq_zero.1 this).symm
  refine ⟨fun x => if P x then c x else 0, fun x => ?_, fun x => ?_⟩ <;> dsimp only
  · by_cases h : P x
    · rw [if_pos h, if_pos (hPb.1 h), hsym x h]
    · rw [if_neg h, if_neg (mt hPb.2 h)]
  · by_cases h : P x
    · rw [if_pos h, if_pos (hPa.1 h)]
      have := hc' (b x)
      rwa [hb, hsym x h] at this
    · rw [if_neg h, if_neg (mt hPa.2 h), add_zero]
      by_contra e
      exact h (hend x fun e' => e e'.symm)

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- **A closed cochain has values round the polygons**, kept across the edges, that change by it
along the sides. -/
theorem IsClosedCochain.exists_polygonPotential {z : Point P.count → ZMod 2}
    (hz : P.IsClosedCochain z) :
    ∃ H : Point P.count → ZMod 2,
      (∀ p, H (P.flipPoint p) = H p) ∧ ∀ p, H p + H (P.arc p) = z p := by
  classical
  let τ : Perm (Point P.count) := P.flipPoint * P.arc
  obtain ⟨ε, hεa, hεf⟩ := exists_alternating (a := P.arc) (b := P.flipPoint) P.arc_arc P.arc_ne
    P.flipPoint_flipPoint
  have hεf : ∀ p, ε (P.flipPoint p) = !ε p := fun p => hεf p (P.flipPoint_ne p)
  have hiff := circleSetoid_iff_sameCycle (α := P.arc) (τ := P.flipPoint) P.arc_arc
    P.flipPoint_flipPoint
  have hsum : ∀ q, ∑ p with τ.SameCycle q p, z p = 0 := by
    intro q
    refine Eq.trans ?_ (hz.polygon q)
    have hε : ∀ p, τ.SameCycle q p → ε p = ε q := by
      intro p hp
      obtain ⟨n, rfl⟩ := hp.exists_nat_pow_eq
      clear hp
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        simp [τ, hεf, hεa, ih]
    have harc : ∀ p, τ.SameCycle (P.arc q) p ↔ τ.SameCycle q (P.arc p) := fun p => by
      rw [← sameCycle_alpha_iff P.arc_arc P.flipPoint_flipPoint q (P.arc p), P.arc_arc]
    rw [show (∑ p with τ.SameCycle q p, z p) =
        (∑ p with τ.SameCycle q p, P.halfValue z p) +
          ∑ p with τ.SameCycle q p, P.halfValue z (P.arc p) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (P.halfValue_add_arc hz.arc p).symm,
      show (∑ p with τ.SameCycle q p, P.halfValue z (P.arc p)) =
        ∑ p with τ.SameCycle (P.arc q) p, P.halfValue z p from
        Finset.sum_equiv P.arc (fun p => by simp [harc, P.arc_arc]) fun p _ => rfl,
      ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hiff q p).symm
    · refine Finset.disjoint_filter.2 fun p _ hp hp' => ?_
      have := hε _ ((harc p).1 hp')
      rw [hεa, hε p hp] at this
      exact Bool.not_ne_self _ this
  obtain ⟨c, hc⟩ := exists_sub_apply_eq τ z hsum
  have hc' : ∀ p, c p + c (P.flipPoint (P.arc p)) = z p := fun p => by
    have := hc p
    rwa [sub_eq_add_neg, CharTwo.neg_eq] at this
  refine ⟨fun p => if ε p then c p else c (P.flipPoint p), fun p => ?_, fun p => ?_⟩
  · cases h : ε p <;> simp [hεf, h]
  · cases h : ε p
    · have := hc' (P.arc p)
      rw [P.arc_arc, hz.arc] at this
      simpa [hεa, h, add_comm] using this
    · simpa [hεa, h] using hc' p

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
