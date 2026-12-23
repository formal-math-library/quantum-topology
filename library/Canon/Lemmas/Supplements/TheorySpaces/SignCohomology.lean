import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.SSet.ClassesTransport
import Canon.Lemmas.SSet.CocycleSpace

/-!
# The integral cohomology of `ℤ/2` in degrees one and two

Homotopy classes of maps to the spaces of cocycles are cohomology classes. For the classifying space
of `ℤ/2` and integral coefficients there is one class in degree one and there are two in degree two.

## Main definitions

* `Supplements.TheorySpaces.signSpace`: the classifying space of `ℤ/2`.
* `Supplements.TheorySpaces.signValue c`: an integer whose parity is the class of the cocycle `c`.

## Main results

* `Supplements.TheorySpaces.subsingleton_hom_cocycleSpace_one`: degree one.
* `Supplements.TheorySpaces.card_homotopyClass_cocycleSpace_two`: degree two.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat SSet

noncomputable section

namespace Supplements.TheorySpaces

section Classes

variable {A : Type} [AddCommGroup A] {n : ℕ} {X : SSet.{0}} {f g : X ⟶ cocycleSpace A (n + 1)}

/-- The cocycles of homotopic maps differ by a coboundary. -/
theorem exists_coboundary_eq_of_homotopy (H : SSet.Homotopy f g) : ∃ b : X _⦋n⦌ → A,
    coboundary b = pullCochain g cocycleSpace.gen - pullCochain f cocycleSpace.gen := by
  refine ⟨prismCochain (pullCochain H.h cocycleSpace.gen), ?_⟩
  rw [coboundary_prismCochain, cocycleSpace.coboundary_pullCochain_gen, prismCochain_zero, sub_zero,
    ← pullCochain_comp, ← pullCochain_comp, H.h₀, H.h₁]

/-- Maps whose cocycles differ by a coboundary are homotopic. -/
theorem mk_eq_mk_of_coboundary {b : X _⦋n⦌ → A}
    (h : coboundary b = pullCochain g cocycleSpace.gen - pullCochain f cocycleSpace.gen) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  let ω : (X ⊗ Δ[1] : SSet.{0}) _⦋n + 1⦌ → A :=
    pullCochain (fst _ _ ≫ f) cocycleSpace.gen + coboundary (coneCochain b)
  have hω : coboundary ω = 0 := by
    refine (map_add (coboundaryHom _ _) _ _).trans ?_
    rw [coboundaryHom_apply, coboundaryHom_apply, cocycleSpace.coboundary_pullCochain_gen,
      coboundary_coboundary, add_zero]
  have key (i : X ⟶ X ⊗ Δ[1]) (hi : i ≫ fst _ _ = 𝟙 X) :
      pullCochain (i ≫ cocycleSpace.lift ω hω) cocycleSpace.gen =
        pullCochain f cocycleSpace.gen + coboundary (pullCochain i (coneCochain b)) := by
    rw [pullCochain_comp, cocycleSpace.pullCochain_lift, coboundary_pullCochain]
    refine congrArg (· + pullCochain i (coboundary (coneCochain b))) ?_
    refine (pullCochain_comp i _ _).symm.trans (congrArg (pullCochain · cocycleSpace.gen) ?_)
    rw [← Category.assoc, hi, Category.id_comp]
  refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (cocycleSpace.lift ω hω)
    (cocycleSpace.hom_ext ?_) (cocycleSpace.hom_ext ?_))
  · rw [key _ (ι₀_fst X), pullCochain_ι₀_coneCochain, coboundary_zero, add_zero]
  · rw [key _ (ι₁_fst X), pullCochain_ι₁_coneCochain, h, add_sub_cancel]

end Classes

/-- The classifying space of `ℤ/2`. -/
abbrev signSpace : SSet.{0} := nerve (SingleObj ℤˣ)

/-- The edge of an element of the group. -/
def signEdge (g : ℤˣ) : signSpace _⦋1⦌ :=
  ComposableArrows.mk₁ (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from g)

/-- The triangle of two elements of the group. -/
def signPair (g h : ℤˣ) : signSpace _⦋2⦌ :=
  ComposableArrows.mk₂ (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from g)
    (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from h)

/-- Edges with the same element are equal. -/
theorem signEdge_eq {g : ℤˣ} {x : signSpace _⦋1⦌} (h : g = x.hom) : signEdge g = x :=
  ComposableArrows.ext₁ rfl rfl (h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Triangles with the same elements are equal. -/
theorem signPair_eq {g h : ℤˣ} {x : ComposableArrows (SingleObj ℤˣ) 2} (h₀ : g = x.map' 0 1)
    (h₁ : h = x.map' 1 2) : signPair g h = x :=
  ComposableArrows.ext₂ rfl rfl rfl
    (h₀.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (h₁.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value of a coboundary on a triangle. -/
theorem coboundary_signPair (b : signSpace _⦋1⦌ → ℤ) (g h : ℤˣ) :
    coboundary b (signPair g h) = b (signEdge h) - b (signEdge (h * g)) + b (signEdge g) := by
  have e (a : Fin 3 → ℤ) : ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • a j = a 0 - a 1 + a 2 := by
    simp [Fin.sum_univ_three]
    ring
  refine (e fun j => b (signSpace.δ j (signPair g h))).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg b (signEdge_eq rfl).symm)
    (congrArg b (signEdge_eq rfl).symm)) (congrArg b (signEdge_eq rfl).symm)

/-- There is one map to the space of integral cocycles of degree one. -/
theorem subsingleton_hom_cocycleSpace_one : Subsingleton (signSpace ⟶ cocycleSpace ℤ 1) := by
  have key (c : signSpace _⦋1⦌ → ℤ) (hc : coboundary c = 0) : c = 0 := by
    have h (g : ℤˣ) := (coboundary_signPair c g g).symm.trans (congrFun hc _)
    have h₁ := h 1
    funext x
    obtain ⟨g, rfl⟩ : ∃ g, signEdge g = x := ⟨x.hom, signEdge_eq rfl⟩
    have h₂ := h g
    rw [mul_one] at h₁
    rw [Int.units_mul_self] at h₂
    change _ = (0 : ℤ) at h₁ h₂ ⊢
    omega
  exact ⟨fun f g => cocycleSpace.hom_ext
    ((key _ (cocycleSpace.coboundary_pullCochain_gen f)).trans
      (key _ (cocycleSpace.coboundary_pullCochain_gen g)).symm)⟩

/-- The values of a cocycle on the triangles with a degenerate edge are equal. -/
theorem apply_signPair_one {c : signSpace _⦋2⦌ → ℤ} (hc : coboundary c = 0) (g : ℤˣ) :
    c (signPair 1 g) = c (signPair 1 1) ∧ c (signPair g 1) = c (signPair 1 1) := by
  have e (a : Fin 4 → ℤ) : ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • a j = a 0 - a 1 + a 2 - a 3 := by
    simp [Fin.sum_univ_four]
    ring
  have key (g h k : ℤˣ) : c (signPair h k) - c (signPair (h * g) k) + c (signPair g (k * h)) -
      c (signPair g h) = 0 := by
    let p : signSpace _⦋3⦌ :=
      ComposableArrows.mk₃ (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from g)
        (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from h)
        (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from k)
    refine Eq.trans ?_ ((e fun j => c (signSpace.δ j p)).symm.trans (congrFun hc p))
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·)
      (congrArg c (signPair_eq rfl rfl)) (congrArg c (signPair_eq rfl rfl)))
        (congrArg c (signPair_eq rfl rfl))) (congrArg c (signPair_eq rfl rfl))
  have h₁ := key 1 1 g
  have h₂ := key g 1 1
  simp only [mul_one, one_mul] at h₁ h₂
  constructor <;> linarith

/-- The sum of two values of a cochain. Its parity is the class of a cocycle. -/
def signValue (c : signSpace _⦋2⦌ → ℤ) : ℤ :=
  c (signPair 1 1) + c (signPair (-1) (-1))

/-- The value of a coboundary is even. -/
theorem signValue_coboundary (b : signSpace _⦋1⦌ → ℤ) :
    signValue (coboundary b) = 2 * b (signEdge (-1)) := by
  unfold signValue
  rw [coboundary_signPair, coboundary_signPair, mul_one, neg_mul_neg, mul_one]
  ring

/-- A cocycle with an even value is a coboundary. -/
theorem exists_coboundary_eq_of_even {c : signSpace _⦋2⦌ → ℤ} (hc : coboundary c = 0)
    (h : Even (signValue c)) : ∃ b : signSpace _⦋1⦌ → ℤ, coboundary b = c := by
  obtain ⟨m, hm⟩ := h
  unfold signValue at hm
  let b (x : signSpace _⦋1⦌) : ℤ := if (show ℤˣ from x.hom) = 1 then c (signPair 1 1) else m
  have h₁ : b (signEdge 1) = c (signPair 1 1) := if_pos rfl
  have h₂ : b (signEdge (-1)) = m := if_neg (by decide)
  refine ⟨b, funext fun x => ?_⟩
  obtain ⟨g, h, rfl⟩ : ∃ g h, signPair g h = x := ⟨ComposableArrows.map' (n := 2) x 0 1,
    ComposableArrows.map' (n := 2) x 1 2, signPair_eq rfl rfl⟩
  rw [coboundary_signPair]
  obtain ⟨h₃, h₄⟩ := apply_signPair_one hc (-1)
  obtain rfl | rfl := Int.units_eq_one_or g <;> obtain rfl | rfl := Int.units_eq_one_or h
  · rw [mul_one, h₁]
    ring
  · rw [mul_one, h₁, h₃]
    ring
  · rw [one_mul, h₁, h₄]
    ring
  · rw [neg_mul_neg, mul_one, h₁, h₂]
    linarith

/-- The cocycle that is one on two nontrivial elements and zero else has an odd value. -/
theorem exists_signValue_eq_one :
    ∃ c : signSpace _⦋2⦌ → ℤ, coboundary c = 0 ∧ signValue c = 1 := by
  let s (g h : ℤˣ) : ℤ := if g = -1 ∧ h = -1 then 1 else 0
  let c (x : signSpace _⦋2⦌) : ℤ :=
    s (ComposableArrows.map' (n := 2) x 0 1) (ComposableArrows.map' (n := 2) x 1 2)
  refine ⟨c, funext fun p => ?_, (by decide : s 1 1 + s (-1) (-1) = 1)⟩
  have hs (g h k : ℤˣ) : s h k - s (h * g) k + s g (k * h) - s g h = 0 := by decide +revert
  have e (a : Fin 4 → ℤ) : ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • a j = a 0 - a 1 + a 2 - a 3 := by
    simp [Fin.sum_univ_four]
    ring
  obtain ⟨_, _, _, _, g, h, k, rfl⟩ := ComposableArrows.mk₃_surjective p
  exact (e fun j => c (signSpace.δ j _)).trans (hs g h k)

/-- **The second cohomology of `ℤ/2`**: there are two classes of maps to the space of integral
cocycles of degree two. -/
theorem card_homotopyClass_cocycleSpace_two :
    Nat.card (HomotopyClass signSpace (cocycleSpace ℤ 2)) = 2 := by
  let v (f : signSpace ⟶ cocycleSpace ℤ 2) : ℤ := signValue (pullCochain f cocycleSpace.gen)
  have hv (f g : signSpace ⟶ cocycleSpace ℤ 2) :
      signValue (pullCochain g cocycleSpace.gen - pullCochain f cocycleSpace.gen) = v g - v f :=
    (add_sub_add_comm _ _ _ _).symm
  let t : HomotopyClass signSpace (cocycleSpace ℤ 2) → ZMod 2 :=
    Quot.lift (fun f => (v f : ZMod 2)) fun f g ⟨H⟩ => by
      obtain ⟨b, hb⟩ := exists_coboundary_eq_of_homotopy H
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ⟨b (signEdge (-1)), ?_⟩
      rw [← hv, ← hb, signValue_coboundary]
      rfl
  have ht : Function.Bijective t := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective x
      obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective y
      have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub (v f) (v g) 2).1 h
      rw [← hv] at h'
      obtain ⟨b, hb⟩ := exists_coboundary_eq_of_even
        ((map_sub (coboundaryHom (A := ℤ) signSpace 2) _ _).trans
          (sub_eq_zero.2 ((cocycleSpace.coboundary_pullCochain_gen g).trans
            (cocycleSpace.coboundary_pullCochain_gen f).symm))) (even_iff_two_dvd.2 h')
      exact mk_eq_mk_of_coboundary hb
    · obtain ⟨c, hc, hc'⟩ := exists_signValue_eq_one
      obtain rfl | rfl : x = 0 ∨ x = 1 := by decide +revert
      · exact ⟨HomotopyClass.mk (cocycleSpace.lift 0 coboundary_zero), rfl⟩
      · refine ⟨HomotopyClass.mk (cocycleSpace.lift c hc), ?_⟩
        change ((signValue (pullCochain (cocycleSpace.lift c hc) cocycleSpace.gen) : ℤ) :
          ZMod 2) = 1
        rw [cocycleSpace.pullCochain_lift, hc', Int.cast_one]
  rw [Nat.card_congr (Equiv.ofBijective t ht), Nat.card_zmod]

end Supplements.TheorySpaces
