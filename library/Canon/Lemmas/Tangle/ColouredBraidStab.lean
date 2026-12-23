/-
Coloured braids and straight strands added on the right: a braid drawn on the first letters of
a word, beside vertical strands on the other letters.
-/
import Canon.Lemmas.Tangle.ColouredBraid
import Canon.Braid.PureStabilization
import Canon.Lemmas.Braid.Stabilisation

/-!
# Coloured braids and the stabilization map

A braid on `n` strands, read as a braid on more strands by adding straight strands after the
last one, acts on a morphism that ends in vertical strands on the new letters as it acts on the
first part of the morphism (`TangleB.FT.braidAction_append`). So a stabilized pure braid drawn on
a word is the braid drawn on the first letters of the word beside the straight strands on the
last `2m` letters (`TangleB.FT.colouredBraid_stabilization`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

/-- Whiskering a morphism `f` between words of two letters on the right by the word `v` and then by
the word `x` is whiskering `f` on the right by the word `v ++ x`. -/
theorem whiskerRight_whiskerRight_pair {a b a' b' : Bool}
    (f : of [a] ⊗ of [b] ⟶ of [a'] ⊗ of [b']) (v x : List Bool) :
    ((f ▷ of v) ▷ of x : of (a :: b :: (v ++ x)) ⟶ of (a' :: b' :: (v ++ x))) =
      f ▷ of (v ++ x) :=
  ((whiskerRight_tensor f (of v) (of x)).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- Whiskering `g` on the left by the letter `a` and then on the right by the word `x` is whiskering
`g` on the right by `x` and then on the left by `a`. -/
theorem whiskerLeft_whiskerRight_cons (a : Bool) {v w : List Bool} (g : of v ⟶ of w)
    (x : List Bool) :
    ((of [a] ◁ g) ▷ of x : of (a :: (v ++ x)) ⟶ of (a :: (w ++ x))) = of [a] ◁ (g ▷ of x) :=
  (whisker_assoc (of [a]) g (of x)).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The crossing of two neighbouring strands of the word `v`, in a longer word `v ++ x`, is the
crossing in `v` beside the vertical strands on `x`. -/
theorem crossAt_append (p : Bool) (x : List Bool) :
    ∀ (i : ℕ) (v : List Bool) (_ : i + 1 < v.length),
      (⟨swapAt i (v ++ x), crossAt p i (v ++ x)⟩ : Σ w : List Bool, (of (v ++ x) ⟶ of w)) =
        ⟨swapAt i v ++ x, (crossAt p i v ▷ of x : of (v ++ x) ⟶ of (swapAt i v ++ x))⟩
  | 0, a :: b :: v, _ => by
    refine congrArg (Sigma.mk (b :: a :: (v ++ x))) ?_
    show (cross p a b ▷ of (v ++ x) : of (a :: b :: (v ++ x)) ⟶ of (b :: a :: (v ++ x))) =
      ((cross p a b ▷ of v : of (a :: b :: v) ⟶ of (b :: a :: v)) ▷ of x)
    exact (whiskerRight_whiskerRight_pair (cross p a b) v x).symm
  | i + 1, a :: v, h => by
    have h' := congrArg (consOut a)
      (crossAt_append p x i v (by simp only [List.length_cons] at h; omega))
    refine h'.trans ?_
    refine congrArg (Sigma.mk (a :: (swapAt i v ++ x))) ?_
    exact (whiskerLeft_whiskerRight_cons a (crossAt p i v) x).symm

/-- A morphism into a word of `n` letters, beside the vertical strands on the word `x`. -/
noncomputable def WordHom.append {u : FT} {n N : ℕ} (x : List Bool) (h : n + x.length = N)
    (y : WordHom u n) : WordHom (u ⊗ of x) N :=
  ⟨⟨y.1.1 ++ x, by rw [List.length_append, y.1.2, h]⟩,
    (y.2 ▷ of x : u ⊗ of x ⟶ of (y.1.1 ++ x))⟩

variable {u : FT} {n N : ℕ}

/-- A braid read on more strands, by a homomorphism that keeps the index of every generator, acts
on a morphism beside vertical strands as the braid acts on the morphism. -/
theorem braidAction_append (φ : Braid.BraidGroup n →* Braid.BraidGroup N)
    (hφ : ∀ i : Fin (n - 1), ∃ h : i.val < N - 1, φ (Braid.BraidGroup.σ i) =
      Braid.BraidGroup.σ ⟨i.val, h⟩)
    (x : List Bool) (h : n + x.length = N) (β : Braid.BraidGroup n) (y : WordHom u n) :
    braidAction (u ⊗ of x) N (φ β) (y.append x h) = (braidAction u n β y).append x h := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing y with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    obtain ⟨hi, hσ⟩ := hφ i
    rw [hσ, braidAction_σ, braidAction_σ]
    refine WordHom.ext_of_eq ?_
    have h1 := congrArg (fun z : Σ w : List Bool, (of (y.1.1 ++ x) ⟶ of w) =>
      (⟨z.1, (y.2 ▷ of x : u ⊗ of x ⟶ of (y.1.1 ++ x)) ≫ z.2⟩ :
        Σ w : List Bool, (u ⊗ of x ⟶ of w)))
      (crossAt_append true x i.val y.1.1 (by rw [y.1.2]; omega))
    refine h1.trans ?_
    exact congrArg (Sigma.mk (swapAt i.val y.1.1 ++ x))
      (comp_whiskerRight y.2 (crossAt true i.val y.1.1) (of x)).symm
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihb, iha]
  | inv a _ iha =>
    apply (braidAction (u ⊗ of x) N (φ a)).injective
    rw [iha, map_inv, map_inv, map_inv]
    simp

/-- The composite of the inclusions of pure braid groups that add one straight strand is, on the
underlying braids, a homomorphism of braid groups that keeps the index of every generator. -/
theorem exists_coe_leRec_inclSucc (n : ℕ) : ∀ (N : ℕ) (h : n ≤ N),
    ∃ φ : Braid.BraidGroup n →* Braid.BraidGroup N,
      (∀ i : Fin (n - 1), ∃ h : i.val < N - 1, φ (Braid.BraidGroup.σ i) =
        Braid.BraidGroup.σ ⟨i.val, h⟩) ∧
      ∀ β : ↥(Braid.PureBraidGroup n),
        ((Nat.leRec (motive := fun N _ => ↥(Braid.PureBraidGroup n) →* ↥(Braid.PureBraidGroup N))
          (MonoidHom.id _) (fun N _ ψ => (Braid.PureBraidGroup.inclSucc N).comp ψ) h β :
            ↥(Braid.PureBraidGroup N)) : Braid.BraidGroup N) = φ β.1 := by
  intro N h
  induction N, h using Nat.le_induction with
  | base =>
    refine ⟨MonoidHom.id _, fun i => ⟨i.2, rfl⟩, fun β => ?_⟩
    rw [Nat.leRec_self]
    rfl
  | succ N h ih =>
    obtain ⟨φ, hφ, hcoe⟩ := ih
    refine ⟨(Braid.BraidGroup.inclSucc N).comp φ, fun i => ?_, fun β => ?_⟩
    · obtain ⟨hi, hσ⟩ := hφ i
      refine ⟨by omega, ?_⟩
      rw [MonoidHom.comp_apply, hσ, Braid.BraidGroup.inclSucc_σ]
    · rw [Nat.leRec_succ _ _ h]
      exact congrArg (Braid.BraidGroup.inclSucc N) (hcoe β)

/-- A stabilized pure braid, drawn on a word that ends in the `2m` letters `x`, is the braid drawn
on the first letters beside the straight strands on `x`. -/
theorem colouredBraid_stabilization (m k : ℕ) (v x : List Bool)
    (hv : v.length = (2 * k + 1) * m) (hx : (v ++ x).length = (2 * k + 3) * m)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    colouredBraid (v ++ x) hx (Braid.PureBraidGroup.stabilization m k β) =
      (colouredBraid v hv β ▷ of x : of (v ++ x) ⟶ of (v ++ x)) := by
  obtain ⟨φ, hφ, hcoe⟩ := exists_coe_leRec_inclSucc ((2 * k + 1) * m) ((2 * k + 3) * m)
    (Nat.mul_le_mul_right m (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) (2 * k)))
  refine colouredBraid_eq (v ++ x) hx _ ?_
  have hN : (2 * k + 1) * m + x.length = (2 * k + 3) * m := by
    rw [← hv, ← List.length_append]
    exact hx
  have h1 := braidAction_append φ hφ x hN β.1 ⟨⟨v, hv⟩, 𝟙 (of v)⟩
  rw [braidAction_id] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · refine congr (congrArg (fun b => ⇑(braidAction (of (v ++ x)) ((2 * k + 3) * m) b)) ?_) ?_
    · exact hcoe β
    · exact WordHom.ext_of_eq (congrArg (Sigma.mk (v ++ x)) (id_whiskerRight (of v) (of x)).symm)
  · rfl

end TangleB.FT
