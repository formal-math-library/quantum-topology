import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Classes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassInduction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PolynomialCohomology

/-!
# The cohomology of the space of a braid word

Without letters, the cohomology ring is polynomial in the classes of the strands. In general, the
classes of the strands between the letters generate the cohomology. Hence there is no class of odd
degree, the classes of degree zero are the scalars, and the Frobenius map acts in degree `2 * i` as
`2 ^ i`.

## Main results

* `WebsterWilliamson.ChainSpace.exists_algEquiv_nil`: the cohomology ring without letters.
* `WebsterWilliamson.OpenBraid.eq_zero_or_pullClass_frobenius`: the action of the Frobenius map.
-/

universe w

open CategoryTheory TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson Soergel

noncomputable section

namespace WebsterWilliamson.OpenBraid

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {n : ℕ}

/-- Unit vectors are coordinates without letters. -/
def unitCoordinates (ξ : Fin n → UnitVector) : Coordinates ([] : List (Fin (n - 1) × Bool)) :=
  (fun a ↦ a.elim0, fun q ↦ ⟨(ξ q).1, norm_ne_zero_iff.1 (by rw [(ξ q).2]; exact one_ne_zero)⟩)

theorem firstLine_unitCoordinates (ξ : Fin n → UnitVector) (q : Fin n) :
    firstLine [] q (mk (unitCoordinates ξ)) = (ξ q).line :=
  ((Coordinates.isEquivariant_first [] q).line_mk _).trans
    (congrArg _ (UnitVector.normalize_eq (Coordinates.first_ne_zero _ q) rfl))

/-- Without letters, a point with unit vectors in its lines is a tuple of unit vectors. -/
def unitVectorsNil : UnitVectors (firstLine ([] : List (Fin (n - 1) × Bool))) ≃ₜ
    (Fin n → UnitVector) where
  toFun z := z.1.2
  invFun ξ := ⟨(mk (unitCoordinates ξ), ξ), fun q ↦ (firstLine_unitCoordinates ξ q).symm⟩
  left_inv z := Subtype.ext (Prod.ext
    (ext_nil fun q ↦ (firstLine_unitCoordinates _ q).trans (z.2 q)) rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk ((mk.continuous.comp (.prodMk continuous_const
    (continuous_pi fun q ↦ (UnitVector.continuous_val.comp (continuous_apply q)).subtype_mk
      _))).prodMk continuous_id) _

instance : ContractibleSpace (UnitVectors (firstLine ([] : List (Fin (n - 1) × Bool)))) :=
  unitVectorsNil.contractibleSpace

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2} (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

include hx

/-- **The cohomology ring without letters** is the polynomial ring in the classes of the strands. -/
theorem _root_.WebsterWilliamson.ChainSpace.exists_algEquiv_nil : ∃ A : MvPolynomial (Fin n) k ≃ₐ[k]
    CohomologyRing k (TopCat.of (OpenBraid ([] : List (Fin (n - 1) × Bool)))),
      ∀ q, A (.X q) = DirectSum.of _ 2 (firstClass x [] q) :=
  exists_algEquiv_cohomologyRing hx
    (X := TopCat.of (OpenBraid ([] : List (Fin (n - 1) × Bool)))) (firstLine [])

/-- Induction over the cohomology of the space of a braid word: the classes on which the Frobenius
map acts as `2` generate. -/
theorem class_induction (w : List (Fin (n - 1) × Bool))
    {P : ∀ m : ℤ, CohomologyClass k (TopCat.of (OpenBraid w)) m → Prop} (zero : ∀ m, P m 0)
    (scalar : ∀ r : k, P 0 (r • oneClass k _))
    (add : ∀ m (a b : CohomologyClass k (TopCat.of (OpenBraid w)) m), P m a → P m b → P m (a + b))
    (mul : ∀ c : CohomologyClass k (TopCat.of (OpenBraid w)) 2,
      pullClass (TopCat.ofHom frobenius) c = (2 : k) • c → ∀ (m m' : ℤ) (h : 2 + m = m')
        (b : CohomologyClass k (TopCat.of (OpenBraid w)) m), P m b → P m' (b.comp c h))
    (m : ℤ) (a : CohomologyClass k (TopCat.of (OpenBraid w)) m) : P m a := by
  induction w generalizing m with
  | nil =>
    obtain ⟨A, hA⟩ := ChainSpace.exists_algEquiv_nil (n := n) hx
    refine cohomologyClass_induction A hA zero scalar add (fun q ↦ mul _ ?_) m a
    exact (isClassOf_firstClass q).pullClass_frobenius
      (χ := (Pi.evalMonoidHom _ q).comp ((Pi.evalMonoidHom _ 0).comp (torus []).subtype)) hx
  | cons l w ih =>
    have h (m : ℤ) (a : CohomologyClass k (TopCat.of (OpenBraid w)) m) :
        P m (pullClass (TopCat.ofHom tail) a) := by
      refine ih (P := fun m a ↦ P m (pullClass (TopCat.ofHom tail) a)) (fun m ↦ ?_) (fun r ↦ ?_)
        (fun m a b ha hb ↦ ?_) (fun c hc m m' h b hb ↦ ?_) m a
      · rw [pullClass_zero]
        exact zero m
      · rw [pullClass_smul, pullClass_one]
        exact scalar r
      · rw [pullClass_add]
        exact add m _ _ ha hb
      · rw [pullClass_mul]
        refine mul _ ?_ m m' h _ hb
        rw [← pullClass_smul, ← hc, ← pullClass_comp, ← pullClass_comp]
        exact congrArg (pullClass · c) (ConcreteCategory.hom_ext _ _ tail_frobenius)
    obtain ⟨⟨b, c⟩, hbc, -⟩ := existsUnique_pullClass_add (isIso_biprodDesc_tail hx l w)
      (show 2 + (m - 2) = m by ring) a
    rw [← hbc]
    refine add m _ _ (h m b) (mul _ ?_ _ _ _ _ (h _ c))
    exact (isClassOf_firstClass (lo n l.1)).pullClass_frobenius
      (χ := (Pi.evalMonoidHom _ (lo n l.1)).comp
        ((Pi.evalMonoidHom _ 0).comp (torus (l :: w)).subtype)) hx

/-- The cohomology of the space of a braid word is in even degrees, where the Frobenius map acts by
powers of two. -/
theorem eq_zero_or_pullClass_frobenius {w : List (Fin (n - 1) × Bool)} {m : ℤ}
    (a : CohomologyClass k (TopCat.of (OpenBraid w)) m) :
    a = 0 ∨ ∃ i : ℕ, m = 2 * i ∧ pullClass (TopCat.ofHom frobenius) a = (2 : k) ^ i • a := by
  refine class_induction hx w
    (P := fun m a ↦ a = 0 ∨
      ∃ i : ℕ, m = 2 * i ∧ pullClass (TopCat.ofHom frobenius) a = (2 : k) ^ i • a)
    (fun m ↦ .inl rfl) (fun r ↦ .inr ⟨0, by simp, ?_⟩) (fun m a b ha hb ↦ ?_)
    (fun c hc m m' h b hb ↦ ?_) m a
  · rw [pullClass_smul, pullClass_one, pow_zero, one_smul]
  · obtain rfl | ⟨i, rfl, hi⟩ := ha
    · rwa [zero_add]
    · obtain rfl | ⟨j, hj, hj'⟩ := hb
      · rw [add_zero]
        exact .inr ⟨i, rfl, hi⟩
      · obtain rfl : i = j := by omega
        exact .inr ⟨i, rfl, by rw [pullClass_add, hi, hj', smul_add]⟩
  · obtain rfl | ⟨j, rfl, hj⟩ := hb
    · exact .inl (ShiftedHom.zero_comp ..)
    · refine .inr ⟨j + 1, by rw [← h]; push_cast; ring, ?_⟩
      rw [pullClass_mul, hj, hc, ShiftedHom.comp_smul, ShiftedHom.smul_comp, smul_smul, pow_succ']

/-- The classes of degree zero are the scalars. -/
theorem exists_smul_oneClass {w : List (Fin (n - 1) × Bool)}
    (b : CohomologyClass k (TopCat.of (OpenBraid w)) 0) : ∃ r : k, r • oneClass k _ = b := by
  refine class_induction hx w (P := fun m b ↦ ∀ h : m = 0, ∃ r : k, r • oneClass k _ = h ▸ b)
    (fun m h ↦ ?_) (fun r h ↦ ⟨r, rfl⟩) (fun m a b ha hb h ↦ ?_)
    (fun c hc m m' h b hb h' ↦ ?_) 0 b rfl
  · subst h
    exact ⟨0, zero_smul ..⟩
  · subst h
    obtain ⟨r, hr⟩ := ha rfl
    obtain ⟨s, hs⟩ := hb rfl
    exact ⟨r + s, by rw [add_smul, hr, hs]⟩
  · subst h'
    obtain rfl := cohomologyClass_eq_zero_of_neg (by omega) b
    exact ⟨0, by rw [zero_smul, ShiftedHom.zero_comp]⟩

end WebsterWilliamson.OpenBraid
