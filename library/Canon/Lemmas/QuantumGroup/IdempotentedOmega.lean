/-
The involution `ω` of the idempotented quantum group.
-/
import Mathlib.Tactic.NoncommRing
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The involution `ω` of the idempotented quantum group `U̇`

The algebra involution `ω` of the quantum group exchanges `E_i` and `F_i` and sends `K_μ` to
`K_{-μ}`.  It extends to the idempotented quantum group by `ω(1_λ) = 1_{-λ}`, so that it maps the
weight space `1_μ U̇ 1_λ` to `1_{-μ} U̇ 1_{-λ}`.  Here it is built from the automorphism of the
free algebra that exchanges the letters `(1, i) = E_i` and `(-1, i) = F_i`: this maps the left
ideal of the relations at the weight `λ` into the one at `-λ`, since it sends the commutator
relation with the quantum integer `[⟨h_i, λ⟩]` to the negative of the one with `[⟨h_i, -λ⟩]` and
exchanges the Serre relations of the `E_i` with those of the `F_i`.  It respects the product,
and it sends a product of divided powers to the product of the divided powers of the exchanged
letters, so it maps the integral form `AU̇` to itself.
-/

namespace QuantumGroup

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The automorphism of the free algebra on the letters `E_i = (1, i)`, `F_i = (-1, i)` that
exchanges `E_i` and `F_i`. -/
noncomputable def omegaFree : FreeAlgebra k (ℤˣ × I) →ₐ[k] FreeAlgebra k (ℤˣ × I) :=
  FreeAlgebra.lift k fun s => FreeAlgebra.ι k (-s.1, s.2)

theorem omegaFree_ι (s : ℤˣ × I) :
    omegaFree k (FreeAlgebra.ι k s) = FreeAlgebra.ι k (-s.1, s.2) :=
  FreeAlgebra.lift_ι_apply _ _

theorem omegaFree_E (i : I) :
    omegaFree k (FreeAlgebra.ι k ((1 : ℤˣ), i)) = FreeAlgebra.ι k (-1, i) :=
  omegaFree_ι k (1, i)

theorem omegaFree_F (i : I) :
    omegaFree k (FreeAlgebra.ι k ((-1 : ℤˣ), i)) = FreeAlgebra.ι k (1, i) :=
  (omegaFree_ι k (-1, i)).trans (by rw [neg_neg])

theorem omegaFree_word (v : List (ℤˣ × I)) :
    omegaFree k (word k v) = word k (v.map fun s => (-s.1, s.2)) := by
  induction v with
  | nil => simp [word]
  | cons s v ih =>
    have h1 : ∀ (t : ℤˣ × I) (u : List (ℤˣ × I)),
        word k (t :: u) = FreeAlgebra.ι k t * word k u := fun t u => by simp [word]
    rw [h1, map_mul, ih, omegaFree_ι, List.map_cons, h1]

theorem wt_map_neg (v : List (ℤˣ × I)) : wt α (v.map fun s => (-s.1, s.2)) = -wt α v := by
  induction v with
  | nil => simp [wt]
  | cons s v ih =>
    have h1 : ∀ (t : ℤˣ × I) (u : List (ℤˣ × I)),
        wt α (t :: u) = ((t.1 : ℤˣ) : ℤ) • α t.2 + wt α u := fun t u => by simp [wt]
    rw [List.map_cons, h1, ih, h1, neg_add, Units.val_neg, neg_smul]

/-- Exchanging the letters `E_i` and `F_i` maps the left ideal of the relations of `U̇ 1_lam`
into that of `U̇ 1_{-lam}`. -/
theorem omegaFree_mem_relIdeal (lam : X) {x : FreeAlgebra k (ℤˣ × I)}
    (hx : x ∈ relIdeal C α h k q lam) : omegaFree k x ∈ relIdeal C α h k q (-lam) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hx
    · have h1 : omegaFree k ((FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
            algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i (lam + wt α v)))) *
          word k v) =
          (-1 : FreeAlgebra k (ℤˣ × I)) • ((FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
            algebraMap k (FreeAlgebra k (ℤˣ × I))
              (qInt (q ^ C.d i) (h i (-lam + wt α (v.map fun s => (-s.1, s.2)))))) *
          word k (v.map fun s => (-s.1, s.2))) := by
        rw [map_mul, omegaFree_word, map_sub, map_sub, map_mul, map_mul, omegaFree_E,
          omegaFree_F, AlgHom.commutes, wt_map_neg, ← neg_add, map_neg, qInt_neg, map_neg,
          smul_eq_mul]
        noncomm_ring
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, _, rfl⟩))))
    · have h1 : omegaFree k ((FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
            FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) * word k v) =
          (-1 : FreeAlgebra k (ℤˣ × I)) • ((FreeAlgebra.ι k (1, j) * FreeAlgebra.ι k (-1, i) -
            FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, j)) *
          word k (v.map fun s => (-s.1, s.2))) := by
        rw [map_mul, omegaFree_word, map_sub, map_mul, map_mul, omegaFree_E, omegaFree_F,
          smul_eq_mul]
        noncomm_ring
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl (Or.inl (Or.inr ⟨j, i, _, hij.symm, rfl⟩))))
    · have h1 : omegaFree k (qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (e, i))
            (FreeAlgebra.ι k (e, j)) * word k v) =
          qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (-e, i))
            (FreeAlgebra.ι k (-e, j)) * word k (v.map fun s => (-s.1, s.2)) := by
        rw [map_mul, omegaFree_word, map_qSerre, omegaFree_ι, omegaFree_ι]
      rw [h1]
      exact Submodule.subset_span (Or.inl (Or.inr ⟨-e, i, j, _, hij, rfl⟩))
    · exact Submodule.subset_span (Or.inr hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx

/-- The involution `ω` on the space `U̇ 1_lam`, with values in `U̇ 1_{-lam}`: the class of an
element `a` of the free algebra is sent to the class of `a` with the letters `E_i` and `F_i`
exchanged. -/
noncomputable def omegaFrom (lam : X) : From C α h k q lam →+ From C α h k q (-lam) :=
  QuotientAddGroup.lift (relIdeal C α h k q lam).toAddSubgroup
    ((mkFrom C α h k q (-lam)).toAddMonoidHom.comp (omegaFree k).toRingHom.toAddMonoidHom)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).2 (omegaFree_mem_relIdeal C α h k q lam hx))

theorem omegaFrom_mkFrom (lam : X) (a : FreeAlgebra k (ℤˣ × I)) :
    omegaFrom C α h k q lam (mkFrom C α h k q lam a) = mkFrom C α h k q (-lam) (omegaFree k a) :=
  rfl

theorem omegaFrom_smul (lam : X) (c : k) (x : From C α h k q lam) :
    omegaFrom C α h k q lam (c • x) = c • omegaFrom C α h k q lam x := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q lam x
  rw [← mkFrom_smul, omegaFrom_mkFrom, omegaFrom_mkFrom, map_smul, mkFrom_smul]

theorem omegaFrom_mem (lam mu : X) {x : From C α h k q lam}
    (hx : x ∈ homSubmodule C α h k q lam mu) :
    omegaFrom C α h k q lam x ∈ homSubmodule C α h k q (-lam) (-mu) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [omegaFrom_mkFrom, omegaFree_word]
    exact Submodule.subset_span ⟨_, by rw [wt_map_neg, ← neg_add, hv], rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [omegaFrom_smul]; exact Submodule.smul_mem _ _ hx

/-- The involution `ω` of the idempotented quantum group `U̇`, on the weight space
`1_mu U̇ 1_lam`, with values in `1_{-mu} U̇ 1_{-lam}`: the linear map that sends a product
`E_{e₁ i₁} ⋯ E_{eₘ iₘ} 1_lam` of generators to the product
`E_{-e₁ i₁} ⋯ E_{-eₘ iₘ} 1_{-lam}` with `E_i` and `F_i` exchanged. -/
noncomputable def omega (lam mu : X) : Hom C α h k q lam mu →ₗ[k] Hom C α h k q (-lam) (-mu) where
  toFun x := ⟨omegaFrom C α h k q lam x.1, omegaFrom_mem C α h k q lam mu x.2⟩
  map_add' x y := Subtype.ext (map_add (omegaFrom C α h k q lam) x.1 y.1)
  map_smul' c x := Subtype.ext (omegaFrom_smul C α h k q lam c x.1)

/-- `ω` sends the idempotent `1_lam` to `1_{-lam}`. -/
theorem omega_one (lam : X) :
    omega C α h k q lam lam (one C α h k q lam) = one C α h k q (-lam) :=
  Subtype.ext ((omegaFrom_mkFrom C α h k q lam 1).trans (by rw [map_one]; rfl))

/-- `ω` respects the product: `ω(x y) = ω(x) ω(y)`. -/
theorem omega_comp (lam mu nu : X) (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu) :
    omega C α h k q lam nu (comp C α h k q lam mu nu x y) =
      comp C α h k q (-lam) (-mu) (-nu) (omega C α h k q mu nu x) (omega C α h k q lam mu y) := by
  obtain ⟨a, ha⟩ := mkFrom_surjective C α h k q mu x.1
  obtain ⟨b, hb⟩ := mkFrom_surjective C α h k q lam y.1
  apply Subtype.ext
  change omegaFrom C α h k q lam (mulFrom C α h k q lam mu y.1 y.2 x.1) =
    mulFrom C α h k q (-lam) (-mu) (omegaFrom C α h k q lam y.1)
      (omegaFrom_mem C α h k q lam mu y.2) (omegaFrom C α h k q mu x.1)
  rw [← ha, omegaFrom_mkFrom, mulFrom_mkFrom, mulFrom_mkFrom, ← hb, smul_mkFrom,
    omegaFrom_mkFrom, omegaFrom_mkFrom, smul_mkFrom, map_mul]

/-- The weight of a signed sequence with divided powers changes sign when `E_i` and `F_i` are
exchanged. -/
theorem wtDiv_map_neg (w : List (ℤˣ × I × ℕ)) :
    Udot.wtDiv α (w.map fun s => (-s.1, s.2)) = -Udot.wtDiv α w := by
  induction w with
  | nil => simp [Udot.wtDiv]
  | cons s w ih =>
    rw [List.map_cons, wtDiv_cons, ih, wtDiv_cons, neg_add, Units.val_neg]
    simp

/-- Exchanging the letters `E_i` and `F_i` in a product of divided powers. -/
theorem omegaFree_divWordFree (w : List (ℤˣ × I × ℕ)) :
    omegaFree k (divWordFree C k q w) = divWordFree C k q (w.map fun s => (-s.1, s.2)) := by
  induction w with
  | nil => simp [divWordFree]
  | cons s w ih =>
    have h1 : ∀ (t : ℤˣ × I × ℕ) (u : List (ℤˣ × I × ℕ)), divWordFree C k q (t :: u) =
        dividedPowerB (q ^ C.d t.2.1) (FreeAlgebra.ι k (t.1, t.2.1)) t.2.2 *
          divWordFree C k q u := fun t u => by simp [divWordFree]
    rw [h1, map_mul, ih, map_dividedPower, omegaFree_ι, List.map_cons, h1]

/-- `ω` sends a product of divided powers `E_w 1_lam` to the product `E_{-w} 1_{-lam}` of the
divided powers of the exchanged letters. -/
theorem omega_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) :
    omega C α h k q lam mu (divWord C α h k q w lam mu hw) =
      divWord C α h k q (w.map fun s => (-s.1, s.2)) (-lam) (-mu)
        (by rw [wtDiv_map_neg, ← neg_add, hw]) :=
  Subtype.ext ((omegaFrom_mkFrom C α h k q lam _).trans
    (congrArg _ (omegaFree_divWordFree C k q w)))

end UdotOver

namespace AUdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The involution `ω` of `U̇` maps the integral form `AU̇` into itself. -/
theorem omega_mem (lam mu : X) {x : UdotOver.Hom C α h k q lam mu}
    (hx : x ∈ homSubmodule C α h k q lam mu) :
    UdotOver.omega C α h k q lam mu x ∈ homSubmodule C α h k q (-lam) (-mu) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [UdotOver.omega_divWord]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [laurent_smul_def, map_smul, ← laurent_smul_def]
    exact Submodule.smul_mem _ _ hx

end AUdotOver

end QuantumGroup
