import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Category.Center.Abelian
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finiteness of the Drinfeld centre

The matrix coefficients of half-braidings at the simple objects lie in a finite-dimensional
space, and averaging pairs those of non-isomorphic simple objects of the centre to zero and those
of one simple object non-degenerately. Hence the centre has finitely many simple classes when
the dimension is nonzero.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

namespace DrinfeldCenter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] [IsAlgClosed k] [Finite (SimpleClass C)]
  {ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.repᘁ)ᘁ : C)}

/-- The centre has finitely many classes of simple objects when the dimension of `C` is
nonzero. -/
theorem finite_simpleClass (δ e : SimpleClass C → k)
    (hδ : ∀ s, rightQuantumTrace (ψ s).inv = δ s • 𝟙 (𝟙_ C))
    (he : ∀ s, leftQuantumTrace (ψ s).hom = e s • 𝟙 (𝟙_ C))
    (hD : ∑ᶠ s, δ s * e s ≠ 0) : Finite (SimpleClass (DrinfeldCenter C)) := by
  classical
  cases nonempty_fintype (SimpleClass C)
  have hs := isSplittingFamily_simpleRep k (C := C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  have hD' : ∑ s, δ s * e s ≠ 0 := by rwa [← finsum_eq_sum_of_fintype]
  set r := fun s : SimpleClass C => s.rep
  have hex : ∀ X : SimpleClass (DrinfeldCenter C), ∃ (j l : SimpleClass C) (u : r j ⟶ X.rep.1)
      (q : X.rep.1 ⟶ r l) (p : r l ⟶ X.rep.1) (v : X.rep.1 ⟶ r j),
      u ≫ average r ψ δ (q ≫ p) ≫ v ≠ 0 := by
    intro X
    obtain ⟨n, idx, q, p, hqp⟩ := hs.exists_sum_eq_id X.rep.1
    by_contra hall
    simp only [not_exists, not_not] at hall
    have havg : ∀ a, average r ψ δ (q a ≫ p a) = 0 := fun a => by
      refine hs.eq_zero_of_forall_comp_eq_zero _ fun j v => ?_
      rw [← Category.id_comp (average r ψ δ (q a ≫ p a) ≫ v), ← hqp, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun b _ => by
        refine (Category.assoc _ _ _).trans ?_
        by_cases hbj : idx b = j
        · subst hbj
          erw [hall (idx b) (idx a) (p b) (q a) (p a) v]
          exact comp_zero
        · erw [hs.eq_zero (idx b) j hbj (p b ≫ average r ψ δ (q a ≫ p a) ≫ v)]
          exact comp_zero
    refine id_nonzero X.rep (hom_ext ?_)
    have hav := average_hom r ψ δ e he (𝟙 X.rep)
    have hlin : average r ψ δ (𝟙 X.rep.1) = ∑ a, average r ψ δ (q a ≫ p a) := by
      rw [← hqp]
      simp only [average, conjBraiding, Preadditive.comp_sum, Preadditive.sum_comp,
        whiskerLeft_sum, loopVia_sum, Finset.smul_sum]
      exact Finset.sum_comm
    change average r ψ δ (𝟙 X.rep.1) = _ • 𝟙 X.rep.1 at hav
    rw [hlin, Finset.sum_eq_zero fun a _ => havg a] at hav
    exact (smul_eq_zero.mp hav.symm).resolve_left hD'
  choose j l u q p v hne using hex
  let vec : SimpleClass (DrinfeldCenter C) → (∀ t : SimpleClass C × SimpleClass C × SimpleClass C,
      r t.1 ⊗ r t.2.1 ⟶ r t.2.1 ⊗ r t.2.2) := fun X t =>
    if h : j X = t.1 ∧ l X = t.2.2 then
      (eqToHom (congrArg r h.1.symm) ≫ u X) ▷ r t.2.1 ≫ (X.rep.2.β (r t.2.1)).hom ≫
        r t.2.1 ◁ (q X ≫ eqToHom (congrArg r h.2))
    else 0
  let P : ∀ Y : SimpleClass (DrinfeldCenter C),
    (∀ t : SimpleClass C × SimpleClass C × SimpleClass C,
      r t.1 ⊗ r t.2.1 ⟶ r t.2.1 ⊗ r t.2.2) →ₗ[k] (r (j Y) ⟶ r (j Y)) := fun Y =>
    { toFun := fun w => ∑ i, δ i • loopVia (ψ i) (w (j Y, i, l Y) ≫
          r i ◁ p Y ≫ (Y.rep.2.β (r i)).inv ≫ v Y ▷ r i)
      map_add' := fun a b => by
        simp [loopVia, Pi.add_apply, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c a => by
        simp [loopVia, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm c] }
  have hvec : ∀ X Y, ∀ (hj : j X = j Y) (hl : l X = l Y), P Y (vec X) =
      (eqToHom (congrArg r hj.symm) ≫ u X) ≫
        average r ψ δ ((q X ≫ eqToHom (congrArg r hl)) ≫ p Y) ≫ v Y := by
    intro X Y hj hl
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, average, Preadditive.comp_sum,
      Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← loopVia_naturality]
    simp only [vec]
    rw [dif_pos ⟨hj, hl⟩]
    simp [conjBraiding]
  have hzero : ∀ X Y, X ≠ Y → P Y (vec X) = 0 := by
    intro X Y hXY
    by_cases h : j X = j Y ∧ l X = l Y
    · rw [hvec X Y h.1 h.2]
      have : averageHom (X := X.rep) (Y := Y.rep) hs h1 hδ
          ((q X ≫ eqToHom (congrArg r h.2)) ≫ p Y) = 0 := by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hXY (SimpleClass.eq_of_iso (asIso (averageHom (X := X.rep) (Y := Y.rep) hs h1 hδ
          ((q X ≫ eqToHom (congrArg r h.2)) ≫ p Y))))
      have h0 : average r ψ δ ((q X ≫ eqToHom (congrArg r h.2)) ≫ p Y) = 0 := congrArg (·.f) this
      rw [h0]
      simp
    · simp [P, vec, dif_neg h, loopVia]
  have hli : LinearIndependent k vec := by
    rw [linearIndependent_iff']
    intro S g hg Y hY
    have := congrArg (P Y) hg
    rw [map_sum, map_zero, Finset.sum_eq_single Y (fun X _ hX => by rw [map_smul, hzero X Y hX,
      smul_zero]) (fun h => absurd hY h), map_smul, hvec Y Y rfl rfl] at this
    refine (smul_eq_zero.mp this).resolve_right ?_
    simpa using hne Y
  exact hli.finite

end DrinfeldCenter

end Canon
