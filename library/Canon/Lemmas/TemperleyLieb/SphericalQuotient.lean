import Canon.Lemmas.TemperleyLieb.EnvelopeNegligible
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TensorCat.KaroubiSpherical
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# The Temperley–Lieb category modulo its negligible morphisms

The Temperley–Lieb category over a field is an additive spherical category, and so is its
idempotent completion.  The negligible tensor ideal of the completion, in the sense of spherical
categories, consists of the morphisms that are negligible for the Markov trace.  When the
Chebyshev values at the loop value vanish for the first time at `s`, the objects given by the
Jones–Wenzl idempotents on fewer than `s` strands are a system of simple objects of the quotient,
and their dimensions are the Chebyshev values.

* `karoubiRightRigidCategory`, `karoubiPivotalCategory`: the duals and the pivotal structure of
  the idempotent completion;
* `TLCat.isAdditiveSpherical`, `karoubiIsAdditiveSpherical`: the Temperley–Lieb category and its
  idempotent completion are additive spherical categories;
* `mem_negligible_karoubi_iff`: the negligible tensor ideal;
* `negligibleQuotient_schur`, `dim_quotientFunctor_obj_jwKaroubi`: the objects given by the
  Jones–Wenzl idempotents.
-/

universe u

open CategoryTheory MonoidalCategory Polynomial

namespace TemperleyLiebB

section Ring

variable {k : Type u} [CommRing k] {δ : k}

/-- The left trace of an endomorphism of `n` points is its Markov trace, times the empty
diagram. -/
theorem leftTrace_eq_markovTrace_smul {n : ℕ} (x : TL k δ n) :
    PivotalCategoryB.leftTrace (x : TLCat.obj k δ n ⟶ TLCat.obj k δ n) =
      markovTrace k δ n x • 𝟙 (𝟙_ (TLCat k δ)) := by
  induction x using TL.induction_on with
  | zero => exact (PivotalCategoryB.leftTrace_zero _).trans (by rw [map_zero, zero_smul])
  | add x y hx hy =>
    exact (PivotalCategoryB.leftTrace_add _ _).trans (by rw [hx, hy, map_add, add_smul])
  | smul r x hx =>
    exact (PivotalCategoryB.leftTrace_smul r _).trans (by rw [hx, map_smul, smul_eq_mul, mul_smul])
  | basis a =>
    obtain ⟨e, he, hc⟩ := TLCat.exists_leftTrace_single (δ := δ) a
    have h := sum_colMatrix_diag (C := Bool) a.isPairing
    rw [Fintype.card_bool, ← hc] at h
    have hm := markovTrace_single (δ := δ) a (1 : k)
    rw [one_mul, Diagram.closureLoops, ← Nat.pow_right_injective le_rfl h] at hm
    rw [TL.basis_apply]
    exact he.trans (congrArg (· • 𝟙 (𝟙_ (TLCat k δ))) hm.symm)

/-- The idempotent completion of the Temperley–Lieb category is rigid: the dual of `(a, e)` is
`(a, e')`, where `e'` is the rotation of `e` by a half turn. -/
noncomputable instance karoubiRightRigidCategory :
    RightRigidCategory (Idempotents.Karoubi (TLCat k δ)) :=
  Idempotents.Karoubi.rightRigidCategory

/-- The idempotent completion of the Temperley–Lieb category is pivotal. -/
noncomputable instance karoubiPivotalCategory :
    PivotalCategoryB (Idempotents.Karoubi (TLCat k δ)) :=
  Idempotents.Karoubi.pivotalCategory

end Ring

variable {K : Type u} [Field K] {δ : K}

/-- The Temperley–Lieb category over a field is an additive spherical category: the endomorphisms
of the unit object are the multiples of the empty diagram. -/
instance TLCat.isAdditiveSpherical : IsAdditiveSpherical K (TLCat K δ) where
  algebraMap_bijective := by
    have h : ∀ a : K, (algebraMap K (End (𝟙_ (TLCat K δ))) a : Diagram 0 0 →₀ K) =
        Finsupp.single (Diagram.id 0) a := fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Finsupp.smul_single_one _ _
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · exact Finsupp.single_injective (Diagram.id 0) ((h a).symm.trans (hab.trans (h b)))
    · have hs : ∀ D : Diagram 0 0, Diagram.id 0 = D := fun D =>
        Subtype.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)
      let f' : Diagram 0 0 →₀ K := f
      exact ⟨f' (Diagram.id 0), (h _).trans (Finsupp.ext fun D => by
        rw [← hs D, Finsupp.single_eq_same])⟩
  finite_hom := fun a b : ℕ => (inferInstance : Module.Finite K (Diagram a b →₀ K))

/-- The idempotent completion of the Temperley–Lieb category over a field is an additive
spherical category. -/
instance karoubiIsAdditiveSpherical :
    IsAdditiveSpherical K (Idempotents.Karoubi (TLCat K δ)) :=
  Idempotents.Karoubi.isAdditiveSpherical K

/-- A morphism of the idempotent completion of the Temperley–Lieb category lies in the negligible
tensor ideal exactly when the underlying morphism is negligible for the Markov trace. -/
theorem mem_negligible_karoubi_iff {P Q : Idempotents.Karoubi (TLCat K δ)} (f : P ⟶ Q) :
    f ∈ (CategoryTheory.TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K δ))).hom P Q ↔
      IsNegligible K δ f.f := by
  rw [CategoryTheory.TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine (Idempotents.Karoubi.forall_leftTrace_comp_eq_zero_iff f).trans
    (forall_congr' fun y => ?_)
  have h1 : PivotalCategoryB.leftTrace (f.f ≫ y) =
      markovTrace K δ Q.X (y ≫ f.f) • 𝟙 (𝟙_ (TLCat K δ)) :=
    (PivotalCategoryB.leftTrace_comp_comm f.f y).trans (leftTrace_eq_markovTrace_smul (y ≫ f.f))
  rw [h1]
  exact smul_eq_zero_iff_left (IsAdditiveSpherical.id_tensorUnit_ne_zero K (TLCat K δ))

section Schur

open CategoryTheory.Semisimple

variable (K δ)

/-- **The Schur family of the quotient by the negligible morphisms.**  If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then in the quotient of
the idempotent completion of the Temperley–Lieb category by its negligible tensor ideal the
objects given by the Jones–Wenzl idempotents on fewer than `s` strands form a Hom-orthogonal
family of nonzero objects with scalar endomorphisms, and every object is a finite direct sum of
members of the family. -/
theorem negligibleQuotient_schur (s : ℕ) (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0)
    (hs : (Chebyshev.S K s).eval δ = 0) :
    let N := CategoryTheory.TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K δ))
    let S : Fin s → N.Quotient := fun i => N.quotientFunctor.obj (jwKaroubi K δ i)
    HomOrthogonal S ∧ (∀ i (g : S i ⟶ S i), ∃ a : K, g = a • 𝟙 (S i)) ∧ (∀ i, 𝟙 (S i) ≠ 0) ∧
      ∀ Y, Nonempty (Decomposition S Y) := by
  intro N S
  let Q := N.quotientFunctor
  have hQ : ∀ {P P' : Idempotents.Karoubi (TLCat K δ)} (f : P ⟶ P'),
      Q.map f = 0 ↔ IsNegligible K δ f.f := fun {P P'} f => by
    rw [← Q.map_zero, N.quotientFunctor_map_eq_iff, sub_zero]
    exact mem_negligible_karoubi_iff f
  have : Q.Full := ⟨fun {P P'} => N.quotientFunctor_map_surjective P P'⟩
  have hret : ∀ R : Idempotents.Karoubi (TLCat K δ),
      Q.map (Idempotents.Karoubi.decompId_i R) ≫ Q.map (Idempotents.Karoubi.decompId_p R) =
        𝟙 (Q.obj R) := fun R => by
    rw [← Functor.map_comp, ← Idempotents.Karoubi.decompId, CategoryTheory.Functor.map_id]
  let P : Fin s → Idempotents.Karoubi (TLCat K δ) := fun i =>
    ⟨TLCat.obj K δ i, jonesWenzl K δ i,
      jonesWenzl_mul_self fun l hl => (hΔ l (hl.trans i.2)).isUnit⟩
  have hS : S = fun i => Q.obj (P i) :=
    funext fun i => congrArg Q.obj (jwKaroubi_of_isUnit fun l hl => (hΔ l (hl.trans i.2)).isUnit)
  rw [hS]
  obtain ⟨o, hsc, hne, -, hdec⟩ := schur_of_negligible_kernel
    (Idempotents.toKaroubi (TLCat K δ) ⋙ Q) (fun c x => rfl) (fun x => hQ _)
    (fun Y => by
      obtain ⟨R, rfl⟩ := N.quotientFunctor_obj_surjective Y
      exact ⟨R.X, Q.map (Idempotents.Karoubi.decompId_i R),
        Q.map (Idempotents.Karoubi.decompId_p R), hret R⟩)
    s hΔ hs (fun j => jonesWenzl K δ j) (fun _ => rfl) (fun i => Q.obj (P i))
    (fun i => Q.map (Idempotents.Karoubi.decompId_i (P i)))
    (fun i => Q.map (Idempotents.Karoubi.decompId_p (P i)))
    (fun i => hret (P i)) (fun i => by
      rw [← Functor.map_comp, ← Idempotents.Karoubi.decomp_p]
      rfl)
  exact ⟨o, hsc, hne, hdec⟩

/-- The dimension of the object given by the Jones–Wenzl idempotent on `i` strands is the
Chebyshev value `Δ i`, when `Δ 0, …, Δ (i - 1)` are not zero. -/
theorem dim_quotientFunctor_obj_jwKaroubi {i : ℕ}
    (hΔ : ∀ l : ℕ, l < i → (Chebyshev.S K l).eval δ ≠ 0) :
    PivotalCategoryB.dim ((CategoryTheory.TensorIdeal.negligible K
        (Idempotents.Karoubi (TLCat K δ))).quotientFunctor.obj (jwKaroubi K δ i)) =
      (Chebyshev.S K i).eval δ • 𝟙 (𝟙_ _) := by
  have hu : ∀ l : ℕ, l < i → IsUnit ((Chebyshev.S K l).eval δ) := fun l hl => (hΔ l hl).isUnit
  have h1 : PivotalCategoryB.leftTrace (𝟙 (jwKaroubi K δ i)) =
      (Chebyshev.S K i).eval δ • 𝟙 (𝟙_ (Idempotents.Karoubi (TLCat K δ))) := by
    rw [jwKaroubi_of_isUnit hu, ← markovTrace_jonesWenzl i hu]
    exact Idempotents.Karoubi.Hom.ext ((Idempotents.Karoubi.leftTrace_f _).trans
      (leftTrace_eq_markovTrace_smul (jonesWenzl K δ i)))
  have h2 := CategoryTheory.TensorIdeal.quotientFunctor_map_leftTrace
    (CategoryTheory.TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K δ)))
    (𝟙 (jwKaroubi K δ i))
  rw [h1, Functor.map_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h2
  exact h2.symm

end Schur

end TemperleyLiebB
