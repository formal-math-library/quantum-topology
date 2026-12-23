import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Coefficient
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.Congruence.Defs

/-!
# The functional on the enveloping algebra

A product of generators is read as a word of labels along the interval, the left factor last, and
this respects the commutation relations.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C β : Type*} [Fintype β] {d : ℕ}

/-- The product of the generators named by a list. -/
def freeWord (A : Type*) [CommRing A] (l : List β) : FreeAlgebra A β :=
  (l.map (FreeAlgebra.ι A)).prod

variable {A : Type*} [CommRing A]

omit [Fintype β] in
/-- In the basis of words the product of the generators of a list is that word. -/
theorem repr_freeWord (l : List β) :
    (FreeAlgebra.basisFreeMonoid A β).repr (freeWord A l) =
      Finsupp.single (FreeMonoid.ofList l) 1 := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeWord A l) =
      MonoidAlgebra.single (FreeMonoid.ofList l) (1 : A) := by
    induction l with
    | nil => simp [freeWord, MonoidAlgebra.one_def]
    | cons a l ih =>
      rw [freeWord, List.map_cons, List.prod_cons, map_mul, ← freeWord, ih,
        show FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι A a) =
          MonoidAlgebra.single (FreeMonoid.of a) (1 : A) by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid],
        MonoidAlgebra.single_mul_single, mul_one]
      rfl
  simp [FreeAlgebra.basisFreeMonoid, h]

omit [Fintype β] in
/-- Words of generators span the free algebra. -/
theorem span_freeWord : Submodule.span A (Set.range (freeWord A (β := β))) = ⊤ := by
  refine top_le_iff.1 ((FreeAlgebra.basisFreeMonoid A β).span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨w, rfl⟩
  refine ⟨FreeMonoid.toList w, (FreeAlgebra.basisFreeMonoid A β).repr.injective ?_⟩
  rw [repr_freeWord, Module.Basis.repr_self, FreeMonoid.ofList_toList]

omit [Fintype β] in
/-- Scalars distribute over sums in the free algebra. -/
theorem smul_add_free (p : A) (x y : FreeAlgebra A β) : p • (x + y) = p • x + p • y :=
  smul_add p x y

omit [Fintype β] in
/-- Scalars distribute over finite sums in the free algebra. -/
theorem smul_sum_free {ι : Type*} (s : Finset ι) (p : A) (x : ι → FreeAlgebra A β) :
    p • ∑ i ∈ s, x i = ∑ i ∈ s, p • x i :=
  Finset.smul_sum

omit [Fintype β] in
/-- Scalars act one after another in the free algebra. -/
theorem smul_smul_free (p q : A) (x : FreeAlgebra A β) : p • q • x = (p * q) • x :=
  smul_smul p q x

omit [Fintype β] in
/-- A scalar leaves the left factor. -/
theorem mul_smul_free (p : A) (x y : FreeAlgebra A β) : x * p • y = p • (x * y) :=
  mul_smul_comm p x y

omit [Fintype β] in
/-- A scalar leaves the right factor. -/
theorem smul_mul_free (p : A) (x y : FreeAlgebra A β) : p • x * y = p • (x * y) :=
  smul_mul_assoc p x y

variable (R C) in
/-- The functional on the free algebra: a product of generators is the word of its labels read
from the right. -/
def freeFunctional (d : ℕ) :
    FreeAlgebra (Coeff R C β) β →ₗ[R] StarredSpace R Skeleton.interval C :=
  (Finsupp.lsum R fun w : FreeMonoid β =>
      coeffFunctional R d fun _ : Skeleton.interval.Component => w.toList.reverse) ∘ₗ
    (FreeAlgebra.basisFreeMonoid (Coeff R C β) β).repr.toLinearMap.restrictScalars R

/-- The value on a multiple of a product of generators. -/
theorem freeFunctional_smul_freeWord (p : Coeff R C β) (l : List β) :
    freeFunctional R C d (p • freeWord _ l) =
      coeffFunctional R d (fun _ : Skeleton.interval.Component => l.reverse) p := by
  simp [freeFunctional, repr_freeWord]

/-- The functional does not see one use of the commutation relation. -/
theorem freeFunctional_comm (hN : 3 * d < Fintype.card β) (a b : β) (p : Coeff R C β)
    (l₁ l₂ : List β) :
    freeFunctional R C d (p • (freeWord _ l₁ * (FreeAlgebra.ι _ a * FreeAlgebra.ι _ b) *
        freeWord _ l₂)) =
      freeFunctional R C d (p • (freeWord _ l₁ * (FreeAlgebra.ι _ b * FreeAlgebra.ι _ a +
        ∑ c, (constants R C β).f a b c • FreeAlgebra.ι _ c) * freeWord _ l₂)) := by
  classical
  have hw : ∀ l : List β, freeWord (Coeff R C β) l₁ * freeWord _ l * freeWord _ l₂ =
      freeWord _ (l₁ ++ l ++ l₂) := fun l => by simp [freeWord, mul_assoc]
  have h1 : ∀ c : β, FreeAlgebra.ι (Coeff R C β) c = freeWord _ [c] := fun c => by simp [freeWord]
  have h2 : ∀ c e : β, FreeAlgebra.ι (Coeff R C β) c * FreeAlgebra.ι _ e = freeWord _ [c, e] :=
    fun c e => by simp [freeWord]
  simp only [h2, hw, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_free,
    smul_mul_free, smul_add_free, smul_sum_free, smul_smul_free, map_add, map_sum]
  simp only [h1, hw, freeFunctional_smul_freeWord]
  have hu : ∀ r : List β, (fun _ : Skeleton.interval.Component => r) =
      Function.update (fun _ : Skeleton.interval.Component => ([] : List β)) (.inr 0) r :=
    fun r => funext fun c => by
      rcases c with c | c
      · exact c.elim0
      · simp [Subsingleton.elim c 0]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, mul_comm p]
  have h := sum_coeffFunctional_mul_f (R := R) (C := C) hN (Y := Skeleton.interval) (.inr 0)
    (fun _ => []) l₂.reverse l₁.reverse b a p
  simp only [← hu, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  rw [h]
  abel

/-- The congruence of elements that the functional cannot tell apart in any context. -/
def contextCon (R : Type*) [CommRing R] [Algebra ℚ R] (C β : Type*) [Fintype β] (d : ℕ) :
    RingCon (FreeAlgebra (Coeff R C β) β) where
  r x y := ∀ u v, freeFunctional R C d (u * x * v) = freeFunctional R C d (u * y * v)
  iseqv := ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
  add' h h' u v := by simp only [mul_add, add_mul, map_add, h u v, h' u v]
  mul' {w x y z} h h' u v := by
    rw [← mul_assoc u, mul_assoc (u * w), h u (y * v), ← mul_assoc, h' (u * x) v,
      ← mul_assoc u x z]

/-- Related elements of the free algebra are congruent. -/
theorem contextCon_of_envRel (hN : 3 * d < Fintype.card β) {x y : FreeAlgebra (Coeff R C β) β}
    (h : (constants R C β).EnvRel x y) : contextCon R C β d x y := by
  obtain ⟨a, b⟩ := h
  intro u v
  have hu : u ∈ Submodule.span (Coeff R C β) (Set.range (freeWord (Coeff R C β) (β := β))) :=
    span_freeWord (A := Coeff R C β) (β := β) ▸ trivial
  have hv : v ∈ Submodule.span (Coeff R C β) (Set.range (freeWord (Coeff R C β) (β := β))) :=
    span_freeWord (A := Coeff R C β) (β := β) ▸ trivial
  suffices h : ∀ p : Coeff R C β, freeFunctional R C d
      (p • (u * (FreeAlgebra.ι _ a * FreeAlgebra.ι _ b) * v)) = freeFunctional R C d
      (p • (u * (FreeAlgebra.ι _ b * FreeAlgebra.ι _ a +
        ∑ c, (constants R C β).f a b c • FreeAlgebra.ι _ c) * v)) by
    simpa only [show ∀ x : FreeAlgebra (Coeff R C β) β, (1 : Coeff R C β) • x = x from
      fun x => one_smul (Coeff R C β) x] using h 1
  induction hu using Submodule.span_induction generalizing v with
  | zero => simp
  | add s t _ _ hs ht => intro p; simp only [add_mul, smul_add_free, map_add, hs v hv p, ht v hv p]
  | smul q s _ hs => intro p; simp only [smul_mul_free, smul_smul_free, hs v hv]
  | mem u hu =>
    obtain ⟨l₁, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | zero => simp
    | add s t _ _ hs ht => intro p; simp only [mul_add, smul_add_free, map_add, hs p, ht p]
    | smul q s _ hs => intro p; simp only [mul_smul_free, smul_smul_free, hs]
    | mem v hv =>
      obtain ⟨l₂, rfl⟩ := hv
      exact fun p => freeFunctional_comm hN a b p l₁ l₂

/-- Elements with the same image in the enveloping algebra have the same value. -/
theorem freeFunctional_congr (hN : 3 * d < Fintype.card β) {x y : FreeAlgebra (Coeff R C β) β}
    (h : RingQuot.mkAlgHom (Coeff R C β) (constants R C β).EnvRel x =
      RingQuot.mkAlgHom (Coeff R C β) (constants R C β).EnvRel y) :
    freeFunctional R C d x = freeFunctional R C d y := by
  let c := contextCon R C β d
  have hw : ∀ ⦃x y⦄, (constants R C β).EnvRel x y → c.mk' x = c.mk' y :=
    fun x y hxy => (RingCon.eq c).2 (contextCon_of_envRel hN hxy)
  have := congrArg (RingQuot.lift ⟨c.mk', hw⟩) h
  simp only [← AlgHom.coe_toRingHom, RingQuot.mkAlgHom_coe, RingQuot.lift_mkRingHom_apply] at this
  simpa using (RingCon.eq c).1 this 1 1

variable (R C β) in
/-- The functional on the enveloping algebra of the universal structure constants. -/
def intervalFunctional (d : ℕ) (hN : 3 * d < Fintype.card β) :
    (constants R C β).Env →ₗ[R] StarredSpace R Skeleton.interval C where
  toFun x := freeFunctional R C d
    (RingQuot.mkAlgHom_surjective (Coeff R C β) (constants R C β).EnvRel x).choose
  map_add' x y := by
    rw [← map_add]
    refine freeFunctional_congr hN ?_
    rw [map_add]
    simp only [(RingQuot.mkAlgHom_surjective (Coeff R C β) (constants R C β).EnvRel _).choose_spec]
  map_smul' r x := by
    rw [RingHom.id_apply, ← map_smul]
    refine freeFunctional_congr hN ?_
    rw [AlgHom.map_smul_of_tower]
    simp only [(RingQuot.mkAlgHom_surjective (Coeff R C β) (constants R C β).EnvRel _).choose_spec]

/-- The value on the image of an element of the free algebra. -/
theorem intervalFunctional_mk (hN : 3 * d < Fintype.card β) (x : FreeAlgebra (Coeff R C β) β) :
    intervalFunctional R C β d hN
      (RingQuot.mkAlgHom (Coeff R C β) (constants R C β).EnvRel x) = freeFunctional R C d x :=
  freeFunctional_congr hN
    (RingQuot.mkAlgHom_surjective (Coeff R C β) (constants R C β).EnvRel _).choose_spec

/-- The value on a multiple of a product of generators. -/
theorem intervalFunctional_smul_prod (hN : 3 * d < Fintype.card β) (p : Coeff R C β) (l : List β) :
    intervalFunctional R C β d hN (p • (l.map (constants R C β).gen).prod) =
      coeffFunctional R d (fun _ : Skeleton.interval.Component => l.reverse) p := by
  rw [show p • (l.map (constants R C β).gen).prod =
    RingQuot.mkAlgHom (Coeff R C β) (constants R C β).EnvRel (p • freeWord (Coeff R C β) l) by
      simp only [map_smul, freeWord, map_list_prod, List.map_map]; rfl,
    intervalFunctional_mk, freeFunctional_smul_freeWord]

end Canon.FiniteType.UniversalWeight
