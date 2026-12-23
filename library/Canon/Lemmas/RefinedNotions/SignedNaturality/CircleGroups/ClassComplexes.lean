/-
Complexes with a basis in classes, and their homology as groups with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.SignedGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.MarkedHomology
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Complexes with classes

The generators of a Floer complex are divided into the `Spin^c` structures, which the differential
respects.  So a change of signs that is constant on each structure acts on the homology.  With these
involutions the homology over the integers is a group with signs.  Maps of complexes that respect
the structures are morphisms, and such maps that agree on cycles up to a sign and boundaries are one
morphism.

## Main definitions

* `RefinedNotions.SignedNaturality.ClassComplex`: free abelian groups with a differential and a basis
  in classes.
* `RefinedNotions.SignedNaturality.ClassComplex.group`: the homology, a group with signs.
* `RefinedNotions.SignedNaturality.ClassComplex.IsMap`: maps of complexes that respect the classes.
* `RefinedNotions.SignedNaturality.ClassComplex.hom`: the morphism of such a map.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.hom_eq_of_sub_mem_range`: equal morphisms.
* `RefinedNotions.SignedNaturality.ClassComplex.mono_hom`: monomorphisms.
* `RefinedNotions.SignedNaturality.ClassComplex.isIso_hom`: isomorphisms.
-/

open CategoryTheory Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

section Signs

variable {V : Type*} {ε : V → ℤˣ}

/-- The change of the signs of the basis vectors by `ε`. -/
def signChange (ε : V → ℤˣ) : (V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) :=
  linearCombination ℤ fun x => single x (ε x : ℤ)

/-- The coordinates after a change of signs. -/
theorem signChange_apply (s : V →₀ ℤ) (x : V) : signChange ε s x = ε x * s x := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, add_apply, add_apply, hs, ht, mul_add]
  | single y r =>
    rw [signChange, linearCombination_single, smul_single, smul_eq_mul, single_apply, single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

/-- Two changes by the same signs. -/
theorem signChange_signChange (s : V →₀ ℤ) : signChange ε (signChange ε s) = s :=
  Finsupp.ext fun x => by
    rw [signChange_apply, signChange_apply, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]

/-- A linear map that takes the signs `ε` to the signs `ε'`. -/
theorem signChange_comm {V' : Type*} {ε' : V' → ℤˣ} {f : (V →₀ ℤ) →ₗ[ℤ] (V' →₀ ℤ)}
    (h : ∀ x v, f (single x 1) v ≠ 0 → ε' v = ε x) (s : V →₀ ℤ) :
    signChange ε' (f s) = f (signChange ε s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single x r =>
    have e : ∀ r : ℤ, f (single x r) = r • f (single x 1) := fun r => by
      rw [← map_smul, smul_single, smul_eq_mul, mul_one]
    refine Finsupp.ext fun v => ?_
    rw [signChange_apply, signChange, linearCombination_single, smul_single, e, e (r • _),
      Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases hv : f (single x 1) v = 0
    · simp [hv]
    · rw [h x v hv]
      simp only [smul_eq_mul]
      ring

end Signs

/-- A *class complex*: a free abelian group with an endomorphism and with a basis in classes that
the endomorphism respects. -/
structure ClassComplex where
  /-- The basis. -/
  basis : Type
  /-- The classes. -/
  classes : Setoid basis
  /-- The differential. -/
  differential : (basis →₀ ℤ) →ₗ[ℤ] (basis →₀ ℤ)
  rel_of_ne {x y : basis} : differential (single x 1) y ≠ 0 → classes x y

namespace ClassComplex

variable (C C' C'' : ClassComplex)

/-- Signs that are constant on the classes. -/
def IsClassSign (ε : C.basis → ℤˣ) : Prop :=
  ∀ x y, C.classes x y → ε x = ε y

variable {C C' C''}

/-- Changes of signs that are constant on the classes commute with the differential. -/
theorem IsClassSign.differential_signChange {ε : C.basis → ℤˣ} (h : C.IsClassSign ε)
    (s : C.basis →₀ ℤ) : C.differential (signChange ε s) = signChange ε (C.differential s) :=
  (signChange_comm (fun x y hxy => (h x y (C.rel_of_ne hxy)).symm) s).symm

/-- They are marked maps. -/
theorem IsClassSign.isMarkedMap {ε : C.basis → ℤˣ} (h : C.IsClassSign ε) :
    IsMarkedMap C.differential ⊤ C.differential ⊤ (signChange ε) where
  mem _ _ := trivial
  map_eq_zero _ hs := by rw [h.differential_signChange, hs, map_zero]
  mem_range := by
    rintro _ - - ⟨t, rfl⟩
    exact ⟨_, h.differential_signChange t⟩

variable (C) in
/-- The homology. -/
abbrev Homology : Type :=
  MarkedHomology C.differential ⊤

/-- The class of a cycle. -/
def cycleClass (s : C.basis →₀ ℤ) (hs : C.differential s = 0) : C.Homology :=
  Submodule.mkQ _ ⟨s, trivial, hs⟩

/-- Every class is that of a cycle. -/
theorem exists_cycleClass (x : C.Homology) : ∃ s hs, cycleClass s hs = x := by
  obtain ⟨⟨s, -, hs⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨s, hs, rfl⟩

/-- **Equal classes**: the cycles differ by a boundary. -/
theorem cycleClass_eq_iff {s t : C.basis →₀ ℤ} {hs ht} :
    cycleClass (C := C) s hs = cycleClass t ht ↔ s - t ∈ LinearMap.range C.differential :=
  Submodule.Quotient.eq ((LinearMap.range C.differential).submoduleOf _)

/-- The image of a class. -/
theorem map_cycleClass {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)}
    (h : IsMarkedMap C.differential ⊤ C'.differential ⊤ f) (s : C.basis →₀ ℤ)
    (hs : C.differential s = 0) :
    h.map (cycleClass s hs) = cycleClass (f s) (h.map_eq_zero trivial hs) :=
  rfl

/-- Classes of equal cycles. -/
theorem cycleClass_congr {s t : C.basis →₀ ℤ} (h : s = t) {hs ht} :
    cycleClass (C := C) s hs = cycleClass t ht := by
  subst h
  rfl

variable (C) in
/-- The involutions of the homology by signs that are constant on the classes. -/
def signs : Submonoid (AddMonoid.End C.Homology) where
  carrier := {δ | ∃ (ε : C.basis → ℤˣ) (h : C.IsClassSign ε), ∀ x, δ x = h.isMarkedMap.map x}
  one_mem' := ⟨1, fun _ _ _ => rfl, fun x => by
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
    have e : s = signChange 1 s := Finsupp.ext fun x => by simp [signChange_apply]
    exact congrArg (Submodule.mkQ _) (Subtype.ext e)⟩
  mul_mem' := by
    rintro δ δ' ⟨ε, h, hδ⟩ ⟨ε', h', hδ'⟩
    refine ⟨ε * ε', fun x y hxy => congrArg₂ (· * ·) (h x y hxy) (h' x y hxy), fun x => ?_⟩
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
    refine ((hδ _).trans (congrArg _ (hδ' _))).trans ?_
    rw [map_cycleClass, map_cycleClass, map_cycleClass]
    exact cycleClass_congr (Finsupp.ext fun x => by simp [signChange_apply, mul_assoc])

variable (C) in
/-- **The homology of a class complex**, a group with signs. -/
def group : SignedGroup.{0} where
  carrier := C.Homology
  signs := C.signs
  apply_apply := by
    rintro δ ⟨ε, h, hδ⟩ x
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
    rw [hδ, hδ, map_cycleClass, map_cycleClass]
    exact cycleClass_congr (signChange_signChange s)

variable (C C') in
/-- A *map of class complexes*: it takes cycles to cycles and boundaries to boundaries, and what it
makes of one class lies in one class. -/
structure IsMap (f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)) : Prop
    extends IsMarkedMap C.differential ⊤ C'.differential ⊤ f where
  classes {x x' : C.basis} {v v' : C'.basis} : C.classes x x' → f (single x 1) v ≠ 0 →
    f (single x' 1) v' ≠ 0 → C'.classes v v'

section Map

variable {f g : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)}

/-- Signs that are constant on the classes come from such signs. -/
theorem IsClassSign.exists_sign {r : C.basis → C'.basis → Prop}
    (hr : ∀ {x x' v v'}, C.classes x x' → r x v → r x' v' → C'.classes v v')
    {ε' : C'.basis → ℤˣ} (h : C'.IsClassSign ε') :
    ∃ ε, C.IsClassSign ε ∧ ∀ x v, r x v → ε' v = ε x := by
  classical
  let A : C.basis → Set C'.basis := fun x => {v | ∃ x', C.classes x x' ∧ r x' v}
  refine ⟨fun x => if hx : (A x).Nonempty then ε' hx.some else 1, fun x y hxy => ?_,
    fun x v hv => ?_⟩
  · have e : A x = A y := Set.ext fun v => ⟨fun ⟨x', hx', hv⟩ => ⟨x', C.classes.trans
      (C.classes.symm hxy) hx', hv⟩, fun ⟨x', hx', hv⟩ => ⟨x', C.classes.trans hxy hx', hv⟩⟩
    simp only [e]
  · have hx : (A x).Nonempty := ⟨v, x, C.classes.refl x, hv⟩
    obtain ⟨x', hx', hv'⟩ := hx.some_mem
    simp only [dif_pos hx]
    exact h _ _ (hr hx' hv hv')

/-- Maps of class complexes carry signs to signs. -/
theorem IsMap.isSigned (h : C.IsMap C' f) :
    SignedGroup.IsSigned C.group C'.group h.toIsMarkedMap.map.toAddMonoidHom := by
  rintro δ ⟨ε', h', hδ⟩
  obtain ⟨ε, hε, hf⟩ := h'.exists_sign (r := fun x v => f (single x 1) v ≠ 0) h.classes
  refine ⟨hε.isMarkedMap.map.toAddMonoidHom, ⟨ε, hε, fun _ => rfl⟩, fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  exact (hδ _).trans (congrArg (Submodule.mkQ _) (Subtype.ext (signChange_comm hf s)))

variable (f) in
/-- **The morphism of a map** of class complexes. -/
def hom (h : C.IsMap C' f) : C.group ⟶ C'.group :=
  SignedGroup.homMk h.toIsMarkedMap.map.toAddMonoidHom h.isSigned

/-- Equal maps have one morphism. -/
theorem hom_congr (e : f = g) {hf : C.IsMap C' f} {hg : C.IsMap C' g} : hom f hf = hom g hg := by
  subst e
  rfl

/-- **Equal morphisms**: the maps agree on cycles up to boundaries and signs that are constant on
the classes. -/
theorem hom_eq_of_signChange {hf : C.IsMap C' f} {hg : C.IsMap C' g} {ε : C.basis → ℤˣ}
    (hε : C.IsClassSign ε) (h : ∀ s, C.differential s = 0 →
      g s - f (signChange ε s) ∈ LinearMap.range C'.differential) : hom f hf = hom g hg := by
  refine SignedGroup.homMk_eq_iff.2 ⟨hε.isMarkedMap.map.toAddMonoidHom, ⟨ε, hε, fun _ => rfl⟩,
    fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  exact (Submodule.Quotient.eq ((LinearMap.range C'.differential).submoduleOf _)).2 (h s hs)

/-- **Maps that agree on cycles** up to one sign and boundaries are one morphism. -/
theorem hom_eq_of_sub_mem_range {hf : C.IsMap C' f} {hg : C.IsMap C' g} (μ : ℤˣ)
    (h : ∀ s, C.differential s = 0 → g s - μ • f s ∈ LinearMap.range C'.differential) :
    hom f hf = hom g hg := by
  refine hom_eq_of_signChange (ε := fun _ => μ) (fun _ _ _ => rfl) fun s hs => ?_
  have e : signChange (fun _ => μ) s = (μ : ℤ) • s := Finsupp.ext fun x => signChange_apply s x
  rw [e, map_smul]
  exact h s hs

end Map

section Composite

variable {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} {g : (C'.basis →₀ ℤ) →ₗ[ℤ] (C''.basis →₀ ℤ)}

/-- **Composites** of maps of class complexes. -/
theorem IsMap.comp (hg : C'.IsMap C'' g) (hf : C.IsMap C' f) : C.IsMap C'' (g ∘ₗ f) where
  mem _ _ := trivial
  map_eq_zero hs hs0 := hg.map_eq_zero trivial (hf.map_eq_zero hs hs0)
  mem_range hs hs0 h := hg.mem_range trivial (hf.map_eq_zero hs hs0) (hf.mem_range hs hs0 h)
  classes {x x' w w'} hx hw hw' := by
    have key : ∀ {x w}, (g ∘ₗ f) (single x 1) w ≠ 0 →
        ∃ v, f (single x 1) v ≠ 0 ∧ g (single v 1) w ≠ 0 := fun {x w} h => by
      rw [LinearMap.comp_apply, ← sum_single (f (single x 1)), map_finsuppSum] at h
      rw [Finsupp.sum_apply] at h
      obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      refine ⟨v, mem_support_iff.1 hv, fun h0 => hne ?_⟩
      have e : single v (f (single x 1) v) = f (single x 1) v • single v (1 : ℤ) := by
        rw [smul_single, smul_eq_mul, mul_one]
      simp only
      rw [e, map_smul, Finsupp.smul_apply, h0, smul_zero]
    obtain ⟨v, hv, hvw⟩ := key hw
    obtain ⟨v', hv', hvw'⟩ := key hw'
    exact hg.classes (hf.classes hx hv hv') hvw hvw'

/-- The morphism of a composite. -/
theorem hom_comp (hf : C.IsMap C' f) (hg : C'.IsMap C'' g) :
    hom f hf ≫ hom g hg = hom (g ∘ₗ f) (hg.comp hf) := by
  refine SignedGroup.homMk_eq_iff.2 ⟨1, C.signs.one_mem, fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  rfl

/-- Maps that are injective on the classes of cycles. -/
theorem injective_map (hf : C.IsMap C' f)
    (h : ∀ s, C.differential s = 0 → f s ∈ LinearMap.range C'.differential →
      s ∈ LinearMap.range C.differential) : Function.Injective hf.toIsMarkedMap.map := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range C.differential).submoduleOf _)).2
    (h s hs ((Submodule.Quotient.mk_eq_zero
      ((LinearMap.range C'.differential).submoduleOf _)).1 hx))

/-- **Monomorphisms**: the map is injective on the classes of cycles. -/
theorem mono_hom (hf : C.IsMap C' f)
    (h : ∀ s, C.differential s = 0 → f s ∈ LinearMap.range C'.differential →
      s ∈ LinearMap.range C.differential) : Mono (hom f hf) :=
  SignedGroup.mono_homMk (injective_map hf h)

/-- **Isomorphisms**: the map is bijective on the classes of cycles, and what it takes to one class
lies in one class. -/
theorem isIso_hom (hf : C.IsMap C' f)
    (hinj : ∀ s, C.differential s = 0 → f s ∈ LinearMap.range C'.differential →
      s ∈ LinearMap.range C.differential)
    (hsurj : ∀ t, C'.differential t = 0 →
      ∃ s, C.differential s = 0 ∧ t - f s ∈ LinearMap.range C'.differential)
    (h : ∀ {x x' v v'}, C'.classes v v' → f (single x 1) v ≠ 0 → f (single x' 1) v' ≠ 0 →
      C.classes x x') : IsIso (hom f hf) := by
  let F : C.Homology →ₗ[ℤ] C'.Homology := hf.toIsMarkedMap.map
  have hF : Function.Bijective F := by
    refine ⟨injective_map hf hinj, fun y => ?_⟩
    obtain ⟨t, ht, rfl⟩ := exists_cycleClass y
    obtain ⟨s, hs, hst⟩ := hsurj t ht
    exact ⟨cycleClass s hs,
      ((Submodule.Quotient.eq ((LinearMap.range C'.differential).submoduleOf _)).2 hst).symm⟩
  let e : C.group.carrier ≃+ C'.group.carrier := AddEquiv.ofBijective F.toAddMonoidHom hF
  refine (SignedGroup.isoMk e hf.isSigned ?_).isIso_hom
  rintro δ ⟨ε, hε, hδ⟩
  obtain ⟨ε', hε', h'⟩ := hε.exists_sign (r := fun v x => f (single x 1) v ≠ 0) h
  have key : ∀ x, e (δ x) = hε'.isMarkedMap.map (e x) := fun x => by
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
    exact (congrArg e (hδ _)).trans (congrArg (Submodule.mkQ _) (Subtype.ext
      (signChange_comm (fun x v hv => (h' v x hv).symm) s).symm))
  exact ⟨hε'.isMarkedMap.map.toAddMonoidHom, ⟨ε', hε', fun _ => rfl⟩, fun y => e.injective
    ((key _).trans ((congrArg hε'.isMarkedMap.map (e.apply_symm_apply y)).trans
      (e.apply_symm_apply _).symm))⟩

/-- **Bijective maps** that commute with the differentials up to a sign are isomorphisms, if what
they take to one class lies in one class. -/
theorem isIso_hom_of_bijective (hf : C.IsMap C' f) (hb : Function.Bijective f) {u : ℤˣ}
    (hd : ∀ s, C'.differential (f s) = u • f (C.differential s))
    (h : ∀ {x x' v v'}, C'.classes v v' → f (single x 1) v ≠ 0 → f (single x' 1) v' ≠ 0 →
      C.classes x x') : IsIso (hom f hf) := by
  refine isIso_hom hf (fun s _ => ?_) (fun t ht => ?_) h
  · rintro ⟨t, ht⟩
    obtain ⟨t, rfl⟩ := hb.2 t
    exact ⟨u • t, hb.1 (by rw [← ht, hd, Units.smul_def, map_smul, map_smul, Units.smul_def])⟩
  · obtain ⟨s, rfl⟩ := hb.2 t
    refine ⟨s, hb.1 ?_, by simp⟩
    rw [map_zero, ← one_smul ℤˣ (f _), ← Int.units_mul_self u, mul_smul, ← hd, ht, smul_zero]

end Composite

/-- The identity. -/
theorem isMap_id : C.IsMap C LinearMap.id where
  mem _ _ := trivial
  map_eq_zero _ hs := hs
  mem_range _ _ hs := hs
  classes {x x' v v'} h hv hv' := by
    classical
    rw [LinearMap.id_apply, single_apply] at hv hv'
    obtain rfl := (ite_ne_right_iff.1 hv).1
    obtain rfl := (ite_ne_right_iff.1 hv').1
    exact h

/-- The morphism of the identity. -/
theorem hom_id (h : C.IsMap C LinearMap.id) : hom LinearMap.id h = 𝟙 C.group := by
  refine SignedGroup.homMk_eq_iff.2 ⟨1, C.signs.one_mem, fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  rfl

end ClassComplex

end RefinedNotions.SignedNaturality
