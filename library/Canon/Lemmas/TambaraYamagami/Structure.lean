/-
Structure of the graded fusion categories of Tambara–Yamagami type: the simple objects of the
trivial component form a group, and together with the simple object of the other component
they realise the Tambara–Yamagami fusion rules.
-/
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.TambaraYamagami.FSymbol
import Canon.TensorCat.Graded
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Graded fusion categories of Tambara–Yamagami type

Let `C` be a fusion category over an algebraically closed field `k` with a grading `γ` by a group
with two elements `1` and `g`. Suppose that `I : A → C` lists the simple objects of degree `1`
up to isomorphism, each once, that they are invertible, and that `M` is, up to isomorphism, the
only simple object of degree `g` (`TambaraYamagami.IsLabelling`). Then

* `IsLabelling.exists_group`: there is a group structure on `A` with `I a ⊗ I b ≅ I (a * b)` and
  `𝟙_ C ≅ I 1`;
* `IsLabelling.finrank_obj`: the dimensions of the spaces of morphisms from a simple object to
  a tensor product of two simple objects are given by the Tambara–Yamagami fusion rules;
* `IsLabelling.exists_group_realization`: the objects `I a` and `M` underlie a unital
  realisation of the Tambara–Yamagami fusion rules that generates `C`.
-/

namespace TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {G : Type*} [Group G] {A : Type*}

/-- The family `I` lists the simple objects of degree `1` of the grading `γ` by the group
`{1, g}` up to isomorphism, each once, these objects are invertible, and `M` is up to isomorphism
the only simple object of degree `g`. -/
structure IsLabelling (γ : Grading G C) (g : G) (I : A → C) (M : C) : Prop where
  ne_one : g ≠ 1
  eq_one_or : ∀ x : G, x = 1 ∨ x = g
  simple : ∀ a, Simple (I a)
  mem : ∀ a, γ.component 1 (I a)
  invertible : ∀ a, IsInvertible (I a)
  injective : ∀ a b, Nonempty (I a ≅ I b) → a = b
  surjective : ∀ X : C, Simple X → γ.component 1 X → ∃ a, Nonempty (X ≅ I a)
  simple_M : Simple M
  mem_M : γ.component g M
  unique_M : ∀ X : C, Simple X → γ.component g X → Nonempty (X ≅ M)

/-- The object carrying a Tambara–Yamagami label: `I a` for `some a`, and `M` for `none`. -/
def obj (I : A → C) (M : C) : Option A → C
  | some a => I a
  | none => M

namespace IsLabelling

variable {γ : Grading G C} {g : G} {I : A → C} {M : C} (h : IsLabelling γ g I M)

include h

omit [IsAlgClosed k] [Linear k C] in
/-- The objects carrying the labels are simple. -/
theorem simple_obj (s : Option A) : Simple (obj I M s) := by
  rcases s with _ | a
  · exact h.simple_M
  · exact h.simple a

omit [IsAlgClosed k] [Linear k C] in
/-- Objects carrying different labels are not isomorphic. -/
theorem obj_injective (s t : Option A) (e : Nonempty (obj I M s ≅ obj I M t)) : s = t := by
  obtain ⟨e⟩ := e
  have key : ∀ a, (I a ≅ M) → False := fun a e' =>
    h.ne_one (γ.eq_of_mem_of_mem (have := h.simple_M; Simple.not_isZero M) h.mem_M
      (γ.of_iso e' (h.mem a)))
  rcases s with _ | a <;> rcases t with _ | b
  · rfl
  · exact (key b e.symm).elim
  · exact (key a e).elim
  · exact congrArg some (h.injective a b ⟨e⟩)

variable [IsFusion k C]

omit [IsAlgClosed k] in
include k in
/-- Every simple object is isomorphic to the object carrying some label. -/
theorem exists_iso_obj (Z : C) (hZ : Simple Z) : ∃ s, Nonempty (Z ≅ obj I M s) := by
  obtain ⟨x, hx⟩ : ∃ x, γ.component x Z := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact γ.exists_component_of_simple Z
  rcases h.eq_one_or x with rfl | rfl
  · obtain ⟨a, ha⟩ := h.surjective Z hZ hx
    exact ⟨some a, ha⟩
  · exact ⟨none, h.unique_M Z hZ hx⟩

include k in
/-- The tensor product of two simple objects of degree `1` is a simple object of degree `1`. -/
theorem exists_mul (a b : A) : ∃ c, Nonempty (I a ⊗ I b ≅ I c) := by
  have := h.simple b
  have hs : Simple (I a ⊗ I b) := (h.invertible a).simple_tensor_left k (I b)
  have hm : γ.component 1 (I a ⊗ I b) := by simpa using γ.tensor_mem (h.mem a) (h.mem b)
  exact h.surjective _ hs hm

include k in
/-- The unit object is a simple object of degree `1`. -/
theorem exists_one : ∃ e, Nonempty (𝟙_ C ≅ I e) :=
  h.surjective _ (simple_unit k) γ.unit_mem

include k in
/-- Every simple object of degree `1` has a tensor inverse among the simple objects of
degree `1`. -/
theorem exists_inv (a : A) : ∃ a', Nonempty (I a' ⊗ I a ≅ 𝟙_ C) := by
  obtain ⟨Y, _, hε, hη⟩ := h.invertible a
  have := h.simple a
  have hY : Simple Y := simple_of_exactPairing_left k (I a) Y
  obtain ⟨x, hx⟩ : ∃ x, γ.component x Y := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact γ.exists_component_of_simple Y
  have hx1 : x = 1 := by
    have h1 : γ.component (x * 1) (𝟙_ C) :=
      γ.of_iso (asIso (ε_ (I a) Y)) (γ.tensor_mem hx (h.mem a))
    have h2 := γ.eq_of_mem_of_mem (have := simple_unit (C := C) k; Simple.not_isZero (𝟙_ C)) h1
      γ.unit_mem
    simpa using h2
  subst hx1
  obtain ⟨a', ⟨e⟩⟩ := h.surjective Y hY hx
  exact ⟨a', ⟨whiskerRightIso e.symm (I a) ≪≫ asIso (ε_ (I a) Y)⟩⟩

include k in
/-- The simple objects of degree `1` form a group under the tensor product: there is a group
structure on their labels for which `I a ⊗ I b ≅ I (a * b)` and `𝟙_ C ≅ I 1`. -/
theorem exists_group :
    ∃ (_ : Group A), (∀ a b, Nonempty (I a ⊗ I b ≅ I (a * b))) ∧ Nonempty (𝟙_ C ≅ I 1) := by
  choose m hm using h.exists_mul (k := k)
  obtain ⟨e, ⟨he⟩⟩ := h.exists_one (k := k)
  choose i hi using h.exists_inv (k := k)
  let _ : Mul A := ⟨m⟩
  let _ : One A := ⟨e⟩
  let _ : Inv A := ⟨i⟩
  refine ⟨Group.ofLeftAxioms ?_ ?_ ?_, hm, ⟨he⟩⟩
  · intro a b c
    apply h.injective
    obtain ⟨e1⟩ := hm (m a b) c
    obtain ⟨e2⟩ := hm a b
    obtain ⟨e3⟩ := hm a (m b c)
    obtain ⟨e4⟩ := hm b c
    exact ⟨e1.symm ≪≫ whiskerRightIso e2.symm (I c) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (I a) e4 ≪≫ e3⟩
  · intro a
    apply h.injective
    obtain ⟨e1⟩ := hm e a
    exact ⟨e1.symm ≪≫ whiskerRightIso he.symm (I a) ≪≫ λ_ _⟩
  · intro a
    apply h.injective
    obtain ⟨e1⟩ := hm (i a) a
    obtain ⟨e2⟩ := hi a
    exact ⟨e1.symm ≪≫ e2 ≪≫ he⟩

include k in
/-- The simple object `I a` of degree `1` occurs exactly once in `M ⊗ M`. -/
theorem finrank_hom_tensor_self (a : A) : finrank k (I a ⟶ M ⊗ M) = 1 := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := h.simple_M
  have hM' : Simple (ᘁM) := simple_of_exactPairing_right k (ᘁM) M
  obtain ⟨x, hx⟩ : ∃ x, γ.component x (ᘁM) := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact γ.exists_component_of_simple (ᘁM)
  have hη : η_ (ᘁM) M ≠ 0 :=
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    Semisimple.coevaluation_ne_zero (ᘁM) M (id_nonzero _)
  have hxg : 1 = x * g := γ.eq_of_hom_ne_zero γ.unit_mem (γ.tensor_mem hx h.mem_M) hη
  have hx' : x = g := by
    rcases h.eq_one_or x with rfl | rfl
    · exact absurd (by simpa using hxg.symm) h.ne_one
    · rfl
  rw [hx'] at hx
  rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual k M M (ᘁM) (I a)]
  have hs : Simple (I a ⊗ ᘁM) := (h.invertible a).simple_tensor_left k _
  have hm : γ.component g (I a ⊗ ᘁM) := by simpa using γ.tensor_mem (h.mem a) hx
  obtain ⟨e'⟩ := h.unique_M _ hs hm
  rw [(Linear.homCongr k (Iso.refl M) e').finrank_eq]
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact finrank_endomorphism_simple_eq_one k M

/-- The dimensions of the spaces of morphisms from a simple object to the tensor product of two
simple objects are given by the Tambara–Yamagami fusion rules. -/
theorem finrank_obj [Group A] [DecidableEq A]
    (hmul : ∀ a b, Nonempty (I a ⊗ I b ≅ I (a * b))) (s t u : Option A) :
    (fusion s t u → finrank k (obj I M u ⟶ obj I M s ⊗ obj I M t) = 1) ∧
      (¬fusion s t u → finrank k (obj I M u ⟶ obj I M s ⊗ obj I M t) = 0) := by
  have key : ∀ {Z : C} {r : Option A} (_ : Z ≅ obj I M r) (u : Option A),
      finrank k (obj I M u ⟶ Z) = if u = r then 1 else 0 := fun e u =>
    FSymbol.finrank_hom_of_iso (obj I M) h.simple_obj h.obj_injective e u
  have := h.simple_M
  rcases s with _ | a <;> rcases t with _ | b
  · rcases u with _ | c
    · refine ⟨fun hf => absurd rfl hf, fun _ => ?_⟩
      have hgg : g ≠ g * g := fun hgg => h.ne_one (by simpa using hgg.symm)
      have : Subsingleton (obj I M none ⟶ obj I M none ⊗ obj I M none) := ⟨fun f f' => by
        rw [γ.eq_zero_of_ne hgg h.mem_M (γ.tensor_mem h.mem_M h.mem_M) f,
          γ.eq_zero_of_ne hgg h.mem_M (γ.tensor_mem h.mem_M h.mem_M) f']⟩
      exact finrank_zero_of_subsingleton
    · exact ⟨fun _ => h.finrank_hom_tensor_self c, fun hf => absurd (Option.some_ne_none c) hf⟩
  · have hs : Simple (M ⊗ I b) := (h.invertible b).simple_tensor_right k M
    have hm : γ.component g (M ⊗ I b) := by simpa using γ.tensor_mem h.mem_M (h.mem b)
    obtain ⟨e⟩ := h.unique_M _ hs hm
    have hk := key (r := none) e u
    exact ⟨fun hf => hk.trans (if_pos hf), fun hf => hk.trans (if_neg hf)⟩
  · have hs : Simple (I a ⊗ M) := (h.invertible a).simple_tensor_left k M
    have hm : γ.component g (I a ⊗ M) := by simpa using γ.tensor_mem (h.mem a) h.mem_M
    obtain ⟨e⟩ := h.unique_M _ hs hm
    have hk := key (r := none) e u
    exact ⟨fun hf => hk.trans (if_pos hf), fun hf => hk.trans (if_neg hf)⟩
  · obtain ⟨e⟩ := hmul a b
    have hk := key (r := some (a * b)) e u
    exact ⟨fun hf => hk.trans (if_pos hf), fun hf => hk.trans (if_neg hf)⟩

include k in
/-- The simple objects of a graded fusion category of Tambara–Yamagami type realise the
Tambara–Yamagami fusion rules: there is a group structure on the labels of the simple objects of
degree `1` for which `I a ⊗ I b ≅ I (a * b)`, and the objects `I a` and `M` underlie a unital
realisation of the fusion rules that generates the category. -/
theorem exists_group_realization [Fintype A] [DecidableEq A] :
    ∃ (_ : Group A), (∀ a b, Nonempty (I a ⊗ I b ≅ I (a * b))) ∧
      ∃ (R : FSymbol.Realization k C (fusion (A := A))) (ε : 𝟙_ C ≅ R.X (some 1)),
        R.IsUnital (some 1) ε ∧ R.Generates ∧ R.X = obj I M := by
  obtain ⟨inst, hmul, hone⟩ := h.exists_group (k := k)
  refine ⟨inst, hmul, ?_⟩
  refine FSymbol.Realization.exists_of_simples (obj I M) h.simple_obj h.obj_injective
    (h.exists_iso_obj (k := k)) (some 1) hone ?_ ?_ (fun s t u => (h.finrank_obj hmul s t u).1)
    (fun s t u => (h.finrank_obj hmul s t u).2)
  · intro s t
    rcases s with _ | a <;> simp [fusion, eq_comm]
  · intro s t
    rcases s with _ | a <;> simp [fusion, eq_comm]

end IsLabelling

end TambaraYamagami
