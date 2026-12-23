import Canon.Lemmas.Supergeometry.GradedTensor
import Canon.Lemmas.Supergeometry.LocallyFree
import Canon.Lemmas.Supergeometry.Stalks
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Locally constant families of super vector spaces

A locally constant family of finite dimensional super vector spaces on a supermanifold gives a
locally free sheaf: its sections are the combinations of locally constant vectors with functions as
coefficients.

## Main definitions

* `Supermanifold.LocalSystem X`: locally constant families on a topological space.
* `Supermanifold.LocalSystem.sheaf F`: the sections of such a family on a supermanifold.
-/

open TopologicalSpace Set Filter Topology SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold

/-- A locally constant family of finite dimensional super vector spaces on a topological space. -/
structure LocalSystem (X : Type u) [TopologicalSpace X] where
  /-- The fibre over a point. -/
  fibre : X → Type u
  [addCommGroup : ∀ x, AddCommGroup (fibre x)]
  [module : ∀ x, Module ℝ (fibre x)]
  [finite : ∀ x, Module.Finite ℝ (fibre x)]
  /-- The grading involution. -/
  parity : ∀ x, fibre x →ₗ[ℝ] fibre x
  parity_parity : ∀ x v, parity x (parity x v) = v
  /-- The transport from the fibre over a point to those over points near it; it has no meaning for
  other points. -/
  transport : ∀ x y, fibre x →ₗ[ℝ] fibre y
  bijective_transport : ∀ x, ∀ᶠ y in 𝓝 x, Function.Bijective (transport x y)
  transport_parity : ∀ x, ∀ᶠ y in 𝓝 x, ∀ v,
    transport x y (parity x v) = parity y (transport x y v)
  transport_transport : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ v,
    transport y z (transport x y v) = transport x z v

namespace LocalSystem

instance {X : Type u} [TopologicalSpace X] (F : LocalSystem X) (x : X) :
    AddCommGroup (F.fibre x) := F.addCommGroup x

instance {X : Type u} [TopologicalSpace X] (F : LocalSystem X) (x : X) :
    Module ℝ (F.fibre x) := F.module x

instance {X : Type u} [TopologicalSpace X] (F : LocalSystem X) (x : X) :
    Module.Finite ℝ (F.fibre x) := F.finite x

end LocalSystem

variable {S : Supermanifold.{u}} {U V W : Opens S.space}

theorem exists_opens {X : Type*} [TopologicalSpace X] {x : X} {p : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, p y :=
  have ⟨W, hW, ho, hx⟩ := eventually_nhds_iff.1 h
  ⟨⟨W, ho⟩, hx, hW⟩

theorem tensorMap_germ_restrict {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] (h : U ≤ V) {s : S.space} (hs : s ∈ U) (g : F →ₗ[ℝ] G)
    (τ : S.functions V ⊗[ℝ] F) :
    tensorMap (germ hs) g (tensorMap (S.restrict h) .id τ) = tensorMap (germ (h hs)) g τ := by
  rw [tensorMap_tensorMap, LinearMap.comp_id]
  exact congrArg (tensorMap · g τ) (Hom.ext (funext fun a => germ_restrict h hs a))

theorem basis_repr_tensorMap {A B : SuperCommAlgebra.{u}} {F G ι : Type*} [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] (f : SuperCommAlgebra.Hom A B) {g : F →ₗ[ℝ] G}
    {b : Module.Basis ι ℝ F} {b' : Module.Basis ι ℝ G} (h : ∀ i, g (b i) = b' i) (x : A ⊗[ℝ] F)
    (i : ι) : (Algebra.TensorProduct.basis B b').repr (tensorMap f g x) i =
      f ((Algebra.TensorProduct.basis A b).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a v =>
    have hr : b'.repr.toLinearMap ∘ₗ g = b.repr.toLinearMap := b.ext fun j => by simp [h]
    have hr : b'.repr (g v) = b.repr v := LinearMap.congr_fun hr v
    rw [tensorMap_tmul, Algebra.TensorProduct.basis_repr_tmul,
      Algebra.TensorProduct.basis_repr_tmul, hr]
    simp

namespace LocalSystem

variable (F : LocalSystem S.space)

/-- The sections on an open set: families of germs that near every point are transported from a
combination of vectors in the fibre with functions as coefficients. -/
def sections (U : Opens S.space) : Submodule ℝ (∀ s : U, stalk S s.1 ⊗[ℝ] F.fibre s.1) where
  carrier := {x | ∀ s : U, ∃ (W : Opens S.space) (τ : S.functions W ⊗[ℝ] F.fibre s.1), s.1 ∈ W ∧
    ∀ t (ht : t ∈ W) (ht' : t ∈ U), x ⟨t, ht'⟩ = tensorMap (germ ht) (F.transport s.1 t) τ}
  add_mem' {x y} hx hy s := by
    obtain ⟨W, τ, hs, h⟩ := hx s
    obtain ⟨W', τ', hs', h'⟩ := hy s
    refine ⟨W ⊓ W', tensorMap (S.restrict inf_le_left) .id τ +
      tensorMap (S.restrict inf_le_right) .id τ', ⟨hs, hs'⟩, fun t ht ht' => ?_⟩
    rw [map_add, tensorMap_germ_restrict, tensorMap_germ_restrict, ← h t ht.1 ht', ← h' t ht.2 ht']
    rfl
  zero_mem' s := ⟨⊤, 0, trivial, fun t ht ht' => (map_zero _).symm⟩
  smul_mem' c x hx s := by
    obtain ⟨W, τ, hs, h⟩ := hx s
    exact ⟨W, c • τ, hs, fun t ht ht' =>
      (congrArg (c • ·) (h t ht ht')).trans (map_smul _ c τ).symm⟩

variable {F} in
theorem exists_rep (x : F.sections U) {s : S.space} (hs : s ∈ U) {p : S.space → Prop}
    (hp : ∀ᶠ t in 𝓝 s, p t) : ∃ (W : Opens S.space) (hW : W ≤ U)
      (τ : S.functions W ⊗[ℝ] F.fibre s), s ∈ W ∧ ∀ t (ht : t ∈ W),
        p t ∧ x.1 ⟨t, hW ht⟩ = tensorMap (germ ht) (F.transport s t) τ := by
  obtain ⟨O, hO, h⟩ := exists_opens hp
  obtain ⟨W, τ, hs', h'⟩ := x.2 ⟨s, hs⟩
  refine ⟨U ⊓ W ⊓ O, inf_le_left.trans inf_le_left,
    tensorMap (S.restrict (inf_le_left.trans inf_le_right)) .id τ, ⟨⟨hs, hs'⟩, hO⟩,
    fun t ht => ⟨h t ht.2, ?_⟩⟩
  rw [tensorMap_germ_restrict]
  exact h' t ht.1.2 ht.1.1

instance : Module (S.functions U) (F.sections U) where
  smul a x := ⟨fun s => germ s.2 a • x.1 s, fun s => by
    obtain ⟨W, hW, τ, hs, h⟩ := exists_rep x s.2 (Eventually.of_forall fun _ => trivial)
    refine ⟨W, S.restrict hW a • τ, hs, fun t ht ht' => ?_⟩
    rw [tensorMap_smul, germ_restrict, ← (h t ht).2]⟩
  one_smul x := Subtype.ext (funext fun s =>
    (congrArg (· • x.1 s) (map_one (germ s.2).toAlgHom)).trans (one_smul _ _))
  mul_smul a b x := Subtype.ext (funext fun s =>
    (congrArg (· • x.1 s) (map_mul (germ s.2).toAlgHom a b)).trans (mul_smul _ _ _))
  smul_zero a := Subtype.ext (funext fun s => smul_zero _)
  smul_add a x y := Subtype.ext (funext fun s => smul_add _ _ _)
  add_smul a b x := Subtype.ext (funext fun s =>
    (congrArg (· • x.1 s) (map_add (germ s.2).toAlgHom a b)).trans (add_smul _ _ _))
  zero_smul x := Subtype.ext (funext fun s =>
    (congrArg (· • x.1 s) (map_zero (germ s.2).toAlgHom)).trans (zero_smul _ _))

theorem smul_apply (a : S.functions U) (x : F.sections U) (s : U) :
    (a • x).1 s = germ s.2 a • x.1 s :=
  rfl

instance : IsScalarTower ℝ (S.functions U) (F.sections U) where
  smul_assoc c a x := Subtype.ext (funext fun s =>
    (congrArg (· • x.1 s) (map_smul (germ s.2).toAlgHom c a)).trans (smul_assoc _ _ _))

/-- The germ of a section at a point. -/
def value (s : U) : F.sections U →ₗ[ℝ] stalk S s.1 ⊗[ℝ] F.fibre s.1 :=
  LinearMap.proj s ∘ₗ (F.sections U).subtype

/-- The grading involution of the sections. -/
def sectionParity (U : Opens S.space) : F.sections U →ₗ[ℝ] F.sections U where
  toFun x := ⟨fun s => tensorParity _ (F.parity s.1) (x.1 s), fun s => by
    obtain ⟨W, hW, τ, hs, h⟩ := exists_rep x s.2 (F.transport_parity s.1)
    refine ⟨W, tensorParity _ (F.parity s.1) τ, hs, fun t ht ht' => ?_⟩
    rw [tensorMap_parity _ (h t ht).1, ← (h t ht).2]⟩
  map_add' x y := Subtype.ext (funext fun s => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun s =>
    map_smul (tensorParity _ (F.parity s.1)) c (x.1 s))

/-- The restriction of sections. -/
def sectionRestrict (h : U ≤ V) : F.sections V →ₗ[ℝ] F.sections U where
  toFun x := ⟨fun s => x.1 ⟨s.1, h s.2⟩, fun s =>
    have ⟨W, τ, hs, h'⟩ := x.2 ⟨s.1, h s.2⟩
    ⟨W, τ, hs, fun t ht ht' => h' t ht (h ht')⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A family of vectors is locally constant. -/
def IsFlat (v : ∀ s : U, F.fibre s.1) : Prop :=
  ∀ s : U, ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ U, F.transport s.1 t (v s) = v ⟨t, ht⟩

variable {F}

/-- The section given by a locally constant family of vectors. -/
def IsFlat.toSection {v : ∀ s : U, F.fibre s.1} (hv : F.IsFlat v) : F.sections U :=
  ⟨fun s => 1 ⊗ₜ v s, fun s => by
    obtain ⟨W, hs, h⟩ := exists_opens (hv s)
    exact ⟨W, 1 ⊗ₜ v s, hs, fun t ht ht' => by
      rw [tensorMap_tmul, h t ht ht', map_one]⟩⟩

theorem exists_flat_basis (F : LocalSystem S.space) (s : S.space) : ∃ (N : Opens S.space) (n : ℕ)
    (v : Fin n → ∀ s : N, F.fibre s.1), s ∈ N ∧ (∀ i, F.IsFlat (v i)) ∧
      ∀ t : N, ∃ b : Module.Basis (Fin n) ℝ (F.fibre t.1), ∀ i, b i = v i t := by
  obtain ⟨N, hs, hN⟩ := exists_opens ((F.bijective_transport s).and (F.transport_transport s))
  let b := Module.finBasis ℝ (F.fibre s)
  exact ⟨N, _, fun i t => F.transport s t.1 (b i), hs,
    fun i t => (hN t.1 t.2).2.mono fun z hz _ => hz _, fun t =>
      ⟨b.map (.ofBijective (F.transport s t.1) (hN t.1 t.2).1), fun i => b.map_apply _ _⟩⟩

theorem bijective_linearCombination {N : Opens S.space} {ι : Type} [Fintype ι]
    {v : ι → ∀ s : N, F.fibre s.1} (hv : ∀ i, F.IsFlat (v i))
    (hb : ∀ t : N, ∃ b : Module.Basis ι ℝ (F.fibre t.1), ∀ i, b i = v i t) (h : U ≤ N) :
    Function.Bijective (Fintype.linearCombination (S.functions U) fun i =>
      F.sectionRestrict h (hv i).toSection) := by
  choose b hb using hb
  have key : ∀ (a : ι → S.functions U) (s : U) i,
      (Algebra.TensorProduct.basis (stalk S s.1) (b ⟨s.1, h s.2⟩)).repr
        ((Fintype.linearCombination (S.functions U) (fun i =>
          F.sectionRestrict h (hv i).toSection) a).1 s) i = germ s.2 (a i) := by
    intro a s i
    have e : (Fintype.linearCombination (S.functions U) (fun i =>
        F.sectionRestrict h (hv i).toSection) a).1 s = ∑ i, germ s.2 (a i) •
          Algebra.TensorProduct.basis (stalk S s.1) (b ⟨s.1, h s.2⟩) i := by
      refine (congrArg (F.value s) (Fintype.linearCombination_apply _ _ _)).trans
        ((map_sum (F.value s) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [Algebra.TensorProduct.basis_apply, hb]
      rfl
    rw [e, Module.Basis.repr_sum_self]
  constructor
  · intro a a' haa
    funext i
    refine ext_germ fun s hs => ?_
    rw [← key a ⟨s, hs⟩, haa, key a' ⟨s, hs⟩]
  · intro x
    have hx : ∀ i, ∃ a : S.functions U, ∀ s hs, germ hs a =
        (Algebra.TensorProduct.basis (stalk S s) (b ⟨s, h hs⟩)).repr (x.1 ⟨s, hs⟩) i := by
      intro i
      refine (existsUnique_of_germs fun s hs => ?_).exists
      obtain ⟨W, hW, τ, hs', hτ⟩ := exists_rep x hs (eventually_all.2 fun i => hv i ⟨s, h hs⟩)
      refine ⟨W, hW, (Algebra.TensorProduct.basis _ (b ⟨s, h hs⟩)).repr τ i, hs', fun t ht => ?_⟩
      rw [(hτ t ht).2, basis_repr_tensorMap _ fun j => ?_]
      rw [hb, hb, (hτ t ht).1 j]
    choose a ha using hx
    refine ⟨a, Subtype.ext (funext fun s => ?_)⟩
    refine (Algebra.TensorProduct.basis (stalk S s.1) (b ⟨s.1, h s.2⟩)).repr.injective
      (Finsupp.ext fun i => ?_)
    rw [key, ha]

variable (F) in
/-- The locally free sheaf of the sections. -/
def locallyFree : LocallyFree S where
  sections U := F.sections U
  parity := F.sectionParity
  parity_parity U x :=
    Subtype.ext (funext fun s => tensorParity_tensorParity (F.parity_parity s.1) _)
  parity_smul U a x := Subtype.ext (funext fun s => (tensorParity_smul _ _).trans
    (congrArg (· • _) ((germ s.2).map_parity a).symm))
  restrict := F.sectionRestrict
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  restrict_smul h a x := Subtype.ext (funext fun s =>
    congrArg (· • x.1 ⟨s.1, h s.2⟩) (germ_restrict h s.2 a).symm)
  restrict_parity _ _ := rfl
  glue {ι} U x hx := by
    have hx' : ∀ i j s (hi : s ∈ U i) (hj : s ∈ U j), (x i).1 ⟨s, hi⟩ = (x j).1 ⟨s, hj⟩ :=
      fun i j s hi hj => congrFun (congrArg Subtype.val (hx i j)) ⟨s, hi, hj⟩
    choose i hi using fun s : (iSup U : Opens S.space) => Opens.mem_iSup.1 s.2
    refine ⟨⟨fun s => (x (i s)).1 ⟨s.1, hi s⟩, fun s => ?_⟩, fun j => ?_, fun y hy => ?_⟩
    · obtain ⟨W, hW, τ, hs, h⟩ := exists_rep (x (i s)) (hi s) (.of_forall fun _ => trivial)
      exact ⟨W, τ, hs, fun t ht ht' => (hx' (i ⟨t, ht'⟩) (i s) t _ _).trans (h t ht).2⟩
    · exact Subtype.ext (funext fun s => hx' _ _ _ _ _)
    · exact Subtype.ext (funext fun s => congrFun (congrArg Subtype.val (hy (i s))) ⟨s.1, hi s⟩)
  exists_frame s := by
    obtain ⟨N, n, v, hs, hv, hb⟩ := exists_flat_basis F s
    refine ⟨N, n, fun i => (hv i).toSection, hs, fun U h => ?_⟩
    have := bijective_linearCombination hv hb h
    exact this

variable (F) in
/-- The family of topological vector spaces of the sections. -/
def sheaf : ModuleSheaf S :=
  F.locallyFree.toModuleSheaf

end LocalSystem

end Supermanifold

end
