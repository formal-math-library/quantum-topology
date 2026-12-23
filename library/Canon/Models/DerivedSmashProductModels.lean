import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Equiv

universe u

namespace DerivedSmashProductModels

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.SymmetricSpectrum

/-- The homotopy equivalences of topological spaces. -/
def homotopyEquivalences : MorphismProperty TopCat.{0} :=
  fun X Y f => ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.hom

/-- Every identity map is a homotopy equivalence. -/
theorem homotopyEquivalences_containsIdentities : homotopyEquivalences.ContainsIdentities :=
  ⟨fun X => ⟨ContinuousMap.HomotopyEquiv.refl X, rfl⟩⟩

/-- A homotopy equivalence times a space is a homotopy equivalence. -/
theorem homotopyEquivalences_whiskerRight {X X' : TopCat.{0}} (f : X ⟶ X')
    (hf : homotopyEquivalences f) (Y : TopCat.{0}) : homotopyEquivalences (f ▷ Y) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e.prodCongr (ContinuousMap.HomotopyEquiv.refl Y), ContinuousMap.ext fun p => ?_⟩
  exact Prod.ext (DFunLike.congr_fun he p.1) rfl

/-- A space times a homotopy equivalence is a homotopy equivalence. -/
theorem homotopyEquivalences_whiskerLeft (X : TopCat.{0}) {Y Y' : TopCat.{0}} (f : Y ⟶ Y')
    (hf : homotopyEquivalences f) : homotopyEquivalences (X ◁ f) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨(ContinuousMap.HomotopyEquiv.refl X).prodCongr e, ContinuousMap.ext fun p => ?_⟩
  exact Prod.ext rfl (DFunLike.congr_fun he p.2)

/-- The cartesian product of spaces sends pairs of homotopy equivalences to homotopy
equivalences, so it descends to the localization. -/
theorem product_inverts : (homotopyEquivalences.prod homotopyEquivalences).IsInvertedBy
    (Functor.uncurry.obj (curriedTensor TopCat.{0}) ⋙ homotopyEquivalences.Q) := by
  rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩ ⟨h₁, h₂⟩
  have := Localization.inverts homotopyEquivalences.Q homotopyEquivalences _
    (homotopyEquivalences_whiskerRight f₁ h₁ X₂)
  have := Localization.inverts homotopyEquivalences.Q homotopyEquivalences _
    (homotopyEquivalences_whiskerLeft Y₁ f₂ h₂)
  change IsIso (homotopyEquivalences.Q.map ((f₁ ▷ X₂) ≫ (Y₁ ◁ f₂)))
  rw [Functor.map_comp]
  infer_instance

/-- The functor `X ↦ Trunc X` from spaces to types: the one-point type on a nonempty space, the
empty type on the empty space. -/
def truncFunctor : TopCat.{0} ⥤ Type where
  obj X := Trunc X
  map f := TypeCat.ofHom (Trunc.map f.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

/-- `X ↦ Trunc X` inverts the homotopy equivalences. -/
theorem truncFunctor_inverts : homotopyEquivalences.IsInvertedBy truncFunctor := by
  rintro X Y f ⟨e, _⟩
  refine ⟨⟨TypeCat.ofHom (Trunc.map e.invFun), ?_, ?_⟩⟩ <;>
    exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Trunc.eq _ _

/-- Two spaces that become isomorphic in the homotopy category are both empty or both
nonempty. -/
theorem nonempty_iff_of_iso {A B : TopCat.{0}}
    (i : homotopyEquivalences.Q.obj A ≅ homotopyEquivalences.Q.obj B) :
    Nonempty A ↔ Nonempty B := by
  let F := Localization.lift truncFunctor truncFunctor_inverts homotopyEquivalences.Q
  let e := Localization.fac truncFunctor truncFunctor_inverts homotopyEquivalences.Q
  let j : Trunc A ≅ Trunc B := (e.app A).symm ≪≫ F.mapIso i ≪≫ e.app B
  exact ⟨fun ⟨a⟩ => ⟨(j.hom (Trunc.mk a)).out⟩, fun ⟨b⟩ => ⟨(j.inv (Trunc.mk b)).out⟩⟩

namespace FreeSpectrum

noncomputable section

/-- Transport a simplex along an equality of levels. -/
def castX (Y : SSet.SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) {k : SimplexCategoryᵒᵖ}
    (x : (Y.X a).obj k) : (Y.X b).obj k :=
  h ▸ x

/-- Elementwise form of an equation of maps of simplicial sets. -/
theorem el {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    f.app k x = g.app k x := by rw [h]

/-- Elementwise naturality of a map of simplicial sets. -/
theorem nat_el {X Y : SSet.{u}} (φ : X ⟶ Y) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : X.obj k) : Y.map θ (φ.app k x) = φ.app k' (X.map θ x) :=
  (NatTrans.naturality_apply φ θ x).symm

/-- Iterated structure maps are natural. -/
theorem iter_map (E : SSet.SymmetricSpectrum.{u}) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (n : ℕ) :
    ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (E.X (n + m)).map θ (iterStructureMap E.σ n k m x v) =
      iterStructureMap E.σ n k' m ((E.X n).map θ x) (fun i => (Δ[1] : SSet.{u}).map θ (v i)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    change (E.X (n + m + 1)).map θ ((E.σ (n + m)).app k ⟨_, _⟩) =
      (E.σ (n + m)).app k' ⟨_, _⟩
    refine (nat_el (E.σ (n + m)) θ _).trans ?_
    exact congrArg (fun y => (E.σ (n + m)).app k' ⟨y, (Δ[1] : SSet.{u}).map θ (v (Fin.last m))⟩)
      ih

/-- Maps of spectra commute with iterated structure maps. -/
theorem hom_iter {E F : SSet.SymmetricSpectrum.{u}} (h : E ⟶ F) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (Hom.app h (n + m)).app k (iterStructureMap E.σ n k m x v) =
      iterStructureMap F.σ n k m ((Hom.app h n).app k x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    have e := el (Hom.σ h (n + m)) k ⟨iterStructureMap E.σ n k m x (Fin.init v), v (Fin.last m)⟩
    change (Hom.app h (n + m + 1)).app k ((E.σ (n + m)).app k ⟨_, _⟩) = (F.σ (n + m)).app k ⟨_, _⟩
    refine e.trans ?_
    exact congrArg (fun y => (F.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) ih

/-- The action of a product, elementwise. -/
theorem act_mul_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ δ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (Y.X n).obj k) :
    (Y.act n (γ * δ)).hom.app k x = (Y.act n γ).hom.app k ((Y.act n δ).hom.app k x) := by
  rw [map_mul]
  rfl

/-- The identity permutation acts trivially, elementwise. -/
theorem act_one_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (Y.X n).obj k) : (Y.act n 1).hom.app k x = x := by
  rw [map_one]
  rfl

variable (A : SymmetricSequence PointedSSet.{u})

/-- A generating simplex `γ · σ^q(a, v)` of level `n` of the free spectrum. -/
structure Raw (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  p : ℕ
  q : ℕ
  h : p + q = n
  γ : Equiv.Perm (Fin n)
  a : (A.obj ⟨p⟩).right.obj k
  v : Fin q → (Δ[1] : SSet.{u}).obj k

variable {A}

/-- The value of a generating simplex under the map induced by `f : A → U Y`. -/
def evr {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw A n k) : (Y.X n).obj k :=
  (Y.act n t.γ).hom.app k (castX Y t.h
    (iterStructureMap Y.σ t.p k t.q ((f.app ⟨t.p⟩).right.app k t.a) t.v))

variable (A) in
/-- Two generating simplices are identified when every map out of `A` agrees on them. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw A n k) : Prop :=
  ∀ (Y : SSet.SymmetricSpectrum.{u}) (f : A ⟶ toSymmetricSequence.obj Y), evr f s = evr f t

/-- The simplicial operators on generating simplices. -/
def Raw.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw A n k) : Raw A n k' :=
  ⟨t.p, t.q, t.h, t.γ, (A.obj ⟨t.p⟩).right.map θ t.a, fun i => (Δ[1] : SSet.{u}).map θ (t.v i)⟩

/-- `evr f` commutes with the simplicial operators. -/
theorem evr_map {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw A n k) :
    evr f (t.map θ) = (Y.X n).map θ (evr f t) := by
  obtain ⟨p, q, rfl, γ, a, v⟩ := t
  refine Eq.trans ?_ (nat_el (Y.act (p + q) γ).hom θ _).symm
  refine congrArg (fun y => (Y.act (p + q) γ).hom.app k' y) ?_
  refine Eq.trans ?_ (iter_map Y θ p q _ v).symm
  exact congrArg (fun y => iterStructureMap Y.σ p k' q y _) (nat_el (f.app ⟨p⟩).right θ a).symm

/-- `X.map (𝟙 k)` is the identity, elementwise. -/
theorem map_id_el (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) : X.map (𝟙 k) x = x := by
  simp

/-- `X.map (θ ≫ θ')`, elementwise. -/
theorem map_comp_el (X : SSet.{u}) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (x : X.obj k) : X.map (θ ≫ θ') x = X.map θ' (X.map θ x) := by
  simp

variable (A) in
/-- Level `n` of the free spectrum `S ⊗ A`. -/
def fLevel (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel A n k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Y f => by rw [evr_map, evr_map, hst Y f])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel A n k) (a := t.map (𝟙 k)) (b := t) fun Y f => by
      rw [evr_map, map_id_el])
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel A n k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ') fun Y f => by
      rw [evr_map, evr_map, evr_map, map_comp_el])

/-- Maps out of a level of `S ⊗ A` are determined on generators. -/
theorem fLevel_hom_ext {n : ℕ} {Z : SSet.{u}} {f g : fLevel A n ⟶ Z}
    (h : ∀ k (t : Raw A n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `S ⊗ A → Y` induced by `f : A → U Y`, on simplices. -/
def evQ {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) : (Y.X n).obj k :=
  Quot.lift (evr f) (fun _ _ h => h Y f) x

/-- Two simplices of `S ⊗ A` agreeing under every induced map are equal. -/
theorem level_ext {n : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (fLevel A n).obj k)
    (h : ∀ (Y : SSet.SymmetricSpectrum.{u}) (f : A ⟶ toSymmetricSequence.obj Y),
      evQ f x = evQ f y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- `evQ f` commutes with the simplicial operators. -/
theorem evQ_map {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (fLevel A n).obj k) :
    evQ f ((fLevel A n).map θ x) = (Y.X n).map θ (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_map f θ t

/-- The basepoint of level `n`. -/
def baseRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) : Raw A n k :=
  ⟨n, 0, rfl, 1, (A.obj ⟨n⟩).hom.app k s, Fin.elim0⟩

/-- `evr f` sends the basepoint to the basepoint. -/
theorem evr_base {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) :
    evr f (baseRaw (A := A) n s) = (Y.base n).app k s :=
  (act_one_apply Y n k _).trans (el (Under.w (f.app ⟨n⟩)) k s)

/-- The basepoint of level `n`, as a map. -/
def baseF (n : ℕ) : 𝟙_ SSet.{u} ⟶ fLevel A n where
  app k := TypeCat.ofHom fun s => Quot.mk _ (baseRaw n s)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun s => Quot.sound fun Y f => by
    rw [evr_map, evr_base, evr_base]
    exact (nat_el (Y.base n) θ s).symm

/-- `γ` acting on a generating simplex. -/
def Raw.act {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw A n k) :
    Raw A n k :=
  ⟨t.p, t.q, t.h, γ * t.γ, t.a, t.v⟩

/-- `evr f` is equivariant. -/
theorem evr_act {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw A n k) :
    evr f (t.act γ) = (Y.act n γ).hom.app k (evr f t) :=
  act_mul_apply _ _ _ _ _ _

/-- `γ` acting on level `n`. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : fLevel A n ⟶ fLevel A n where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Y f => by rw [evr_act, evr_act, h Y f])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => rfl

/-- `actMap` is multiplicative. -/
theorem actMap_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actMap (A := A) n δ ≫ actMap n γ = actMap n (γ * δ) :=
  fLevel_hom_ext fun k t => by
    change Quot.mk _ (⟨t.p, t.q, t.h, γ * (δ * t.γ), t.a, t.v⟩ : Raw A n k) =
      Quot.mk _ ⟨t.p, t.q, t.h, γ * δ * t.γ, t.a, t.v⟩
    rw [mul_assoc]

/-- `actMap` is unital. -/
theorem actMap_one (n : ℕ) : actMap (A := A) n 1 = 𝟙 _ :=
  fLevel_hom_ext fun k t => by
    change Quot.mk _ (⟨t.p, t.q, t.h, 1 * t.γ, t.a, t.v⟩ : Raw A n k) = Quot.mk _ t
    rw [one_mul]

/-- The `Σₙ`-action on level `n`. -/
def actHom (n : ℕ) : Equiv.Perm (Fin n) →* Aut (fLevel A n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n)
  map_mul' γ δ := Iso.ext (actMap_mul n γ δ).symm

/-- `evQ f` is equivariant. -/
theorem evQ_act {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (x : (fLevel A n).obj k) :
    evQ f ((actHom n γ).hom.app k x) = (Y.act n γ).hom.app k (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_act f γ t

/-- The structure map on a generating simplex, `σ(γ · σ^q(a, v), s) =
(γ + 1) · σ^{q+1}(a, v, s)`. -/
def Raw.shift {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : Raw A n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Raw A (n + 1) k :=
  ⟨t.p, t.q + 1, by have := t.h; omega, Equiv.Perm.blockSum n 1 (t.γ, 1), t.a,
    Fin.snoc (α := fun _ => _) t.v s⟩

/-- `evr f` commutes with the structure maps. -/
theorem evr_shift {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw A n k) (s : (Δ[1] : SSet.{u}).obj k) :
    evr f (t.shift s) = (Y.σ n).app k ⟨evr f t, s⟩ := by
  obtain ⟨p, q, rfl, γ, a, v⟩ := t
  have e := Y.equivariant (p + q) 1 γ 1 k
    (iterStructureMap Y.σ p k q ((f.app ⟨p⟩).right.app k a) v) fun _ => s
  refine Eq.trans ?_ e.symm
  change (Y.act _ _).hom.app k ((Y.σ (p + q)).app k ⟨iterStructureMap Y.σ p k q _
    (Fin.init (Fin.snoc (α := fun _ => _) v s)), Fin.snoc (α := fun _ => _) v s (Fin.last q)⟩) =
      (Y.act _ _).hom.app k ((Y.σ (p + q)).app k ⟨iterStructureMap Y.σ p k q _ v, s⟩)
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The structure maps of the free spectrum. -/
def σF (n : ℕ) : fLevel A n ⊗ Δ[1] ⟶ fLevel A (n + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Y f => by rw [evr_shift, evr_shift, h Y f]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    refine Quot.sound fun Y f => ?_
    change evr f ((t.map θ).shift _) = evr f ((t.shift s).map θ)
    rw [evr_shift, evr_map, evr_map, evr_shift]
    exact (nat_el (Y.σ n) θ (evr f t, s)).symm

/-- `evQ f` commutes with the structure maps. -/
theorem evQ_σ {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ f ((σF n).app k ⟨x, s⟩) = (Y.σ n).app k ⟨evQ f x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift f t s

/-- `evQ f` commutes with the iterated structure maps. -/
theorem evQ_iter {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ) (x : (fLevel A n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ f (iterStructureMap σF n k m x v) = iterStructureMap Y.σ n k m (evQ f x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ f _ _).trans ?_
    exact congrArg (fun y => (Y.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

variable (A) in
/-- The free symmetric spectrum `S ⊗ A` on a symmetric sequence `A`: level `n` is generated by
the simplices `γ · σ^q(a, v)` (`a ∈ Aₚ`, `v ∈ Δ[1]^q`, `p + q = n`, `γ ∈ Σₙ`), two generators
being identified when every map `A → U Y` into a symmetric spectrum sends them to the same
simplex. -/
def freeSp : SSet.SymmetricSpectrum.{u} where
  X := fLevel A
  base := baseF
  act := actHom
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
    level_ext _ _ fun Y f => by
      change evr f ((baseRaw n s).act γ) = evr f (baseRaw n s)
      rw [evr_act, evr_base]
      exact el (Y.act_base n γ) k s)
  σ := σF
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ =>
    level_ext _ _ fun Y f => by
      change evr f ((baseRaw n s).shift t) = evr f (baseRaw (n + 1) _)
      rw [evr_shift, evr_base, evr_base]
      exact el (Y.σ_base n) k ⟨s, t⟩)
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext _ _ fun Y f => by
      refine (evQ_σ f x _).trans ?_
      refine (el (Y.σ_boundary n) k ⟨evQ f x, b⟩).trans ?_
      exact (evr_base f (n + 1) _).symm)
  equivariant n m γ τ k x w := level_ext _ _ fun Y f => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Y.equivariant n m γ τ k (evQ f x) w

/-- The generator `σ⁰(a)` for `a ∈ Aₙ`. -/
def unitRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨n⟩).right.obj k) : Raw A n k :=
  ⟨n, 0, rfl, 1, a, Fin.elim0⟩

/-- `evr f` on `σ⁰(a)` is `f a`. -/
theorem evr_unit {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨n⟩).right.obj k) :
    evr f (unitRaw n a) = (f.app ⟨n⟩).right.app k a :=
  act_one_apply Y n k _

/-- `evQ f` commutes with the `Σₙ`-actions of the underlying sequences. -/
theorem evQ_seq {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    (e : (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩) {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) :
    evQ f (((toSymmetricSequence.obj (freeSp A)).map e).right.app k x) =
      ((toSymmetricSequence.obj Y).map e).right.app k (evQ f x) := by
  simp only [toSymmetricSequence, Under.homMk_right, eqToHom_refl, Category.comp_id]
  exact evQ_act f _ x

variable (A) in
/-- The unit `A → U(S ⊗ A)`, `a ↦ σ⁰(a)`. -/
def ηF : A ⟶ toSymmetricSequence.obj (freeSp A) where
  app P := Under.homMk
    { app k := TypeCat.ofHom fun a => Quot.mk _ (unitRaw P.len a)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun a => Quot.sound fun Y f => by
        rw [evr_map, evr_unit, evr_unit]
        exact (nat_el (f.app P).right θ a).symm }
    (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  naturality P P' e := by
    obtain ⟨n⟩ := P
    obtain ⟨n'⟩ := P'
    obtain rfl : n = n' := Fin.equiv_iff_eq.mp ⟨e⟩
    refine Under.UnderMorphism.ext (NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun a => level_ext _ _ fun Y f => ?_))
    change evr f (unitRaw n _) = evQ f (((toSymmetricSequence.obj (freeSp A)).map e).right.app k
      (Quot.mk (Rel A n k) (unitRaw n a)))
    refine (evr_unit f n _).trans (Eq.trans ?_ (evQ_seq f e _).symm)
    refine Eq.trans ?_ (congrArg (fun y => ((toSymmetricSequence.obj Y).map e).right.app k y)
      (evr_unit f n a)).symm
    exact el (congrArg Under.Hom.right (f.naturality e)) k a

/-- The map `S ⊗ A → Y` induced by `f : A → U Y`. -/
def descF {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) :
    freeSp A ⟶ Y where
  app _ :=
    { app _ := TypeCat.ofHom (evQ f)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map f θ x }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s => evr_base f n s)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => evQ_act f γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => evQ_σ f x s)

/-- Every generator is `γ · σ^q(η a, v)`. -/
theorem decomp {p q : ℕ} {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨p⟩).right.obj k)
    (γ : Equiv.Perm (Fin (p + q))) (v : Fin q → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (⟨p, q, rfl, γ, a, v⟩ : Raw A (p + q) k) : (fLevel A (p + q)).obj k) =
      ((freeSp A).act (p + q) γ).hom.app k
        (iterStructureMap (freeSp A).σ p k q (Quot.mk _ (unitRaw p a)) v) :=
  level_ext _ _ fun Y f => by
    refine Eq.trans ?_ (evQ_act f γ _).symm
    refine congrArg (fun y => (Y.act (p + q) γ).hom.app k y) ?_
    refine Eq.trans ?_ (evQ_iter f p k q _ v).symm
    exact congrArg (fun y => iterStructureMap Y.σ p k q y v) (evr_unit f p a).symm

variable (A) in
/-- The bijection `Sp^Σ(S ⊗ A, Y) ≃ S∗^Σ(A, U Y)`, `h ↦ U h ∘ η`. -/
def homEquivF (Y : SSet.SymmetricSpectrum.{u}) :
    (freeSp A ⟶ Y) ≃ (A ⟶ toSymmetricSequence.obj Y) where
  toFun h := ηF A ≫ toSymmetricSequence.map h
  invFun f := descF f
  left_inv h := by
    refine Hom.ext (funext fun n => fLevel_hom_ext fun k t => ?_)
    obtain ⟨p, q, rfl, γ, a, v⟩ := t
    refine Eq.trans ?_ (congrArg (fun x => (Hom.app h (p + q)).app k x) (decomp a γ v)).symm
    refine Eq.trans ?_ (el (Hom.act h (p + q) γ) k _).symm
    exact congrArg (fun y => (Y.act (p + q) γ).hom.app k y) (hom_iter h p k q _ v).symm
  right_inv f := NatTrans.ext (funext fun P => Under.UnderMorphism.ext (NatTrans.ext (funext
    fun k => ConcreteCategory.hom_ext _ _ fun a => evr_unit f P.len a)))

/-- The forgetful functor `Sp^Σ → S∗^Σ` has a left adjoint, the free `S`-module functor. -/
theorem isRightAdjoint_toSymmetricSequence : toSymmetricSequence.{u}.IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (fun A Y => homEquivF A Y)
    (fun _ _ _ _ _ => by simp only [homEquivF, Equiv.coe_fn_mk, Functor.map_comp,
      Category.assoc])⟩⟩

end

end FreeSpectrum

end DerivedSmashProductModels
