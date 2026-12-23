/-
The factors of the direct sum of a fusion category with itself, their Gauss sums and
anomalies.
-/
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Lemmas.TensorCat.UnitSubobject.Pair

/-!
# Factors of the direct sum of a fusion category with itself

For a fusion category `C` the category `Discrete WalkingPair ⥤ C` of pairs of objects of `C`,
the direct sum of `C` with itself, has exactly two factors, the subobjects `(𝟙, 0)` and
`(0, 𝟙)` of its unit object `(𝟙, 𝟙)`: the factor at the index `j` is the one whose component
at the other index is a zero object (`TensorCat.UnitFactor.exists_pairEquiv`,
`TensorCat.UnitFactor.pairIndex`).

For a family `θ` of two automorphisms of the identity functor of `C`, with the componentwise
automorphism `TensorCat.familyTwist θ` of the category of pairs:

* the factor at `j` preserves the simple pairs whose other component is zero, and an
  endomorphism of the unit pair acts on it by the scalar of its component at `j`
  (`TensorCat.UnitFactor.mem_simples_pair_iff`, `TensorCat.UnitFactor.scalar_pair`);
* the Gauss sums and the anomaly of the factor at `j` are those of `C` with `θ j`
  (`TensorCat.UnitFactor.gaussSum_pair`, `TensorCat.UnitFactor.anomaly_pair`);
* the category of pairs, once known to be a multifusion category, is modular, in the sense
  that allows a unit object that is not simple, exactly when `C` is modular with each `θ j`
  (`TensorCat.isMultimodular_familyTwist_iff`), and anomaly-free exactly when `C` is
  anomaly-free with each `θ j` (`TensorCat.isAnomalyFree_familyTwist_iff`).
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

namespace UnitFactor

/-- The inclusion of a factor of the category of pairs of a fusion category whose component at
the other index is zero is an isomorphism at the index. -/
theorem isIso_app_of_isZero_swap [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩)) :
    IsIso (s.subobject.arrow.app ⟨j⟩) := by
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hs := s.simple
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact pairSubobject_isIso_app_of_simple (F := 𝟙_ (Discrete WalkingPair ⥤ C)) (fun _ => hu)
    s.subobject hz

/-- The category of pairs of objects of a fusion category has exactly two factors, one at each
index: the factor at `j` is the one whose component at the other index is zero. -/
theorem exists_pairEquiv [IsFusion k C] :
    ∃ e : WalkingPair ≃ UnitFactor (Discrete WalkingPair ⥤ C), ∀ (j : WalkingPair)
      (s : UnitFactor (Discrete WalkingPair ⥤ C)),
      IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) ↔ s = e j := by
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hiso := fun (s : UnitFactor (Discrete WalkingPair ⥤ C)) (j : WalkingPair) =>
    isIso_app_of_isZero_swap k s (j := j)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hF : ∀ l : WalkingPair, Simple ((𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨l⟩) := fun _ => hu
  have hex : ∀ j : WalkingPair, ∃ s : UnitFactor (Discrete WalkingPair ⥤ C),
      IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) := by
    intro j
    obtain ⟨S, hz, hi⟩ := pairSubobject_exists_support j (𝟙_ (Discrete WalkingPair ⥤ C))
    exact ⟨⟨S, pair_simple_of_simple_at j (Simple.of_iso (asIso (S.arrow.app ⟨j⟩))) hz⟩, hz⟩
  choose f hf using hex
  have huniq : ∀ (j : WalkingPair) (s : UnitFactor (Discrete WalkingPair ⥤ C)),
      IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) → s = f j := by
    intro j s hz
    have := hiso s j hz
    have := hiso (f j) j (hf j)
    exact UnitFactor.ext (pairSubobject_eq_of_support j _ _ hz (hf j))
  have hinj : Function.Injective f := by
    intro j j' h
    have := hiso (f j') j' (hf j')
    have hne := pairSubobject_support_unique
      (fun l => Simple.not_isZero ((𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨l⟩))
      (f j').subobject (j := j) (j' := j') (h ▸ hf j)
    cases j <;> cases j' <;> first | rfl | exact absurd rfl hne
  have hsurj : Function.Surjective f := by
    intro s
    have := s.simple
    obtain ⟨j, hz, -⟩ := pairSubobject_exists_support_of_simple hF s.subobject
    exact ⟨j, (huniq j s hz).symm⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j s => ⟨huniq j s, fun h => h ▸ hf j⟩⟩

/-- The factor at the index `j` of the category of pairs of a fusion category preserves
exactly the simple pairs whose component at the other index is zero. -/
theorem mem_simples_pair_iff [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (X : Discrete WalkingPair ⥤ C) [Simple X] :
    SimpleClass.mk X ∈ s.simples ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  have := isIso_app_of_isZero_swap k s hz
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  rw [s.mem_simples_iff X]
  exact pairUnitSubobject_nonempty_tensor_iso_iff j s.subobject hz X

/-- An endomorphism of the unit pair acts on the factor at the index `j` of the category of
pairs of a fusion category by the scalar of its component at `j`. -/
theorem scalar_pair [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (f : End (𝟙_ (Discrete WalkingPair ⥤ C))) :
    s.scalar k f = endScalar k (f.app ⟨j⟩) := by
  have := isIso_app_of_isZero_swap k s hz
  have := s.simple
  exact pairUnitSubobject_dite_choose_eq_endScalar k j s.subobject hz f

open Classical in
/-- The index of a factor of the category of pairs: `left` for the factor whose component at
`right` is zero, and `right` otherwise. -/
noncomputable def pairIndex (s : UnitFactor (Discrete WalkingPair ⥤ C)) : WalkingPair :=
  if IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.right⟩) then
    WalkingPair.left
  else WalkingPair.right

/-- A factor of the category of pairs of a fusion category has the index `j` exactly when its
component at the other index is zero. -/
theorem pairIndex_eq_iff [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    (j : WalkingPair) :
    s.pairIndex = j ↔
      IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) := by
  obtain ⟨e, he⟩ := exists_pairEquiv k (C := C)
  obtain ⟨j', rfl⟩ := e.surjective s
  have hz_iff : ∀ l, IsZero (((e j').subobject : Discrete WalkingPair ⥤ C).obj
      ⟨WalkingPair.swap l⟩) ↔ l = j' := fun l =>
    ⟨fun hl => e.injective ((he l (e j')).1 hl).symm, fun hl => (he l (e j')).2 (hl ▸ rfl)⟩
  have hr : IsZero (((e j').subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.right⟩) ↔
      WalkingPair.left = j' := hz_iff WalkingPair.left
  unfold pairIndex
  rw [hz_iff j]
  cases j'
  · rw [if_pos (hr.2 rfl)]
    exact eq_comm
  · rw [if_neg fun h => by simpa using hr.1 h]
    exact eq_comm

/-- Every index is the index of a factor of the category of pairs of a fusion category. -/
theorem pairIndex_surjective [IsFusion k C] :
    Function.Surjective (pairIndex (C := C)) := by
  obtain ⟨e, he⟩ := exists_pairEquiv k (C := C)
  exact fun j => ⟨e j, (pairIndex_eq_iff k (e j) j).2 ((he j (e j)).2 rfl)⟩

variable [BraidedCategory C] [RightRigidCategory C]

/-- A sum over the classes of simple pairs preserved by the factor at the index `j` of the
category of pairs of a fusion category, of a function of the twist and of the scalar of the
dimension on the factor, is the sum over the classes of simple objects of that function of
the twist and the dimension for `θ j`. -/
theorem finsum_mem_simples_pair [IsFusion k C] {M : Type*} [AddCommMonoid M]
    (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) (s : UnitFactor (Discrete WalkingPair ⥤ C))
    {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (F : k → k → M) :
    ∑ᶠ i ∈ s.simples,
        F (twistScalar k (familyTwist θ) i.out) (s.scalar k (ribbonDim (familyTwist θ) i.out)) =
      ∑ᶠ a : SimpleClass C, F (twistScalar k (θ j) a.out) (ribbonScalarDim k (θ j) a.out) := by
  have := isIso_app_of_isZero_swap k s hz
  have := s.simple
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact pairUnitSubobject_finsum_mem_eq k θ j s.subobject hz F s.simples (fun _ => Iff.rfl)
    (fun i => s.scalar k (ribbonDim (familyTwist θ) i.out)) (fun _ => rfl)

/-- The Gauss sums of the factor at the index `j` of the category of pairs of a fusion
category, with the componentwise automorphism of a family `θ`, are the sums
`∑ θ_X^ε · dim(X)^2` of `C` with `θ j`. -/
theorem gaussSum_pair [IsFusion k C] (θ : WalkingPair → (𝟭 C ≅ 𝟭 C))
    (s : UnitFactor (Discrete WalkingPair ⥤ C)) {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (ε : ℤˣ) : s.gaussSum k (familyTwist θ) ε = gaussSumAux k (θ j) ε :=
  finsum_mem_simples_pair k θ s hz fun t d => t ^ (ε : ℤ) * d ^ 2

/-- The anomaly of the factor at the index `j` of the category of pairs of a fusion category,
with the componentwise automorphism of a family `θ`, is the quotient of the two sums
`∑ θ_X^(±1) · dim(X)^2` of `C` with `θ j`. -/
theorem anomaly_pair [IsFusion k C] (θ : WalkingPair → (𝟭 C ≅ 𝟭 C))
    (s : UnitFactor (Discrete WalkingPair ⥤ C)) {j : WalkingPair}
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩)) :
    s.anomaly k (familyTwist θ) = gaussSumAux k (θ j) 1 / gaussSumAux k (θ j) (-1) := by
  rw [anomaly, gaussSum_pair k θ s hz, gaussSum_pair k θ s hz]

end UnitFactor

variable [BraidedCategory C] [RightRigidCategory C]

/-- The direct sum of a fusion category `C` with itself, a multifusion category, with the
componentwise automorphism of a family `θ`, is a modular category whose unit object is not
simple exactly when `C` is a modular category with each `θ j`. -/
theorem isMultimodular_familyTwist_iff [IsFusion k C]
    (hmf : IsMultifusion k (Discrete WalkingPair ⥤ C)) (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) :
    IsMultimodular k (familyTwist θ) ↔ ∀ j, IsModular k (θ j) := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have key := pairUnitSubobject_forall_iff_isModular k hmf θ
    (fun S => ∀ hS : Simple (S : Discrete WalkingPair ⥤ C),
      ∃ _ : Finite (UnitFactor.mk S hS).simples,
        ((UnitFactor.mk S hS).sMatrix k (familyTwist θ)).Nondegenerate)
    (by
      intro j S hS hz hi
      obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
      subst ha
      rw [← pairUnitSubobject_nondegenerate_iff k θ j S hz (UnitFactor.mk S hS).simples
        (fun _ => Iff.rfl) ((UnitFactor.mk S hS).sMatrix k (familyTwist θ)) (fun _ _ => rfl)]
      exact ⟨fun h => h hS, fun h _ => h⟩)
  rw [← key]
  unfold IsMultimodular
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h S hS => ⟨(h ⟨S, hS⟩).1, fun _ => (h ⟨S, hS⟩).2⟩,
    fun h s => ⟨(h s.subobject s.simple).1, (h s.subobject s.simple).2 s.simple⟩⟩

/-- The direct sum of a fusion category `C` with itself, a multifusion category, with the
componentwise automorphism of a family `θ`, is anomaly-free exactly when `C` is anomaly-free
with each `θ j`. -/
theorem isAnomalyFree_familyTwist_iff [IsFusion k C]
    (hmf : IsMultifusion k (Discrete WalkingPair ⥤ C)) (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) :
    IsAnomalyFree k (familyTwist θ) ↔ ∀ j, IsAnomalyFree k (θ j) := by
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨e, he⟩ := UnitFactor.exists_pairEquiv k (C := C)
  have hz : ∀ j, IsZero (((e j).subobject : Discrete WalkingPair ⥤ C).obj
      ⟨WalkingPair.swap j⟩) := fun j => (he j (e j)).2 rfl
  unfold IsAnomalyFree
  rw [isMultimodular_familyTwist_iff k hmf]
  constructor
  · rintro ⟨hm, hg⟩ j
    refine ⟨(hm j).isMultimodular k, fun s => ?_⟩
    have h := hg (e j)
    rw [UnitFactor.gaussSum_pair k θ (e j) (hz j), UnitFactor.gaussSum_pair k θ (e j) (hz j)]
      at h
    rw [s.gaussSum_eq_gaussSumAux k, s.gaussSum_eq_gaussSumAux k, h]
  · intro h
    refine ⟨fun j => (isMultimodular_iff_isModular k (θ j)).1 (h j).1, fun s => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective s
    have hj := (h j).2 (UnitFactor.unit C)
    rw [UnitFactor.gaussSum_eq_gaussSumAux k, UnitFactor.gaussSum_eq_gaussSumAux k] at hj
    rw [UnitFactor.gaussSum_pair k θ (e j) (hz j), UnitFactor.gaussSum_pair k θ (e j) (hz j), hj]

end TensorCat
