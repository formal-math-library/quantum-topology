import Canon.Lemmas.ModularExtension.Mext.EquivalenceOrbit
import Canon.Lemmas.TensorCat.HalfBraidingSign
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Equivalent extensions from two fermions and a boson

Let `J₁ : N ⥤ F` and `J₂ : N' ⥤ F` be full and faithful linear monoidal functors from braided
categories to a linear monoidal category, whose images carry half-braidings that centralize
each other.  Suppose that `N` and `N'` contain objects `f₁` and `f₂` of order two whose images
carry second half-braidings that centralize the images of `N` and `N'`.  Comparing the two
half-braidings on `J₁ f₁`, and on `J₂ f₂`, gives every simple object of `F` two signs, and an
object `Z` of a central involution of `F` that has double braiding `-1` with both second
half-braidings has the signs `(-1, -1)`.  Tensoring with `Z` therefore exchanges the simple
objects `J₁ s` with `s` odd (double braiding `-1` with `f₁`) and the simple objects `J₂ t`
with `t` odd, and in the orbit category of the central involution the images of `N` and `N'`
coincide.  By `TensorCat.isEquivalentExtension_of_centralInvolution` the categories `N` and
`N'` are then braided equivalent, compatibly with functors from a third category that become
isomorphic in `F`.

## Main results

* `TensorCat.DegreeEquivalence.exists_iso_tensor_involution`: an odd simple object tensored
  with `Z` lies in the other image.
* `TensorCat.DegreeEquivalence.exists_orbit_iso`: every `J x` is isomorphic in the orbit
  category to some `K y`.
* `TensorCat.isEquivalentExtension_of_fermion`: the equivalence of extensions.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace TensorCat

namespace DegreeEquivalence

section Generic

variable {N : Type u₁} [Category.{v₁} N] [Preadditive N] {N' : Type u₂} [Category.{v₂} N']
  [Preadditive N'] {D : Type u₃} [Category.{v₃} D] [Preadditive D]

/-- Additive functors `G` and `G'` that agree up to isomorphism on the summands of two finite
direct sums agree up to isomorphism on the sums. -/
theorem nonempty_iso_of_bicone (G : N ⥤ D) [G.Additive] (G' : N' ⥤ D) [G'.Additive]
    {J : Type*} [Fintype J] {S : J → N} (b : Bicone S) (hb : b.IsBilimit) {T : J → N'}
    (b' : Bicone T) (hb' : b'.IsBilimit) (u : ∀ j, G.obj (S j) ≅ G'.obj (T j)) :
    Nonempty (G.obj b.pt ≅ G'.obj b'.pt) := by
  classical
  refine ⟨⟨∑ j, G.map (b.π j) ≫ (u j).hom ≫ G'.map (b'.ι j),
    ∑ j, G'.map (b'.π j) ≫ (u j).inv ≫ G.map (b.ι j), ?_, ?_⟩⟩
  · rw [Preadditive.sum_comp]
    have h1 : ∀ j, (G.map (b.π j) ≫ (u j).hom ≫ G'.map (b'.ι j)) ≫
        ∑ l, G'.map (b'.π l) ≫ (u l).inv ≫ G.map (b.ι l) = G.map (b.π j ≫ b.ι j) := fun j => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · simp only [Category.assoc]
        rw [← G'.map_comp_assoc, bicone_ι_π_self, G'.map_id, Category.id_comp,
          Iso.hom_inv_id_assoc, ← G.map_comp]
      · intro l _ hl
        simp only [Category.assoc]
        rw [← G'.map_comp_assoc, bicone_ι_π_ne b' (Ne.symm hl), G'.map_zero, zero_comp, comp_zero,
          comp_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← G.map_sum, IsBilimit.total hb, G.map_id]
  · rw [Preadditive.sum_comp]
    have h1 : ∀ j, (G'.map (b'.π j) ≫ (u j).inv ≫ G.map (b.ι j)) ≫
        ∑ l, G.map (b.π l) ≫ (u l).hom ≫ G'.map (b'.ι l) = G'.map (b'.π j ≫ b'.ι j) :=
      fun j => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · simp only [Category.assoc]
        rw [← G.map_comp_assoc, bicone_ι_π_self, G.map_id, Category.id_comp,
          Iso.inv_hom_id_assoc, ← G'.map_comp]
      · intro l _ hl
        simp only [Category.assoc]
        rw [← G.map_comp_assoc, bicone_ι_π_ne b (Ne.symm hl), G.map_zero, zero_comp, comp_zero,
          comp_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← G'.map_sum, IsBilimit.total hb', G'.map_id]

omit [Preadditive N'] [Preadditive D] in
/-- A retract of an object in the image of a full and faithful functor from an idempotent
complete category is isomorphic to an object in the image. -/
theorem exists_iso_obj_of_retract (K : N' ⥤ D) [K.Full] [K.Faithful]
    [IsIdempotentComplete N'] {M : D} {y : N'} (r : M ⟶ K.obj y) (s : K.obj y ⟶ M)
    (h : r ≫ s = 𝟙 M) : ∃ y' : N', Nonempty (M ≅ K.obj y') := by
  have hp : K.preimage (s ≫ r) ≫ K.preimage (s ≫ r) = K.preimage (s ≫ r) :=
    K.map_injective (by
      rw [K.map_comp, K.map_preimage, Category.assoc, reassoc_of% h])
  obtain ⟨y', i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split y _ hp
  refine ⟨y', ⟨⟨r ≫ K.map e, K.map i ≫ s, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← K.map_comp_assoc, hei, K.map_preimage, Category.assoc, h,
      Category.comp_id, h]
  · rw [Category.assoc, ← Category.assoc s, ← K.map_preimage (s ≫ r), ← hei,
      ← K.map_comp_assoc, ← K.map_comp]
    simp only [Category.assoc, hie, Category.comp_id, K.map_id]

/-- An object all of whose endomorphisms are scalars and whose identity is not zero is a
retract of one of finitely many objects through which its identity factors as a sum. -/
theorem exists_retract_of_sum_eq_id {k : Type w} [Field k] [Linear k D] {M : D}
    (hM : ∀ g : M ⟶ M, ∃ c : k, g = c • 𝟙 M) (hM0 : 𝟙 M ≠ 0) {J : Type*} [Fintype J]
    {A : J → D} (r : ∀ j, M ⟶ A j) (s : ∀ j, A j ⟶ M) (h : ∑ j, r j ≫ s j = 𝟙 M) :
    ∃ (j : J) (s' : A j ⟶ M), r j ≫ s' = 𝟙 M := by
  choose c hc using fun j => hM (r j ≫ s j)
  have hex : ∃ j, c j ≠ 0 := by
    by_contra hne
    refine hM0 ?_
    rw [← h]
    exact Finset.sum_eq_zero fun j _ => by
      rw [hc j, not_not.1 fun hj => hne ⟨j, hj⟩, zero_smul]
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, (c j)⁻¹ • s j, by rw [Linear.comp_smul, hc j, smul_smul, inv_mul_cancel₀ hj,
    one_smul]⟩

/-- An object all of whose endomorphisms are scalars and whose identity is not zero, and which
is a retract of the image of a finite direct sum under an additive functor, is a retract of
the image of one of the summands. -/
theorem exists_retract_of_bicone {k : Type w} [Field k] [Linear k D] (G : N ⥤ D) [G.Additive]
    {M : D} (hM : ∀ g : M ⟶ M, ∃ c : k, g = c • 𝟙 M) (hM0 : 𝟙 M ≠ 0) {J : Type*} [Fintype J]
    {S : J → N} (b : Bicone S) (hb : b.IsBilimit) (r : M ⟶ G.obj b.pt) (s : G.obj b.pt ⟶ M)
    (h : r ≫ s = 𝟙 M) :
    ∃ (j : J) (r' : M ⟶ G.obj (S j)) (s' : G.obj (S j) ⟶ M), r' ≫ s' = 𝟙 M := by
  have hsum : ∑ j, (r ≫ G.map (b.π j)) ≫ (G.map (b.ι j) ≫ s) = 𝟙 M := by
    have h1 : ∀ j, (r ≫ G.map (b.π j)) ≫ (G.map (b.ι j) ≫ s) =
        r ≫ G.map (b.π j ≫ b.ι j) ≫ s := fun j => by
      simp only [Category.assoc, G.map_comp]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← G.map_sum, IsBilimit.total hb, G.map_id, Category.id_comp, h]
  obtain ⟨j, s', hj⟩ := exists_retract_of_sum_eq_id hM hM0 _ _ hsum
  exact ⟨j, _, s', hj⟩

/-- A full linear functor sends an object all of whose endomorphisms are scalars to such an
object. -/
theorem exists_eq_smul_id_obj {k : Type w} [Semiring k] [Linear k N] [Linear k D] (G : N ⥤ D)
    [G.Full] [G.Linear k] {s : N} (hs : ∀ g : s ⟶ s, ∃ c : k, g = c • 𝟙 s)
    (g : G.obj s ⟶ G.obj s) : ∃ c : k, g = c • 𝟙 (G.obj s) := by
  obtain ⟨c, hc⟩ := hs (G.preimage g)
  exact ⟨c, by rw [← G.map_preimage g, hc, G.map_smul, G.map_id]⟩

/-- A faithful additive functor sends an object with non-zero identity to such an object. -/
theorem id_obj_ne_zero (G : N ⥤ D) [G.Faithful] [G.Additive] {s : N} (hs : 𝟙 s ≠ 0) :
    𝟙 (G.obj s) ≠ 0 := fun h =>
  hs (G.map_injective (by rw [G.map_id, h, G.map_zero]))

end Generic

section Involution

variable {k : Type w} [Field k] {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear k F] (E : CentralInvolution F)

include E in
/-- Every endomorphism of `A ⊗ Z` is of the form `a ▷ Z`, for the object `Z` of a central
involution: if the endomorphisms of `A` are scalars, so are those of `A ⊗ Z`. -/
theorem exists_eq_smul_id_tensor_involution {A : F} (hA : ∀ g : A ⟶ A, ∃ c : k, g = c • 𝟙 A)
    (h : A ⊗ E.Z.1 ⟶ A ⊗ E.Z.1) : ∃ c : k, h = c • 𝟙 (A ⊗ E.Z.1) := by
  obtain ⟨c, hc⟩ := hA (Orbit.contractInv E A ≫ h ▷ E.Z.1 ≫ Orbit.contract E A)
  refine ⟨c, ?_⟩
  have h1 : (Orbit.contractInv E A ≫ h ▷ E.Z.1 ≫ Orbit.contract E A) ▷ E.Z.1 = h := by
    rw [comp_whiskerRight, comp_whiskerRight, ← Orbit.contract_tensor,
      Orbit.contract_naturality, ← Category.assoc, Orbit.contract_tensor, ← comp_whiskerRight,
      Orbit.contractInv_contract, id_whiskerRight, Category.id_comp]
  rw [← h1, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

include E in
/-- If the identity of `A` is not zero, neither is that of `A ⊗ Z`. -/
theorem id_tensor_involution_ne_zero {A : F} (hA : 𝟙 A ≠ 0) : 𝟙 (A ⊗ E.Z.1) ≠ 0 := by
  intro h
  refine hA ?_
  have h1 : 𝟙 A = Orbit.contractInv E A ≫ 𝟙 (A ⊗ E.Z.1) ▷ E.Z.1 ≫ Orbit.contract E A := by
    rw [id_whiskerRight, Category.id_comp, Orbit.contractInv_contract]
  rw [h1, h, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

/-- There is no non-zero morphism `A ⟶ A' ⊗ Z` when two half-braidings on an object with a
tensor inverse agree at `A` and at `A'` and differ by the sign `-1` at `Z`. -/
theorem eq_zero_of_hom_tensor_involution (h2 : (2 : k) ≠ 0) {φ ψ : F} {σ σ' : HalfBraiding φ}
    (e : ψ ⊗ φ ≅ 𝟙_ F) {A A' : F} (hA : σ.RatioAt σ' (1 : k) A) (hA' : σ.RatioAt σ' (1 : k) A')
    (hZ : σ.RatioAt σ' (-1 : k) E.Z.1) (h : A ⟶ A' ⊗ E.Z.1) : h = 0 := by
  refine hA.eq_zero (hA'.tensor hZ) ?_ e h
  intro h1
  refine h2 ?_
  linear_combination h1

end Involution

section OneSided

variable {k : Type w} [Field k] {N : Type u₁} [Category.{v₁} N] [Preadditive N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [MonoidalCategory N']
  {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear k F] (E : CentralInvolution F)
  (J : N ⥤ F) [J.Additive] (K : N' ⥤ F) [K.Monoidal] [K.Full] [K.Faithful]
  [IsIdempotentComplete N'] {φ ψ : F} {σ σ' : HalfBraiding φ}

omit [Preadditive N'] in
include E in
/-- Let two half-braidings on an object with a tensor inverse agree at every `K y` and differ
by the sign `-1` at the object `Z` of a central involution, and let every object of `N` be a
finite direct sum of objects `s` such that `J s` is isomorphic to some `K y` or the
half-braidings differ by `-1` at `J s`.  If an object `A` at which the half-braidings differ by
`-1` has only scalar endomorphisms and `A ⊗ Z` is a retract of some `J x ⊗ K y`, then `A ⊗ Z` is
isomorphic to some `K y`. -/
theorem exists_iso_tensor_involution (h2 : (2 : k) ≠ 0) (e : ψ ⊗ φ ≅ 𝟙_ F)
    (hK : ∀ y : N', σ.RatioAt σ' (1 : k) (K.obj y)) (hZ : σ.RatioAt σ' (-1 : k) E.Z.1)
    (hP : ∀ x : N, ∃ (n : ℕ) (S : Fin n → N) (b : Bicone S), Nonempty b.IsBilimit ∧
      Nonempty (x ≅ b.pt) ∧ ∀ j, (∃ y : N', Nonempty (J.obj (S j) ≅ K.obj y)) ∨
        (σ.RatioAt σ' (-1 : k) (J.obj (S j)) ∧
          (∀ g : J.obj (S j) ⟶ J.obj (S j), ∃ c : k, g = c • 𝟙 _) ∧ 𝟙 (J.obj (S j)) ≠ 0))
    (hR : ∀ M : F, (∀ g : M ⟶ M, ∃ c : k, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (x : N) (y : N') (r : M ⟶ J.obj x ⊗ K.obj y) (s : J.obj x ⊗ K.obj y ⟶ M),
        r ≫ s = 𝟙 M)
    {A : F} (hA : ∀ g : A ⟶ A, ∃ c : k, g = c • 𝟙 A) (hA0 : 𝟙 A ≠ 0)
    (hA1 : σ.RatioAt σ' (-1 : k) A) : ∃ y : N', Nonempty (A ⊗ E.Z.1 ≅ K.obj y) := by
  have hM := exists_eq_smul_id_tensor_involution E hA
  have hM0 := id_tensor_involution_ne_zero E hA0
  have hM1 : σ.RatioAt σ' (1 : k) (A ⊗ E.Z.1) := by
    have := hA1.tensor hZ
    rwa [neg_one_mul, neg_neg] at this
  obtain ⟨x, y, r, s, hrs⟩ := hR _ hM hM0
  obtain ⟨n, S, b, ⟨hb⟩, ⟨i⟩, hS⟩ := hP x
  have hsum : ∑ j, (r ≫ J.map (i.hom ≫ b.π j) ▷ K.obj y) ≫
      (J.map (b.ι j ≫ i.inv) ▷ K.obj y ≫ s) = 𝟙 (A ⊗ E.Z.1) := by
    have h1 : ∀ j, (r ≫ J.map (i.hom ≫ b.π j) ▷ K.obj y) ≫
        (J.map (b.ι j ≫ i.inv) ▷ K.obj y ≫ s) =
          r ≫ J.map (i.hom ≫ (b.π j ≫ b.ι j) ≫ i.inv) ▷ K.obj y ≫ s := fun j => by
      simp only [Category.assoc, J.map_comp, comp_whiskerRight]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← sum_whiskerRight, ← J.map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, i.hom_inv_id, J.map_id, id_whiskerRight,
      Category.id_comp, hrs]
  obtain ⟨j, s', hj⟩ := exists_retract_of_sum_eq_id hM hM0 _ _ hsum
  rcases hS j with ⟨y', ⟨u⟩⟩ | ⟨hodd, -, -⟩
  · refine exists_iso_obj_of_retract K
      ((r ≫ J.map (i.hom ≫ b.π j) ▷ K.obj y) ≫ u.hom ▷ K.obj y ≫ μ K y' y)
      (δ K y' y ≫ u.inv ▷ K.obj y ≫ s') ?_
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, hom_inv_whiskerRight_assoc]
    simpa only [Category.assoc] using hj
  · exfalso
    refine hM0 ?_
    have h0 := hM1.eq_zero (hodd.tensor (hK y)) (fun h1 => h2 (by linear_combination h1)) e
      (r ≫ J.map (i.hom ≫ b.π j) ▷ K.obj y)
    rw [← hj, h0, zero_comp]

include E in
/-- Under the hypotheses of `exists_iso_tensor_involution`, if moreover the summands `s` of the
second kind have only scalar endomorphisms of `J s` and every simple object of `F` is a retract
of some `J x ⊗ K y`, then every `J x` is isomorphic in the orbit category of the central
involution to some `K y`. -/
theorem exists_orbit_iso [HasFiniteBiproducts N'] [K.Additive] (h2 : (2 : k) ≠ 0)
    (e : ψ ⊗ φ ≅ 𝟙_ F) (hK : ∀ y : N', σ.RatioAt σ' (1 : k) (K.obj y))
    (hZ : σ.RatioAt σ' (-1 : k) E.Z.1)
    (hP : ∀ x : N, ∃ (n : ℕ) (S : Fin n → N) (b : Bicone S), Nonempty b.IsBilimit ∧
      Nonempty (x ≅ b.pt) ∧ ∀ j, (∃ y : N', Nonempty (J.obj (S j) ≅ K.obj y)) ∨
        (σ.RatioAt σ' (-1 : k) (J.obj (S j)) ∧
          (∀ g : J.obj (S j) ⟶ J.obj (S j), ∃ c : k, g = c • 𝟙 _) ∧ 𝟙 (J.obj (S j)) ≠ 0))
    (hR : ∀ M : F, (∀ g : M ⟶ M, ∃ c : k, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (x : N) (y : N') (r : M ⟶ J.obj x ⊗ K.obj y) (s : J.obj x ⊗ K.obj y ⟶ M),
        r ≫ s = 𝟙 M)
    (x : N) : ∃ y : N', Nonempty ((Orbit.of (J.obj x) : Orbit E) ≅ Orbit.of (K.obj y)) := by
  obtain ⟨n, S, b, ⟨hb⟩, ⟨i⟩, hS⟩ := hP x
  have hu : ∀ j, ∃ y : N',
      Nonempty ((Orbit.of (J.obj (S j)) : Orbit E) ≅ Orbit.of (K.obj y)) := fun j => by
    rcases hS j with ⟨y, ⟨u⟩⟩ | ⟨hodd, hA, hA0⟩
    · exact ⟨y, ⟨Orbit.incIso u⟩⟩
    · obtain ⟨y, ⟨u⟩⟩ := exists_iso_tensor_involution E J K h2 e hK hZ hP hR hA hA0 hodd
      exact ⟨y, ⟨(Orbit.tensorInvolutionIso E _).symm ≪≫ Orbit.incIso u⟩⟩
  choose T u using hu
  obtain ⟨w⟩ := nonempty_iso_of_bicone (J ⋙ Orbit.functor E) (K ⋙ Orbit.functor E) b hb
    (biproduct.bicone T) (biproduct.isBilimit T) fun j => (u j).some
  exact ⟨⨁ T, ⟨(Orbit.functor E).mapIso (J.mapIso i) ≪≫ w⟩⟩

end OneSided

end DegreeEquivalence

section Main

open DegreeEquivalence

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [HasFiniteBiproducts N] [IsIdempotentComplete N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N'] [HasFiniteBiproducts N'] [IsIdempotentComplete N']
  {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

/-- **Equivalent extensions from two fermions and a boson.**  Let `E` be a central involution,
with object `Z`, of a linear monoidal category `F`, and let `J₁ : N ⥤ F` and `J₂ : N' ⥤ F` be
full and faithful linear monoidal functors from braided categories, with half-braidings `τ₁ x`
on `J₁ x` and `τ₂ y` on `J₂ y` that restrict to the inverse braiding of `N` and to the braiding
of `N'`, centralize each other and centralize `Z`.  Let `f₁` and `f₂` be objects of `N` and `N'`
with `f₁ ⊗ f₁ ≅ 𝟙` and `f₂ ⊗ f₂ ≅ 𝟙` whose images carry second half-braidings `σ₁` and `σ₂`
that centralize every `τ₁ x` and `τ₂ y` and have double braiding `-1` with `Z`.  Suppose that
every object of `N` is a finite direct sum of objects `s` such that `J₁ s` is isomorphic to
some `J₂ y`, or `s` has only scalar endomorphisms and double braiding `-1` with `f₁`; the same
for `N'`; and that every object of `F` with only scalar endomorphisms is a retract of some
`J₁ x ⊗ J₂ y`.  Then braided functors `ι : B ⥤ N` and `ι' : B ⥤ N'` with a monoidal
isomorphism `ι ⋙ J₁ ≅ ι' ⋙ J₂` are equivalent extensions of `B`. -/
theorem isEquivalentExtension_of_fermion (E : CentralInvolution F) (ι : B ⥤ N) [ι.Braided]
    (ι' : B ⥤ N') [ι'.Braided]
    (J₁ : N ⥤ F) [J₁.Monoidal] [J₁.Full] [J₁.Faithful] [J₁.Additive] [J₁.Linear ℂ]
    (J₂ : N' ⥤ F) [J₂.Monoidal] [J₂.Full] [J₂.Faithful] [J₂.Additive] [J₂.Linear ℂ]
    (τ₁ : ∀ x : N, HalfBraiding (J₁.obj x)) (τ₂ : ∀ y : N', HalfBraiding (J₂.obj y))
    (hτ₁ : ∀ x x' : N,
      ((τ₁ x).β (J₁.obj x')).hom = μ J₁ x x' ≫ J₁.map (β_ x' x).inv ≫ δ J₁ x' x)
    (hτ₂ : ∀ y y' : N',
      ((τ₂ y).β (J₂.obj y')).hom = μ J₂ y y' ≫ J₂.map (β_ y y').hom ≫ δ J₂ y' y)
    (hc : ∀ (x : N) (y : N'),
      ((τ₁ x).β (J₂.obj y)).hom ≫ ((τ₂ y).β (J₁.obj x)).hom = 𝟙 (J₁.obj x ⊗ J₂.obj y))
    (hE₁ : ∀ x : N,
      ((τ₁ x).β E.Z.1).hom ≫ (E.Z.2.β (J₁.obj x)).hom = 𝟙 (J₁.obj x ⊗ E.Z.1))
    (hE₂ : ∀ y : N',
      ((τ₂ y).β E.Z.1).hom ≫ (E.Z.2.β (J₂.obj y)).hom = 𝟙 (J₂.obj y ⊗ E.Z.1))
    {f₁ : N} (e₁ : f₁ ⊗ f₁ ≅ 𝟙_ N) (σ₁ : HalfBraiding (J₁.obj f₁))
    (h₁₁ : ∀ x : N,
      (σ₁.β (J₁.obj x)).hom ≫ ((τ₁ x).β (J₁.obj f₁)).hom = 𝟙 (J₁.obj f₁ ⊗ J₁.obj x))
    (h₁₂ : ∀ y : N',
      (σ₁.β (J₂.obj y)).hom ≫ ((τ₂ y).β (J₁.obj f₁)).hom = 𝟙 (J₁.obj f₁ ⊗ J₂.obj y))
    (h₁Z : (σ₁.β E.Z.1).hom ≫ (E.Z.2.β (J₁.obj f₁)).hom = -𝟙 (J₁.obj f₁ ⊗ E.Z.1))
    {f₂ : N'} (e₂ : f₂ ⊗ f₂ ≅ 𝟙_ N') (σ₂ : HalfBraiding (J₂.obj f₂))
    (h₂₁ : ∀ x : N,
      (σ₂.β (J₁.obj x)).hom ≫ ((τ₁ x).β (J₂.obj f₂)).hom = 𝟙 (J₂.obj f₂ ⊗ J₁.obj x))
    (h₂₂ : ∀ y : N',
      (σ₂.β (J₂.obj y)).hom ≫ ((τ₂ y).β (J₂.obj f₂)).hom = 𝟙 (J₂.obj f₂ ⊗ J₂.obj y))
    (h₂Z : (σ₂.β E.Z.1).hom ≫ (E.Z.2.β (J₂.obj f₂)).hom = -𝟙 (J₂.obj f₂ ⊗ E.Z.1))
    (hP₁ : ∀ x : N, ∃ (n : ℕ) (S : Fin n → N) (b : Bicone S), Nonempty b.IsBilimit ∧
      Nonempty (x ≅ b.pt) ∧ ∀ j, (∃ y : N', Nonempty (J₁.obj (S j) ≅ J₂.obj y)) ∨
        ((β_ f₁ (S j)).hom ≫ (β_ (S j) f₁).hom = -𝟙 (f₁ ⊗ S j) ∧
          (∀ g : S j ⟶ S j, ∃ c : ℂ, g = c • 𝟙 (S j)) ∧ 𝟙 (S j) ≠ 0))
    (hP₂ : ∀ y : N', ∃ (n : ℕ) (T : Fin n → N') (b : Bicone T), Nonempty b.IsBilimit ∧
      Nonempty (y ≅ b.pt) ∧ ∀ j, (∃ x : N, Nonempty (J₂.obj (T j) ≅ J₁.obj x)) ∨
        ((β_ f₂ (T j)).hom ≫ (β_ (T j) f₂).hom = -𝟙 (f₂ ⊗ T j) ∧
          (∀ g : T j ⟶ T j, ∃ c : ℂ, g = c • 𝟙 (T j)) ∧ 𝟙 (T j) ≠ 0))
    (hR : ∀ M : F, (∀ g : M ⟶ M, ∃ c : ℂ, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (x : N) (y : N') (r : M ⟶ J₁.obj x ⊗ J₂.obj y) (s : J₁.obj x ⊗ J₂.obj y ⟶ M),
        r ≫ s = 𝟙 M)
    (κ : ι ⋙ J₁ ≅ ι' ⋙ J₂) (hκ : NatTrans.IsMonoidal κ.hom) :
    IsEquivalentExtension ι ι' := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  let t₁ : J₁.obj f₁ ⊗ J₁.obj f₁ ≅ 𝟙_ F := Functor.Monoidal.μIso J₁ f₁ f₁ ≪≫ J₁.mapIso e₁ ≪≫
    (Functor.Monoidal.εIso J₁).symm
  let t₂ : J₂.obj f₂ ⊗ J₂.obj f₂ ≅ 𝟙_ F := Functor.Monoidal.μIso J₂ f₂ f₂ ≪≫ J₂.mapIso e₂ ≪≫
    (Functor.Monoidal.εIso J₂).symm
  -- the first pair of half-braidings, on `J₁ f₁`
  have r₁K : ∀ y : N', (τ₁ f₁).RatioAt σ₁ (1 : ℂ) (J₂.obj y) := fun y =>
    HalfBraiding.RatioAt.one_of_comp_eq_id ((τ₂ y).β (J₁.obj f₁)) (hc f₁ y) (h₁₂ y)
  have r₁Z : (τ₁ f₁).RatioAt σ₁ (-1 : ℂ) E.Z.1 :=
    HalfBraiding.RatioAt.neg_one_of_comp_eq_id (E.Z.2.β (J₁.obj f₁)) (hE₁ f₁) h₁Z
  have r₁J : ∀ s : N, (β_ f₁ s).hom ≫ (β_ s f₁).hom = -𝟙 (f₁ ⊗ s) →
      (τ₁ f₁).RatioAt σ₁ (-1 : ℂ) (J₁.obj s) := fun s hs => by
    refine HalfBraiding.RatioAt.neg_one_of_comp_eq_neg_id ((τ₁ s).β (J₁.obj f₁)) ?_ (h₁₁ s)
    have h3 : (β_ s f₁).inv ≫ (β_ f₁ s).inv ≫ (β_ f₁ s).hom ≫ (β_ s f₁).hom = 𝟙 _ := by simp
    rw [hs, Preadditive.comp_neg, Preadditive.comp_neg, Category.comp_id] at h3
    rw [hτ₁, hτ₁]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← J₁.map_comp_assoc, neg_eq_iff_eq_neg.1 h3, J₁.map_neg, J₁.map_id,
      Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Functor.Monoidal.μ_δ]
  -- the second pair of half-braidings, on `J₂ f₂`
  have hc' : ∀ (x : N) (y : N'),
      ((τ₂ y).β (J₁.obj x)).hom ≫ ((τ₁ x).β (J₂.obj y)).hom = 𝟙 (J₂.obj y ⊗ J₁.obj x) :=
    fun x y => by rw [(Iso.hom_comp_eq_id _).1 (hc x y), Iso.inv_hom_id]
  have r₂K : ∀ x : N, (τ₂ f₂).RatioAt σ₂ (1 : ℂ) (J₁.obj x) := fun x =>
    HalfBraiding.RatioAt.one_of_comp_eq_id ((τ₁ x).β (J₂.obj f₂)) (hc' x f₂) (h₂₁ x)
  have r₂Z : (τ₂ f₂).RatioAt σ₂ (-1 : ℂ) E.Z.1 :=
    HalfBraiding.RatioAt.neg_one_of_comp_eq_id (E.Z.2.β (J₂.obj f₂)) (hE₂ f₂) h₂Z
  have r₂J : ∀ t : N', (β_ f₂ t).hom ≫ (β_ t f₂).hom = -𝟙 (f₂ ⊗ t) →
      (τ₂ f₂).RatioAt σ₂ (-1 : ℂ) (J₂.obj t) := fun t ht => by
    refine HalfBraiding.RatioAt.neg_one_of_comp_eq_neg_id ((τ₂ t).β (J₂.obj f₂)) ?_ (h₂₂ t)
    rw [hτ₂, hτ₂]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← J₂.map_comp_assoc, ht, J₂.map_neg, J₂.map_id, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.id_comp, Functor.Monoidal.μ_δ]
  have hR' : ∀ M : F, (∀ g : M ⟶ M, ∃ c : ℂ, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (y : N') (x : N) (r : M ⟶ J₂.obj y ⊗ J₁.obj x) (s : J₂.obj y ⊗ J₁.obj x ⟶ M),
        r ≫ s = 𝟙 M := fun M hM hM0 => by
    obtain ⟨x, y, r, s, h⟩ := hR M hM hM0
    exact ⟨y, x, r ≫ ((τ₁ x).β (J₂.obj y)).hom, ((τ₁ x).β (J₂.obj y)).inv ≫ s, by simp [h]⟩
  refine isEquivalentExtension_of_centralInvolution E ι ι' J₁ J₂ τ₁ τ₂ hτ₁ hτ₂ hc hE₁ hE₂
    (fun x x' h => eq_zero_of_hom_tensor_involution E h2 t₂ (r₂K x) (r₂K x') r₂Z h)
    (fun y y' h => eq_zero_of_hom_tensor_involution E h2 t₁ (r₁K y) (r₁K y') r₁Z h)
    ?_ ?_ κ hκ
  · refine exists_orbit_iso E J₁ J₂ h2 t₁ r₁K r₁Z (fun x => ?_) hR
    obtain ⟨n, S, b, hb, i, hS⟩ := hP₁ x
    exact ⟨n, S, b, hb, i, fun j => (hS j).imp id fun ⟨h, hs, hs0⟩ =>
      ⟨r₁J _ h, exists_eq_smul_id_obj J₁ hs, id_obj_ne_zero J₁ hs0⟩⟩
  · intro y
    obtain ⟨x, ⟨u⟩⟩ := exists_orbit_iso E J₂ J₁ h2 t₂ r₂K r₂Z (fun y => by
      obtain ⟨n, T, b, hb, i, hT⟩ := hP₂ y
      exact ⟨n, T, b, hb, i, fun j => (hT j).imp id fun ⟨h, hs, hs0⟩ =>
        ⟨r₂J _ h, exists_eq_smul_id_obj J₂ hs, id_obj_ne_zero J₂ hs0⟩⟩) hR' y
    exact ⟨x, ⟨u.symm⟩⟩

end Main

end TensorCat
