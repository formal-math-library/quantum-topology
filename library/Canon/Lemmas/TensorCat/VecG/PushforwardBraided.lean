/-
Graded vector spaces in the matrix model: centralizers and the Müger centre for the braiding
of an abelian 3-cocycle, and the braided functor induced by a homomorphism of groups.
-/
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.TensorCat.Centralizer

/-!
# Centralizers in the braided category `Vec_G^(ω,c)`

For an abelian 3-cocycle `ζ = (ω, c)` the double braiding of two objects of
`VecG k (toCocycle ζ)` multiplies the basis vector `(i, j)` by the scalar
`c (deg i) (deg j) * c (deg j) (deg i)`. So centralizers are read off from the degrees.

* `TensorCat.VecG.centralize_iff`: two objects centralize each other exactly when all these
  scalars are `1`.
* `TensorCat.VecG.mugerCenter_iff`: an object is transparent exactly when the degrees of its
  basis vectors lie in the radical of the pairing `c g h * c h g`.
* `TensorCat.VecG.hasTrivialMugerCenter_iff`: the Müger centre is trivial exactly when this
  pairing is non-degenerate.
* `TensorCat.VecG.subsingleton_of_braiding_self_eq_id`,
  `TensorCat.VecG.braid_self_eq_one_of_braiding_self_eq_id`: an object with trivial
  self-braiding is one-dimensional or zero, and its degree `g` has `c g g = 1`.
* `TensorCat.VecG.not_exists_transparent_fermion`: if `c g g = 1` on the radical, no
  transparent object has self-braiding `-𝟙` and tensor square the unit object.
-/

universe u v v₁ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section UnitSum

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- Numbering the basis of an object all of whose basis vectors have degree `1` identifies
it with the basis of a direct sum of copies of the unit object. -/
theorem degPreserving_sigmaUnit (X : VecG k ω) (h : ∀ i, X.deg i = 1) :
    Obj.DegPreserving X (sigmaObj fun _ : Fin (Fintype.card X.ι) => 𝟙_ (VecG k ω))
      ((Fintype.equivFin X.ι).trans (Equiv.sigmaPUnit (Fin (Fintype.card X.ι))).symm) :=
  fun i => (h i).symm

/-- An object all of whose basis vectors have degree `1` is a direct sum of copies of the
unit object. -/
theorem exists_bicone_unit (X : VecG k ω) (h : ∀ i, X.deg i = 1) :
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ (VecG k ω))),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨Fintype.card X.ι, sigmaBicone _, ⟨sigmaIsBilimit _⟩,
    ⟨monoIso _ (degPreserving_sigmaUnit X h) (fun _ => 1)⟩⟩

/-- An object isomorphic to a direct sum of copies of the unit object has all its basis
vectors in degree `1`. -/
theorem deg_eq_one_of_iso_bicone_unit [Nontrivial k] {X : VecG k ω} {n : ℕ}
    {b : Bicone (fun _ : Fin n => 𝟙_ (VecG k ω))} (hb : b.IsBilimit) (e : X ≅ b.pt)
    (i : X.ι) : X.deg i = 1 := by
  obtain ⟨j, hj⟩ := exists_deg_eq_of_iso
    ((IsLimit.conePointUniqueUpToIso (sigmaIsBilimit _).isLimit hb.isLimit) ≪≫ e.symm) i
  exact hj.symm

end UnitSum

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

section Centralizer

/-- Two objects centralize each other exactly when the double braiding scalars of the
degrees of their basis vectors are all `1`. -/
theorem centralize_iff (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    Centralize X Y ↔
      ∀ (i : X.ι) (j : Y.ι), ζ.1.2 (X.deg i) (Y.deg j) * ζ.1.2 (Y.deg j) (X.deg i) = 1 := by
  unfold Centralize
  rw [double_braiding_eq]
  refine (mono_refl_eq_id_iff (X ⊗ Y) _).trans ⟨fun h i j => Units.ext (h (i, j)), ?_⟩
  intro h
  rintro ⟨i, j⟩
  change ((ζ.1.2 (X.deg i) (Y.deg j) * ζ.1.2 (Y.deg j) (X.deg i) : kˣ) : k) = 1
  rw [h, Units.val_one]

/-- If the double braiding of two objects is a scalar, that scalar is the double braiding
scalar of the degrees of any two of their basis vectors. -/
theorem pairing_eq_of_double_braiding_eq_smul (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    {c : k} (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) (i : X.ι) (j : Y.ι) :
    ((ζ.1.2 (X.deg i) (Y.deg j) * ζ.1.2 (Y.deg j) (X.deg i) : kˣ) : k) = c := by
  rw [double_braiding_eq] at h
  have h1 := congrArg (fun f => mat f (i, j) (i, j)) h
  simp only [mat_mono_apply, mat_smul_apply, mat_id_apply_self, mul_one] at h1
  exact (if_pos rfl).symm.trans h1

/-- The double braiding of the one-dimensional objects of degrees `g` and `h` is the scalar
`c g h * c h g`. -/
theorem double_braiding_single (g h : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k _ h)).hom ≫
        (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) h) (single k _ g)).hom =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) • 𝟙 (single k _ g ⊗ single k _ h) := by
  rw [double_braiding_eq]
  apply hom_ext
  intro p q
  rw [mat_mono_apply, mat_smul_apply, mat_id_apply]
  by_cases hpq : p = q
  · exact (if_pos hpq).trans (by rw [if_pos hpq, mul_one])
  · exact (if_neg hpq).trans (by rw [if_neg hpq, mul_zero])

/-- An object centralizes a class of objects exactly when the degrees of its basis vectors
pair trivially with the degrees of the basis vectors of the objects of the class. -/
theorem centralizer_iff (P : ObjectProperty (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    centralizer P X ↔
      ∀ Y, P Y → ∀ (i : X.ι) (j : Y.ι),
        ζ.1.2 (X.deg i) (Y.deg j) * ζ.1.2 (Y.deg j) (X.deg i) = 1 :=
  forall₂_congr fun Y _ => centralize_iff X Y

/-- An object is transparent exactly when the degrees of its basis vectors pair trivially
with every element of the group. -/
theorem mugerCenter_iff (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) X ↔
      ∀ (i : X.ι) (g : G), ζ.1.2 (X.deg i) g * ζ.1.2 g (X.deg i) = 1 := by
  unfold mugerCenter
  rw [centralizer_iff]
  constructor
  · intro h i g
    exact h (single k (mulAbelianCocycles₃.toCocycle ζ) g) trivial i PUnit.unit
  · intro h Y _ i j
    exact h i (Y.deg j)

/-- If the double braiding pairing is non-degenerate, the Müger centre is trivial. -/
theorem hasTrivialMugerCenter
    (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) :
    HasTrivialMugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
  intro X hX
  rw [mugerCenter_iff] at hX
  exact exists_bicone_unit X (fun i => hζ _ (hX i))

/-- Over a non-trivial ring the Müger centre is trivial exactly when the double braiding
pairing is non-degenerate. -/
theorem hasTrivialMugerCenter_iff [Nontrivial k] :
    HasTrivialMugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  refine ⟨fun hC g hg => ?_, hasTrivialMugerCenter⟩
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ :=
    hC (single k (mulAbelianCocycles₃.toCocycle ζ) g) ((mugerCenter_iff _).2 fun _ h => hg h)
  exact deg_eq_one_of_iso_bicone_unit hb e PUnit.unit

/-- For the trivial abelian 3-cocycle every object is transparent. -/
theorem mugerCenter_one :
    mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) =
      ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  exact (mugerCenter_iff X).2 fun _ _ => mul_one _

/-- For the trivial abelian 3-cocycle on a non-trivial group the Müger centre is not
trivial: the one-dimensional objects of non-trivial degree are transparent. -/
theorem not_hasTrivialMugerCenter_one [Nontrivial k] [Nontrivial G] :
    ¬ HasTrivialMugerCenter
      (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) := by
  rw [hasTrivialMugerCenter_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g (fun _ => mul_one _))

end Centralizer

section SelfBraiding

/-- The entry of the braiding at a pair of basis vectors and the exchanged pair. -/
theorem mat_braiding_hom_swap (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (i : X.ι)
    (j : Y.ι) : mat (β_ X Y).hom (i, j) (j, i) = (ζ.1.2 (X.deg i) (Y.deg j) : k) := by
  rw [mat_braiding_hom]
  exact if_pos rfl

/-- An object with trivial self-braiding has at most one basis vector. -/
theorem subsingleton_of_braiding_self_eq_id [Nontrivial k]
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    Subsingleton X.ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have h1 := mat_braiding_hom_swap X X i j
  have h2 : mat (𝟙 (X ⊗ X)) (i, j) (j, i) = 0 :=
    mat_id_apply_ne (X ⊗ X) (fun h3 => hij (congrArg Prod.fst h3))
  rw [h, h2] at h1
  exact Units.ne_zero _ h1.symm

/-- The braiding scalars `c g g` of the degrees `g` of the basis vectors of an object with
trivial self-braiding are `1`. -/
theorem braid_self_eq_one_of_braiding_self_eq_id
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (h : (β_ X X).hom = 𝟙 (X ⊗ X)) (i : X.ι) :
    ζ.1.2 (X.deg i) (X.deg i) = 1 := by
  have h1 := mat_braiding_hom_swap X X i i
  have h2 : mat (𝟙 (X ⊗ X)) (i, i) (i, i) = 1 := mat_id_apply_self (X ⊗ X) (i, i)
  rw [h, h2] at h1
  exact Units.ext h1.symm

/-- If `2 ≠ 0` and every element `g` of the radical of the double braiding pairing has
`c g g = 1`, there is no transparent fermion: no transparent object `X` with self-braiding
`-𝟙` and `X ⊗ X` isomorphic to the unit object. -/
theorem not_exists_transparent_fermion (h2 : (2 : k) ≠ 0)
    (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → ζ.1.2 g g = 1) :
    ¬ ∃ X : VecG k (mulAbelianCocycles₃.toCocycle ζ),
      mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) X ∧
        (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ _) := by
  rintro ⟨X, hX, hβ, ⟨e⟩⟩
  have : Nontrivial k := ⟨⟨2, 0, h2⟩⟩
  obtain ⟨⟨i, -⟩, -⟩ := exists_deg_eq_of_iso e PUnit.unit
  have h1 := mat_braiding_hom_swap X X i i
  have h3 : mat (-𝟙 (X ⊗ X)) (i, i) (i, i) = -1 := by
    rw [mat_neg_apply, mat_id_apply_self]
  rw [hβ, hζ _ ((mugerCenter_iff X).1 hX i), Units.val_one, h3] at h1
  apply h2
  linear_combination -h1

end SelfBraiding

end VecG

end TensorCat

/-!
## Change of group for the braided category `Vec_G^(ω,c)`

A homomorphism of abelian groups `φ : H →* G` that carries an abelian 3-cocycle of `G` back
to an abelian 3-cocycle of `H` gives a braided monoidal functor between the categories of
graded vector spaces (`TensorCat.VecG.pushforward`).

* `TensorCat.VecG.AbelianCocycleHom ζH ζG`: such a homomorphism.
* instance `(pushforward φ.toCocycleHom).Braided`.
* `TensorCat.VecG.centralizer_map_mugerCenter_eq`: the centralizer of the image of the
  Müger centre is the essential image of the functor, when the range of `φ` is the
  orthogonal of the image of the radical of the pairing of `H`.
* `TensorCat.VecG.AbelianCocycleHom.ofSubsingleton`: the inclusion of a trivial group; the
  centralizer of its image is everything, so it is a braided full embedding that is not
  minimal when `G` is not trivial.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {H : Type v₁} [CommGroup H] {G : Type v₂} [CommGroup G]

/-- A homomorphism of abelian groups compatible with abelian 3-cocycles: both components of
the abelian 3-cocycle of the target, restricted along the homomorphism, are those of the
source. -/
structure AbelianCocycleHom (ζH : mulAbelianCocycles₃ H kˣ) (ζG : mulAbelianCocycles₃ G kˣ)
    extends CocycleHom (mulAbelianCocycles₃.toCocycle ζH) (mulAbelianCocycles₃.toCocycle ζG)
    where
  map_braid : ∀ a b : H, ζG.1.2 (toMonoidHom a) (toMonoidHom b) = ζH.1.2 a b

variable {ζH : mulAbelianCocycles₃ H kˣ} {ζG : mulAbelianCocycles₃ G kˣ}
  (φ : AbelianCocycleHom ζH ζG)

/-- The change of group functor is compatible with the braidings. -/
theorem push_braided (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζH)) :
    (pushμ φ.toCocycleHom X Y).hom ≫
        pushMap (mulAbelianCocycles₃.toCocycle ζG) φ.toMonoidHom (β_ X Y).hom =
      (β_ (pushObj (mulAbelianCocycles₃.toCocycle ζG) φ.toMonoidHom X)
          (pushObj (mulAbelianCocycles₃.toCocycle ζG) φ.toMonoidHom Y)).hom ≫
        (pushμ φ.toCocycleHom Y X).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, braiding_hom_eq, braiding_hom_eq, pushMap_mono,
    mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y⟩
  rw [one_mul, mul_one]
  exact congrArg Units.val (φ.map_braid (X.deg x) (Y.deg y)).symm

/-- The change of group functor of a homomorphism compatible with abelian 3-cocycles is
braided. -/
instance pushforward_braided : (pushforward φ.toCocycleHom).Braided where
  braided X Y := push_braided φ X Y

section Centralizer

variable [Nontrivial k]

/-- An object centralizes the image of the Müger centre under a change of group functor
exactly when the degrees of its basis vectors pair trivially with the image of the radical
of the pairing of the source group. -/
theorem centralizer_map_mugerCenter_iff (X : VecG k (mulAbelianCocycles₃.toCocycle ζG)) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζH))).map
        (pushforward φ.toCocycleHom)) X ↔
      ∀ (i : X.ι) (h : H), (∀ h' : H, ζH.1.2 h h' * ζH.1.2 h' h = 1) →
        ζG.1.2 (X.deg i) (φ.toMonoidHom h) * ζG.1.2 (φ.toMonoidHom h) (X.deg i) = 1 := by
  rw [centralizer_iff]
  constructor
  · intro hX i h hh
    exact hX ((pushforward φ.toCocycleHom).obj (single k (mulAbelianCocycles₃.toCocycle ζH) h))
      (ObjectProperty.prop_map_obj _ _ ((mugerCenter_iff _).2 fun _ g => hh g)) i PUnit.unit
  · rintro hX Y ⟨Z, hZ, ⟨e⟩⟩ i j
    obtain ⟨l, hl⟩ := exists_deg_eq_of_iso e j
    rw [← hl]
    exact hX i (Z.deg l) ((mugerCenter_iff _).1 hZ l)

/-- The centralizer of the image of the Müger centre under a change of group functor is
the essential image of the functor, if the range of the homomorphism is the orthogonal of
the image of the radical. -/
theorem centralizer_map_mugerCenter_eq
    (hφ : ∀ g : G, (∀ h : H, (∀ h' : H, ζH.1.2 h h' * ζH.1.2 h' h = 1) →
      ζG.1.2 g (φ.toMonoidHom h) * ζG.1.2 (φ.toMonoidHom h) g = 1) ↔
        g ∈ Set.range φ.toMonoidHom) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζH))).map
        (pushforward φ.toCocycleHom)) = (pushforward φ.toCocycleHom).essImage := by
  ext X
  rw [centralizer_map_mugerCenter_iff, essImage_pushforward_iff]
  exact forall_congr' fun i => hφ (X.deg i)

end Centralizer

section Trivial

variable [Subsingleton H] (ζH) (ζG)

/-- The inclusion of a trivial group is compatible with any two abelian 3-cocycles. -/
def AbelianCocycleHom.ofSubsingleton : AbelianCocycleHom ζH ζG where
  toMonoidHom := 1
  map_cocycle a b c := by
    rw [Subsingleton.elim a 1, Subsingleton.elim b 1, Subsingleton.elim c 1]
    exact ζG.2.1.map_one_one_one.trans ζH.2.1.map_one_one_one.symm
  map_braid a b := by
    rw [Subsingleton.elim a 1, Subsingleton.elim b 1]
    exact ζG.2.quad_one.trans ζH.2.quad_one.symm

/-- The change of group functor from the category of a trivial group is full. -/
theorem pushforward_full_ofSubsingleton :
    (pushforward (AbelianCocycleHom.ofSubsingleton ζH ζG).toCocycleHom).Full :=
  pushforward_full _ (fun _ _ _ => Subsingleton.elim _ _)

/-- Every object centralizes the image of the category of a trivial group. -/
theorem centralizer_map_mugerCenter_ofSubsingleton [Nontrivial k] :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζH))).map
      (pushforward (AbelianCocycleHom.ofSubsingleton ζH ζG).toCocycleHom)) = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  rw [centralizer_map_mugerCenter_iff]
  intro i h _
  exact ζG.2.pairing_one_right (X.deg i)

/-- When `G` is not trivial, the image of the category of a trivial group is not
everything: the one-dimensional objects of non-trivial degree are not in it. -/
theorem essImage_pushforward_ofSubsingleton_ne_top [Nontrivial k] [Nontrivial G] :
    (pushforward (AbelianCocycleHom.ofSubsingleton ζH ζG).toCocycleHom).essImage ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : (pushforward (AbelianCocycleHom.ofSubsingleton ζH ζG).toCocycleHom).essImage
      (single k (mulAbelianCocycles₃.toCocycle ζG) g) := by
    rw [h]
    trivial
  rw [essImage_pushforward_iff] at h1
  obtain ⟨a, ha⟩ := h1 PUnit.unit
  exact hg ha.symm

end Trivial

end VecG

end TensorCat
