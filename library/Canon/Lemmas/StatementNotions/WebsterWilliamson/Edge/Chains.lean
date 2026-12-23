import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Coordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Cube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Maps

/-!
# The Koszul complexes of the linear stack of a closed braid

Let an object `P J` of an abelian category be given for every set `J` of coordinates, for example
the functions on the linear subspace where they vanish, and coefficients `L I` for every set `I` of
letters. Suppose that the maps from `P J` to `L I` form a polynomial ring, that restriction
multiplies with the characters of the coordinates, and that an endomorphism of `P` acts on the maps
of each degree by a scalar. At every vertex of the cube of a closed braid, the functions that vanish
on the loci then have a tower of long exact sequences whose layers are the Koszul chains.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.lociComplex`: the functions on the intersections with loci.
* `StatementNotions.WebsterWilliamson.Edge.mapsEquiv`: the maps from its terms are the Koszul chains.
* `StatementNotions.WebsterWilliamson.Edge.OpenMaps`: the groups of the open part at a vertex.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_openClasses`: the generalised eigenspaces of the
  groups of the open part are the homology of the Koszul complexes.
-/

universe w' v u

open CategoryTheory Limits MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

section Complex

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]

/-- The union of a set of coordinates with loci. -/
def withLoci : Finset (Coordinate w) ⥤ Finset (Index w) ⥤ Finset (Coordinate w) where
  obj J := Monotone.functor (f := fun B => J ∪ B.biUnion locus) fun _ _ h =>
    Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ h)
  map h := { app B := homOfLE (Finset.union_subset_union_left (leOfHom h)) }

/-- The complex of the functions on a linear subspace and on its intersections with the loci. -/
def lociComplex (P : Finset (Coordinate w) ⥤ A) : Finset (Coordinate w) ⥤ CochainComplex A ℤ :=
  withLoci ⋙ (Functor.whiskeringRight _ _ _).obj P ⋙ cubeComplex

/-- A map of functions as a map of complexes. -/
def lociComplexMap {P Q : Finset (Coordinate w) ⥤ A} (t : P ⟶ Q) : lociComplex P ⟶ lociComplex Q :=
  Functor.whiskerLeft withLoci (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map t)
    cubeComplex)

variable {P Q : Finset (Coordinate w) ⥤ A}

/-- The functions on an intersection with loci as part of the complex. -/
def toLoci (P : Finset (Coordinate w) ⥤ A) (J : Finset (Coordinate w)) {B : Finset (Index w)}
    {p : ℤ} (h : (B.card : ℤ) = p) :
    P.obj (J ∪ B.biUnion locus) ⟶ ((lociComplex P).obj J).X p :=
  toLayer (withLoci.obj J ⋙ P) le_rfl h

theorem union_biUnion_le {J J' : Finset (Coordinate w)} (h : J ≤ J') {B B' : Finset (Index w)}
    (h' : B ≤ B') : J ∪ B.biUnion locus ≤ J' ∪ B'.biUnion locus :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ h')

/-- The differential adds a locus. -/
theorem toLoci_d (J : Finset (Coordinate w)) {B : Finset (Index w)} {p p' : ℤ}
    (h : (B.card : ℤ) = p) (hp : p + 1 = p') :
    toLoci P J h ≫ ((lociComplex P).obj J).d p p' = ∑ b, if hb : b ∉ B then
      edgeSign b B • P.map (homOfLE (union_biUnion_le le_rfl (Finset.subset_insert b B))) ≫
        toLoci P J (hp ▸ card_insert_layer ⟨B, h⟩ hb) else 0 := by
  refine (toLayer_cubeD (withLoci.obj J ⋙ P) le_rfl h hp).trans (Finset.sum_congr rfl fun b _ => ?_)
  by_cases hb : b ∉ B
  · rw [dif_pos hb, dif_pos hb]
    exact congrArg _ (map_toLayer (withLoci.obj J ⋙ P) (Finset.subset_insert b B) le_rfl
      (hp ▸ card_insert_layer ⟨B, h⟩ hb)).symm
  · rw [dif_neg hb, dif_neg hb]
    rfl

theorem toLoci_map {J J' : Finset (Coordinate w)} (hJ : J ≤ J') {B : Finset (Index w)} {p : ℤ}
    (h : (B.card : ℤ) = p) : toLoci P J h ≫ ((lociComplex P).map (homOfLE hJ)).f p =
      P.map (homOfLE (union_biUnion_le hJ le_rfl)) ≫ toLoci P J' h :=
  toLayer_map (Functor.whiskerRight (withLoci.map (homOfLE hJ)) P) le_rfl h

theorem toLoci_lociComplexMap (t : P ⟶ Q) (J : Finset (Coordinate w)) {B : Finset (Index w)} {p : ℤ}
    (h : (B.card : ℤ) = p) :
    toLoci P J h ≫ ((lociComplexMap t).app J).f p = t.app _ ≫ toLoci Q J h :=
  toLayer_map (Functor.whiskerLeft (withLoci.obj J) t) le_rfl h

theorem isZero_lociComplex (P : Finset (Coordinate w) ⥤ A) (J : Finset (Coordinate w)) (p : ℕ)
    (hp : (w.length + 1) * n + 1 ≤ p) : IsZero (((lociComplex P).obj J).X p) := by
  refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun B => ?_)
  have h := B.1.card_le_univ
  have h' := B.2
  simp at h
  omega

end Complex

variable {K : Type} [CommRing K]

/-- The chains as families of polynomials. -/
def chainsEquiv (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ) :
    (∀ B : Layer ((w.length + 1) * n) p, weightedHomogeneousSubmodule K
      (fun _ : Fin (w.length + 1) × Fin n => (2 : ℤ)) (s - 2 * halfWeight w T B.1)) ≃ₗ[K]
      chains K w T p s where
  toFun y := ⟨fun B => if h : (B.card : ℤ) = p then (y ⟨B, h⟩).1 else 0, by
    refine Submodule.mem_pi.2 fun B _ => ?_
    by_cases h : (B.card : ℤ) = p
    · rw [dif_pos h, if_pos (Nat.cast_injective h)]
      exact (y ⟨B, h⟩).2
    · rw [dif_neg h]
      exact Submodule.zero_mem _⟩
  map_add' y z := by
    ext1
    funext B
    by_cases h : B.card = p <;> simp [h]
  map_smul' c y := by
    ext1
    funext B
    by_cases h : B.card = p <;> simp [h]
  invFun f B := ⟨f.1 B.1, by
    have h := Submodule.mem_pi.1 f.2 B.1 (Set.mem_univ _)
    rwa [if_pos (Nat.cast_injective B.2)] at h⟩
  left_inv y := by
    funext B
    ext1
    exact dif_pos B.2
  right_inv f := by
    ext1
    funext B
    by_cases h : (B.card : ℤ) = p
    · exact dif_pos h
    · have h' := Submodule.mem_pi.1 f.2 B (Set.mem_univ _)
      rw [if_neg fun h' => h (by rw [h'])] at h'
      exact (dif_neg h).trans h'.symm

theorem chainsEquiv_apply {T : Finset (Fin w.length)} {p : ℕ} {s : ℤ}
    (y : ∀ B : Layer ((w.length + 1) * n) p, weightedHomogeneousSubmodule K
      (fun _ : Fin (w.length + 1) × Fin n => (2 : ℤ)) (s - 2 * halfWeight w T B.1))
    {B : Finset (Index w)} (h : (B.card : ℤ) = p) : (chainsEquiv T p s y).1 B = (y ⟨B, h⟩).1 :=
  dif_pos h

theorem chains_apply_eq_zero {T : Finset (Fin w.length)} {p : ℕ} {s : ℤ} (f : chains K w T p s)
    {B : Finset (Index w)} (h : B.card ≠ p) : f.1 B = 0 := by
  have h' := Submodule.mem_pi.1 f.2 B (Set.mem_univ _)
  rwa [if_neg h] at h'

theorem diff_apply (T : Finset (Fin w.length)) (f : Finset (Index w) → Poly K w)
    (B : Finset (Index w)) : diff K w T f B =
      ∑ b ∈ Bᶜ, edgeSign b B • (relation K w T b * f (insert b B)) :=
  Finset.sum_congr rfl fun b _ => by
    rw [Finset.filter_insert, if_neg (lt_irrefl b), edgeSign, LinearMap.mulLeft_apply]

theorem cross_apply (a : Fin w.length) (f : Finset (Index w) → Poly K w) (B : Finset (Index w)) :
    cross K a f B = (if special a ∈ B ↔ (w.get a).2 then 1 else character K a) * f B := by
  rw [cross, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  split
  · exact (one_mul _).symm
  · rfl

section Stack

variable {A : Type u} [Category.{v} A] [Abelian A] [HasFiniteBiproducts A]
  [HasDerivedCategory.{w'} A] {R : Type} [CommRing R] [Linear R A] [Algebra R K]
  {P : Finset (Coordinate w) ⥤ A} {L : Finset (Fin w.length) ⥤ DerivedCategory A}
  (e : ∀ J I (a : ℤ), Maps R K (P.obj J) (L.obj I) a ≃ₗ[K]
    weightedHomogeneousSubmodule K (fun _ : Fin (w.length + 1) × Fin n => (2 : ℤ))
      (a - 2 * (J \ I.map .inr).card))

theorem maps_ext {J : Finset (Coordinate w)} {p : ℤ} {E : DerivedCategory A} {s : ℤ}
    {x y : Maps R K (((lociComplex P).obj J).X p) E s}
    (h : ∀ (B : Finset (Index w)) (h : (B.card : ℤ) = p),
      Maps.map (toLoci P J h) (𝟙 E) s x = Maps.map (toLoci P J h) (𝟙 E) s y) : x = y := by
  refine (Maps.biproductEquiv R K E s (fun B : Layer ((w.length + 1) * n) p =>
    P.obj (J ∪ B.1.biUnion locus))).injective (funext fun B => ?_)
  have h' := h B.1 B.2
  rwa [toLoci, toLayer_le_refl] at h'

/-- The maps from a term of the complex of a vertex are the Koszul chains. -/
def mapsEquiv (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ) :
    Maps R K (((lociComplex P).obj (support T)).X p) (L.obj (restriction T)) s ≃ₗ[K]
      chains K w T p s :=
  Maps.biproductEquiv R K _ s (fun B : Layer ((w.length + 1) * n) p =>
      P.obj (support T ∪ B.1.biUnion locus)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun B => e _ _ s ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [card_sdiff_restriction])) ≪≫ₗ chainsEquiv T p s

theorem mapsEquiv_apply (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ)
    (x : Maps R K (((lociComplex P).obj (support T)).X p) (L.obj (restriction T)) s)
    {B : Finset (Index w)} (h : (B.card : ℤ) = p) :
    (mapsEquiv e T p s x).1 B = (e (support T ∪ B.biUnion locus) (restriction T) s (Maps.map
      (toLoci P (support T) h) (𝟙 _) s x)).1 := by
  refine (chainsEquiv_apply _ h).trans ?_
  rw [toLoci, toLayer_le_refl (withLoci.obj (support T) ⋙ P) ⟨B, h⟩]
  rfl

variable (heP : ∀ {J J'} (h : J ≤ J') I a x, (e J I a (Maps.map (P.map (homOfLE h)) (𝟙 _) a x)).1 =
      (∏ j ∈ (J' \ J) \ I.map .inr, coordinateCharacter K j) * (e J' I a x).1)
    (heL : ∀ J {I I'} (h : I ≤ I') a x, (e J I' a (Maps.map (𝟙 _) (L.map (homOfLE h)) a x)).1 =
      (∏ i ∈ I' \ I with .inr i ∈ J, character K i) * (e J I a x).1)

include heP in
/-- The differential of the complex of a vertex gives the Koszul differential. -/
theorem mapsEquiv_d (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ)
    (x : Maps R K (((lociComplex P).obj (support T)).X (p + 1 : ℕ)) (L.obj (restriction T)) s) :
    (mapsEquiv e T p s (Maps.map (((lociComplex P).obj (support T)).d p (p + 1 : ℕ)) (𝟙 _) s x)).1 =
      diff K w T (mapsEquiv e T (p + 1) s x).1 := by
  funext B
  by_cases h : B.card = p
  · have h' : (B.card : ℤ) = p := by rw [h]
    rw [mapsEquiv_apply e T p s _ h', ← Maps.map_comp_left, toLoci_d _ h' (by simp),
      Maps.map_sum_left, map_sum, AddSubmonoidClass.coe_finsetSum, diff_apply]
    refine (Finset.sum_subset (Finset.subset_univ Bᶜ) fun b _ hb => ?_).symm.trans
      (Finset.sum_congr rfl fun b hb => ?_)
    · rw [dif_neg (by simpa using hb), Maps.map_zero_left, map_zero]
      rfl
    · have hb' := Finset.mem_compl.1 hb
      rw [dif_pos hb', Maps.map_zsmul_left, map_zsmul, Maps.map_comp_left]
      refine congrArg (edgeSign b B • ·) ((heP _ _ s _).trans ?_)
      rw [prod_sdiff_restriction K T hb', mapsEquiv_apply]
  · rw [chains_apply_eq_zero _ h]
    refine (Finset.sum_eq_zero fun b hb => ?_).symm
    rw [chains_apply_eq_zero, map_zero, smul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hb)]
    omega

include heP heL in
/-- The maps of the crossings are those of the Koszul complexes. -/
theorem mapsEquiv_cross {T : Finset (Fin w.length)} {a : Fin w.length} (ha : a ∈ T) (p : ℕ) (s : ℤ)
    (x : Maps R K (((lociComplex P).obj (support (T.erase a))).X p)
      (L.obj (restriction (T.erase a))) s) :
    (mapsEquiv e T p s (Maps.map (((lociComplex P).map
      (homOfLE (support_le_support_erase T a))).f p) (L.map (homOfLE
        (restriction_erase_le_restriction T a))) s x)).1 =
      cross K a (mapsEquiv e (T.erase a) p s x).1 := by
  funext B
  rw [cross_apply]
  by_cases h : B.card = p
  · have h' : (B.card : ℤ) = p := by rw [h]
    rw [mapsEquiv_apply e T p s _ h', Maps.map_map, toLoci_map, Category.comp_id,
      ← Category.id_comp (P.map _ ≫ _), ← Category.id_comp (L.map _), ← Maps.map_map,
      Maps.map_comp_left, heL, heP, ← mul_assoc, prod_cross K ha, mapsEquiv_apply]
  · rw [chains_apply_eq_zero _ h, chains_apply_eq_zero _ h, mul_zero]

end Stack

section Tower

variable {A : Type u} [Category.{v} A] [Abelian A] [HasFiniteBiproducts A]
  [HasDerivedCategory.{w'} A] {R : Type} [CommRing R] [Linear R A] {K : Type} [Field K]
  [Algebra R K] [Module.Flat R K]
  {P : Finset (Coordinate w) ⥤ A} {L : Finset (Fin w.length) ⥤ DerivedCategory A} {t : P ⟶ P}
  (hP : ∀ J (p : ℤ), 0 < p → ((lociComplex P).obj J).ExactAt p)
  {μ : ℤ → K} (hμ : Function.Injective μ)
  (ht : ∀ J I a (x : Maps R K (P.obj J) (L.obj I) a), Maps.map (t.app J) (𝟙 _) a x = μ a • x)

omit [Module.Flat R K] in
include ht in
theorem map_lociComplexMap (J : Finset (Coordinate w)) (I : Finset (Fin w.length)) (p : ℕ) (a : ℤ)
    (x : Maps R K (((lociComplex P).obj J).X p) (L.obj I) a) :
    Maps.map (((lociComplexMap t).app J).f p) (𝟙 _) a x = μ a • x := by
  refine maps_ext fun B h => ?_
  rw [← Maps.map_comp_left, toLoci_lociComplexMap, Maps.map_comp_left, ht, map_smul]

variable (R K P L) in
/-- The groups of degree `s` of the open part at a vertex: the maps from the functions that vanish
on the loci. -/
abbrev OpenMaps (s : ℤ) (T : Finset (Fin w.length)) : Type w' :=
  Maps R K (((lociComplex P).obj (support T)).cycles 0) (L.obj (restriction T)) s

variable (R K L t) in
/-- The Frobenius operator on the groups of the open part. -/
def openOperator (s : ℤ) (T : Finset (Fin w.length)) : Module.End K (OpenMaps R K P L s T) :=
  Maps.map (HomologicalComplex.cyclesMap ((lociComplexMap t).app (support T)) 0) (𝟙 _) s

variable (R K P L) in
/-- The maps of the crossings on the groups of the open part. -/
def openCross (s : ℤ) (T : Finset (Fin w.length)) (a : Fin w.length) :
    OpenMaps R K P L s (T.erase a) →ₗ[K] OpenMaps R K P L s T :=
  Maps.map (HomologicalComplex.cyclesMap
    ((lociComplex P).map (homOfLE (support_le_support_erase T a))) 0)
    (L.map (homOfLE (restriction_erase_le_restriction T a))) s

/-- The tower of the open part at a vertex. -/
def openTower (T : Finset (Fin w.length)) : LayeredTower.{0, w'} K :=
  layeredTower (hP (support T)) (isZero_lociComplex P (support T)) hμ
    (map_lociComplexMap ht (support T) (restriction T))

/-- The maps of the crossings between the towers. -/
def openTowerHom (T : Finset (Fin w.length)) (a : Fin w.length) :
    (openTower hP hμ ht (T.erase a)).Hom (openTower hP hμ ht T) :=
  layeredTowerHom _ _ _ _ hμ _ _ (f := (lociComplex P).map (homOfLE (support_le_support_erase T a)))
    ((lociComplexMap t).naturality _).symm (L.map (homOfLE (restriction_erase_le_restriction T a)))

variable (e : ∀ J I (a : ℤ), Maps R K (P.obj J) (L.obj I) a ≃ₗ[K]
    weightedHomogeneousSubmodule K (fun _ : Fin (w.length + 1) × Fin n => (2 : ℤ))
      (a - 2 * (J \ I.map .inr).card))
  (heP : ∀ {J J'} (h : J ≤ J') I a x, (e J I a (Maps.map (P.map (homOfLE h)) (𝟙 _) a x)).1 =
    (∏ j ∈ (J' \ J) \ I.map .inr, coordinateCharacter K j) * (e J' I a x).1)
  (heL : ∀ J {I I'} (h : I ≤ I') a x, (e J I' a (Maps.map (𝟙 _) (L.map (homOfLE h)) a x)).1 =
    (∏ i ∈ I' \ I with .inr i ∈ J, character K i) * (e J I a x).1)

include hP hμ ht heP heL in
/-- The classes of the Koszul cycles in the groups of the open part. -/
theorem exists_openClasses (s : ℤ) (p : ℕ) :
    ∃ z : ∀ T, cycles K w T p (s + p) →ₗ[K] (openOperator R K L t s T).maxGenEigenspace (μ (s + p)),
      (∀ T, Function.Surjective (z T)) ∧
      (∀ T x, z T x = 0 ↔ x.1 ∈ boundaries K w T p (s + p)) ∧
      ∀ T a (_ : a ∈ T) (x : cycles K w (T.erase a) p (s + p)) (y : cycles K w T p (s + p)),
        y.1 = cross K a x.1 → openCross R K P L s T a (z (T.erase a) x) = z T y :=
  exists_classes (L := openTower hP hμ ht) (fun _ => rfl) (mapsEquiv e)
    (fun T j s x => (congrArg (fun y => (mapsEquiv e T j s y).1)
      ((Maps.map_comp_left _ _ x).symm.trans (congrArg (fun f => Maps.map f (𝟙 _) s x)
        (HomologicalComplex.toCycles_i _ _ _)))).trans (mapsEquiv_d e heP T j s x))
    (fun T a _ => openTowerHom hP hμ ht T a) (fun _ _ ha => mapsEquiv_cross e heP heL ha) s p

end Tower

end StatementNotions.WebsterWilliamson.Edge
