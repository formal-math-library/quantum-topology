import Canon.Lemmas.MatrixFactorization.Splitting
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Cancelling an invertible block of the differential of a split complex

Maps between two split cochain complexes over a preadditive category are given by matrices of
maps between the summands (`Splitting.ofMat`): the differential is the map with the matrix
`Splitting.mat`, the identity has the matrix `Splitting.delta`, and composition is the product of
matrices as soon as the first matrix is homogeneous.  A matrix that intertwines the matrices of
the differentials gives a chain map (`Splitting.homOfMat`) and a matrix of degree `-1` gives a
homotopy (`Splitting.homotopyOfMat`).

The main result is Gaussian elimination in block form, `Splitting.nonempty_homotopyEquiv_of_cancel`:
if the summands of a split complex `X` are indexed by `K ⊕ (A ⊕ B)` and the block `A → B` of the
matrix of the differential has a two-sided inverse `Ψ`, then `X` is homotopy equivalent to every
complex split over `K` whose matrix is `D_KK - D_KB Ψ D_AK`.  Nothing is asked of the other
blocks, so that several contractible pieces, in different degrees, are removed at once.
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C]

section ofMat

variable {X Y Z : CochainComplex C ℤ} {T K L : Type} [Fintype T] [Fintype K] [Fintype L]
  (S : Splitting X T) (S' : Splitting Y K) (S'' : Splitting Z L)

/-- The map from the term of degree `j` of `X` to the term of degree `j'` of `Y` whose matrix,
with respect to two splittings, is `M`. -/
def ofMat (M : ∀ t k, S.obj t ⟶ S'.obj k) (j j' : ℤ) : X.X j ⟶ Y.X j' :=
  ∑ t, ∑ k, S.π j t ≫ M t k ≫ S'.ι j' k

/-- The map with a sum of two matrices is the sum of the maps. -/
theorem ofMat_add (M N : ∀ t k, S.obj t ⟶ S'.obj k) (j j' : ℤ) :
    S.ofMat S' (fun t k => M t k + N t k) j j' = S.ofMat S' M j j' + S.ofMat S' N j j' := by
  simp only [ofMat, Preadditive.add_comp, Preadditive.comp_add, Finset.sum_add_distrib]

/-- The differential of a split complex is the map with the matrix `S.mat`. -/
theorem d_eq_ofMat (i j : ℤ) (h : i + 1 = j) : X.d i j = S.ofMat S S.mat i j := by
  subst h
  calc X.d i (i + 1) = 𝟙 _ ≫ X.d i (i + 1) := (Category.id_comp _).symm
    _ = ∑ t, S.π i t ≫ S.ι i t ≫ X.d i (i + 1) := by
      rw [← S.sum_π_ι, Preadditive.sum_comp]
      simp only [Category.assoc]
    _ = S.ofMat S S.mat i (i + 1) := by
      unfold ofMat
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [S.ι_d, Preadditive.comp_sum]

/-- The identity of a term of a split complex is the map with the matrix `S.delta`. -/
theorem id_eq_ofMat (j : ℤ) : 𝟙 (X.X j) = S.ofMat S S.delta j j := by
  unfold ofMat
  rw [← S.sum_π_ι j]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · rw [S.delta_self, Category.id_comp]
  · intro t' _ h
    rw [S.delta_of_ne (Ne.symm h), Limits.zero_comp, Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- A matrix between the summands of two splittings is homogeneous of degree `s`: its entries
vanish unless the degree of the target summand is that of the source summand plus `s`. -/
def IsHomogeneous (M : ∀ t k, S.obj t ⟶ S'.obj k) (s : ℤ) : Prop :=
  ∀ t k, S'.deg k ≠ S.deg t + s → M t k = 0

/-- The matrix of the differential is homogeneous of degree `1`. -/
theorem isHomogeneous_mat : S.IsHomogeneous S S.mat 1 :=
  fun _ _ h => S.mat_eq_zero h

variable {S S'} in
/-- A projection, an entry of a homogeneous matrix and the idempotent of the target summand. -/
theorem IsHomogeneous.π_comp_ι_π {M : ∀ t k, S.obj t ⟶ S'.obj k} {s : ℤ}
    (hM : S.IsHomogeneous S' M s) {j j' : ℤ} (hj : j' = j + s) (t : T) (k : K) :
    S.π j t ≫ M t k ≫ S'.ι j' k ≫ S'.π j' k = S.π j t ≫ M t k := by
  by_cases h1 : j = S.deg t
  · by_cases h2 : S'.deg k = S.deg t + s
    · rw [S'.ι_π_self' (by omega), Category.comp_id]
    · rw [hM t k h2, Limits.zero_comp, Limits.comp_zero]
  · rw [S.π_eq_zero j t h1, Limits.zero_comp, Limits.zero_comp]

variable {S S'} in
/-- The composite of the maps with the matrices `M` and `N` is the map with the product matrix,
when `M` is homogeneous. -/
theorem IsHomogeneous.ofMat_comp_ofMat {M : ∀ t k, S.obj t ⟶ S'.obj k} {s : ℤ}
    (hM : S.IsHomogeneous S' M s) (N : ∀ k l, S'.obj k ⟶ S''.obj l) {j j' : ℤ} (hj : j' = j + s)
    (j'' : ℤ) :
    S.ofMat S' M j j' ≫ S'.ofMat S'' N j' j''
      = S.ofMat S'' (fun t l => ∑ k, M t k ≫ N k l) j j'' := by
  unfold ofMat
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hR : ∑ l, S.π j t ≫ (∑ k, M t k ≫ N k l) ≫ S''.ι j'' l
      = ∑ k, ∑ l, S.π j t ≫ M t k ≫ N k l ≫ S''.ι j'' l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]
  rw [hR, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hM.π_comp_ι_π hj t k
    calc (S.π j t ≫ M t k ≫ S'.ι j' k) ≫ S'.π j' k ≫ N k l ≫ S''.ι j'' l
        = (S.π j t ≫ M t k ≫ S'.ι j' k ≫ S'.π j' k) ≫ N k l ≫ S''.ι j'' l := by
          simp only [Category.assoc]
      _ = S.π j t ≫ M t k ≫ N k l ≫ S''.ι j'' l := by
          rw [h, Category.assoc]
  · intro k' _ h
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    calc (S.π j t ≫ M t k ≫ S'.ι j' k) ≫ S'.π j' k' ≫ N k' l ≫ S''.ι j'' l
        = S.π j t ≫ M t k ≫ (S'.ι j' k ≫ S'.π j' k') ≫ N k' l ≫ S''.ι j'' l := by
          simp only [Category.assoc]
      _ = 0 := by
          rw [S'.ι_π_of_ne j' k k' (Ne.symm h), Limits.zero_comp, Limits.comp_zero,
            Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

variable {S S'} in
/-- The chain map between two split complexes with a given matrix, homogeneous of degree `0`,
that intertwines the matrices of the two differentials. -/
def homOfMat (M : ∀ t k, S.obj t ⟶ S'.obj k) (hM : S.IsHomogeneous S' M 0)
    (hc : ∀ t k, ∑ t', S.mat t t' ≫ M t' k = ∑ k', M t k' ≫ S'.mat k' k) : X ⟶ Y where
  f j := S.ofMat S' M j j
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    rw [S'.d_eq_ofMat i j hij', S.d_eq_ofMat i j hij',
      hM.ofMat_comp_ofMat S' S'.mat (by omega : i = i + 0) j,
      S.isHomogeneous_mat.ofMat_comp_ofMat S' M hij'.symm j]
    congr 1
    funext t k
    exact (hc t k).symm

variable {S S'} in
/-- A homotopy between two chain maps `f`, `g` of split complexes from a matrix `H`, homogeneous
of degree `-1`, with `f = D H + H D' + g` on the level of matrices. -/
def homotopyOfMat (f g : X ⟶ Y) (H : ∀ t k, S.obj t ⟶ S'.obj k)
    (hH : S.IsHomogeneous S' H (-1))
    (hfg : ∀ j, f.f j = S.ofMat S' (fun t k => ∑ t', S.mat t t' ≫ H t' k) j j
      + S.ofMat S' (fun t k => ∑ k', H t k' ≫ S'.mat k' k) j j + g.f j) : Homotopy f g where
  hom i j := S.ofMat S' H i j
  zero i j hij := by
    unfold ofMat
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i = S.deg t
    · by_cases h2 : j = S'.deg k
      · rw [hH t k, Limits.zero_comp, Limits.comp_zero]
        intro h
        apply hij
        show j + 1 = i
        omega
      · rw [S'.ι_eq_zero j k h2, Limits.comp_zero, Limits.comp_zero]
    · rw [S.π_eq_zero i t h1, Limits.zero_comp]
  comm j := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j from by simp), hfg j,
      S.d_eq_ofMat j (j + 1) rfl, S'.d_eq_ofMat (j - 1) j (by omega),
      S.isHomogeneous_mat.ofMat_comp_ofMat S' H rfl j,
      hH.ofMat_comp_ofMat S' S'.mat (by omega : j - 1 = j + -1) j]

end ofMat

end Splitting

section cancelData

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]

/-- The data of Gaussian elimination in a preadditive category: an object `T` with an
endomorphism `D` of square zero, written as a direct sum of `K`, `A` and `B` (inclusions `iK`,
`iA`, `iB` and projections `pK`, `pA`, `pB`), and a two-sided inverse `Ψ` of the component
`A → B` of `D`. -/
structure CancelData (T K A B : 𝒟) where
  /-- the inclusion of `K` -/
  iK : K ⟶ T
  /-- the projection onto `K` -/
  pK : T ⟶ K
  /-- the inclusion of `A` -/
  iA : A ⟶ T
  /-- the projection onto `A` -/
  pA : T ⟶ A
  /-- the inclusion of `B` -/
  iB : B ⟶ T
  /-- the projection onto `B` -/
  pB : T ⟶ B
  /-- the endomorphism of square zero -/
  D : T ⟶ T
  /-- the inverse of the component `A → B` of `D` -/
  Ψ : B ⟶ A
  /-- the summand `K` is a retract -/
  iK_pK : iK ≫ pK = 𝟙 K
  /-- the summands `K` and `B` are different -/
  iK_pB : iK ≫ pB = 0
  /-- the summands `A` and `K` are different -/
  iA_pK : iA ≫ pK = 0
  /-- the summands `A` and `B` are different -/
  iA_pB : iA ≫ pB = 0
  /-- the three idempotents add up to the identity -/
  total : pK ≫ iK + pA ≫ iA + pB ≫ iB = 𝟙 T
  /-- the endomorphism squares to zero -/
  D_D : D ≫ D = 0
  /-- `Ψ` is a right inverse of the component `A → B` -/
  Φ_Ψ : iA ≫ D ≫ pB ≫ Ψ = 𝟙 A
  /-- `Ψ` is a left inverse of the component `A → B` -/
  Ψ_Φ : Ψ ≫ iA ≫ D ≫ pB = 𝟙 B

namespace CancelData

attribute [reassoc] iK_pK iK_pB iA_pK iA_pB D_D Φ_Ψ Ψ_Φ

variable {T K A B : 𝒟} (c : CancelData T K A B)

/-- The homotopy of Gaussian elimination: `Ψ` from the summand `B` to the summand `A`. -/
def h : T ⟶ T :=
  c.pB ≫ c.Ψ ≫ c.iA

/-- The idempotent of Gaussian elimination, `1 - D h - h D`. -/
def p : T ⟶ T :=
  𝟙 T - c.D ≫ c.h - c.h ≫ c.D

/-- The homotopy squares to zero. -/
theorem h_h : c.h ≫ c.h = 0 := by
  simp only [h, Category.assoc, c.iA_pB_assoc, Limits.zero_comp, Limits.comp_zero]

/-- The homotopy is a generalised inverse of `D`. -/
theorem h_D_h : c.h ≫ c.D ≫ c.h = c.h := by
  simp only [h, Category.assoc, c.Ψ_Φ_assoc]

/-- The idempotent commutes with `D`. -/
@[reassoc]
theorem p_D : c.p ≫ c.D = c.D ≫ c.p := by
  simp only [p, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp,
    Category.comp_id, c.D_D, c.D_D_assoc, Limits.zero_comp, Limits.comp_zero, sub_zero]

/-- The homotopy followed by the idempotent is zero. -/
theorem h_p : c.h ≫ c.p = 0 := by
  have h1 := c.h_h
  have h2 := c.h_D_h
  simp only [p, Preadditive.comp_sub, Category.comp_id, h2, ← Category.assoc c.h c.h, h1,
    Limits.zero_comp, sub_self]

/-- `1 - D h - h D` is an idempotent. -/
@[reassoc]
theorem p_p : c.p ≫ c.p = c.p := by
  have h1 : c.h ≫ c.D ≫ c.p = 0 := by
    rw [← c.p_D, ← Category.assoc, c.h_p, Limits.zero_comp]
  have h2 : c.p = 𝟙 T - c.D ≫ c.h - c.h ≫ c.D := rfl
  calc c.p ≫ c.p = (𝟙 T - c.D ≫ c.h - c.h ≫ c.D) ≫ c.p := by rw [← h2]
    _ = c.p := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, c.h_p, h1,
        Limits.comp_zero, sub_zero]

/-- The idempotent kills the summand `A`. -/
theorem iA_p : c.iA ≫ c.p = 0 := by
  simp only [p, h, Preadditive.comp_sub, Category.comp_id, Category.assoc, c.Φ_Ψ_assoc,
    c.iA_pB_assoc, Limits.zero_comp, sub_self]

/-- The idempotent has no component in the summand `B`. -/
@[reassoc]
theorem p_pB : c.p ≫ c.pB = 0 := by
  simp only [p, h, Preadditive.sub_comp, Category.id_comp, Category.assoc, c.iA_pB,
    Limits.comp_zero, sub_zero, c.Ψ_Φ, Category.comp_id, sub_self]

/-- The component `K → K` of the idempotent is the identity. -/
theorem iK_p_pK : c.iK ≫ c.p ≫ c.pK = 𝟙 K := by
  simp only [p, h, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    c.iA_pK, c.iK_pB_assoc, c.iK_pK, Limits.zero_comp, Limits.comp_zero, sub_zero]

/-- The idempotent factors through the summand `K`. -/
@[reassoc]
theorem p_pK_iK_p : c.p ≫ c.pK ≫ c.iK ≫ c.p = c.p := by
  have h1 : c.pK ≫ c.iK = 𝟙 T - c.pA ≫ c.iA - c.pB ≫ c.iB := by
    rw [← c.total]
    abel
  rw [← Category.assoc c.pK, h1]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    c.iA_p, c.p_pB_assoc, c.p_p, Limits.zero_comp, Limits.comp_zero, sub_zero]

/-- The component `K → K` of `D p`: the matrix `D_KK - D_KB Ψ D_AK` of the reduced complex. -/
theorem iK_D_p_pK :
    c.iK ≫ c.D ≫ c.p ≫ c.pK
      = c.iK ≫ c.D ≫ c.pK - (c.iK ≫ c.D ≫ c.pB) ≫ c.Ψ ≫ c.iA ≫ c.D ≫ c.pK := by
  simp only [p, h, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    c.D_D_assoc, Limits.zero_comp, sub_zero]

end CancelData

end cancelData

section mat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism of `Mat_ C` is homogeneous of degree `s`, for given degrees of the summands of its
source and of its target: its entries vanish unless the degree goes up by `s`. -/
def MatHomogeneous {M N : Mat_ C} (dM : M.ι → ℤ) (dN : N.ι → ℤ) (f : M ⟶ N) (s : ℤ) : Prop :=
  ∀ i j, dN j ≠ dM i + s → f i j = 0

namespace MatHomogeneous

variable {M N P : Mat_ C} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {dP : P.ι → ℤ}

/-- Degrees add under composition. -/
theorem comp {f : M ⟶ N} {g : N ⟶ P} {s s' s'' : ℤ} (hf : MatHomogeneous dM dN f s)
    (hg : MatHomogeneous dN dP g s') (hs : s'' = s + s') : MatHomogeneous dM dP (f ≫ g) s'' := by
  intro i k hik
  rw [Mat_.comp_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : dN j = dM i + s
  · rw [hg j k (by omega), Limits.comp_zero]
  · rw [hf i j h, Limits.zero_comp]

/-- A difference of homogeneous morphisms of the same degree is homogeneous. -/
theorem sub {f g : M ⟶ N} {s : ℤ} (hf : MatHomogeneous dM dN f s)
    (hg : MatHomogeneous dM dN g s) : MatHomogeneous dM dN (f - g) s := by
  intro i j h
  show f i j - g i j = 0
  rw [hf i j h, hg i j h, sub_zero]

/-- The negative of a homogeneous morphism is homogeneous. -/
theorem neg {f : M ⟶ N} {s : ℤ} (hf : MatHomogeneous dM dN f s) :
    MatHomogeneous dM dN (-f) s := by
  intro i j h
  show -f i j = 0
  rw [hf i j h, neg_zero]

end MatHomogeneous

/-- The identity of `Mat_ C` is homogeneous of degree `0`. -/
theorem matHomogeneous_id (M : Mat_ C) (d : M.ι → ℤ) : MatHomogeneous d d (𝟙 M) 0 := by
  intro i j h
  refine Mat_.id_apply_of_ne M i j ?_
  rintro rfl
  exact h (by omega)

variable {T K : Type} [Fintype T] [Fintype K] (Xo : T → C)

/-- A matrix of maps between two tuples of objects, as a morphism of `Mat_ C`. -/
def matOf {Xo : T → C} {Yo : K → C} (f : ∀ t k, Xo t ⟶ Yo k) :
    (Mat_.mk T Xo : Mat_ C) ⟶ Mat_.mk K Yo :=
  f

/-- The inclusion into a tuple of objects of the tuple of those indexed through `e`: the rows
`e k` of the identity matrix. -/
noncomputable def matIncl (e : K → T) : (Mat_.mk K fun k => Xo (e k) : Mat_ C) ⟶ Mat_.mk T Xo :=
  fun k t => (𝟙 (Mat_.mk T Xo : Mat_ C) : Mat_.mk T Xo ⟶ Mat_.mk T Xo) (e k) t

/-- The projection from a tuple of objects onto the tuple of those indexed through `e`: the
columns `e k` of the identity matrix. -/
noncomputable def matProj (e : K → T) : (Mat_.mk T Xo : Mat_ C) ⟶ Mat_.mk K fun k => Xo (e k) :=
  fun t k => (𝟙 (Mat_.mk T Xo : Mat_ C) : Mat_.mk T Xo ⟶ Mat_.mk T Xo) t (e k)

/-- Composing with the inclusion on the left takes the rows `e k`. -/
theorem matIncl_comp_apply (e : K → T) {N : Mat_ C} (f : (Mat_.mk T Xo : Mat_ C) ⟶ N) (k : K)
    (j : N.ι) : (matIncl Xo e ≫ f) k j = f (e k) j := by
  have h := congrFun (congrFun (Category.id_comp f) (e k)) j
  rw [Mat_.comp_apply] at h ⊢
  exact h

/-- Composing with the projection on the right takes the columns `e k`. -/
theorem comp_matProj_apply (e : K → T) {M : Mat_ C} (f : M ⟶ (Mat_.mk T Xo : Mat_ C)) (i : M.ι)
    (k : K) : (f ≫ matProj Xo e) i k = f i (e k) := by
  have h := congrFun (congrFun (Category.comp_id f) i) (e k)
  rw [Mat_.comp_apply] at h ⊢
  exact h

/-- The entries of the identity matrix at indices in the image of an injective map. -/
theorem id_apply_of_injective {e : K → T} (he : Function.Injective e) (k k' : K) :
    (𝟙 (Mat_.mk T Xo : Mat_ C) : Mat_.mk T Xo ⟶ Mat_.mk T Xo) (e k) (e k')
      = (𝟙 (Mat_.mk K fun k => Xo (e k) : Mat_ C) : Mat_.mk K (fun k => Xo (e k)) ⟶ _) k k' := by
  by_cases h : k = k'
  · subst h
    exact (Mat_.id_apply_self (Mat_.mk T Xo) (e k)).trans
      (Mat_.id_apply_self (Mat_.mk K fun k => Xo (e k)) k).symm
  · exact (Mat_.id_apply_of_ne (Mat_.mk T Xo) (e k) (e k') fun h' => h (he h')).trans
      (Mat_.id_apply_of_ne (Mat_.mk K fun k => Xo (e k)) k k' h).symm

/-- An inclusion followed by its projection is the identity. -/
theorem matIncl_comp_matProj {e : K → T} (he : Function.Injective e) :
    matIncl Xo e ≫ matProj Xo e = 𝟙 _ := by
  ext k k'
  rw [matIncl_comp_apply]
  exact id_apply_of_injective Xo he k k'

/-- An inclusion followed by the projection onto summands with other indices is zero. -/
theorem matIncl_comp_matProj_of_ne {K' : Type} [Fintype K'] {e : K → T} {e' : K' → T}
    (h : ∀ k k', e k ≠ e' k') : matIncl Xo e ≫ matProj Xo e' = 0 := by
  ext k k'
  rw [matIncl_comp_apply]
  exact Mat_.id_apply_of_ne _ _ _ (h k k')

/-- The inclusion of the summands indexed through `e` is homogeneous of degree `0`. -/
theorem matHomogeneous_matIncl (e : K → T) (d : T → ℤ) :
    MatHomogeneous (fun k => d (e k)) d (matIncl Xo e) 0 := by
  intro k t h
  refine Mat_.id_apply_of_ne _ _ _ ?_
  rintro rfl
  exact h (add_zero _).symm

/-- The projection onto the summands indexed through `e` is homogeneous of degree `0`. -/
theorem matHomogeneous_matProj (e : K → T) (d : T → ℤ) :
    MatHomogeneous d (fun k => d (e k)) (matProj Xo e) 0 := by
  intro t k h
  refine Mat_.id_apply_of_ne _ _ _ ?_
  rintro rfl
  exact h (add_zero _).symm

/-- The three blocks of a tuple of objects indexed by `K ⊕ (A ⊕ B)` make up the whole tuple. -/
theorem matProj_comp_matIncl_sum {K A B : Type} [Fintype K] [Fintype A] [Fintype B]
    (Xo : K ⊕ (A ⊕ B) → C) :
    matProj Xo Sum.inl ≫ matIncl Xo Sum.inl
      + matProj Xo (fun a => Sum.inr (Sum.inl a)) ≫ matIncl Xo (fun a => Sum.inr (Sum.inl a))
      + matProj Xo (fun b => Sum.inr (Sum.inr b)) ≫ matIncl Xo (fun b => Sum.inr (Sum.inr b))
      = 𝟙 _ := by
  ext t t'
  have h := congrFun (congrFun (Category.id_comp (𝟙 (Mat_.mk _ Xo : Mat_ C))) t) t'
  rw [Mat_.comp_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc] at h
  exact h

end mat

namespace Splitting

section cancel

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : CochainComplex C ℤ}

/-- The matrix `S.delta` is the identity matrix of `Mat_ C`. -/
theorem delta_eq_id {T : Type} [Fintype T] (S : Splitting X T) (t t' : T) :
    S.delta t t' = (𝟙 (Mat_.mk T S.obj : Mat_ C) : Mat_.mk T S.obj ⟶ Mat_.mk T S.obj) t t' := by
  by_cases h : t = t'
  · subst h
    exact (S.delta_self t).trans (Mat_.id_apply_self (Mat_.mk T S.obj) t).symm
  · exact (S.delta_of_ne h).trans (Mat_.id_apply_of_ne (Mat_.mk T S.obj) t t' h).symm

variable {K A B : Type} [Fintype K] [Fintype A] [Fintype B]
  (S : Splitting X (K ⊕ (A ⊕ B))) (S' : Splitting Y K)

/-- The data of Gaussian elimination, in `Mat_ C`, of a complex split over `K ⊕ (A ⊕ B)` with a
two-sided inverse `Ψ` of the block `A → B` of the matrix of its differential. -/
@[simps]
noncomputable def cancelData
    (Ψ : ∀ (b : B) (a : A), S.obj (Sum.inr (Sum.inr b)) ⟶ S.obj (Sum.inr (Sum.inl a)))
    (hΦΨ : ∀ a a', ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫ Ψ b a'
      = S.delta (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a')))
    (hΨΦ : ∀ b b', ∑ a, Ψ b a ≫ S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b'))
      = S.delta (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b'))) :
    CancelData (Mat_.mk (K ⊕ (A ⊕ B)) S.obj : Mat_ C) (Mat_.mk K fun k => S.obj (Sum.inl k))
      (Mat_.mk A fun a => S.obj (Sum.inr (Sum.inl a)))
      (Mat_.mk B fun b => S.obj (Sum.inr (Sum.inr b))) where
  iK := matIncl S.obj Sum.inl
  pK := matProj S.obj Sum.inl
  iA := matIncl S.obj fun a => Sum.inr (Sum.inl a)
  pA := matProj S.obj fun a => Sum.inr (Sum.inl a)
  iB := matIncl S.obj fun b => Sum.inr (Sum.inr b)
  pB := matProj S.obj fun b => Sum.inr (Sum.inr b)
  D := matOf S.mat
  Ψ := matOf Ψ
  iK_pK := matIncl_comp_matProj S.obj Sum.inl_injective
  iK_pB := matIncl_comp_matProj_of_ne S.obj fun _ _ => Sum.inl_ne_inr
  iA_pK := matIncl_comp_matProj_of_ne S.obj fun _ _ => Sum.inr_ne_inl
  iA_pB := matIncl_comp_matProj_of_ne S.obj fun _ _ h => Sum.inl_ne_inr (Sum.inr_injective h)
  total := matProj_comp_matIncl_sum S.obj
  D_D := by
    ext t t''
    exact S.mat_comp_mat t t''
  Φ_Ψ := by
    ext a a'
    rw [matIncl_comp_apply, ← Category.assoc, Mat_.comp_apply]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) ((hΦΨ a a').trans ((S.delta_eq_id _ _).trans
      (id_apply_of_injective S.obj (e := fun a => Sum.inr (Sum.inl a))
        (fun _ _ h => Sum.inl_injective (Sum.inr_injective h)) a a')))
    rw [comp_matProj_apply]
    rfl
  Ψ_Φ := by
    ext b b'
    rw [Mat_.comp_apply]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((hΨΦ b b').trans ((S.delta_eq_id _ _).trans
      (id_apply_of_injective S.obj (e := fun b => Sum.inr (Sum.inr b))
        (fun _ _ h => Sum.inr_injective (Sum.inr_injective h)) b b')))
    rw [matIncl_comp_apply, comp_matProj_apply]
    rfl

/-- A two-sided inverse of the block `A → B` of the matrix of the differential lowers the degree
by one. -/
theorem matHomogeneous_of_inverse
    (Ψ : ∀ (b : B) (a : A), S.obj (Sum.inr (Sum.inr b)) ⟶ S.obj (Sum.inr (Sum.inl a)))
    (hΦΨ : ∀ a a', ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫ Ψ b a'
      = S.delta (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a')))
    (hΨΦ : ∀ b b', ∑ a, Ψ b a ≫ S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b'))
      = S.delta (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b'))) :
    MatHomogeneous (fun b : B => S.deg (Sum.inr (Sum.inr b)))
      (fun a : A => S.deg (Sum.inr (Sum.inl a))) (matOf Ψ) (-1) := by
  classical
  let Φm : (Mat_.mk A fun a => S.obj (Sum.inr (Sum.inl a)) : Mat_ C) ⟶
      Mat_.mk B fun b => S.obj (Sum.inr (Sum.inr b)) :=
    matOf fun a b => S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b))
  let Ψt : (Mat_.mk B fun b => S.obj (Sum.inr (Sum.inr b)) : Mat_ C) ⟶
      Mat_.mk A fun a => S.obj (Sum.inr (Sum.inl a)) :=
    matOf fun b a => if S.deg (Sum.inr (Sum.inr b)) = S.deg (Sum.inr (Sum.inl a)) + 1 then Ψ b a
      else 0
  have h1 : matOf Ψ ≫ Φm = 𝟙 _ := by
    ext b b'
    exact (hΨΦ b b').trans ((S.delta_eq_id _ _).trans
      (id_apply_of_injective S.obj (e := fun b => Sum.inr (Sum.inr b))
        (fun _ _ h => Sum.inr_injective (Sum.inr_injective h)) b b'))
  have h2 : Φm ≫ Ψt = 𝟙 _ := by
    ext a a'
    show ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫
      (if S.deg (Sum.inr (Sum.inr b)) = S.deg (Sum.inr (Sum.inl a')) + 1 then Ψ b a' else 0) = _
    by_cases hd : S.deg (Sum.inr (Sum.inl a)) = S.deg (Sum.inr (Sum.inl a'))
    · refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) ((hΦΨ a a').trans
        ((S.delta_eq_id _ _).trans (id_apply_of_injective S.obj (e := fun a => Sum.inr (Sum.inl a))
          (fun _ _ h => Sum.inl_injective (Sum.inr_injective h)) a a')))
      by_cases hb : S.deg (Sum.inr (Sum.inr b)) = S.deg (Sum.inr (Sum.inl a')) + 1
      · rw [if_pos hb]
      · rw [if_neg hb, S.mat_eq_zero (by omega), Limits.zero_comp, Limits.zero_comp]
    · refine Eq.trans (Finset.sum_eq_zero fun b _ => ?_)
        (Mat_.id_apply_of_ne (Mat_.mk A fun a => S.obj (Sum.inr (Sum.inl a))) a a' ?_).symm
      · by_cases hb : S.deg (Sum.inr (Sum.inr b)) = S.deg (Sum.inr (Sum.inl a')) + 1
        · rw [S.mat_eq_zero (by omega), Limits.zero_comp]
        · rw [if_neg hb, Limits.comp_zero]
      · rintro rfl
        exact hd rfl
  have h3 : matOf Ψ = Ψt := by
    calc matOf Ψ = matOf Ψ ≫ Φm ≫ Ψt := by rw [h2, Category.comp_id]
      _ = Ψt := by rw [← Category.assoc, h1, Category.id_comp]
  intro b a hba
  have hba' : S.deg (Sum.inr (Sum.inl a)) ≠ S.deg (Sum.inr (Sum.inr b)) + -1 := hba
  have h4 : matOf Ψ b a = Ψt b a := congrFun (congrFun h3 b) a
  rw [h4]
  show (if S.deg (Sum.inr (Sum.inr b)) = S.deg (Sum.inr (Sum.inl a)) + 1 then Ψ b a else 0) = 0
  rw [if_neg (by omega)]

/-- The block `K → K` of the reduced differential of Gaussian elimination is
`D_KK - D_KB Ψ D_AK`. -/
theorem cancelData_reduced_apply
    (Ψ : ∀ (b : B) (a : A), S.obj (Sum.inr (Sum.inr b)) ⟶ S.obj (Sum.inr (Sum.inl a)))
    (hΦΨ : ∀ a a', ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫ Ψ b a'
      = S.delta (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a')))
    (hΨΦ : ∀ b b', ∑ a, Ψ b a ≫ S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b'))
      = S.delta (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b'))) (k k' : K) :
    ((S.cancelData Ψ hΦΨ hΨΦ).iK ≫ (S.cancelData Ψ hΦΨ hΨΦ).D ≫ (S.cancelData Ψ hΦΨ hΨΦ).p ≫
        (S.cancelData Ψ hΦΨ hΨΦ).pK) k k'
      = S.mat (Sum.inl k) (Sum.inl k')
        - ∑ b, ∑ a, S.mat (Sum.inl k) (Sum.inr (Sum.inr b)) ≫ Ψ b a ≫
            S.mat (Sum.inr (Sum.inl a)) (Sum.inl k') := by
  refine (congrFun (congrFun (S.cancelData Ψ hΦΨ hΨΦ).iK_D_p_pK k) k').trans ?_
  simp only [cancelData_iK, cancelData_pK, cancelData_D, cancelData_pB, cancelData_Ψ,
    cancelData_iA]
  show (matIncl S.obj Sum.inl ≫ matOf S.mat ≫ matProj S.obj Sum.inl) k k'
    - ((matIncl S.obj Sum.inl ≫ matOf S.mat ≫ matProj S.obj fun b => Sum.inr (Sum.inr b)) ≫
        matOf Ψ ≫ (matIncl S.obj fun a => Sum.inr (Sum.inl a)) ≫ matOf S.mat ≫
          matProj S.obj Sum.inl) k k' = _
  congr 1
  · rw [matIncl_comp_apply, comp_matProj_apply]
    rfl
  · rw [Mat_.comp_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [matIncl_comp_apply, comp_matProj_apply, Mat_.comp_apply, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [matIncl_comp_apply, comp_matProj_apply]
    rfl

/-- **Gaussian elimination.** Let `X` be a complex split over `K ⊕ (A ⊕ B)` such that the block
`A → B` of the matrix `D` of its differential has a two-sided inverse `Ψ`.  Then `X` is homotopy
equivalent to every complex `Y` split over `K` whose summands are isomorphic to those of `X`
indexed by `K`, in the same degrees, and whose matrix is `D_KK - D_KB Ψ D_AK`. -/
theorem nonempty_homotopyEquiv_of_cancel
    (α : ∀ k, S'.obj k ≅ S.obj (Sum.inl k)) (hdeg : ∀ k, S'.deg k = S.deg (Sum.inl k))
    (Ψ : ∀ (b : B) (a : A), S.obj (Sum.inr (Sum.inr b)) ⟶ S.obj (Sum.inr (Sum.inl a)))
    (hΦΨ : ∀ a a', ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫ Ψ b a'
      = S.delta (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a')))
    (hΨΦ : ∀ b b', ∑ a, Ψ b a ≫ S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b'))
      = S.delta (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b')))
    (hmat : ∀ k k', (α k).inv ≫ S'.mat k k' ≫ (α k').hom
      = S.mat (Sum.inl k) (Sum.inl k')
        - ∑ b, ∑ a, S.mat (Sum.inl k) (Sum.inr (Sum.inr b)) ≫ Ψ b a ≫
            S.mat (Sum.inr (Sum.inl a)) (Sum.inl k')) :
    Nonempty (HomotopyEquiv X Y) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = S.cancelData Ψ hΦΨ hΨΦ := ⟨_, rfl⟩
  -- homogeneity of the matrices
  have hD : MatHomogeneous S.deg S.deg c.D 1 := by
    rw [hc]
    exact S.isHomogeneous_mat
  have hh : MatHomogeneous S.deg S.deg c.h (-1) := by
    rw [hc]
    exact (matHomogeneous_matProj S.obj _ S.deg).comp (s'' := -1)
      ((S.matHomogeneous_of_inverse Ψ hΦΨ hΨΦ).comp (s'' := -1)
        (matHomogeneous_matIncl S.obj _ S.deg) (by norm_num)) (by norm_num)
  have hp : MatHomogeneous S.deg S.deg c.p 0 := by
    have h1 : MatHomogeneous S.deg S.deg (c.D ≫ c.h) 0 := hD.comp hh (by norm_num)
    have h2 : MatHomogeneous S.deg S.deg (c.h ≫ c.D) 0 := hh.comp hD (by norm_num)
    exact ((matHomogeneous_id (Mat_.mk (K ⊕ (A ⊕ B)) S.obj) S.deg).sub h1).sub h2
  have hPK : MatHomogeneous S.deg (fun k : K => S.deg (Sum.inl k)) (c.p ≫ c.pK) 0 := by
    refine hp.comp (s' := 0) ?_ (by norm_num)
    rw [hc]
    exact matHomogeneous_matProj S.obj _ S.deg
  have hIP : MatHomogeneous (fun k : K => S.deg (Sum.inl k)) S.deg (c.iK ≫ c.p) 0 := by
    refine MatHomogeneous.comp (s := 0) ?_ hp (by norm_num)
    rw [hc]
    exact matHomogeneous_matIncl S.obj _ S.deg
  -- the identities between the matrices
  have m1 : c.D ≫ c.p ≫ c.pK = (c.p ≫ c.pK) ≫ c.iK ≫ c.D ≫ c.p ≫ c.pK := by
    simp only [Category.assoc]
    rw [← c.p_D_assoc, c.p_pK_iK_p_assoc]
  have m2 : (c.iK ≫ c.D ≫ c.p ≫ c.pK) ≫ c.iK ≫ c.p = (c.iK ≫ c.p) ≫ c.D := by
    simp only [Category.assoc]
    rw [c.p_pK_iK_p, c.p_D]
  have m3 : (c.iK ≫ c.p) ≫ c.p ≫ c.pK = 𝟙 _ := by
    simp only [Category.assoc]
    rw [c.p_p_assoc, c.iK_p_pK]
  have m4 : (c.p ≫ c.pK) ≫ c.iK ≫ c.p = c.D ≫ (-c.h) + (-c.h) ≫ c.D + 𝟙 _ := by
    rw [Category.assoc, c.p_pK_iK_p, Preadditive.comp_neg, Preadditive.neg_comp]
    show 𝟙 _ - c.D ≫ c.h - c.h ≫ c.D = _
    abel
  have hred : ∀ k k', (c.iK ≫ c.D ≫ c.p ≫ c.pK) k k' = (α k).inv ≫ S'.mat k k' ≫ (α k').hom := by
    intro k k'
    rw [hmat k k', hc]
    exact S.cancelData_reduced_apply Ψ hΦΨ hΨΦ k k'
  have hcD : ∀ t t', c.D t t' = S.mat t t' := by
    intro t t'
    rw [hc]
    rfl
  -- the matrices of the two chain maps
  let MF : ∀ (t : K ⊕ (A ⊕ B)) (k : K), S.obj t ⟶ S'.obj k :=
    fun t k => (c.p ≫ c.pK) t k ≫ (α k).inv
  let MG : ∀ (k : K) (t : K ⊕ (A ⊕ B)), S'.obj k ⟶ S.obj t :=
    fun k t => (α k).hom ≫ (c.iK ≫ c.p) k t
  have hMF : S.IsHomogeneous S' MF 0 := by
    intro t k h
    have h' : S.deg (Sum.inl k) ≠ S.deg t + 0 := by
      rw [← hdeg k]
      exact h
    show (c.p ≫ c.pK) t k ≫ (α k).inv = 0
    rw [hPK t k h', Limits.zero_comp]
  have hMG : S'.IsHomogeneous S MG 0 := by
    intro k t h
    have h' : S.deg t ≠ S.deg (Sum.inl k) + 0 := by
      rw [← hdeg k]
      exact h
    show (α k).hom ≫ (c.iK ≫ c.p) k t = 0
    rw [hIP k t h', Limits.comp_zero]
  have hcF : ∀ t k, ∑ t', S.mat t t' ≫ MF t' k = ∑ k', MF t k' ≫ S'.mat k' k := by
    intro t k
    have h := congrFun (congrFun m1 t) k
    rw [Mat_.comp_apply, Mat_.comp_apply] at h
    calc ∑ t', S.mat t t' ≫ MF t' k
        = (∑ t', c.D t t' ≫ (c.p ≫ c.pK) t' k) ≫ (α k).inv := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [hcD, Category.assoc]
      _ = (∑ k', (c.p ≫ c.pK) t k' ≫ (c.iK ≫ c.D ≫ c.p ≫ c.pK) k' k) ≫ (α k).inv := by rw [h]
      _ = ∑ k', MF t k' ≫ S'.mat k' k := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [hred k' k]
          simp only [MF, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcG : ∀ k t, ∑ k', S'.mat k k' ≫ MG k' t = ∑ t', MG k t' ≫ S.mat t' t := by
    intro k t
    have h := congrFun (congrFun m2 k) t
    rw [Mat_.comp_apply, Mat_.comp_apply] at h
    calc ∑ k', S'.mat k k' ≫ MG k' t
        = (α k).hom ≫ ∑ k', (c.iK ≫ c.D ≫ c.p ≫ c.pK) k k' ≫ (c.iK ≫ c.p) k' t := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [hred k k']
          simp only [MG, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α k).hom ≫ ∑ t', (c.iK ≫ c.p) k t' ≫ c.D t' t := by rw [h]
      _ = ∑ t', MG k t' ≫ S.mat t' t := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [hcD, Category.assoc]
  have hGF : homOfMat MG hMG hcG ≫ homOfMat MF hMF hcF = 𝟙 Y := by
    ext j
    show S'.ofMat S MG j j ≫ S.ofMat S' MF j j = 𝟙 _
    rw [hMG.ofMat_comp_ofMat S' MF (by omega : j = j + 0) j, S'.id_eq_ofMat j]
    congr 1
    funext k k'
    have h := congrFun (congrFun m3 k) k'
    rw [Mat_.comp_apply] at h
    calc ∑ t, MG k t ≫ MF t k'
        = (α k).hom ≫ (∑ t, (c.iK ≫ c.p) k t ≫ (c.p ≫ c.pK) t k') ≫ (α k').inv := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [MF, MG, Category.assoc]
      _ = S'.delta k k' := by
          rw [h]
          by_cases hk : k = k'
          · subst hk
            rw [S'.delta_self]
            refine Eq.trans ?_ (α k).hom_inv_id
            congr 1
            exact (congrArg (· ≫ (α k).inv)
              (Mat_.id_apply_self (Mat_.mk K fun k => S.obj (Sum.inl k)) k)).trans (Category.id_comp _)
          · rw [S'.delta_of_ne hk]
            refine Eq.trans (congrArg ((α k).hom ≫ ·) ?_) Limits.comp_zero
            exact (congrArg (· ≫ (α k').inv)
              (Mat_.id_apply_of_ne (Mat_.mk K fun k => S.obj (Sum.inl k)) k k' hk)).trans
                Limits.zero_comp
  have hH : S.IsHomogeneous S (fun t t' => (-c.h) t t') (-1) := hh.neg
  have hFG : Homotopy (homOfMat MF hMF hcF ≫ homOfMat MG hMG hcG) (𝟙 X) := by
    refine homotopyOfMat (S := S) (S' := S) _ _ (fun t t' => (-c.h) t t') hH fun j => ?_
    show S.ofMat S' MF j j ≫ S'.ofMat S MG j j = _ + _ + 𝟙 _
    rw [hMF.ofMat_comp_ofMat S MG (by omega : j = j + 0) j, S.id_eq_ofMat j, ← S.ofMat_add,
      ← S.ofMat_add]
    congr 1
    funext t t'
    have h := congrFun (congrFun m4 t) t'
    rw [Mat_.comp_apply] at h
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (h.trans ?_)
    · simp only [MF, MG, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [S.delta_eq_id]
      show ∑ t₂, c.D t t₂ ≫ (-c.h) t₂ t' + ∑ t₂, (-c.h) t t₂ ≫ c.D t₂ t'
        + (𝟙 (Mat_.mk (K ⊕ (A ⊕ B)) S.obj : Mat_ C) : Mat_.mk _ S.obj ⟶ Mat_.mk _ S.obj) t t' = _
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
      · exact Finset.sum_congr rfl fun t₂ _ => by rw [hcD]
      · exact Finset.sum_congr rfl fun t₂ _ => by rw [hcD]
  exact ⟨⟨homOfMat MF hMF hcF, homOfMat MG hMG hcG, hFG, Homotopy.ofEq hGF⟩⟩

/-- Gaussian elimination, in the homotopy category: under the hypotheses of
`Splitting.nonempty_homotopyEquiv_of_cancel` the complexes `X` and `Y` are isomorphic in the
homotopy category of cochain complexes. -/
theorem nonempty_iso_quotient_of_cancel
    (α : ∀ k, S'.obj k ≅ S.obj (Sum.inl k)) (hdeg : ∀ k, S'.deg k = S.deg (Sum.inl k))
    (Ψ : ∀ (b : B) (a : A), S.obj (Sum.inr (Sum.inr b)) ⟶ S.obj (Sum.inr (Sum.inl a)))
    (hΦΨ : ∀ a a', ∑ b, S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) ≫ Ψ b a'
      = S.delta (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a')))
    (hΨΦ : ∀ b b', ∑ a, Ψ b a ≫ S.mat (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b'))
      = S.delta (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b')))
    (hmat : ∀ k k', (α k).inv ≫ S'.mat k k' ≫ (α k').hom
      = S.mat (Sum.inl k) (Sum.inl k')
        - ∑ b, ∑ a, S.mat (Sum.inl k) (Sum.inr (Sum.inr b)) ≫ Ψ b a ≫
            S.mat (Sum.inr (Sum.inl a)) (Sum.inl k')) :
    Nonempty ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj X ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj Y) :=
  (S.nonempty_homotopyEquiv_of_cancel S' α hdeg Ψ hΦΨ hΨΦ hmat).map
    HomotopyCategory.isoOfHomotopyEquiv

end cancel

end Splitting

end MatrixFactorization
