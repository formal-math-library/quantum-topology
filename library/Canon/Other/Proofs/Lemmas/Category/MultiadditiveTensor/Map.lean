import Canon.Other.Proofs.Category.MultiadditiveTensor
import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal

/-!
# Tensor products of chain maps along multiadditive functors

A family of chain maps between complexes of finite length gives a chain map between their tensor
products along a multiadditive functor, functorially; a natural isomorphism of functors gives an
isomorphism of tensor products.
-/

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

universe v u

variable {C₀ : Type u} [Category.{v} C₀] [Preadditive C₀] {K L P : CochainComplex (Mat_ C₀) ℤ}

/-- A chain map as a matrix between summands of any two degrees, zero unless the degrees agree. -/
def degreeMatrix (f : K ⟶ L) (r s : ℤ) : K.X r ⟶ L.X s :=
  if h : r = s then f.f r ≫ eqToHom (congrArg L.X h) else 0

theorem degreeMatrix_self (f : K ⟶ L) (r : ℤ) : degreeMatrix f r r = f.f r := by
  simp [degreeMatrix]

theorem degreeMatrix_of_ne (f : K ⟶ L) {r s : ℤ} (h : r ≠ s) : degreeMatrix f r s = 0 :=
  dif_neg h

/-- An entry of a chain map between summands of any two degrees. -/
def homEntry (f : K ⟶ L) (a : Σ s, (K.X s).ι) (b : Σ s, (L.X s).ι) :
    (K.X a.1).X a.2 ⟶ (L.X b.1).X b.2 :=
  degreeMatrix f a.1 b.1 a.2 b.2

theorem homEntry_of_ne (f : K ⟶ L) {a : Σ s, (K.X s).ι} {b : Σ s, (L.X s).ι} (h : a.1 ≠ b.1) :
    homEntry f a b = 0 := by
  rw [homEntry, degreeMatrix_of_ne f h]
  rfl

/-- A sum over all summands of products of two entries is an entry of a product when the first
factor has one degree only. -/
theorem sum_entry_comp [Fintype (Σ s, (L.X s).ι)] {r t : ℤ} (M : ∀ s, K.X r ⟶ L.X s)
    (N : ∀ s, L.X s ⟶ P.X t) (s₀ : ℤ) (h : ∀ s, s ≠ s₀ → M s = 0) (i : (K.X r).ι)
    (k : (P.X t).ι) :
    ∑ b : Σ s, (L.X s).ι, M b.1 i b.2 ≫ N b.1 b.2 k = (M s₀ ≫ N s₀) i k := by
  classical
  rw [Mat_.comp_apply]
  refine (Finset.sum_of_injOn (fun u : (L.X s₀).ι => (⟨s₀, u⟩ : Σ s, (L.X s).ι))
    (fun u _ u' _ e => eq_of_heq (Sigma.mk.inj e).2)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun b _ hb => ?_) fun _ _ => rfl).symm
  obtain ⟨s, u⟩ := b
  have hs : s ≠ s₀ := by
    rintro rfl
    exact hb ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  simp only [h s hs]
  exact zero_comp

variable [Fintype (Σ s, (L.X s).ι)]

theorem sum_homEntry_comp (f : K ⟶ L) (a : Σ s, (K.X s).ι) (c : Σ s, (P.X s).ι)
    (N : ∀ s, L.X s ⟶ P.X c.1) :
    ∑ b : Σ s, (L.X s).ι, homEntry f a b ≫ N b.1 b.2 c.2 = (f.f a.1 ≫ N a.1) a.2 c.2 := by
  rw [show (∑ b : Σ s, (L.X s).ι, homEntry f a b ≫ N b.1 b.2 c.2) = _ from
    sum_entry_comp (fun s => degreeMatrix f a.1 s) N a.1
      (fun s hs => degreeMatrix_of_ne f (Ne.symm hs)) a.2 c.2, degreeMatrix_self]

theorem sum_homEntry_comp_homEntry (f : K ⟶ L) (g : L ⟶ P) (a : Σ s, (K.X s).ι)
    (c : Σ s, (P.X s).ι) :
    ∑ b : Σ s, (L.X s).ι, homEntry f a b ≫ homEntry g b c = homEntry (f ≫ g) a c := by
  refine (sum_homEntry_comp f a c fun s => degreeMatrix g s c.1).trans ?_
  obtain ⟨r, i⟩ := a
  obtain ⟨t, k⟩ := c
  dsimp only [homEntry]
  by_cases h : r = t
  · subst h
    rw [degreeMatrix_self, degreeMatrix_self, comp_f]
  · rw [degreeMatrix_of_ne g h, degreeMatrix_of_ne (f ≫ g) h, comp_zero]

theorem sum_d_comp_homEntry (f : L ⟶ P) (a : Σ s, (L.X s).ι) (c : Σ s, (P.X s).ι) :
    ∑ b : Σ s, (L.X s).ι, L.d a.1 b.1 a.2 b.2 ≫ homEntry f b c =
      (L.d a.1 c.1 ≫ f.f c.1) a.2 c.2 := by
  refine (sum_entry_comp (fun s => L.d a.1 s) (fun s => degreeMatrix f s c.1) (a.1 + 1)
    (fun s hs => L.shape _ _ (show ¬a.1 + 1 = s from Ne.symm hs)) a.2 c.2).trans ?_
  obtain ⟨r, i⟩ := a
  obtain ⟨t, k⟩ := c
  by_cases h : r + 1 = t
  · subst h
    rw [degreeMatrix_self]
  · rw [degreeMatrix_of_ne f h, comp_zero, L.shape _ _ h, zero_comp]

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

universe v v' u u'

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
  {K L P : ∀ i, CochainComplex (Mat_ (C i)) ℤ}

omit [F.IsMultiadditive] in
theorem identityEntry_self (j : Fin d) (a : Σ s, ((K j).X s).ι) :
    identityEntry K j a a = 𝟙 _ := by
  simp [identityEntry]

omit [F.IsMultiadditive] in
theorem identityEntry_of_ne (j : Fin d) {a b : Σ s, ((K j).X s).ι} (h : a ≠ b) :
    identityEntry K j a b = 0 :=
  dif_neg h

omit [F.IsMultiadditive] in
theorem sum_identityEntry_comp_map (j : Fin d) [Fintype (Σ s, ((K j).X s).ι)]
    (a : Σ s, ((K j).X s).ι) {Z : C j} (M : ∀ b : Σ s, ((K j).X s).ι, ((K j).X b.1).X b.2 ⟶ Z) :
    ∑ b, identityEntry K j a b ≫ M b = M a := by
  rw [Fintype.sum_eq_single a fun b hb => by rw [identityEntry_of_ne j (Ne.symm hb), zero_comp],
    identityEntry_self, Category.id_comp]

omit [F.IsMultiadditive] in
theorem sum_map_comp_identityEntry (j : Fin d) [Fintype (Σ s, ((K j).X s).ι)]
    (c : Σ s, ((K j).X s).ι) {Z : C j} (M : ∀ b : Σ s, ((K j).X s).ι, Z ⟶ ((K j).X b.1).X b.2) :
    ∑ b, M b ≫ identityEntry K j b c = M c := by
  rw [Fintype.sum_eq_single c fun b hb => by rw [identityEntry_of_ne j hb, comp_zero],
    identityEntry_self, Category.comp_id]

omit [F.IsMultiadditive] in
theorem homEntry_id (j : Fin d) (a b : Σ s, ((K j).X s).ι) :
    homEntry (𝟙 (K j)) a b = identityEntry K j a b := by
  classical
  obtain ⟨r, i⟩ := a
  obtain ⟨t, k⟩ := b
  dsimp only [homEntry]
  by_cases h : r = t
  · subst h
    rw [degreeMatrix_self, id_f]
    by_cases hik : i = k
    · subst hik
      exact (Mat_.id_apply_self _ i).trans (identityEntry_self j ⟨r, i⟩).symm
    · exact (Mat_.id_apply_of_ne _ i k hik).trans
        (identityEntry_of_ne j fun e => hik (eq_of_heq (Sigma.mk.inj e).2)).symm
  · rw [degreeMatrix_of_ne _ h, identityEntry_of_ne j fun e => h (congrArg Sigma.fst e)]
    rfl

/-- The image of a family of maps between summands vanishes unless each degree moves as the
family allows. -/
theorem eq_or_map_eq_zero {x : ∀ i, Σ s, ((K i).X s).ι} {y : ∀ i, Σ s, ((L i).X s).ι}
    (n : Fin d → ℤ) (f : ∀ j, tensorSummand K x j ⟶ tensorSummand L y j)
    (h : ∀ j, (y j).1 ≠ (x j).1 + n j → f j = 0) :
    (∀ j, (y j).1 = (x j).1 + n j) ∨ F.map (f : _ ⟶ _) = 0 := by
  by_cases hy : ∀ j, (y j).1 = (x j).1 + n j
  · exact .inl hy
  · obtain ⟨j, hj⟩ := not_forall.1 hy
    exact .inr (F.map_eq_zero_of_coord j (h j hj))

/-- The images of two families of entries, summed over all intermediate families, are the image of
the family of products. -/
theorem sum_map_comp_map [∀ i, Fintype (Σ s, ((L i).X s).ι)]
    (Φ : ∀ j (a : Σ s, ((K j).X s).ι) (b : Σ s, ((L j).X s).ι),
      ((K j).X a.1).X a.2 ⟶ ((L j).X b.1).X b.2)
    (Ψ : ∀ j (b : Σ s, ((L j).X s).ι) (c : Σ s, ((P j).X s).ι),
      ((L j).X b.1).X b.2 ⟶ ((P j).X c.1).X c.2)
    (x : ∀ i, Σ s, ((K i).X s).ι) (z : ∀ i, Σ s, ((P i).X s).ι) :
    ∑ y, F.map ((fun j => Φ j (x j) (y j)) : tensorSummand K x ⟶ tensorSummand L y) ≫
        F.map ((fun j => Ψ j (y j) (z j)) : tensorSummand L y ⟶ tensorSummand P z) =
      F.map ((fun j => ∑ b, Φ j (x j) b ≫ Ψ j b (z j)) :
        tensorSummand K x ⟶ tensorSummand P z) := by
  classical
  refine Eq.trans ?_ (show F.multiMap (tensorSummand K x) (tensorSummand P z)
    (fun j => ∑ b, Φ j (x j) b ≫ Ψ j b (z j)) = _ from rfl)
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun y _ => (F.map_comp _ _).symm

/-- A sum over the families of one total degree is the sum over all families when the other terms
vanish. -/
theorem sum_degree_eq [∀ i, Finite (Σ s, ((L i).X s).ι)] [Fintype (∀ i, Σ s, ((L i).X s).ι)]
    {A : Type*} [AddCommMonoid A] (r : ℤ) (T : (∀ i, Σ s, ((L i).X s).ι) → A)
    (h : ∀ y, ∑ i, (y i).1 ≠ r → T y = 0) :
    ∑ y : ((F.tensorComplex L).X r).ι, T y.1 = ∑ y, T y :=
  Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun y _ hy => h y fun e => hy
      ⟨⟨y, e⟩, Finset.mem_coe.2 (@Finset.mem_univ _ (Fintype.ofFinite _) _), rfl⟩)
    fun _ _ => rfl

variable [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]

variable (K L) in
/-- The images of chain maps between the summands of two tensor products. -/
def mapEntry (f : ∀ i, K i ⟶ L i) (x : ∀ i, Σ s, ((K i).X s).ι) (y : ∀ i, Σ s, ((L i).X s).ι) :
    F.obj (tensorSummand K x) ⟶ F.obj (tensorSummand L y) :=
  F.map (fun j => homEntry (f j) (x j) (y j) : _ ⟶ _)

omit [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)] in
/-- An entry of a tensor product of chain maps keeps every degree. -/
theorem eq_or_mapEntry_eq_zero (f : ∀ i, K i ⟶ L i) (x : ∀ i, Σ s, ((K i).X s).ι)
    (y : ∀ i, Σ s, ((L i).X s).ι) :
    (∀ j, (y j).1 = (x j).1) ∨ F.mapEntry K L f x y = 0 := by
  simpa [mapEntry] using F.eq_or_map_eq_zero (x := x) (y := y) 0
    (fun j => homEntry (f j) (x j) (y j))
    fun j hj => homEntry_of_ne _ fun e => hj (by simp [e])

/-- The tensor product of a family of chain maps. -/
def tensorMap (f : ∀ i, K i ⟶ L i) : F.tensorComplex K ⟶ F.tensorComplex L where
  f _ x y := F.mapEntry K L f x.1 y.1
  comm' r r' (hr : r + 1 = r') := by
    subst hr
    let : ∀ i, Fintype (Σ s, ((K i).X s).ι) := fun i => Fintype.ofFinite _
    let : ∀ i, Fintype (Σ s, ((L i).X s).ι) := fun i => Fintype.ofFinite _
    refine Mat_.hom_ext _ _ fun x z => ?_
    refine (Mat_.comp_apply _ _ x z).trans (Eq.trans ?_ (Mat_.comp_apply _ _ x z).symm)
    simp only [tensorComplex_d_apply]
    refine (F.sum_degree_eq (L := L) r (fun y => F.mapEntry K L f x.1 y ≫ F.tensorEntry L y z.1)
        fun y hy => by
          rcases F.eq_or_mapEntry_eq_zero f x.1 y with h | h
          · exact absurd ((Finset.sum_congr rfl fun i _ => h i).trans x.2) hy
          · rw [h, zero_comp]).trans (Eq.trans ?_
      (F.sum_degree_eq (L := K) (r + 1) (fun y => F.tensorEntry K x.1 y ≫ F.mapEntry K L f y z.1)
        fun y hy => by rw [F.tensorEntry_eq_zero x.2 hy, zero_comp]).symm)
    simp only [tensorEntry, Preadditive.comp_sum, Preadditive.sum_comp, Units.smul_def,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [Finset.sum_comm, Finset.sum_comm (γ := ∀ i, Σ s, ((K i).X s).ι)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Eq.trans (Finset.smul_sum
      (r := ((∑ j ∈ Finset.Iio i, (x.1 j).1).negOnePow : ℤ))
      (f := fun y => F.mapEntry K L f x.1 y ≫
        F.map (tensorFamily L i y z.1 : _ ⟶ _))).symm ?_)
    · rcases F.eq_or_mapEntry_eq_zero f x.1 y with h | h
      · rw [Finset.sum_congr rfl fun j _ => h j]
      · simp [h]
    congr 1
    refine (F.sum_map_comp_map (fun j => homEntry (f j))
      (fun j a c => if j = i then differentialEntry L j a c else identityEntry L j a c)
      x.1 z.1).trans (Eq.trans ?_ (F.sum_map_comp_map
        (fun j a c => if j = i then differentialEntry K j a c else identityEntry K j a c)
        (fun j => homEntry (f j)) x.1 z.1).symm)
    refine congrArg F.map (funext fun j => ?_)
    by_cases hj : j = i
    · simp only [if_pos hj, differentialEntry]
      refine (sum_homEntry_comp (f j) (x.1 j) (z.1 j) fun s => (L j).d s (z.1 j).1).trans
        (Eq.trans ?_ (sum_d_comp_homEntry (f j) (x.1 j) (z.1 j)).symm)
      rw [(f j).comm]
    · simp only [if_neg hj]
      exact (sum_map_comp_identityEntry j (z.1 j) fun b => homEntry (f j) (x.1 j) b).trans
        (sum_identityEntry_comp_map j (x.1 j) fun b => homEntry (f j) b (z.1 j)).symm

variable (f : ∀ i, K i ⟶ L i)

theorem tensorMap_f_apply (r : ℤ) (x : ((F.tensorComplex K).X r).ι)
    (y : ((F.tensorComplex L).X r).ι) :
    (F.tensorMap f).f r x y = F.mapEntry K L f x.1 y.1 :=
  rfl

theorem tensorMap_id : F.tensorMap (fun i => 𝟙 (K i)) = 𝟙 (F.tensorComplex K) := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x y => ?_
  rw [tensorMap_f_apply, HomologicalComplex.id_f, mapEntry]
  by_cases h : x = y
  · subst h
    refine Eq.trans ?_ (Mat_.id_apply_self ((F.tensorComplex K).X r) x).symm
    refine Eq.trans (congrArg F.map (funext fun j => ?_)) (F.map_id _)
    rw [homEntry_id, identityEntry_self]
    rfl
  · refine Eq.trans ?_ (Mat_.id_apply_of_ne ((F.tensorComplex K).X r) x y h).symm
    obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ y.1 j :=
      not_forall.1 fun e => h (Subtype.ext (funext e))
    exact F.map_eq_zero_of_coord j ((homEntry_id j _ _).trans (identityEntry_of_ne j hj))

theorem tensorMap_comp [∀ i, Finite (Σ s, ((P i).X s).ι)] (g : ∀ i, L i ⟶ P i) :
    F.tensorMap (fun i => f i ≫ g i) = F.tensorMap f ≫ F.tensorMap g := by
  let : ∀ i, Fintype (Σ s, ((L i).X s).ι) := fun i => Fintype.ofFinite _
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x z => ?_
  refine Eq.trans ?_ (Mat_.comp_apply _ _ x z).symm
  simp only [tensorMap_f_apply]
  refine Eq.trans ?_ (F.sum_degree_eq (L := L) r
    (fun y => F.mapEntry K L f x.1 y ≫ F.mapEntry L P g y z.1) fun y hy => by
      rcases F.eq_or_mapEntry_eq_zero f x.1 y with h | h
      · exact absurd ((Finset.sum_congr rfl fun i _ => h i).trans x.2) hy
      · rw [h, zero_comp]).symm
  refine Eq.trans ?_ (F.sum_map_comp_map (fun j => homEntry (f j)) (fun j => homEntry (g j))
    x.1 z.1).symm
  exact congrArg F.map (funext fun j => (sum_homEntry_comp_homEntry _ _ _ _).symm)

/-- Isomorphisms of complexes give an isomorphism of tensor products. -/
@[simps]
def tensorMapIso (e : ∀ i, K i ≅ L i) : F.tensorComplex K ≅ F.tensorComplex L where
  hom := F.tensorMap fun i => (e i).hom
  inv := F.tensorMap fun i => (e i).inv
  hom_inv_id := by rw [← tensorMap_comp]; simp only [Iso.hom_inv_id, tensorMap_id]
  inv_hom_id := by rw [← tensorMap_comp]; simp only [Iso.inv_hom_id, tensorMap_id]

omit [∀ i, Finite (Σ s, ((L i).X s).ι)] in
/-- Isomorphic functors give isomorphic tensor products. -/
def tensorComplexIsoOfNatIso {F G : (∀ i, C i) ⥤ E} [F.IsMultiadditive] [G.IsMultiadditive]
    (α : F ≅ G) : F.tensorComplex K ≅ G.tensorComplex K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => @Mat_.diagonalIso _ _ _ _ ((F.tensorComplex K).X r).fintype _ _
      fun x => α.app (tensorSummand K x.1)) (by
      rintro r _ (rfl : r + 1 = _)
      refine Mat_.hom_ext _ _ fun x z => ?_
      refine (Mat_.diagonal_comp _ _ x z).trans (Eq.trans ?_ (Mat_.comp_diagonal _ _ x z).symm)
      refine (congrArg (_ ≫ ·) (G.tensorComplex_d_apply K r x z)).trans
        (Eq.trans ?_ (congrArg (· ≫ _) (F.tensorComplex_d_apply K r x z)).symm)
      suffices ∀ x z, α.hom.app (tensorSummand K x) ≫ G.tensorEntry K x z =
          F.tensorEntry K x z ≫ α.hom.app (tensorSummand K z) from this x.1 z.1
      intro x z
      simp only [tensorEntry, Preadditive.comp_sum, Preadditive.sum_comp, Units.smul_def,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp, α.hom.naturality])

end CategoryTheory.Functor

end
