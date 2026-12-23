import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints

/-!
# Families of submodules as points of the lattice ambient

A family of submodules of the coordinate spaces of the slots with projective quotients is locally
given by kernels of matrices with an invertible minor, so it gives a point of the lattice ambient.

## Main definitions and results

* `SatakeTheory.OneLabel.exists_glued`: maps out of a spectrum that exist locally and are unique.
* `SatakeTheory.OneLabel.IsLatticePoint`: a map is the point of a family of submodules.
* `SatakeTheory.OneLabel.exists_isLatticePoint`: it exists.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian
open scoped TensorProduct

namespace SatakeTheory.OneLabel

section Glue

variable {A : CommRingCat.{u}} {Y : Scheme.{u}}

theorem span_range_eq_top {g : PrimeSpectrum A → A} (hg : ∀ p, g p ∉ p.asIdeal) :
    Ideal.span (Set.range g) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))

/-- **Maps out of spectra that are unique, stable under maps and exist locally glue.** -/
theorem exists_glued {G : ∀ {B : CommRingCat.{u}}, (A ⟶ B) → (Spec B ⟶ Y) → Prop}
    (hmap : ∀ {B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (φ : Spec B ⟶ Y), G f φ →
      G (f ≫ g) (Spec.map g ≫ φ))
    (huniq : ∀ {B : CommRingCat.{u}} (f : A ⟶ B) (φ ψ : Spec B ⟶ Y), G f φ → G f ψ → φ = ψ)
    (hloc : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ φ, G (CommRingCat.ofHom (algebraMap A (Localization.Away g))) φ) :
    ∃ φ : Spec A ⟶ Y, ∀ {B : CommRingCat.{u}} (f : A ⟶ B) (ψ : Spec B ⟶ Y), G f ψ →
      Spec.map f ≫ φ = ψ := by
  choose g hg φ hφ using hloc
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := A) g (span_range_eq_top hg)).openCover
  have hcompat : ∀ p q,
      Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g p)))))
          (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g q))))) ≫ φ p =
        Limits.pullback.snd _ _ ≫ φ q := by
    intro p q
    rw [← cancel_epi (pullbackSpecIso A (Localization.Away (g p)) (Localization.Away (g q))).inv,
      pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    refine huniq _ _ _ (hmap _ _ _ (hφ p)) ?_
    convert hmap _ _ _ (hφ q) using 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul a
  refine ⟨𝒰.glueMorphisms φ hcompat, fun {B} f ψ hψ => ?_⟩
  have hspan : Ideal.span (Set.range fun p => f.hom (g p)) = ⊤ := by
    rw [Set.range_comp' f.hom g, ← Ideal.map_span, span_range_eq_top hg, Ideal.map_top]
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := B) _ hspan).openCover.hom_ext _ _
    fun p => ?_
  let c := CommRingCat.ofHom (algebraMap B (Localization.Away (f.hom (g p))))
  have hu : IsUnit ((f ≫ c).hom (g p)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f.hom (g p))) (f.hom (g p))
  let θ := CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away (g p)) (g p) hu)
  have hθ : CommRingCat.ofHom (algebraMap A (Localization.Away (g p))) ≫ θ = f ≫ c :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp (g p) hu)
  refine huniq (f ≫ c) _ _ ?_ (hmap f c ψ hψ)
  change G (f ≫ c) (Spec.map c ≫ Spec.map f ≫ _)
  rw [← Spec.map_comp_assoc, ← hθ, Spec.map_comp_assoc]
  exact (𝒰.ι_glueMorphisms φ hcompat p).symm ▸ hmap _ _ _ (hφ p)

end Glue

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]

/-- A map is the point of matrices with kernels in a family. -/
def IsFramedPoint (W : ∀ j, Submodule R (ρ.Slots j N → R))
    (x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left) : Prop :=
  ∃ (d : ρ.AmbientDim N) (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) R)
    (J : ∀ j, Fin (d j) → ρ.Slots j N) (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det),
    (∀ j, W j = LinearMap.ker (M j).mulVecLin) ∧ x = ρ.ambientPoint (K := K) N M J h

theorem dim_eq_of_ker_eq [Nontrivial R] {ι : Type u} [Fintype ι] {d d' : ℕ}
    {M : Matrix (Fin d) ι R} {M' : Matrix (Fin d') ι R} {S : Matrix ι (Fin d) R}
    {S' : Matrix ι (Fin d') R} (h : M * S = 1) (h' : M' * S' = 1)
    (e : LinearMap.ker M.mulVecLin = LinearMap.ker M'.mulVecLin) : d = d' := by
  have H {n : ℕ} {L : Matrix (Fin n) ι R} {T : Matrix ι (Fin n) R} (hL : L * T = 1) :
      Function.Surjective L.mulVecLin := fun v => ⟨T.mulVec v, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]⟩
  exact eq_of_fin_equiv R ((M.mulVecLin.quotKerEquivOfSurjective (H h)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ e ≪≫ₗ M'.mulVecLin.quotKerEquivOfSurjective (H h'))

theorem IsFramedPoint.unique {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    {x y : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left} (hx : IsFramedPoint W x)
    (hy : IsFramedPoint W y) : x = y := by
  cases subsingleton_or_nontrivial R
  · have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact isInitialOfIsEmpty.hom_ext _ _
  obtain ⟨d, M, J, h, hM, rfl⟩ := hx
  obtain ⟨d', M', J', h', hM', rfl⟩ := hy
  obtain rfl : d = d' := funext fun j => Fin.ext (dim_eq_of_ker_eq
    (exists_rightInverse (h j)).choose_spec (exists_rightInverse (h' j)).choose_spec
    ((hM j).symm.trans (hM' j)))
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [ρ.ambientPoint_hom, ρ.ambientPoint_hom]
  · rw [ρ.ambientPoint_factor, ρ.ambientPoint_factor]
    exact congrArg (· ≫ _) (chartPoint_eq_of_presents ⟨⟨J j, h j⟩, hM j⟩ ⟨⟨J' j, h' j⟩, hM' j⟩ _ _)

theorem IsFramedPoint.map {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left} (hx : IsFramedPoint W x)
    (S : Type u) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S] :
    IsFramedPoint (fun j => extendSubmodule S (W j))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ x) := by
  obtain ⟨d, M, J, h, hM, rfl⟩ := hx
  have h' : ∀ j, IsUnit (((M j).map (algebraMap R S)).submatrix id (J j)).det := fun j => by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (h j).map _
  refine ⟨d, _, J, h', fun j => (Presents.map ⟨⟨J j, h j⟩, hM j⟩ S).eq_ker, ?_⟩
  exact ρ.map_ambientPoint N M J h (IsScalarTower.toAlgHom K R S) h'

variable (K) in
/-- **Matrices with these kernels exist locally.** -/
theorem exists_isFramedPoint {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j)) (p : PrimeSpectrum R) :
    ∃ g ∉ p.asIdeal, ∃ x : Spec (.of (Localization.Away g)) ⟶ (ρ.latticeAmbient N K).left,
      IsFramedPoint (fun j => extendSubmodule (Localization.Away g) (W j)) x := by
  choose g hg M hM using fun j => exists_presents_of_rankAtStalk_eq (N := W j) p rfl
  let f := ∏ j, g j
  let S := Localization.Away f
  have hu (j) : IsUnit (algebraMap R S (g j)) :=
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem g (Finset.mem_univ j)))
      (IsLocalization.Away.algebraMap_isUnit f)
  have hS (j) : ∃ L : Matrix (Fin (Module.rankAtStalk (R := R) ((ρ.Slots j N → R) ⧸ W j) p))
      (ρ.Slots j N) S, Presents L (extendSubmodule S (W j)) := by
    let _ : Algebra (Localization.Away (g j)) S := (IsLocalization.Away.lift (g j) (hu j)).toAlgebra
    have : IsScalarTower R (Localization.Away (g j)) S :=
      IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (g j) (hu j)).symm
    have h := (hM j).map S
    rw [extendSubmodule_extendSubmodule] at h
    exact ⟨_, h⟩
  choose L hL using hS
  choose J hJ using fun j => (hL j).exists_isUnit_minor
  have hf : f ∉ p.asIdeal := fun h => by
    obtain ⟨j, -, hj⟩ := p.2.prod_mem_iff.1 h
    exact hg j hj
  have : Nontrivial S := by
    obtain ⟨q, -⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
      rw [PrimeSpectrum.localization_away_comap_range S f]
      exact hf
    exact q.nontrivial
  refine ⟨f, hf, _, fun j => ⟨_, Nat.lt_succ_of_le ?_⟩, L, J, hJ, fun j => (hL j).eq_ker, rfl⟩
  refine (Fintype.card_fin _).symm.trans_le (Fintype.card_le_of_injective (J j) fun a b e => ?_)
  by_contra hab
  exact (hJ j).ne_zero (Matrix.det_zero_of_column_eq hab fun c => congrArg (L j c) e)

/-- A map is the point of a family of submodules: over every algebra on which the family is given
by matrices with an invertible minor it is their point. -/
def IsLatticePoint (W : ∀ j, Submodule R (ρ.Slots j N → R))
    (x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (y : Spec (.of S) ⟶ (ρ.latticeAmbient N K).left),
    IsFramedPoint (fun j => extendSubmodule S (W j)) y →
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ x = y

/-- **A family of submodules with projective quotients has a point.** -/
theorem exists_isLatticePoint {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j)) :
    ∃ x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left, IsLatticePoint W x := by
  let G {B : CommRingCat.{u}} (f : .of R ⟶ B) (φ : Spec B ⟶ (ρ.latticeAmbient N K).left) : Prop :=
    ∃ (_ : Algebra K B) (_ : Algebra R B) (_ : IsScalarTower K R B),
      algebraMap R B = f.hom ∧ IsFramedPoint (fun j => extendSubmodule B (W j)) φ
  have hmap {B C : CommRingCat.{u}} (f : .of R ⟶ B) (g : B ⟶ C)
      (φ : Spec B ⟶ (ρ.latticeAmbient N K).left) (hφ : G f φ) : G (f ≫ g) (Spec.map g ≫ φ) := by
    obtain ⟨_, _, _, h, hφ⟩ := hφ
    let _ : Algebra B C := g.hom.toAlgebra
    let _ : Algebra R C := (f ≫ g).hom.toAlgebra
    let _ : Algebra K C := ((f ≫ g).hom.comp (algebraMap K R)).toAlgebra
    have : IsScalarTower K R C := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' (by rw [h]; rfl)
    have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq K R B, h]; rfl)
    have e := hφ.map C
    simp only [extendSubmodule_extendSubmodule] at e
    exact ⟨_, _, ‹_›, rfl, e⟩
  have huniq {B : CommRingCat.{u}} (f : .of R ⟶ B) (φ ψ : Spec B ⟶ (ρ.latticeAmbient N K).left)
      (hφ : G f φ) (hψ : G f ψ) : φ = ψ := by
    obtain ⟨i, i', t, h, hφ⟩ := hφ
    obtain ⟨l, l', t', h', hψ⟩ := hψ
    obtain rfl : i' = l' := Algebra.algebra_ext _ _ (RingHom.congr_fun (h.trans h'.symm))
    obtain rfl : i = l := Algebra.algebra_ext _ _ fun r =>
      (@IsScalarTower.algebraMap_apply K R B _ _ _ _ i' i t r).trans
        (@IsScalarTower.algebraMap_apply K R B _ _ _ _ i' l t' r).symm
    exact hφ.unique hψ
  obtain ⟨x, hx⟩ := exists_glued hmap huniq fun p => by
    obtain ⟨g, hg, x, hx⟩ := exists_isFramedPoint K hW p
    exact ⟨g, hg, x, _, _, inferInstance, rfl, hx⟩
  exact ⟨x, fun S _ _ _ _ y hy => hx _ y ⟨_, _, ‹_›, rfl, hy⟩⟩

variable {W : ∀ j, Submodule R (ρ.Slots j N → R)}
  {x y : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}

/-- **The point is determined by its family.** -/
theorem IsLatticePoint.unique (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    (hx : IsLatticePoint W x) (hy : IsLatticePoint W y) : x = y := by
  choose g hg z hz using exists_isFramedPoint K hW
  exact (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) g
    (span_range_eq_top hg)).openCover.hom_ext _ _ fun p =>
      (hx _ _ (hz p)).trans (hy _ _ (hz p)).symm

/-- The point lies over the base. -/
theorem IsLatticePoint.hom (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    (hx : IsLatticePoint W x) :
    x ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  choose g hg z hz using exists_isFramedPoint K hW
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) g
    (span_range_eq_top hg)).openCover.hom_ext _ _ fun p => ?_
  change Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (g p)))) ≫ x ≫ _ =
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (g p)))) ≫ _
  have h := hx _ _ (hz p)
  obtain ⟨d, M, J, hJ, -, e⟩ := hz p
  rw [← Category.assoc, h, e, ρ.ambientPoint_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

/-- Points have images along maps of algebras. -/
theorem IsLatticePoint.map (hx : IsLatticePoint W x) (S : Type u) [CommRing S] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] :
    IsLatticePoint (fun j => extendSubmodule S (W j))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ x) := by
  intro T _ _ _ _ y hy
  let _ : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq K S T, IsScalarTower.algebraMap_eq K R S]
    rfl
  simp only [extendSubmodule_extendSubmodule] at hy
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  exact hx T y hy

/-- **It suffices to know the point locally.** -/
theorem isLatticePoint_of_forall (h : ∀ p : PrimeSpectrum R, ∃ g ∉ p.asIdeal,
    IsFramedPoint (fun j => extendSubmodule (Localization.Away g) (W j))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) ≫ x)) :
    IsLatticePoint W x := by
  intro S _ _ _ _ y hy
  choose g hg hx using h
  have hspan : Ideal.span (Set.range fun p => algebraMap R S (g p)) = ⊤ := by
    rw [Set.range_comp' (algebraMap R S) g, ← Ideal.map_span,
      span_range_eq_top (A := .of R) hg, Ideal.map_top]
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of S) _ hspan).openCover.hom_ext _ _
    fun p => ?_
  let C := Localization.Away (algebraMap R S (g p))
  let θ : Localization.Away (g p) →+* C :=
    IsLocalization.Away.lift (g p) (g := (algebraMap S C).comp (algebraMap R S))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap R S (g p)))
  let _ : Algebra (Localization.Away (g p)) C := θ.toAlgebra
  have hθ : θ.comp (algebraMap R (Localization.Away (g p))) = algebraMap R C := by
    rw [IsLocalization.Away.lift_comp, ← IsScalarTower.algebraMap_eq]
  have : IsScalarTower R (Localization.Away (g p)) C := IsScalarTower.of_algebraMap_eq' hθ.symm
  have : IsScalarTower K (Localization.Away (g p)) C := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq K R (Localization.Away (g p)), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R (Localization.Away (g p)) C,
      IsScalarTower.algebraMap_eq R S C, IsScalarTower.algebraMap_eq K S C,
      IsScalarTower.algebraMap_eq K R S, RingHom.comp_assoc]
  have h1 := (hx p).map C
  have h2 := hy.map C
  simp only [extendSubmodule_extendSubmodule] at h1 h2
  refine Eq.trans ?_ (h1.unique h2)
  change Spec.map (CommRingCat.ofHom (algebraMap S C)) ≫ Spec.map _ ≫ x = _
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

section Matrix

theorem extendSubmodule_comap {ι : Type u} [Fintype ι] [DecidableEq ι] {C D : Matrix ι ι R}
    (h : C * D = 1) (V : Submodule R (ι → R)) (S : Type u) [CommRing S] [Algebra R S] :
    extendSubmodule S (V.comap C.mulVecLin) =
      (extendSubmodule S V).comap (C.map (algebraMap R S)).mulVecLin := by
  have key (E : Matrix ι ι R) (v : ι → R) :
      (E.map (algebraMap R S)).mulVecLin (vectorMap S v) = vectorMap S (E.mulVec v) :=
    funext fun i => (RingHom.map_mulVec (algebraMap R S) E v i).symm
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, key]
    exact vectorMap_mem_extendSubmodule hv
  · intro w hw
    have hle : extendSubmodule S V ≤ (extendSubmodule S (V.comap C.mulVecLin)).comap
        (D.map (algebraMap R S)).mulVecLin := by
      rw [extendSubmodule, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, key]
      refine vectorMap_mem_extendSubmodule ?_
      rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    have h' := hle hw
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, mul_eq_one_comm.1 h, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec] at h'

/-- A matrix with a right inverse has an invertible minor where one with the same kernel does. -/
theorem isUnit_minor_of_ker_eq {ι : Type u} [Fintype ι] {d : ℕ} {L M : Matrix (Fin d) ι R}
    {S : Matrix ι (Fin d) R} (hS : L * S = 1) {J : Fin d → ι} (h : IsUnit (M.submatrix id J).det)
    (e : LinearMap.ker L.mulVecLin = LinearMap.ker M.mulVecLin) :
    IsUnit (L.submatrix id J).det := by
  obtain ⟨T, hT⟩ := exists_rightInverse h
  have hL : L = L * T * M := by
    refine Matrix.ext_iff_mulVec.2 fun v => ?_
    have hker : v - (T * M).mulVec v ∈ LinearMap.ker L.mulVecLin := by
      rw [e, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hT, Matrix.one_mul, sub_self]
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hker
  have hu : (L * T) * (M * S) = 1 := by rw [← Matrix.mul_assoc, ← hL, hS]
  rw [hL, Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul]
  exact (IsUnit.of_mul_eq_one _ ((Matrix.det_mul _ _).symm.trans (by
    rw [hu, Matrix.det_one]))).mul h

variable {K' : Type u} [CommRing K'] {φ : K →+* K'}
  {C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} (hC : ∀ j, ∃ D, C j * D = 1)
  [Algebra K' R] {W : ∀ j, Submodule R (ρ.Slots j N → R)}

theorem IsFramedPoint.ambientMap (hφ : (algebraMap K' R).comp φ = algebraMap K R)
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K').left} (hx : IsFramedPoint W x)
    {y : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}
    (hy : IsFramedPoint (fun j => (W j).comap ((C j).map (algebraMap K' R)).mulVecLin) y) :
    x ≫ ρ.ambientMap N φ C hC = y := by
  cases subsingleton_or_nontrivial R
  · have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact isInitialOfIsEmpty.hom_ext _ _
  obtain ⟨d, M, J, h, hM, rfl⟩ := hx
  have hker (j) : (W j).comap ((C j).map (algebraMap K' R)).mulVecLin =
      LinearMap.ker (M j * (C j).map (algebraMap K' R)).mulVecLin := by
    rw [hM j, Matrix.mulVecLin_mul, LinearMap.ker_comp]
  have hinv (j) : ∃ S : Matrix (ρ.Slots j N) (Fin (d j)) R,
      M j * (C j).map (algebraMap K' R) * S = 1 := by
    obtain ⟨S, hS⟩ := exists_rightInverse (h j)
    obtain ⟨D, hD⟩ := hC j
    refine ⟨D.map (algebraMap K' R) * S, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _) (Matrix.map _ _), ← Matrix.map_mul,
      hD, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hS]
  choose S hS using hinv
  have hy' := hy
  obtain ⟨d', M', J', h', hM', -⟩ := hy'
  obtain rfl : d = d' := funext fun j => Fin.ext (dim_eq_of_ker_eq (hS j)
    (exists_rightInverse (h' j)).choose_spec ((hker j).symm.trans (hM' j)))
  have hu (j) := isUnit_minor_of_ker_eq (hS j) (h' j) ((hker j).symm.trans (hM' j))
  rw [ρ.ambientPoint_ambientMap N φ C hC hφ M J J' h hu]
  exact IsFramedPoint.unique ⟨d, _, J', hu, hker, rfl⟩ hy

/-- **Matrices carry the point of a family to that of the family of preimages.** -/
theorem IsLatticePoint.ambientMap (hφ : (algebraMap K' R).comp φ = algebraMap K R)
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K').left} (hx : IsLatticePoint W x) :
    IsLatticePoint (fun j => (W j).comap ((C j).map (algebraMap K' R)).mulVecLin)
      (x ≫ ρ.ambientMap N φ C hC) := by
  intro S _ _ _ _ y hy
  let _ : Algebra K' S := ((algebraMap R S).comp (algebraMap K' R)).toAlgebra
  have : IsScalarTower K' R S := IsScalarTower.of_algebraMap_eq' rfl
  choose g hg z hz using exists_isFramedPoint K' fun j =>
    @projective_quotient_extendSubmodule _ _ _ _ (W j) (hW j) S _ _
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of S) g
    (span_range_eq_top hg)).openCover.hom_ext _ _ fun p => ?_
  let T := Localization.Away (g p)
  have h := hy.map T
  have hz' := hz p
  simp only [extendSubmodule_extendSubmodule] at h hz'
  have hT : algebraMap K' T = (algebraMap R T).comp (algebraMap K' R) :=
    IsScalarTower.algebraMap_eq K' R T
  have e (j) : extendSubmodule T ((W j).comap ((C j).map (algebraMap K' R)).mulVecLin) =
      (extendSubmodule T (W j)).comap ((C j).map (algebraMap K' T)).mulVecLin := by
    obtain ⟨D, hD⟩ := hC j
    rw [extendSubmodule_comap (D := D.map (algebraMap K' R)) (by
      rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]), Matrix.map_map, hT]
    rfl
  simp only [e] at h
  refine Eq.trans ?_ (hz'.ambientMap hC (φ := φ) ?_ h)
  · change Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫ Spec.map _ ≫ x ≫ _ = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq,
      ← Category.assoc, hx T _ hz']
  · rw [hT, RingHom.comp_assoc, hφ, ← IsScalarTower.algebraMap_eq]

end Matrix

end SatakeTheory.OneLabel
