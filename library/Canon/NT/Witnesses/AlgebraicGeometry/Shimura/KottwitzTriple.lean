import Canon.AlgebraicGeometry.Shimura.KottwitzTriple
import Canon.AlgebraicGeometry.Shimura.KottwitzTriple.Sanity

noncomputable section

open CategoryTheory TensorProduct AlgebraicGroup

namespace NT.Witnesses.AlgebraicGeometry.Shimura.KottwitzTriple

section Conj

variable {k : Type} [CommRing k] {Ω : Type} [CommRing Ω] [Algebra k Ω]
  (H : CommAlgCat.{0} k ⥤ GrpCat.{0})

/-- The image in `H(A)` of an `Ω`-point `g ∈ H(Ω)`, for an `Ω`-algebra `A`. -/
def pointOver (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) (A : CommAlgCat.{0} Ω) :
    H.obj ((restrictScalars k Ω).obj A) :=
  (H.map ((restrictScalars k Ω).map (CommAlgCat.ofHom (Algebra.ofId Ω A)))).hom g

theorem map_pointOver (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω)))
    {A B : CommAlgCat.{0} Ω} (f : A ⟶ B) :
    (H.map ((restrictScalars k Ω).map f)).hom (pointOver H g A) = pointOver H g B := by
  simp only [pointOver]
  rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, ← Functor.map_comp]
  exact congrArg (fun φ => (H.map ((restrictScalars k Ω).map φ)).hom g)
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- Conjugation by an `Ω`-point `g ∈ H(Ω)`, as an automorphism of `H_Ω`. -/
def conjIso (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) :
    restrictScalars k Ω ⋙ H ≅ restrictScalars k Ω ⋙ H :=
  NatIso.ofComponents (fun A => (MulAut.conj (pointOver H g A)).toGrpIso) fun {A B} f => by
    ext x
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, MulEquiv.toGrpIso_hom, GrpCat.hom_ofHom,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
    exact congrArg (fun y => y * _ * y⁻¹) (map_pointOver H g f).symm

variable (k Ω) in
/-- The inner twisting `H → H` over `Ω` given by conjugation by `g ∈ H(Ω)`; its cocycle
`τ ↦ g⁻¹ τ(g)` is non-trivial as soon as `g` is not fixed by `Aut(Ω/k)`. -/
def conjTwist (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) : InnerTwist k Ω H H where
  iso := conjIso H g
  isInner τ := by
    refine ⟨(pointOver H g (.of Ω Ω))⁻¹ * (H.map (galoisHom k Ω τ)).hom (pointOver H g (.of Ω Ω)),
      fun x => ?_⟩
    have e : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
    have hx : (H.map (galoisHom k Ω τ)).hom ((H.map (galoisHom k Ω τ.symm)).hom x) = x := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, e, H.map_id]; rfl
    change (pointOver H g (.of Ω Ω))⁻¹ * (H.map (galoisHom k Ω τ)).hom
      (pointOver H g (.of Ω Ω) * (H.map (galoisHom k Ω τ.symm)).hom x *
        (pointOver H g (.of Ω Ω))⁻¹) * pointOver H g (.of Ω Ω) = _
    rw [map_mul, map_mul, map_inv, hx]
    group

end Conj

/-- A square root of `-1` in `ℚ̄`. -/
def sqrtNegOne : AlgebraicClosure ℚ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos)

theorem sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos)

/-- The unipotent matrix `[[1, i], [0, 1]] ∈ GL₂(ℚ̄)`, `i² = -1`; it is not a `ℚ`-point. -/
def unipotentI : GL (Fin 2) (AlgebraicClosure ℚ) where
  val := !![1, sqrtNegOne; 0, 1]
  inv := !![1, -sqrtNegOne; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- `[[1, i], [0, 1]]` is not the identity. -/
theorem unipotentI_ne_one : unipotentI ≠ 1 := by
  intro h
  have h01 := congrArg (fun u : GL (Fin 2) (AlgebraicClosure ℚ) => u.1 0 1) h
  have hi : sqrtNegOne = 0 := by simpa [unipotentI] using h01
  have := sqrtNegOne_sq
  rw [hi] at this
  norm_num at this

/-- The inner twisting `GL₂ → GL₂` over `ℚ̄` given by conjugation by `[[1, i], [0, 1]]`; its
cocycle is `τ ↦ [[1, τ(i) - i], [0, 1]]`, non-trivial at complex conjugation. -/
def innerTwistGL2 :
    InnerTwist ℚ (AlgebraicClosure ℚ) (AlgebraicGroup.GL2 ℚ) (AlgebraicGroup.GL2 ℚ) :=
  conjTwist ℚ (AlgebraicClosure ℚ) (AlgebraicGroup.GL2 ℚ) unipotentI

section Helpers

variable {k : Type} [CommRing k]

/-- A subgroup functor containing every point is isomorphic to the ambient functor. -/
def subgroupFunctorIsoOfMem (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) (S : ∀ A, Subgroup (H.obj A))
    (hS : ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (x : H.obj A), x ∈ S A → (H.map f).hom x ∈ S B)
    (h : ∀ A (x : H.obj A), x ∈ S A) : subgroupFunctor H S hS ≅ H :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, h A x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }) fun _ => rfl

/-- The centralizer of any point of a commutative group functor is the whole functor. -/
def centralizerIsoSelf (H : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (hH : ∀ A (x y : H.obj A), Commute x y) (γ : H.obj (.of k k)) : centralizer H γ ≅ H :=
  have h : ∀ A (x : H.obj A), x ∈ centralizerSubgroup H γ A := fun A x => by
    rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff]
    exact (hH A x _).eq
  subgroupFunctorIsoOfMem H _ (fun _ _ _ => h _ _) h

variable (k) (Ω : Type) [CommRing Ω] [Algebra k Ω]

/-- An isomorphism `H₀ ≅ H` over `k` is an inner twisting over `Ω` (with trivial cocycle). -/
def innerTwistOfIso {H₀ H : CommAlgCat.{0} k ⥤ GrpCat.{0}} (e : H₀ ≅ H) : InnerTwist k Ω H₀ H where
  iso := Functor.isoWhiskerLeft _ e
  isInner τ := ⟨1, fun x => by
    have e' : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
    have n := congrArg (fun φ => φ.hom ((H₀.map (galoisHom k Ω τ.symm)).hom x))
      (e.hom.naturality (galoisHom k Ω τ))
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at n
    change (e.inv.app _).hom ((H.map (galoisHom k Ω τ)).hom ((e.hom.app _).hom
      ((H₀.map (galoisHom k Ω τ.symm)).hom x))) = _
    rw [← n, ← MonoidHom.comp_apply (H₀.map _).hom, ← GrpCat.hom_comp, ← H₀.map_comp, e',
      H₀.map_id, one_mul, inv_one, mul_one, ← MonoidHom.comp_apply, ← GrpCat.hom_comp,
      e.hom_inv_id_app]
    rfl⟩

end Helpers

/-- `𝔾_m` over `ℚ`. -/
abbrev Gm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := multiplicativeGroup ℚ

theorem commute_comp_Gm {K : Type} [CommRing K] [Algebra ℚ K] (A : CommAlgCat.{0} K)
    (x y : (restrictScalars ℚ K ⋙ Gm).obj A) : Commute x y :=
  Commute.all (S := ((restrictScalars ℚ K).obj A)ˣ) x y

/-- `𝔾_m` is represented by `ℚ[T, T⁻¹]`. -/
theorem isCorepresentable_Gm : (Gm ⋙ forget GrpCat.{0}).IsCorepresentable := by
  refine ⟨.of ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)), ⟨{
    homEquiv := fun {A} => Equiv.ofBijective
      (fun f => (Units.map (MonoidHomClass.toMonoidHom f.hom)
        (Units.map (MonoidAlgebra.of ℚ (Multiplicative ℤ))
          (toUnits (Multiplicative.ofAdd (1 : ℤ)))) : Aˣ)) ⟨fun f g h => ?_, fun y => ?_⟩
    homEquiv_comp := fun _ _ => rfl }⟩⟩
  · have h' : f.hom (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))) =
        g.hom (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))) :=
      congrArg (fun v : Aˣ => (v : A)) h
    exact CommAlgCat.hom_ext (MonoidAlgebra.algHom_ext' (MonoidHom.ext_mint h')
      (by first | exact Subsingleton.elim _ _ | exact RingHom.ext_rat _ _))
  · let y' : Aˣ := y
    let φ : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] A :=
      MonoidAlgebra.lift _ _ _ ((Units.coeHom A).comp (zpowersHom Aˣ y'))
    have e : Units.map (MonoidHomClass.toMonoidHom φ)
        (Units.map (MonoidAlgebra.of ℚ (Multiplicative ℤ))
          (toUnits (Multiplicative.ofAdd (1 : ℤ)))) = y' := Units.ext (by simp [φ])
    exact ⟨CommAlgCat.ofHom φ, e⟩

/-- `γ₀ = 2 ∈ 𝔾_m(ℚ)`. -/
def gamma0 : Gm.obj (.of ℚ ℚ) := Units.mk0 (2 : ℚ) two_ne_zero

/-- `γ(ℓ) = γ₀ = 2 ∈ 𝔾_m(ℚ_ℓ)` for `ℓ ≠ 2`. -/
def gammaEll (ℓ : ℕ) [Fact ℓ.Prime] (_ : ℓ ≠ 2) :
    (restrictScalars ℚ ℚ_[ℓ] ⋙ Gm).obj (.of ℚ_[ℓ] ℚ_[ℓ]) :=
  point Gm _ gamma0

theorem gammaEll_val (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ((show ℚ_[ℓ]ˣ from gammaEll ℓ hℓ) : ℚ_[ℓ]) = 2 :=
  map_ofNat (algebraMap ℚ ℚ_[ℓ]) 2

/-- Images of `k`-points are compatible with the maps of `G`. -/
theorem map_point {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    {A B : CommAlgCat.{0} k} (f : A ⟶ B) (γ : G.obj (.of k k)) :
    (G.map f).hom (point G A γ) = point G B γ := by
  rw [point, point, ← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp]
  exact congrArg (fun φ => (G.map φ).hom γ) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- `δ = 2 ∈ 𝔾_m(L)`, `L = L_1 = ℚ_2`. -/
def delta : (restrictScalars ℚ ℚ_[2] ⋙ Gm).obj (.of ℚ_[2] ℚ_[2]) :=
  Units.mk0 (2 : ℚ_[2]) two_ne_zero

theorem delta_eq_point :
    delta = point Gm ((restrictScalars ℚ ℚ_[2]).obj (.of ℚ_[2] ℚ_[2])) gamma0 :=
  @Units.ext ℚ_[2] _ _ _ (map_ofNat (algebraMap ℚ ℚ_[2]) 2).symm

/-- The norm of `δ` is `δ`, as `σ = id`. -/
theorem twistedNorm_delta :
    ComplementaryLemmas.twistedNorm (restrictScalars ℚ ℚ_[2] ⋙ Gm) AlgEquiv.refl delta = delta := by
  have h (i : ℕ) : ((restrictScalars ℚ ℚ_[2] ⋙ Gm).map (CommAlgCat.ofHom
      ((AlgEquiv.refl : ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ^ i).toAlgHom)).hom delta = delta := by
    rw [show (AlgEquiv.refl : ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ^ i = AlgEquiv.refl from one_pow i]
    rfl
  simp only [ComplementaryLemmas.twistedNorm, h, List.ofFn_const, List.prod_replicate]
  rw [show orderOf (AlgEquiv.refl : ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) = 1 from orderOf_one, pow_one]

/-- `A ≅ ℚ_2 ⊗_{ℚ_2} A`, naturally in the `ℚ_2`-algebra `A`. -/
def lidIso : 𝟭 (CommAlgCat.{0} ℚ_[2]) ≅ tensorLeft ℚ_[2] ℚ_[2] :=
  NatIso.ofComponents (fun A => (CommAlgCat.isoMk (Algebra.TensorProduct.lid ℚ_[2] A)).symm)
    fun f => CommAlgCat.hom_ext (AlgHom.ext fun a => by
      change (1 : ℚ_[2]) ⊗ₜ f a = Algebra.TensorProduct.map (AlgHom.id ℚ_[2] ℚ_[2]) f.hom (1 ⊗ₜ a)
      rw [Algebra.TensorProduct.map_tmul]; rfl)

/-- `I_p = G_{δσ} = 𝔾_m` over `ℚ_2` (`σ = id`, `𝔾_m` commutative). -/
def jp : restrictScalars ℚ ℚ_[2] ⋙ Gm ≅
    twistedCentralizer ℚ_[2] (restrictScalars ℚ ℚ_[2] ⋙ Gm) AlgEquiv.refl delta :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight lidIso (restrictScalars ℚ ℚ_[2] ⋙ Gm) ≪≫
    (subgroupFunctorIsoOfMem _ _ (fun _ _ _ => mem _ _) mem).symm
where
  mem A x := (mem_twistedCentralizerSubgroup_refl _ _ A x).2 (commute_comp_Gm _ _ _).eq

/-- The system `(I, a, (j_ℓ))` for the Kottwitz triple `(2; 2, 2)` of `𝔾_m` at `p = 2`:
`I = 𝔾_m`, `a` the identification `I_0 = 𝔾_m`, `j_ℓ`, `j_p` the identifications `I_ℓ = 𝔾_m`,
`I_p = 𝔾_m`. -/
def innerTwistingSystemGm :
    KottwitzTriple.InnerTwistingSystem Gm 2 ℚ_[2] AlgEquiv.refl gamma0 gammaEll delta where
  I := Gm
  isCorepresentable := isCorepresentable_Gm
  a := innerTwistOfIso ℚ (AlgebraicClosure ℚ)
    (centralizerIsoSelf Gm (fun A => commute_comp_Gm (K := ℚ) A) gamma0)
  j ℓ _ hℓ := (centralizerIsoSelf _ (commute_comp_Gm (K := ℚ_[ℓ])) (gammaEll ℓ hℓ)).symm
  jp := jp
  anisotropic _ A _ _ := commute_comp_Gm (K := ℝ) A _ _
  compatible ℓ _ hℓ := by
    let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    refine ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom,
      1, ?_, fun x => ?_⟩
    · simp only [one_mul, inv_one, mul_one]
      rw [map_point]
      exact (map_point Gm _ gamma0).symm
    · simp only [one_mul, inv_one, mul_one]
      rfl
  compatible_p := by
    let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    first
    | refine ⟨Algebra.ofId ℚ_[2] (AlgebraicClosure ℚ_[2]),
        (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[2]).toRingHom,
        1, ?_, fun x => ?_⟩
    | intro e
      obtain rfl : e = Algebra.ofId ℚ_[2] (AlgebraicClosure ℚ_[2]) := Subsingleton.elim _ _
      refine ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[2]).toRingHom,
        1, ?_, fun x => ?_⟩
    · simp only [one_mul, inv_one, mul_one]
      rw [map_point, twistedNorm_delta, delta_eq_point]
      exact (map_point Gm _ gamma0).symm
    · simp only [one_mul, inv_one, mul_one]
      refine @Units.ext (AlgebraicClosure ℚ_[2]) _ _ _ ?_
      change Algebra.ofId ℚ_[2] (AlgebraicClosure ℚ_[2]) 1 * _ = _
      rw [map_one, one_mul]
      rfl
  unramified _ := Iff.rfl

section Transport

theorem inv_map_hom_apply {C : Type*} [Category C] {F F' : C ⥤ GrpCat.{0}} (φ : F ≅ F')
    {A B : C} (f : A ⟶ B) (y : F.obj A) :
    (φ.inv.app B).hom ((F'.map f).hom ((φ.hom.app A).hom y)) = (F.map f).hom y := by
  change (φ.hom.app A ≫ F'.map f ≫ φ.inv.app B).hom y = _
  rw [← φ.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

theorem hom_inv_app_apply {C : Type*} [Category C] {F F' : C ⥤ GrpCat.{0}} (φ : F ≅ F') (X : C)
    (y : F'.obj X) : (φ.hom.app X).hom ((φ.inv.app X).hom y) = y := by
  change (φ.inv.app X ≫ φ.hom.app X).hom y = y
  rw [Iso.inv_hom_id_app]
  rfl

/-- Maps of group functors preserve adelic families. -/
theorem isAdelicFamily_map {H H' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : H ⟶ H') {p : ℕ}
    {x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ])}
    (h : ComplementaryLemmas.IsAdelicFamily H p x) :
    ComplementaryLemmas.IsAdelicFamily H' p fun ℓ _ hℓ =>
      (φ.app ((restrictScalars ℚ ℚ_[ℓ]).obj (.of ℚ_[ℓ] ℚ_[ℓ]))).hom (x ℓ hℓ) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(φ.app _).hom y, fun ℓ _ hℓ => ?_⟩
  have n := congrArg (fun f => f.hom y) (φ.naturality (ComplementaryLemmas.adelesToPadic ℓ))
  exact n.symm.trans (congrArg
    (fun z => (φ.app ((restrictScalars ℚ ℚ_[ℓ]).obj (.of ℚ_[ℓ] ℚ_[ℓ]))).hom z) (hy ℓ hℓ))

/-- Isomorphisms of group functors preserve and reflect adelic families. -/
theorem isAdelicFamily_iff {H H' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : H ≅ H') {p : ℕ}
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
      (restrictScalars ℚ ℚ_[ℓ] ⋙ H').obj (.of ℚ_[ℓ] ℚ_[ℓ])) :
    ComplementaryLemmas.IsAdelicFamily H' p x ↔ ComplementaryLemmas.IsAdelicFamily H p fun ℓ _ hℓ =>
      (φ.inv.app ((restrictScalars ℚ ℚ_[ℓ]).obj (.of ℚ_[ℓ] ℚ_[ℓ]))).hom (x ℓ hℓ) := by
  refine ⟨fun h => isAdelicFamily_map φ.inv h, fun h => ?_⟩
  obtain ⟨y, hy⟩ := isAdelicFamily_map φ.hom h
  exact ⟨y, fun ℓ _ hℓ => (hy ℓ hℓ).trans (hom_inv_app_apply φ _ _)⟩

variable {k : Type} [CommRing k] {Ω : Type} [CommRing Ω] [Algebra k Ω]

/-- The inner twisting `φ ∘ a : H₀ → H'` for an inner twisting `a : H₀ → H` and `φ : H ≅ H'`
over `k`; the cocycle is unchanged. -/
def innerTwistTrans {H₀ H H' : CommAlgCat.{0} k ⥤ GrpCat.{0}} (a : InnerTwist k Ω H₀ H)
    (φ : H ≅ H') : InnerTwist k Ω H₀ H' where
  iso := a.iso ≪≫ Functor.isoWhiskerLeft _ φ
  isInner τ := by
    obtain ⟨g, hg⟩ := a.isInner τ
    refine ⟨g, fun x => ?_⟩
    change (a.iso.inv.app _).hom ((φ.inv.app _).hom ((H'.map _).hom ((φ.hom.app _).hom
      ((a.iso.hom.app _).hom ((H₀.map (galoisHom k Ω τ.symm)).hom x))))) = _
    rw [inv_map_hom_apply]
    exact hg x

/-- The inversion `x ↦ x⁻¹` of a commutative group functor, as an automorphism. -/
def invIso (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) (hH : ∀ A (x y : H.obj A), Commute x y) :
    H ≅ H :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    { toFun := fun x => x⁻¹
      invFun := fun x => x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => by rw [mul_inv_rev, (hH A y⁻¹ x⁻¹).eq] }) fun f => by
    ext x
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, MulEquiv.toGrpIso_hom, GrpCat.hom_ofHom,
      MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk, map_inv]

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {p : ℕ} [Fact p.Prime]
  {L : Type} [CommRing L] [Algebra ℚ_[p] L] {σ : L ≃ₐ[ℚ_[p]] L} {γ₀ : G.obj (.of ℚ ℚ)}
  {γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ])}
  {δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)}

/-- The comparison `u ∘ j ∘ a` is unchanged when `a`, `j` are replaced by `φ ∘ a`, `j ∘ φ⁻¹`. -/
theorem isInnerComparison_trans {I I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    {a : InnerTwist ℚ (AlgebraicClosure ℚ) (centralizer G γ₀) I} (φ : I ≅ I')
    {K : Type} [Field K] [Algebra ℚ K] {J : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    {j : restrictScalars ℚ K ⋙ I ≅ J}
    {u : J.obj (.of K (AlgebraicClosure K)) →*
      G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)))}
    {c : G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)))}
    (h : ComplementaryLemmas.IsInnerComparison a j u c) :
    ComplementaryLemmas.IsInnerComparison (innerTwistTrans a φ)
      (Functor.isoWhiskerLeft (restrictScalars ℚ K) φ.symm ≪≫ j) u c := by
  obtain ⟨ι, g, h1, h2⟩ := h
  refine ⟨ι, g, h1, fun x => ?_⟩
  change u ((j.hom.app _).hom ((φ.inv.app _).hom ((I'.map _).hom ((φ.hom.app _).hom
    ((a.iso.hom.app _).hom x))))) = _
  rw [inv_map_hom_apply]
  exact h2 x

/-- The system `(I', φ ∘ a, (j_ℓ ∘ φ⁻¹))` obtained from `(I, a, (j_ℓ))` and `φ : I ≅ I'`. -/
def transport (S : KottwitzTriple.InnerTwistingSystem G p L σ γ₀ γ δ)
    {I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : S.I ≅ I') :
    KottwitzTriple.InnerTwistingSystem G p L σ γ₀ γ δ where
  I := I'
  isCorepresentable := by
    have := S.isCorepresentable
    first
    | exact isCorepresentable_of_natIso _ (Functor.isoWhiskerRight φ (forget GrpCat.{0}))
    | obtain ⟨X, ⟨r⟩⟩ := this
      exact ⟨X, ⟨r.ofIso (Functor.isoWhiskerRight φ (forget GrpCat.{0}))⟩⟩
  a := innerTwistTrans S.a φ
  j ℓ _ hℓ := Functor.isoWhiskerLeft _ φ.symm ≪≫ S.j ℓ hℓ
  jp := Functor.isoWhiskerLeft _ φ.symm ≪≫ S.jp
  anisotropic μ A t y := by
    let ψ := Functor.isoWhiskerLeft (restrictScalars ℚ ℝ) φ
    have h := (S.anisotropic (μ ≫ ψ.inv) A t ((ψ.inv.app A).hom y)).map (ψ.hom.app A).hom
    rw [hom_inv_app_apply] at h
    change Commute ((ψ.hom.app A).hom ((ψ.inv.app A).hom ((μ.app A).hom t))) y at h
    rwa [hom_inv_app_apply] at h
  compatible ℓ _ hℓ := isInnerComparison_trans φ (S.compatible ℓ hℓ)
  compatible_p := by
    first
    | exact S.compatible_p.imp fun _ h => isInnerComparison_trans φ h
    | exact isInnerComparison_trans φ S.compatible_p
    | exact fun e => isInnerComparison_trans φ (S.compatible_p e)
  unramified x := (isAdelicFamily_iff φ x).trans (S.unramified _)

/-- `φ : I ≅ I'` is an isomorphism `(I, a, (j_ℓ)) ≅ (I', φ ∘ a, (j_ℓ ∘ φ⁻¹))` (with `g = 1`). -/
def isoTransport (S : KottwitzTriple.InnerTwistingSystem G p L σ γ₀ γ δ)
    {I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : S.I ≅ I') :
    KottwitzTriple.InnerTwistingSystem.Iso S (transport S φ) where
  iso := φ
  a_inner := ⟨1, fun x => by
    simp only [one_mul, inv_one, mul_one]
    rfl⟩
  j_comp ℓ _ hℓ := by
    change Functor.whiskerLeft _ φ.hom ≫ Functor.whiskerLeft _ φ.inv ≫ (S.j ℓ hℓ).hom = _
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, φ.hom_inv_id, Functor.whiskerLeft_id',
      Category.id_comp]
  jp_comp := by
    change Functor.whiskerLeft _ φ.hom ≫ Functor.whiskerLeft _ φ.inv ≫ S.jp.hom = _
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, φ.hom_inv_id, Functor.whiskerLeft_id',
      Category.id_comp]

end Transport

/-- The inversion automorphism `x ↦ x⁻¹` of `𝔾_m` over `ℚ`. -/
def invGm : Gm ≅ Gm := invIso Gm fun A => commute_comp_Gm (K := ℚ) A

/-- The system for `(2; 2, 2)` of `𝔾_m` transported along the inversion of `I = 𝔾_m`:
`a' = a⁻¹`, `j'_ℓ = j_ℓ ∘ inv`, `j'_p = j_p ∘ inv`. -/
def innerTwistingSystemGmInv :
    KottwitzTriple.InnerTwistingSystem Gm 2 ℚ_[2] AlgEquiv.refl gamma0 gammaEll delta :=
  transport innerTwistingSystemGm invGm

/-- The isomorphism of systems `(𝔾_m, a, (j_ℓ)) ≅ (𝔾_m, a⁻¹, (j_ℓ ∘ inv))` for the Kottwitz triple
`(2; 2, 2)` of `𝔾_m` at `p = 2`, `n = 1`, given by `φ = inversion` of `I = 𝔾_m` (not the
identity: `φ(2) = 1/2`). -/
def innerTwistingSystemGmIso :
    KottwitzTriple.InnerTwistingSystem.Iso innerTwistingSystemGm innerTwistingSystemGmInv :=
  isoTransport innerTwistingSystemGm invGm

/-- `φ` is not the identity: it sends `γ₀ = 2 ∈ I(ℚ) = ℚˣ` to `1/2`. -/
theorem innerTwistingSystemGmIso_apply_ne :
    (innerTwistingSystemGmIso.iso.hom.app (.of ℚ ℚ)).hom gamma0 ≠ gamma0 := by
  intro h
  have h' := congrArg (fun u : ℚˣ => (u : ℚ)) h
  change ((2 : ℚ)⁻¹) = 2 at h'
  norm_num at h'

end NT.Witnesses.AlgebraicGeometry.Shimura.KottwitzTriple
