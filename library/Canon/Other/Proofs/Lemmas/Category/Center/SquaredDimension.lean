import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.Lemmas.Category.Center.Finiteness
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Retract
import Canon.Other.Proofs.Lemmas.Category.Center.TraceAverage
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Splitting
import Canon.Other.Proofs.Lemmas.Category.SquaredNorm

/-!
# The centre of a fusion category and its global dimension

Over an algebraically closed field the centre of a fusion category of non-zero global dimension is
fusion, and its global dimension is the square of that of the category. No pivotal structure is
used: on each simple object one isomorphism with the double dual is chosen. The squared norms of
the simple objects of the centre are expanded over the simple objects of the category, and the
left trace of an average on the induced objects evaluates the sum.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

namespace DrinfeldCenter

variable (k) in
/-- The chosen isomorphism of a simple object with its double dual. -/
noncomputable def simpleDoubleDualIso (s : SimpleClass C) : s.rep ≅ ((s.rep)ᘁ)ᘁ :=
  (nonempty_doubleDual_iso k s.rep).some

omit [IsAlgClosed k] in
/-- The right trace of the inverse of the chosen isomorphism is a scalar. -/
theorem rightQuantumTrace_simpleDoubleDualIso (s : SimpleClass C) :
    rightQuantumTrace (simpleDoubleDualIso k s).inv =
      endScalar k (rightQuantumTrace (simpleDoubleDualIso k s).inv) • 𝟙 (𝟙_ C) :=
  (endScalar_smul_id _).symm

omit [IsAlgClosed k] in
/-- The left trace of the chosen isomorphism is a scalar. -/
theorem leftQuantumTrace_simpleDoubleDualIso (s : SimpleClass C) :
    leftQuantumTrace (simpleDoubleDualIso k s).hom =
      endScalar k (leftQuantumTrace (simpleDoubleDualIso k s).hom) • 𝟙 (𝟙_ C) :=
  (endScalar_smul_id _).symm

/-- The products of the two traces of the chosen isomorphisms sum to the global dimension. -/
theorem sum_simpleDoubleDualIso_eq_globalDim [Fintype (SimpleClass C)] :
    ∑ s : SimpleClass C, endScalar k (rightQuantumTrace (simpleDoubleDualIso k s).inv) *
      endScalar k (leftQuantumTrace (simpleDoubleDualIso k s).hom) = globalDim k C := by
  rw [globalDim]
  exact Finset.sum_congr (by ext; simp) fun s _ => mul_comm _ _

/-- The centre of a fusion category of non-zero global dimension is fusion. -/
theorem isFusionCategory_of_globalDim_ne_zero (hdim : globalDim k C ≠ 0) :
    IsFusionCategory k (DrinfeldCenter C) := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have hD : ∑ᶠ s : SimpleClass C, endScalar k (rightQuantumTrace (simpleDoubleDualIso k s).inv) *
      endScalar k (leftQuantumTrace (simpleDoubleDualIso k s).hom) ≠ 0 := by
    rwa [finsum_eq_sum_of_fintype, sum_simpleDoubleDualIso_eq_globalDim]
  have hid : (𝟙 (𝟙_ (DrinfeldCenter C)) : 𝟙_ (DrinfeldCenter C) ⟶ _) ≠ 0 := fun h => by
    have h' : 𝟙 (𝟙_ C) = 0 := congrArg (·.f) h
    exact (zero_ne_one : (0 : k) ≠ 1)
      ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h']))
  exact
    { toIsSemisimpleCategory := isSemisimpleCategory k _ _ rightQuantumTrace_simpleDoubleDualIso
        leftQuantumTrace_simpleDoubleDualIso hD
      finiteDimensional_hom := finite_hom_drinfeldCenter k
      finite_simpleClass := finite_simpleClass _ _ rightQuantumTrace_simpleDoubleDualIso
        leftQuantumTrace_simpleDoubleDualIso hD
      finrank_end_unit := finrank_eq_one (𝟙 _) hid fun f =>
        ⟨endScalar k (X := 𝟙_ C) f.f, hom_ext (endScalar_smul_id (X := 𝟙_ C) f.f)⟩ }

omit [IsAlgClosed k] in
/-- An endomorphism of the unit of the centre has the scalar of its underlying morphism. -/
theorem endScalar_unit_f [IsFusionCategory k (DrinfeldCenter C)]
    (f : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C)) :
    endScalar k f = endScalar k (X := 𝟙_ C) f.f :=
  endScalar_eq_iff.2 (hom_ext (endScalar_smul_id (X := 𝟙_ C) f.f).symm)

/-- The global dimension of the centre is the square of that of the category. -/
theorem globalDim_eq_sq [IsFusionCategory k (DrinfeldCenter C)] :
    globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := simple_unit k (C := C)
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  have hs := isSplittingFamily_simpleRep k (C := C)
  have hZ := isSplittingFamily_simpleRep k (C := DrinfeldCenter C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  set δ : SimpleClass C → k :=
    fun s => endScalar k (rightQuantumTrace (simpleDoubleDualIso k s).inv)
  set e : SimpleClass C → k := fun s => endScalar k (leftQuantumTrace (simpleDoubleDualIso k s).hom)
  have hδ : ∀ s, rightQuantumTrace (simpleDoubleDualIso k s).inv = δ s • 𝟙 (𝟙_ C) :=
    rightQuantumTrace_simpleDoubleDualIso
  have he : ∀ s, leftQuantumTrace (simpleDoubleDualIso k s).hom = e s • 𝟙 (𝟙_ C) :=
    leftQuantumTrace_simpleDoubleDualIso
  have hδ0 : ∀ s, δ s ≠ 0 := fun s h0 => rightQuantumTrace_ne_zero_of_simple k s.rep
    (simpleDoubleDualIso k s) (by rw [hδ, h0, zero_smul])
  have hnorm : ∀ s : SimpleClass C, squaredNorm k s.rep = e s * δ s := fun s => rfl
  obtain ⟨eu⟩ := SimpleClass.rep_mk (𝟙_ C)
  have hu : δ (SimpleClass.mk (𝟙_ C)) •
      leftQuantumTrace (simpleDoubleDualIso k (SimpleClass.mk (𝟙_ C))).hom = 𝟙 (𝟙_ C) := by
    rw [he, smul_smul, mul_comm, ← hnorm, squaredNorm_congr k eu, squaredNorm_unit, one_smul]
  choose I inc prj H using fun X : C => exists_isInduced hs eu h1 hδ hδ0 hu X
  let φ : ∀ W : SimpleClass (DrinfeldCenter C), W.rep ≅ ((W.rep)ᘁ)ᘁ := simpleDoubleDualIso k
  let a : ∀ W : SimpleClass (DrinfeldCenter C), W.rep.1 ≅ ((W.rep.1)ᘁ)ᘁ :=
    fun W => (forget C).mapIso (φ W)
  let τ : SimpleClass (DrinfeldCenter C) → SimpleClass C → k := fun W j =>
    LinearMap.trace k (j.rep ⟶ W.rep.1) (doubleDualConj k (simpleDoubleDualIso k j).hom (a W).inv)
  let L : SimpleClass (DrinfeldCenter C) → k := fun W => endScalar k (leftQuantumTrace (φ W).hom)
  have hR : ∀ W, endScalar k (rightQuantumTrace (φ W).inv) = ∑ j, τ W j * δ j := fun W => by
    rw [endScalar_unit_f]
    change endScalar k (rightQuantumTrace (a W).inv) = _
    rw [endScalar_eq_iff]
    rw [hs.rightQuantumTrace_eq_sum (simpleDoubleDualIso k), Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [hδ, smul_smul]
  have hL : ∀ j, ∑ W, τ W j * L W = (∑ i, δ i * e i) * e j := fun j => by
    let g : I j.rep ⟶ (((I j.rep)ᘁ)ᘁ : DrinfeldCenter C) :=
      averageHom (Y := (((I j.rep)ᘁ)ᘁ : DrinfeldCenter C)) hs h1 hδ
      (prj j.rep ≫ (simpleDoubleDualIso k j).hom ≫ ((inc j.rep)ᘁ)ᘁ)
    have htr : ∀ W : SimpleClass (DrinfeldCenter C),
        LinearMap.trace k (I j.rep ⟶ W.rep) (doubleDualConj k g (φ W).inv) = τ W j := fun W => by
      let Φ := (H j.rep).homEquiv h1 hδ hu W.rep
      have hconj : doubleDualConj k (simpleDoubleDualIso k j).hom (a W).inv =
          Φ.conj (doubleDualConj k g (φ W).inv) := by
        refine LinearMap.ext fun f => ?_
        obtain ⟨f, rfl⟩ := Φ.surjective f
        rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
        change (simpleDoubleDualIso k j).hom ≫ ((inc j.rep ≫ f.f)ᘁ)ᘁ ≫ (a W).inv =
          inc j.rep ≫ (g ≫ (fᘁ)ᘁ ≫ (φ W).inv).f
        have hg : inc j.rep ≫ g.f = (simpleDoubleDualIso k j).hom ≫ ((inc j.rep)ᘁ)ᘁ :=
          incl_comp_average hs eu hu (H j.rep).braiding (Z := (((I j.rep)ᘁ)ᘁ : DrinfeldCenter C)) _
        change _ = inc j.rep ≫ g.f ≫ ((fᘁ)ᘁ).f ≫ (a W).inv
        rw [reassoc_of% hg]
        simp only [rightAdjointMate_f, comp_rightAdjointMate, Category.assoc]
        exact (Category.assoc _ _ _).symm
      rw [show τ W j = LinearMap.trace k _ (Φ.conj (doubleDualConj k g (φ W).inv)) from
        congrArg _ hconj, LinearMap.trace_conj']
    have hsum := congrArg (endScalar k) (hZ.leftQuantumTrace_eq_sum φ g)
    calc ∑ W, τ W j * L W = endScalar k (leftQuantumTrace g) := by
          rw [hsum]
          symm
          rw [endScalar_eq_iff, Finset.sum_smul]
          exact Finset.sum_congr rfl fun W _ => by rw [htr, mul_smul, endScalar_smul_id]
      _ = _ := by
        rw [endScalar_unit_f]
        change endScalar k (leftQuantumTrace g.f) = _
        rw [endScalar_eq_iff]
        refine (leftQuantumTrace_average e he (I j.rep) _).trans ?_
        rw [mul_smul, ← he j]
        congr 1
        refine (leftQuantumTrace_comp (prj j.rep) _).trans ?_
        refine congrArg leftQuantumTrace ((Category.assoc _ _ _).trans ?_)
        have hip : ((inc j.rep)ᘁ)ᘁ ≫ ((prj j.rep)ᘁ)ᘁ = 𝟙 ((j.repᘁ)ᘁ : C) := by
          rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, (H j.rep).incl_proj,
            rightAdjointMate_id, rightAdjointMate_id]
        exact (congrArg ((simpleDoubleDualIso k j).hom ≫ ·) hip).trans (Category.comp_id _)
  have hC : globalDim k C = ∑ i, δ i * e i := sum_simpleDoubleDualIso_eq_globalDim.symm
  calc globalDim k (DrinfeldCenter C) = ∑ W, L W * ∑ j, τ W j * δ j := by
        rw [globalDim]
        refine Finset.sum_congr (by ext; simp) fun W _ => ?_
        rw [← hR]
        rfl
    _ = ∑ j, δ j * ∑ W, τ W j * L W := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun W _ => by ring
    _ = globalDim k C ^ 2 := by
        simp only [hL]
        rw [hC, sq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

end DrinfeldCenter

end Canon
