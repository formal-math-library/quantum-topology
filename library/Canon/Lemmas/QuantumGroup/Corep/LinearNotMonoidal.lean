import Canon.Lemmas.QuantumGroup.Corep.AbelianGroupMatrices
import Canon.QuantumGroup.Corepresentation

/-!
# A linear equivalence of corepresentation categories that is not monoidal

The corepresentations of the cyclic group of order four and those of Klein's four-group are both
the finite-dimensional Hilbert spaces with an orthogonal decomposition in four parts, so the
categories are equivalent as `ℂ`-linear dagger categories.  They are not monoidally equivalent:
every character of Klein's group squares to the trivial one.

## Main results

* `CompactMatrixQuantumGroup.exists_linearEquivalence_cyclicFour_kleinFour`
* `CompactMatrixQuantumGroup.not_isMonoidallyEquivalent_cyclicFour_kleinFour`
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix

namespace CompactMatrixQuantumGroup.AbelianGroup

variable {H : Type} [Fintype H] [DecidableEq H] [AddCommGroup H] {n d : ℕ}
  {χ : Fin n → AddChar H ℂ} {hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h}

/-- The matrix of a corepresentation at a point. -/
def value (V : UnitaryCorep (ofFiniteAbelian χ hχ)) (g : H) :
    Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  pointValue (H := H) V.mat g

theorem value_mem_unitary (V : UnitaryCorep (ofFiniteAbelian χ hχ)) (g : H) :
    value V g ∈ unitary (Matrix (Fin V.dim) (Fin V.dim) ℂ) :=
  pointValue_mem_unitary V.mat_mem_unitary g

theorem value_add (V : UnitaryCorep (ofFiniteAbelian χ hχ)) (g h : H) :
    value V (g + h) = value V g * value V h :=
  pointValue_add V.comul_mat g h

theorem value_zero (V : UnitaryCorep (ofFiniteAbelian χ hχ)) : value V 0 = 1 :=
  pointValue_zero V.mat_mem_unitary V.comul_mat

/-- A unitary representation of the group as a corepresentation. -/
def ofRep (ρ : H → Matrix (Fin d) (Fin d) ℂ)
    (hu : ∀ g, ρ g ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (hm : ∀ g h, ρ (g + h) = ρ g * ρ h) : UnitaryCorep (ofFiniteAbelian χ hχ) where
  dim := d
  mat := functionMatrix ρ
  mat_mem_unitary := functionMatrix_mem_unitary hu
  comul_mat := groupComul_functionMatrix hm

/-- An intertwiner is a matrix that intertwines the values at every point. -/
theorem mem_intertwiners_iff (V W : UnitaryCorep (ofFiniteAbelian χ hχ))
    (T : Matrix (Fin W.dim) (Fin V.dim) ℂ) :
    T ∈ UnitaryCorep.intertwiners V W ↔ ∀ g, T * value V g = value W g * T := by
  have hl : ∀ (g : H) i j,
      ((UnitaryCorep.scalarMat (G := ofFiniteAbelian χ hχ) T * V.mat :
        Matrix _ _ (H → ℂ)) i j) g = (T * value V g) i j :=
    fun g i j => (congrArg (fun f : H → ℂ => f g) Matrix.mul_apply).trans
      ((Finset.sum_apply g _ _).trans Matrix.mul_apply.symm)
  have hr : ∀ (g : H) i j,
      ((W.mat * UnitaryCorep.scalarMat (G := ofFiniteAbelian χ hχ) T :
        Matrix _ _ (H → ℂ)) i j) g = (value W g * T) i j :=
    fun g i j => (congrArg (fun f : H → ℂ => f g) Matrix.mul_apply).trans
      ((Finset.sum_apply g _ _).trans (Eq.symm (by rw [Matrix.mul_apply]; rfl)))
  refine ⟨fun h g => Matrix.ext fun i j => ?_, fun h => Matrix.ext fun i j => funext fun g => ?_⟩
  · exact ((hl g i j).symm.trans
      (congrFun (congrFun (congrFun (UnitaryCorep.mem_intertwiners.1 h) i) j) g)).trans (hr g i j)
  · exact (hl g i j).trans ((congrFun (congrFun (h g) i) j).trans (hr g i j).symm)

theorem value_one_pow_four (V : UnitaryCorep cyclicFour) : value V 1 ^ 4 = 1 :=
  pow_four_eq_one (value_zero V) (value_add V)

/-- The corepresentation of Klein's four-group with the same isotypic parts. -/
def toKlein (V : UnitaryCorep cyclicFour) : UnitaryCorep kleinFour :=
  ofRep (kleinValues (value V 1))
    (kleinValues_mem_unitary (value_mem_unitary V 1) (value_one_pow_four V))
    (kleinValues_add (value_one_pow_four V))

theorem mem_intertwiners_toKlein_iff (V W : UnitaryCorep cyclicFour)
    (T : Matrix (Fin W.dim) (Fin V.dim) ℂ) :
    T ∈ UnitaryCorep.intertwiners (toKlein V) (toKlein W) ↔
      T ∈ UnitaryCorep.intertwiners V W :=
  (mem_intertwiners_iff (toKlein V) (toKlein W) T).trans
    ((intertwines_kleinValues_iff (value_one_pow_four V) (value_one_pow_four W) T).trans
      ((intertwines_cyclic_iff (value_zero V) (value_add V) (value_zero W) (value_add W)
          T).symm.trans
        (mem_intertwiners_iff V W T).symm))

/-- The functor from the corepresentations of the cyclic group to those of Klein's group that
keeps intertwiners. -/
def kleinFunctor : UnitaryCorep cyclicFour ⥤ UnitaryCorep kleinFour where
  obj := toKlein
  map {V W} f := UnitaryCorep.homMk (V := toKlein V) (W := toKlein W)
    (UnitaryCorep.Hom.matrix (V := V) (W := W) f) ((mem_intertwiners_toKlein_iff V W _).2 f.2)

theorem kleinFunctor_additive : kleinFunctor.Additive := ⟨fun {_ _ _ _} => rfl⟩

theorem kleinFunctor_linear : kleinFunctor.Linear ℂ := ⟨fun _ _ => rfl⟩

theorem kleinFunctor_isEquivalence : kleinFunctor.IsEquivalence where
  faithful := ⟨fun {V W f g} h => UnitaryCorep.hom_ext
    (congrArg (fun φ => UnitaryCorep.Hom.matrix φ) h :)⟩
  full := ⟨fun {V W} f => ⟨UnitaryCorep.homMk
    (UnitaryCorep.Hom.matrix (V := kleinFunctor.obj V) (W := kleinFunctor.obj W) f)
    ((mem_intertwiners_toKlein_iff V W _).1 f.2), rfl⟩⟩
  essSurj := ⟨fun V => by
    obtain ⟨t, htu, ht4, ht⟩ :=
      exists_kleinValues_eq (value_mem_unitary V) (value_zero V) (value_add V)
    let W : UnitaryCorep cyclicFour := ofRep (fun k : ZMod 4 => t ^ k.val)
      (fun k => pow_mem htu _)
      (fun k l => by simp only [ZMod.val_add, ← pow_eq_pow_mod _ ht4, pow_add])
    refine ⟨W, ⟨UnitaryCorep.castIso rfl (Matrix.ext fun i j => funext fun x => ?_)⟩⟩
    exact congrFun (congrFun ((congrArg (kleinValues · x) (pow_one t)).trans (ht x)) i) j⟩

theorem isDaggerFunctor_kleinFunctor : TensorCat.IsDaggerFunctor kleinFunctor :=
  fun _ _ _ => rfl

theorem value_klein_sq (V : UnitaryCorep kleinFour) (x : ZMod 2 × ZMod 2) :
    value V x * value V x = 1 := by
  rw [← value_add, show x + x = 0 from by revert x; decide, value_zero]

end CompactMatrixQuantumGroup.AbelianGroup

namespace CompactMatrixQuantumGroup

open AbelianGroup

/-- The corepresentation categories of the cyclic group of order four and of Klein's four-group
are equivalent as `ℂ`-linear dagger categories. -/
theorem exists_linearEquivalence_cyclicFour_kleinFour :
    ∃ (F : UnitaryCorep cyclicFour ⥤ UnitaryCorep kleinFour) (_ : F.Additive),
      F.Linear ℂ ∧ F.IsEquivalence ∧ TensorCat.IsDaggerFunctor F :=
  ⟨kleinFunctor, kleinFunctor_additive, kleinFunctor_linear, kleinFunctor_isEquivalence,
    isDaggerFunctor_kleinFunctor⟩

/-- An irreducible corepresentation of Klein's four-group squares to the trivial one. -/
theorem nonempty_tensor_self_iso_kleinFour (V : UnitaryCorep kleinFour) (hV : V.IsIrreducible) :
    Nonempty (V.tensor V ≅ UnitaryCorep.trivial kleinFour) := by
  have hscal : ∀ x, ∃ c : ℂ, value V x = c • 1 := fun x => by
    obtain ⟨c, hc⟩ := hV.2 (UnitaryCorep.homMk (value V x) ((mem_intertwiners_iff V V _).2
      fun y => by rw [← value_add, ← value_add, add_comm]))
    exact ⟨c, congrArg (fun φ => UnitaryCorep.Hom.matrix φ) hc⟩
  choose c hc using hscal
  have hdim : V.dim = 1 := by
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 hV.1)
    by_contra hlt
    let p : Fin V.dim := ⟨0, by omega⟩
    let q : Fin V.dim := ⟨1, by omega⟩
    obtain ⟨e, he⟩ := hV.2 (UnitaryCorep.homMk (Matrix.single p q 1)
      ((mem_intertwiners_iff V V _).2 fun y => by
        rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]))
    have h1 := congrFun (congrFun (congrArg (fun φ => UnitaryCorep.Hom.matrix φ) he) p) q
    simp [p, q, Fin.ext_iff] at h1
  refine ⟨UnitaryCorep.castIso ((congrArg₂ (· * ·) hdim hdim).trans (one_mul 1))
    (finKron_ext fun i k j l => funext fun x => ?_)⟩
  have : Subsingleton (Fin V.dim) := hdim ▸ inferInstance
  obtain rfl := Subsingleton.elim i j
  obtain rfl := Subsingleton.elim k i
  obtain rfl := Subsingleton.elim l k
  refine (congrFun (finKron_apply V.mat V.mat l l l l) x).trans ?_
  have hsq := congrFun (congrFun (value_klein_sq V x) l) l
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ l, Matrix.one_apply_eq] at hsq
  refine hsq.trans ?_
  exact (congrFun (Matrix.one_apply_eq (α := ZMod 2 × ZMod 2 → ℂ) (0 : Fin 1)) x).symm.trans
    (congrFun (congrArg₂ (1 : Matrix (Fin 1) (Fin 1) (ZMod 2 × ZMod 2 → ℂ))
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)) x)

/-- The cyclic group of order four and Klein's four-group are not monoidally equivalent, though
their categories of corepresentations are equivalent as linear dagger categories. -/
theorem not_isMonoidallyEquivalent_cyclicFour_kleinFour :
    ¬IsMonoidallyEquivalent cyclicFour kleinFour := by
  rintro ⟨F, _, _, _, _, -⟩
  let χ := UnitaryCorep.fundamental cyclicFour
  let p : Fin χ.dim := ⟨0, Nat.one_pos⟩
  have : Subsingleton (Fin χ.dim) := inferInstanceAs (Subsingleton (Fin 1))
  have hirr : (F.obj χ).IsIrreducible := by
    refine ⟨fun h0 => ?_, fun f => ?_⟩
    · have hid : 𝟙 (F.obj χ) = 0 :=
        UnitaryCorep.hom_ext (Matrix.ext fun i => absurd i.2 (by omega))
      have h : 𝟙 χ = 0 := F.map_injective (by rw [F.map_id, F.map_zero, hid])
      have h' := congrFun (congrFun (congrArg (fun φ => UnitaryCorep.Hom.matrix φ) h) p) p
      simp at h'
    · obtain ⟨g, rfl⟩ := F.map_surjective f
      refine ⟨UnitaryCorep.Hom.matrix g p p, ?_⟩
      rw [← F.map_id, ← F.map_smul]
      refine congrArg F.map (UnitaryCorep.hom_ext (Matrix.ext fun i j => ?_))
      simp [Subsingleton.elim i p, Subsingleton.elim j p]
  obtain ⟨e⟩ := nonempty_tensor_self_iso_kleinFour _ hirr
  let i : χ.tensor χ ≅ UnitaryCorep.trivial cyclicFour :=
    F.preimageIso ((Functor.Monoidal.μIso F χ χ).symm ≪≫ e ≪≫ Functor.Monoidal.εIso F)
  have : Subsingleton (Fin (χ.tensor χ).dim) := inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Fin (UnitaryCorep.trivial cyclicFour).dim) :=
    inferInstanceAs (Subsingleton (Fin 1))
  let r : Fin (χ.tensor χ).dim := ⟨0, Nat.one_pos⟩
  let s : Fin (UnitaryCorep.trivial cyclicFour).dim := ⟨0, Nat.one_pos⟩
  have hT : UnitaryCorep.Hom.matrix i.hom = 0 := by
    refine Matrix.ext fun u v => ?_
    have h := congrFun (congrFun ((mem_intertwiners_iff _ _ _).1 i.hom.2 1) u) v
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ v,
      Fintype.sum_subsingleton _ u] at h
    have hv : ∀ w, value (χ.tensor χ) 1 w w = -1 := fun w => by
      obtain ⟨⟨w₁, w₂⟩, rfl⟩ := (finProdFinEquiv (m := 1) (n := 1)).surjective w
      refine (congrFun (finKron_apply χ.mat χ.mat w₁ w₂ w₁ w₂) 1).trans ?_
      change (Matrix.diagonal fun _ : Fin 1 => (quarterChar : ZMod 4 → ℂ)) w₁ w₁ 1 *
        (Matrix.diagonal fun _ : Fin 1 => (quarterChar : ZMod 4 → ℂ)) w₂ w₂ 1 = -1
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      change Complex.I ^ (1 : ZMod 4).val * Complex.I ^ (1 : ZMod 4).val = -1
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, Complex.I_mul_I]
    have hw : value (UnitaryCorep.trivial cyclicFour) 1 u u = 1 :=
      congrFun (Matrix.one_apply_eq (α := ZMod 4 → ℂ) u) 1
    rw [hv, hw, one_mul, mul_neg, mul_one] at h
    exact neg_eq_self.1 h
  have h1 := congrArg (fun φ => UnitaryCorep.Hom.matrix φ) i.hom_inv_id
  simp only [UnitaryCorep.matrix_comp, UnitaryCorep.matrix_id] at h1
  rw [hT, Matrix.mul_zero] at h1
  exact zero_ne_one ((congrFun (congrFun h1 r) r).trans (Matrix.one_apply_eq r))

end CompactMatrixQuantumGroup
