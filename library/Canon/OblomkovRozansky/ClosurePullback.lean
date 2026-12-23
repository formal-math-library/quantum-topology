import Canon.MatrixFactorization.Equivariant.Merge
import Canon.OblomkovRozansky.ReducedSpace

/-!
# Pullback along the closure map

The closure map `j_e` carries a triple `(X, Y, v)` to the point `(X, 1, Y)` of the reduced space,
and the action of `B` to that of the diagonal of `B²`.  A factorization of a function that vanishes
on its image, such as the reduced potential, pulls back to a factorization of zero on the triples.

## Main definitions

* `FurtherTheory.closureMap n`: the closure map.
* `FurtherTheory.closurePullback`: the pullback of factorizations along it.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ}

/-! ### The closure map -/

/-- The point `(X, 1, Y)` of a triple `(X, Y, v)`. -/
def unitPoint (p : FreeTriple n) : ReducedPoint n :=
  ReducedPoint.mk p.X 1 p.Y p.upper fun _ _ h => p.strictlyUpper h

/-- The closure map `(X, Y, v) ↦ (X, 1, Y)`. -/
abbrev closureMap (n : ℕ) : (freeTripleSpace n).Point → (reducedSpace n).Point :=
  unitPoint

/-- The diagonal embedding of `B × T_sc` in `B² × T_sc`. -/
def diagonalHom (n : ℕ) : EquivGroup Unit n 1 →* EquivGroup Unit n 2 where
  toFun h := ((), fun _ => h.2.1 0, h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal embedding of `T × T_sc` in `T² × T_sc`. -/
def diagonalStrong (n : ℕ) : StrongGroup Unit n 1 →* StrongGroup Unit n 2 where
  toFun s := ((), fun _ => s.2.1 0, s.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonalHom_strongIncl (s : StrongGroup Unit n 1) :
    diagonalHom n (strongIncl Unit n 1 s) = strongIncl Unit n 2 (diagonalStrong n s) :=
  rfl

theorem diagonalHom_rootSubgroup (a : Root n 1) (t : ℂ) :
    diagonalHom n (rootSubgroup a t) = BorelSpace.groupIncl () *
      (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t) := by
  have hc : a.copy = 0 := Subsingleton.elim _ _
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
  · fin_cases k <;> simp [diagonalHom, rootSubgroup, hc]
  · simp [diagonalHom, rootSubgroup]

theorem unitPoint_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    unitPoint (h • p) = diagonalHom n h • unitPoint p := by
  refine ReducedPoint.ext ?_ ?_ ?_
  · simp [ReducedPoint.smul_X, diagonalHom, unitPoint, FreeTriple.pair, conj,
      show (h • p).X = pairFactor h 0 • conj (matrixPart h) p.pair 0 from rfl, pairFactor]
  · simp [ReducedPoint.smul_g, diagonalHom, unitPoint]
  · simp [ReducedPoint.smul_Y, diagonalHom, unitPoint, FreeTriple.pair, conj,
      show (h • p).Y = pairFactor h 1 • conj (matrixPart h) p.pair 1 from rfl, pairFactor]

theorem comp_unitPoint_mem {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) :
    (fun p => a (unitPoint p)) ∈ FreeTriple.functions n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
    · exact (FreeTriple.entry 0 p.1 p.2).2
    · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val p.1 p.2)
    · exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
    · exact (FreeTriple.entry 1 p.1 p.2).2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_diagonalHom_mem {a : EquivGroup Unit n 2 → ℂ}
    (ha : a ∈ equivGroupRing unitFunctions n 2) :
    (fun h => a (diagonalHom n h)) ∈ equivGroupRing unitFunctions n 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact Subalgebra.algebraMap_mem _ (c ())
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [diagonalHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The reduced potential vanishes on the image of the closure map. -/
theorem reducedPotential_unitPoint (p : FreeTriple n) : reducedPotential n (unitPoint p) = 0 := by
  have h : ∀ i j, p.X i j * p.Y j i = 0 := fun i j => by
    rcases lt_or_ge j i with hji | hij
    · simp [p.upper hji]
    · simp [p.strictlyUpper hij]
  simpa [reducedPotential, unitPoint, Matrix.trace, Matrix.mul_apply] using
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => h i j

theorem rootWeight_diagonalStrong (a : Root n 1) (k : Fin 2) (s : StrongGroup Unit n 1) :
    rootWeight Unit (a.moveTo k : Root n 2) (diagonalStrong n s) = rootWeight Unit a s := by
  have hc : a.copy = 0 := Subsingleton.elim _ _
  simp [rootWeight, diagonalStrong, hc]

theorem monomialWeight_diagonalStrong {A T : Finset (Root n 1)} (h : A ⊆ T)
    (s : StrongGroup Unit n 1) :
    monomialWeight Unit (splitRoots A T) (diagonalStrong n s) = monomialWeight Unit T s := by
  rw [splitRoots, monomialWeight_union (disjoint_images _ _)]
  simp only [monomialWeight, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    Finset.prod_image ((Root.moveTo_strictMono _).injective.injOn), rootWeight_diagonalStrong]
  rw [mul_comm]
  exact Finset.prod_sdiff h

/-! ### Fields of operators -/

section Field

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- A field of operators pulled back along the closure map, its forms restricted to the
diagonal. -/
abbrev closureField (f : (reducedSpace n).Field W V) : (freeTripleSpace n).Field W V :=
  BorelSpace.mergeField (closureMap n) f

theorem closureField_apply (f : (reducedSpace n).Field W V) (T : Finset (Root n 1))
    (p : (freeTripleSpace n).Point) (w : W) :
    closureField f T p w =
      ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • f (splitRoots A T) (closureMap n p) w := by
  simp [closureField, BorelSpace.mergeField, mergeForms, LinearMap.sum_apply]

theorem isRationalRep_diagonal {ρ : Representation ℂ (EquivGroup Unit n 2) W}
    (hρ : IsRationalRep unitFunctions ρ) :
    IsRationalRep unitFunctions (ρ.comp (diagonalHom n)) := fun w =>
  comp_mem_regularMaps (diagonalHom n) (fun _ => comp_diagonalHom_mem) (hρ w)

/-- The pulled back field has the degree of the field. -/
theorem isHomogeneous_closureField {ρ : Representation ℂ (EquivGroup Unit n 2) W}
    {ρ' : Representation ℂ (EquivGroup Unit n 2) V} {σ : W →ₗ[ℂ] W} {σ' : V →ₗ[ℂ] V} {p : ℤ}
    {f : (reducedSpace n).Field W V} (hf : (reducedSpace n).IsHomogeneous ρ σ ρ' σ' p f) :
    (freeTripleSpace n).IsHomogeneous (ρ.comp (diagonalHom n)) σ (ρ'.comp (diagonalHom n)) σ' p
      (closureField f) := by
  refine ⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩
  · have e : (fun z => closureField f T z w) = ∑ A ∈ T.powerset,
        Forms.shuffle A (T \ A) • fun z => f (splitRoots A T) (closureMap n z) w := by
      funext z
      rw [Finset.sum_apply]
      exact closureField_apply f T z w
    rw [e]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _
      (comp_mem_regularMaps (closureMap n) (fun _ => comp_unitPoint_mem) (hf.regular _ w))
  · simp only [closureField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [map_smul, hf.parity, card_splitRoots (Finset.mem_powerset.1 hA), smul_comm]
  · simp only [closureField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have e : closureMap n (strongIncl Unit n 1 s • z) =
        strongIncl Unit n 2 (diagonalStrong n s) • closureMap n z :=
      unitPoint_smul (strongIncl Unit n 1 s) z
    rw [e, map_smul, MonoidHom.comp_apply, MonoidHom.comp_apply, diagonalHom_strongIncl,
      hf.equivariant, monomialWeight_diagonalStrong (Finset.mem_powerset.1 hA), smul_comm]
    rfl

end Field

/-! ### Factorizations -/

variable {F : (reducedSpace n).Point → ℂ} (hF : ∀ p, F (closureMap n p) = 0)
  (P : MixedFactorization (reducedSpace n) F) {Q : MixedFactorization (reducedSpace n) F}

/-- A constant is the restriction of a constant map, which the trivial group leaves in place. -/
theorem exists_lift_closureMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit n 2) W) (w : W) :
    ∃ f ∈ regularMaps (reducedSpace n).ring W,
      (∀ g, (reducedSpace n).mapRep ρ (BorelSpace.groupIncl g) f = f) ∧
        ∀ p, f (closureMap n p) = w :=
  ⟨fun _ => w, const_mem_regularMaps w, fun _ => map_one ((reducedSpace n).mapRep ρ) ▸ rfl,
    fun _ => rfl⟩

/-- The pullback of a factorization. -/
def closurePullbackObj : MixedFactorization (freeTripleSpace n) fun _ => 0 where
  carrier := P.carrier
  rep := P.rep.comp (diagonalHom n)
  rational := isRationalRep_diagonal P.rational
  sign := P.sign
  sign_sign := P.sign_sign
  sign_rep h w := P.sign_rep _ w
  diff := closureField P.diff
  homogeneous := isHomogeneous_closureField P.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := P.filtered
    refine ⟨N, Φ, h0, hN, ha, fun k h w hw => hrep k _ w hw, hsign, fun T hT z k w hw => ?_⟩
    rw [closureField_apply]
    refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ (hd _ (fun h => hT ?_) _ k w hw)
    have := card_splitRoots (Finset.mem_powerset.1 hA)
    rw [h, Finset.card_empty] at this
    exact Finset.card_eq_zero.1 this.symm
  total_total m hm :=
    (P.totalOp_merge_totalOp_merge (isRationalRep_diagonal P.rational) unitPoint_smul
      (fun _ => comp_unitPoint_mem) hF (fun _ _ _ => rfl) diagonalHom_rootSubgroup rfl P.sign_sign
      (isHomogeneous_closureField P.homogeneous) (exists_lift_closureMap P.rep) hm).trans
      (funext fun T => funext fun z => (zero_smul ℂ (m T z)).symm)

variable {P}

theorem formRep_groupIncl_unit {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit n 2) W) (g : Unit)
    (M : Finset (Root n 2) → (reducedSpace n).Point → W) :
    (reducedSpace n).formRep ρ (g, 1, 1) M = M := by
  funext T
  rw [BorelSpace.formRep_groupIncl]
  exact congrFun (congrArg _ (map_one ((reducedSpace n).mapRep ρ))) _

/-- The pulled back total operator on a restricted cochain. -/
theorem totalOp_closureField {M : Finset (Root n 2) → (reducedSpace n).Point → P.carrier}
    (hM : M ∈ (reducedSpace n).cochains P.carrier) :
    (freeTripleSpace n).totalOp (P.rep.comp (diagonalHom n)) P.sign (closureField P.diff)
        (mergeForms (closureMap n) M) =
      mergeForms (closureMap n) (P.total M) :=
  P.totalOp_mergeForms (isRationalRep_diagonal P.rational) unitPoint_smul
    (fun _ => comp_unitPoint_mem) (fun _ _ _ => rfl) diagonalHom_rootSubgroup rfl hM
    fun _ => formRep_groupIncl_unit _ _ _

theorem act_closureField (f : (reducedSpace n).Field P.carrier Q.carrier)
    (M : Finset (Root n 2) → (reducedSpace n).Point → P.carrier) :
    (freeTripleSpace n).act P.sign Q.sign (closureField f) (mergeForms (closureMap n) M) =
      mergeForms (closureMap n) ((reducedSpace n).act P.sign Q.sign f M) :=
  BorelSpace.act_mergeForms (S' := freeTripleSpace n) rfl f M

/-- A map that commutes with the total operators does so after pulling back. -/
theorem act_totalOp_closureField (f : P ⟶ Q)
    {m : Finset (Root n 1) → (freeTripleSpace n).Point → P.carrier}
    (hm : m ∈ (freeTripleSpace n).cochains P.carrier) :
    (freeTripleSpace n).act P.sign Q.sign (closureField f.field)
        ((freeTripleSpace n).totalOp (P.rep.comp (diagonalHom n)) P.sign (closureField P.diff) m) =
      (freeTripleSpace n).totalOp (Q.rep.comp (diagonalHom n)) Q.sign (closureField Q.diff)
        ((freeTripleSpace n).act P.sign Q.sign (closureField f.field) m) := by
  have hh := isHomogeneous_closureField f.homogeneous
  refine EquivariantFactorization.comm_of_const (isRationalRep_diagonal P.rational)
    (isRationalRep_diagonal Q.rational) P.sign_sign Q.sign_sign hh.regular hh.parity
    (isHomogeneous_closureField P.homogeneous).parity
    (isHomogeneous_closureField Q.homogeneous).parity (fun w => ?_) m hm
  have hM := BorelSpace.const_mem_cochains (S := reducedSpace n) w
  rw [← mergeForms_single_empty (closureMap n) fun _ => w, totalOp_closureField hM,
    act_closureField, act_closureField, f.comm _ hM]
  exact (totalOp_closureField (BorelSpace.act_mem_cochains f.homogeneous.regular hM)).symm

theorem closureField_comp {R : MixedFactorization (reducedSpace n) F} (f : P ⟶ Q)
    (g : Q ⟶ R) : closureField ((reducedSpace n).compField Q.sign R.sign g.field f.field) =
      (freeTripleSpace n).compField Q.sign R.sign (closureField g.field) (closureField f.field) :=
  mergeForms_mul _ _ _ _ _

/-- The pullback of a map. -/
def closurePullbackMap (f : P ⟶ Q) : closurePullbackObj hF P ⟶ closurePullbackObj hF Q where
  field := closureField f.field
  homogeneous := isHomogeneous_closureField f.homogeneous
  comm _ := act_totalOp_closureField f

/-- The pullback `j_e^*` of factorizations along the closure map `j_e`, which forgets the vector of a
triple `(X, Y, v)` and carries `(X, Y)` to `(X, 1, Y)`.  The factorized function is any that vanishes
on its image, as the reduced potential and its negative do.  The group `B` of the triples acts
through the diagonal of `B²`, and the corrections, forms in two copies of the unipotent radical, are
restricted to its diagonal.  Homotopic maps have homotopic pullbacks.

See more: oblomkov-rozansky-knot-homology-sheaves p.17; the closure map
See more: oblomkov-rozansky-knot-homology-sheaves p.18; the pullback along it
Convention: the pullback is taken on all triples `(X, Y, v)`, of which `OblomkovRozansky.DerivedCategory` sees only the stable ones. -/
def closurePullback : MixedFactorization (reducedSpace n) F ⥤
    MixedFactorization (freeTripleSpace n) fun _ => 0 where
  obj P := closurePullbackObj hF P
  map f := closurePullbackMap hF f
  map_id _ := EquivariantFactorization.Hom.ext (mergeForms_single_empty _ _)
  map_comp f g := EquivariantFactorization.Hom.ext (closureField_comp f g)

/-- Homotopic maps have homotopic pullbacks. -/
theorem homotopic_closurePullback {f g : P ⟶ Q} (hfg : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic ((closurePullback hF).map f)
      ((closurePullback hF).map g) := by
  obtain ⟨k, hk, e⟩ := hfg
  have hh := isHomogeneous_closureField hk
  refine ⟨closureField k, hh, fun m hm => ?_⟩
  have hsub : closureField (f.field - g.field) = closureField f.field - closureField g.field :=
    map_sub _ _ _
  show (freeTripleSpace n).act P.sign Q.sign (closureField f.field - closureField g.field) m = _
  rw [← hsub]
  have hp : ∀ T z w, Q.sign (closureField (f.field - g.field) T z w) =
      (-1 : ℂ) ^ ((0 : ℤ) + T.card) • closureField (f.field - g.field) T z (P.sign w) := by
    rw [sub_eq_add_neg]
    exact (isHomogeneous_closureField (f.homogeneous.add g.homogeneous.neg)).parity
  refine EquivariantFactorization.homotopy_of_const (isRationalRep_diagonal P.rational)
    (isRationalRep_diagonal Q.rational) P.sign_sign Q.sign_sign hp hh.regular hh.parity
    (isHomogeneous_closureField P.homogeneous).parity
    (isHomogeneous_closureField Q.homogeneous).parity (fun w => ?_) m hm
  have hM := BorelSpace.const_mem_cochains (S := reducedSpace n) w
  rw [← mergeForms_single_empty (closureMap n) fun _ => w, totalOp_closureField hM,
    act_closureField, act_closureField, act_closureField,
    totalOp_closureField (BorelSpace.act_mem_cochains hk.regular hM), e _ hM, map_add]

end FurtherTheory
