import Canon.Lemmas.StableMappingClass.RationalLoop.DegreeOne
import Canon.Lemmas.StableMappingClass.RationalLoop.FiniteSupport
import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyExtension
import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyMonoid
import Canon.Lemmas.StableMappingClass.RationalLoop.LinearSpace
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ChainClass

/-!
# Based spheres and their classes

A simplex with all faces constant at a vertex has a class in rational homology. The class is
additive for a multiplication with a strict unit up to homotopy, has negatives in a Kan complex,
and every sphere of a connected Kan complex is homotopic to the sphere of a based simplex, whose
class spans its image in homology.

## Main definitions

* `StableMappingClass.RationalLoop.IsBased`: a simplex with constant faces.
* `StableMappingClass.RationalLoop.sphereClass`: its class.
* `StableMappingClass.RationalLoop.faceSphere`: the sphere with this simplex as zeroth face.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X Y : SSet.{0}} {e : X _⦋0⦌} {n : ℕ}

/-- The degenerate simplex at a vertex. -/
def basePoint (e : X _⦋0⦌) (n : ℕ) : X _⦋n⦌ :=
  X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op e

/-- The degenerate simplices at a vertex go to each other. -/
@[simp]
theorem map_basePoint (e : X _⦋0⦌) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map φ.op (basePoint e n) = basePoint e m := by
  rw [basePoint, ← Functor.map_comp_apply, ← op_comp,
    SimplexCategory.eq_const_to_zero (φ ≫ _)]
  rfl

/-- Maps send degenerate simplices at a vertex to those at its image. -/
@[simp]
theorem app_basePoint (f : X ⟶ Y) (e : X _⦋0⦌) (n : ℕ) :
    f.app (op ⦋n⦌) (basePoint e n) = basePoint (f.app (op ⦋0⦌) e) n :=
  NatTrans.naturality_apply f _ e

/-- The degenerate simplex in degree zero is the vertex. -/
@[simp]
theorem basePoint_zero (e : X _⦋0⦌) : basePoint e 0 = e := by
  rw [basePoint, ← SimplexCategory.eq_const_to_zero (𝟙 _), op_id, Functor.map_id_apply]

/-- The constant map at a vertex, as a simplex. -/
theorem yonedaEquiv_const_eq (e : X _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SSet.const e : Δ[n] ⟶ X) = basePoint e n := rfl

/-- A horn lies in the boundary. -/
theorem horn_le_boundary (n : ℕ) (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{0}).Subcomplex) ≤ ∂Δ[n] := fun _ x hx hsurj =>
  hx (by rw [Set.range_eq_univ.2 hsurj, Set.univ_union])

/-- A map that misses a value factors through a face. -/
theorem exists_eq_comp_δ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n + 1⦌) {j : Fin (n + 2)}
    (h : ∀ x, φ.toOrderHom x ≠ j) :
    ∃ ψ : ⦋m⦌ ⟶ ⦋n⦌, φ = ψ ≫ SimplexCategory.δ j :=
  ⟨_, (SimplexCategory.factor_δ_spec φ j h).symm⟩

/-- A simplex with all its faces constant. -/
def IsBased (e : X _⦋0⦌) (s : X _⦋n + 1⦌) : Prop :=
  ∀ i, X.δ i s = basePoint e n

/-- The degenerate simplex is based. -/
theorem isBased_basePoint (e : X _⦋0⦌) (n : ℕ) : IsBased e (basePoint e (n + 1)) :=
  fun _ => map_basePoint e _

/-- An operator that misses a value sends a based simplex to the base. -/
theorem IsBased.map {s : X _⦋n + 1⦌} (hs : IsBased e s) {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n + 1⦌)
    {j : Fin (n + 2)} (h : ∀ x, φ.toOrderHom x ≠ j) : X.map φ.op s = basePoint e m := by
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_δ φ h
  rw [op_comp, Functor.map_comp_apply]
  exact (congrArg (X.map ψ.op) (hs j)).trans (map_basePoint e ψ)

/-- Maps send based simplices to based ones. -/
theorem IsBased.app {s : X _⦋n + 1⦌} (hs : IsBased e s) (f : X ⟶ Y) :
    IsBased (f.app (op ⦋0⦌) e) (f.app (op ⦋n + 1⦌) s) := fun i => by
  refine (NatTrans.naturality_apply f (SimplexCategory.δ i).op s).symm.trans ?_
  exact (congrArg (f.app (op ⦋n⦌)) (hs i)).trans (app_basePoint f e n)

/-- A pair of based simplices is based. -/
theorem IsBased.pair {e' : Y _⦋0⦌} {s : X _⦋n + 1⦌} {t : Y _⦋n + 1⦌} (hs : IsBased e s)
    (ht : IsBased e' t) : IsBased (X := X ⊗ Y) (e, e') (s, t) :=
  fun i => Prod.ext (hs i) (ht i)

/-- The boundary of a simplex less the base. -/
theorem boundaryMap_sub_basePoint (e : X _⦋0⦌) (w : X _⦋n + 1⦌) :
    boundaryMap (freeS.obj X) n (simplexElt w - simplexElt (basePoint e (n + 1))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (simplexElt (X.δ i w) - simplexElt (basePoint e n)) := by
  rw [boundaryMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) ?_
  rw [map_sub]
  exact congrArg₂ (· - ·) (map_simplexElt_face X _ w) ((map_simplexElt_face X _ _).trans
    (congrArg simplexElt (map_basePoint e (SimplexCategory.δ i))))

/-- The cycle of a based simplex. -/
def sphereCycle (e : X _⦋0⦌) (s : X _⦋n + 1⦌) (hs : IsBased e s) : cycles (freeS.obj X) n :=
  ⟨simplexElt s - simplexElt (basePoint e (n + 1)), by
    show boundaryMap (freeS.obj X) n _ = 0
    rw [boundaryMap_sub_basePoint]
    exact Finset.sum_eq_zero fun i _ => by rw [hs i, sub_self, smul_zero]⟩

/-- The class of a based simplex. -/
def sphereClass (e : X _⦋0⦌) (s : X _⦋n + 1⦌) (hs : IsBased e s) :
    homol (freeS.obj X) (n + 1) :=
  classOf _ n (sphereCycle e s hs)

/-- The class depends only on the vertex and the simplex. -/
theorem sphereClass_congr {e' : X _⦋0⦌} {s s' : X _⦋n + 1⦌} (he : e = e') (h : s = s')
    (hs : IsBased e s) :
    sphereClass e s hs = sphereClass e' s' (by subst he h; exact hs) := by
  subst he h
  rfl

/-- The degenerate simplex has class zero. -/
theorem sphereClass_basePoint (e : X _⦋0⦌) (n : ℕ) :
    sphereClass e (basePoint e (n + 1)) (isBased_basePoint e n) = 0 := by
  rw [sphereClass, show sphereCycle e (basePoint e (n + 1)) (isBased_basePoint e n) = 0 from
    Subtype.ext (sub_self _), map_zero]

/-- A map sends the class of a based simplex to the class of its image. -/
theorem mapH_sphereClass (f : X ⟶ Y) {s : X _⦋n + 1⦌} (hs : IsBased e s) :
    mapH f (n + 1) (sphereClass e s hs) =
      sphereClass (f.app (op ⦋0⦌) e) (f.app (op ⦋n + 1⦌) s) (hs.app f) := by
  refine (homolMap_classOf _ _).trans (congrArg (classOf _ n) (Subtype.ext ?_))
  refine (map_sub ((freeS.map f).app (op ⦋n + 1⦌)).hom (simplexElt s)
    (simplexElt (basePoint e (n + 1)))).trans ?_
  exact congrArg₂ (· - ·) (map_simplexElt f _ s)
    ((map_simplexElt f _ _).trans (congrArg simplexElt (app_basePoint f e (n + 1))))

/-- A class is a combination of others when the cycles differ by a boundary. -/
theorem classOf_eq_add {M : SMod} {a b c : cycles M n} (w : M.obj (op ⦋n + 2⦌))
    (h : boundaryMap M (n + 1) w = b.1 + c.1 - a.1) :
    classOf M n a = classOf M n b + classOf M n c := by
  have h0 : classOf M n (b + c - a) = 0 := (classOf_eq_zero_iff _).2 ⟨w, h⟩
  rw [map_sub, map_add, sub_eq_zero] at h0
  exact h0.symm

/-- The class of a pair is the sum of those of its parts. -/
theorem sphereClass_pair {e' : Y _⦋0⦌} {s : X _⦋n + 1⦌} {t : Y _⦋n + 1⦌} (hs : IsBased e s)
    (ht : IsBased e' t) :
    sphereClass (X := X ⊗ Y) (e, e') (s, t) (hs.pair ht) =
      sphereClass (X := X ⊗ Y) (e, e') (s, basePoint e' (n + 1))
          (hs.pair (isBased_basePoint e' n)) +
        sphereClass (X := X ⊗ Y) (e, e') (basePoint e (n + 1), t)
          ((isBased_basePoint e n).pair ht) := by
  let w : (X ⊗ Y) _⦋n + 2⦌ :=
    (X.map (SimplexCategory.σ (1 : Fin (n + 2))).op s,
      Y.map (SimplexCategory.σ (0 : Fin (n + 2))).op t)
  refine classOf_eq_add
    (simplexElt w - simplexElt (basePoint (X := X ⊗ Y) (e, e') (n + 2))) ?_
  refine (boundaryMap_sub_basePoint (X := X ⊗ Y) (e, e') w).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (X ⊗ Y).δ 0 w = (basePoint e (n + 1), t) := by
    refine Prod.ext ?_ ?_
    · show X.map (SimplexCategory.δ 0).op (X.map _ s) = _
      rw [← Functor.map_comp_apply, ← op_comp]
      refine hs.map _ (j := 0) fun x => ?_
      show (Fin.predAbove (1 : Fin (n + 2))) (Fin.succAbove 0 x) ≠ 0
      rw [Fin.succAbove_zero]
      rcases le_or_gt x.succ (1 : Fin (n + 2)).castSucc with hx | hx
      · rw [Fin.predAbove_of_le_castSucc _ _ hx]
        intro h
        have := congrArg Fin.val h
        rw [Fin.coe_castPred, Fin.val_succ, Fin.val_zero] at this
        omega
      · rw [Fin.predAbove_of_castSucc_lt _ _ hx, Fin.pred_succ]
        intro h
        subst h
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_one, Fin.val_zero] at hx
        omega
    · show Y.map (SimplexCategory.δ 0).op (Y.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_self' (by simp), op_id, Functor.map_id_apply]
  have h1 : (X ⊗ Y).δ (Fin.succ 0) w = (s, t) := by
    refine Prod.ext ?_ ?_
    · show X.map (SimplexCategory.δ _).op (X.map _ s) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_self' (by ext; simp), op_id, Functor.map_id_apply]
    · show Y.map (SimplexCategory.δ _).op (Y.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_succ' (by ext; simp), op_id, Functor.map_id_apply]
  have h2 : (X ⊗ Y).δ (Fin.succ (Fin.succ 0)) w = (s, basePoint e' (n + 1)) := by
    refine Prod.ext ?_ ?_
    · show X.map (SimplexCategory.δ _).op (X.map _ s) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_succ' (by ext; simp), op_id, Functor.map_id_apply]
    · show Y.map (SimplexCategory.δ _).op (Y.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp]
      refine ht.map _ (j := 1) fun x => ?_
      show (Fin.predAbove (0 : Fin (n + 2))) (Fin.succAbove (1 : Fin (n + 2)).succ x) ≠ 1
      intro h
      have := congrArg Fin.val h
      rcases lt_or_ge x.castSucc (1 : Fin (n + 2)).succ with hx | hx
      · rw [Fin.succAbove_of_castSucc_lt _ _ hx] at this
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_one] at hx
        rcases eq_or_ne x.castSucc 0 with h0 | h0
        · rw [h0, Fin.predAbove_right_zero, Fin.val_zero, Fin.val_one] at this
          omega
        · rw [Fin.predAbove_zero_of_ne_zero h0, Fin.val_pred, Fin.val_castSucc, Fin.val_one] at this
          omega
      · rw [Fin.succAbove_of_le_castSucc _ _ hx, Fin.predAbove_zero_succ, Fin.val_one] at this
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_one] at hx
        omega
  have h3 : ∀ i : Fin n, (X ⊗ Y).δ i.succ.succ.succ w =
      basePoint (X := X ⊗ Y) (e, e') (n + 1) := fun i => by
    refine Prod.ext ?_ ?_
    · show X.map (SimplexCategory.δ _).op (X.map _ s) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_of_gt' (by
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_one]; omega), op_comp,
        Functor.map_comp_apply]
      exact (congrArg (X.map _) (hs _)).trans (map_basePoint e _)
    · show Y.map (SimplexCategory.δ _).op (Y.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.δ_comp_σ_of_gt' (by
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_zero]; omega), op_comp,
        Functor.map_comp_apply]
      exact (congrArg (Y.map _) (ht _)).trans (map_basePoint e' _)
  rw [h0, h1, h2, Finset.sum_eq_zero fun i _ => by rw [h3 i, sub_self, smul_zero]]
  simp only [sphereCycle, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, zero_add,
    one_smul, neg_smul, add_zero]
  abel

/-- For a multiplication with a strict unit that is neutral up to homotopy, the class of a product
is the sum of the classes. -/
theorem sphereClass_mul (A : HMonoid X) (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one)
    {s t : X _⦋n + 1⦌} (hs : IsBased A.one s) (ht : IsBased A.one t) :
    ∃ h : IsBased A.one (A.mul.app (op ⦋n + 1⦌) (s, t)),
      sphereClass A.one _ h = sphereClass A.one s hs + sphereClass A.one t ht := by
  have hb := (hs.pair ht).app A.mul
  refine ⟨h1 ▸ hb, ?_⟩
  have hL : Homotopic (lift (SSet.const A.one) (𝟙 X) ≫ A.mul) (𝟙 X) := A.one_mul
  have hR : Homotopic (lift (𝟙 X) (SSet.const A.one) ≫ A.mul) (𝟙 X) := A.prod_unit (𝟙 X)
  have e := congrArg (mapH A.mul (n + 1)) (sphereClass_pair hs ht)
  rw [map_add] at e
  replace e := ((mapH_sphereClass A.mul (hs.pair ht)).symm.trans e).trans
    (congrArg₂ (· + ·) (mapH_sphereClass A.mul (hs.pair (isBased_basePoint A.one n)))
      (mapH_sphereClass A.mul ((isBased_basePoint A.one n).pair ht)))
  rw [← sphereClass_congr h1 rfl hb, e]
  have key : ∀ (f : X ⟶ X) {u : X _⦋n + 1⦌} (hu : IsBased A.one u), Homotopic f (𝟙 X) →
      f.app (op ⦋0⦌) A.one = A.one →
      ∀ (hfu : IsBased A.one (f.app (op ⦋n + 1⦌) u)),
        sphereClass A.one (f.app (op ⦋n + 1⦌) u) hfu = sphereClass A.one u hu := by
    intro f u hu hf hone hfu
    rw [← sphereClass_congr hone rfl (hu.app f), ← mapH_sphereClass, hf.mapH_eq, mapH_id]
    rfl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (sphereClass_congr h1 rfl _).trans ?_
    exact key (lift (𝟙 X) (SSet.const A.one) ≫ A.mul) hs hR
      ((congrArg (A.mul.app (op ⦋0⦌))
        (show (lift (𝟙 X) (SSet.const A.one)).app (op ⦋0⦌) A.one = (A.one, A.one) from
          Prod.ext rfl (basePoint_zero A.one))).trans h1) _
  · refine (sphereClass_congr h1 rfl _).trans ?_
    exact key (lift (SSet.const A.one) (𝟙 X) ≫ A.mul) ht hL
      ((congrArg (A.mul.app (op ⦋0⦌))
        (show (lift (SSet.const A.one) (𝟙 X)).app (op ⦋0⦌) A.one = (A.one, A.one) from
          Prod.ext (basePoint_zero A.one) rfl)).trans h1) _

/-- A map out of the horn is determined by its faces, so an operator into the horn sends the
filler of a constant horn to the base. -/
theorem map_eq_basePoint_of_faces {m k : ℕ} {u : X _⦋k + 1⦌} (φ : ⦋m⦌ ⟶ ⦋k + 1⦌)
    {j : Fin (k + 2)} (h : ∀ x, φ.toOrderHom x ≠ j) (hu : X.δ j u = basePoint e k) :
    X.map φ.op u = basePoint e m := by
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_δ φ h
  rw [op_comp, Functor.map_comp_apply]
  exact (congrArg (X.map ψ.op) hu).trans (map_basePoint e ψ)

open Classical in
/-- The value of the sphere of a based simplex on an operator. -/
def faceValue (e : X _⦋0⦌) (s : X _⦋n + 1⦌) {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n + 2⦌) : X _⦋m⦌ :=
  if ∀ x, φ.toOrderHom x ≠ 0 then X.map (SimplexCategory.factor_δ φ 0).op s
  else basePoint e m

/-- The sphere with a based simplex as zeroth face and the other faces constant. -/
def faceSphere (e : X _⦋0⦌) (s : X _⦋n + 1⦌) (hs : IsBased e s) :
    (∂Δ[n + 2] : SSet.{0}) ⟶ X where
  app m := ↾fun x => faceValue e s (SSet.stdSimplex.objEquiv.{0} x.1)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨m'⟩⟩ ψ
    ext ⟨x, hx⟩
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.{0}.symm.surjective x
    obtain ⟨ψ, rfl⟩ : ∃ χ : ⦋m'⦌ ⟶ ⦋m⦌, χ.op = ψ := ⟨ψ.unop, rfl⟩
    show faceValue e s (ψ ≫ SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm φ)) =
      X.map ψ.op (faceValue e s
          (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm φ)))
    simp only [Equiv.apply_symm_apply]
    by_cases h : ∀ x, φ.toOrderHom x ≠ 0
    · have h' : ∀ x, (ψ ≫ φ).toOrderHom x ≠ 0 := fun x => h _
      rw [faceValue, faceValue, if_pos h, if_pos h', ← Functor.map_comp_apply, ← op_comp]
      congr 3
    · rw [faceValue, faceValue, if_neg h, map_basePoint]
      split_ifs with h'
      · obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hx
        have hj' : ∀ x, φ.toOrderHom x ≠ j := fun x he => hj ⟨x, he⟩
        obtain ⟨x₀, hx₀⟩ := not_forall.1 h
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 fun h0 : j = 0 => hj' x₀ (h0 ▸ not_not.1 hx₀)
        refine hs.map _ (j := j') fun x he => hj' (ψ.toOrderHom x) ?_
        have := congrArg (fun χ : ⦋m'⦌ ⟶ ⦋n + 2⦌ => χ.toOrderHom x)
          (SimplexCategory.factor_δ_spec _ _ h')
        refine this.symm.trans ?_
        show Fin.succAbove 0 ((SimplexCategory.factor_δ (ψ ≫ φ) 0).toOrderHom x) = j'.succ
        rw [he, Fin.succAbove_zero]
      · rfl

/-- The zeroth face of the sphere of a based simplex. -/
theorem ι_zero_faceSphere {s : X _⦋n + 1⦌} (hs : IsBased e s) :
    SSet.boundary.ι 0 ≫ faceSphere e s hs = SSet.yonedaEquiv.symm s := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show faceValue e s (𝟙 _ ≫ SimplexCategory.δ 0) = s
  have h : ∀ x, (SimplexCategory.δ (0 : Fin (n + 3))).toOrderHom x ≠ 0 := Fin.succAbove_ne 0
  rw [Category.id_comp, faceValue, if_pos h,
    show SimplexCategory.factor_δ (SimplexCategory.δ (0 : Fin (n + 3))) 0 = 𝟙 _ by
      rw [← cancel_mono (SimplexCategory.δ (0 : Fin (n + 3))), Category.id_comp,
        SimplexCategory.factor_δ_spec _ _ h],
    op_id, Functor.map_id_apply]

/-- The other faces of the sphere of a based simplex are constant. -/
theorem ι_succ_faceSphere {s : X _⦋n + 1⦌} (hs : IsBased e s) (i : Fin (n + 2)) :
    SSet.boundary.ι i.succ ≫ faceSphere e s hs = SSet.const e := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq]
  show faceValue e s (𝟙 _ ≫ SimplexCategory.δ i.succ) = _
  rw [Category.id_comp, faceValue, if_neg]
  exact fun h => h 0 (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i))

/-- The sphere of a based simplex is natural. -/
theorem faceSphere_comp {s : X _⦋n + 1⦌} (hs : IsBased e s) (f : X ⟶ Y) :
    faceSphere e s hs ≫ f = faceSphere _ _ (hs.app f) := by
  refine SSet.boundary.hom_ext fun i => ?_
  cases i using Fin.cases with
  | zero =>
    rw [reassoc_of% ι_zero_faceSphere, ι_zero_faceSphere, SSet.yonedaEquiv_symm_comp]
  | succ i => rw [reassoc_of% ι_succ_faceSphere, ι_succ_faceSphere, SSet.const_comp]

/-- A simplex with one face based and the others constant fills the sphere of that face. -/
theorem faceSphere_eq_ι_comp {s : X _⦋n + 1⦌} (hs : IsBased e s) {u : X _⦋n + 2⦌}
    (h0 : X.δ 0 u = s) (h : ∀ i : Fin (n + 2), X.δ i.succ u = basePoint e (n + 1)) :
    (∂Δ[n + 2]).ι ≫ SSet.yonedaEquiv.symm u = faceSphere e s hs := by
  refine SSet.boundary.hom_ext fun i => ?_
  rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  cases i using Fin.cases with
  | zero => rw [ι_zero_faceSphere, h0]
  | succ i =>
    rw [ι_succ_faceSphere, h i]
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (yonedaEquiv_const_eq e _).symm)

/-- On cycles the sphere of a based simplex gives multiples of the cycle of the simplex. -/
theorem mapH_faceSphere_mem_span {s : X _⦋n + 1⦌} (hs : IsBased e s)
    (c : homol (freeS.obj (∂Δ[n + 2] : SSet.{0})) (n + 1)) :
    mapH (faceSphere e s hs) (n + 1) c ∈ Submodule.span ℚ {sphereClass e s hs} := by
  obtain ⟨z, rfl⟩ := classOf_surjective c
  let D : (freeS.obj (∂Δ[n + 2] : SSet.{0})).obj (op ⦋n + 1⦌) →ₗ[ℚ]
      (freeS.obj X).obj (op ⦋n + 1⦌) :=
    ((freeS.map (faceSphere e s hs)).app _).hom - ((freeS.map (SSet.const e)).app _).hom
  have hD : ∀ v : (∂Δ[n + 2] : SSet.{0}) _⦋n + 1⦌ →₀ ℚ, ∃ r : ℚ,
      D v = r • (simplexElt s - simplexElt (basePoint e (n + 1))) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, (map_zero D).trans (zero_smul ℚ _).symm⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r + r', (map_add D a b).trans
        ((congrArg₂ (· + ·) hr hr').trans (add_smul r r' _).symm)⟩
    | single x q =>
      obtain ⟨r, hr⟩ : ∃ r : ℚ, D (simplexElt x) =
          r • (simplexElt s - simplexElt (basePoint e (n + 1))) := by
        have hx : D (simplexElt x) = simplexElt ((faceSphere e s hs).app _ x) -
            simplexElt (basePoint e (n + 1)) :=
          congrArg₂ (· - ·) (map_simplexElt _ _ x) (map_simplexElt _ _ x)
        rw [hx]
        change ∃ r : ℚ, simplexElt (faceValue e s _) - _ = _
        rw [faceValue]
        split_ifs with h
        · by_cases hf : Epi (SimplexCategory.factor_δ (SSet.stdSimplex.objEquiv x.1) 0)
          · refine ⟨1, ?_⟩
            rw [SimplexCategory.eq_id_of_epi (SimplexCategory.factor_δ _ 0), op_id,
              Functor.map_id_apply, one_smul]
          · refine ⟨0, ?_⟩
            rw [SimplexCategory.epi_iff_surjective] at hf
            obtain ⟨j, hj⟩ := not_forall.1 hf
            rw [hs.map _ (j := j) (not_exists.1 hj), sub_self, zero_smul]
        · exact ⟨0, by rw [sub_self, zero_smul]⟩
      refine ⟨q * r, ?_⟩
      rw [show (Finsupp.single x q : (∂Δ[n + 2] : SSet.{0}) _⦋n + 1⦌ →₀ ℚ) =
        q • (Finsupp.single x 1) by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      exact (map_smul D q _).trans ((congrArg (q • ·) hr).trans (smul_smul q r _))
  obtain ⟨r, hr⟩ := hD z.1
  refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
  have hc0 : ∀ c, mapH (SSet.const e : (∂Δ[n + 2] : SSet.{0}) ⟶ X) (n + 1) c = 0 := fun c =>
    LinearMap.congr_fun (mapH_const_eq_zero e n) c
  rw [← sub_zero (mapH (faceSphere e s hs) (n + 1) (classOf _ n z)),
    ← hc0 (classOf _ n z), homolMap_classOf, homolMap_classOf, ← map_sub, sphereClass,
    ← map_smul]
  exact congrArg (classOf _ n) (Subtype.ext hr.symm)

/-- The sphere of a based simplex takes the fundamental class to the class of the simplex. -/
theorem exists_mapH_faceSphere_eq {s : X _⦋n + 1⦌} (hs : IsBased e s) :
    ∃ c, mapH (faceSphere e s hs) (n + 1) c = sphereClass e s hs := by
  let face (i : Fin (n + 3)) : (∂Δ[n + 2] : SSet.{0}) _⦋n + 1⦌ :=
    SSet.yonedaEquiv (SSet.boundary.ι i)
  let z := ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • simplexElt (face i)
  have hz : boundaryMap (freeS.obj (∂Δ[n + 2] : SSet.{0})) n z = 0 := by
    refine freeS_map_injective (∂Δ[n + 2]).ι n ?_
    rw [map_boundaryMap, map_zero]
    have : ((freeS.map (∂Δ[n + 2]).ι).app (op ⦋n + 1⦌)).hom z =
        boundaryMap (freeS.obj Δ[n + 2]) (n + 1)
          (simplexElt (SSet.yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{0})))) := by
      rw [boundaryMap_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      refine congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) ((map_simplexElt _ _ _).trans
        ((congrArg simplexElt ?_).trans (map_simplexElt_face _ _ _).symm))
      exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (SSet.boundary.ι_ι i)).trans (by
          exact ((congrArg SSet.yonedaEquiv (Category.comp_id _).symm).trans
            (SSet.stdSimplex.yonedaEquiv_δ_comp _ _))))
    rw [this]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((chains (freeS.obj Δ[n + 2])).d_comp_d (n + 2) (n + 1) n)) _
  refine ⟨classOf _ n ⟨z, hz⟩, ?_⟩
  have hc0 : ∀ c, mapH (SSet.const e : (∂Δ[n + 2] : SSet.{0}) ⟶ X) (n + 1) c = 0 := fun c =>
    LinearMap.congr_fun (mapH_const_eq_zero e n) c
  rw [← sub_zero (mapH (faceSphere e s hs) (n + 1) _), ← hc0 (classOf _ n ⟨z, hz⟩),
    homolMap_classOf, homolMap_classOf, ← map_sub, sphereClass]
  refine congrArg (classOf _ n) (Subtype.ext ?_)
  show ((freeS.map (faceSphere e s hs)).app _).hom z - ((freeS.map (SSet.const e)).app _).hom z = _
  have hterm : ∀ (f : (∂Δ[n + 2] : SSet.{0}) ⟶ X) (i : Fin (n + 3)),
      ((freeS.map f).app _).hom ((-1 : ℤ) ^ (i : ℕ) • simplexElt (face i)) =
        (-1 : ℤ) ^ (i : ℕ) • simplexElt (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)) :=
    fun f i => by
    rw [map_zsmul, SSet.yonedaEquiv_comp]
    exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (map_simplexElt f _ _)
  simp only [z, map_sum, hterm, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ 0) h)]
  · rw [ι_zero_faceSphere, Equiv.apply_symm_apply, SSet.comp_const, yonedaEquiv_const_eq,
      Fin.val_zero, pow_zero, one_smul]
    rfl
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    rw [ι_succ_faceSphere, SSet.comp_const, sub_self, smul_zero]

/-- Constant maps at joined vertices are homotopic. -/
theorem homotopic_const {L : SSet.{0}} {v w : X _⦋0⦌} (ed : SSet.Edge v w) :
    Homotopic (SSet.const v : L ⟶ X) (SSet.const w) := by
  refine Homotopic.of_map (snd L Δ[1] ≫ SSet.yonedaEquiv.symm ed.edge) ?_ ?_
  · rw [SSet.ι₀_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const (Eq.trans ?_ ed.src_eq)
    exact congrArg (fun χ => X.map χ ed.edge)
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun j => by fin_cases j; rfl))))
  · rw [SSet.ι₁_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const (Eq.trans ?_ ed.tgt_eq)
    exact congrArg (fun χ => X.map χ ed.edge)
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun j => by fin_cases j; rfl))))

/-- A map out of a simplex is homotopic to a constant map. -/
theorem homotopic_const_vertex (c : Δ[n] ⟶ X) :
    Homotopic c (SSet.const (c.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
  refine (Homotopic.of_map (coneMap n ≫ SSet.stdSimplex.σ 0 ≫ c) ?_ ?_).symm
  · rw [reassoc_of% ι₀_coneMap, SSet.const_comp]
    refine congrArg SSet.const (congrArg (c.app (op ⦋0⦌)) ?_)
    exact SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl)
  · rw [reassoc_of% ι₁_coneMap]
    exact (congrArg (· ≫ c) ((SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map (SimplexCategory.δ_comp_σ_self' rfl)).trans
        (SSet.stdSimplex.map_id _)))).trans (Category.id_comp c)

/-- Every sphere of a connected Kan complex is homotopic to that of a based simplex. -/
theorem exists_based_homotopic [SSet.KanComplex X] (hX : ∀ v, Nonempty (SSet.Edge e v))
    (b : (∂Δ[n + 2] : SSet.{0}) ⟶ X) :
    ∃ (s : X _⦋n + 1⦌) (hs : IsBased e s), Homotopic b (faceSphere e s hs) := by
  have hle : (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{0}).Subcomplex) ≤ ∂Δ[n + 2] := horn_le_boundary _ _
  let i := SSet.Subcomplex.homOfLE hle
  obtain ⟨c, hc⟩ := SSet.KanComplex.hornFilling (i ≫ b)
  obtain ⟨ed⟩ := hX (c.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hconst : Homotopic (i ≫ b) (SSet.const e) := by
    rw [hc]
    refine ((homotopic_const_vertex c).comp_left _).trans ?_
    rw [SSet.comp_const]
    exact (homotopic_const ed).symm
  obtain ⟨b', hb', hbb'⟩ := exists_extension_homotopic i b hconst
  let s := SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ b')
  have hface : ∀ j : Fin (n + 2), SSet.boundary.ι j.succ ≫ b' = SSet.const e := fun j => by
    rw [show SSet.boundary.ι j.succ = SSet.horn.ι 0 j.succ (Fin.succ_ne_zero j) ≫ i from rfl,
      Category.assoc, hb', SSet.comp_const]
  have hs : IsBased e s := fun j => by
    have h : SSet.stdSimplex.δ j ≫ SSet.boundary.ι (0 : Fin (n + 3)) =
        SSet.stdSimplex.δ 0 ≫ SSet.boundary.ι j.succ := by
      rw [← cancel_mono (∂Δ[n + 2]).ι]
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
        (SimplexCategory.δ_comp_δ (Fin.zero_le j)).symm).trans
          (SSet.stdSimplex.map_comp _ _)))
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h, hface, SSet.comp_const]
    exact yonedaEquiv_const_eq e _
  refine ⟨s, hs, hbb'.trans (Homotopic.of_eq (SSet.boundary.hom_ext fun j => ?_))⟩
  cases j using Fin.cases with
  | zero => rw [ι_zero_faceSphere, Equiv.symm_apply_apply]
  | succ j => rw [ι_succ_faceSphere, hface]

/-- In a Kan complex every based simplex has one of the negative class. -/
theorem exists_sphereClass_neg [SSet.KanComplex X] {s : X _⦋n + 1⦌} (hs : IsBased e s) :
    ∃ (y : X _⦋n + 1⦌) (hy : IsBased e y), sphereClass e y hy = -sphereClass e s hs := by
  let i := SSet.Subcomplex.homOfLE (horn_le_boundary (n + 2) (1 : Fin (n + 2)).succ)
  obtain ⟨c, hc⟩ := SSet.KanComplex.hornFilling (i ≫ faceSphere e s hs)
  let u := SSet.yonedaEquiv c
  have hface : ∀ j : Fin (n + 3), j ≠ (1 : Fin (n + 2)).succ →
      X.δ j u = SSet.yonedaEquiv (SSet.boundary.ι j ≫ faceSphere e s hs) := fun j hj => by
    rw [show SSet.boundary.ι j = SSet.horn.ι (1 : Fin (n + 2)).succ j hj ≫ i from rfl,
        Category.assoc, hc,
      ← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hsucc : ∀ j : Fin (n + 2), j.succ ≠ (1 : Fin (n + 2)).succ →
      X.δ j.succ u = basePoint e (n + 1) :=
    fun j hj => by rw [hface _ hj, ι_succ_faceSphere]; exact yonedaEquiv_const_eq e _
  have h0 : X.δ 0 u = s := by
    rw [hface 0 (Fin.succ_ne_zero _).symm, ι_zero_faceSphere, Equiv.apply_symm_apply]
  have hy : IsBased e (X.δ (1 : Fin (n + 2)).succ u) := fun j => by
    show X.map (SimplexCategory.δ j).op (X.map (SimplexCategory.δ (1 : Fin (n + 2)).succ).op u) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    by_cases hj : j = 0
    · -- the zeroth face of the second face is a face of the zeroth one
      subst hj
      rw [SimplexCategory.δ_comp_δ (Fin.zero_le _), op_comp, Functor.map_comp_apply]
      exact (congrArg (X.map _) h0).trans (hs _)
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
      refine map_eq_basePoint_of_faces (u := u) _
        (j := Fin.succAbove (1 : Fin (n + 2)).succ j'.succ) (fun x => ?_) ?_
      · exact fun he => Fin.succAbove_ne j'.succ x (Fin.succAbove_right_injective he)
      · have hne : Fin.succAbove ((1 : Fin (n + 2)).succ : Fin (n + 3)) j'.succ ≠ 0 :=
          Fin.succAbove_ne_zero (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hne
        rw [← hk]
        exact hsucc k (hk ▸ Fin.succAbove_ne _ _)
  refine ⟨_, hy, ?_⟩
  rw [eq_neg_iff_add_eq_zero, sphereClass, sphereClass, ← map_add, classOf_eq_zero_iff]
  refine ⟨simplexElt u - simplexElt (basePoint e (n + 2)), ?_⟩
  rw [boundaryMap_sub_basePoint, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    h0, hsucc 0 (fun h => zero_ne_one (Fin.succ_injective _ h)),
    Finset.sum_eq_zero fun j _ => by
      rw [hsucc _ (by rw [Ne, Fin.ext_iff]; simp only [Fin.val_succ, Fin.val_one]; omega),
        sub_self, smul_zero]]
  simp only [sphereCycle, Submodule.coe_add, Fin.succ_zero_eq_one, Fin.val_succ, Fin.val_zero,
      Fin.val_one,
    pow_zero, pow_succ, one_mul, neg_one_mul, neg_neg, one_smul, sub_self, smul_zero,
    add_zero]
  abel

end StableMappingClass.RationalLoop
