import Canon.Lemmas.StableMappingClass.RationalLoop.LinearSpace

/-!
# The bar resolution of a short exact sequence of simplicial vector spaces

For `0 → W → P → V → 0` the complexes `ℚ[P] ⊗ I ⊗ ⋯ ⊗ I`, with `I` the augmentation ideal of
`ℚ[W]`, resolve `ℚ[V]` degree by degree. A section of `P → V` in a degree gives the contraction.

## Main definitions

* `StableMappingClass.RationalLoop.barObj`, `barDiff`: the resolution.
* `StableMappingClass.RationalLoop.barOp`: the action of the multiples of the identity on it.

## Main results

* `StableMappingClass.RationalLoop.exists_barDiff_zero_eq`, `exists_barDiff_succ_eq`: exactness.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The map of underlying simplicial sets of a linear map. -/
def underlyingMap {V V' : SMod} (f : V ⟶ V') : underlying V ⟶ underlying V' :=
  Functor.whiskerRight f (forget _)

/-- The multiples of the identity act by scalars. -/
theorem linearPower_app (V : SMod) (k : ℕ) (n : SimplexCategoryᵒᵖ) (x : V.obj n) :
    ((linearMonoid V).power k).app n x = (k : ℚ) • x := by
  rw [HMonoid.power, linearMonoid_multiple]
  exact smul_app _ _ n (show (underlying V).obj n from x)

/-- A point of a simplicial vector space as an element of the free one. -/
def pointElt {V : SMod} {n : SimplexCategoryᵒᵖ} (a : V.obj n) :
    (freeS.obj (underlying V)).obj n :=
  simplexElt (X := underlying V) a

/-- A multiple of the identity on a point. -/
theorem map_power_pointElt {V : SMod} (k : ℕ) {n : SimplexCategoryᵒᵖ} (a : V.obj n) :
    ((freeS.map ((linearMonoid V).power k)).app n).hom (pointElt a) = pointElt ((k : ℚ) • a) :=
  (map_simplexElt _ n _).trans (congrArg simplexElt (linearPower_app V k n a))

/-- A linear map on a point. -/
theorem map_underlyingMap_pointElt {V V' : SMod} (f : V ⟶ V') {n : SimplexCategoryᵒᵖ}
    (a : V.obj n) :
    ((freeS.map (underlyingMap f)).app n).hom (pointElt a) = pointElt ((f.app n).hom a) :=
  map_simplexElt _ n _

section Generators

variable {W : SMod}

/-- The element of the reduced part of a simplex: the simplex less zero. -/
def redElt {n : SimplexCategoryᵒᵖ} (w : W.obj n) : (reduced (underlying W)).obj n :=
  ((reduce (𝟙 (underlying W)) ((linearMonoid W).unit _)).app n).hom
    (simplexElt (X := underlying W) w)

/-- A reduced element in the free vector space. -/
theorem incl_redElt {n : SimplexCategoryᵒᵖ} (w : W.obj n) :
    ((kerIncl (augment (underlying W))).app n).hom (redElt w) =
      pointElt w - pointElt (0 : W.obj n) := by
  refine (incl_reduce_simplexElt _ _ n _).trans ?_
  rw [linearMonoid_unit]
  rfl

/-- Maps out of the reduced part agree if they agree on the reduced simplices. -/
theorem redElt_ext {n : SimplexCategoryᵒᵖ} {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : (reduced (underlying W)).obj n →ₗ[ℚ] M} (h : ∀ w, f (redElt w) = g (redElt w)) :
    f = g :=
  congrArg ModuleCat.Hom.hom
    (reduced_ext (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g) h)

/-- The multiples of the identity on reduced simplices. -/
theorem reducedMap_redElt (k : ℕ) {n : SimplexCategoryᵒᵖ} (w : W.obj n) :
    ((reducedMap ((linearMonoid W).power k)).app n).hom (redElt w) =
      redElt ((k : ℚ) • w) := by
  refine Subtype.ext ?_
  show ((freeS.map ((linearMonoid W).power k)).app n).hom
      (((kerIncl (augment (underlying W))).app n).hom (redElt w)) =
    ((kerIncl (augment (underlying W))).app n).hom (redElt ((k : ℚ) • w))
  rw [incl_redElt, incl_redElt, map_sub, map_power_pointElt, map_power_pointElt, smul_zero]

variable (W) in
/-- The product of the augmentation ideal. -/
def redMul : reduced (underlying W) ⊗ reduced (underlying W) ⟶ reduced (underlying W) :=
  pairIncl _ _ ≫ reducedMap (addMap W)

/-- The product of two reduced simplices. -/
theorem redMul_redElt {n : SimplexCategoryᵒᵖ} (v w : W.obj n) :
    ((redMul W).app n).hom (redElt v ⊗ₜ[ℚ] redElt w) =
      redElt (v + w) - redElt v - redElt w := by
  refine Subtype.ext ?_
  have h0 : (SSet.const (linearMonoid W).one : underlying W ⟶ underlying W).app n
      (show (underlying W).obj n from v) = (0 : W.obj n) :=
    map_zero (W.map _).hom
  have h0' : (SSet.const (linearMonoid W).one : underlying W ⟶ underlying W).app n
      (show (underlying W).obj n from w) = (0 : W.obj n) :=
    map_zero (W.map _).hom
  refine (map_pairIncl_generator (addMap W) (linearMonoid W).one (linearMonoid W).one n v w).trans
    ?_
  rw [h0, h0']
  show _ = ((kerIncl (augment (underlying W))).app n).hom (redElt (v + w) - redElt v - redElt w)
  rw [map_sub, map_sub, incl_redElt, incl_redElt, incl_redElt]
  have ha : ∀ a b : W.obj n, (addMap W).app n (a, b) = a + b := fun a b =>
    (add_app (fst _ _) (snd _ _) n _).trans rfl
  rw [ha, ha, ha, ha, add_zero, zero_add, add_zero]
  simp only [pointElt]
  abel

/-- The product of the augmentation ideal is associative. -/
theorem redMul_assoc {n : SimplexCategoryᵒᵖ} (a b c : (reduced (underlying W)).obj n) :
    ((redMul W).app n).hom (((redMul W).app n).hom (a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) =
      ((redMul W).app n).hom (a ⊗ₜ[ℚ] ((redMul W).app n).hom (b ⊗ₜ[ℚ] c)) := by
  let I := (reduced (underlying W)).obj n
  let m : I →ₗ[ℚ] I →ₗ[ℚ] I := TensorProduct.curry ((redMul W).app n).hom
  have key : ∀ u v w : W.obj n, m (m (redElt u) (redElt v)) (redElt w) =
      m (redElt u) (m (redElt v) (redElt w)) := by
    intro u v w
    have e : ∀ p q : W.obj n, m (redElt p) (redElt q) = redElt (p + q) - redElt p - redElt q :=
      fun p q => redMul_redElt p q
    simp only [e, map_sub, LinearMap.sub_apply, add_assoc]
    abel
  show m (m a b) c = m a (m b c)
  have h₁ : ∀ u v, m (m (redElt u) (redElt v)) = (m (redElt u)).comp (m (redElt v)) := fun u v =>
    redElt_ext fun w => key u v w
  have h₂ : ∀ u, (LinearMap.llcomp ℚ I I I (m (redElt u))).comp m = m.comp (m (redElt u)) :=
    fun u => redElt_ext fun v => (h₁ u v).symm
  have h₃ : m.compr₂ m = (LinearMap.compl₁₂ (LinearMap.llcomp ℚ I I I) m m) := by
    refine redElt_ext fun u => LinearMap.ext fun v => ?_
    exact (LinearMap.congr_fun (h₂ u) v).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h₃ a) b) c

end Generators

variable (S : SES)

/-- The terms of the resolution. -/
def barObj : ℕ → SMod
  | 0 => freeS.obj (underlying S.mid)
  | p + 1 => barObj p ⊗ reduced (underlying S.sub)

/-- The action of the augmentation ideal on the first term. -/
def barActZero : freeS.obj (underlying S.mid) ⊗ reduced (underlying S.sub) ⟶
    freeS.obj (underlying S.mid) :=
  freeS.obj (underlying S.mid) ◁ kerIncl (augment (underlying S.sub)) ≫
    (freeTensor _ _).hom ≫ freeS.map (fst _ _ + snd _ _ ≫ underlyingMap S.incl)

/-- The action of the augmentation ideal on the last factor. -/
def barAct : ∀ p, barObj S p ⊗ reduced (underlying S.sub) ⟶ barObj S p
  | 0 => barActZero S
  | p + 1 => (α_ (barObj S p) _ _).hom ≫ barObj S p ◁ redMul S.sub

/-- The differentials of the resolution. -/
def barDiff : ∀ p, barObj S (p + 1) ⟶ barObj S p
  | 0 => barAct S 0
  | p + 1 =>
    (show barObj S (p + 1 + 1) ⟶ barObj S (p + 1) from barAct S (p + 1)) -
      (show barObj S (p + 1 + 1) ⟶ barObj S (p + 1) from
        barDiff p ▷ reduced (underlying S.sub))

/-- The action of a multiple of the identity on the resolution. -/
def barOp (k : ℕ) : ∀ p, barObj S p ⟶ barObj S p
  | 0 => freeS.map ((linearMonoid S.mid).power k)
  | p + 1 => barOp k p ⊗ₘ reducedMap ((linearMonoid S.sub).power k)

/-- The augmentation of the resolution. -/
def barEnd : barObj S 0 ⟶ freeS.obj (underlying S.quo) :=
  freeS.map (underlyingMap S.proj)

variable {S} {n : SimplexCategoryᵒᵖ}

/-- A point of the middle space in the first term. -/
def barPoint (a : S.mid.obj n) : (barObj S 0).obj n :=
  pointElt a

/-- The augmentation on a point. -/
theorem barEnd_point (a : S.mid.obj n) :
    ((barEnd S).app n).hom (barPoint a) = pointElt ((S.proj.app n).hom a) :=
  map_underlyingMap_pointElt S.proj a

/-- A multiple of the identity on a point of the first term. -/
theorem barOp_point (k : ℕ) (a : S.mid.obj n) :
    ((barOp S k 0).app n).hom (barPoint a) = barPoint ((k : ℚ) • a) :=
  map_power_pointElt k a

/-- Tensoring with one more factor. -/
def barTens (p : ℕ) (n : SimplexCategoryᵒᵖ) :
    (barObj S p).obj n →ₗ[ℚ] (reduced (underlying S.sub)).obj n →ₗ[ℚ] (barObj S (p + 1)).obj n :=
  TensorProduct.mk ℚ _ _

/-- The action, in a degree. -/
def barActLin (p : ℕ) (n : SimplexCategoryᵒᵖ) :
    (barObj S p).obj n →ₗ[ℚ] (reduced (underlying S.sub)).obj n →ₗ[ℚ] (barObj S p).obj n :=
  TensorProduct.curry ((barAct S p).app n).hom

/-- The product of the augmentation ideal, in a degree. -/
def redMulLin (W : SMod) (n : SimplexCategoryᵒᵖ) : (reduced (underlying W)).obj n →ₗ[ℚ]
    (reduced (underlying W)).obj n →ₗ[ℚ] (reduced (underlying W)).obj n :=
  TensorProduct.curry ((redMul W).app n).hom

/-- The action on a pure tensor. -/
theorem barActLin_tens (p : ℕ) (u : (barObj S p).obj n)
    (x y : (reduced (underlying S.sub)).obj n) :
    barActLin (p + 1) n (barTens p n u x) y = barTens p n u (redMulLin S.sub n x y) := rfl

/-- The first differential on a pure tensor. -/
theorem barDiff_zero_tens (u : (barObj S 0).obj n) (y : (reduced (underlying S.sub)).obj n) :
    ((barDiff S 0).app n).hom (barTens 0 n u y) = barActLin 0 n u y := rfl

/-- A later differential on a pure tensor. -/
theorem barDiff_succ_tens (p : ℕ) (u : (barObj S (p + 1)).obj n)
    (y : (reduced (underlying S.sub)).obj n) :
    ((barDiff S (p + 1)).app n).hom (barTens (p + 1) n u y) =
      barActLin (p + 1) n u y - barTens p n (((barDiff S p).app n).hom u) y := rfl

/-- The multiples of the identity on a pure tensor. -/
theorem barOp_tens (k p : ℕ) (u : (barObj S p).obj n) (y : (reduced (underlying S.sub)).obj n) :
    ((barOp S k (p + 1)).app n).hom (barTens p n u y) = barTens p n (((barOp S k p).app n).hom u)
      (((reducedMap ((linearMonoid S.sub).power k)).app n).hom y) := rfl

/-- Induction on pure tensors. -/
theorem barObj_succ_induction {p : ℕ} {C : (barObj S (p + 1)).obj n → Prop} (h0 : C 0)
    (ht : ∀ u y, C (barTens p n u y)) (ha : ∀ x y, C x → C y → C (x + y))
    (x : (barObj S (p + 1)).obj n) : C x :=
  TensorProduct.induction_on
    (show (barObj S p).obj n ⊗[ℚ] (reduced (underlying S.sub)).obj n from x) h0 ht ha

/-- The action on generators. -/
theorem barAct_zero_gen (a : S.mid.obj n) (w : S.sub.obj n) :
    barActLin 0 n (barPoint a) (redElt w) =
      barPoint (a + (S.incl.app n).hom w) - barPoint a := by
  let Φ : (freeS.obj (underlying S.mid)).obj n ⊗[ℚ] (freeS.obj (underlying S.sub)).obj n →ₗ[ℚ]
      (freeS.obj (underlying S.mid)).obj n :=
    ((freeS.map (fst _ _ + snd _ _ ≫ underlyingMap S.incl)).app n).hom ∘ₗ
      ((freeTensor (underlying S.mid) (underlying S.sub)).hom.app n).hom
  have hΦ : ∀ b, Φ (pointElt a ⊗ₜ[ℚ] pointElt b) = barPoint (a + (S.incl.app n).hom b) := fun b =>
    ((congrArg _ (freeTensor_hom_tmul n _ _)).trans (map_simplexElt _ n _)).trans
      (congrArg simplexElt (add_app _ _ n _))
  show Φ (pointElt a ⊗ₜ[ℚ] ((kerIncl (augment (underlying S.sub))).app n).hom (redElt w)) = _
  rw [incl_redElt, TensorProduct.tmul_sub, map_sub, hΦ, hΦ, map_zero, add_zero]
  rfl

/-- Maps out of the second term agree if they agree on generators. -/
theorem barObj_one_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : (barObj S 1).obj n →ₗ[ℚ] M}
    (h : ∀ (a : S.mid.obj n) w, f (barTens 0 n (barPoint a) (redElt w)) =
      g (barTens 0 n (barPoint a) (redElt w))) : f = g := by
  refine TensorProduct.ext ?_
  exact congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _)
    fun a => redElt_ext fun w => h a w)

/-- The action is associative. -/
theorem barActLin_assoc : ∀ (p : ℕ) (u : (barObj S p).obj n)
    (y z : (reduced (underlying S.sub)).obj n),
    barActLin p n u (redMulLin S.sub n y z) = barActLin p n (barActLin p n u y) z := by
  intro p
  cases p with
  | zero =>
    intro u y z
    let A := (barObj S 0).obj n
    let I := (reduced (underlying S.sub)).obj n
    let m : A →ₗ[ℚ] I →ₗ[ℚ] A := barActLin 0 n
    let M : I →ₗ[ℚ] I →ₗ[ℚ] I := redMulLin S.sub n
    have e' : ∀ p q : S.sub.obj n, M (redElt p) (redElt q) =
        redElt (p + q) - redElt p - redElt q := redMul_redElt
    have key : ∀ (a : S.mid.obj n) (v w : S.sub.obj n),
        barActLin 0 n (barPoint a) (M (redElt v) (redElt w)) =
          barActLin 0 n (barActLin 0 n (barPoint a) (redElt v)) (redElt w) := by
      intro a v w
      rw [e', map_sub, map_sub, barAct_zero_gen, barAct_zero_gen, barAct_zero_gen, map_sub,
        LinearMap.sub_apply, barAct_zero_gen, barAct_zero_gen, map_add (S.incl.app n).hom,
        add_assoc]
      abel
    have h₁ : ∀ a v, (m (barPoint a)).comp (M (redElt v)) = m (m (barPoint a) (redElt v)) :=
      fun a v => redElt_ext fun w => key a v w
    have h₂ : ∀ a, (LinearMap.llcomp ℚ I I A (m (barPoint a))).comp M =
        m.comp (m (barPoint a)) := fun a => redElt_ext fun v => h₁ a v
    have h₃ : LinearMap.compl₁₂ (LinearMap.llcomp ℚ I I A) m M = m.compr₂ m :=
      congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _)
        fun a => h₂ a)
    exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h₃ u) y) z
  | succ p =>
    intro u
    induction u using barObj_succ_induction with
    | h0 =>
      intro y z; simp
    | ht v x =>
      intro y z
      rw [barActLin_tens, barActLin_tens, barActLin_tens]
      exact congrArg _ (redMul_assoc x y z).symm
    | ha a b ha hb =>
      intro y z; simp [ha y z, hb y z]

/-- The differentials are linear over the augmentation ideal. -/
theorem barDiff_act : ∀ (p : ℕ) (u : (barObj S (p + 1)).obj n)
    (y : (reduced (underlying S.sub)).obj n),
    ((barDiff S p).app n).hom (barActLin (p + 1) n u y) =
      barActLin p n (((barDiff S p).app n).hom u) y := by
  intro p u
  induction u using barObj_succ_induction with
  | h0 =>
    intro y; simp
  | ht v x =>
    intro y
    rw [barActLin_tens]
    cases p with
    | zero => rw [barDiff_zero_tens, barDiff_zero_tens, barActLin_assoc]
    | succ p =>
      rw [barDiff_succ_tens, barDiff_succ_tens, map_sub, LinearMap.sub_apply, barActLin_assoc,
        barActLin_tens]
  | ha a b ha hb =>
    intro y; simp [ha y, hb y]

variable (S) in
/-- Two differentials compose to zero. -/
theorem barDiff_comp (p : ℕ) : barDiff S (p + 1) ≫ barDiff S p = 0 := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  show ((barDiff S p).app n).hom (((barDiff S (p + 1)).app n).hom x) = 0
  induction p with
  | zero =>
    induction x using barObj_succ_induction with
    | h0 =>
      simp
    | ht u y =>
      rw [barDiff_succ_tens, map_sub, barDiff_act, barDiff_zero_tens, sub_self]
    | ha a b ha hb =>
      simp [ha, hb]
  | succ p ih =>
    induction x using barObj_succ_induction with
    | h0 =>
      simp
    | ht u y =>
      rw [barDiff_succ_tens, map_sub, barDiff_act, barDiff_succ_tens p _ y, ih u, map_zero,
        LinearMap.zero_apply, sub_zero, sub_self]
    | ha a b ha hb =>
      simp [ha, hb]

variable (S) in
/-- The first differential followed by the augmentation is zero. -/
theorem barDiff_end : barDiff S 0 ≫ barEnd S = 0 := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (barObj_one_ext fun a w => ?_))
  show ((barEnd S).app n).hom (barActLin 0 n (barPoint a) (redElt w)) = 0
  rw [barAct_zero_gen, map_sub, barEnd_point, barEnd_point,
    sub_eq_zero, map_add, show (S.proj.app n).hom ((S.incl.app n).hom w) = 0 from
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app S.comp_eq_zero n)) w,
    add_zero]

section Contraction

variable {m : ℕ} (σ : S.quo.obj (op ⦋m⦌) →ₗ[ℚ] S.mid.obj (op ⦋m⦌))
  (ω : S.mid.obj (op ⦋m⦌) → S.sub.obj (op ⦋m⦌))

/-- The contraction of the resolution in a degree, from a section. -/
def barContr : ∀ p, (barObj S p).obj (op ⦋m⦌) →ₗ[ℚ] (barObj S (p + 1)).obj (op ⦋m⦌)
  | 0 => (ModuleCat.freeDesc (M := (barObj S 1).obj (op ⦋m⦌)) (↾fun a : S.mid.obj (op ⦋m⦌) =>
      barTens 0 _ (barPoint (σ ((S.proj.app (op ⦋m⦌)).hom a))) (redElt (ω a)))).hom
  | p + 1 =>
    -(show (barObj S (p + 1)).obj (op ⦋m⦌) →ₗ[ℚ] (barObj S (p + 1 + 1)).obj (op ⦋m⦌) from
      TensorProduct.map (barContr p) LinearMap.id)

/-- The contraction on a pure tensor. -/
theorem barContr_tens (p : ℕ) (u : (barObj S p).obj (op ⦋m⦌))
    (y : (reduced (underlying S.sub)).obj (op ⦋m⦌)) :
    barContr σ ω (p + 1) (barTens p _ u y) = -barTens (p + 1) _ (barContr σ ω p u) y := rfl

/-- The contraction on a point. -/
theorem barContr_point (a : S.mid.obj (op ⦋m⦌)) :
    barContr σ ω 0 (barPoint a) =
      barTens 0 _ (barPoint (σ ((S.proj.app (op ⦋m⦌)).hom a))) (redElt (ω a)) :=
  ModuleCat.freeDesc_apply _ a

/-- The contraction commutes with the action. -/
theorem barContr_act (p : ℕ) (u : (barObj S (p + 1)).obj (op ⦋m⦌))
    (y : (reduced (underlying S.sub)).obj (op ⦋m⦌)) :
    barContr σ ω (p + 1) (barActLin (p + 1) _ u y) =
      barActLin (p + 2) _ (barContr σ ω (p + 1) u) y := by
  induction u using barObj_succ_induction with
  | h0 =>
    simp
  | ht v x =>
    rw [barActLin_tens, barContr_tens, barContr_tens, map_neg, LinearMap.neg_apply,
      barActLin_tens]
  | ha a b ha hb =>
    simp [ha, hb]

variable (hω : ∀ a, (S.incl.app (op ⦋m⦌)).hom (ω a) = a - σ ((S.proj.app (op ⦋m⦌)).hom a))

include hω in
/-- The contraction identity. -/
theorem barContr_spec : ∀ (p : ℕ) (u : (barObj S (p + 1)).obj (op ⦋m⦌)),
    ((barDiff S (p + 1)).app _).hom (barContr σ ω (p + 1) u) +
      barContr σ ω p (((barDiff S p).app _).hom u) = u := by
  intro p
  induction p with
  | zero =>
    intro u
    refine LinearMap.congr_fun (f := ((barDiff S 1).app _).hom ∘ₗ barContr σ ω 1 +
      barContr σ ω 0 ∘ₗ ((barDiff S 0).app _).hom) (g := LinearMap.id)
      (barObj_one_ext fun a w => ?_) u
    have hpi : (S.proj.app (op ⦋m⦌)).hom (a + (S.incl.app _).hom w) =
        (S.proj.app (op ⦋m⦌)).hom a := by
      rw [map_add, show (S.proj.app (op ⦋m⦌)).hom ((S.incl.app _).hom w) = 0 from
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (NatTrans.congr_app S.comp_eq_zero _)) w, add_zero]
    have hw : ω (a + (S.incl.app _).hom w) = ω a + w := by
      refine S.incl_injective m ?_
      show (S.incl.app _).hom _ = (S.incl.app _).hom _
      rw [hω, hpi, map_add, hω]
      abel
    have ha : σ ((S.proj.app (op ⦋m⦌)).hom a) + (S.incl.app _).hom (ω a) = a := by
      rw [hω]; abel
    have hm : redMulLin S.sub _ (redElt (ω a)) (redElt w) =
        redElt (ω a + w) - redElt (ω a) - redElt w := redMul_redElt _ _
    show ((barDiff S 1).app _).hom (barContr σ ω 1 (barTens 0 _ (barPoint a) (redElt w))) +
      barContr σ ω 0 (((barDiff S 0).app _).hom (barTens 0 _ (barPoint a) (redElt w))) =
        barTens 0 _ (barPoint a) (redElt w)
    rw [barContr_tens, map_neg, barDiff_succ_tens, barDiff_zero_tens, barAct_zero_gen,
      barContr_point, barActLin_tens, barDiff_zero_tens, barAct_zero_gen, ha, hm]
    simp only [map_sub, barContr_point, hpi, hw, LinearMap.sub_apply]
    abel
  | succ p ih =>
    intro u
    induction u using barObj_succ_induction with
    | h0 =>
      simp
    | ht v y =>
      rw [barContr_tens, map_neg, barDiff_succ_tens, barDiff_succ_tens, map_sub, barContr_act,
        barContr_tens, neg_sub, sub_neg_eq_add]
      conv_rhs => rw [← ih v]
      rw [map_add, LinearMap.add_apply]
      abel
    | ha a b ha hb =>
      rw [map_add, map_add, map_add, map_add]
      exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) ha hb)

end Contraction

variable (S) in
/-- A section and the corresponding difference exist in every degree (the section is only used
through the difference). -/
theorem exists_barSection (m : ℕ) :
    ∃ (σ : S.quo.obj (op ⦋m⦌) →ₗ[ℚ] S.mid.obj (op ⦋m⦌))
      (ω : S.mid.obj (op ⦋m⦌) → S.sub.obj (op ⦋m⦌)),
      ∀ a, (S.incl.app (op ⦋m⦌)).hom (ω a) = a - σ ((S.proj.app (op ⦋m⦌)).hom a) := by
  obtain ⟨σ, hσ⟩ := (S.proj.app (op ⦋m⦌)).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (S.proj_surjective m))
  have h : ∀ a, ∃ w, (S.incl.app (op ⦋m⦌)).hom w = a - σ ((S.proj.app _).hom a) := fun a => by
    refine S.exists_of_proj_eq_zero m _ ?_
    show (S.proj.app _).hom _ = 0
    rw [map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hσ _).symm
  choose ω hω using h
  exact ⟨σ, ω, hω⟩

variable (S) in
/-- The resolution is exact at its first term. -/
theorem exists_barDiff_zero_eq (m : ℕ) (u : (barObj S 0).obj (op ⦋m⦌))
    (hu : ((barEnd S).app _).hom u = 0) : ∃ y, ((barDiff S 0).app _).hom y = u := by
  obtain ⟨σ, ω, hω⟩ := exists_barSection S m
  refine ⟨barContr σ ω 0 u, ?_⟩
  let sec : (freeS.obj (underlying S.quo)).obj (op ⦋m⦌) →ₗ[ℚ] (barObj S 0).obj (op ⦋m⦌) :=
    (ModuleCat.freeDesc (M := (barObj S 0).obj (op ⦋m⦌)) (↾fun v : S.quo.obj (op ⦋m⦌) =>
      barPoint (σ v))).hom
  have hpoint : ∀ a : S.mid.obj (op ⦋m⦌), ((barDiff S 0).app _).hom
      (barContr σ ω 0 (barPoint a)) + sec (((barEnd S).app _).hom (barPoint a)) = barPoint a := by
    intro a
    rw [barEnd_point, barContr_point, barDiff_zero_tens, barAct_zero_gen, hω,
      add_sub_cancel, show sec (pointElt ((S.proj.app _).hom a)) =
        barPoint (σ ((S.proj.app _).hom a)) from ModuleCat.freeDesc_apply _ _, sub_add_cancel]
  have key : ((barDiff S 0).app _).hom ∘ₗ barContr σ ω 0 + sec ∘ₗ ((barEnd S).app _).hom =
      LinearMap.id :=
    congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _)
      hpoint)
  refine Eq.trans ?_ (LinearMap.congr_fun key u)
  show _ = _ + sec (((barEnd S).app _).hom u)
  rw [hu, map_zero, add_zero]
  rfl

variable (S) in
/-- The resolution is exact at its later terms. -/
theorem exists_barDiff_succ_eq (p m : ℕ) (u : (barObj S (p + 1)).obj (op ⦋m⦌))
    (hu : ((barDiff S p).app _).hom u = 0) : ∃ y, ((barDiff S (p + 1)).app _).hom y = u := by
  obtain ⟨σ, ω, hω⟩ := exists_barSection S m
  refine ⟨barContr σ ω (p + 1) u, ?_⟩
  have h := barContr_spec σ ω hω p u
  rwa [hu, map_zero, add_zero] at h

variable (S) in
/-- The multiples of the identity commute with the action. -/
theorem barOp_act (k : ℕ) : ∀ (p : ℕ) (u : (barObj S p).obj n)
    (y : (reduced (underlying S.sub)).obj n),
    barActLin p n (((barOp S k p).app n).hom u)
      (((reducedMap ((linearMonoid S.sub).power k)).app n).hom y) =
    ((barOp S k p).app n).hom (barActLin p n u y) := by
  let r := ((reducedMap ((linearMonoid S.sub).power k)).app n).hom
  intro p
  cases p with
  | zero =>
    intro u y
    refine LinearMap.congr_fun (f := ((barDiff S 0).app n).hom ∘ₗ TensorProduct.map
      ((barOp S k 0).app n).hom r) (g := ((barOp S k 0).app n).hom ∘ₗ ((barDiff S 0).app n).hom)
      (barObj_one_ext fun a w => ?_) (u ⊗ₜ[ℚ] y)
    show barActLin 0 n (((barOp S k 0).app n).hom (barPoint a))
        (r (redElt w)) =
      ((barOp S k 0).app n).hom
        (barActLin 0 n (barPoint a) (redElt w))
    simp only [r]
    rw [barAct_zero_gen, map_sub, barOp_point, barOp_point, reducedMap_redElt,
      barAct_zero_gen, map_smul, smul_add]
  | succ p =>
    intro u y
    have hm : ∀ x, redMulLin S.sub n (r x) (r y) = r (redMulLin S.sub n x y) := by
      intro x
      refine LinearMap.congr_fun (LinearMap.congr_fun (f := (redMulLin S.sub n).compl₁₂ r r)
        (g := (redMulLin S.sub n).compr₂ r) (redElt_ext fun v => redElt_ext fun w => ?_) x) y
      have e : ∀ a b : S.sub.obj n, redMulLin S.sub n (redElt a) (redElt b) =
        redElt (a + b) - redElt a - redElt b := redMul_redElt
      show redMulLin S.sub n (r (redElt v)) (r (redElt w)) =
        r (redMulLin S.sub n (redElt v) (redElt w))
      simp only [r, e, map_sub, reducedMap_redElt, smul_add]
    induction u using barObj_succ_induction with
    | h0 =>
      simp
    | ht v x =>
      rw [barOp_tens, barActLin_tens, barActLin_tens, barOp_tens]
      exact congrArg _ (hm x)
    | ha a b ha hb =>
      simp [ha, hb]

variable (S) in
/-- The multiples of the identity commute with the differentials. -/
theorem barOp_diff (k p : ℕ) : barOp S k (p + 1) ≫ barDiff S p = barDiff S p ≫ barOp S k p := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  show ((barDiff S p).app n).hom (((barOp S k (p + 1)).app n).hom x) =
    ((barOp S k p).app n).hom (((barDiff S p).app n).hom x)
  induction p with
  | zero =>
    induction x using barObj_succ_induction with
    | h0 =>
      simp
    | ht u y =>
      rw [barOp_tens, barDiff_zero_tens, barDiff_zero_tens, barOp_act]
    | ha a b ha hb =>
      simp [ha, hb]
  | succ p ih =>
    induction x using barObj_succ_induction with
    | h0 =>
      simp
    | ht u y =>
      rw [barOp_tens, barDiff_succ_tens, barDiff_succ_tens, barOp_act, map_sub, ih u, barOp_tens]
    | ha a b ha hb =>
      simp [ha, hb]

variable (S) in
/-- The multiples of the identity commute with the augmentation. -/
theorem barOp_end (k : ℕ) : barOp S k 0 ≫ barEnd S =
    barEnd S ≫ freeS.map ((linearMonoid S.quo).power k) := by
  show freeS.map _ ≫ freeS.map _ = freeS.map _ ≫ freeS.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n x
  exact (congrArg (fun z => (S.proj.app n).hom z) (linearPower_app S.mid k n x)).trans
    ((map_smul (S.proj.app n).hom _ _).trans
      (linearPower_app S.quo k n ((S.proj.app n).hom x)).symm)

end StableMappingClass.RationalLoop
