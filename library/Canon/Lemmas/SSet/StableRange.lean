import Canon.Lemmas.SSet.CofreeCochains
import Canon.Lemmas.SSet.FibreDescent

/-!
# The cohomology suspension of the cocycles in the stable range

The structure map `K(A, n) × Δ[1] ⟶ K(A, n + 1)` of the Eilenberg–MacLane spectrum in the cocycle
model (`SSet.cocycleSpace.σ`) detects the cohomology of `K(A, n + 1)` in the degrees up to
`2 n + 1`, with any coefficients: `SSet.cocycleSpace.exists_coboundary_eq_of_σ`.

The coboundary is a surjective map from the contractible simplicial set of all cochains of degree
`n` to `K(A, n + 1)`, with fibre `K(A, n)`.  The cohomology of its base is computed by descent from
its fibre powers, which are products with `K(A, n)`.  The cohomology of such a product relative to
the zero cocycle starts `n` degrees later than that of the other factor.

## Main definitions and results

* `SSet.cocycleSpace.cochains`, `SSet.cocycleSpace.d`: the cochains and their coboundary.
* `SSet.cocycleSpace.isAcyclicBelow_unionProd_zero`: the cohomology of a product with `K(A, n)`.
* `SSet.cocycleSpace.exists_coboundary_eq_of_σ`: the stable range.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.cocycleSpace

variable {M : Type u} [AddCommGroup M] {A : Type u} [AddCommGroup A]

section Maps

variable (A) (n : ℕ)

/-- The zero cocycles, as a subcomplex. -/
def zero : (cocycleSpace A n).Subcomplex where
  obj _ := {0}
  map θ c hc := by
    rw [Set.mem_singleton_iff] at hc
    rw [hc]
    rfl

/-- The simplicial set of the cochains of degree `n`. -/
abbrev cochains : SSet.{u} := cofreeCochains A fun _ : Unit => n

/-- The coboundary, from the cochains of degree `n` to the cocycles of degree `n + 1`. -/
def d : cochains A n ⟶ cocycleSpace A (n + 1) :=
  lift (coboundary (cofreeCochains.gen ())) (coboundary_coboundary _)

/-- The inclusion of the cocycles into the cochains. -/
def incl : cocycleSpace A n ⟶ cochains A n := cofreeCochains.lift fun _ => gen

/-- The contraction of the cochains to zero, by the cone of the tautological cochain. -/
def cone : cochains A n ⊗ Δ[1] ⟶ cochains A n :=
  cofreeCochains.lift fun _ => coneCochain (cofreeCochains.gen ())

end Maps

variable {n : ℕ}

/-- The coboundary of a cochain, as a cocycle of a simplex. -/
theorem d_app_val {k : SimplexCategoryᵒᵖ} (w : (cochains A n).obj k) :
    ((d A n).app k w).1 = coboundary (w ()) := by
  change pullCochain (yonedaEquiv.symm _) (coboundary _) = _
  rw [← coboundary_pullCochain]
  refine congrArg coboundary (funext fun θ => ?_)
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  refine (congrArg (cofreeCochains.gen ()) (yonedaEquiv_symm_app_objEquiv_symm _ φ)).trans ?_
  change w () ((SSet.stdSimplex.map φ).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- A cocycle of a simplex, as a cochain. -/
theorem incl_app {k : SimplexCategoryᵒᵖ} (z : (cocycleSpace A n).obj k) :
    (incl A n).app k z = fun _ => z.1 := by
  refine funext fun _ => funext fun θ => ?_
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  exact (congrArg gen (yonedaEquiv_symm_app_objEquiv_symm _ φ)).trans (gen_map z φ)

/-- The inclusion of the cocycles is injective. -/
theorem injective_incl (k : SimplexCategoryᵒᵖ) : Function.Injective ((incl A n).app k) :=
  fun y y' h => Subtype.ext (congrFun ((incl_app y).symm.trans (h.trans (incl_app y'))) ())

/-- The coboundary of a cocycle is zero. -/
theorem d_app_incl_app {k : SimplexCategoryᵒᵖ} (z : (cocycleSpace A n).obj k) :
    (d A n).app k ((incl A n).app k z) ∈ (zero A (n + 1)).obj k := by
  refine Subtype.ext ((d_app_val _).trans ?_)
  rw [incl_app]
  have h := z.2
  rwa [AddMonoidHom.mem_ker, coboundaryHom_apply] at h

/-- A cochain whose coboundary is zero is a cocycle. -/
theorem exists_incl_app_eq {k : SimplexCategoryᵒᵖ} {w : (cochains A n).obj k}
    (hw : (d A n).app k w ∈ (zero A (n + 1)).obj k) : ∃ z, (incl A n).app k z = w :=
  ⟨⟨w (), by
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply, ← d_app_val, show _ = _ from hw]
    rfl⟩, incl_app _⟩

/-- Every cocycle of positive degree of a simplex is a coboundary; here with a further factor. -/
theorem surjective_whiskerLeft_d (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective ((X ◁ d A n).app k) := by
  rintro ⟨x, c⟩
  induction k using Opposite.rec with | _ k => ?_
  induction k using SimplexCategory.rec with | _ m => ?_
  obtain ⟨e, he⟩ := exists_coboundary_eq_of_stdSimplex c.1 (by
    have h := c.2
    rwa [AddMonoidHom.mem_ker, coboundaryHom_apply] at h)
  exact ⟨(x, fun _ => e), Prod.ext rfl (Subtype.ext ((d_app_val _).trans he))⟩

/-- The contraction ends at the identity. -/
theorem ι₁_cone : ι₁ ≫ cone A n = 𝟙 _ := cofreeCochains.hom_ext fun _ => by
  rw [pullCochain_comp, cone, cofreeCochains.pullCochain_lift, pullCochain_ι₁_coneCochain,
    pullCochain_id]

/-- The contraction starts at zero. -/
theorem ι₀_cone : ι₀ ≫ cone A n = cofreeCochains.lift fun _ => 0 :=
  cofreeCochains.hom_ext fun _ => by
    rw [pullCochain_comp, cone, cofreeCochains.pullCochain_lift, pullCochain_ι₀_coneCochain,
      cofreeCochains.pullCochain_lift]

/-- The contraction fixes zero. -/
theorem cone_app_zero {k : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{u}).obj k) :
    (cone A n).app k (fun _ => 0, τ) = fun _ => 0 := by
  refine funext fun _ => funext fun θ => ?_
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  exact (congrArg (coneCochain (X := cochains A n) (cofreeCochains.gen ()))
    (yonedaEquiv_symm_app_objEquiv_symm (X := cochains A n ⊗ Δ[1]) (fun _ => 0, τ) φ)).trans
      (ite_self _)

/-- On the cocycles, the contraction followed by the coboundary is the structure map. -/
theorem incl_cone_d : incl A n ▷ Δ[1] ≫ cone A n ≫ d A n = σ A n := hom_ext (by
  rw [pullCochain_comp, pullCochain_comp, d, pullCochain_lift, pullCochain_σ,
    ← coboundary_pullCochain, ← coboundary_pullCochain, cone, cofreeCochains.pullCochain_lift,
    pullCochain_whiskerRight_coneCochain, incl, cofreeCochains.pullCochain_lift])

open fibrePower

/-- One more factor of a fibre power of the coboundary is a factor of cocycles: the difference of
the first two entries. -/
theorem isAcyclicBelow_fatDiagonal_succ {X : SSet.{u}}
    {Z : (X ⊗ cocycleSpace A (n + 1)).Subcomplex} {s r : ℕ}
    (h : IsAcyclicBelow M ((fatDiagonal (q := X ◁ d A n) Z s).unionProd (zero A n)) r) :
    IsAcyclicBelow M (fatDiagonal (q := X ◁ d A n) Z (s + 1)) r := by
  let q := X ◁ d A n
  obtain ⟨g, hg₀⟩ : ∃ g, g = pullCochain (snd X (cochains A n)) (cofreeCochains.gen ()) := ⟨_, rfl⟩
  have hdg : coboundary g = pullCochain (q ≫ snd _ _) gen := by
    rw [whiskerLeft_snd, pullCochain_comp, d, pullCochain_lift, hg₀, coboundary_pullCochain]
  have hg : coboundary (pullCochain (eval 0 : fibrePower q (s + 1) ⟶ _) g -
      pullCochain (eval 1) g) = 0 := by
    rw [coboundary_sub, coboundary_pullCochain, coboundary_pullCochain, hdg, ← pullCochain_comp,
      ← pullCochain_comp, eval_comp_assoc 1, sub_self]
  -- the difference of the first two entries, and its inverse
  let φ : fibrePower q (s + 1) ⟶ fibrePower q s ⊗ cocycleSpace A n :=
    CartesianMonoidalCategory.lift tail (lift _ hg)
  let a : fibrePower q s ⊗ cocycleSpace A n ⟶ X ⊗ cochains A n :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ eval 0 ≫ fst _ _)
      (cofreeCochains.lift fun _ => pullCochain (fst _ _ ≫ eval 0) g + pullCochain (snd _ _) gen)
  have hag : pullCochain a g = pullCochain (fst _ _ ≫ eval 0) g + pullCochain (snd _ _) gen := by
    rw [hg₀, ← pullCochain_comp, lift_snd, cofreeCochains.pullCochain_lift, ← hg₀]
  have ha : a ≫ q = fst _ _ ≫ eval 0 ≫ q := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hom_ext ?_)
    · simp [a, q]
    · rw [Category.assoc, pullCochain_comp, ← hdg, ← coboundary_pullCochain, hag, coboundary_add,
        coboundary_pullCochain_gen, add_zero, coboundary_pullCochain, hdg, ← pullCochain_comp,
        Category.assoc, Category.assoc, Category.assoc]
  have hφa : φ ≫ a = eval 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (cofreeCochains.hom_ext fun _ => ?_)
    · have h₁ : (eval 1 : fibrePower q (s + 1) ⟶ _) ≫ fst _ _ = eval 0 ≫ fst _ _ := by
        simpa [q] using eval_comp_assoc (q := q) (s := s + 1) 1 (fst _ _)
      simpa [φ, a, tail_eval_assoc] using h₁
    · rw [pullCochain_comp (φ ≫ a), pullCochain_comp (eval 0) (snd _ _), ← hg₀, pullCochain_comp,
        hag]
      change pullCochain (φ ≫ fst _ _ ≫ eval 0) g + pullCochain (φ ≫ snd _ _) gen = _
      rw [lift_fst_assoc, lift_snd, pullCochain_lift, tail_eval, add_sub_cancel]
  refine h.of_retract φ (consHom a (fst _ _) ha) ?_ (fun k y hy => ?_) fun k y hy => ?_
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_)
    change (Fin.cons (a.app k (φ.app k y)) (erase 0 y).1 : Fin (s + 2) → _) = y.1
    rw [show a.app k (φ.app k y) = y.1 0 from congrArg (fun α => α.app k y) hφa]
    exact funext fun i => by obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl
  · refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    obtain ⟨i, hi⟩ | hy := hy
    · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · refine .inl (Subtype.ext ?_)
        have e (i : Fin (s + 2)) : pullCochain (yonedaEquiv.symm y) (pullCochain (eval i) g) =
            pullCochain (yonedaEquiv.symm (y.1 i)) g := by
          rw [← pullCochain_comp, yonedaEquiv_symm_comp]
          rfl
        change pullCochain (yonedaEquiv.symm y) (pullCochain (eval 0) g) -
          pullCochain (yonedaEquiv.symm y) (pullCochain (eval 1) g) = 0
        rw [e, e, show y.1 0 = y.1 1 from hi, sub_self]
      · exact .inr (.inl ⟨i, hi⟩)
    · exact .inr (.inr (by
        change q.app k (y.1 1) ∈ _
        rwa [y.2]))
  · obtain hy | ⟨i, hi⟩ | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
    · refine .inl ⟨0, ?_⟩
      change a.app k y = (fst _ _ ≫ eval 0 : _ ⟶ X ⊗ cochains A n).app k y
      refine yonedaEquiv.symm.injective ?_
      rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp]
      have hz : yonedaEquiv.symm y ≫ snd _ _ = yonedaEquiv.symm (0 : (cocycleSpace A n).obj k) := by
        rw [yonedaEquiv_symm_comp]
        exact congrArg yonedaEquiv.symm hy
      refine CartesianMonoidalCategory.hom_ext _ _ rfl (cofreeCochains.hom_ext fun _ => ?_)
      rw [pullCochain_comp _ (snd _ _), pullCochain_comp _ (snd _ _), ← hg₀, pullCochain_comp _ a,
        hag]
      change pullCochain (yonedaEquiv.symm y ≫ fst _ _ ≫ eval 0) g +
        pullCochain (yonedaEquiv.symm y ≫ snd _ _) gen = _
      rw [hz]
      exact add_eq_left.2 rfl
    · exact .inl ⟨i.succ, hi⟩
    · refine .inr ?_
      change (a ≫ q).app k y ∈ Z.obj k
      rwa [ha]

/-- If the cohomology of `(X, Z) × (K(A, n), 0)` starts in degree `r`, then that of
`(X, Z) × (cochains, cocycles)` starts in degree `r + 1`, since the cochains are contractible. -/
theorem isAcyclicBelow_preimage {X : SSet.{u}} {Z : X.Subcomplex} {r : ℕ}
    (h : IsAcyclicBelow M (Z.unionProd (zero A n)) r) :
    IsAcyclicBelow M ((Z.unionProd (zero A (n + 1))).preimage (X ◁ d A n)) (r + 1) := by
  intro t ht f hf hd
  let G : (X ⊗ cochains A n) ⊗ Δ[1] ⟶ X ⊗ cochains A n :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ cone A n)
  have h₁ : ι₁ ≫ G = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ rfl (by
    rw [Category.assoc, lift_snd]
    exact congrArg (snd X _ ≫ ·) (ι₁_cone (A := A) (n := n)))
  have hD {k : SimplexCategoryᵒᵖ} (x : X.obj k) :
      (x, fun _ => 0) ∈ ((Z.unionProd (zero A (n + 1))).preimage (X ◁ d A n)).obj k :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (.inl (Subtype.ext ((d_app_val _).trans
      coboundary_zero)))
  have h₀ : pullCochain ι₀ (pullCochain G f) = 0 := funext fun y => by
    have : G.app _ (ι₀.app _ y) = (y.1, fun _ => 0) :=
      Prod.ext rfl (congrArg (fun φ => φ.app _ y.2) (ι₀_cone (A := A) (n := n)))
    rw [pullCochain_apply, pullCochain_apply, this]
    exact hf _ (hD _)
  have hd' : coboundary (pullCochain G f) = 0 := by rw [coboundary_pullCochain, hd]; rfl
  cases t with
  | zero =>
    have e := prismCochain_coboundary_zero (pullCochain G f)
    rw [hd', prismCochain_zero, h₀, sub_zero, ← pullCochain_comp, h₁, pullCochain_id] at e
    exact e.symm
  | succ t =>
    let g := prismCochain (pullCochain G f)
    have hg : coboundary g = f := by
      rw [coboundary_prismCochain, hd', prismCochain_zero, h₀, sub_zero, sub_zero,
        ← pullCochain_comp, h₁, pullCochain_id]
    have hgZ (y : (X ⊗ cochains A n : SSet.{u}) _⦋t⦌) (hy : y.1 ∈ Z.obj _) : g y = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [pullCochain_apply, hf _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (.inr ?_)), smul_zero]
        exact Z.map (SimplexCategory.σ k).op hy
    have hg₀ (x : X _⦋t⦌) : g (x, fun _ => 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : G.app _ (prismSimplex k (x, fun _ => 0)) = (X.σ k x, fun _ => 0) :=
          Prod.ext rfl (cone_app_zero _)
        rw [pullCochain_apply, this, hf _ (hD _), smul_zero]
    -- on the product with the cocycles `g` is a relative cocycle
    let j := X ◁ incl A n
    have hj := h (t := t) (by omega) (pullCochain j g) (fun y hy => by
        obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
        · have : j.app _ y = (y.1, fun _ => 0) := Prod.ext rfl (by
            refine (incl_app y.2).trans ?_
            rw [show y.2 = 0 from hy]
            rfl)
          exact (congrArg g this).trans (hg₀ _)
        · exact hgZ _ hy) (by
      rw [coboundary_pullCochain, hg]
      exact funext fun y => hf _ ((Subcomplex.mem_unionProd_iff _ _ _).2
        (.inl (d_app_incl_app y.2))))
    cases t with
    | zero =>
      refine ⟨g, fun y hy => ?_, hg⟩
      obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · obtain ⟨z, hz⟩ := exists_incl_app_eq hy
        have : j.app _ (y.1, z) = y := Prod.ext rfl hz
        exact (congrArg g this).symm.trans (congrFun hj (y.1, z))
      · exact hgZ _ hy
    | succ t =>
      obtain ⟨b, hb, hb'⟩ := hj
      have hinj : Function.Injective (j.app (op ⦋t⦌)) := fun y y' h =>
        Prod.ext (congrArg (fun p : (X ⊗ cochains A n : SSet.{u}) _⦋t⦌ => p.1) h)
          (injective_incl _ (congrArg (fun p : (X ⊗ cochains A n : SSet.{u}) _⦋t⦌ => p.2) h))
      let b' : (X ⊗ cochains A n : SSet.{u}) _⦋t⦌ → M := Function.extend (j.app (op ⦋t⦌)) b 0
      have hjb : pullCochain j b' = b := funext fun y => hinj.extend_apply _ _ y
      refine ⟨g - coboundary b', fun y hy => ?_, by
        rw [coboundary_sub, coboundary_coboundary, sub_zero, hg]⟩
      obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · obtain ⟨z, hz⟩ := exists_incl_app_eq hy
        have e : g (j.app _ (y.1, z)) = coboundary b' (j.app _ (y.1, z)) :=
          congrFun (hb'.symm.trans ((congrArg coboundary hjb).symm.trans
            (coboundary_pullCochain j b'))) (y.1, z)
        rw [show j.app _ (y.1, z) = y from Prod.ext rfl hz] at e
        rw [Pi.sub_apply, e, sub_self]
      · have hbZ : ∀ x ∈ (Z.preimage (fst X (cochains A n))).obj (op ⦋t⦌), b' x = 0 := by
          intro x hx
          by_cases hz : ∃ z, j.app _ z = x
          · obtain ⟨z, rfl⟩ := hz
            exact (congrFun hjb z).trans (hb _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (.inr hx)))
          · exact Function.extend_apply' _ _ _ hz
        rw [Pi.sub_apply, hgZ _ hy, coboundary_eq_zero_of_mem hbZ y hy, sub_zero]

/-- The product with the discrete simplicial set `K(A, 0)`: one copy of the other factor for each
element of `A`. -/
theorem isAcyclicBelow_unionProd_zero_zero {X : SSet.{u}} {Z : X.Subcomplex} {r : ℕ}
    (h : IsAcyclicBelow M Z r) : IsAcyclicBelow M (Z.unionProd (zero A 0)) r := by
  intro t ht f hf hd
  let i (a : A) : X ⟶ X ⊗ cocycleSpace A 0 := CartesianMonoidalCategory.lift (𝟙 X)
    (({ app := fun _ => TypeCat.ofHom fun _ => a
        naturality := fun _ _ _ => rfl } : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A) ≫ ofConst A)
  have hi {k : SimplexCategoryᵒᵖ} (y : (X ⊗ cocycleSpace A 0).obj k) :
      (i ((toConst A).app k y.2)).app k y.1 = y :=
    Prod.ext rfl (congrArg (fun φ => φ.app k y.2) (zeroIso A).hom_inv_id)
  have hi₀ {k : SimplexCategoryᵒᵖ} (x : X.obj k) : ((i 0).app k x).2 = 0 := rfl
  have key (a : A) := h ht (pullCochain (i a) f)
    (fun x hx => hf _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (.inr hx)))
    (by rw [coboundary_pullCochain, hd]; rfl)
  cases t with
  | zero => exact funext fun y => (congrArg f (hi y)).symm.trans (congrFun (key _) y.1)
  | succ t =>
    obtain ⟨g, hg, hg', hg₀⟩ : ∃ g : A → X _⦋t⦌ → M, (∀ a, ∀ x ∈ Z.obj _, g a x = 0) ∧
        (∀ a, coboundary (g a) = pullCochain (i a) f) ∧ g 0 = 0 := by
      classical
      choose g hg hg' using key
      refine ⟨Function.update g 0 0, fun a x hx => ?_, fun a => ?_, Function.update_self _ _ _⟩
      · obtain rfl | ha := eq_or_ne a 0
        · rw [Function.update_self]
          rfl
        · rw [Function.update_of_ne ha, hg a x hx]
      · obtain rfl | ha := eq_or_ne a 0
        · rw [Function.update_self, coboundary_zero]
          exact funext fun x => (hf _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (.inl (hi₀ x)))).symm
        · rw [Function.update_of_ne ha, hg']
    let v (k : SimplexCategoryᵒᵖ) (z : (cocycleSpace A 0).obj k) : A := (toConst A).app k z
    refine ⟨fun y => g (v _ y.2) y.1, fun y hy => ?_, funext fun y => ?_⟩
    · obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · exact congrFun ((congrArg (fun z => g (v _ z)) hy).trans hg₀) y.1
      · exact hg _ _ hy
    · have e (j : Fin (t + 2)) : v _ ((cocycleSpace A 0).δ j y.2) = v _ y.2 :=
        NatTrans.naturality_apply (toConst A) (SimplexCategory.δ j).op y.2
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((congrFun (hg' (v _ y.2)) y.1).trans
        (congrArg f (hi y)))
      exact congrArg (fun a => (-1 : ℤ) ^ (j : ℕ) • g a (X.δ j y.1)) (e j)

/-- **The cohomology of the product of a pair `(X, Z)` with `(K(A, n), 0)` starts `n` degrees later
than that of the pair.** -/
theorem isAcyclicBelow_unionProd_zero (n : ℕ) : ∀ {X : SSet.{u}} {Z : X.Subcomplex} {r : ℕ},
    IsAcyclicBelow M Z r → IsAcyclicBelow M (Z.unionProd (zero A n)) (r + n) := by
  induction n with
  | zero => exact isAcyclicBelow_unionProd_zero_zero
  | succ n ih =>
    intro X Z r hZ
    have hp := isAcyclicBelow_preimage (ih hZ)
    have hD (s : ℕ) : IsAcyclicBelow M (fatDiagonal (q := X ◁ d A n)
        (Z.unionProd (zero A (n + 1))) s) (r + n + 1) := by
      induction s with
      | zero => exact isAcyclicBelow_fatDiagonal_zero hp
      | succ s ihs => exact isAcyclicBelow_fatDiagonal_succ ((ih ihs).mono (by omega))
    intro t ht c hc hd
    have hp' := hp (t := t) (by omega) (pullCochain (X ◁ d A n) c)
      (fun y hy => hc _ hy) (by rw [coboundary_pullCochain, hd]; rfl)
    cases t with
    | zero =>
      refine funext fun y => ?_
      obtain ⟨x, rfl⟩ := surjective_whiskerLeft_d X _ y
      exact congrFun hp' x
    | succ t =>
      obtain ⟨e, he, he'⟩ := hp'
      exact exists_coboundary_eq_of_pull (surjective_whiskerLeft_d X)
        (fun s => (hD (s + 1)).mono (by omega)) he he'

/-- The fibre powers of the coboundary with two or more factors, relative to the sequences with two
equal neighbours and to those of cocycles, have no cohomology up to the degree `2 n`. -/
theorem isAcyclicBelow_fatDiagonal (X : SSet.{u}) (n s : ℕ) :
    IsAcyclicBelow M (fatDiagonal (q := X ◁ d A n)
      ((⊥ : X.Subcomplex).unionProd (zero A (n + 1))) (s + 1)) (2 * n + 1) := by
  have h₀ : IsAcyclicBelow M (⊥ : X.Subcomplex) 0 := fun t ht => absurd ht (Nat.not_lt_zero t)
  induction s with
  | zero => exact (isAcyclicBelow_fatDiagonal_succ (isAcyclicBelow_unionProd_zero n
      (isAcyclicBelow_fatDiagonal_zero (isAcyclicBelow_preimage
        (isAcyclicBelow_unionProd_zero n h₀))))).mono (by omega)
  | succ s ih => exact (isAcyclicBelow_fatDiagonal_succ
      (isAcyclicBelow_unionProd_zero n ih)).mono (by omega)

/-- **The cohomology suspension is injective in the stable range.**  Let `c` be a cocycle of
`K(A, n + 1)` of degree `m + 1 ≤ 2 n + 1`.  If its pullback along the structure map
`K(A, n) × Δ[1] ⟶ K(A, n + 1)` is the coboundary of a cochain that agrees on both ends, then `c` is
a coboundary. -/
theorem exists_coboundary_eq_of_σ {m : ℕ} (hm : m ≤ 2 * n)
    {c : (cocycleSpace A (n + 1)) _⦋m + 1⦌ → M} (hc : coboundary c = 0)
    {b : (cocycleSpace A n ⊗ Δ[1] : SSet.{u}) _⦋m⦌ → M}
    (hb : coboundary b = pullCochain (σ A n) c) (h : pullCochain ι₀ b = pullCochain ι₁ b) :
    ∃ e, coboundary e = c := by
  -- a cohomologous cocycle vanishes at zero
  let p (W : SSet.{u}) : W ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from W
  let z : (Δ[0] : SSet.{u}) ⟶ cocycleSpace A (n + 1) := lift 0 coboundary_zero
  have hp {V W : SSet.{u}} (φ : V ⟶ W) : φ ≫ p W = p V := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨e₀, he₀⟩ := exists_coboundary_eq_of_stdSimplex (pullCochain z c)
    (by rw [coboundary_pullCochain, hc]; rfl)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = c - coboundary (pullCochain (p _) e₀) := ⟨_, rfl⟩
  have hcz : pullCochain z c₁ = 0 := by
    rw [hc₁]
    change pullCochain z c - pullCochain z (coboundary (pullCochain (p _) e₀)) = 0
    rw [← he₀, ← coboundary_pullCochain, ← pullCochain_comp,
      show z ≫ p _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, pullCochain_id, sub_self]
  have hc₁' : coboundary c₁ = 0 := by rw [hc₁, coboundary_sub, hc, coboundary_coboundary, sub_zero]
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = b - pullCochain (p _) e₀ := ⟨_, rfl⟩
  have hbσ : coboundary b₁ = pullCochain (σ A n) c₁ := by
    rw [hb₁, coboundary_sub, hb, hc₁]
    change _ = pullCochain (σ A n) c - pullCochain (σ A n) (coboundary (pullCochain (p _) e₀))
    rw [← coboundary_pullCochain, ← pullCochain_comp, hp]
  have hb₁' : pullCochain ι₀ b₁ = pullCochain ι₁ b₁ := by
    rw [hb₁]
    change pullCochain ι₀ b - pullCochain (ι₀ ≫ p _) e₀ =
      pullCochain ι₁ b - pullCochain (ι₁ ≫ p _) e₀
    rw [h, hp, hp]
  -- its pullback to the cochains is the coboundary of its integral along the contraction
  obtain ⟨ω, hω⟩ : ∃ ω, ω = pullCochain (cone A n ≫ d A n) c₁ := ⟨_, rfl⟩
  have hω₁ : pullCochain ι₁ ω = pullCochain (d A n) c₁ := by
    rw [hω, ← pullCochain_comp, ← Category.assoc, ι₁_cone, Category.id_comp]
  have hω₀ : pullCochain ι₀ ω = 0 := by
    have e : ι₀ ≫ cone A n ≫ d A n = p _ ≫ z := hom_ext (by
      rw [← Category.assoc, ι₀_cone, pullCochain_comp, d, pullCochain_lift,
        ← coboundary_pullCochain, cofreeCochains.pullCochain_lift, coboundary_zero,
        pullCochain_comp, pullCochain_lift, pullCochain_zero])
    rw [hω, ← pullCochain_comp, e, pullCochain_comp, hcz, pullCochain_zero]
  have hωd : coboundary ω = 0 := by rw [hω, coboundary_pullCochain, hc₁', pullCochain_zero]
  have he₁ : coboundary (prismCochain ω) = pullCochain (d A n) c₁ := by
    rw [coboundary_prismCochain, hω₁, hω₀, hωd, prismCochain_zero, sub_zero, sub_zero]
  have hi : pullCochain (incl A n) (prismCochain ω) = prismCochain (coboundary b₁) := by
    rw [← prismCochain_pullCochain, hω, ← pullCochain_comp, incl_cone_d, hbσ]
  -- corrected, the integral vanishes on the cocycles
  obtain ⟨e, he, he'⟩ : ∃ e, coboundary e = pullCochain (d A n) c₁ ∧
      pullCochain (incl A n) e = 0 := by
    cases m with
    | zero => exact ⟨_, he₁, by rw [hi, prismCochain_coboundary_zero, hb₁', sub_self]⟩
    | succ m =>
      let a : cochains A n _⦋m⦌ → M :=
        Function.extend ((incl A n).app (op ⦋m⦌)) (prismCochain b₁) 0
      have ha : pullCochain (incl A n) a = prismCochain b₁ :=
        funext fun y => (injective_incl _).extend_apply _ _ y
      refine ⟨prismCochain ω + coboundary a, by
        rw [coboundary_add, coboundary_coboundary, add_zero, he₁], ?_⟩
      change pullCochain (incl A n) (prismCochain ω) + pullCochain (incl A n) (coboundary a) = 0
      rw [hi, ← coboundary_pullCochain, ha, coboundary_prismCochain, hb₁', sub_self, zero_sub,
        add_neg_cancel]
  -- descent along the coboundary
  obtain ⟨b', -, hb'⟩ := exists_coboundary_eq_of_pull (surjective_whiskerLeft_d (𝟙_ SSet.{u}))
    (fun s => (isAcyclicBelow_fatDiagonal (M := M) (𝟙_ SSet.{u}) n s).mono (by omega))
    (c := pullCochain (snd _ _) c₁) (e := pullCochain (snd _ _) e) (fun y hy => by
      obtain ⟨x, hx⟩ := exists_incl_app_eq
        (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_right fun h => h)
      exact (congrArg e hx).symm.trans (congrFun he' x)) (by
      rw [coboundary_pullCochain, he, ← pullCochain_comp, ← pullCochain_comp, whiskerLeft_snd])
  refine ⟨pullCochain (λ_ _).inv b' + pullCochain (p _) e₀, ?_⟩
  rw [coboundary_add, coboundary_pullCochain, hb', ← pullCochain_comp, leftUnitor_inv_snd,
    pullCochain_id, hc₁, sub_add_cancel]

end SSet.cocycleSpace
