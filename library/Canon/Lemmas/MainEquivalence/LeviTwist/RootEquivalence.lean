import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# Products of square roots with a line: the equivalence

Every square root of `N ⊗ (R ⊗ R)` is the product of a square root of `N` with `R`, and a map of
products comes from one map of square roots.

## Main results

* `MainEquivalence.LeviTwist.isPointEquivalence_rootTwist`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement SatakeTheory

namespace MainEquivalence.LeviTwist

section Invertible

variable {A B : Type u} [CommRing A] [CommRing B] {σ : A →+* B} {V R M S : Type u}
  [AddCommGroup V] [Module A V] [AddCommGroup R] [Module A R] [Module.Invertible A R]
  [AddCommGroup M] [Module B M] [AddCommGroup S] [Module B S] [Module.Invertible B S]

/-- Every linear map from an invertible module to its product with a second module is the product
with one element. -/
theorem existsUnique_tmul (u : S →ₗ[B] M ⊗[B] S) : ∃! m : M, ∀ r, u r = m ⊗ₜ r := by
  let E := Module.Invertible.rTensorEquiv B M
    (TensorProduct.comm B S (Module.Dual B S) ≪≫ₗ Module.Invertible.linearEquiv B S)
  have hE (f : B →ₗ[B] M) (r : S) : E f (1 ⊗ₜ r) = f 1 ⊗ₜ r := rfl
  refine ⟨E.symm (u ∘ₗ (TensorProduct.lid B S).toLinearMap) 1, fun r => ?_, fun m hm => ?_⟩
  · have h := hE (E.symm (u ∘ₗ (TensorProduct.lid B S).toLinearMap)) r
    rw [E.apply_symm_apply] at h
    simpa using h
  · have h : LinearMap.toSpanSingleton B M m =
        E.symm (u ∘ₗ (TensorProduct.lid B S).toLinearMap) := by
      rw [LinearEquiv.eq_symm_apply]
      refine TensorProduct.ext' fun a r => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, hm]
      exact (TensorProduct.smul_tmul a m r).trans (by simp)
    rw [← h, LinearMap.toSpanSingleton_apply_one]

/-- An element is determined by its products with the elements of a spanning set. -/
theorem eq_of_tmul_eq {s : Set S} (hs : Submodule.span B s = ⊤) {m m' : M}
    (h : ∀ r ∈ s, m ⊗ₜ[B] r = m' ⊗ₜ r) : m = m' := by
  have e : TensorProduct.mk B M S m = TensorProduct.mk B M S m' := LinearMap.ext_on hs h
  exact (existsUnique_tmul (TensorProduct.mk B M S m)).unique (fun _ => rfl) fun r =>
    LinearMap.congr_fun e r

/-- A semilinear map of products with invertible modules that are base changes of each other is the
product with one semilinear map. -/
theorem exists_factor_tmul (g : R →+ S) (hg : ∀ a r, g (a • r) = σ a • g r)
    (hspan : Submodule.span B (Set.range g) = ⊤) (h : V ⊗[A] R →+ M ⊗[B] S)
    (hh : ∀ a z, h (a • z) = σ a • h z) :
    ∃ f : V →+ M, (∀ a x, f (a • x) = σ a • f x) ∧ ∀ x r, h (x ⊗ₜ r) = f x ⊗ₜ g r := by
  have key (x : V) : ∃ m : M, ∀ r, h (x ⊗ₜ r) = m ⊗ₜ g r := by
    obtain ⟨u, ⟨hu, hug⟩, -⟩ := existsUnique_semilinear_factor (σ := σ) (τ := RingHom.id B) g hg
      hspan (h.comp (TensorProduct.mk A V R x).toAddMonoidHom) fun a r => by
        simp [hh]
    obtain ⟨m, hm, -⟩ := existsUnique_tmul { u with map_smul' := hu }
    exact ⟨m, fun r => (hug r).symm.trans (hm (g r))⟩
  choose f hf using key
  refine ⟨AddMonoidHom.mk' f fun x y => eq_of_tmul_eq hspan ?_, fun a x => eq_of_tmul_eq hspan ?_,
    hf⟩
  · rintro _ ⟨r, rfl⟩
    rw [← hf, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, hf, hf]
  · rintro _ ⟨r, rfl⟩
    change f (a • x) ⊗ₜ[B] g r = (σ a • f x) ⊗ₜ[B] g r
    rw [← hf, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', hh, hf]

omit [Module.Invertible A R] in
/-- Spanning images of products with an invertible module come from spanning images. -/
theorem span_range_of_tmul {g : R →+ S} {h : V ⊗[A] R →+ M ⊗[B] S} {f : V →+ M}
    (hf : ∀ x r, h (x ⊗ₜ r) = f x ⊗ₜ g r) (hspan : Submodule.span B (Set.range h) = ⊤) :
    Submodule.span B (Set.range f) = ⊤ := by
  have h₁ : LinearMap.range ((Submodule.span B (Set.range f)).subtype.rTensor S) = ⊤ := by
    refine top_unique (hspan ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x r => exact ⟨⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩ ⊗ₜ g r, (hf x r).symm⟩
    | add z w hz hw => exact map_add h z w ▸ Submodule.add_mem _ hz hw
  have h₂ := (Module.Invertible.rTensor_surjective_iff S).1 (LinearMap.range_eq_top.1 h₁)
  exact (Submodule.range_subtype _).symm.trans (LinearMap.range_eq_top.2 h₂)

variable (B M S) in
/-- The contraction of a product with the square of an invertible module by two functionals. -/
def contractSquare :
    (M ⊗[B] (S ⊗[B] S)) ⊗[B] (Module.Dual B S ⊗[B] Module.Dual B S) ≃ₗ[B] M :=
  Module.Invertible.rightCancelEquiv M (TensorProduct.comm B (S ⊗[B] S) _ ≪≫ₗ
    TensorProduct.tensorTensorTensorComm B _ _ _ _ ≪≫ₗ
      TensorProduct.congr (Module.Invertible.linearEquiv B S)
        (Module.Invertible.linearEquiv B S) ≪≫ₗ TensorProduct.lid B B)

/-- The contraction by two functionals times two elements is the product with their values. -/
theorem contractSquare_tmul (α β : Module.Dual B S) (r s : S) (z : M ⊗[B] (S ⊗[B] S)) :
    contractSquare B M S (z ⊗ₜ (α ⊗ₜ β)) ⊗ₜ[B] (r ⊗ₜ[B] s) = (α r * β s) • z := by
  have h (γ : Module.Dual B S) (x y : S) : γ x • y = γ y • x :=
    congrArg (TensorProduct.lid B S ∘ γ.rTensor S)
      (Module.Invertible.tmul_comm (R := B) (m₁ := x) (m₂ := y))
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, hz, hw, smul_add]
  | tmul m t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
        TensorProduct.add_tmul, ht, ht', smul_add]
    | tmul x y =>
      have h₁ : contractSquare B M S ((m ⊗ₜ (x ⊗ₜ y)) ⊗ₜ (α ⊗ₜ β)) = (α x * β y) • m := rfl
      rw [h₁, TensorProduct.smul_tmul, ← smul_tmul_smul, h α x r, h β y s, smul_tmul_smul,
        TensorProduct.tmul_smul]

end Invertible

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} (N R : StackLine Y)

variable {N} in
/-- A morphism of products of square roots comes from exactly one morphism of square roots. -/
theorem existsUnique_rootTwist_map (P Q : SquareRootPoint N)
    (h : SquareRootPoint.Hom (twistedRoot R P) (twistedRoot R Q)) :
    ∃! f : SquareRootPoint.Hom P Q, f.point = h.point ∧ twistedRootMap R f = h.root := by
  let φ : P.point ⟶ Q.point := h.point
  let H : P.root ⊗[Y.p.obj P.point] R.module P.point →+
    Q.root ⊗[Y.p.obj Q.point] R.module Q.point := h.root
  obtain ⟨f, hf, hfr⟩ := exists_factor_tmul (σ := (Y.p.map φ).hom.toRingHom) (R.map φ)
    (R.map_smul φ) (R.span_range_map φ) H h.root_smul
  refine ⟨⟨φ, f, hf, span_range_of_tmul hfr h.span_range_root, fun x y => ?_⟩,
    ⟨rfl, AddMonoidHom.ext fun z => ?_⟩, fun g hg => ?_⟩
  · refine eq_of_tmul_eq (span_range_semilinearTensor (σ := (Y.p.map φ).hom.toRingHom) (R.map φ)
      (R.map_smul φ) (R.map φ) (R.map_smul φ) (R.span_range_map φ) (R.span_range_map φ)) ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    | add t t' ht ht' => rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, ht, ht']
    | tmul r s =>
      exact (h.map_square (x ⊗ₜ r) (y ⊗ₜ s)).trans
        (congrArg₂ (fun u v => twistedSquare R Q (u ⊗ₜ v)) (hfr x r) (hfr y s))
  · induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero H).symm
    | add z w hz hw => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hw).trans
        (map_add H z w).symm)
    | tmul x r => exact (hfr x r).symm
  · refine SquareRootPoint.Hom.ext hg.1 (AddMonoidHom.ext fun x => ?_)
    refine eq_of_tmul_eq (R.span_range_map φ) ?_
    rintro _ ⟨r, rfl⟩
    have h₁ : φ = g.point := hg.1.symm
    exact (congrArg (fun χ => g.root x ⊗ₜ[Y.p.obj Q.point] R.map χ r) h₁).trans
      ((DFunLike.congr_fun hg.2 (x ⊗ₜ r)).trans (hfr x r))

theorem bijective_map_rootTwist (P Q : (squareRootGerbe N).obj) :
    Function.Bijective ((rootTwist N R).map : (P ⟶ Q) → _) := by
  refine ⟨fun f g e => ?_, fun h => ?_⟩
  · exact (existsUnique_rootTwist_map R P Q ((rootTwist N R).map f)).unique ⟨rfl, rfl⟩
      ⟨(congrArg SquareRootPoint.Hom.point e).symm, (congrArg SquareRootPoint.Hom.root e).symm⟩
  · obtain ⟨f, ⟨h₁, h₂⟩, -⟩ := existsUnique_rootTwist_map R P Q h
    exact ⟨f, SquareRootPoint.Hom.ext h₁ h₂⟩

variable {N R}

section

variable (S : SquareRootPoint (N.tensor (R.tensor R)))

/-- The product of a square root of a product with the square of `R` and the dual of `R`. -/
def untwistedRoot : SquareRootPoint N where
  point := S.point
  root := ModuleCat.of _ (S.root ⊗[Y.p.obj S.point] Module.Dual (Y.p.obj S.point)
    (R.module S.point))
  invertible := inferInstanceAs (Module.Invertible _ (S.root ⊗[Y.p.obj S.point]
    Module.Dual (Y.p.obj S.point) (R.module S.point)))
  square := TensorProduct.curry
    ((contractSquare (Y.p.obj S.point) (N.module S.point) (R.module S.point)).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.lift S.square) LinearMap.id ∘ₗ
        (TensorProduct.tensorTensorTensorComm _ _ _ _ _).toLinearMap)
  square_surjective := surjective_lift_curry ((contractSquare _ _ _).surjective.comp
    ((TensorProduct.map_surjective S.square_surjective (g' := LinearMap.id)
      Function.surjective_id).comp (TensorProduct.tensorTensorTensorComm _ _ _ _ _).surjective))

/-- The values of functionals on the factors. -/
def untwistedEval : (S.root ⊗[Y.p.obj S.point] Module.Dual (Y.p.obj S.point) (R.module S.point))
    ⊗[Y.p.obj S.point] R.module S.point ≃ₗ[Y.p.obj S.point] S.root :=
  Module.Invertible.rightCancelEquiv _ (Module.Invertible.linearEquiv _ _)

theorem square_untwistedRoot (z w : (twistedRoot R (untwistedRoot S)).root) :
    (twistedRoot R (untwistedRoot S)).square z w =
      S.square (untwistedEval S z) (untwistedEval S w) := by
  let W := (S.root ⊗[Y.p.obj S.point] Module.Dual (Y.p.obj S.point) (R.module S.point))
    ⊗[Y.p.obj S.point] R.module S.point
  let q : W ⊗[Y.p.obj S.point] W →ₗ[Y.p.obj S.point] (N.tensor (R.tensor R)).module S.point :=
    twistedSquare R (untwistedRoot S)
  have h : q = TensorProduct.lift S.square ∘ₗ
      TensorProduct.map (untwistedEval S).toLinearMap (untwistedEval S).toLinearMap := by
    refine TensorProduct.ext (TensorProduct.ext_threefold fun x α r =>
      TensorProduct.ext_threefold fun y β s => ?_)
    refine (contractSquare_tmul α β r s (S.square x y)).trans ?_
    exact (mul_smul _ _ _).trans ((congrArg _ ((S.square x).map_smul (β s) y).symm).trans
      (LinearMap.congr_fun (S.square.map_smul (α r) x) (β s • y)).symm)
  exact LinearMap.congr_fun h ((show W from z) ⊗ₜ (show W from w))

/-- The square root of `N ⊗ (R ⊗ R)` is the product of one of `N` with `R`. -/
def untwistedHom : SquareRootPoint.Hom (twistedRoot R (untwistedRoot S)) S where
  point := 𝟙 S.point
  root := (untwistedEval S).toLinearMap.toAddMonoidHom
  root_smul r x := ((untwistedEval S).map_smul r x).trans (congrArg (· • untwistedEval S x)
    (congrArg (fun f => f.hom r) (Y.p.map_id S.point)).symm)
  span_range_root := (congrArg (Submodule.span (Y.p.obj S.point))
    (untwistedEval S).surjective.range_eq).trans Submodule.span_univ
  map_square x y := ((N.tensor (R.tensor R)).map_id _ _).trans (square_untwistedRoot S x y)

end

variable (N R)

/-- **Square roots of `N` and of `N ⊗ (R ⊗ R)`** are the same. -/
theorem isPointEquivalence_rootTwist : IsPointEquivalence (rootTwist N R) where
  bijective_map := bijective_map_rootTwist N R
  reachesPoints S := ⟨untwistedRoot S, untwistedHom S, IsHomLift.of_fac' _ _ _ rfl rfl
    ((Y.p.map_id _).trans (Category.id_comp _).symm)⟩

end MainEquivalence.LeviTwist
