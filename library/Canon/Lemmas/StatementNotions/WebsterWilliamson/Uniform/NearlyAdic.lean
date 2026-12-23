import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.AdicUpTo
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteImages
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Nearly adic systems of modules

A projective system of finite modules is nearly adic, if its members are the quotients of the limit
by the powers of an element `a`, up to a bounded power of `a`.

## Main definitions

* `WebsterWilliamson.IsNearlyAdic a`: the nearly adic systems.

## Main results

* `WebsterWilliamson.exact_limMap`: the limits of systems of finite modules are exact.
-/

open CategoryTheory Limits Opposite

namespace WebsterWilliamson

variable {O : Type} [CommRing O]

/-- The limits of an exact sequence of systems of finite modules form an exact sequence. -/
theorem exact_limMap {N₁ N₂ N₃ : ℕᵒᵖ ⥤ ModuleCat.{0} O} {f : N₁ ⟶ N₂} {g : N₂ ⟶ N₃} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) [∀ m, Finite (N₁.obj m)] :
    Function.Exact (limMap f).hom (limMap g).hom :=
  exact_limMap_of_hasFiniteImages h ⟨0, fun _ ↦ Set.toFinite _⟩

/-- A projective system of finite modules is nearly adic, if its members are the quotients of the
limit by the powers of `a`, up to a bounded power of `a`. -/
structure IsNearlyAdic (a : O) (N : ℕᵒᵖ ⥤ ModuleCat.{0} O) : Prop where
  finite_obj (m : ℕᵒᵖ) : Finite (N.obj m)
  finite_limit : Module.Finite O (limit N : ModuleCat O)
  exists_isAdicUpTo : ∃ c, IsAdicUpTo a c fun m ↦ (limit.π N (op m)).hom

variable (a : O)

instance [IsNoetherianRing O] :
    IsClosedUnderExact (IsNearlyAdic a : ObjectProperty (ℕᵒᵖ ⥤ ModuleCat.{0} O)) where
  prop_of_exact {X₁ X₂ X₃ X₄ X₅ f₁ f₂ f₃ f₄ w₁ w₂ w₃} h₁ h₂ h₃ H₁ H₂ H₄ H₅ := by
    have := H₁.finite_obj
    have := H₂.finite_obj
    have := H₄.finite_obj
    have hX₃ (m : ℕᵒᵖ) : Finite (X₃.obj m) :=
      @ShortComplex.Exact.ab_finite _ ((h₂.map ((evaluation _ _).obj m)).map (forget₂ _ Ab))
        (H₂.finite_obj m) (H₄.finite_obj m)
    have := H₂.finite_limit
    have := H₄.finite_limit
    have := H₅.finite_limit
    obtain ⟨c₁, h₁'⟩ := H₁.exists_isAdicUpTo
    obtain ⟨c₂, h₂'⟩ := H₂.exists_isAdicUpTo
    obtain ⟨c₄, h₄'⟩ := H₄.exists_isAdicUpTo
    obtain ⟨c₅, h₅'⟩ := H₅.exists_isAdicUpTo
    refine ⟨hX₃, ?_, ?_⟩
    · have := isNoetherian_of_range_eq_ker (limMap f₂).hom (limMap f₃).hom
        (exact_limMap h₂).linearMap_ker_eq.symm
      infer_instance
    · refine IsAdicUpTo.exists_of_exact (c := c₁ + c₂ + c₄ + c₅) (h₁'.mono (by lia))
        (h₂'.mono (by lia)) (h₄'.mono (by lia)) (h₅'.mono (by lia)) (fun m y hy ↦ ?_)
        (fun m y ↦ (congr($(limMap_π f₁ (op m)) y)).symm)
        (fun m y ↦ (congr($(limMap_π f₂ (op m)) y)).symm)
        (fun m y ↦ (congr($(limMap_π f₃ (op m)) y)).symm)
        (fun m y ↦ (congr($(limMap_π f₄ (op m)) y)).symm)
        (exact_limMap h₁) (exact_limMap h₂) (exact_limMap h₃) (fun m ↦ exact_app h₁ (op m))
        (fun m ↦ exact_app h₂ (op m)) (fun m ↦ exact_app h₃ (op m))
      exact (congr($(limit.w X₃ (homOfLE m.le_succ).op) y)).symm.trans
        ((congrArg (X₃.map _) hy).trans (map_zero _))

variable {a}

/-- The zero system is nearly adic. -/
theorem isNearlyAdic_of_isZero {N : ℕᵒᵖ ⥤ ModuleCat.{0} O} (hN : IsZero N) : IsNearlyAdic a N := by
  have h (m : ℕᵒᵖ) : Subsingleton (N.obj m) := ModuleCat.subsingleton_of_isZero (hN.obj m)
  have h' : Subsingleton (limit N : ModuleCat O) :=
    ⟨fun x y ↦ Concrete.limit_ext _ _ _ fun m ↦ (h m).elim _ _⟩
  exact ⟨fun m ↦ inferInstance, inferInstance, 0, fun m ↦
    ⟨fun x ↦ ⟨(h _).elim _ _, 0, (h _).elim _ _⟩, fun y _ ↦ ⟨0, h'.elim _ _⟩⟩⟩

instance : ObjectProperty.ContainsZero (IsNearlyAdic a) where
  exists_zero := ⟨_, isZero_zero _, isNearlyAdic_of_isZero (isZero_zero _)⟩

/-- A system of finite modules is nearly adic, if its `m`-th member is the quotient of the next one
by `a ^ m`. -/
theorem isNearlyAdic_of_surjective [IsNoetherianRing O] [IsAdicComplete (Ideal.span {a}) O]
    {N : ℕᵒᵖ ⥤ ModuleCat.{0} O} [∀ m, Finite (N.obj m)]
    (h : ∀ m : ℕ, Function.Surjective (N.map (homOfLE m.le_succ).op))
    (h' : ∀ (m : ℕ) (x : N.obj (op (m + 1))), N.map (homOfLE m.le_succ).op x = 0 ↔
      ∃ y : N.obj (op (m + 1)), a ^ m • y = x) : IsNearlyAdic a N := by
  have surj {m n : ℕ} (hmn : m ≤ n) : Function.Surjective (N.map (homOfLE hmn).op) := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun x ↦ ⟨x, congr($(N.map_id _) x)⟩
    | succ n hmn ih =>
      intro x
      obtain ⟨y, rfl⟩ := ih x
      obtain ⟨z, rfl⟩ := h n y
      exact ⟨z, congr($(N.map_comp (homOfLE n.le_succ).op (homOfLE hmn).op) z)⟩
  have ker {m n : ℕ} (hmn : m ≤ n) (x : N.obj (op n)) (hx : N.map (homOfLE hmn).op x = 0) :
      ∃ y : N.obj (op n), a ^ m • y = x := by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨0, (smul_zero _).trans (hx.symm.trans congr($(N.map_id _) x))⟩
    | succ n hmn ih =>
      obtain ⟨y, hy⟩ := ih (N.map (homOfLE n.le_succ).op x)
        ((congr($(N.map_comp (homOfLE n.le_succ).op (homOfLE hmn).op) x)).symm.trans hx)
      obtain ⟨z, rfl⟩ := h n y
      obtain ⟨w, hw⟩ := (h' n (x - a ^ m • z)).1 (by rw [map_sub, map_smul, hy, sub_self])
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact ⟨z + a ^ k • w, by
        rw [smul_add, smul_smul, ← pow_add, hw, add_sub_cancel]⟩
  have zero (m : ℕ) (x : N.obj (op m)) : a ^ m • x = 0 := by
    obtain ⟨x, rfl⟩ := h m x
    rw [← map_smul]
    exact (h' m _).2 ⟨x, rfl⟩
  have gen (m : ℕ) (x : N.obj (op m)) : ∃ y, limit.π N (op m) y = x := by
    obtain ⟨y, hy⟩ := exists_limit_π_mem (N := N) (T := fun n ↦ {y | ∀ f : n ⟶ op m, N.map f y = x})
      (fun n ↦ by
        obtain hmn | hmn := le_or_gt m n.unop
        · exact (surj hmn x).imp fun y hy f ↦ hy
        · exact ⟨0, fun f ↦ (hmn.not_ge (leOfHom f.unop)).elim⟩)
      fun {n n'} i y hy f ↦ (congr($(N.map_comp i f) y)).symm.trans (hy (i ≫ f))
    exact ⟨y, (congr($(N.map_id _) _)).symm.trans (hy (op m) (𝟙 _))⟩
  have rel (m : ℕ) (y : (limit N : ModuleCat O)) (hy : limit.π N (op m) y = 0) :
      ∃ z, a ^ m • z = y := by
    obtain ⟨z, hz⟩ := exists_limit_π_mem (N := N) (T := fun n ↦ {z | a ^ m • z = limit.π N n y})
      (fun n ↦ by
        obtain hmn | hmn := le_total m n.unop
        · exact ker hmn _ ((congr($(limit.w N (homOfLE hmn).op) y)).trans hy)
        · refine ⟨0, (smul_zero _).trans ?_⟩
          exact ((congr($(limit.w N (homOfLE hmn).op) y)).symm.trans
            ((congrArg (N.map _) hy).trans (map_zero _))).symm)
      fun {n n'} i z hz ↦ ((map_smul (N.map i).hom _ _).symm.trans
        (congrArg (N.map i) hz)).trans congr($(limit.w N i) y)
    exact ⟨z, Concrete.limit_ext _ _ _ fun n ↦ (map_smul (limit.π N n).hom _ _).trans (hz n)⟩
  refine ⟨inferInstance, ?_, 0, fun m ↦ ⟨fun x ↦ ⟨zero m x, ?_⟩, fun y hy ↦ ?_⟩⟩
  · choose y hy using gen 1
    have hI (n : ℕ) (x : (limit N : ModuleCat O)) :
        x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule O (limit N : ModuleCat O)) ↔
          ∃ z, a ^ n • z = x := by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      simp only [Submodule.mem_top, true_and]
    have : IsHausdorff (Ideal.span {a}) (limit N : ModuleCat O) := ⟨fun x hx ↦
      Concrete.limit_ext _ _ _ fun n ↦ by
        obtain ⟨z, rfl⟩ := (hI _ _).1 (SModEq.zero.1 (hx n.unop))
        exact (map_smul (limit.π N n).hom _ _).trans ((zero n.unop _).trans (map_zero _).symm)⟩
    have := isAdicComplete_of_finite (Ideal.span {a}) (M := N.obj (op 1) →₀ O)
    refine .of_surjective (Finsupp.linearCombination O y)
      (surjective_of_mkQ_comp_surjective (I := Ideal.span {a}) fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    refine ⟨Finsupp.single (limit.π N (op 1) x) 1, (Submodule.Quotient.eq _).2 ?_⟩
    rw [Finsupp.linearCombination_single, one_smul, ← pow_one (Ideal.span {a}), hI]
    exact rel 1 _ (by rw [map_sub, hy, sub_self])
  · obtain ⟨y, hy⟩ := gen m x
    exact ⟨y, by rw [pow_zero, one_smul, hy]⟩
  · obtain ⟨z, hz⟩ := rel m y hy
    exact ⟨z, by rw [pow_zero, one_smul, hz]⟩

end WebsterWilliamson
