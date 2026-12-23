import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Instances.ZMod

noncomputable section

open CategoryTheory IsLocalRing WithConv
open scoped Matrix

section Finite

/-- The trivial action of any topological group on `ℤ/3` makes it a finite `ℤ/3[G]`-module. -/
theorem Representation.isFiniteDiscrete_trivial_zmod (G : Type) [Group G] [TopologicalSpace G] :
    (Representation.trivial (ZMod 3) G (ZMod 3)).IsFiniteDiscrete :=
  ⟨inferInstance, fun x y => by by_cases hxy : x = y <;> simp [hxy]⟩

/-- `ℤ` with the trivial action is not a finite `ℤ[G]`-module. -/
theorem Representation.not_isFiniteDiscrete_trivial_int (G : Type) [Group G]
    [TopologicalSpace G] : ¬ (Representation.trivial ℤ G ℤ).IsFiniteDiscrete := fun h => by
  have := h.1
  exact not_finite ℤ

/-- A finite `O[G]`-module, with the discrete topology, is a profinite `O[G]`-module. -/
theorem Representation.IsFiniteDiscrete.isProfinite {O G M : Type*} [CommRing O] [Group G]
    [TopologicalSpace G] [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M]
    {ρ : Representation O G M} (h : ρ.IsFiniteDiscrete) : ρ.IsProfinite := by
  obtain ⟨hfin, hfib⟩ := h
  exact
    { isTopologicalAddGroup :=
        { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }
      compactSpace := inferInstance
      t2Space := inferInstance
      continuous_act := continuous_prod_of_discrete_right.2 fun x =>
        continuous_discrete_rng.2 fun y => hfib x y
      hasBasis := ⟨fun t => by
        rw [nhds_discrete, Filter.mem_pure]
        exact ⟨fun h0 => ⟨⊥, ⟨isOpen_discrete _, fun g x hx => by
            rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩, fun y hy => by
              rw [SetLike.mem_coe, Submodule.mem_bot] at hy; rw [hy]; exact h0⟩,
          fun ⟨U, _, hU⟩ => hU U.zero_mem⟩⟩ }

/-- The discrete group `ℤ` with the trivial action is not a profinite `ℤ[G]`-module. -/
theorem Representation.not_isProfinite_trivial_int (G : Type) [Group G] [TopologicalSpace G] :
    ¬ (Representation.trivial ℤ G ℤ).IsProfinite := fun h => by
  have := h.compactSpace
  have : Finite ℤ := finite_of_compact_of_discrete
  exact not_finite ℤ

end Finite

section D0

/-- Every object of `D_0` is compact and Hausdorff. -/
theorem ProfiniteOGRep.compactSpace_t2Space {O G : Type} [CommRing O] [TopologicalSpace O] [Group G]
    [TopologicalSpace G] (X : ProfiniteOGRep.{0} O G) : CompactSpace X.obj ∧ T2Space X.obj :=
  ⟨X.property.compactSpace, X.property.t2Space⟩

/-- A discrete topological representation which is a finite `O[G]`-module is an object of `D_0`. -/
theorem ProfiniteOGRep.exists_obj_eq_of_isFiniteDiscrete {O G : Type} [CommRing O]
    [TopologicalSpace O] [Group G] [TopologicalSpace G] (X : TopRep.{0} O G) [DiscreteTopology X]
    (h : X.ρ.toRepresentation.IsFiniteDiscrete) : ∃ Y : ProfiniteOGRep.{0} O G, Y.obj = X :=
  ⟨⟨X, h.isProfinite⟩, rfl⟩

end D0

section Good

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `Alg_{ℤ_ℓ}(A, ℚ̄_ℓ)` is finite for a finite `ℤ_ℓ`-algebra `A`: a point is determined by the
images of finitely many module generators, each a root of a monic polynomial. -/
theorem finite_algHom_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A]
    [Algebra ℤ_[ℓ] A] [Module.Finite ℤ_[ℓ] A] : Finite (A →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := A)
  have hint : ∀ a : A, ∃ q : Polynomial ℤ_[ℓ], q.Monic ∧
      Polynomial.eval₂ (algebraMap ℤ_[ℓ] A) a q = 0 := fun a =>
    Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) a
  choose p hmon hp using hint
  let F : (A →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) → ∀ a : s,
      {x // x ∈ ((p a).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).roots.toFinset} :=
    fun φ a => ⟨φ a, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((hmon a).map _).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
        Polynomial.aeval_def, hp a, map_zero]⟩
  refine Finite.of_injective F fun φ ψ h => AlgHom.ext_of_adjoin_eq_top (s := (s : Set A)) ?_
    fun a ha => congrArg Subtype.val (congrFun h ⟨a, ha⟩)
  exact eq_top_iff.2 fun x _ => Algebra.span_le_adjoin ℤ_[ℓ] _ (by rw [hs]; exact Submodule.mem_top)

/-- The zero module (any subsingleton) is good: each quotient is `F(ℚ̄_ℓ)` for `F = Spec ℤ_ℓ`. -/
theorem Representation.isGood_of_subsingleton {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O M] [TopologicalSpace M] [Subsingleton M]
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M) : ρ.IsGood := by
  intro U _ _
  have : Subsingleton (Multiplicative (M ⧸ U)) := (Submodule.Quotient.mk_surjective U).subsingleton
  have : Subsingleton (ℤ_[ℓ] →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :=
    ⟨fun f g => AlgHom.ext fun x => (f.commutes x).trans (g.commutes x).symm⟩
  have : Subsingleton (WithConv (ℤ_[ℓ] →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)) :=
    ⟨fun a b => WithConv.ofConv_injective (Subsingleton.elim _ _)⟩
  exact ⟨ℤ_[ℓ], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ },
    fun _ _ => Subsingleton.elim _ _⟩

/-- A module that is good for the discrete topology is finite (`M ≅ F(ℚ̄_ℓ)` for `U = 0`). -/
theorem Representation.finite_of_isGood_discrete {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O M] (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)
    (h : letI : TopologicalSpace M := ⊥; ρ.IsGood) : Finite M := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  obtain ⟨A, _, _, _, _, _, e, -⟩ := h (⊥ : Submodule O M) (isOpen_discrete _) fun σ x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  have := finite_algHom_padicAlgCl ℓ A
  have : Finite (WithConv (A →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)) :=
    Finite.of_injective _ WithConv.ofConv_injective
  have : Finite (M ⧸ (⊥ : Submodule O M)) := Finite.of_equiv _ e.symm.toEquiv
  exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot (⊥ : Submodule O M) rfl).toEquiv

/-- The discrete group `ℤ` with trivial `G_ℓ`-action is not good. -/
theorem Representation.not_isGood_trivial_int :
    ¬ (letI : TopologicalSpace ℤ := ⊥
      (Representation.trivial ℤ Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ℤ).IsGood) := fun h => by
  have := Representation.finite_of_isGood_discrete
    (Representation.trivial ℤ Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ℤ) h
  exact not_finite ℤ

end Good

section Ordinary

variable {ℓ : ℕ} [Fact ℓ.Prime] {O M : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] [AddCommGroup M]
  [Module O M] [TopologicalSpace M]

/-- A module on which `I_ℓ` acts trivially (an unramified one) is ordinary, with `M^{(-1)} = 0`. -/
theorem Representation.isOrdinary_of_inertia_trivial [T1Space M]
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)
    (h : ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x, ρ σ x = x) : ρ.IsOrdinary :=
  ⟨⊥, by rw [Submodule.bot_coe]; exact isClosed_singleton, fun σ x hx => by simp_all,
    fun σ _ x hx => by simp_all, fun σ hσ x => by simp [h σ hσ x]⟩

/-- A module on which `I_ℓ` acts by the cyclotomic character is ordinary, with `M^{(0)} = 0`. -/
theorem Representation.isOrdinary_of_inertia_cyclotomic
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)
    (h : ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x,
      ρ σ x = algebraMap ℤ_[ℓ] O (cyclotomicCharacter (PadicAlgCl ℓ) ℓ σ.toRingEquiv) • x) :
    ρ.IsOrdinary :=
  ⟨⊤, by rw [Submodule.top_coe]; exact isClosed_univ, fun _ _ _ => Submodule.mem_top,
    fun σ hσ x _ => h σ hσ x, fun _ _ _ => Submodule.mem_top⟩

/-- On an ordinary module, `(σ - χ(σ))(τ - 1) = 0` for `σ, τ ∈ I_ℓ`. -/
theorem Representation.IsOrdinary.inertia_relation
    {ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M} (h : ρ.IsOrdinary)
    {σ τ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])} (hσ : σ ∈ PadicAlgCl.inertia ℓ)
    (hτ : τ ∈ PadicAlgCl.inertia ℓ) (x : M) :
    ρ σ (ρ τ x - x) =
      algebraMap ℤ_[ℓ] O (cyclotomicCharacter (PadicAlgCl ℓ) ℓ σ.toRingEquiv) • (ρ τ x - x) := by
  obtain ⟨N, -, -, hN, hq⟩ := h
  exact hN σ hσ _ (hq τ hτ x)

/-- An unramified module is semi-stable. -/
theorem Representation.isSemistable_of_inertia_trivial [T1Space M]
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)
    (h : ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x, ρ σ x = x) : ρ.IsSemistable :=
  Or.inr (ρ.isOrdinary_of_inertia_trivial h)

/-- A good module is semi-stable. -/
theorem Representation.IsGood.isSemistable {ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M}
    (h : ρ.IsGood) : ρ.IsSemistable :=
  Or.inl h

end Ordinary

section MatrixRep

/-- `ρ(g)` sends the `j`-th basis vector of `M_ρ = R^n` to the `j`-th column of `ρ(g)`. -/
theorem Matrix.GeneralLinearGroup.toRepresentation_single (O : Type*) {R G n : Type*} [CommRing O]
    [CommRing R] [Algebra O R] [Monoid G] [Fintype n] [DecidableEq n] (ρ : G →* GL n R) (g : G)
    (j : n) : toRepresentation O ρ g (Pi.single j 1) = fun i => (ρ g : Matrix n n R) i j :=
  Matrix.mulVec_single_one _ j

/-- The trivial `ρ` gives the trivial module `R^n`. -/
theorem Matrix.GeneralLinearGroup.toRepresentation_one (O : Type*) {R G n : Type*} [CommRing O]
    [CommRing R] [Algebra O R] [Monoid G] [Fintype n] [DecidableEq n] :
    toRepresentation O (1 : G →* GL n R) = Representation.trivial O G (n → R) :=
  MonoidHom.ext fun g => LinearMap.ext fun v => by simp [toRepresentation]

variable {ℓ : ℕ} [Fact ℓ.Prime] {O R : Type*} [CommRing O] [CommRing R] [IsLocalRing R]
  [Algebra O R] [Algebra ℤ_[ℓ] O]

/-- `ρ` is semistable iff it is good or ordinary. -/
theorem PadicAlgCl.isSemistableRep_iff (ψ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* Oˣ)
    (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R) :
    IsSemistableRep ψ ρ ↔ IsGoodRep ψ ρ ∨ IsOrdinaryRep ψ ρ := by
  unfold IsSemistableRep IsGoodRep IsOrdinaryRep Representation.IsSemistable
  exact and_or_left

/-- For ordinary `ρ`, `(ρ(σ) - χ(σ))(ρ(τ) - 1) = 0` on `R²` for `σ, τ ∈ I_ℓ`. -/
theorem PadicAlgCl.IsOrdinaryRep.inertia_relation {ψ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* Oˣ}
    {ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R} (h : IsOrdinaryRep ψ ρ)
    {σ τ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])} (hσ : σ ∈ inertia ℓ) (hτ : τ ∈ inertia ℓ)
    (v : Fin 2 → R) :
    (ρ σ : Matrix (Fin 2) (Fin 2) R) *ᵥ ((ρ τ : Matrix (Fin 2) (Fin 2) R) *ᵥ v - v) =
      algebraMap ℤ_[ℓ] O (cyclotomicCharacter (PadicAlgCl ℓ) ℓ σ.toRingEquiv) •
        ((ρ τ : Matrix (Fin 2) (Fin 2) R) *ᵥ v - v) := by
  let _ : TopologicalSpace R := (maximalIdeal R).adicTopology
  exact h.2.inertia_relation hσ hτ v

/-- A good `ρ` is semistable. -/
theorem PadicAlgCl.IsGoodRep.isSemistableRep {ψ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* Oˣ}
    {ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R} (h : IsGoodRep ψ ρ) : IsSemistableRep ψ ρ :=
  (isSemistableRep_iff ψ ρ).2 (Or.inl h)

end MatrixRep

section MatrixRepPadic

/-- The `𝔪`-adic topology of a field (`𝔪 = 0`) is discrete. -/
theorem FiniteFlatSanity.discreteTopology_adicTopology_maximalIdeal (K : Type*) [Field K] :
    letI : TopologicalSpace K := (maximalIdeal K).adicTopology; DiscreteTopology K := by
  let _ : TopologicalSpace K := (maximalIdeal K).adicTopology
  have h0 : ({0} : Set K) ∈ nhds (0 : K) := by
    simpa [maximalIdeal_eq_bot] using
      ((maximalIdeal K).hasBasis_nhds_zero_adic).mem_of_mem (i := 1) trivial
  exact discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.2 fun x hx => by
    rwa [Set.mem_singleton_iff.1 hx])

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The trivial `ρ : G_ℓ → GL_2(ℚ_ℓ)`, `R = O = ℚ_ℓ`, `ψ = 1`, is ordinary: the `𝔪`-adic
topology is discrete, so `N = 0` is closed, and `I_ℓ` acts trivially. -/
theorem PadicAlgCl.isOrdinaryRep_one_padic :
    IsOrdinaryRep (ℓ := ℓ) (O := ℚ_[ℓ]) (R := ℚ_[ℓ]) 1 1 := by
  refine ⟨fun σ _ => by simp, ?_⟩
  let _ : TopologicalSpace ℚ_[ℓ] := (maximalIdeal ℚ_[ℓ]).adicTopology
  have := FiniteFlatSanity.discreteTopology_adicTopology_maximalIdeal ℚ_[ℓ]
  rw [Matrix.GeneralLinearGroup.toRepresentation_one]
  exact Representation.isOrdinary_of_inertia_trivial _ fun _ _ _ => rfl

/-- The trivial `ρ : G_ℓ → GL_2(ℚ_ℓ)`, `R = O = ℚ_ℓ`, `ψ = 1`, is semistable. -/
theorem PadicAlgCl.isSemistableRep_one_padic :
    IsSemistableRep (ℓ := ℓ) (O := ℚ_[ℓ]) (R := ℚ_[ℓ]) 1 1 :=
  (isSemistableRep_iff 1 1).2 (Or.inr (isOrdinaryRep_one_padic ℓ))

/-- The trivial `ρ : G_ℓ → GL_2(ℚ_ℓ)`, `R = O = ℚ_ℓ`, `ψ = 1`, is not good: with the `𝔪`-adic
topology `M_ρ = ℚ_ℓ²` is discrete and infinite. -/
theorem PadicAlgCl.not_isGoodRep_one_padic :
    ¬ IsGoodRep (ℓ := ℓ) (O := ℚ_[ℓ]) (R := ℚ_[ℓ]) 1 1 := by
  rintro ⟨-, h⟩
  let _ : TopologicalSpace ℚ_[ℓ] := (maximalIdeal ℚ_[ℓ]).adicTopology
  have := FiniteFlatSanity.discreteTopology_adicTopology_maximalIdeal ℚ_[ℓ]
  have key : ∀ (t : TopologicalSpace (Fin 2 → ℚ_[ℓ]))
      (ρ : Representation ℚ_[ℓ] Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (Fin 2 → ℚ_[ℓ])), t = ⊥ →
      (letI := t; ρ.IsGood) → Finite (Fin 2 → ℚ_[ℓ]) := by
    rintro t ρ rfl h
    exact Representation.finite_of_isGood_discrete ρ h
  have := key _ _ DiscreteTopology.eq_bot h
  have : Infinite ℚ_[ℓ] := Infinite.of_injective _ (Nat.cast_injective (R := ℚ_[ℓ]))
  exact not_finite (Fin 2 → ℚ_[ℓ])

end MatrixRepPadic

section Reduction

variable {O R G n : Type*} [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R]
  [Algebra O R] [IsLocalHom (algebraMap O R)] [Monoid G] [Fintype n] [DecidableEq n]

/-- The entries of `ρ̄(g)`, read in `k_R` through `k ≅ k_R`, are the residues of those of `ρ(g)`. -/
theorem Matrix.GeneralLinearGroup.residueField_map_reduction
    (h : Function.Bijective (ResidueField.map (algebraMap O R))) (ρ : G →* GL n R) (g : G)
    (i j : n) :
    ResidueField.map (algebraMap O R) ((reduction h ρ g : Matrix n n (ResidueField O)) i j) =
      residue R ((ρ g : Matrix n n R) i j) :=
  (RingEquiv.ofBijective _ h).apply_symm_apply _

/-- For `R = O`, the entries of `ρ̄(g)` are the residues of those of `ρ(g)`. -/
theorem Matrix.GeneralLinearGroup.reduction_self
    (h : Function.Bijective (ResidueField.map (algebraMap O O))) (ρ : G →* GL n O) (g : G)
    (i j : n) : (reduction h ρ g : Matrix n n (ResidueField O)) i j =
      residue O ((ρ g : Matrix n n O) i j) :=
  h.1 ((residueField_map_reduction h ρ g i j).trans
    (by rw [ResidueField.map_residue]; simp))

end Reduction

section Categories

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `FF_O` is nonempty: it contains the zero module. -/
theorem PadicAlgCl.nonempty_goodFiniteRep (O : Type) [CommRing O] :
    Nonempty (PadicAlgCl.GoodFiniteRep.{0} ℓ O) :=
  ⟨⟨Rep.of (Representation.trivial O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) PUnit),
    ⟨inferInstance, fun x y => by simp [Subsingleton.elim x y]⟩,
    Representation.isGood_of_subsingleton _⟩⟩

/-- Every object of `FF_O` is finite, already by goodness for the discrete topology. -/
theorem PadicAlgCl.GoodFiniteRep.finite {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O]
    (X : PadicAlgCl.GoodFiniteRep.{0} ℓ O) : Finite X.obj :=
  Representation.finite_of_isGood_discrete X.obj.ρ X.property.2

/-- `GF_O` is nonempty: `Spec ℤ_ℓ` with every `a ∈ O` acting as the identity. -/
theorem FiniteFlatGroupSchemeWithAction.nonempty (O : Type) [CommRing O] :
    Nonempty (FiniteFlatGroupSchemeWithAction ℓ O) :=
  have : Subsingleton (ℤ_[ℓ] →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) :=
    ⟨fun f g => AlgHom.ext fun x => (f.commutes x).trans (g.commutes x).symm⟩
  ⟨{ carrier := ℤ_[ℓ]
     act := fun _ => BialgHom.id ℤ_[ℓ] ℤ_[ℓ]
     act_one := rfl
     act_mul := fun _ _ => (BialgHom.comp_id _).symm
     act_add := fun _ _ => WithConv.ofConv_injective (Subsingleton.elim _ _) }⟩

/-- In `GF_O`, `0 ∈ O` acts as the zero endomorphism `e ∘ ε` (the unit of convolution). -/
theorem FiniteFlatGroupSchemeWithAction.act_zero {ℓ : ℕ} [Fact ℓ.Prime] {O : Type*} [CommRing O]
    (F : FiniteFlatGroupSchemeWithAction ℓ O) : toConv (F.act 0).toAlgHom = 1 := by
  have h := F.act_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end Categories

section Models

namespace FiniteFlatSanity

variable (p : ℕ) [Fact p.Prime]

/-- The closed ball of radius `r ≥ 0` about `0` in `ℤ_p`, an ideal (ultrametric, `‖a‖ ≤ 1`). -/
def closedBallIdeal (r : ℝ) (hr : 0 ≤ r) : Submodule ℤ_[p] ℤ_[p] where
  carrier := Metric.closedBall 0 r
  zero_mem' := Metric.mem_closedBall_self hr
  add_mem' {x y} hx hy := by
    rw [Metric.mem_closedBall, dist_zero_right] at *
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  smul_mem' a x hx := by
    rw [Metric.mem_closedBall, dist_zero_right] at *
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x) a.norm_le_one).trans hx

/-- `[a] : ℤ/p → ℤ/p`, multiplication by the reduction of `a ∈ ℤ_p`. -/
def mulReduction (a : ℤ_[p]) : ZMod p →+ ZMod p :=
  AddMonoidHom.mulLeft (PadicInt.toZMod a)

end FiniteFlatSanity

open FiniteFlatSanity

/-- `ℤ_ℓ`, `ℓ = 3`, with the trivial action of `G_ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, is a profinite
`ℤ_ℓ[G_ℓ]`-module: compact Hausdorff, and the open ideals (closed balls) are a basis at `0`. -/
theorem Representation.isProfinite_trivial_padicInt :
    (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℤ_[3]).IsProfinite where
  isTopologicalAddGroup := inferInstance
  compactSpace := inferInstance
  t2Space := inferInstance
  continuous_act := by simpa using continuous_snd
  hasBasis := ⟨fun t => by
    constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
      refine ⟨closedBallIdeal 3 (ε / 2) (by positivity), ⟨?_, fun g x hx => by simpa using hx⟩,
        fun x hx => hball ?_⟩
      · exact IsUltrametricDist.isOpen_closedBall _ (by positivity)
      · exact Metric.closedBall_subset_ball (by linarith) hx
    · rintro ⟨U, ⟨hU, -⟩, hUt⟩
      exact Filter.mem_of_superset (hU.mem_nhds U.zero_mem) hUt⟩

/-- This profinite module is not a finite one: `ℤ_3` is infinite. -/
theorem Representation.not_isFiniteDiscrete_trivial_padicInt :
    ¬ (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℤ_[3]).IsFiniteDiscrete :=
  fun h => by
    have := h.1
    have : Infinite ℤ_[3] := Infinite.of_injective _ (Nat.cast_injective (R := ℤ_[3]))
    exact not_finite ℤ_[3]

/-- `μ_ℓ / ℤ_ℓ` with its `ℤ_ℓ`-action `[a]^* X = X^a`: the representing Hopf algebra is the group
algebra `ℤ_ℓ[ℤ/ℓ] = ℤ_ℓ[X]/(X^ℓ - 1)` (comultiplication `X ↦ X ⊗ X`), and `[a]^*` is induced by
multiplication by `a mod ℓ` on `ℤ/ℓ`. -/
def FiniteFlatGroupSchemeWithAction.muEll (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteFlatGroupSchemeWithAction ℓ ℤ_[ℓ] where
  carrier := AddMonoidAlgebra ℤ_[ℓ] (ZMod ℓ)
  act a := AddMonoidAlgebra.mapDomainBialgHom ℤ_[ℓ] (mulReduction ℓ a)
  act_one := by
    have : mulReduction ℓ 1 = AddMonoidHom.id _ := by ext x; simp [mulReduction]
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]
  act_mul a b := by
    have : mulReduction ℓ (a * b) = (mulReduction ℓ b).comp (mulReduction ℓ a) := by
      ext x; simp [mulReduction, mul_comm, mul_left_comm]
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_comp]
  act_add a b := by
    refine ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))
    simp [mulReduction, AddMonoidAlgebra.single_mul_single, add_mul]

/-- `μ_3 / ℤ_3`, `A(μ_3) = ℤ_3[ℤ/3]`, with `a ∈ ℤ_3` acting by `[a]^* X = X^a`: an object of
`GF_O` for `ℓ = 3`, `O = ℤ_3`. -/
def FiniteFlatGroupSchemeWithAction.muThree : FiniteFlatGroupSchemeWithAction 3 ℤ_[3] :=
  FiniteFlatGroupSchemeWithAction.muEll 3

/-- The endomorphism `[a] : μ_ℓ → μ_ℓ` of `GF_O`, `O = ℤ_ℓ`: its comorphism is `[a]^*`, which
commutes with every `[b]^*` because `O` is commutative. -/
def FiniteFlatGroupSchemeWithAction.muEllEndo (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ]) :
    FiniteFlatGroupSchemeWithAction.Hom (muEll ℓ) (muEll ℓ) where
  toBialgHom := (muEll ℓ).act a
  comp_act b := by rw [← (muEll ℓ).act_mul, ← (muEll ℓ).act_mul, mul_comm]

/-- The inversion `[-1] : μ_3 → μ_3`, `x ↦ x⁻¹ = x²`, a morphism of `GF_O` (`ℓ = 3`, `O = ℤ_3`);
its comorphism `ℤ_3[ℤ/3] → ℤ_3[ℤ/3]` sends `X ↦ X^{-1} = X²`. -/
def FiniteFlatGroupSchemeWithAction.muThreeInv :
    FiniteFlatGroupSchemeWithAction.Hom muThree muThree :=
  FiniteFlatGroupSchemeWithAction.muEllEndo 3 (-1)

/-- The inversion of `μ_3` is not the identity morphism: it sends `X` to `X² ≠ X`. -/
theorem FiniteFlatGroupSchemeWithAction.muThreeInv_ne_id :
    (muThreeInv : muThree ⟶ muThree) ≠ 𝟙 muThree := fun h => by
  have h1 := congrArg (fun f : muThree ⟶ muThree =>
    f.toBialgHom (AddMonoidAlgebra.single (1 : ZMod 3) (1 : ℤ_[3]))) h
  simp only [muThreeInv, muEllEndo, muThree, muEll, mulReduction] at h1
  change AddMonoidAlgebra.mapDomainBialgHom ℤ_[3] _ _ = _ at h1
  rw [AddMonoidAlgebra.mapDomainBialgHom_single] at h1
  change _ = AddMonoidAlgebra.single (1 : ZMod 3) (1 : ℤ_[3]) at h1
  have h2 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ_[3]))).1 h1
  revert h2
  simp only [AddMonoidHom.coe_mulLeft, map_neg, map_one, mul_one]
  decide

end Models

