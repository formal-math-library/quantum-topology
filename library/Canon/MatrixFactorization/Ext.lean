import Canon.MatrixFactorization.Cohomology

/-!
# Ext groups of graded factorizations

For two factorizations `M`, `N` of one potential, the linear maps `M⁰ ⊕ M¹ → N⁰ ⊕ N¹` form a
`2`-periodic complex `Hom_R(M, N)`: a map that preserves parity goes to its commutator with the
differentials, a map that reverses parity to its anticommutator.  Its cohomology is `Ext(M, N)`.
The cocycles that preserve parity are the homomorphisms `M → N` of the underlying factorizations,
those that reverse parity are the homomorphisms `M → N⟨1⟩`, and the coboundaries are the maps
homotopic to zero; the gradings of `M` and `N` by degree play no role.  Composition of maps
induces a composition of `Ext` classes.

Both parities are treated at once: with `σ` the linear map that is `1` on the basis elements of
parity `0` and `-1` on those of parity `1`, the differential is `f ↦ d f - σ f σ d`.

## Main definitions

* `MatrixFactorization.GradedFactorization.paritySign`: the sign map `σ`.
* `MatrixFactorization.GradedFactorization.homDifferential`: the differential of `Hom_R(M, N)`.
* `MatrixFactorization.GradedFactorization.Ext`: the cohomology `Ext(M, N)` of `Hom_R(M, N)`.
* `MatrixFactorization.GradedFactorization.Ext.comp`: the composition of `Ext` classes.
* `MatrixFactorization.GradedFactorization.Ext.id`: the class of the identity map.
-/

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The parity sign `σ` of a factorization `M`: the linear map that fixes the basis elements of
parity `0` and changes the sign of the basis elements of parity `1`. -/
noncomputable def paritySign (M : GradedFactorization ι n w) :
    M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier :=
  M.basis.constr ℕ fun g => if M.parity g = 0 then M.basis g else -M.basis g

/-- The differential of the `2`-periodic complex `Hom_R(M, N)` of all linear maps between the
modules of two factorizations: `f ↦ d f - σ f σ d`.  On a map `f` that preserves parity this is
`d f - f d`, and on a map that reverses parity it is `d f + f d`. -/
noncomputable def homDifferential (M N : GradedFactorization ι n w) :
    (M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) →ₗ[MvPolynomial ι ℚ]
      (M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) where
  toFun f := N.d ∘ₗ f - N.paritySign ∘ₗ f ∘ₗ M.paritySign ∘ₗ M.d
  map_add' f g := by
    simp only [LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r f := by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub]

/-- The group `Ext(M, N)` of two factorizations of one potential, with its module structure over
the polynomial ring: the cohomology of the `2`-periodic complex `Hom_R(M, N)`, that is, the
cocycles of `homDifferential M N` modulo its coboundaries.  The degrees of the basis elements of
`M` and `N` do not enter. -/
abbrev Ext (M N : GradedFactorization ι n w) : Type :=
  ↥(LinearMap.ker (homDifferential M N)) ⧸
    (LinearMap.range (homDifferential M N)).submoduleOf (LinearMap.ker (homDifferential M N))

/-- The value of the differential of `Hom_R(M, N)` on a linear map. -/
theorem homDifferential_apply (M N : GradedFactorization ι n w)
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) :
    homDifferential M N f = N.d ∘ₗ f - N.paritySign ∘ₗ f ∘ₗ M.paritySign ∘ₗ M.d :=
  rfl

/-- The parity sign fixes a basis element of parity `0` and negates one of parity `1`. -/
theorem paritySign_basis (M : GradedFactorization ι n w) (g : M.Gen) :
    M.paritySign (M.basis g) = if M.parity g = 0 then M.basis g else -M.basis g := by
  unfold paritySign
  rw [Module.Basis.constr_basis]

/-- The parity sign is an involution. -/
@[simp]
theorem paritySign_paritySign (M : GradedFactorization ι n w) (m : M.carrier) :
    M.paritySign (M.paritySign m) = m := by
  have : M.paritySign ∘ₗ M.paritySign = LinearMap.id := by
    refine M.basis.ext fun g => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, paritySign_basis]
    split_ifs with h
    · rw [paritySign_basis, if_pos h]
    · rw [map_neg, paritySign_basis, if_neg h, neg_neg]
  exact LinearMap.congr_fun this m

/-- The parity sign multiplies the coefficient of a basis element by the sign of its parity. -/
theorem repr_paritySign (M : GradedFactorization ι n w) (m : M.carrier) (h : M.Gen) :
    M.basis.repr (M.paritySign m) h = (if M.parity h = 0 then 1 else -1) * M.basis.repr m h := by
  have key : (Finsupp.lapply h : (M.Gen →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) ∘ₗ
      (M.basis.repr : M.carrier →ₗ[MvPolynomial ι ℚ] _) ∘ₗ M.paritySign
      = (if M.parity h = 0 then 1 else -1 : MvPolynomial ι ℚ) •
        ((Finsupp.lapply h : (M.Gen →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) ∘ₗ
          (M.basis.repr : M.carrier →ₗ[MvPolynomial ι ℚ] _)) := by
    refine M.basis.ext fun g => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, paritySign_basis, smul_eq_mul]
    by_cases hgh : g = h
    · subst hgh
      split_ifs <;> simp
    · split_ifs <;> simp [hgh]
  have := LinearMap.congr_fun key m
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    Finsupp.lapply_apply, smul_eq_mul] at this
  exact this

/-- The differential of a factorization reverses parity: it anticommutes with the parity sign. -/
theorem paritySign_d (M : GradedFactorization ι n w) (m : M.carrier) :
    M.paritySign (M.d m) = -M.d (M.paritySign m) := by
  have key : M.paritySign ∘ₗ M.d = -(M.d ∘ₗ M.paritySign) := by
    refine M.basis.ext fun g => ?_
    apply M.basis.repr.injective
    refine Finsupp.ext fun h => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, Finsupp.neg_apply,
      repr_paritySign, paritySign_basis]
    by_cases hp : M.parity h = M.parity g + 1
    · have h2 : ∀ x y : ZMod 2, y = x + 1 → (x = 0 ↔ ¬ y = 0) := by decide
      have := h2 _ _ hp
      by_cases hg : M.parity g = 0
      · rw [if_pos hg, if_neg (this.1 hg)]
        ring
      · rw [if_neg hg, if_pos (not_not.1 (fun hh => hg (this.2 hh)))]
        simp
    · rw [(M.d_graded g h).1 hp]
      split_ifs <;> simp [(M.d_graded g h).1 hp]
  exact LinearMap.congr_fun key m

/-- The differential of `Hom_R` is a derivation for the composition of maps, up to the sign of the
parity of the second map. -/
theorem homDifferential_comp {M N P : GradedFactorization ι n w}
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (g : N.carrier →ₗ[MvPolynomial ι ℚ] P.carrier) :
    homDifferential M P (g ∘ₗ f) = homDifferential N P g ∘ₗ f
      + (P.paritySign ∘ₗ g ∘ₗ N.paritySign) ∘ₗ homDifferential M N f := by
  ext m
  simp only [homDifferential_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    map_sub, paritySign_paritySign]
  abel

/-- The differential of `Hom_R` anticommutes with the conjugation by the parity signs. -/
theorem homDifferential_conj {N P : GradedFactorization ι n w}
    (g : N.carrier →ₗ[MvPolynomial ι ℚ] P.carrier) :
    homDifferential N P (P.paritySign ∘ₗ g ∘ₗ N.paritySign)
      = -(P.paritySign ∘ₗ homDifferential N P g ∘ₗ N.paritySign) := by
  ext m
  simp only [homDifferential_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    map_sub, paritySign_paritySign, paritySign_d, map_neg]
  abel

/-- The composite of a cocycle of `Hom_R(M, N)` with a cocycle of `Hom_R(N, P)`, a cocycle of
`Hom_R(M, P)`. -/
noncomputable def cocycleComp {M N P : GradedFactorization ι n w}
    (f : LinearMap.ker (homDifferential M N)) (g : LinearMap.ker (homDifferential N P)) :
    LinearMap.ker (homDifferential M P) :=
  ⟨g.1 ∘ₗ f.1, by
    rw [LinearMap.mem_ker, homDifferential_comp, LinearMap.mem_ker.1 g.2, LinearMap.mem_ker.1 f.2,
      LinearMap.zero_comp, LinearMap.comp_zero, add_zero]⟩

/-- Composites of cocycles that differ by coboundaries differ by a coboundary. -/
theorem cocycleComp_sound {M N P : GradedFactorization ι n w}
    ⦃f f' : LinearMap.ker (homDifferential M N)⦄
    (hf : (f - f' : LinearMap.ker (homDifferential M N)) ∈
      (LinearMap.range (homDifferential M N)).submoduleOf (LinearMap.ker (homDifferential M N)))
    ⦃g g' : LinearMap.ker (homDifferential N P)⦄
    (hg : (g - g' : LinearMap.ker (homDifferential N P)) ∈
      (LinearMap.range (homDifferential N P)).submoduleOf (LinearMap.ker (homDifferential N P))) :
    (cocycleComp f g - cocycleComp f' g' : LinearMap.ker (homDifferential M P)) ∈
      (LinearMap.range (homDifferential M P)).submoduleOf
        (LinearMap.ker (homDifferential M P)) := by
  obtain ⟨h₁, e₁⟩ := hf
  obtain ⟨h₂, e₂⟩ := hg
  refine ⟨(P.paritySign ∘ₗ g.1 ∘ₗ N.paritySign) ∘ₗ h₁ + h₂ ∘ₗ f'.1, ?_⟩
  have hg0 : homDifferential N P g.1 = 0 := LinearMap.mem_ker.1 g.2
  have hf0 : homDifferential M N f'.1 = 0 := LinearMap.mem_ker.1 f'.2
  have hc : homDifferential N P (P.paritySign ∘ₗ g.1 ∘ₗ N.paritySign) = 0 := by
    rw [homDifferential_conj, hg0]
    simp
  have hpp : P.paritySign ∘ₗ (P.paritySign ∘ₗ g.1 ∘ₗ N.paritySign) ∘ₗ N.paritySign = g.1 := by
    ext m
    simp
  have e₃ : homDifferential M P ((P.paritySign ∘ₗ g.1 ∘ₗ N.paritySign) ∘ₗ h₁)
      = g.1 ∘ₗ homDifferential M N h₁ := by
    rw [homDifferential_comp h₁ (P.paritySign ∘ₗ g.1 ∘ₗ N.paritySign), hc, hpp,
      LinearMap.zero_comp, zero_add]
  have e₄ : homDifferential M P (h₂ ∘ₗ f'.1) = homDifferential N P h₂ ∘ₗ f'.1 := by
    rw [homDifferential_comp f'.1 h₂, hf0, LinearMap.comp_zero, add_zero]
  rw [map_add, e₃, e₄, e₁, e₂]
  show _ = (g.1 ∘ₗ f.1 - g'.1 ∘ₗ f'.1 : M.carrier →ₗ[MvPolynomial ι ℚ] P.carrier)
  simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, LinearMap.comp_sub,
    LinearMap.sub_comp]
  abel

namespace Ext

/-- The class in `Ext(M, N)` of a cocycle of the complex `Hom_R(M, N)`. -/
noncomputable def mk {M N : GradedFactorization ι n w} (f : LinearMap.ker (homDifferential M N)) :
    Ext M N :=
  Submodule.Quotient.mk f

/-- The composition `Ext(M, N) × Ext(N, P) → Ext(M, P)` of `Ext` classes, induced by the
composition of maps; the class of the first map is the first argument. -/
noncomputable def comp {M N P : GradedFactorization ι n w} (a : Ext M N) (b : Ext N P) : Ext M P :=
  Quotient.map₂ cocycleComp (fun _ _ hf _ _ hg => (Submodule.quotientRel_def _).2
    (cocycleComp_sound ((Submodule.quotientRel_def _).1 hf) ((Submodule.quotientRel_def _).1 hg)))
    a b

/-- The class of the identity map in `Ext(M, M)`. -/
noncomputable def id (M : GradedFactorization ι n w) : Ext M M :=
  mk ⟨LinearMap.id, by
    rw [LinearMap.mem_ker]
    ext m
    simp [homDifferential_apply]⟩

/-- The composite of the classes of two cocycles is the class of the composite map. -/
theorem comp_mk {M N P : GradedFactorization ι n w} (f : LinearMap.ker (homDifferential M N))
    (g : LinearMap.ker (homDifferential N P)) : comp (mk f) (mk g) = mk (cocycleComp f g) :=
  rfl

/-- Composition of `Ext` classes commutes with the change of sign in the first argument. -/
theorem neg_comp {M N P : GradedFactorization ι n w} (a : Ext M N) (b : Ext N P) :
    comp (-a) b = -comp a b := by
  induction a using Submodule.Quotient.induction_on with | _ f => ?_
  induction b using Submodule.Quotient.induction_on with | _ g => ?_
  refine congrArg (Submodule.Quotient.mk (p := (LinearMap.range (homDifferential M P)).submoduleOf
    (LinearMap.ker (homDifferential M P)))) (Subtype.ext ?_)
  exact LinearMap.comp_neg _ _

/-- Composition of `Ext` classes commutes with the change of sign in the second argument. -/
theorem comp_neg {M N P : GradedFactorization ι n w} (a : Ext M N) (b : Ext N P) :
    comp a (-b) = -comp a b := by
  induction a using Submodule.Quotient.induction_on with | _ f => ?_
  induction b using Submodule.Quotient.induction_on with | _ g => ?_
  refine congrArg (Submodule.Quotient.mk (p := (LinearMap.range (homDifferential M P)).submoduleOf
    (LinearMap.ker (homDifferential M P)))) (Subtype.ext ?_)
  exact LinearMap.neg_comp _ _

/-- The class of the identity map is a left unit for the composition of `Ext` classes. -/
theorem id_comp {M N : GradedFactorization ι n w} (a : Ext M N) : comp (id M) a = a := by
  induction a using Submodule.Quotient.induction_on with | _ f => ?_
  rfl

/-- The class of the identity map is a right unit for the composition of `Ext` classes. -/
theorem comp_id {M N : GradedFactorization ι n w} (a : Ext M N) : comp a (id N) = a := by
  induction a using Submodule.Quotient.induction_on with | _ f => ?_
  rfl

/-- The composition of `Ext` classes is associative. -/
theorem comp_assoc {M N P Q : GradedFactorization ι n w} (a : Ext M N) (b : Ext N P)
    (c : Ext P Q) : comp (comp a b) c = comp a (comp b c) := by
  induction a using Submodule.Quotient.induction_on with | _ f => ?_
  induction b using Submodule.Quotient.induction_on with | _ g => ?_
  induction c using Submodule.Quotient.induction_on with | _ k => ?_
  rfl

end Ext

end GradedFactorization

end MatrixFactorization
