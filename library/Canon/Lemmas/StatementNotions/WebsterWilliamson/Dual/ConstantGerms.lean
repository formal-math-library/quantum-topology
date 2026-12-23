import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LocalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Germs
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant

/-!
# The germs of locally constant functions

The stalks of the sheaf of the locally constant functions on the zeros of `Z` are, at the points of
these zeros, the modules in which the functions have values.

## Main definitions and results

* `WebsterWilliamson.constantGerms θ Z P`: the germs of the constant functions.
* `WebsterWilliamson.isIso_constantGerms`: at the zeros of `Z` they are the stalks.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) (Z : Set (SemiInvariant S)) (P : GeometricPoint S F)

/-- The germs of the constant functions on the zeros of `Z`. -/
def constantGerms :
    M ⟶ levelSystem (locallyConstantSheaf F M θ Z) ⋙ P.toPoint.sheafFiber where
  app i := ModuleCat.ofHom (LocallyConstant.constₗ R) ≫
    germ (levelSheaf (locallyConstantSheaf F M θ Z) i.unop) (𝟙 P)
  naturality i j f := by
    have h := (germTrans (𝟙 P)).naturality ((levelSystem (locallyConstantSheaf F M θ Z)).map f)
    refine Eq.trans ?_ ((congrArg (ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ ·) h).trans
      (Category.assoc ..).symm)
    refine (Category.assoc ..).symm.trans (Eq.trans ?_ (Category.assoc ..))
    refine congrArg (· ≫ _) ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ LocallyConstant.ext fun T ↦ ?_)
    exact congr($(valueMap_chartMap (θ := θ) (𝟙 P.scheme) f.unop.le) v).symm

variable {P}

variable {θ Z} in
/-- A germ of the locally constant functions is zero if and only if the value at the point is. -/
theorem germ_locallyConstantSheaf_eq_zero_iff {Q : GeometricPoint S F} (a : Q ⟶ P) {i : ℕ}
    (s : LocallyConstant ((Q.scheme.toChart i).locus Z) (M.obj (op i))) :
    germ (levelSheaf (locallyConstantSheaf F M θ Z) i) a s = 0 ↔
      ∀ h : Q.prime ∈ (Q.scheme.toChart i).locus Z, s ⟨Q.prime, h⟩ = 0 :=
  (germ_eq_zero_iff (levelSheaf (locallyConstantSheaf F M θ Z) i) a s).trans
    ((vanishesAt_levelSheaf_iff (M := locallyConstantSheaf F M θ Z) s Q.prime).trans
      (exists_map_eq_zero_iff M θ Z (p := Q.scheme.toChart i) s Q.prime))

/-- The germ of a locally constant function is that of the constant function with the same value. -/
theorem germ_locallyConstantSheaf {Q : GeometricPoint S F} (a : Q ⟶ P) (i : ℕ)
    (hQ : Q.prime ∈ (Q.scheme.toChart i).locus Z)
    (s : LocallyConstant ((Q.scheme.toChart i).locus Z) (M.obj (op i))) :
    germ (levelSheaf (locallyConstantSheaf F M θ Z) i) a s =
      (constantGerms θ Z P).app (op i) (s ⟨Q.prime, hQ⟩) := by
  let W := levelSheaf (locallyConstantSheaf F M θ Z) i
  let v := s ⟨Q.prime, hQ⟩
  let c : LocallyConstant ((P.scheme.toChart i).locus Z) (M.obj (op i)) := .const _ v
  let c' : LocallyConstant ((Q.scheme.toChart i).locus Z) (M.obj (op i)) := .const _ v
  have h₁ : W.obj.map a.1.op c = c' := LocallyConstant.ext fun T ↦
    (congr($(valueMap_chartMap (θ := θ) a.1 (le_refl i)) _)).trans congr($(M.map_id _) _)
  have h₂ : germ W (a ≫ 𝟙 P) (W.obj.map a.1.op c) = germ W (𝟙 P) c := germ_map W a (𝟙 P) c
  rw [h₁, Category.comp_id] at h₂
  refine Eq.trans (sub_eq_zero.1 ?_) h₂
  refine (map_sub (germ W a).hom s c').symm.trans
    ((germ_locallyConstantSheaf_eq_zero_iff a (s - c')).2 fun h ↦ sub_self _)

/-- A neighbourhood of a geometric point is a zero of `Z` if and only if the point is. -/
theorem prime_mem_locus {P Q : GeometricPoint S F} (a : Q ⟶ P) {i : ℕ} :
    Q.prime ∈ (Q.scheme.toChart i).locus Z ↔ P.prime ∈ (P.scheme.toChart i).locus Z := by
  have h := Chart.comap_mem_locus Z (f := chartMap a.1 (le_refl i)) (P := Q.prime)
  exact h.symm.trans (iff_of_eq (congrArg (· ∈ (P.scheme.toChart i).locus Z)
    (GeometricPoint.comap_prime a)))

variable {Z} in
/-- At the zeros of `Z` the stalks of the sheaf of the locally constant functions are the values. -/
theorem isIso_constantGerms (hP : P.prime ∈ (P.scheme.toChart 0).locus Z) :
    IsIso (constantGerms θ Z P) := by
  have (i : ℕᵒᵖ) : IsIso ((constantGerms θ Z P).app i) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦
      (germ_locallyConstantSheaf_eq_zero_iff (θ := θ) (𝟙 P) (.const _ v)).1 hv hP, fun x ↦ by
        obtain ⟨Q, a, s, rfl⟩ := exists_germ_eq x
        exact ⟨_, (germ_locallyConstantSheaf θ Z a i.unop ((prime_mem_locus Z a).2 hP) s).symm⟩⟩
  exact NatIso.isIso_of_isIso_app _

end WebsterWilliamson
