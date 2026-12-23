import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Square roots of lines under scaling

Let the multiplicative group act on a chart of a prestack, up to isomorphism. A generator of a line
on the chart is carried to a power of the parameter times itself. If the parameter is replaced by
its square, this power is a square, so the trivial square root of the line does not change.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_hom_double`: square roots under scaling.
-/

noncomputable section

open CategoryTheory

universe u

namespace LanglandsStatement.SquareRootPoint

open DerivedGeometry LaurentPolynomial

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Roots under scaling.** Let two maps to a point over the Laurent polynomials in `T` be given,
one of them over the constants and the other one over a map that becomes the identity for `T = 1`.
If `T` is replaced by its square, a trivialised line has the same root along both. -/
theorem exists_hom_double {a b : X.obj} [IsDomain (X.p.obj a)] {e : L.module a}
    (he : Submodule.span (X.p.obj a) {e} = ⊤) {i s : a ⟶ b}
    (ε : X.p.obj b ≃ₐ[k] LaurentPolynomial (X.p.obj a)) (hi : ∀ f, ε ((X.p.map i).hom f) = C f)
    (hs : ∀ f, eval₂ (RingHom.id _) 1 (ε ((X.p.map s).hom f)) = f)
    {m : LaurentPolynomial (X.p.obj a) →ₐ[X.p.obj a] LaurentPolynomial (X.p.obj a)}
    (hm : ∀ n, m (T n) = T (n + n)) :
    ∃ (Q : SquareRootPoint L) (i' s' : ofGenerator a e he ⟶ Q)
      (ε' : X.p.obj Q.point ≃ₐ[k] LaurentPolynomial (X.p.obj a)),
      (∀ f, ε' ((X.p.map i'.point).hom f) = C f) ∧
        ∀ f, ε' ((X.p.map s'.point).hom f) = m (ε ((X.p.map s).hom f)) := by
  -- the maps of points over `T ↦ 1` and over `m`
  let v : LaurentPolynomial (X.p.obj a) →ₐ[k] X.p.obj a :=
    { eval₂ (RingHom.id (X.p.obj a)) 1 with
      commutes' := fun c ↦ by
        rw [algebraMap_apply]
        exact eval₂_C _ _ _ }
  have hv (f : X.p.obj a) : v (C f) = f := eval₂_C _ _ _
  obtain ⟨ρ, hρ, hiρ⟩ := X.exists_factor i (𝟙 a) (CommAlgCat.ofHom (v.comp ε.toAlgHom)) <| by
    rw [X.p.map_id]
    ext f
    exact ((congrArg v (hi f)).trans (hv f)).symm
  obtain ⟨δ, hδ, hiδ⟩ := X.exists_factor i i (CommAlgCat.ofHom
    (ε.symm.toAlgHom.comp ((m.restrictScalars k).comp ε.toAlgHom))) <| by
      ext f
      refine ((ε.symm_apply_eq).2 ?_).symm
      exact (congrArg m (hi f)).trans ((m.commutes f).trans (hi f).symm)
  -- the second map, without an automorphism for `T = 1`
  have hκ : X.p.map (s ≫ ρ) = 𝟙 _ := by
    rw [X.p.map_comp, hρ]
    ext f
    exact hs f
  have : IsIso (s ≫ ρ) :=
    have := X.isStronglyCocartesian (s ≫ ρ)
    have : IsIso (X.p.map (s ≫ ρ)) := hκ ▸ inferInstance
    Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map (s ≫ ρ)) (s ≫ ρ)
  let s₂ := inv (s ≫ ρ) ≫ s
  have hs₂ : X.p.map s₂ = X.p.map s := by
    rw [X.p.map_comp, X.p.map_inv, IsIso.inv_comp_eq, hκ, Category.id_comp]
  have hs₂ρ : s₂ ≫ ρ = 𝟙 a := (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)
  have hspan {c : X.obj} (φ : a ⟶ c) : Submodule.span (X.p.obj c) {L.map φ e} = ⊤ := by
    refine top_unique (L.span_range_map φ ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨y, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := y))
    rw [L.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan i ▸ Submodule.mem_top (x := L.map s₂ e))
  have hcu : IsUnit c := by
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1
      (hspan s₂ ▸ Submodule.mem_top (x := L.map i e))
    refine IsUnit.of_mul_eq_one_right c' (smul_left_injective_of_span_eq_top (hspan i) ?_)
    rw [mul_smul, hc, hc', one_smul]
  obtain ⟨n, r, -, hrn⟩ := isUnit_iff_exists_C_mul_T.1 (hcu.map ε)
  have hρc : (X.p.map ρ).hom c = r := by
    rw [hρ]
    refine (congrArg v hrn).trans ((eval₂_C_mul_T _ _ _ _).trans ?_)
    rw [one_zpow, Units.val_one, mul_one, RingHom.id_apply]
  obtain rfl : r = 1 := by
    refine smul_left_injective_of_span_eq_top he ?_
    have h := congrArg (L.map ρ) hc
    rw [L.map_smul, ← L.map_comp, ← L.map_comp, hiρ, hs₂ρ, L.map_id, hρc] at h
    exact h.trans (one_smul _ e).symm
  rw [map_one, one_mul] at hrn
  have hδs (f : X.p.obj a) : ε ((X.p.map (s₂ ≫ δ)).hom f) = m (ε ((X.p.map s).hom f)) := by
    rw [X.p.map_comp, hs₂, hδ]
    exact ε.apply_symm_apply _
  have hLδ : (X.p.map δ).hom c • L.map i e = L.map (s₂ ≫ δ) e := by
    rw [L.map_comp, ← hc, L.map_smul, ← L.map_comp, hiδ]
  let Q : SquareRootPoint L := ofGenerator b (L.map i e) (hspan i)
  let t : X.p.obj b := ε.symm (T n)
  have ht : t * t = (X.p.map δ).hom c := by
    rw [hδ]
    refine (map_mul ε.symm _ _).symm.trans (congrArg ε.symm ?_)
    exact (T_add n n).symm.trans ((hm n).symm.trans (congrArg m hrn.symm))
  obtain ⟨i', hi', -⟩ := exists_hom_ofGenerator (he := he) Q i (1 : X.p.obj b)
    (Ideal.span_singleton_eq_top.2 isUnit_one)
    ((congrArg (· • L.map i e) (mul_one _)).trans (one_smul _ _))
  obtain ⟨s', hs', -⟩ := exists_hom_ofGenerator (he := he) Q (s₂ ≫ δ) t
    (Ideal.span_singleton_eq_top.2 ((isUnit_T n).map ε.symm))
    ((congrArg (· • L.map i e) ht).trans hLδ)
  exact ⟨Q, i', s', ε, fun f ↦ hi' ▸ hi f, fun f ↦ hs' ▸ hδs f⟩

end LanglandsStatement.SquareRootPoint
