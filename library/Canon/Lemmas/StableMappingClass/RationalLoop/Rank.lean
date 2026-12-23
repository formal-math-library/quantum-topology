import Canon.Lemmas.StableMappingClass.RationalLoop.ClassifyingMap

/-!
# The rational homology of a monoid with small spheres

A homotopy monoid with one component whose spheres are rationally those of the models of even
degree has at most as much rational homology in degree `d` as there are monomials of weight `d`
in variables of weights `2, 4, 6, …`.

## Main results

* `StableMappingClass.RationalLoop.HasSmallSpheres.rank_homol_le`: the bound.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X : SSet.{0}} [SSet.KanComplex X] {A : HMonoid X}

omit [SSet.KanComplex X] in
/-- Every pair of points of a connected space is homotopic to the constant pair at the unit. -/
theorem homotopic_unit_boundary_one (hA : HasSmallSpheres A) (b : (∂Δ[1] : SSet.{0}) ⟶ X) :
    Homotopic (A.unit _) b := by
  let pt : Fin 2 → (∂Δ[1] : SSet.{0}) _⦋0⦌ := fun i =>
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, (SSet.mem_boundary_iff_notMem_range _).2 ⟨i + 1,
      fun ⟨_, hx⟩ => (show ∀ i : Fin 2, i ≠ i + 1 by decide) i hx⟩⟩
  let ed := fun i => (hA.edge (b.app _ (pt i))).some
  have hconst : ∀ {m : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{0}).obj m) (a : Fin (m.unop.len + 1)),
      (SSet.stdSimplex.objEquiv x.1).toOrderHom a =
        (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
    intro m x a
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 x.2
    exact (show ∀ u v j : Fin 2, u ≠ j → v ≠ j → u = v by decide) _ _ j
      (fun h => hj ⟨a, h⟩) (fun h => hj ⟨0, h⟩)
  let H : (∂Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ X :=
    { app := fun m => ↾fun p =>
        (SSet.yonedaEquiv.symm (ed ((SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0)).edge).app m p.2
      naturality := fun m m' θ => by
        ext ⟨x, t⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply (SSet.yonedaEquiv.symm
          (ed ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0)).edge : Δ[1] ⟶ X) θ t)
        refine congrArg (fun i : Fin 2 => (SSet.yonedaEquiv.symm (ed i).edge : Δ[1] ⟶ X).app m'
          ((Δ[1] : SSet.{0}).map θ t)) ?_
        exact hconst x _ }
  refine Homotopic.of_map H ?_ ?_
  · refine NatTrans.ext (funext fun m => ?_)
    ext x
    have e := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ X => f.app m
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)))
      (show SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm
        (ed ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0)).edge = SSet.const A.one from
          SSet.yonedaEquiv.injective (by
            rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
              (ed ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0)).src_eq, SSet.yonedaEquiv_const]))
    refine Eq.trans ?_ e
    refine congrArg ((SSet.yonedaEquiv.symm _).app m) (SSet.stdSimplex.objEquiv.injective ?_)
    ext a
    rfl
  · refine NatTrans.ext (funext fun m => ?_)
    ext x
    let i := (SSet.stdSimplex.objEquiv x.1).toOrderHom 0
    have hx : x = (∂Δ[1] : SSet.{0}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (pt i) := by
      refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
      ext a
      exact congrArg Fin.val (hconst x a)
    have e := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ X => f.app m
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)))
      (show SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (ed i).edge =
        SSet.const (b.app _ (pt i)) from SSet.yonedaEquiv.injective (by
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, (ed i).tgt_eq,
            SSet.yonedaEquiv_const]))
    refine Eq.trans ?_ (e.trans ((NatTrans.naturality_apply b _ (pt i)).symm.trans
      (congrArg (b.app m) hx.symm)))
    refine congrArg ((SSet.yonedaEquiv.symm _).app m) (SSet.stdSimplex.objEquiv.injective ?_)
    ext a
    rfl

/-- A map of models is a rational equivalence in a range. -/
theorem IsModelMap.isRationalEquiv (hA : HasSmallSpheres A) {N : ℕ} {V : SMod}
    {φ : X ⟶ underlying V} (h : IsModelMap A N φ) : IsRationalEquiv (2 * N + 2) A φ where
  mul_comp := h.mul_comp
  one_comp := h.one_comp
  null n hn b hb := by
    match n with
    | 0 =>
      refine ⟨1, one_pos, A.unit _, ?_⟩
      ext
    | 1 =>
      obtain ⟨c, hc, -⟩ := exists_extension_homotopic (∂Δ[1]).ι (A.unit _)
        (a := b ≫ A.power 1) (((homotopic_unit_boundary_one hA b).trans
          ((Homotopic.of_eq (Category.comp_id b).symm).trans
            ((A.prod_unit (𝟙 X)).symm.comp_left b))))
      exact ⟨1, one_pos, c, hc⟩
    | n + 2 =>
      refine hA.null n b ?_
      obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd n
      · obtain rfl : n = 2 * m := by omega
        exact hA.odd m b
      · subst hm
        exact h.detect m (by omega) b hb
  realise := h.realise

/-- **The rational bound**: a monoid with small spheres has in degree `d` at most as much rational
homology as there are monomials of weight `d` in variables of weights `2, 4, 6, …`. -/
theorem HasSmallSpheres.rank_homol_le (h : HasSmallSpheres A) (d : ℕ) :
    Module.rank ℚ (homol (freeS.obj X) d) ≤ (monomialCount d : Cardinal) := by
  obtain ⟨B, hB, h1⟩ := HMonoid.exists_strictUnit h
  obtain ⟨V, φ, hφ⟩ := exists_isModelMap hB h1 d
  have hinj := (hφ.isRationalEquiv hB).mapH_injective hB.isConnected (d := d) (by omega)
  exact (LinearMap.rank_le_of_injective _ hinj).trans
    ((hφ.rank d).trans (Nat.cast_le.2 (card_monomials_le d d)))

end StableMappingClass.RationalLoop
