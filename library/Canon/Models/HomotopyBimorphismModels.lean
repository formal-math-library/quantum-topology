import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

universe u

namespace HomotopyBimorphismModels

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open SSet.SymmetricSpectrum SSet.OpenCube

noncomputable section

/-- The levels of `Z`: the `2`-sphere in level `1`, a point elsewhere. -/
def zX (n : ℕ) : SSet.{u} := match n with
  | 0 => 𝟙_ SSet.{u}
  | 1 => sphereLevel.{u} 2
  | _ + 2 => 𝟙_ SSet.{u}

/-- The basepoints of `Z`. -/
def zBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ zX.{u} n := match n with
  | 0 => 𝟙 _
  | 1 => sphereSpectrum.{u}.base 2
  | _ + 2 => 𝟙 _

/-- A map followed by a based map through the point is the based map. -/
theorem comp_toUnit_comp {W W' V : SSet.{u}} (f : W ⟶ W') (b : 𝟙_ SSet.{u} ⟶ V) :
    f ≫ toUnit W' ≫ b = toUnit W ≫ b := by
  rw [← Category.assoc, comp_toUnit]

/-- The symmetric spectrum `Z = (∗, S², ∗, ∗, …)`: trivial actions, constant structure maps. -/
def zSp : SSet.SymmetricSpectrum.{u} where
  X := zX
  base := zBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ n := toUnit _ ≫ zBase (n + 1)
  σ_base _ := comp_toUnit_comp _ _
  σ_boundary _ := comp_toUnit_comp _ _
  equivariant n m γ τ k x v := by
    cases m <;> rfl

/-- The homotopy `H : ((S⁰ ∧ S⁰) ∧ S¹) ∧ I₊ → S²`, `((x, y), t), s) ↦ σ²(μ(x, y), t, s)`. -/
def loopH : ((sphereSpectrum.{u}.X 0 ⊗ sphereSpectrum.{u}.X 0) ⊗ Δ[1]) ⊗ Δ[1] ⟶
    zSp.{u}.X (0 + 0 + 1) :=
  (((sphereLevelμ.{u} 0 0 0 rfl ▷ Δ[1]) ≫ sphereSpectrum.{u}.σ 0) ▷ Δ[1]) ≫
    sphereSpectrum.{u}.σ 1

/-- Every vertex of `Δ[1]`, pulled back to a `k`-simplex, lies on `∂Δ[1]`. -/
theorem const_mem_boundary (k : SimplexCategoryᵒᵖ) (i : Fin 2) :
    (Δ[1] : SSet.{u}).map (k.unop.const _ 0).op (stdSimplex.obj₀Equiv.{u}.symm i) ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by rw [boundary_obj_eq_univ 0 1]; trivial)

/-- `σ(z, 0) = ∗` in the sphere spectrum. -/
theorem ι₀_σ (n : ℕ) : ι₀ ≫ sphereSpectrum.{u}.σ n = toUnit _ ≫ sphereSpectrum.{u}.base (n + 1) :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z =>
    congrArg (fun f => f.app k (z, ⟨_, const_mem_boundary k 0⟩)) (sphereSpectrum.{u}.σ_boundary n))

/-- `σ(z, 1) = ∗` in the sphere spectrum. -/
theorem ι₁_σ (n : ℕ) : ι₁ ≫ sphereSpectrum.{u}.σ n = toUnit _ ≫ sphereSpectrum.{u}.base (n + 1) :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z =>
    congrArg (fun f => f.app k (z, ⟨_, const_mem_boundary k 1⟩)) (sphereSpectrum.{u}.σ_boundary n))

/-- `H` is based at the end `0` of `I`. -/
theorem loopH_ι₀ : ι₀ ≫ loopH.{u} = toUnit _ ≫ zSp.{u}.base 1 :=
  (congrArg (((sphereLevelμ.{u} 0 0 0 rfl ▷ Δ[1]) ≫ sphereSpectrum.{u}.σ 0) ≫ ·) (ι₀_σ 1)).trans
    (comp_toUnit_comp _ _)

/-- `H` is based at the end `1` of `I`. -/
theorem loopH_ι₁ : ι₁ ≫ loopH.{u} = toUnit _ ≫ zSp.{u}.base 1 :=
  (congrArg (((sphereLevelμ.{u} 0 0 0 rfl ▷ Δ[1]) ≫ sphereSpectrum.{u}.σ 0) ≫ ·) (ι₁_σ 1)).trans
    (comp_toUnit_comp _ _)

/-- `H` is based where the first factor is the basepoint. -/
theorem loopH_base_left : (((sphereSpectrum.{u}.base 0 ▷ sphereSpectrum.{u}.X 0) ▷ Δ[1]) ▷ Δ[1]) ≫
    loopH.{u} = toUnit _ ≫ zSp.{u}.base 1 :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- `H` is based where the second factor is the basepoint. -/
theorem loopH_base_right : (((sphereSpectrum.{u}.X 0 ◁ sphereSpectrum.{u}.base 0) ▷ Δ[1]) ▷ Δ[1]) ≫
    loopH.{u} = toUnit _ ≫ zSp.{u}.base 1 :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, _⟩, _⟩, _⟩ => by
    cases x <;> rfl)

/-- `H` is based where the circle coordinate lies on `∂Δ[1]`. -/
theorem loopH_boundary : (((sphereSpectrum.{u}.X 0 ⊗ sphereSpectrum.{u}.X 0) ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫
    loopH.{u} = toUnit _ ≫ zSp.{u}.base 1 :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, y⟩, t⟩, s⟩ => by
    have e := congrArg (fun f => f.app k ((sphereLevelμ.{u} 0 0 0 rfl).app k (x, y), t))
      (sphereSpectrum.{u}.σ_boundary 0)
    change (sphereSpectrum.{u}.σ 1).app k ((sphereSpectrum.{u}.σ 0).app k
      ((sphereLevelμ.{u} 0 0 0 rfl).app k (x, y), t.1), s) = _
    exact (congrArg (fun z => (sphereSpectrum.{u}.σ 1).app k (z, s)) e).trans rfl)

/-- `σ(u, t)` is not the basepoint when `u` is not and `t` is an interior simplex of `Δ[1]`. -/
theorem σ_some_ne_none {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : CubeInterior k t) :
    (sphereSpectrum.{u}.σ n).app k (some v, t) ≠ none := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t) ≠ none
  rw [OpenCube.normalize, dif_pos (Fin.lastCases (by rw [Fin.snoc_last]; exact ht)
    (fun j => by rw [Fin.snoc_castSucc]; exact v.2 j))]
  exact Option.some_ne_none _

/-- The non-degenerate `1`-simplex of `Δ[1]` is interior. -/
theorem id_interior :
    CubeInterior (Opposite.op ⦋1⦌) (stdSimplex.objMk.{u} (m := Opposite.op ⦋1⦌) .id) :=
  stdSimplex.notMem_boundary 1

/-- `H` is not the basepoint on the non-degenerate square `(1, 1, ι, ι)`, `ι` the non-degenerate
`1`-simplex of `Δ[1]`. -/
theorem loopH_square_ne_base :
    loopH.{u}.app (Opposite.op ⦋1⦌) (((some ⟨Fin.elim0, fun i => i.elim0⟩,
      some ⟨Fin.elim0, fun i => i.elim0⟩), stdSimplex.objMk (m := Opposite.op ⦋1⦌) .id),
        stdSimplex.objMk (m := Opposite.op ⦋1⦌) .id) ≠
      (zSp.{u}.base 1).app (Opposite.op ⦋1⦌) PUnit.unit := by
  change (sphereSpectrum.{u}.σ 1).app _ ((sphereSpectrum.{u}.σ 0).app _
    (some (append rfl ⟨Fin.elim0, fun i => i.elim0⟩ ⟨Fin.elim0, fun i => i.elim0⟩),
      stdSimplex.objMk (m := Opposite.op ⦋1⦌) .id), _) ≠ none
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (σ_some_ne_none _ _ id_interior.{u})
  rw [hw]
  exact σ_some_ne_none _ _ id_interior

/-- `H` is not constant along `I`: it does not factor through the projection to its end `0`. -/
theorem loopH_ne_const : loopH.{u} ≠ fst _ _ ≫ ι₀ ≫ loopH.{u} := by
  intro h
  refine loopH_square_ne_base.{u} ?_
  have e := congrArg (fun f => f.app (Opposite.op ⦋1⦌) (((some ⟨Fin.elim0, fun i => i.elim0⟩,
      some ⟨Fin.elim0, fun i => i.elim0⟩), stdSimplex.objMk (m := Opposite.op ⦋1⦌) .id),
        stdSimplex.objMk (m := Opposite.op ⦋1⦌) .id)) h
  rw [loopH_ι₀] at e
  exact e

end

end HomotopyBimorphismModels
