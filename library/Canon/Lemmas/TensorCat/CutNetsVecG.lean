import Canon.Lemmas.Autonomous.ListTensor
import Canon.Lemmas.TensorCat.CutNetsSemisimple
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Cut nets on the annulus with colours in the vector spaces graded by a finite group

For a finite group `G` and an algebraically closed field `k`, the space of cut nets on the
annulus between two lines of degrees `v` and `w` of `G`-graded vector spaces has dimension the
number of elements `x` of `G` with `x * v = w * x`
(`TensorCat.CutNets.finrank_hom_vecG_of_iso`, `TensorCat.CutNets.finrank_hom_vecG`): the strand
across the radius may be taken to be a line of degree `x`. The nets without a strand across the
radius span a subspace of dimension at most one between two lines
(`TensorCat.CutNets.finrank_range_mk_unit_le_one`), and the loops around the annulus coloured
by lines of different degrees are different (`TensorCat.CutNets.loop_ne_of_iso_single`).
-/

universe w u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Autonomous

variable {k : Type w} [Field k] {G : Type u} [Group G]

/-- The tensor product of a family of lines of degrees in `G` is the line whose degree is the
product of the degrees. -/
theorem VecG.nonempty_listObj_single_iso (L : List G) :
    Nonempty (listObj (fun X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) => X)
      (L.map (VecG.single k 1)) ≅ VecG.single k 1 L.prod) := by
  induction L with
  | nil => exact VecG.nonempty_unit_iso_single
  | cons g L ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
      (ω := (1 : groupCohomology.mulCocycles₃ G kˣ)) g L.prod
    exact ⟨whiskerLeftIso _ e ≪≫ t⟩

namespace CutNets

variable [IsAlgClosed k] [Fintype G] [DecidableEq G]

/-- The dimension of the space of cut nets on the annulus between two objects of the vector
spaces graded by a finite group that are lines of degrees `v` and `w`: the number of elements
`x` of the group with `x * v = w * x`. -/
theorem finrank_hom_vecG_of_iso {V W : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
    {v w : G} (eV : V ≅ VecG.single k 1 v) (eW : W ≅ VecG.single k 1 w) :
    Module.finrank k (Hom k V W) = Fintype.card {x : G // x * v = w * x} := by
  have := Fintype.ofFinite (SimpleClass (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
  rw [finrank_hom,
    ← (VecG.simpleClassEquiv k (1 : groupCohomology.mulCocycles₃ G kˣ)).sum_comp,
    Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨i⟩ := VecG.nonempty_out_simpleClassEquiv_iso k
    (1 : groupCohomology.mulCocycles₃ G kˣ) x
  obtain ⟨s⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ G kˣ)) x v
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ G kˣ)) w x
  rw [(Linear.homCongr k ((i ⊗ᵢ eV) ≪≫ s) ((eW ⊗ᵢ i) ≪≫ t)).finrank_eq,
    VecG.finrank_single_hom_single]

/-- The dimension of the space of cut nets on the annulus between the tensor products of two
families of lines: the number of elements `x` of the group with `x * v = w * x`, where `v` and
`w` are the products of the degrees of the two families. -/
theorem finrank_hom_vecG (L L' : List G) :
    Module.finrank k (Hom k
      (listObj (fun X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) => X)
        (L.map (VecG.single k 1)))
      (listObj (fun X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) => X)
        (L'.map (VecG.single k 1)))) =
      Fintype.card {x : G // x * L.prod = L'.prod * x} := by
  obtain ⟨v⟩ := VecG.nonempty_listObj_single_iso (k := k) L
  obtain ⟨w⟩ := VecG.nonempty_listObj_single_iso (k := k) L'
  exact finrank_hom_vecG_of_iso v w

omit [Fintype G] [DecidableEq G] in
/-- In the vector spaces graded by a finite group, the loops around the annulus coloured by two
lines of different degrees are different cut nets. -/
theorem loop_ne_of_iso_single [Finite G]
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} {x y : G}
    (eX : X ≅ VecG.single k 1 x) (eY : Y ≅ VecG.single k 1 y) (hxy : x ≠ y) :
    mk k X ((ρ_ X).hom ≫ (λ_ X).inv) ≠ mk k Y ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
  obtain ⟨i⟩ := VecG.nonempty_out_simpleClassEquiv_iso k
    (1 : groupCohomology.mulCocycles₃ G kˣ) x
  obtain ⟨j⟩ := VecG.nonempty_out_simpleClassEquiv_iso k
    (1 : groupCohomology.mulCocycles₃ G kˣ) y
  rw [mk_loop_of_iso k (eX ≪≫ i.symm), mk_loop_of_iso k (eY ≪≫ j.symm)]
  refine mk_out_ne_mk_out k
    (fun h => hxy ((VecG.simpleClassEquiv k (1 : groupCohomology.mulCocycles₃ G kˣ)).injective h))
    (fun h0 => ?_) _
  have h1 : 𝟙 ((VecG.simpleClassEquiv k (1 : groupCohomology.mulCocycles₃ G kˣ) x).out ⊗
      𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) = 0 := by
    rw [← (ρ_ _ ≪≫ (λ_ _).symm).hom_inv_id, Iso.trans_hom, Iso.symm_hom, h0, Limits.zero_comp]
  exact Simple.not_isZero _ (((Limits.IsZero.iff_id_eq_zero _).2 h1).of_iso (ρ_ _).symm)

omit [IsAlgClosed k] [Fintype G] [DecidableEq G] in
/-- Between two lines of the vector spaces graded by a group, the cut nets without a strand
across the radius span a subspace of dimension at most one. -/
theorem finrank_range_mk_unit_le_one {V W : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
    {v w : G} (eV : V ≅ VecG.single k 1 v) (eW : W ≅ VecG.single k 1 w) :
    Module.finrank k (LinearMap.range (mk k (𝟙_ _) (V := V) (W := W))) ≤ 1 := by
  classical
  have e : (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ⊗ V ⟶ W ⊗ 𝟙_ _) ≃ₗ[k]
      (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) v ⟶ VecG.single k 1 w) :=
    Linear.homCongr k (λ_ V ≪≫ eV) (ρ_ W ≪≫ eW)
  have hfin : Module.Finite k
      (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ⊗ V ⟶ W ⊗ 𝟙_ _) :=
    VecG.finite_hom _ _
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [e.finrank_eq, VecG.finrank_single_hom_single]
  split_ifs <;> simp

end CutNets

end TensorCat
