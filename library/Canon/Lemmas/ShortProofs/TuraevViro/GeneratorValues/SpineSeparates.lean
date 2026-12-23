/-
The functionals of a band along a spine of a sphere separate the fixed states.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandSeparates
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv

/-!
# The functionals of a band along a spine of a sphere separate the fixed states

A band along a full spine of a sphere reduces to one cell around a band of the same shape, where
the functionals separate all states.  So a state in the image of the operator of the cylinder on
which all functionals of the band vanish is zero.

## Main results

* `IsBandIn.eq_zero_of_mem_range_cylinderOperator`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F Rm κ : Type t} [Finite D] [Finite Rm] [Fintype κ] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {S : BandShape C Rm κ} {Γ : Set E} {j : Rm → D} {disc : κ → F}

open Classical in
/-- **The functionals of a band along a spine of a sphere separate the image of the operator of
the cylinder.** -/
theorem IsBandIn.eq_zero_of_mem_range_cylinderOperator
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0) (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hf : IsFullSpine M {f | Y f = none} Γ)
    (hsp : IsSphereSpine M {f | Y f = none} Γ) {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r))
    (h0 : ∀ g θ, h.bandFunctional hs g θ r.1 w x = 0) : x = 0 := by
  obtain ⟨b₀⟩ := h.cutRim.nonempty_of_spine hsp
  let pair : Rm → Rm := fun b => if e : ∃ c, j c = M.flip (j b) then e.choose else b
  have hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q' := fun q q' =>
    Quotient.inductionOn₂ q q' fun b b' => Quotient.sound (h.cutRim.sameCycle_rim hsp b b')
  have hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b) := fun b hb => by
    by_cases e : ∃ c, j c = M.flip (j b)
    · simp only [pair, dif_pos e]
      exact e.choose_spec.symm
    · simp [pair, dif_neg e] at hb
  have hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none := fun b hb hY => by
    have e : ∃ c, j c = M.flip (j b) := h.cutRim.mem_range.2 ⟨hY, by
      rw [M.edge_flip_eq]
      exact h.cutRim.edge_rim b⟩
    simp only [pair, dif_pos e] at hb
    exact M.flip_ne _ (e.choose_spec.symm.trans (congrArg j hb))
  obtain ⟨D', V', E', F', _, M', o', base', Y', Γ', j', disc', h', e, he⟩ :=
    h.exists_oneCellBand r w hdim hs hf hsp.component_eq hsp.eulerChar hsp.joined hroot
      (hf.vert_flip_ne (j b₀)).symm hpair hpair' hw
  have hnet : stateNetEquiv k M o base Y r x ∈ fixedNets k M o base.1 (leftDualColours Y) := by
    rw [← map_range_cylinder_stateNetEquiv k M o base Y r hdim]
    exact Submodule.mem_map_of_mem hx
  let z : fixedNets k M o base.1 (leftDualColours Y) := ⟨_, hnet⟩
  have hz : ∀ g θ, h'.band.bandNet h'.sphere g θ r w (e z).1 = 0 := fun g θ =>
    (he z g θ).trans ((congrArg (h.bandFunctional hs g θ r.1 w)
      ((stateNetEquiv k M o base Y r).symm_apply_apply x)).trans (h0 g θ))
  have hzero : (stateNetEquiv k M' o' base' Y' r).symm (e z).1 = 0 :=
    h'.band.eq_zero_of_bandFunctional_eq_zero hdim h'.sphere
      (h'.band.cutRim.face_rim b₀)
      (fun f hf' => h'.eq_of_none f _ hf' (h'.band.cutRim.face_rim b₀)) h'.cover h'.root_cycle
      (Quotient.mk _ b₀) (.inr b₀) (fun d => h'.component_eq d _) (h'.eulerChar _) r.1 hw hz
  have hez : e z = 0 := Subtype.ext
    ((stateNetEquiv k M' o' base' Y' r).symm.map_eq_zero_iff.1 hzero)
  have hzz : z = 0 := e.map_eq_zero_iff.1 hez
  exact (stateNetEquiv k M o base Y r).map_eq_zero_iff.1 (congrArg Subtype.val hzz)

end ShortProofs.TuraevViroExtended

end
