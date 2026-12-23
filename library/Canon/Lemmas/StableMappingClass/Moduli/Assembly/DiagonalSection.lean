/-
The section of the forgetful map at the point of a one-pointed curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.SmoothCurves
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# The section at the marked point

Gluing a three-pointed sphere to the marked point of a curve, exchanging the two free points and
forgetting the last one gives the curve back: the section at the point is a right inverse of the map
that forgets the first of the two new points.

## Main results

* `exists_threePointedSphere`: a three-pointed sphere.
* `forgetClass_glueSepMap_sphere`: a sphere glued at the last mark and forgetting.
* `forgetClass_relabelMap_glueSepMap`: the sphere glued at the point is contracted.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

section Sphere

open Canon.Models.RiemannSphereOnePoint OnePoint

attribute [local instance] sphereChartedSpace sphere_riemannSurface

/-- There is a three-pointed sphere. -/
theorem exists_threePointedSphere : ∃ B : StableNodalCurve 0 3,
    B.nodePairs = ∅ ∧ ConnectedSpace B.carrier ∧ Surface.genus B.carrier = 0 := by
  have hinj : Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have h0 : Surface.genus (OnePoint ℂ) = 0 := genus_eq_zero_of_homeomorph (Homeomorph.refl _)
  obtain ⟨B, e, hB, -⟩ := exists_smooth_of_connected (n := 3) h0 (by norm_num) _ hinj
  have : IsEmpty (Fin B.nodes) := by rw [hB]; infer_instance
  refine ⟨B, range_eq_empty _, e.toEquiv.surjective.connectedSpace
    (biholHomeomorph e).continuous, ?_⟩
  rw [← genus_eq_of_homeomorph (biholHomeomorph e), h0]

end Sphere

variable {g : ℕ}

/-- **A sphere glued at the last mark is contracted** when its last point is forgotten, its first
point giving the label back. -/
theorem forgetClass_glueSepMap_sphere {m : ℕ} (h : 2 < 2 * g + (m + 1))
    (C : StableNodalCurve g (m + 1)) {B : StableNodalCurve 0 3} (hB : B.nodePairs = ∅)
    (hBc : ConnectedSpace B.carrier) (hB0 : Surface.genus B.carrier = 0) :
    forgetClass h (glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (n := m + 2)
      (Nat.add_zero g) rfl (.mk C, .mk B)) = .mk C := by
  obtain ⟨D, hD, e, he, hme⟩ := exists_presented_glueSepMap (g := g) (n := m + 2) (n₁ := m)
    (n₂ := 2) (isPresented_self C) (isPresented_self B) (Nat.add_zero g) rfl
  rw [hD]
  refine forgetClass_eq h ?_
  set φ : C.carrier → D.carrier := fun x => e.toEquiv (Sum.inl x) with hφ
  set χ : B.carrier → D.carrier := fun y => e.toEquiv (Sum.inr y) with hχ
  have hmC : ∀ i : Fin m, D.mark (Fin.castAdd 2 i) = φ (C.mark i.castSucc) := fun i => by
    rw [hme]
    exact congrArg e.toEquiv (congrArg (Sum.elim _ _) (finSumFinEquiv_symm_apply_castAdd i))
  have hmB : ∀ i : Fin 2, D.mark (Fin.natAdd m i) = χ (B.mark i.castSucc) := fun i => by
    rw [hme]
    exact congrArg e.toEquiv (congrArg (Sum.elim _ _) (finSumFinEquiv_symm_apply_natAdd i))
  have hφe : IsOpenEmbedding φ := (biholHomeomorph e).isOpenEmbedding.comp IsOpenEmbedding.inl
  have hχe : IsOpenEmbedding χ := (biholHomeomorph e).isOpenEmbedding.comp IsOpenEmbedding.inr
  have hne : ∀ x y, φ x ≠ χ y := fun x y hxy => Sum.inl_ne_inr (e.toEquiv.injective hxy)
  have hcov : ∀ z, z ∈ range φ ∨ z ∈ range χ := fun z => by
    obtain ⟨x | y, rfl⟩ := e.toEquiv.surjective z
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
  have hnodes : D.nodePairs =
      Sym2.map φ '' C.nodePairs ∪ {s(φ (C.mark (Fin.last m)), χ (B.mark 2))} := by
    rw [← he, hB]
    simp only [image_union, image_empty, union_empty, ← image_comp, comp_def, Sym2.map_map,
      image_singleton, Sym2.map_mk]
    rfl
  have hbranch : ∀ y, χ y ∈ D.branchSet ↔ y = B.mark 2 := fun y => by
    rw [mem_branchSet_iff, hnodes]
    constructor
    · rintro ⟨z, ⟨w, -, rfl⟩ | rfl, hy⟩
      · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 hy
        exact absurd hx (hne x y)
      · rcases Sym2.mem_iff.1 hy with hy | hy
        exacts [absurd hy.symm (hne _ y), hχe.injective hy]
    · rintro rfl
      exact ⟨_, Or.inr rfl, Sym2.mem_mk_right _ _⟩
  have hPc : connectedComponent (D.mark (Fin.last (m + 1))) = range χ := by
    have hcl : IsClopen (range χ) := by
      have := B.compactSpace
      exact ⟨(isCompact_range hχe.continuous).isClosed, hχe.isOpen_range⟩
    have hmem : D.mark (Fin.last (m + 1)) ∈ range χ := ⟨_, (hmB (1 : Fin 2)).symm⟩
    exact Subset.antisymm (hcl.connectedComponent_subset hmem)
      ((isPreconnected_range hχe.continuous).subset_connectedComponent hmem)
  refine ⟨φ, e.mdifferentiable_toFun.comp ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero),
    hφe, Or.inr ⟨range χ, hPc.symm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hPc, ← genus_eq_of_homeomorph hχe.isEmbedding.toHomeomorph]
    exact hB0
  · have hset : (range D.mark ∪ D.branchSet) ∩ range χ = χ '' range B.mark := by
      ext z
      constructor
      · rintro ⟨⟨j, rfl⟩ | hz, hz'⟩
        · induction j using Fin.addCases with
          | left i =>
            obtain ⟨y, hy⟩ := hz'
            exact absurd ((hmC i).symm.trans hy.symm) (hne _ _)
          | right i => exact ⟨_, ⟨_, rfl⟩, (hmB i).symm⟩
        · obtain ⟨y, rfl⟩ := hz'
          exact ⟨y, ⟨2, ((hbranch y).1 hz).symm⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨?_, mem_range_self _⟩
        induction k using Fin.lastCases with
        | last => exact Or.inr ((hbranch _).2 rfl)
        | cast k => exact Or.inl ⟨_, hmB k⟩
    rw [hset, ncard_image_of_injective _ hχe.injective, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective B.injective_mark, Nat.card_fin]
  · ext z
    refine ⟨?_, fun hz => (hcov z).resolve_right hz⟩
    rintro ⟨x, rfl⟩ ⟨y, hy⟩
    exact hne x y hy.symm
  · rw [hnodes]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine Or.inl ⟨Or.inl ⟨w, hw, rfl⟩, fun p hp => ?_⟩
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hp
      rintro ⟨y, hy⟩
      exact hne x y hy.symm
    · rintro (⟨hz | rfl, hout⟩ | ⟨a, b, p, q, ⟨u, rfl⟩, ⟨v, rfl⟩, hpq, -, -, hu, hv, -⟩)
      · exact hz
      · exact absurd (mem_range_self _) (hout _ (Sym2.mem_mk_right _ _))
      · refine absurd (congrArg χ (?_ : u = v)) hpq
        rw [(hbranch u).1 (mem_branchSet_iff.2 ⟨_, hnodes ▸ hu, Sym2.mem_mk_right _ _⟩),
          (hbranch v).1 (mem_branchSet_iff.2 ⟨_, hnodes ▸ hv, Sym2.mem_mk_right _ _⟩)]
  · intro j
    induction j using Fin.lastCases with
    | last =>
      refine Or.inr ⟨⟨_, (hmB (0 : Fin 2)).symm⟩, χ (B.mark 2), mem_range_self _, ?_⟩
      rw [hnodes]
      exact Or.inr rfl
    | cast i =>
      refine Or.inl ⟨?_, (hmC i).symm⟩
      rintro ⟨y, hy⟩
      exact hne _ _ ((hmC i).symm.trans hy.symm)

/-- **The sphere glued at the point is contracted**: forgetting its first point gives the curve
back. -/
theorem forgetClass_relabelMap_glueSepMap (h : 2 < 2 * g + 1) (C : StableNodalCurve g 1)
    {B : StableNodalCurve 0 3} (hB : B.nodePairs = ∅) (hBc : ConnectedSpace B.carrier)
    (hB0 : Surface.genus B.carrier = 0) :
    forgetClass h (relabelMap g (Equiv.swap 0 1) (glueSepMap (g₁ := g) (n₁ := 0) (g₂ := 0)
      (n₂ := 2) (Nat.add_zero g) rfl (.mk C, .mk B))) = .mk C := by
  obtain ⟨B', hB', pB'⟩ := exists_presented_relabelMap (isPresented_self B)
    (finSumFinEquiv.permCongr ((Equiv.swap (0 : Fin 2) 1).sumCongr (1 : Equiv.Perm (Fin 1))))
  obtain ⟨e, he, -⟩ := pB'
  have h0 := relabelMap_glueSepMap (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero g)
    (rfl : 0 + 2 = 2) 1 (Equiv.swap (0 : Fin 2) 1) (.mk C) (.mk B)
  rw [hB', show (finSumFinEquiv.permCongr
    (((1 : Equiv.Perm (Fin 0))).sumCongr (1 : Equiv.Perm (Fin 1)))) = 1 from
      Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _, relabelMap_one,
    show ((finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin (0 + 2)).trans (finCongr rfl)).permCongr
      ((1 : Equiv.Perm (Fin 0)).sumCongr (Equiv.swap (0 : Fin 2) 1)) = Equiv.swap 0 1 by
        decide] at h0
  have : Nonempty B.carrier := ⟨B.mark 0⟩
  rw [← h0]
  refine forgetClass_glueSepMap_sphere (m := 0) h C (by rw [← he, hB, image_empty])
    (e.toEquiv.surjective.connectedSpace (biholHomeomorph e).continuous) ?_
  rw [← genus_eq_of_homeomorph (biholHomeomorph e), hB0]

end StableMappingClass.Moduli
