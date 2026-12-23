import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceHorns
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHornFilling
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Special horns

An inner fibration of quasicategories lifts horns of index `0` whose first edge is an equivalence
(Joyal). The proof fills inner horns only. If the edge is `x ⟶ y`, the simplex with two more
vertices `x, y, x, y` in front is filled, with the faces avoiding the second vertex and those
containing only the second and the fourth degenerate; the wanted simplex is its face on the first
and fourth vertex and the rest.

See more: Joyal, *Quasi-categories and Kan complexes*, Theorem 1.3; Lurie, *Higher topos theory*,
Proposition 1.2.4.3.
-/

open CategoryTheory Simplicial Opposite Limits

namespace SSet

universe u

open stdSimplex

variable {S S' : SSet.{u}} {F : S ⟶ S'}

namespace SpecialHorn

variable {k : ℕ} {β : (Δ[3] : SSet.{u}) ⟶ S}

variable (k) in
/-- The sets of vertices of the faces of the horn of index `0`. -/
def hornFaces : LowerSet (Finset (Fin (k + 3))) where
  carrier := {V | ∃ i : Fin (k + 3), i.val ≠ 0 ∧ i ∉ V}
  lower' _ _ h := fun ⟨i, hi, hiV⟩ ↦ ⟨i, hi, fun h' ↦ hiV (h h')⟩

theorem mem_hornFaces {V : Finset (Fin (k + 3))} :
    V ∈ hornFaces k ↔ ∃ i : Fin (k + 3), i.val ≠ 0 ∧ i ∉ V :=
  Iff.rfl

theorem horn_eq_ofVertices : (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex) =
    ofVertices (hornFaces k) := by
  ext ⟨⟨m⟩⟩ x
  rw [mem_horn_iff_notMem_range]
  change _ ↔ vertices x ∈ hornFaces k
  rw [mem_hornFaces]
  simp only [exists_prop, ne_eq, Fin.ext_iff, Fin.val_zero]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ not_congr ?_
  rw [mem_vertices, Set.mem_range]
  rfl

theorem pair_mem_hornFaces : ({0, 1} : Finset (Fin (k + 3))) ∈ hornFaces k :=
  mem_hornFaces.2 ⟨⟨2, by omega⟩, by simp, by simp [Fin.ext_iff]⟩

/-- Data at the front whose faces on `1, 3` and on `0, 2, 3` are degeneracies of an edge agree
with data which collapse to that edge. -/
theorem agree_of_faces {edgeMap : (Δ[1] : SSet.{u}) ⟶ S}
    {σ₀ : (ofVertices.{u} (hornFaces k) : SSet.{u}) ⟶ S} {β : (Δ[3] : SSet.{u}) ⟶ S}
    (h₀₂₃ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ edgeMap)
    (h₁₃ : (stdSimplex.δ 1 ≫ stdSimplex.δ 0) ≫ β =
      (stdSimplex.σ 0 ≫ stdSimplex.δ 0) ≫ edgeMap)
    (hedge : ∀ (m : SimplexCategoryᵒᵖ) (z : (Δ[1] : SSet.{u}).obj m)
      (y : (Δ[k + 2] : SSet.{u}).obj m) (hy : vertices y ∈ hornFaces k),
      (∀ i, (asOrderHom y i).val = (asOrderHom z i).val) →
        edgeMap.app m z = σ₀.app m ⟨y, hy⟩) :
    Agree β σ₀ := by
  intro m x h₁ h₂ h₃
  by_cases h : ∃ i, (asOrderHom x i).val = 1
  · obtain ⟨i₁, hi₁⟩ := h
    have hv : ∀ i, (asOrderHom x i).val = 1 ∨ (asOrderHom x i).val = 3 := fun i ↦ by
      have := h₂ _ (mem_vertices.2 ⟨i₁, rfl⟩) _ (mem_vertices.2 ⟨i, rfl⟩) hi₁
      have := mem_front.1 (h₁ (mem_vertices.2 ⟨i, rfl⟩))
      omega
    let z : (Δ[1] : SSet.{u}).obj m :=
      objMk ⟨fun i ↦ if (asOrderHom x i).val = 1 then 0 else 1, fun i j hij ↦ by
        have h : (asOrderHom x i).val ≤ (asOrderHom x j).val := (asOrderHom x).monotone hij
        dsimp only
        have := hv i
        have := hv j
        split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩
    have hz : frontSimplex x h₁ = (stdSimplex.δ 1 ≫ stdSimplex.δ 0).app m z := by
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun i ↦ Fin.ext ?_)))
      change (asOrderHom x i).val = ((0 : Fin 4).succAbove ((1 : Fin 3).succAbove
        (if (asOrderHom x i).val = 1 then (0 : Fin 2) else 1))).val
      rcases hv i with h | h
      · rw [h, if_pos rfl]; rfl
      · rw [h, if_neg (by omega)]; rfl
    have h' : β.app m ((stdSimplex.δ 1 ≫ stdSimplex.δ 0).app m z) =
        edgeMap.app m ((stdSimplex.σ 0 ≫ stdSimplex.δ 0).app m z) :=
      congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ S ↦ g.app m z) h₁₃
    rw [hz, h']
    refine hedge m _ _ h₃ fun i ↦ ?_
    have hval : ∀ w : Fin 2, ((0 : Fin 2).succAbove ((0 : Fin 1).predAbove w)).val = 1 := by
      decide
    refine Eq.trans ?_ (hval (if (asOrderHom x i).val = 1 then (0 : Fin 2) else 1)).symm
    change (collapse (asOrderHom x i)).val = 1
    rw [val_collapse]
    rcases hv i with h | h <;> simp [h]
  · rw [not_exists] at h
    let z : (Δ[2] : SSet.{u}).obj m :=
      objMk ⟨fun i ↦ ⟨(asOrderHom x i).val - 1, by
        have := mem_front.1 (h₁ (mem_vertices.2 ⟨i, rfl⟩))
        change _ < 3
        omega⟩, fun i j hij ↦ Fin.le_def.2 (by
        have : (asOrderHom x i).val ≤ (asOrderHom x j).val := (asOrderHom x).monotone hij
        dsimp only
        omega)⟩
    have hv : ∀ i, (asOrderHom x i).val = 0 ∨ (asOrderHom x i).val = 2 ∨
        (asOrderHom x i).val = 3 := fun i ↦ by
      have := mem_front.1 (h₁ (mem_vertices.2 ⟨i, rfl⟩))
      have := h i
      omega
    have hz : frontSimplex x h₁ = (stdSimplex.δ 1).app m z := by
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun i ↦ Fin.ext ?_)))
      change (asOrderHom x i).val =
        ((1 : Fin 4).succAbove ⟨(asOrderHom x i).val - 1, _⟩).val
      rcases hv i with h | h | h <;> simp [h] <;> rfl
    have h' : β.app m ((stdSimplex.δ 1).app m z) = edgeMap.app m ((stdSimplex.σ 0).app m z) :=
      congrArg (fun g : (Δ[2] : SSet.{u}) ⟶ S ↦ g.app m z) h₀₂₃
    rw [hz, h']
    refine hedge m _ _ h₃ fun i ↦ ?_
    change (collapse (asOrderHom x i)).val =
      ((0 : Fin 2).predAbove ⟨(asOrderHom x i).val - 1, _⟩).val
    rcases hv i with h | h | h <;> simp [val_collapse, h]

/-- The inner horns give the data at the front. -/
theorem exists_agree [Quasicategory S] (σ : (Λ[k + 2, 0] : SSet.{u}) ⟶ S)
    (e : (Λ[k + 2, 0] : SSet.{u}) _⦋1⦌) (he₀ : (e.1 0).val = 0) (he₁ : (e.1 1).val = 1)
    (he : IsEquivalenceEdge_o (Edge.mk' (σ.app _ e))) :
    ∃ β : (Δ[3] : SSet.{u}) ⟶ S, Agree β (Subcomplex.homOfLE horn_eq_ofVertices.ge ≫ σ) := by
  let σ₀ : (ofVertices.{u} (hornFaces k) : SSet.{u}) ⟶ S :=
    Subcomplex.homOfLE horn_eq_ofVertices.ge ≫ σ
  obtain ⟨ε⟩ := he
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ S := yonedaEquiv.symm (σ.app _ e)
  obtain ⟨η, hη₀, hη₁, hη₃⟩ := horn₃₂.exists_desc (yonedaEquiv.symm ε.invHomId.simplex)
    (stdSimplex.σ 0 ≫ edgeMap) (yonedaEquiv.symm ε.homInvId.simplex)
    (by
      rw [stdSimplex.σ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        stdSimplex.δ_comp_yonedaEquiv_symm, ε.homInvId.d₁, Edge.id_edge]
      refine congrArg yonedaEquiv.symm ?_
      exact S.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by simp) _)
    (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        ε.homInvId.d₀, ε.invHomId.d₂])
    (by
      rw [stdSimplex.σ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        stdSimplex.δ_comp_yonedaEquiv_symm, ε.invHomId.d₀]
      refine congrArg yonedaEquiv.symm ?_
      exact (S.δ_comp_σ_self_apply (0 : Fin 2) _).symm)
  have := mem_innerFibrations (terminal.from S) _
    (horn_ι_mem_innerHornInclusions.{u} (n := 3) (i := 2) (by decide) (by decide))
  have sq : CommSq η (Λ[3, 2] : (Δ[3] : SSet.{u}).Subcomplex).ι (terminal.from S)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let β : (Δ[3] : SSet.{u}) ⟶ S := sq.lift
  have hβ₀ : stdSimplex.δ 0 ≫ β = yonedaEquiv.symm ε.invHomId.simplex := by
    rw [← hη₀, ← sq.fac_left]
    rfl
  have hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ edgeMap := by
    rw [← hη₁, ← sq.fac_left]
    rfl
  have hedge : ∀ (m : SimplexCategoryᵒᵖ) (z : (Δ[1] : SSet.{u}).obj m)
      (y : (Δ[k + 2] : SSet.{u}).obj m) (hy : vertices y ∈ hornFaces k),
      (∀ i, (asOrderHom y i).val = (asOrderHom z i).val) →
        edgeMap.app m z = σ₀.app m ⟨y, hy⟩ := fun m z y hy h ↦ by
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    refine (yonedaEquiv_symm_app_objEquiv_symm _ f).trans ?_
    refine (NatTrans.naturality_apply σ f.op e).symm.trans ?_
    refine congrArg (σ.app m) (Subtype.ext ?_)
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i ↦ Fin.ext ?_)))
    change (asOrderHom e.1 (f.toOrderHom i)).val = (asOrderHom y i).val
    refine Eq.trans ?_ (h i).symm
    change _ = (f.toOrderHom i).val
    obtain ⟨j, hj⟩ : ∃ j, f.toOrderHom i = j := ⟨_, rfl⟩
    rw [hj]
    fin_cases j
    · exact he₀
    · exact he₁
  have h₁₃ : (stdSimplex.δ 1 ≫ stdSimplex.δ 0) ≫ β =
      (stdSimplex.σ 0 ≫ stdSimplex.δ 0) ≫ edgeMap := by
    rw [Category.assoc, hβ₀, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.σ_comp_yonedaEquiv_symm, ε.invHomId.d₁]
    refine congrArg yonedaEquiv.symm ?_
    exact Edge.id_edge _
  exact ⟨β, agree_of_faces hβ₁ h₁₃ hedge⟩

/-- Collapsed data of a simplex extend over all the other faces. -/
theorem exists_total [Quasicategory S'] {σ : (ofVertices.{u} (hornFaces k) : SSet.{u}) ⟶ S}
    (hβσ : Agree β σ) (F : S ⟶ S') (v : (Δ[k + 2] : SSet.{u}) ⟶ S')
    (hv : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m)
      (hy : vertices y ∈ hornFaces k), F.app m (σ.app m ⟨y, hy⟩) = v.app m y) :
    ∃ W : (Δ[k + 4] : SSet.{u}) ⟶ S',
      (∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m) (h₁ : vertices x ⊆ front k),
        F.app m (β.app m (frontSimplex x h₁)) = W.app m x) ∧
      ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
        (h₂ : Collapsible (vertices x)), v.app m (collapseSimplex x h₂) = W.app m x := by
  let v₀ : (ofVertices.{u} (⊤ : LowerSet (Finset (Fin (k + 3)))) : SSet.{u}) ⟶ S' :=
    (ofVertices ⊤).ι ≫ v
  have hagree : Agree (β ≫ F) v₀ := fun m x h₁ h₂ h₃ ↦ by
    have h₄ : vertices (collapseSimplex x h₂) ∈ hornFaces k := by
      rw [vertices_collapseSimplex]
      refine (hornFaces k).lower (fun i hi ↦ ?_) pair_mem_hornFaces
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      have := mem_front.1 (h₁ hj)
      simp [Fin.ext_iff, val_collapse, this]
      omega
    exact (congrArg (F.app m) (hβσ m x h₁ h₂ h₄)).trans (hv m _ h₄)
  have hterm : ∀ {m : SimplexCategoryᵒᵖ} (a b : (⊤_ SSet.{u}).obj m), a = b := fun a b ↦
    yonedaEquiv.symm.injective (terminal.hom_ext _ _)
  obtain ⟨ψ, hψ, -⟩ := exists_extends (F := terminal.from S') hagree (terminal.from _)
    (fun _ _ _ ↦ hterm _ _) (fun _ _ _ _ ↦ hterm _ _) (tail k).powerset
    (fun _ _ h hQ ↦ Finset.mem_powerset.2 (h.trans (Finset.mem_powerset.1 hQ)))
    fun Q hQ ↦ ⟨Finset.mem_powerset.1 hQ, trivial⟩
  have htop : ∀ {V : Finset (Fin (k + 5))},
      V ∈ base (⊤ : LowerSet (Finset (Fin (k + 3)))) ⊔ over (tail k).powerset := fun {V} ↦
    Or.inr ⟨tail k, Finset.mem_powerset.2 subset_rfl, fun i _ ↦ by
      rw [Finset.mem_union, mem_front, mem_tail]
      omega⟩
  exact ⟨Subcomplex.lift (𝟙 _) (fun _ _ _ ↦ htop) ≫ ψ,
    fun m x h₁ ↦ (hψ.1 m x htop h₁).symm, fun m x h₂ ↦ (hψ.2 m x htop h₂ trivial).symm⟩

variable (k) in
/-- The proper sets of other vertices. -/
def properSubsets : Finset (Finset (Fin (k + 5))) :=
  (tail k).powerset.erase (tail k)

variable (k) in
/-- The faces filled by the first two last steps, with `1, 2` and `0, 1, 2` in front. -/
def twoSteps : LowerSet (Finset (Fin (k + 5))) :=
  base (hornFaces k) ⊔ over (properSubsets k) ⊔
    LowerSet.Iic (tail k ∪ (front k).filter fun i ↦ i.val = 1 ∨ i.val = 2) ⊔
    LowerSet.Iic (tail k ∪ (front k).filter fun i ↦ i.val ≤ 2)

variable (k) in
/-- The degenerate face, with `1, 3` in front. -/
def degenerateFace : Finset (Fin (k + 5)) :=
  tail k ∪ (front k).filter fun i ↦ i.val = 1 ∨ i.val = 3

theorem mem_degenerateFace {i : Fin (k + 5)} :
    i ∈ degenerateFace k ↔ 4 ≤ i.val ∨ i.val = 1 ∨ i.val = 3 := by
  simp [degenerateFace, mem_front, mem_tail]
  omega

theorem isLowerSet_properSubsets :
    IsLowerSet (properSubsets k : Set (Finset (Fin (k + 5)))) := fun R R' h hR ↦ by
  obtain ⟨hne, hR⟩ := Finset.mem_erase.1 hR
  rw [Finset.mem_powerset] at hR
  exact Finset.mem_erase.2 ⟨fun e ↦ hne (hR.antisymm (e ▸ h)),
    Finset.mem_powerset.2 (h.trans hR)⟩

theorem properSubsets_image {R : Finset (Fin (k + 5))} (hR : R ∈ properSubsets k) :
    R ⊆ tail k ∧ (front k ∪ R).image collapse ∈ hornFaces k := by
  obtain ⟨hne, hR⟩ := Finset.mem_erase.1 hR
  rw [Finset.mem_powerset] at hR
  obtain ⟨p, hp, hpR⟩ : ∃ p ∈ tail k, p ∉ R := by
    by_contra! h
    exact hne (hR.antisymm h)
  have hp4 := mem_tail.1 hp
  refine ⟨hR, mem_hornFaces.2 ⟨collapse p, by rw [val_collapse, if_neg (by omega)]; omega,
    fun h ↦ ?_⟩⟩
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
  rw [Fin.ext_iff, val_collapse, val_collapse, if_neg (show ¬p.val < 4 by omega)] at e
  rcases Finset.mem_union.1 hi with hi | hi
  · rw [if_pos (mem_front.1 hi)] at e
    omega
  · rw [if_neg (by have := mem_tail.1 (hR hi); omega)] at e
    have := mem_tail.1 (hR hi)
    exact hpR (Fin.ext (show i.val = p.val by omega) ▸ hi)

theorem notMem_over_properSubsets {V : Finset (Fin (k + 5))}
    (hV : ∀ i : Fin (k + 5), 4 ≤ i.val → i ∈ V) : V ∉ over (properSubsets k) :=
  notMem_over subset_rfl (fun i hi ↦ hV i (mem_tail.1 hi))
    fun _ hR h ↦ (Finset.mem_erase.1 hR).1
      ((Finset.mem_powerset.1 (Finset.mem_erase.1 hR).2).antisymm h)

theorem erase_mem_over_properSubsets {T : Finset (Fin (k + 5))} {i : Fin (k + 5)}
    (hi : 4 ≤ i.val) : T.erase i ∈ over (properSubsets k) := by
  refine ⟨(tail k).erase i, Finset.mem_erase.2 ⟨fun h ↦ ?_, Finset.mem_powerset.2
    (Finset.erase_subset _ _)⟩, fun j hj ↦ ?_⟩
  · exact Finset.notMem_erase i (tail k) (h.symm ▸ mem_tail.2 hi)
  · obtain ⟨hji, -⟩ := Finset.mem_erase.1 hj
    by_cases hj4 : j.val < 4
    · exact Finset.mem_union_left _ (mem_front.2 hj4)
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hji, mem_tail.2 (by omega)⟩)

theorem image_mem_hornFaces {V : Finset (Fin (k + 5))}
    (hV : ∀ i ∈ V, 4 ≤ i.val ∨ i.val % 2 = 0) : V.image collapse ∈ hornFaces k := by
  refine mem_hornFaces.2 ⟨⟨1, by omega⟩, by simp, fun h ↦ ?_⟩
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
  rw [Fin.ext_iff, val_collapse] at e
  have := hV i hi
  split_ifs at e <;> simp at e <;> omega

theorem notMem_base_of_tail {V : Finset (Fin (k + 5))}
    (hV : ∀ i : Fin (k + 5), 4 ≤ i.val → i ∈ V) (h₁ : ∃ i ∈ V, i.val = 1 ∨ i.val = 3) :
    V ∉ base (hornFaces k) := by
  obtain ⟨i, hi, hi₁⟩ := h₁
  rintro (h | ⟨-, h⟩)
  · have := mem_front.1 (h (hV ⟨4, by omega⟩ le_rfl))
    simp at this
  · obtain ⟨l, hl₀, hl⟩ := mem_hornFaces.1 h
    by_cases hl₁ : l.val = 1
    · exact hl (Finset.mem_image.2 ⟨i, hi, Fin.ext (by
        rw [val_collapse, if_pos (by omega), hl₁]
        omega)⟩)
    · exact hl (Finset.mem_image.2 ⟨⟨l.val + 2, by omega⟩, hV _ (by simp; omega), Fin.ext (by
        rw [val_collapse, if_neg (by simp; omega)]
        simp)⟩)

variable {σ₀ : (ofVertices.{u} (hornFaces k) : SSet.{u}) ⟶ S}

/-- The first two of the last steps. -/
theorem exists_twoSteps [InnerFibration F] (hagree : Agree β σ₀)
    (W : (Δ[k + 4] : SSet.{u}) ⟶ S')
    (hW₁ : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
      (h₁ : vertices x ⊆ front k), F.app m (β.app m (frontSimplex x h₁)) = W.app m x)
    (hW : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
      (h₂ : Collapsible (vertices x)) (h₃ : vertices (collapseSimplex x h₂) ∈ hornFaces k),
        F.app m (σ₀.app m ⟨collapseSimplex x h₂, h₃⟩) = W.app m x) :
    ∃ φ : (ofVertices.{u} (twoSteps k) : SSet.{u}) ⟶ S,
      Extends β σ₀ φ ∧ φ ≫ F = (ofVertices (twoSteps k)).ι ≫ W := by
  obtain ⟨φ, hφ, hφF⟩ := exists_extends hagree W hW₁ hW (properSubsets k)
    isLowerSet_properSubsets fun R hR ↦ properSubsets_image hR
  let T₁ := (tail k) ∪ (front k).filter (fun i ↦ i.val = 1 ∨ i.val = 2)
  let T₂ := (tail k) ∪ (front k).filter (fun i ↦ i.val ≤ 2)
  have hm : ∀ {i : Fin (k + 5)}, (i ∈ T₁ ↔ 4 ≤ i.val ∨ i.val = 1 ∨ i.val = 2) ∧
      (i ∈ T₂ ↔ 4 ≤ i.val ∨ i.val ≤ 2) := by
    intro i
    simp [T₁, T₂, mem_front, mem_tail]
    omega
  let q : Fin (k + 5) := ⟨4, by omega⟩
  let p₀ : Fin (k + 5) := ⟨0, by omega⟩
  let p₁ : Fin (k + 5) := ⟨1, by omega⟩
  let p₂ : Fin (k + 5) := ⟨2, by omega⟩
  let p₃ : Fin (k + 5) := ⟨3, by omega⟩
  obtain ⟨φ₁, hφ₁, hφ₁F⟩ :=
      exists_lift_insertFace (base (hornFaces k) ⊔ over (properSubsets k)) T₁ (j := p₂)
    (hm.1.2 (Or.inr (Or.inr rfl))) ⟨p₁, hm.1.2 (Or.inr (Or.inl rfl)), by simp [p₁, p₂, Fin.lt_def]⟩
    ⟨q, hm.1.2 (Or.inl le_rfl), by simp [q, p₂, Fin.lt_def]⟩
    (fun h ↦ by
      have hV : ∀ i : Fin (k + 5), 4 ≤ i.val → i ∈ T₁.erase p₂ := fun i hi ↦
        Finset.mem_erase.2 ⟨by simp [p₂, Fin.ext_iff]; omega, hm.1.2 (Or.inl hi)⟩
      rcases h with h | h
      · exact notMem_base_of_tail hV ⟨p₁, Finset.mem_erase.2 ⟨by simp [p₁, p₂, Fin.ext_iff],
          hm.1.2 (Or.inr (Or.inl rfl))⟩, Or.inl rfl⟩ h
      · exact notMem_over_properSubsets hV h)
    (fun i hi hij ↦ by
      rw [ne_eq, Fin.ext_iff] at hij
      simp only [p₂] at hij
      rcases hm.1.1 hi with h | h | h
      · exact Or.inr (erase_mem_over_properSubsets h)
      · have hV : ∀ a ∈ T₁.erase i, 4 ≤ a.val ∨ a.val = 2 := fun a ha ↦ by
          obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          have := hm.1.1 ha'
          omega
        exact Or.inl (Or.inr ⟨fun a ha b hb ↦ by have := hV a ha; omega,
          image_mem_hornFaces fun a ha ↦ by have := hV a ha; omega⟩)
      · omega)
    φ W hφF
  obtain ⟨φ₂, hφ₂, hφ₂F⟩ := exists_lift_insertFace
    (base (hornFaces k) ⊔ over (properSubsets k) ⊔ LowerSet.Iic T₁) T₂ (j := p₂)
    (hm.2.2 (Or.inr le_rfl)) ⟨p₁, hm.2.2 (Or.inr (by simp [p₁])), by simp [p₁, p₂, Fin.lt_def]⟩
    ⟨q, hm.2.2 (Or.inl le_rfl), by simp [q, p₂, Fin.lt_def]⟩
    (fun h ↦ by
      have hV : ∀ i : Fin (k + 5), 4 ≤ i.val → i ∈ T₂.erase p₂ := fun i hi ↦
        Finset.mem_erase.2 ⟨by simp [p₂, Fin.ext_iff]; omega, hm.2.2 (Or.inl hi)⟩
      have h₀ : p₀ ∈ T₂.erase p₂ :=
        Finset.mem_erase.2 ⟨by simp [p₀, p₂, Fin.ext_iff], hm.2.2 (Or.inr (by simp [p₀]))⟩
      rcases h with (h | h) | h
      · exact notMem_base_of_tail hV ⟨p₁, Finset.mem_erase.2 ⟨by simp [p₁, p₂, Fin.ext_iff],
          hm.2.2 (Or.inr (by simp [p₁]))⟩, Or.inl rfl⟩ h
      · exact notMem_over_properSubsets hV h
      · have := hm.1.1 (h h₀)
        simp [p₀] at this)
    (fun i hi hij ↦ by
      rw [ne_eq, Fin.ext_iff] at hij
      simp only [p₂] at hij
      rcases hm.2.1 hi with h | h
      · exact Or.inl (Or.inr (erase_mem_over_properSubsets h))
      by_cases hi₀ : i.val = 0
      · refine Or.inr fun a ha ↦ hm.1.2 ?_
        obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
        rw [ne_eq, Fin.ext_iff] at ha
        have := hm.2.1 ha'
        omega
      · have hV : ∀ a ∈ T₂.erase i, 4 ≤ a.val ∨ a.val = 0 ∨ a.val = 2 := fun a ha ↦ by
          obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
          rw [ne_eq, Fin.ext_iff] at ha
          have := hm.2.1 ha'
          omega
        exact Or.inl (Or.inl (Or.inr ⟨fun a ha b hb ↦ by have := hV a ha; omega,
          image_mem_hornFaces fun a ha ↦ by have := hV a ha; omega⟩)))
    φ₁ W hφ₁F
  have hφ₂' := (hφ.of_comp le_sup_left le_sup_left hφ₁).of_comp le_sup_left
    (le_sup_left.trans le_sup_left) hφ₂
  exact ⟨φ₂, hφ₂', hφ₂F⟩

/-- The degenerate step. -/
theorem exists_degenerateStep {v : (Δ[k + 2] : SSet.{u}) ⟶ S'}
    (W : (Δ[k + 4] : SSet.{u}) ⟶ S')
    (hW₂ : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[k + 4] : SSet.{u}).obj m)
      (h₂ : Collapsible (vertices x)), v.app m (collapseSimplex x h₂) = W.app m x)
    {φ₂ : (ofVertices.{u} (twoSteps k) : SSet.{u}) ⟶ S} (hφ₂' : Extends β σ₀ φ₂)
    (hφ₂F : φ₂ ≫ F = (ofVertices (twoSteps k)).ι ≫ W) :
    ∃ φ : (ofVertices.{u} (twoSteps k ⊔ LowerSet.Iic (degenerateFace k)) : SSet.{u}) ⟶ S,
      Extends β σ₀ φ ∧
        φ ≫ F = (ofVertices (twoSteps k ⊔ LowerSet.Iic (degenerateFace k))).ι ≫ W := by
  -- The face on `1`, `3` and the rest is degenerate.
  let ι₁₃ : ⦋k + 2⦌ ⟶ ⦋k + 4⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨if i.val = 0 then 1 else if i.val = 1 then 3 else i.val + 2, by
      simp only [SimplexCategory.len_mk]; split_ifs <;> omega⟩,
      fun i j (hij : i.val ≤ j.val) ↦ Fin.le_def.2 (by dsimp only; split_ifs <;> omega)⟩
  let ι₁₁ : ⦋k + 2⦌ ⟶ ⦋k + 4⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨if i.val ≤ 1 then 1 else i.val + 2, by
      simp only [SimplexCategory.len_mk]; split_ifs <;> omega⟩,
      fun i j (hij : i.val ≤ j.val) ↦ Fin.le_def.2 (by dsimp only; split_ifs <;> omega)⟩
  have hι₁₃ : ∀ i, (ι₁₃.toOrderHom i).val =
      if i.val = 0 then 1 else if i.val = 1 then 3 else i.val + 2 := fun _ ↦ rfl
  have hι₁₁ : ∀ i, (ι₁₁.toOrderHom i).val = if i.val ≤ 1 then 1 else i.val + 2 := fun _ ↦ rfl
  have hinj : ∀ m, Function.Injective ((stdSimplex.map ι₁₃ : (Δ[k + 2] : SSet.{u}) ⟶ _).app m) :=
    fun m x y h ↦ by
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun i ↦ Fin.ext ?_)))
      have h' : (ι₁₃.toOrderHom (asOrderHom x i)).val = (ι₁₃.toOrderHom (asOrderHom y i)).val :=
        congrArg (fun z : (Δ[k + 4] : SSet.{u}).obj m ↦ (asOrderHom z i).val) h
      rw [hι₁₃, hι₁₃] at h'
      change (asOrderHom x i).val = (asOrderHom y i).val
      split_ifs at h' <;> omega
  have : Mono (stdSimplex.map ι₁₃ : (Δ[k + 2] : SSet.{u}) ⟶ _) := by
    have : ∀ m, Mono ((stdSimplex.map ι₁₃ : (Δ[k + 2] : SSet.{u}) ⟶ _).app m) :=
      fun m ↦ (mono_iff_injective _).2 (hinj m)
    exact NatTrans.mono_of_mono_app _
  have hmem₁₁ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      vertices ((stdSimplex.map ι₁₁).app m y) ∈ twoSteps k := fun m y ↦ by
    refine Or.inl (Or.inr ?_)
    rw [vertices_map]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_union.2 ?_
    rw [mem_tail, Finset.mem_filter, mem_front, hι₁₁]
    split_ifs <;> omega
  let τ₁₃ : (Δ[k + 2] : SSet.{u}) ⟶ S := Subcomplex.lift (stdSimplex.map ι₁₁)
    (by rintro m _ ⟨y, rfl⟩; exact hmem₁₁ m y) ≫ φ₂
  have hcollapsible : ∀ {V : Finset (Fin (k + 5))},
      (∀ i ∈ V, 4 ≤ i.val ∨ i.val = 1 ∨ i.val = 3) → Collapsible V := fun hV a ha b hb _ ↦ by
    have := hV b hb
    omega
  have hc₁₁ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      Collapsible (vertices ((stdSimplex.map ι₁₁).app m y)) := fun m y ↦ hcollapsible fun i hi ↦ by
    obtain ⟨j, rfl⟩ := mem_vertices.1 hi
    change 4 ≤ (ι₁₁.toOrderHom (asOrderHom y j)).val ∨
      (ι₁₁.toOrderHom (asOrderHom y j)).val = 1 ∨ (ι₁₁.toOrderHom (asOrderHom y j)).val = 3
    rw [hι₁₁]
    split_ifs <;> omega
  have hc₁₃ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      Collapsible (vertices ((stdSimplex.map ι₁₃).app m y)) := fun m y ↦ hcollapsible fun i hi ↦ by
    obtain ⟨j, rfl⟩ := mem_vertices.1 hi
    change 4 ≤ (ι₁₃.toOrderHom (asOrderHom y j)).val ∨
      (ι₁₃.toOrderHom (asOrderHom y j)).val = 1 ∨ (ι₁₃.toOrderHom (asOrderHom y j)).val = 3
    rw [hι₁₃]
    split_ifs <;> omega
  have hcc : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      collapseSimplex _ (hc₁₃ m y) = collapseSimplex _ (hc₁₁ m y) := fun m y ↦ by
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i ↦ Fin.ext ?_)))
    change (collapse (ι₁₃.toOrderHom (asOrderHom y i))).val =
      (collapse (ι₁₁.toOrderHom (asOrderHom y i))).val
    rw [val_collapse, val_collapse, hι₁₃, hι₁₁]
    split_ifs <;> omega
  have hagree₁₃ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m)
      (hy : (stdSimplex.map ι₁₃).app m y ∈ (ofVertices (twoSteps k)).obj m),
      φ₂.app m ⟨_, hy⟩ = τ₁₃.app m y := fun m y hy ↦ by
    by_cases h3 : ∃ i, (asOrderHom y i).val = 1
    · have h₄ : vertices (collapseSimplex _ (hc₁₃ m y)) ∈ hornFaces k := by
        rw [vertices_collapseSimplex]
        obtain ⟨i₀, hi₀⟩ := h3
        have h₃ : (⟨3, by omega⟩ : Fin (k + 5)) ∈ vertices ((stdSimplex.map ι₁₃).app m y) :=
            mem_vertices.2 ⟨i₀, Fin.ext (by
          change (ι₁₃.toOrderHom (asOrderHom y i₀)).val = 3
          simp [hι₁₃, hi₀])⟩
        rcases hy with ((h | h) | h) | h
        · rcases h with h | h
          · refine mem_hornFaces.2 ⟨⟨2, by omega⟩, by simp, fun h' ↦ ?_⟩
            obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h'
            rw [Fin.ext_iff, val_collapse, if_pos (mem_front.1 (h hi))] at e
            simp at e
            omega
          · exact h.2
        · obtain ⟨R, hR, h⟩ := h
          exact (hornFaces k).lower (Finset.image_subset_image h) (properSubsets_image hR).2
        · have := h h₃
          simp [mem_tail, mem_front] at this
        · have := h h₃
          simp [mem_tail, mem_front] at this
      refine (hφ₂'.2 m _ hy (hc₁₃ m y) h₄).trans ?_
      refine Eq.trans ?_ (hφ₂'.2 m _ (hmem₁₁ m y) (hc₁₁ m y) (hcc m y ▸ h₄)).symm
      exact congrArg (σ₀.app m) (Subtype.ext (hcc m y))
    · rw [not_exists] at h3
      refine congrArg (φ₂.app m) (Subtype.ext ?_)
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun i ↦ Fin.ext ?_)))
      change (ι₁₃.toOrderHom (asOrderHom y i)).val = (ι₁₁.toOrderHom (asOrderHom y i)).val
      have := h3 i
      rw [hι₁₃, hι₁₁]
      split_ifs <;> omega
  have hτ₁₃ : τ₁₃ ≫ F = stdSimplex.map ι₁₃ ≫ W := by
    ext m y
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂F m) ⟨_, hmem₁₁ m y⟩).trans ?_
    change W.app m ((stdSimplex.map ι₁₁).app m y) = W.app m ((stdSimplex.map ι₁₃).app m y)
    rw [← hW₂ m _ (hc₁₁ m y), ← hW₂ m _ (hc₁₃ m y), hcc]
  obtain ⟨φ₃, hφ₃, hφ₃F, -⟩ := Subcomplex.exists_glue (ofVertices (twoSteps k)) (stdSimplex.map ι₁₃)
    φ₂ τ₁₃ hagree₁₃ W hφ₂F hτ₁₃
  have hle : ofVertices.{u} (twoSteps k ⊔ LowerSet.Iic (degenerateFace k)) ≤
      ofVertices (twoSteps k) ⊔ Subcomplex.range (stdSimplex.map ι₁₃) := fun m x hx ↦ by
    rcases hx with hx | hx
    · exact Or.inl hx
    · refine Or.inr ⟨objMk ⟨fun i ↦ ⟨if (asOrderHom x i).val = 1 then 0 else
          if (asOrderHom x i).val = 3 then 1 else (asOrderHom x i).val - 2, ?_⟩,
          fun i j hij ↦ Fin.le_def.2 ?_⟩, ?_⟩
      · have := (asOrderHom x i).isLt
        change _ < k + 3
        split_ifs <;> omega
      · have : (asOrderHom x i).val ≤ (asOrderHom x j).val := (asOrderHom x).monotone hij
        have := mem_degenerateFace.1 (hx (mem_vertices.2 ⟨i, rfl⟩))
        have := mem_degenerateFace.1 (hx (mem_vertices.2 ⟨j, rfl⟩))
        dsimp only
        split_ifs <;> omega
      · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
          fun i ↦ Fin.ext ?_)))
        change (ι₁₃.toOrderHom ⟨if (asOrderHom x i).val = 1 then 0 else
          if (asOrderHom x i).val = 3 then 1 else (asOrderHom x i).val - 2, _⟩).val =
            (asOrderHom x i).val
        rw [hι₁₃]
        have := mem_degenerateFace.1 (hx (mem_vertices.2 ⟨i, rfl⟩))
        dsimp only
        split_ifs <;> first | omega | contradiction
  refine ⟨Subcomplex.homOfLE hle ≫ φ₃, hφ₂'.of_comp le_sup_left
    (le_sup_left.trans (le_sup_left.trans le_sup_left)) hφ₃, ?_⟩
  rw [Category.assoc, hφ₃F]
  rfl

end SpecialHorn

open SpecialHorn

/-- An inner fibration of quasicategories lifts a horn of index `0` whose first edge is an
equivalence. -/
theorem exists_lift_horn_zero_of_isEquivalenceEdge [InnerFibration F] [Quasicategory S'] {k : ℕ}
    (σ : (Λ[k + 2, 0] : SSet.{u}) ⟶ S) (v : (Δ[k + 2] : SSet.{u}) ⟶ S')
    (w : σ ≫ F = (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ v)
    (e : (Λ[k + 2, 0] : SSet.{u}) _⦋1⦌) (he₀ : (e.1 0).val = 0) (he₁ : (e.1 1).val = 1)
    (he : IsEquivalenceEdge_o (Edge.mk' (σ.app _ e))) :
    ∃ τ : (Δ[k + 2] : SSet.{u}) ⟶ S,
      (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧ τ ≫ F = v := by
  have : Quasicategory S := quasicategory_of_innerFibration F
  obtain ⟨β, hagree⟩ := exists_agree σ e he₀ he₁ he
  have hv : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m)
      (hy : vertices y ∈ hornFaces k),
      F.app m ((Subcomplex.homOfLE horn_eq_ofVertices.ge ≫ σ).app m ⟨y, hy⟩) = v.app m y :=
    fun m y hy ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app w m) ⟨y, horn_eq_ofVertices.ge m hy⟩
  obtain ⟨W, hW₁, hW₂⟩ := exists_total hagree F v hv
  obtain ⟨φ₂, hφ₂', hφ₂F⟩ := exists_twoSteps hagree W hW₁
    fun m x h₂ h₃ ↦ (hv m _ h₃).trans (hW₂ m x h₂)
  obtain ⟨φ₃, hφ₃', hφ₃F⟩ := exists_degenerateStep W hW₂ hφ₂' hφ₂F
  let T₃ := (tail k) ∪ (front k).filter (fun i ↦ i.val ≠ 2)
  have hm : ∀ {i : Fin (k + 5)}, i ∈ T₃ ↔ 4 ≤ i.val ∨ i.val ≠ 2 := by
    intro i
    simp [T₃, mem_front, mem_tail]
    omega
  let p₀ : Fin (k + 5) := ⟨0, by omega⟩
  let p₁ : Fin (k + 5) := ⟨1, by omega⟩
  let p₃ : Fin (k + 5) := ⟨3, by omega⟩
  obtain ⟨φ₄, hφ₄, hφ₄F⟩ :=
      exists_lift_insertFace (twoSteps k ⊔ LowerSet.Iic (degenerateFace k)) T₃ (j := p₁)
    (hm.2 (Or.inr (by simp [p₁])))
    ⟨p₀, hm.2 (Or.inr (by simp [p₀])), by simp [p₀, p₁]⟩
    ⟨p₃, hm.2 (Or.inr (by simp [p₃])), by simp [p₃, p₁, Fin.lt_def]⟩
    (fun h ↦ by
      have hV : ∀ i : Fin (k + 5), 4 ≤ i.val → i ∈ T₃.erase p₁ := fun i hi ↦
        Finset.mem_erase.2 ⟨by simp [p₁, Fin.ext_iff]; omega, hm.2 (Or.inl hi)⟩
      have h₀ : p₀ ∈ T₃.erase p₁ :=
        Finset.mem_erase.2 ⟨by simp [p₀, p₁], hm.2 (Or.inr (by simp [p₀]))⟩
      have h₃ : p₃ ∈ T₃.erase p₁ :=
        Finset.mem_erase.2 ⟨by simp [p₃, p₁, Fin.ext_iff], hm.2 (Or.inr (by simp [p₃]))⟩
      rcases h with (((h | h) | h) | h) | h
      · exact notMem_base_of_tail hV ⟨p₃, h₃, Or.inr rfl⟩ h
      · exact notMem_over_properSubsets hV h
      · have := h h₀
        simp [p₀, mem_tail, mem_front] at this
      · have := h h₃
        simp [p₃, mem_tail, mem_front] at this
      · have := mem_degenerateFace.1 (h h₀)
        simp [p₀] at this)
    (fun i hi hij ↦ by
      rw [ne_eq, Fin.ext_iff] at hij
      simp only [p₁] at hij
      rcases hm.1 hi with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr (erase_mem_over_properSubsets h))))
      by_cases hi₀ : i.val = 0
      · refine Or.inr fun a ha ↦ mem_degenerateFace.2 ?_
        obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
        rw [ne_eq, Fin.ext_iff] at ha
        have := hm.1 ha'
        omega
      by_cases hi₃ : i.val = 3
      · refine Or.inl (Or.inr fun a ha ↦ Finset.mem_union.2 ?_)
        simp only [mem_tail, Finset.mem_filter, mem_front]
        obtain ⟨ha, ha'⟩ := Finset.mem_erase.1 ha
        rw [ne_eq, Fin.ext_iff] at ha
        have := hm.1 ha'
        omega
      · exact Or.inl (Or.inl (Or.inl (Or.inr (erase_mem_over_properSubsets (by omega))))))
    φ₃ W hφ₃F
  have hφ₄' := hφ₃'.of_comp le_sup_left
    ((le_sup_left.trans (le_sup_left.trans le_sup_left)).trans le_sup_left) hφ₄
  -- The face on `0`, `3` and the rest.
  let ι₀₃ : ⦋k + 2⦌ ⟶ ⦋k + 4⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨if i.val = 0 then 0 else i.val + 2, by
      simp only [SimplexCategory.len_mk]; split_ifs <;> omega⟩,
      fun i j (hij : i.val ≤ j.val) ↦ Fin.le_def.2 (by dsimp only; split_ifs <;> omega)⟩
  have hι₀₃ : ∀ i, (ι₀₃.toOrderHom i).val = if i.val = 0 then 0 else i.val + 2 := fun _ ↦ rfl
  have hv₀₃ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m) (i),
      i ∈ vertices ((stdSimplex.map ι₀₃).app m y) → i.val ≠ 1 ∧ i.val ≠ 2 := fun m y i hi ↦ by
    obtain ⟨j, rfl⟩ := mem_vertices.1 hi
    change (ι₀₃.toOrderHom _).val ≠ 1 ∧ (ι₀₃.toOrderHom _).val ≠ 2
    rw [hι₀₃]
    split_ifs <;> omega
  have hc₀₃ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      Collapsible (vertices ((stdSimplex.map ι₀₃).app m y)) := fun m y a ha b hb h ↦
    absurd h (hv₀₃ m y a ha).1
  have hcy : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      collapseSimplex _ (hc₀₃ m y) = y := fun m y ↦ by
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i ↦ Fin.ext ?_)))
    change (collapse (ι₀₃.toOrderHom (asOrderHom y i))).val = (asOrderHom y i).val
    rw [val_collapse, hι₀₃]
    split_ifs <;> omega
  have hmem₀₃ : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[k + 2] : SSet.{u}).obj m),
      vertices ((stdSimplex.map ι₀₃).app m y) ∈ twoSteps k ⊔ LowerSet.Iic (degenerateFace k) ⊔
          LowerSet.Iic T₃ :=
    fun m y ↦ Or.inr fun i hi ↦ hm.2 (by have := hv₀₃ m y i hi; omega)
  refine ⟨Subcomplex.lift (stdSimplex.map ι₀₃) (by rintro m _ ⟨y, rfl⟩; exact hmem₀₃ m y) ≫ φ₄,
    ?_, ?_⟩
  · ext m y
    have hy : vertices y.1 ∈ hornFaces k := horn_eq_ofVertices.le m y.2
    refine (hφ₄'.2 m _ (hmem₀₃ m y.1) (hc₀₃ m y.1) ((hcy m y.1).symm ▸ hy)).trans ?_
    exact congrArg (σ.app m) (Subtype.ext (hcy m y.1))
  · ext m y
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₄F m) ⟨_, hmem₀₃ m y⟩).trans ?_
    exact (hW₂ m _ (hc₀₃ m y)).symm.trans (congrArg (v.app m) (hcy m y))

/-- An inner fibration of quasicategories lifts horns of index `0` whose first edges are
equivalences. -/
theorem hasEquivalenceHornLifts [InnerFibration F] [Quasicategory S'] :
    HasEquivalenceHornLifts F := fun _ σ v w h ↦
  exists_lift_horn_zero_of_isEquivalenceEdge σ v w _ rfl rfl h

/-- A quasicategory fills horns of index `0` whose first edges are equivalences. -/
theorem hasEquivalenceHornFillers [Quasicategory S] : HasEquivalenceHornFillers S := fun _ σ h ↦
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  let ⟨τ, hτ, _⟩ := hasEquivalenceHornLifts (F := terminal.from S) σ (terminal.from _)
    (terminal.hom_ext _ _) h
  ⟨τ, hτ⟩

end SSet
